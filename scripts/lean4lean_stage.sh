#!/usr/bin/env bash
# Independent kernel (lean4lean) stage. Expects: project built, L4L = path to an
# unmodified lean4lean binary built from the pinned commit, L4L_SRC = its checkout.
# L4L_MODE: "fresh" (default), "fresh-only" (fresh replay only; used where the unmodified
# lean4lean for the toolchain crashes in per-module mode), or "per-module" (per-module replay; imports trusted).
set -o pipefail
MODE="${L4L_MODE:-fresh}"
mkdir -p cert-out
LOG=cert-out/lean4lean.txt
: > "$LOG"
{
  echo "stage: Independent kernel (lean4lean)"
  echo "commit: $(git rev-parse HEAD)"
  echo "lean-toolchain: $(cat lean-toolchain)"
  echo "lean4lean commit: $(git -C "$L4L_SRC" rev-parse HEAD) (unmodified)"
  echo "lean4lean lean-toolchain: $(cat "$L4L_SRC/lean-toolchain")"
  echo "lean4lean binary sha256: $(sha256sum "$L4L" | cut -d' ' -f1)"
  if [ "$MODE" = "fresh-only" ]; then
    echo "mode: fresh (every project module and all its imports re-checked by lean4lean from an empty environment; the per-module replay is not run because the unmodified lean4lean for this toolchain exits with a segmentation fault in per-module mode)"
  elif [ "$MODE" = "fresh" ]; then
    echo "mode: fresh (every project module and all its imports re-checked by lean4lean from an empty environment)"
  else
    echo "mode: per-module replay; imports trusted"
  fi
} | tee -a "$LOG"
if [ "$(tr -d '[:space:]' < "$L4L_SRC/lean-toolchain")" != "$(tr -d '[:space:]' < lean-toolchain)" ]; then
  echo "FAIL: lean4lean toolchain does not match the project toolchain" | tee -a "$LOG"; exit 1
fi
if [ -n "$(git -C "$L4L_SRC" status --porcelain --untracked-files=no)" ]; then
  echo "FAIL: lean4lean checkout has local modifications" | tee -a "$LOG"; exit 1
fi

# Project modules: every tracked .lean file except lakefile.lean. A tracked file that the
# default build does not turn into a module (for example an axiom-audit file run with
# lake env lean) is compiled to an .olean here so lean4lean can check it.
python3 - <<'PY' > cert-out/lean4lean-source-modules.txt
import os, re, sys, subprocess
txt = ""
for lf in ("lakefile.lean", "lakefile.toml"):
    if os.path.isfile(lf):
        txt += open(lf, encoding="utf-8").read()
srcdirs = sorted({d.strip("/").lstrip("./") for d in re.findall(r'srcDir\s*:?=\s*"([^"]*)"', txt)} - {"", "."}, key=len, reverse=True)
roots = [".lake/build/lib/lean", ".lake/build/lib"]
files = [f for f in subprocess.check_output(["git", "ls-files", "*.lean"]).decode().split()
         if not f.startswith(".lake/") and "/.lake/" not in f and os.path.basename(f) != "lakefile.lean"]
for f in sorted(files):
    rel = f[:-5]
    cands = [rel[len(d) + 1:] for d in srcdirs if rel.startswith(d + "/")] + [rel]
    mod = None
    for c in cands:
        if any(os.path.exists(os.path.join(r, c + ".olean")) for r in roots):
            mod = c.replace("/", "."); break
    if mod is None:
        mod = cands[-1].replace("/", ".") if len(cands) > 1 else rel.replace("/", ".")
        olean = os.path.join(roots[0], mod.replace(".", "/") + ".olean")
        os.makedirs(os.path.dirname(olean), exist_ok=True)
        print(f"# compiling tracked file {f} to {olean}", file=__import__("sys").stderr)
        r = subprocess.run(["lake", "env", "lean", "-o", olean, f], capture_output=True, text=True)
        if r.returncode != 0:
            # An imported module may not be part of the default build target; build the missing imports and retry.
            missing = sorted(set(re.findall(r"of module (\S+) does not exist", r.stderr + r.stdout)))
            if missing:
                print("# building modules not in the default target: " + " ".join(missing), file=__import__("sys").stderr)
                subprocess.run(["lake", "build"] + missing, check=True, stdout=subprocess.DEVNULL)
                r = subprocess.run(["lake", "env", "lean", "-o", olean, f], capture_output=True, text=True)
        if r.returncode != 0:
            sys.stderr.write(r.stderr); raise SystemExit(1)
    print(mod)
PY
rc=$?
if [ "$rc" -ne 0 ]; then echo "FAIL: could not list or compile project modules" | tee -a "$LOG"; exit 1; fi
sort -u -o cert-out/lean4lean-source-modules.txt cert-out/lean4lean-source-modules.txt
echo "project modules: $(grep -c . cert-out/lean4lean-source-modules.txt)" | tee -a "$LOG"

while read -r m; do
  [ -n "$m" ] || continue
  if [ ! -f ".lake/build/lib/lean/${m//.//}.olean" ] && [ ! -f ".lake/build/lib/${m//.//}.olean" ]; then
    lake build "$m" >/dev/null || { echo "FAIL: lake build $m" | tee -a "$LOG"; exit 1; }
  fi
done < cert-out/lean4lean-source-modules.txt

# 1. Per-module replay: lean4lean re-checks every declaration of each project module.
if [ "$MODE" != "fresh-only" ]; then
while read -r m; do
  [ -n "$m" ] || continue
  echo "=== lean4lean -v $m ===" | tee -a "$LOG"
  lake env "$L4L" -v "$m" 2>&1 | tee -a "$LOG"
  rc=${PIPESTATUS[0]}
  if [ "$rc" -ne 0 ]; then echo "FAIL: lean4lean rejected or failed on $m (exit $rc)" | tee -a "$LOG"; exit 1; fi
done < cert-out/lean4lean-source-modules.txt
fi

# 2. Fresh replay: lean4lean re-checks the module and every import (Lean core and Mathlib
#    included) from an empty environment. Pick a minimal set of modules whose import closure
#    covers every project module. --fresh needs a name that matches exactly one module.
if [ "$MODE" = "fresh" ] || [ "$MODE" = "fresh-only" ]; then
python3 - <<'PY' > cert-out/lean4lean-fresh-roots.txt
import os, re, sys, subprocess
mods = [l.strip() for l in open("cert-out/lean4lean-source-modules.txt") if l.strip()]
src = set(mods)
files = [f for f in subprocess.check_output(["git", "ls-files", "*.lean"]).decode().split()]
def src_of(m):
    tail = m.replace(".", "/") + ".lean"
    for f in files:
        if f == tail or f.endswith("/" + tail):
            return f
    raise SystemExit(f"no source for {m}")
def olean_of(m):
    for r in (".lake/build/lib/lean", ".lake/build/lib"):
        p = os.path.join(r, m.replace(".", "/") + ".olean")
        if os.path.exists(p):
            return p
    raise SystemExit(f"no olean for {m}")
def deps(m):
    out = subprocess.run(["lake", "env", "lean", "--deps", src_of(m)], capture_output=True, text=True)
    if out.returncode != 0:
        raise SystemExit(out.stderr)
    res = set()
    for l in out.stdout.split():
        x = re.search(r"\.lake/build/lib/(?:lean/)?(.+)\.olean$", l)
        if x and "/.lake/packages/" not in l:
            res.add(x.group(1).replace("/", "."))
    return res
direct = {m: deps(m) & src for m in mods}
def closure(m):
    seen, st = {m}, [m]
    while st:
        for d in direct.get(st.pop(), ()):
            if d not in seen:
                seen.add(d); st.append(d)
    return seen
usable = [m for m in mods if not any(o != m and o.startswith(m) for o in mods)]
chosen, covered = [], set()
while src - covered:
    best = max(usable, key=lambda m: len(closure(m) - covered), default=None)
    if best is None or not (closure(best) - covered):
        break
    chosen.append(best); covered |= closure(best)
print("\n".join(chosen))
PY
rc=$?
if [ "$rc" -ne 0 ]; then echo "FAIL: could not choose fresh roots" | tee -a "$LOG"; exit 1; fi
while read -r m; do
  [ -n "$m" ] || continue
  echo "=== lean4lean -v --fresh $m ===" | tee -a "$LOG"
  lake env "$L4L" -v --fresh "$m" 2>&1 | tee -a "$LOG"
  rc=${PIPESTATUS[0]}
  if [ "$rc" -ne 0 ]; then echo "FAIL: lean4lean --fresh rejected or failed on $m (exit $rc)" | tee -a "$LOG"; exit 1; fi
done < cert-out/lean4lean-fresh-roots.txt
fi

if grep -Eq 'lean4lean found a problem|uncaught exception' "$LOG"; then
  echo "FAIL: lean4lean reported a problem" | tee -a "$LOG"; exit 1
fi
python3 scripts/lean4lean_coverage.py . "$LOG" "$MODE" | tee cert-out/lean4lean-coverage.txt
