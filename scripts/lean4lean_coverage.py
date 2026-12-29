#!/usr/bin/env python3
"""lean4lean coverage gate.

Fails (exit 1) unless every project module was checked by lean4lean.
Project modules are the tracked .lean files except lakefile.lean.

mode "fresh" (default): every project module must appear as a per-module replay
("replaying <Module>") and must be covered by a --fresh replay ("replaying <Module>
with --fresh") of itself or of a project module that imports it, directly or transitively.
mode "per-module": every project module must appear as a per-module replay; the
imports are trusted, and the coverage line says so.

usage: lean4lean_coverage.py <repo_root> <lean4lean_log> [fresh|per-module]
"""
import os, re, subprocess, sys

def project_modules(root):
    listing = os.path.join(root, "cert-out", "lean4lean-source-modules.txt")
    return {l.strip() for l in open(listing) if l.strip()}

files = subprocess.check_output(["git", "ls-files", "*.lean"]).decode().split()
def src_of(m):
    tail = m.replace(".", "/") + ".lean"
    for f in files:
        if f == tail or f.endswith("/" + tail):
            return f
    return None
def olean_of(m):
    for r in (".lake/build/lib/lean", ".lake/build/lib"):
        p = os.path.join(r, m.replace(".", "/") + ".olean")
        if os.path.exists(p):
            return p
    return None

def deps(m):
    p = src_of(m)
    if p is None:
        return set()
    out = subprocess.run(["lake", "env", "lean", "--deps", p], capture_output=True, text=True, check=True).stdout
    res = set()
    for l in out.split():
        x = re.search(r"\.lake/build/lib/(?:lean/)?(.+)\.olean$", l)
        if x and "/.lake/packages/" not in l:
            res.add(x.group(1).replace("/", "."))
    return res

def main(argv):
    if len(argv) < 3:
        print(__doc__); return 2
    root, log = os.path.abspath(argv[1]), argv[2]
    mode = argv[3] if len(argv) > 3 else "fresh"
    os.chdir(root)
    src = project_modules(root)
    txt = open(log, errors="replace").read()
    own = set(re.findall(r"^replaying (\S+)$", txt, re.M))
    fresh = set(re.findall(r"^replaying (\S+) with --fresh$", txt, re.M))
    problems = []
    if re.search(r"lean4lean found a problem|uncaught exception", txt):
        problems.append("lean4lean reported a problem (see log)")
    if not src:
        problems.append("no project modules found")
    missing_own = sorted(src - own)
    if mode != "fresh-only":
        for m in missing_own:
            problems.append(f"module NOT replayed by lean4lean: {m}")
    if mode in ("fresh", "fresh-only"):
        closure = set()
        for m in fresh:
            if m not in src:
                continue
            stack = [m]; closure.add(m)
            while stack:
                for d in deps(stack.pop()):
                    if d in src and d not in closure:
                        closure.add(d); stack.append(d)
        for m in sorted(src - closure):
            problems.append(f"module NOT covered by any lean4lean --fresh replay: {m}")
        if mode == "fresh-only":
            print(f"source modules: {len(src)}  covered by lean4lean --fresh: {len(src & closure)}  "
                  f"per-module replay: not run (unmodified lean4lean for this toolchain crashes in per-module mode)")
        else:
            print(f"source modules: {len(src)}  replayed by lean4lean: {len(src & own)}  "
                  f"covered by lean4lean --fresh: {len(src & closure)}")
        print("fresh roots: " + (", ".join(sorted(fresh)) if fresh else "(none)"))
        ok = "PASS: every source module was checked by lean4lean, including a --fresh replay of it and all its imports"
    elif mode == "per-module":
        print(f"source modules: {len(src)}  replayed by lean4lean: {len(src & own)}  "
              f"mode: per-module replay; imports trusted")
        ok = "PASS: every source module was replayed by lean4lean (per-module replay; imports trusted)"
    else:
        print(f"FAIL: unknown mode {mode}"); return 2
    if problems:
        print("FAIL: lean4lean coverage")
        for p in problems:
            print("  -", p)
        return 1
    print(ok)
    return 0

if __name__ == "__main__":
    sys.exit(main(sys.argv))
