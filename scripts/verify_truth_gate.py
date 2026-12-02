#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. Released under Apache 2.0 license.
# Author: Benjamin Stanley Frohman
"""Verify truth-gate.lock.json against the repository (run by .github/workflows/truth-gate.yml).

Checks: every locked paper file exists and hashes to its locked sha256, and that sha256 is named in
the Semantics file; every locked quote occurs verbatim in the locked .tex source; every named Lean
declaration exists; paper_claim and every paper-side definition block never mention a formal_*
proposition; intended_correspondence is not closed by Iff.rfl or rfl. With --require-approved it
also fails unless "approved" is true.
"""
import hashlib, json, re, sys
from pathlib import Path

root = Path(__file__).resolve().parent.parent
lock = json.loads((root / "truth-gate.lock.json").read_text(encoding="utf-8"))
sem = (root / lock["lock_file"]).read_text(encoding="utf-8")
lean = "\n".join(p.read_text(encoding="utf-8") for p in sorted(root.rglob("*.lean"))
                 if ".lake" not in p.parts)
errors = []
tex = ""
for rel, want in lock["paper"]["files"].items():
    p = root / rel
    if not p.exists():
        errors.append(f"{rel}: missing"); continue
    got = hashlib.sha256(p.read_bytes()).hexdigest()
    if got != want:
        errors.append(f"{rel}: sha256 {got} differs from locked {want}")
    if want not in sem:
        errors.append(f"{rel}: locked sha256 not named in {lock['lock_file']}")
    if rel.endswith(".tex"):
        tex += p.read_text(encoding="utf-8")
for label, st in lock["locked_statements"].items():
    for q in st.get("quotes", []):
        if q not in tex:
            errors.append(f"{label}: quote not found verbatim in the paper source: {q[:60]}")
    for name in st.get("lean", []) + st.get("paper_side", []):
        short = name.split(".")[-1]
        if not re.search(r"\b(def|theorem|abbrev)\s+" + re.escape(short) + r"\b", lean):
            errors.append(f"{label}: {name} not found")
blocks = re.findall(r"\ndef (paper_\w+|P\w+)[^\n]*:=(.*?)\n\n", sem, re.S)
if not any(n == "paper_claim" for n, _ in blocks):
    errors.append("paper_claim not found")
for n, body in blocks:
    if re.search(r"\bformal_\w*", body):
        errors.append(f"{n} mentions a formal_* proposition")
c = re.search(r"theorem intended_correspondence[^\n]*:=(.*?)\n\n", sem + "\n\n", re.S)
if not c:
    errors.append("intended_correspondence not found")
elif "Iff.rfl" in c.group(1) or re.fullmatch(r"\s*(by\s+)?(exact\s+)?rfl\s*", c.group(1)):
    errors.append("intended_correspondence is closed by Iff.rfl or rfl")
for e in errors:
    print("FAIL:", e)
approved = lock.get("approved") is True
print("truth gate status:", "APPROVED by " + str(lock.get("approved_by")) if approved else "UNAPPROVED")
if errors:
    sys.exit(1)
if "--require-approved" in sys.argv and not approved:
    print("FAIL: lock is not approved"); sys.exit(1)
print("truth gate consistency: OK")
