#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under the Apache License, Version 2.0.
# Author: Benjamin Stanley Frohman
"""Check the output of `lake env lean scripts/Axioms.lean`.

Every `#print axioms X` line of scripts/Axioms.lean must produce exactly one report for X, and every
report may mention only propext, Classical.choice and Quot.sound. Any other axiom (sorryAx included)
fails. Usage: check_axioms.py scripts/Axioms.lean axioms.raw.txt
"""
import re, sys
src, out = sys.argv[1], sys.argv[2]
names = re.findall(r'^#print axioms (\S+)\s*$', open(src).read(), re.M)
text = open(out).read()
lines = []
for line in text.splitlines():
    if line.startswith(' ') and lines:
        lines[-1] += ' ' + line.strip()
    else:
        lines.append(line)
reports = [l for l in lines if l.startswith("'")]
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
bad = []
if re.search(r'^\S*:\d+:\d+: error', text, re.M) or re.search(r'^error', text, re.M):
    bad.append('lean reported an error')
if len(reports) != len(names):
    bad.append(f'expected {len(names)} reports, saw {len(reports)}')
for n, r in zip(names, reports):
    if not (r.startswith(f"'{n}'") or r.startswith(f"'_root_.{n}'")):
        bad.append(f'order mismatch: expected {n}, got {r[:120]}')
        continue
    if r.endswith('does not depend on any axioms'):
        print(f'{n}: no axioms'); continue
    m = re.search(r'depends on axioms: \[(.*)\]$', r)
    if not m:
        bad.append(f'unparsed: {r}'); continue
    ax = set(a.strip() for a in m.group(1).split(','))
    if not ax <= allowed:
        bad.append(f'nonstandard axioms for {n}: {sorted(ax - allowed)}')
    print(f'{n}: {sorted(ax)}')
if bad:
    print('AXIOM AUDIT FAIL'); print('\n'.join(bad)); sys.exit(1)
print(f'AXIOM AUDIT PASS: {len(names)} theorems; only propext, Classical.choice, Quot.sound')
