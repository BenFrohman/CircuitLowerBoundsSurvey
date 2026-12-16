#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under the Apache License, Version 2.0.
"""Kernel-certificate helper: list this repository's built Lean modules (every tracked .lean file
whose .olean exists after the CI build), one module name per line. Usage:
python3 scripts/list_built_modules.py cert-out/modules.txt"""
import os, subprocess, sys
files = subprocess.check_output(['git', 'ls-files', '*.lean']).decode().split()
roots = ['.lake/build/lib/lean', '.lake/build/lib']
mods = []
for f in files:
    if f.startswith('.lake/') or '/.lake/' in f:
        continue
    rel = f[:-5]
    if any(os.path.exists(os.path.join(r, rel + '.olean')) for r in roots):
        mods.append(rel.replace('/', '.'))
mods.sort()
if not mods:
    print('FAIL: no built modules found'); sys.exit(1)
open(sys.argv[1], 'w').write('\n'.join(mods) + '\n')
print(f'{len(mods)} built modules: ' + ', '.join(mods))
