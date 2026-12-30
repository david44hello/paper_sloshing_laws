#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# Version 1.00, December 29, 2026. Build the sloshing library and verify its axiom inventory.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
python3 -B scripts/audit.py --test
python3 -B scripts/audit.py --scan
if [[ ${1:-} == --test ]]; then exit 0; fi
if [[ $# != 0 ]]; then echo "Usage: scripts/check.sh [--test]" >&2; exit 2; fi
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  lake exe cache get
fi
lake --no-cache build Sloshing
python3 -B scripts/audit.py
