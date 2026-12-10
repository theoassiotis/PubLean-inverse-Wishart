#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
cd "$root"
python3 verification/check.py
lake build
lake env lean comparators/analysis/Solution.lean
# The complete matrix proof has its separately pinned toolchain.
bash scripts/verify-comparator.sh analysis "${@}"
bash scripts/verify-comparator.sh matrix "${@}"
cd "$root/verification/native"
lake build
lake env lean ../Check.lean
