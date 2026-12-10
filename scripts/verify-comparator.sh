#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
suite=${1:-analysis}
case "$suite" in analysis|matrix) ;; *) echo 'Usage: verify-comparator.sh analysis|matrix [--independent]' >&2; exit 2 ;; esac
[[ $# -le 2 && ( ${2:-} == '' || ${2:-} == --independent ) ]] || exit 2
python3 "$root/verification/check.py"
mkdir -p "$root/.lake/release-verification"
work=$(mktemp -d "$root/.lake/release-verification/$suite.XXXXXXXX")
evidence="$work/evidence"
mkdir -p "$evidence"
trap 'status=$?; printf "%s\n" "$status" > "$evidence/overall-exit.txt"' EXIT
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
cp -R "$root/InverseWishart" "$root/InverseWishart.lean" "$work/"
if [[ "$suite" == analysis ]]; then
  toolchain=$(cat "$root/lean-toolchain")
  cp "$root/"{lakefile.toml,lake-manifest.json} "$work/"
else
  toolchain=$(cat "$root/verification/native/lean-toolchain")
  cp -R "$root/vendor" "$work/"
  cp "$root/verification/native/"*.lean "$work/"
  cp "$root/verification/native/lake-manifest.json" "$work/"
  sed -e 's|../../vendor/|vendor/|g' -e 's|srcDir = "../.."|srcDir = "."|' \
    "$root/verification/native/lakefile.toml" > "$work/lakefile.toml"
  python3 - "$work/lake-manifest.json" <<'JSON'
import json, sys
from pathlib import Path
p=Path(sys.argv[1]); lock=json.loads(p.read_text())
for entry in lock['packages']:
    if entry['type']=='path': entry['dir']=entry['dir'].replace('../../vendor/','vendor/')
p.write_text(json.dumps(lock,indent=2)+'\n')
JSON
fi
printf '%s\n' "$toolchain" > "$work/lean-toolchain"
cp "$root/comparators/$suite/"{Challenge.lean,Solution.lean,comparator.json} "$work/"
printf '\n[[lean_lib]]\nname = "Challenge"\n\n[[lean_lib]]\nname = "Solution"\n' >> "$work/lakefile.toml"
cd "$work"
# Elan selects the recorded toolchain. A matching direct installation also works.
lean --version > "$evidence/toolchain.log"
case "$suite" in
  analysis) grep -q eb6cafb7290e8bd5f2937522d8d804f58f02bafc "$evidence/toolchain.log" ;;
  matrix) grep -q b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a "$evidence/toolchain.log" ;;
esac
lake exe cache get > "$evidence/cache.log" 2>&1
# Dependency caches are public. Project and companion outputs are built here.
command=(lake comparator --config comparator.json)
if [[ ${2:-} == --independent ]]; then command+=(--paranoid); fi
export COMPARATOR_BWRAP
COMPARATOR_BWRAP=$(command -v bwrap)
if [[ ! -d /run/user ]]; then COMPARATOR_BWRAP="$root/comparators/bwrap-run-mask.sh"; fi
printf 'Evidence directory: %s\n' "$evidence"
set +e
"${command[@]}" > "$evidence/comparator.log" 2>&1
status=$?
set -e
printf '%s\n' "$status" > "$evidence/comparator-exit.txt"
tail -n 20 "$evidence/comparator.log"
exit "$status"
