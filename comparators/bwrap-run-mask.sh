#!/usr/bin/bash
# Minimal images can lack /run/user. Masking all of /run retains that isolation.
set -euo pipefail
args=()
while (( $# )); do
  if [[ "$1" == -- ]]; then
    args+=("$@")
    break
  fi
  if [[ "$1" == --tmpfs && "${2:-}" == /run/user ]]; then
    args+=(--tmpfs /run)
    shift 2
  else
    args+=("$1")
    shift
  fi
done
exec /usr/bin/bwrap "${args[@]}"
