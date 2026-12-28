#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

if [ "$#" -eq 0 ]; then
  TARGETS=("Spec" "Challenge" "KernelKit" "Solution" "SanityChecks")
else
  TARGETS=("$@")
fi

USE_TASKSET=0
if command -v taskset >/dev/null 2>&1 && command -v nproc >/dev/null 2>&1; then
  if [ "$(nproc)" -ge 2 ]; then
    USE_TASKSET=1
  fi
fi

for target in "${TARGETS[@]}"; do
  start_ts=$(date +%s)
  echo "[build_safe] Building $target (nice=10, cores=0,1)..."
  if [ "$USE_TASKSET" -eq 1 ]; then
    nice -n 10 taskset -c 0,1 lake build "$target"
  else
    nice -n 10 lake build "$target"
  fi
  end_ts=$(date +%s)
  echo "[build_safe] OK $target ($((end_ts - start_ts))s)"
done
