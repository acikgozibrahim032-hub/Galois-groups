#!/usr/bin/env bash
# setup_lean.sh — Install elan/Lean 4 and initialize the Mathlib4 project in formal/
# Usage: bash scripts/setup_lean.sh

set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
FORMAL_DIR="${REPO_ROOT}/formal"

echo "==> Checking for elan / lake..."
if ! command -v elan >/dev/null 2>&1; then
  echo "==> Installing elan (Lean version manager)..."
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain leanprover/lean4:stable
  export PATH="${HOME}/.elan/bin:${PATH}"
else
  echo "==> elan already installed: $(elan --version)"
fi

if ! command -v lake >/dev/null 2>&1; then
  export PATH="${HOME}/.elan/bin:${PATH}"
fi

echo "==> Using lake: $(lake --version)"

mkdir -p "${FORMAL_DIR}"
cd "${FORMAL_DIR}"

if [ ! -f "lakefile.toml" ] && [ ! -f "lakefile.lean" ]; then
  echo "==> Initializing Lean 4 + Mathlib4 project in formal/..."
  lake init GaloisGroups math
else
  echo "==> Existing Lake project detected in formal/."
fi

echo "==> Updating dependencies and downloading precompiled Mathlib4 cache..."
lake update
lake exe cache get

echo "==> Building formal/ to verify setup..."
lake build

echo "==> Lean 4 + Mathlib4 setup complete and verified!"
