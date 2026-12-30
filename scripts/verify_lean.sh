#!/usr/bin/env bash
set -euo pipefail

# Ground-truth Lean 4 verification gate for Schneewolf-Labs/physics.
# Policy: no admitted proofs, declared axioms, or native/foreign proof shortcuts.

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

export PATH="$HOME/.elan/bin:$PATH"

if ! command -v lake >/dev/null 2>&1; then
  echo "ERROR: 'lake' not found in PATH or ~/.elan/bin." >&2
  echo "Install Lean 4 via elan: curl https://elan.lean-lang.org/elan-init.sh -sSf | sh" >&2
  exit 1
fi

echo "==> Running lake build (SchneewolfPhysics)..."
python3 scripts/build_lean.py --jobs 4
lake build SchneewolfPhysics

echo "==> Checking source policy and explicit headline coverage..."
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT
CHECK_FILE="$TMP_DIR/AxiomCheck.lean"
python3 scripts/check_lean_sources.py --emit "$CHECK_FILE"

echo "==> Checking headline axioms in the kernel environment..."
if ! lake env lean "$CHECK_FILE"; then
  echo "ERROR: kernel-level axiom check failed!" >&2
  exit 1
fi

echo "OK: lake build passed with zero sorry/admit and no custom or non-standard axioms."
