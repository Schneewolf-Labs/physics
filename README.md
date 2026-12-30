# Schneewolf Labs physics notebook

[![verify](https://github.com/Schneewolf-Labs/physics/actions/workflows/verify.yml/badge.svg)](https://github.com/Schneewolf-Labs/physics/actions/workflows/verify.yml)

Sister repository to [Schneewolf-Labs/math](https://github.com/Schneewolf-Labs/math), dedicated to **machine-checked theoretical physics in Lean 4** (v4.19.0, zero Mathlib, zero external dependencies).

The workflow is identical: **falsify computationally first, then formalize.** Every physical claim or no-go theorem is first stress-tested with exact, floating-point-free Python scripts (`problems/<slug>/scripts/`). Only claims that survive get a formal statement and a Lean 4 proof checked by the kernel. **Nothing counts as proved until the Lean kernel accepts it** with zero `sorry`/`admit`, zero `native_decide`, and standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## How this repo is made (AI disclosure)

The derivations, exact computational scripts, and Lean 4 formalizations here are produced largely by **AI agents**: an operator agent named Vera supervises coding agents, with Schneewolf Labs providing human direction.

What that means for you as a reader:

- Results tagged **`lean-verified`** have been checked by the Lean 4 kernel via `./scripts/verify_lean.sh` (see [Reproduce / verify](#reproduce--verify)). You can re-check every theorem yourself in seconds.
- Anything tagged **`tested`**, **`informal`**, or **`conjectured`** is **not a proof** — it is computational evidence, a derivation sketch, or an open statement.

## Problem index

| Problem | What it is | Claims (status as written in the claim files) |
|---------|------------|-----------------------------------------------|
| [quantum-contextuality](problems/quantum-contextuality/README.md) | Foundations of quantum nonlocality & contextuality: Bell–CHSH classical bound, universal dimension-independent algebraic Tsirelson bound (`ω(S)² ≤ 8`), exact 2-qubit `ℚ[√2]` witness saturating `2√2`, Peres–Mermin Magic Square over `ℤ[i]`, and Cabello's 18-vector Kochen–Specker theorem in `ℤ⁴ ⊂ ℝ⁴`. | C1 Classical Bell–CHSH (`E[S]² ≤ 4`): `lean-verified` · C2 Universal *-algebra Tsirelson bound (`ω(S)² ≤ ω(S²) ≤ 8`): `lean-verified` · C3 Exact 2-qubit `ℚ[√2]` witness (`ω(S) = 2√2`, `4 < ω(S)² = 8`, SOS annihilation): `lean-verified` · C4 State-independent contextuality (Peres–Mermin & 18-ray Kochen–Specker): `lean-verified` (**27 physics headlines**, CI) |

`problems/TEMPLATE/` is the starter layout for new investigations.

### Lean modules

All modules live under `SchneewolfPhysics/`, build cleanly with zero external dependencies, and are audited end-to-end by `./scripts/verify_lean.sh`.

| Module | Headline theorem(s) | Statement |
|--------|---------------------|-----------|
| `SchneewolfPhysics.Basic` | `SchneewolfPhysics.add_zero_right` | `n + 0 = n` (toolchain sanity check) |
| `SchneewolfPhysics.Quantum.BellCHSH` | `chshDet_eq_pm2`, `chshDet_sq_eq_four`, `chshDet_bounds`, `lhv_chsh_bound`, `lhv_chsh_sq_le` | Every deterministic local hidden-variable strategy gives `S = ±2`; every finite LHV mixture satisfies `|E[S]| ≤ 2` (`E[S]² ≤ 4`) |
| `SchneewolfPhysics.Quantum.TsirelsonAlgebra` | `CHSHObservables.landau_identity`, `tsirelson_sos_identity`, `PositiveState.cauchy_schwarz_self_adjoint`, `tsirelson_operator_sq_bound`, `tsirelson_expectation_sq_bound` | Universal dimension-independent Tsirelson bound `ω(S)² ≤ ω(S²) ≤ 8` for ANY unital associative *-algebra and ANY positive normalized state `ω`, via Landau's identity and an exact integer Hermitian sum-of-squares (`2(8·1 - S²) = P_A* P_A + P_B* P_B + N* N`); uses only `propext` |
| `SchneewolfPhysics.Quantum.QSqrt2` | `QSqrt2.nonneg_sq` | Exact Mathlib-free ordered commutative ring `ℚ[√2]` (`Quot`-based `Q`, proved `OrderedCommRing QSqrt2`, every square non-negative) |
| `SchneewolfPhysics.Quantum.TsirelsonWitness` | `tsirelson_witness_eigenvector`, `tsirelson_witness_expectation`, `tsirelson_witness_sq_eq_eight`, `tsirelson_witness_violates_bell`, `tsirelson_witness_annihilates_sos` | Exact 2-qubit witness over `ℚ[√2]` (`Mat4`, `|Φ⁺⟩`): `S|Φ⁺⟩ = 2√2|Φ⁺⟩`, `ω(S) = 2√2`, `ω(S)² = 8` (exact zero-slack saturation of C2), `4 < ω(S)²` (strict violation of C1), and exact annihilation of all 3 SOS operators |
| `SchneewolfPhysics.Quantum.Contextuality` | `pmOp_hermitian`, `pmOp_involutory`, `pmOp_rows_commute`, `pmOp_cols_commute`, `pmOp_row_products`, `pmOp_col_products`, `peres_mermin_no_noncontextual_assignment`, `cabello_nonzero`, `cabello_distinct_rays`, `cabello_bases_orthogonal`, `kochen_specker_18_uncolorable` | State-independent contextuality: Peres–Mermin `3 × 3` two-qubit Pauli square over `ℤ[i]` (`+1 ≠ -1` parity obstruction) and Cabello–Estebaranz–García-Alcaine 18-ray / 9-basis Kochen–Specker set in `ℤ⁴ ⊂ ℝ⁴` (strict Cauchy–Schwarz distinct rays, pairwise orthogonality, `2 · ∑ c_i = 9` uncolorability) |

## Claim status lifecycle

Every claim in `problems/<slug>/claims/` carries an explicit status tag:

- `conjectured`: proposed statement, not yet tested
- `tested`: survived exact computational small-case / counterexample checks (`scripts/`)
- `informal`: a derivation or proof sketch exists, not yet formalized
- `lean-verified`: compiled by Lean 4 via `./scripts/verify_lean.sh` with zero `sorry`/`admit`, zero `native_decide`, and standard axioms only
- `refuted`: counterexample found and recorded in `scripts/` + `NOTES.md`

## Structure

```text
├── README.md
├── LICENSE                     # MIT
├── lean-toolchain              # Pinned Lean 4 version (v4.19.0)
├── lakefile.toml               # Lake project config (SchneewolfPhysics, zero dependencies)
├── SchneewolfPhysics.lean      # Root library importing all verified modules
├── SchneewolfPhysics/          # Formalized Lean 4 modules
│   ├── Basic.lean
│   └── Quantum/
│       ├── BellCHSH.lean
│       ├── TsirelsonAlgebra.lean
│       ├── QSqrt2.lean
│       ├── TsirelsonWitness.lean
│       └── Contextuality.lean
├── problems/                   # Theoretical physics investigations
│   ├── TEMPLATE/               # Starter layout: README, NOTES, claims/
│   └── quantum-contextuality/  # README, NOTES, claims/C1–C4, scripts/verify.py
└── scripts/                    # Verification gate and source/axiom policy checks
    ├── verify_lean.sh
    ├── build_lean.py
    ├── check_lean_sources.py
    ├── lean_modules.py
    └── axiom_headlines.txt
```

## Reproduce / verify

Requires Lean 4 via `elan` (toolchain `v4.19.0` pinned in `lean-toolchain`) and Python 3 (stdlib only).

```bash
# 1. Exact computational verification (zero floats, Python stdlib only)
python3 problems/quantum-contextuality/scripts/verify.py

# 2. Full zero-trust Lean 4 build + source policy + kernel axiom audit
./scripts/verify_lean.sh
```

`./scripts/verify_lean.sh` enforces:
1. Clean `lake build` of every module in `SchneewolfPhysics/`.
2. Zero `sorry`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `implemented_by`, or `extern` tokens.
3. Every theorem referenced in `problems/*/claims/*.md` is explicitly audited in `scripts/axiom_headlines.txt`.
4. Zero custom axioms declared anywhere in `SchneewolfPhysics.*`, and every headline theorem depends solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Candidate next investigations

Natural next targets that fit the exact-algebraic, Mathlib-free Lean 4 style:
- **Standard Model gauge anomaly cancellation:** exact Diophantine/cubic equations for `SU(3) × SU(2) × U(1)` hypercharge cancellation across a generation of chiral fermions (plus uniqueness up to scaling / right-handed neutrino freedom).
- **Special relativity & causal structure:** Lorentz group `O(1,3)` algebra, invariance of the Minkowski interval, exact light-cone causal order transitivity, and Einstein velocity-addition groupoid.
- **Noether's theorem & discrete symplectic mechanics:** exact invariance of symplectic 2-forms under Störmer–Verlet / leapfrog integrators and conservation laws on finite-dimensional Hamiltonian systems.
- **Quantum error correction & stabilizer codes:** exact Pauli stabilizer algebra over `𝔽₂^{2n}`, Shor 9-qubit and Steane `[[7,1,3]]` code distance/error-correction proofs.
