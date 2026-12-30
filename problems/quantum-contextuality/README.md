# Quantum Nonlocality, Tsirelson's Bound, and State-Independent Contextuality

**Status:** All four claims (`C1`, `C2`, `C3`, `C4`) are **`lean-verified`** (27 physics headline theorems across 5 Mathlib-free Lean 4.19.0 modules, standard axioms only, zero `sorry`/`admit`, zero `native_decide`).

## Problem Statement

Formalize from first principles — with zero external libraries and zero floating-point arithmetic — the four foundational pillars separating classical local noncontextual hidden-variable theories from quantum mechanics:

1. **Classical Bell–CHSH ceiling (`C1`):** Any local hidden-variable (LHV) theory assigning dichotomic outcomes `a_0, a_1, b_0, b_1 ∈ {-1, +1}` satisfies `|E[S]| ≤ 2`, equivalently `E[S]² ≤ 4`, where `S = A_0 B_0 + A_0 B_1 + A_1 B_0 - A_1 B_1`.
2. **Universal quantum ceiling — Tsirelson's bound (`C2`):** For *any* unital associative *-algebra `A` (covering arbitrary finite- or infinite-dimensional Hilbert spaces `B(ℋ)` and C*-algebras), any four self-adjoint involutions `A_0, A_1, B_0, B_1` with `[A_i, B_j] = 0`, and any positive normalized state `ω : A → K`,
   $$\omega(S)^2 \le \omega(S^2) \le 8 \qquad (\text{i.e. } |\omega(S)| \le 2\sqrt{2}).$$
3. **Exact quantum tightness & Bell violation (`C3`):** Construct an explicit 2-qubit witness over the exact ordered ring `ℚ[√2]` (`A_0 = Z ⊗ I`, `A_1 = X ⊗ I`, `B_0 = I ⊗ (Z+X)/√2`, `B_1 = I ⊗ (Z-X)/√2`, `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2`), prove `ω(S) = 2√2` and `4 < ω(S)² = 8` (exact zero-slack saturation of `C2` and strict violation of `C1`), and verify that all three sum-of-squares certificate operators annihilate `|Φ⁺⟩`.
4. **State-independent contextuality (`C4`):** Even without Bell inequalities or entangled states, quantum mechanics rules out noncontextual hidden variables in dimension `d ≥ 4`:
   - **C4a (Peres–Mermin Magic Square):** 9 two-qubit Pauli observables over `ℤ[i]` forming 6 commuting contexts whose operator products `(+,+,+,+,+,-)` admit no noncontextual assignment.
   - **C4b (Cabello–Estebaranz–García-Alcaine 18-Vector Kochen–Specker Theorem):** 18 projectively distinct integer rays in `ℤ⁴ ⊂ ℝ⁴` arranged in 9 mutually orthogonal bases (each ray in exactly 2 bases) admitting no noncontextual `{0,1}` coloring (`2 · ∑ c_i = 9`).

## Claims & Status

| Claim | File | Status | Lean Module |
|-------|------|--------|-------------|
| **C1** Classical Bell–CHSH LHV bound (`E[S]² ≤ 4`) | [C1_bell_chsh.md](claims/C1_bell_chsh.md) | `lean-verified` | [`BellCHSH.lean`](../../SchneewolfPhysics/Quantum/BellCHSH.lean) |
| **C2** Universal *-algebra Tsirelson bound (`ω(S)² ≤ 8`) | [C2_tsirelson_algebra.md](claims/C2_tsirelson_algebra.md) | `lean-verified` | [`TsirelsonAlgebra.lean`](../../SchneewolfPhysics/Quantum/TsirelsonAlgebra.lean) |
| **C3** Exact 2-qubit `ℚ[√2]` witness (`ω(S) = 2√2`, `4 < 8`) | [C3_tsirelson_witness.md](claims/C3_tsirelson_witness.md) | `lean-verified` | [`QSqrt2.lean`](../../SchneewolfPhysics/Quantum/QSqrt2.lean), [`TsirelsonWitness.lean`](../../SchneewolfPhysics/Quantum/TsirelsonWitness.lean) |
| **C4** State-independent contextuality (Peres–Mermin & 18-ray KS) | [C4_contextuality.md](claims/C4_contextuality.md) | `lean-verified` | [`Contextuality.lean`](../../SchneewolfPhysics/Quantum/Contextuality.lean) |

## Verification

```bash
python3 problems/quantum-contextuality/scripts/verify.py
./scripts/verify_lean.sh
```
