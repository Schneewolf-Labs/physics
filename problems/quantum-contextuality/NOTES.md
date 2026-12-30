# Lab Notebook — `quantum-contextuality`

Live log of design decisions, exact algebraic tricks, obstructions encountered, and verification receipts.

---

## 2026-12-30 — Initial Investigation & Architecture

### Key Mathematical & Formalization Decisions

1. **Zero-Mathlib, Zero-Float Integer SOS Proof of Tsirelson's Bound (C2):**
   - Standard textbook proofs of Tsirelson's bound either work in finite-dimensional Hilbert space (requiring spectral theory / operator norms) or invoke `√2` in the SOS decomposition `2√2·1 - S = (1/√2)((A_0 - (B_0+B_1)/√2)² + ...)`.
   - Instead, we formalize **Landau's identity** (`S² = 4·1 - [A_0, A_1][B_0, B_1]`) followed by a **pure integer Hermitian sum-of-squares** in any unital associative *-algebra:
     $$2(8\cdot 1 - S^2) = P_A^* P_A + P_B^* P_B + N^* N$$
     where `P_A = A_0 A_1 + A_1 A_0`, `P_B = B_0 B_1 + B_1 B_0`, and `N = [A_0, A_1] - [B_0, B_1]`.
   - Why this is strictly better:
     - **Dimension-independent:** holds in *any* unital *-algebra (including infinite-dimensional `B(ℋ)` and von Neumann / C*-algebras, directly covering Tsirelson's quantum commuting model `C_qc`).
     - **Zero division, zero square roots, pure integer coefficients:** requires only an `OrderedCommRing K` with `0 ≤ x + x → 0 ≤ x` (`ℤ`, `ℚ`, `ℚ[√2]`, `ℝ`).
     - **Minimal axiom footprint:** `landau_identity` and `cauchy_schwarz_self_adjoint` use `[]` (zero axioms!); `tsirelson_sos_identity`, `tsirelson_operator_sq_bound`, and `tsirelson_expectation_sq_bound` use only `[propext]`.

2. **Exact Ordered Commutative Ring `QSqrt2 = ℚ[√2]` without Mathlib (C3):**
   - Defined `Q := Quot qRel` over `QRaw (num : Int, denPred : Nat)` (`num / (denPred + 1)`). Avoids `gcd` normalization in ring axioms so `ac_rfl` closes associativity/commutativity/distributivity in a few lines.
   - Ordered `QSqrt2` via the exact algebraic characterization of `a + b√2 ≥ 0`:
     - `(b ≥ 0 ∧ (a ≥ 0 ∨ a² ≤ 2b²)) ∨ (b ≤ 0 ∧ a ≥ 0 ∧ 2b² ≤ a²)`.
   - Proved closure under addition (`nonneg_add`) completely algebraically without needing irrationality of `√2` or `Real`, using Cauchy–Schwarz-style squared-sum lemmas `two_sq_add_le`, `sq_add_le_two`, `two_sq_add_lt`, `sq_add_lt_two`.
   - Proved `QSqrt2.nonneg_sq : ∀ x, nonneg (mul x x)` directly via the identity `(x + y)² - 4xy = (x - y)²` applied to `x = a²`, `y = 2b²`.

3. **Concrete 2-Qubit Witness & Zero-Slack Optimality Certificate (C3):**
   - Instantiated `StarAlg Mat4` (`Fin 4 → Fin 4 → QSqrt2`, transpose as `star`), `CHSHObservables Mat4` (`witnessObs`), and `PositiveState Mat4 QSqrt2` (`omegaPhiPlus`).
   - Positivity of `omegaPhiPlus` is proved for *all* `M : Mat4` via the exact matrix-vector identity `⟨Φ⁺|MᵀM|Φ⁺⟩ = ∑_{k=0}^3 (M|Φ⁺⟩)_k² ≥ 0`.
   - Proved `S|Φ⁺⟩ = 2√2|Φ⁺⟩` (`tsirelson_witness_eigenvector`), `ω(S) = 2√2`, `ω(S)² = 8` (exact zero-slack saturation of C2), `4 < ω(S)²` (strict violation of C1), and exact annihilation of all three SOS operators `P_A`, `P_B`, `N` on `|Φ⁺⟩`.

4. **State-Independent Contextuality (C4):**
   - **C4a (Peres–Mermin):** Explicit `4 × 4` two-qubit Pauli tensor products over `ℤ[i]`. Kernel `decide` verifies Hermiticity, involution, row/column commutation, and all 6 operator products `(+,+,+,+,+,-)`. The parity impossibility theorem `peres_mermin_no_noncontextual_assignment` holds for *any* integer assignment `v : Fin 3 → Fin 3 → Int` (even without restricting `v` to `{-1, +1}`).
   - **C4b (Cabello–Estebaranz–García-Alcaine 1996):** 18 explicit integer rays in `ℤ⁴ ⊂ ℝ⁴` and 9 tetrads. Kernel `decide` proves every vector is nonzero, every pair of rays is projectively distinct via strict Cauchy–Schwarz `(u·v)² < (u·u)(v·v)`, and every tetrad is pairwise orthogonal. Uncolorability (`kochen_specker_18_uncolorable`) holds for *any* integer coloring `c : Fin 18 → Int` summing to `1` on each of the 9 bases (`2 · ∑ c_i = 9`, contradiction by `omega`).

---

### Obstructions & Fixes Encountered

1. **Lean 4.19 Kernel Blowup on Unreduced `QRaw` Denominators in `Mat4` Multiplication:**
   - Calling `qsqrt2_eq_of_raw rfl rfl` directly on raw 4-term matrix products of `matB0` (`1/√2 = ⟨0, 1/2⟩`) caused `Q.addRaw` to multiply unreduced denominators (`4⁴ = 256`), hitting the 200k heartbeat limit in `isDefEq`.
   - **Fix:** Proved a tiny 25-lemma micro-table of exact identities over the 9 concrete constants `{0, ±1, ±1/√2, ±1/2, ±√2}` (each verified in `< 1 ms` via `qsqrt2_eq_of_raw rfl rfl`), then let `simp only [...]` simplify all `4 × 4` matrix products cleanly in milliseconds.

2. **Lean 4.19 Compiler `_elambda_1` Axiom Trap on `def omegaPhiPlus`:**
   - Our zero-trust audit (`scripts/verify_lean.sh`) caught `custom axiom declared: SchneewolfPhysics.Quantum.omegaPhiPlus._elambda_1` when `omegaPhiPlus` was declared as a computable `def` (Lean's code generator lifts erased lambdas touching `Quot.lift`/`Prop`-bearing structures into internal `_elambda` stubs).
   - **Fix:** Changed `def omegaPhiPlus` to `noncomputable def omegaPhiPlus`. Zero kernel change, zero `_elambda` axioms, full `./scripts/verify_lean.sh` gate passes cleanly.

3. **Dead Ends Avoided:**
   - Avoided `List.foldl`/`List.map` in computable `def`s (known to trigger Lean compiler `_spec_1` axioms) by using explicit 4-term sums `sum4` / `sum4G`.
   - Avoided `native_decide` everywhere; all finite checks use kernel `decide` or explicit `match`/`simp`.

---

### Verification Receipts

- **Computational check (`problems/quantum-contextuality/scripts/verify.py`):**
  - Part A (C1): all 16 deterministic strategies satisfy `S ∈ {-2, +2}`; 500 exact rational mixtures satisfy `|E[S]| ≤ 2`.
  - Part B (C2): exact symbolic free *-algebra verification of Landau's identity and `2(8 - S²) = P_A* P_A + P_B* P_B + N* N`.
  - Part C (C3): exact `ℚ[√2]` 2-qubit witness gives `⟨Φ⁺|S|Φ⁺⟩ = 2√2`, `⟨S²⟩ = 8`, and `P_A|Φ⁺⟩ = P_B|Φ⁺⟩ = N|Φ⁺⟩ = 0`.
  - Part D1 (C4a): all 9 Peres–Mermin `ℤ[i]` matrices Hermitian involutions, contexts commute, products `(+,+,+,+,+,-)`, `0/512` valid noncontextual assignments.
  - Part D2 (C4b): 18 nonzero projectively distinct rays in `ℤ⁴`, 9 orthogonal bases, uniform degree 2, uncolorable, and minimal (every 8-basis subset is colorable).
- **Lean 4.19.0 kernel gate (`./scripts/verify_lean.sh`):**
  - All 7 modules build with zero warnings, zero `sorry`/`admit`, zero custom axioms.
  - All 28 explicit headlines (1 baseline + 27 physics) audited with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
