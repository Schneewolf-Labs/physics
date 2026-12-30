# Claim C3 — Exact 2-Qubit Quantum Witness Over `ℚ[√2]`

- **Status:** `lean-verified`
- **Lean Modules:**
  - [`SchneewolfPhysics/Quantum/QSqrt2.lean`](../../../SchneewolfPhysics/Quantum/QSqrt2.lean)
  - [`SchneewolfPhysics/Quantum/TsirelsonWitness.lean`](../../../SchneewolfPhysics/Quantum/TsirelsonWitness.lean)
- **Computational Script:** [`scripts/verify.py`](../scripts/verify.py) (Part C)

## Statement

Over the exact Mathlib-free ordered commutative ring `QSqrt2 = ℚ[√2]` (`OrderedCommRing QSqrt2`, with every square non-negative via `QSqrt2.nonneg_sq`):

- Equip `Mat4 := Fin 4 → Fin 4 → QSqrt2` with `StarAlg Mat4` (matrix transpose as `star`).
- Instantiate `witnessObs : CHSHObservables Mat4` with the 2-qubit observables:
  $$A_0 = Z \otimes I,\quad A_1 = X \otimes I,\quad B_0 = I \otimes \frac{Z + X}{\sqrt{2}},\quad B_1 = I \otimes \frac{Z - X}{\sqrt{2}}.$$
- Instantiate `omegaPhiPlus : PositiveState Mat4 QSqrt2` for the maximally entangled Bell state `phiPlus` (`|Φ⁺⟩ = (1/√2, 0, 0, 1/√2)`), with positivity proved algebraically for all `M : Mat4` via `⟨Φ⁺|MᵀM|Φ⁺⟩ = ∑_{k=0}^3 (M|Φ⁺⟩)_k² ≥ 0`.

Then:
1. **Exact eigenvector:** `S |Φ⁺⟩ = 2√2 |Φ⁺⟩`.
2. **Exact expectation:** `omegaPhiPlus.ω witnessObs.S = QSqrt2.twoSqrt2` (`2√2`).
3. **Zero-slack saturation of C2:** `ω(S)² = 8` (`OrderedCommRing.eightK`), matching the universal upper bound `tsirelson_expectation_sq_bound` with zero slack.
4. **Strict Bell violation of C1:** `4 < ω(S)²` in `QSqrt2`, strictly exceeding the classical LHV ceiling `E[S]² ≤ 4`.
5. **Exact SOS optimality certificate:** All three C2 sum-of-squares operators (`P_A = {A0, A1}`, `P_B = {B0, B1}`, and `N = [A0, A1] - [B0, B1]`) annihilate `|Φ⁺⟩`.

## Verified Lean 4 Headlines

- `SchneewolfPhysics.Quantum.QSqrt2.nonneg_sq` — axioms: `[propext, Quot.sound]`
- `SchneewolfPhysics.Quantum.tsirelson_witness_eigenvector` — axioms: `[Quot.sound, propext]`
- `SchneewolfPhysics.Quantum.tsirelson_witness_expectation` — axioms: `[Quot.sound, propext, Classical.choice]`
- `SchneewolfPhysics.Quantum.tsirelson_witness_sq_eq_eight` — axioms: `[Quot.sound, propext, Classical.choice]`
- `SchneewolfPhysics.Quantum.tsirelson_witness_violates_bell` — axioms: `[propext, Quot.sound, Classical.choice]`
- `SchneewolfPhysics.Quantum.tsirelson_witness_annihilates_sos` — axioms: `[Quot.sound, propext]`

## Proof Sketch

Exact rational arithmetic is built via a `Quot` quotient `Q` over `Int × Nat`, avoiding `gcd` normalization in ring axioms; `QSqrt2` is ordered algebraically via `a² ≤ 2b²` / `2b² ≤ a²`. For `Mat4`, all 12 `CHSHObservables` identities and closed forms of `S`, `P_A`, `P_B`, and `N` reduce via a 9-constant micro-table over `{0, ±1, ±1/√2, ±1/2, ±√2}`, avoiding unreduced-denominator blowup and floating-point approximations entirely.
