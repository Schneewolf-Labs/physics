# Claim C2 — Universal Dimension-Independent Algebraic Tsirelson Bound

- **Status:** `lean-verified`
- **Lean Module:** [`SchneewolfPhysics/Quantum/TsirelsonAlgebra.lean`](../../../SchneewolfPhysics/Quantum/TsirelsonAlgebra.lean)
- **Computational Script:** [`scripts/verify.py`](../scripts/verify.py) (Part B)

## Statement

Let `A` be **any** unital associative *-algebra (`StarAlg A`, capturing finite- or infinite-dimensional Hilbert space operator algebras `B(ℋ)` and C*-algebras), and let `O : CHSHObservables A` be four self-adjoint involutions `A0, A1, B0, B1` (`X* = X`, `X² = 1`) satisfying spacelike commutation `[A_i, B_j] = 0`. Define the CHSH operator `O.S = A0 B0 + A0 B1 + A1 B0 - A1 B1`, the anticommutators `O.antiA = A0 A1 + A1 A0` and `O.antiB = B0 B1 + B1 B0`, and the commutator difference `O.diffComm = [A0, A1] - [B0, B1]`.

1. **Landau's identity:**
   $$S^2 = 4\cdot 1 - [A_0, A_1][B_0, B_1].$$
2. **Exact integer Hermitian sum-of-squares (SOS) identity:**
   $$2(8\cdot 1 - S^2) = P_A^* P_A + P_B^* P_B + N^* N.$$
3. **Cauchy–Schwarz for self-adjoint observables:** For any `OrderedCommRing K` without 2-torsion (`0 ≤ x + x → 0 ≤ x`) and any positive normalized `K`-linear state `st : PositiveState A K`, every self-adjoint `X = X*` satisfies `st.ω X * st.ω X ≤ st.ω (X * X)`.
4. **Universal Tsirelson bound:** For every `st : PositiveState A K` and every `O : CHSHObservables A`,
   $$\omega(S)^2 \le \omega(S^2) \le 8 \qquad(\text{i.e. } |\omega(S)| \le 2\sqrt{2}).$$

## Verified Lean 4 Headlines

- `SchneewolfPhysics.Quantum.CHSHObservables.landau_identity` — axioms: `[]`
- `SchneewolfPhysics.Quantum.CHSHObservables.tsirelson_sos_identity` — axioms: `[propext]`
- `SchneewolfPhysics.Quantum.PositiveState.cauchy_schwarz_self_adjoint` — axioms: `[]`
- `SchneewolfPhysics.Quantum.PositiveState.tsirelson_operator_sq_bound` — axioms: `[propext]`
- `SchneewolfPhysics.Quantum.PositiveState.tsirelson_expectation_sq_bound` — axioms: `[propext]`

## Proof Sketch

Factor `S = A0(B0 + B1) + A1(B0 - B1)` and expand `S²` using `A_i² = B_j² = 1` and `[A_i, B_j] = 0` to obtain Landau's identity. Using `antiA² = commA² + 4·1`, `antiB² = commB² + 4·1`, and `diffComm* · diffComm = -commA² - commB² + 2·commA·commB`, the three Hermitian squares sum identically to `8·1 + 2·commA·commB = 2(8·1 - S²)`. Applying `st.pos` to each square and dividing by `2` via `le_of_double_nonneg` gives `ω(S²) ≤ 8`; combining with `cauchy_schwarz_self_adjoint` on `X = S` yields `ω(S)² ≤ 8`.
