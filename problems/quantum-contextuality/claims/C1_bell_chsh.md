# Claim C1 — Classical Bell–CHSH Local Hidden-Variable Bound

- **Status:** `lean-verified`
- **Lean Module:** [`SchneewolfPhysics/Quantum/BellCHSH.lean`](../../../SchneewolfPhysics/Quantum/BellCHSH.lean)
- **Computational Script:** [`scripts/verify.py`](../scripts/verify.py) (Part A)

## Statement

Let `s : LocalStrategy` assign deterministic dichotomic outcomes `a0, a1, b0, b1 ∈ {-1, +1}` (`ValidStrategy s`), and define the CHSH correlation functional:
$$S(s) = a_0 b_0 + a_0 b_1 + a_1 b_0 - a_1 b_1.$$

1. **Deterministic ceiling:** Every valid deterministic strategy achieves `chshDet s = 2 ∨ chshDet s = -2` (hence `(chshDet s)² = 4` and `-2 ≤ chshDet s ≤ 2`).
2. **Finite LHV mixture bound:** For any finite local hidden-variable mixture `μ : List (Nat × LocalStrategy)` with total weight `W = totalWeight μ` and all strategies valid (`ValidMixture μ`),
   $$-2W \le \sum_{(w, \lambda) \in \mu} w\, S(\lambda) \le 2W \qquad\text{and}\qquad \left(\sum_{(w, \lambda) \in \mu} w\, S(\lambda)\right)^2 \le 4W^2.$$
   For any normalized rational probability distribution (`W > 0`, `p_i = w_i / W`), this gives `|E[S]| ≤ 2` and `E[S]² ≤ 4`.

## Verified Lean 4 Headlines

- `SchneewolfPhysics.Quantum.chshDet_eq_pm2` — axioms: `[propext]`
- `SchneewolfPhysics.Quantum.chshDet_sq_eq_four` — axioms: `[propext]`
- `SchneewolfPhysics.Quantum.chshDet_bounds` — axioms: `[propext, Classical.choice, Quot.sound]`
- `SchneewolfPhysics.Quantum.lhv_chsh_bound` — axioms: `[propext, Classical.choice, Quot.sound]`
- `SchneewolfPhysics.Quantum.lhv_chsh_sq_le` — axioms: `[propext, Classical.choice, Quot.sound]`

## Proof Sketch

Case split over the `2⁴ = 16` deterministic assignments in `{-1, +1}⁴` proves `chshDet s = ±2`. Structural induction on the finite weighted mixture `μ` establishes `-2W ≤ lhvCHSH μ ≤ 2W`, and the identity `(2W - x)(2W + x) = 4W² - x² ≥ 0` over `Int` yields `lhvCHSH μ * lhvCHSH μ ≤ 4 W²` without division.
