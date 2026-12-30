/-!
# Claim C1 — Classical Bell–CHSH Local Hidden-Variable Bound

For any deterministic local hidden-variable strategy `(a0, a1, b0, b1) ∈ {-1, +1}⁴`,
the CHSH correlation functional `S = a0*b0 + a0*b1 + a1*b0 - a1*b1` satisfies
`S = ±2` (hence `S² = 4`). Consequently, for every finite probability distribution
over local hidden-variable strategies (represented exactly via non-negative integer
weights `(w_i, λ_i)` with total weight `W`, covering all rational mixtures `p_i = w_i / W`),
the expected CHSH value satisfies `|E[S]| ≤ 2`, i.e. `E[S]² ≤ 4`.
-/

namespace SchneewolfPhysics.Quantum

/-- A dichotomic outcome in `{-1, +1}`. -/
def IsPM1 (x : Int) : Prop := x = 1 ∨ x = -1

/-- A deterministic local hidden-variable strategy assigning outcomes to
    Alice's two settings `(a0, a1)` and Bob's two settings `(b0, b1)`. -/
structure LocalStrategy where
  a0 : Int
  a1 : Int
  b0 : Int
  b1 : Int

/-- Every measurement setting returns an outcome in `{-1, +1}`. -/
def ValidStrategy (s : LocalStrategy) : Prop :=
  IsPM1 s.a0 ∧ IsPM1 s.a1 ∧ IsPM1 s.b0 ∧ IsPM1 s.b1

/-- The CHSH combination for a single deterministic strategy. -/
def chshDet (s : LocalStrategy) : Int :=
  s.a0 * s.b0 + s.a0 * s.b1 + s.a1 * s.b0 - s.a1 * s.b1

/-- Every valid deterministic local strategy achieves `chshDet s = 2` or `-2`. -/
theorem chshDet_eq_pm2 {s : LocalStrategy} (hv : ValidStrategy s) :
    chshDet s = 2 ∨ chshDet s = -2 := by
  rcases hv with ⟨ha0, ha1, hb0, hb1⟩
  rcases ha0 with h0 | h0 <;> rcases ha1 with h1 | h1 <;>
    rcases hb0 with h2 | h2 <;> rcases hb1 with h3 | h3 <;>
    simp [chshDet, h0, h1, h2, h3]

/-- Every valid deterministic local strategy satisfies `(chshDet s)^2 = 4`. -/
theorem chshDet_sq_eq_four {s : LocalStrategy} (hv : ValidStrategy s) :
    chshDet s * chshDet s = 4 := by
  rcases chshDet_eq_pm2 hv with h | h <;> simp [h]

/-- Every valid deterministic local strategy satisfies `-2 ≤ chshDet s ≤ 2`. -/
theorem chshDet_bounds {s : LocalStrategy} (hv : ValidStrategy s) :
    -2 ≤ chshDet s ∧ chshDet s ≤ 2 := by
  rcases chshDet_eq_pm2 hv with h | h <;> omega

/-- Total unnormalized weight of a finite local hidden-variable mixture. -/
def totalWeight : List (Nat × LocalStrategy) → Nat
  | [] => 0
  | (w, _) :: rest => w + totalWeight rest

/-- Unnormalized weighted CHSH sum `∑_i w_i * chshDet(λ_i)`. -/
def lhvCHSH : List (Nat × LocalStrategy) → Int
  | [] => 0
  | (w, s) :: rest => (w : Int) * chshDet s + lhvCHSH rest

/-- All strategies in the support of a finite LHV mixture are valid. -/
def ValidMixture : List (Nat × LocalStrategy) → Prop
  | [] => True
  | (_, s) :: rest => ValidStrategy s ∧ ValidMixture rest

/-- **C1a (Classical Bell–CHSH Inequality):**
    For any finite local hidden-variable mixture `μ` with total weight `W`,
    `-2W ≤ ∑ w_i S(λ_i) ≤ 2W` (equivalently `-2 ≤ E[S] ≤ 2` when `W > 0`). -/
theorem lhv_chsh_bound {μ : List (Nat × LocalStrategy)} (hm : ValidMixture μ) :
    -2 * (totalWeight μ : Int) ≤ lhvCHSH μ ∧ lhvCHSH μ ≤ 2 * (totalWeight μ : Int) := by
  induction μ with
  | nil =>
    simp [totalWeight, lhvCHSH]
  | cons hd tl ih =>
    rcases hd with ⟨w, s⟩
    rcases hm with ⟨hs, htl⟩
    rcases ih htl with ⟨hlo, hhi⟩
    rcases chshDet_bounds hs with ⟨slo, shi⟩
    have hw : (0 : Int) ≤ (w : Int) := by omega
    have hmul_lo : -2 * (w : Int) ≤ (w : Int) * chshDet s := by
      have h1 : (w : Int) * (-2) ≤ (w : Int) * chshDet s :=
        Int.mul_le_mul_of_nonneg_left slo hw
      omega
    have hmul_hi : (w : Int) * chshDet s ≤ 2 * (w : Int) := by
      have h1 : (w : Int) * chshDet s ≤ (w : Int) * 2 :=
        Int.mul_le_mul_of_nonneg_left shi hw
      omega
    simp only [totalWeight, lhvCHSH, Int.natCast_add]
    constructor <;> omega

/-- Helper: if `-B ≤ x ≤ B` over `Int`, then `x * x ≤ B * B`. -/
private theorem int_sq_le_of_bounds {x B : Int} (hlo : -B ≤ x) (hhi : x ≤ B) :
    x * x ≤ B * B := by
  have h1 : 0 ≤ B - x := by omega
  have h2 : 0 ≤ B + x := by omega
  have hprod : 0 ≤ (B - x) * (B + x) := Int.mul_nonneg h1 h2
  have hexp : (B - x) * (B + x) = B * B - x * x := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have hcomm : B * x = x * B := Int.mul_comm B x
    omega
  omega

/-- **C1b (Squared Bell–CHSH Bound):**
    For any finite local hidden-variable mixture `μ` with total weight `W`,
    `(∑ w_i S(λ_i))² ≤ 4 W²` (i.e. `E[S]² ≤ 4`). -/
theorem lhv_chsh_sq_le {μ : List (Nat × LocalStrategy)} (hm : ValidMixture μ) :
    lhvCHSH μ * lhvCHSH μ ≤ 4 * (totalWeight μ : Int) * (totalWeight μ : Int) := by
  rcases lhv_chsh_bound hm with ⟨hlo, hhi⟩
  have hsq := int_sq_le_of_bounds (B := 2 * (totalWeight μ : Int)) (by omega) hhi
  have h4 : (2 * (totalWeight μ : Int)) * (2 * (totalWeight μ : Int)) =
      4 * (totalWeight μ : Int) * (totalWeight μ : Int) := by
    have h1 : (2 : Int) * (totalWeight μ : Int) = (totalWeight μ : Int) + (totalWeight μ : Int) := by omega
    rw [Int.mul_assoc, Int.mul_left_comm (totalWeight μ : Int) 2 (totalWeight μ : Int)]
    rw [← Int.mul_assoc, ← Int.mul_assoc]
    rfl
  omega

end SchneewolfPhysics.Quantum
