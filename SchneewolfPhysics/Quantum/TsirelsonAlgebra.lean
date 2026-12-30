/-!
# Claim C2 — Universal Dimension-Independent Algebraic Tsirelson Bound

We formalize Tsirelson's bound (`ω(S)² ≤ 8`, i.e., `|ω(S)| ≤ 2√2`) in complete
generality for ANY unital associative *-algebra `A` (finite- or infinite-dimensional
operator algebras, including all Hilbert spaces `B(ℋ)` and C*-algebras) and ANY
positive normalized state `ω : A → K` taking values in an ordered commutative ring `K`
without 2-torsion (`0 ≤ x + x → 0 ≤ x`, e.g. `ℤ`, `ℚ`, `ℚ[√2]`, `ℝ`).

Key algebraic results (zero square roots, zero division, pure integer coefficients):
1. **Landau's Identity (`landau_identity`):**
   `S² = 4·1 - [A0, A1]·[B0, B1]`
2. **Exact Integer Hermitian Sum-of-Squares Identity (`tsirelson_sos_identity`):**
   `2·(8·1 - S²) = P_A*·P_A + P_B*·P_B + N*·N`,
   where `P_A = A0 A1 + A1 A0`, `P_B = B0 B1 + B1 B0`, `N = [A0, A1] - [B0, B1]`.
3. **Cauchy–Schwarz for Self-Adjoint Observables (`cauchy_schwarz_self_adjoint`):**
   `ω(X)² ≤ ω(X²)` (from `ω((X - ω(X)·1)* (X - ω(X)·1)) ≥ 0`).
4. **Universal Tsirelson Bound (`tsirelson_operator_sq_bound`, `tsirelson_expectation_sq_bound`):**
   `ω(S)² ≤ ω(S²) ≤ 8`.
-/

namespace SchneewolfPhysics.Quantum

/-- A unital associative *-ring (captures all operator algebras `B(ℋ)` and C*-algebras). -/
class StarAlg (A : Type u) where
  zero : A
  one : A
  add : A → A → A
  neg : A → A
  mul : A → A → A
  star : A → A
  add_assoc : ∀ a b c : A, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : A, add a b = add b a
  zero_add : ∀ a : A, add zero a = a
  add_neg_cancel : ∀ a : A, add a (neg a) = zero
  mul_assoc : ∀ a b c : A, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : A, mul one a = a
  mul_one : ∀ a : A, mul a one = a
  left_distrib : ∀ a b c : A, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : A, mul (add a b) c = add (mul a c) (mul b c)
  star_add : ∀ a b : A, star (add a b) = add (star a) (star b)
  star_neg : ∀ a : A, star (neg a) = neg (star a)
  star_mul : ∀ a b : A, star (mul a b) = mul (star b) (star a)
  star_one : star one = one
  star_star : ∀ a : A, star (star a) = a

namespace StarAlg

variable {A : Type u} [StarAlg A]

def sub (a b : A) : A := add a (neg b)
def two1 : A := add one one
def four1 : A := add two1 two1
def eight1 : A := add four1 four1

theorem add_zero (a : A) : add a zero = a := by
  rw [add_comm, zero_add]

theorem neg_add_cancel (a : A) : add (neg a) a = zero := by
  rw [add_comm, add_neg_cancel]

theorem add_left_cancel {a b c : A} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem eq_neg_of_add_eq_zero {a b : A} (h : add a b = zero) : b = neg a :=
  add_left_cancel (h.trans (add_neg_cancel a).symm)

theorem neg_zero : neg (zero : A) = zero :=
  (eq_neg_of_add_eq_zero (zero_add (zero : A))).symm

theorem neg_neg (a : A) : neg (neg a) = a :=
  (eq_neg_of_add_eq_zero (neg_add_cancel a)).symm

theorem neg_add (a b : A) : neg (add a b) = add (neg a) (neg b) := by
  symm
  apply eq_neg_of_add_eq_zero
  calc add (add a b) (add (neg a) (neg b))
      = add a (add b (add (neg a) (neg b))) := add_assoc _ _ _
    _ = add a (add (add b (neg a)) (neg b)) := by rw [add_assoc]
    _ = add a (add (add (neg a) b) (neg b)) := by rw [add_comm b (neg a)]
    _ = add a (add (neg a) (add b (neg b))) := by rw [add_assoc]
    _ = add a (add (neg a) zero) := by rw [add_neg_cancel]
    _ = add a (neg a) := by rw [add_zero]
    _ = zero := add_neg_cancel _

theorem mul_zero (a : A) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : A) : mul zero a = zero := by
  have h : add (mul zero a) (mul zero a) = add (mul zero a) zero := by
    rw [← right_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem mul_neg (a b : A) : mul a (neg b) = neg (mul a b) := by
  apply eq_neg_of_add_eq_zero
  rw [← left_distrib, add_neg_cancel, mul_zero]

theorem neg_mul (a b : A) : mul (neg a) b = neg (mul a b) := by
  apply eq_neg_of_add_eq_zero
  rw [← right_distrib, add_neg_cancel, zero_mul]

theorem neg_mul_neg (a b : A) : mul (neg a) (neg b) = mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem add_sub_cancel (a b : A) : add (sub a b) b = a := by
  rw [sub, add_assoc, neg_add_cancel, add_zero]

theorem sub_add_cancel (a b : A) : sub (add a b) b = a := by
  rw [sub, add_assoc, add_neg_cancel, add_zero]

theorem sub_self (a : A) : sub a a = zero :=
  add_neg_cancel a

theorem neg_sub (a b : A) : neg (sub a b) = sub b a := by
  rw [sub, neg_add, neg_neg, add_comm, sub]

theorem left_distrib_sub (a b c : A) : mul a (sub b c) = sub (mul a b) (mul a c) := by
  rw [sub, left_distrib, mul_neg, sub]

theorem right_distrib_sub (a b c : A) : mul (sub a b) c = sub (mul a c) (mul b c) := by
  rw [sub, right_distrib, neg_mul, sub]

theorem star_sub (a b : A) : star (sub a b) = sub (star a) (star b) := by
  rw [sub, star_add, star_neg, sub]

theorem add_right_comm (a b c : A) : add (add a b) c = add (add a c) b := by
  rw [add_assoc, add_comm b c, ← add_assoc]

theorem add_add_add_comm (a b c d : A) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc]

end StarAlg

open StarAlg

/-- Four dichotomic observables `(A0, A1, B0, B1)` in a unital *-algebra satisfying
    Hermiticity, involution (`X² = 1`), and spacelike commutation (`[A_i, B_j] = 0`). -/
structure CHSHObservables (A : Type u) [StarAlg A] where
  A0 : A
  A1 : A
  B0 : A
  B1 : A
  star_A0 : star A0 = A0
  star_A1 : star A1 = A1
  star_B0 : star B0 = B0
  star_B1 : star B1 = B1
  A0_sq : mul A0 A0 = one
  A1_sq : mul A1 A1 = one
  B0_sq : mul B0 B0 = one
  B1_sq : mul B1 B1 = one
  comm_00 : mul A0 B0 = mul B0 A0
  comm_01 : mul A0 B1 = mul B1 A0
  comm_10 : mul A1 B0 = mul B0 A1
  comm_11 : mul A1 B1 = mul B1 A1

namespace CHSHObservables

variable {A : Type u} [StarAlg A] (O : CHSHObservables A)

/-- The CHSH Bell operator `S = A0 B0 + A0 B1 + A1 B0 - A1 B1`. -/
def S : A :=
  sub (add (add (mul O.A0 O.B0) (mul O.A0 O.B1)) (mul O.A1 O.B0)) (mul O.A1 O.B1)

/-- Alice's commutator `C = [A0, A1] = A0 A1 - A1 A0`. -/
def commA : A := sub (mul O.A0 O.A1) (mul O.A1 O.A0)

/-- Bob's commutator `D = [B0, B1] = B0 B1 - B1 B0`. -/
def commB : A := sub (mul O.B0 O.B1) (mul O.B1 O.B0)

/-- Alice's anticommutator `P_A = A0 A1 + A1 A0`. -/
def antiA : A := add (mul O.A0 O.A1) (mul O.A1 O.A0)

/-- Bob's anticommutator `P_B = B0 B1 + B1 B0`. -/
def antiB : A := add (mul O.B0 O.B1) (mul O.B1 O.B0)

/-- The mixed commutator witness `N = [A0, A1] - [B0, B1]`. -/
def diffComm : A := sub O.commA O.commB

theorem star_S : star O.S = O.S := by
  simp only [S, star_sub, star_add, star_mul, O.star_A0, O.star_A1, O.star_B0, O.star_B1,
    ← O.comm_00, ← O.comm_01, ← O.comm_10, ← O.comm_11]

theorem star_antiA : star O.antiA = O.antiA := by
  simp only [antiA, star_add, star_mul, O.star_A0, O.star_A1, add_comm]

theorem star_antiB : star O.antiB = O.antiB := by
  simp only [antiB, star_add, star_mul, O.star_B0, O.star_B1, add_comm]

theorem star_commA : star O.commA = neg O.commA := by
  simp only [commA, star_sub, star_mul, O.star_A0, O.star_A1, neg_sub]

theorem star_commB : star O.commB = neg O.commB := by
  simp only [commB, star_sub, star_mul, O.star_B0, O.star_B1, neg_sub]

theorem star_diffComm : star O.diffComm = neg O.diffComm := by
  rw [diffComm, star_sub, O.star_commA, O.star_commB, sub, neg_neg, neg_sub, sub, add_comm]

private theorem comm_A0_Bp : mul O.A0 (add O.B0 O.B1) = mul (add O.B0 O.B1) O.A0 := by
  rw [left_distrib, right_distrib, O.comm_00, O.comm_01]

private theorem comm_A1_Bp : mul O.A1 (add O.B0 O.B1) = mul (add O.B0 O.B1) O.A1 := by
  rw [left_distrib, right_distrib, O.comm_10, O.comm_11]

private theorem comm_A0_Bm : mul O.A0 (sub O.B0 O.B1) = mul (sub O.B0 O.B1) O.A0 := by
  rw [left_distrib_sub, right_distrib_sub, O.comm_00, O.comm_01]

private theorem comm_A1_Bm : mul O.A1 (sub O.B0 O.B1) = mul (sub O.B0 O.B1) O.A1 := by
  rw [left_distrib_sub, right_distrib_sub, O.comm_10, O.comm_11]

private theorem comm_A0_B0B1 : mul O.A0 (mul O.B0 O.B1) = mul (mul O.B0 O.B1) O.A0 := by
  rw [← mul_assoc, O.comm_00, mul_assoc, O.comm_01, ← mul_assoc]

private theorem comm_A0_B1B0 : mul O.A0 (mul O.B1 O.B0) = mul (mul O.B1 O.B0) O.A0 := by
  rw [← mul_assoc, O.comm_01, mul_assoc, O.comm_00, ← mul_assoc]

private theorem comm_A1_B0B1 : mul O.A1 (mul O.B0 O.B1) = mul (mul O.B0 O.B1) O.A1 := by
  rw [← mul_assoc, O.comm_10, mul_assoc, O.comm_11, ← mul_assoc]

private theorem comm_A1_B1B0 : mul O.A1 (mul O.B1 O.B0) = mul (mul O.B1 O.B0) O.A1 := by
  rw [← mul_assoc, O.comm_11, mul_assoc, O.comm_10, ← mul_assoc]

theorem comm_commA_commB : mul O.commA O.commB = mul O.commB O.commA := by
  have h1 : ∀ x : A, mul O.A0 (mul O.B0 O.B1) = mul (mul O.B0 O.B1) O.A0 := fun _ => O.comm_A0_B0B1
  have hA0D : mul O.A0 O.commB = mul O.commB O.A0 := by
    rw [commB, left_distrib_sub, right_distrib_sub, O.comm_A0_B0B1, O.comm_A0_B1B0]
  have hA1D : mul O.A1 O.commB = mul O.commB O.A1 := by
    rw [commB, left_distrib_sub, right_distrib_sub, O.comm_A1_B0B1, O.comm_A1_B1B0]
  rw [commA, right_distrib_sub, left_distrib_sub]
  rw [mul_assoc, hA1D, ← mul_assoc, hA0D, mul_assoc]
  rw [mul_assoc O.A1 O.A0 O.commB, hA0D, ← mul_assoc O.A1 O.commB O.A0, hA1D, mul_assoc]

private theorem S_factored :
    O.S = add (mul O.A0 (add O.B0 O.B1)) (mul O.A1 (sub O.B0 O.B1)) := by
  rw [S, left_distrib, left_distrib_sub, sub, sub, add_assoc]

private theorem Bp_sq_add_Bm_sq :
    add (mul (add O.B0 O.B1) (add O.B0 O.B1)) (mul (sub O.B0 O.B1) (sub O.B0 O.B1)) = four1 := by
  have hBp : mul (add O.B0 O.B1) (add O.B0 O.B1) =
      add two1 (add (mul O.B0 O.B1) (mul O.B1 O.B0)) := by
    rw [left_distrib, right_distrib, right_distrib, O.B0_sq, O.B1_sq]
    rw [add_add_add_comm, add_comm (mul O.B1 O.B0) one]
    rw [add_add_add_comm, two1]
  have hBm : mul (sub O.B0 O.B1) (sub O.B0 O.B1) =
      sub two1 (add (mul O.B0 O.B1) (mul O.B1 O.B0)) := by
    rw [left_distrib_sub, right_distrib_sub, right_distrib_sub, O.B0_sq, O.B1_sq]
    rw [sub, sub, sub, neg_add, neg_neg]
    rw [add_add_add_comm, add_comm (neg (mul O.B1 O.B0)) one]
    rw [add_add_add_comm, two1, sub, neg_add]
  rw [hBp, hBm, sub, add_add_add_comm, add_neg_cancel, add_zero, four1]

private theorem Bp_mul_Bm : mul (add O.B0 O.B1) (sub O.B0 O.B1) = neg O.commB := by
  rw [left_distrib_sub, right_distrib, right_distrib, O.B0_sq, O.B1_sq]
  rw [sub, neg_add, add_comm (neg (mul O.B0 O.B1)) (neg one)]
  rw [add_add_add_comm, add_neg_cancel, zero_add, commB, neg_sub, sub, add_comm]

private theorem Bm_mul_Bp : mul (sub O.B0 O.B1) (add O.B0 O.B1) = O.commB := by
  rw [left_distrib, right_distrib_sub, right_distrib_sub, O.B0_sq, O.B1_sq]
  rw [sub, sub, add_comm (mul O.B0 O.B1) (neg one), add_add_add_comm, add_neg_cancel, zero_add]
  rw [add_comm, ← sub, commB]

/-- **C2a (Landau's Identity):**
    For any four dichotomic observables with `[A_i, B_j] = 0`,
    `S² = 4·1 - [A0, A1]·[B0, B1]`. -/
theorem landau_identity : mul O.S O.S = sub four1 (mul O.commA O.commB) := by
  rw [O.S_factored]
  let Bp := add O.B0 O.B1
  let Bm := sub O.B0 O.B1
  change mul (add (mul O.A0 Bp) (mul O.A1 Bm)) (add (mul O.A0 Bp) (mul O.A1 Bm)) = _
  rw [left_distrib, right_distrib, right_distrib]
  have t1 : mul (mul O.A0 Bp) (mul O.A0 Bp) = mul Bp Bp := by
    rw [mul_assoc, ← mul_assoc Bp O.A0 Bp, ← O.comm_A0_Bp, mul_assoc O.A0 Bp Bp,
        ← mul_assoc O.A0 O.A0, O.A0_sq, one_mul]
  have t4 : mul (mul O.A1 Bm) (mul O.A1 Bm) = mul Bm Bm := by
    rw [mul_assoc, ← mul_assoc Bm O.A1 Bm, ← O.comm_A1_Bm, mul_assoc O.A1 Bm Bm,
        ← mul_assoc O.A1 O.A1, O.A1_sq, one_mul]
  have t2 : mul (mul O.A0 Bp) (mul O.A1 Bm) = neg (mul (mul O.A0 O.A1) O.commB) := by
    rw [mul_assoc, ← mul_assoc Bp O.A1 Bm, ← O.comm_A1_Bp, mul_assoc O.A1 Bp Bm,
        ← mul_assoc O.A0 O.A1, O.Bp_mul_Bm, mul_neg]
  have t3 : mul (mul O.A1 Bm) (mul O.A0 Bp) = mul (mul O.A1 O.A0) O.commB := by
    rw [mul_assoc, ← mul_assoc Bm O.A0 Bp, ← O.comm_A0_Bm, mul_assoc O.A0 Bm Bp,
        ← mul_assoc O.A1 O.A0, O.Bm_mul_Bp]
  rw [t1, t2, t3, t4]
  rw [add_comm (neg (mul (mul O.A0 O.A1) O.commB)) (mul Bm Bm)]
  rw [add_add_add_comm, O.Bp_sq_add_Bm_sq]
  rw [commA, right_distrib_sub, sub, neg_sub, sub]

private theorem antiA_sq : mul O.antiA O.antiA = add (mul O.commA O.commA) four1 := by
  have hcross1 : mul (mul O.A0 O.A1) (mul O.A1 O.A0) = one := by
    rw [mul_assoc, ← mul_assoc O.A1 O.A1 O.A0, O.A1_sq, one_mul, O.A0_sq]
  have hcross2 : mul (mul O.A1 O.A0) (mul O.A0 O.A1) = one := by
    rw [mul_assoc, ← mul_assoc O.A0 O.A0 O.A1, O.A0_sq, one_mul, O.A1_sq]
  have h1 : mul O.antiA O.antiA =
      add (add (mul (mul O.A0 O.A1) (mul O.A0 O.A1)) (mul (mul O.A1 O.A0) (mul O.A1 O.A0))) two1 := by
    rw [antiA, left_distrib, right_distrib, right_distrib, hcross1, hcross2]
    rw [add_add_add_comm, add_comm one (mul (mul O.A1 O.A0) (mul O.A1 O.A0))]
    rw [add_add_add_comm, two1]
  have h2 : mul O.commA O.commA =
      sub (add (mul (mul O.A0 O.A1) (mul O.A0 O.A1)) (mul (mul O.A1 O.A0) (mul O.A1 O.A0))) two1 := by
    rw [commA, left_distrib_sub, right_distrib_sub, right_distrib_sub, hcross1, hcross2]
    rw [sub, sub, sub, neg_add, neg_neg]
    rw [add_add_add_comm, add_comm (neg one) (mul (mul O.A1 O.A0) (mul O.A1 O.A0))]
    rw [add_add_add_comm, sub, two1, neg_add]
  rw [h1, h2, four1, ← add_assoc, add_sub_cancel]

private theorem antiB_sq : mul O.antiB O.antiB = add (mul O.commB O.commB) four1 := by
  have hcross1 : mul (mul O.B0 O.B1) (mul O.B1 O.B0) = one := by
    rw [mul_assoc, ← mul_assoc O.B1 O.B1 O.B0, O.B1_sq, one_mul, O.B0_sq]
  have hcross2 : mul (mul O.B1 O.B0) (mul O.B0 O.B1) = one := by
    rw [mul_assoc, ← mul_assoc O.B0 O.B0 O.B1, O.B0_sq, one_mul, O.B1_sq]
  have h1 : mul O.antiB O.antiB =
      add (add (mul (mul O.B0 O.B1) (mul O.B0 O.B1)) (mul (mul O.B1 O.B0) (mul O.B1 O.B0))) two1 := by
    rw [antiB, left_distrib, right_distrib, right_distrib, hcross1, hcross2]
    rw [add_add_add_comm, add_comm one (mul (mul O.B1 O.B0) (mul O.B1 O.B0))]
    rw [add_add_add_comm, two1]
  have h2 : mul O.commB O.commB =
      sub (add (mul (mul O.B0 O.B1) (mul O.B0 O.B1)) (mul (mul O.B1 O.B0) (mul O.B1 O.B0))) two1 := by
    rw [commB, left_distrib_sub, right_distrib_sub, right_distrib_sub, hcross1, hcross2]
    rw [sub, sub, sub, neg_add, neg_neg]
    rw [add_add_add_comm, add_comm (neg one) (mul (mul O.B1 O.B0) (mul O.B1 O.B0))]
    rw [add_add_add_comm, sub, two1, neg_add]
  rw [h1, h2, four1, ← add_assoc, add_sub_cancel]

private theorem diffComm_star_mul :
    mul (star O.diffComm) O.diffComm =
      add (add (neg (mul O.commA O.commA)) (neg (mul O.commB O.commB)))
          (add (mul O.commA O.commB) (mul O.commA O.commB)) := by
  rw [O.star_diffComm, neg_mul, diffComm, left_distrib_sub, right_distrib_sub, right_distrib_sub]
  rw [O.comm_commA_commB]
  let CC := mul O.commA O.commA
  let DD := mul O.commB O.commB
  let DC := mul O.commB O.commA
  change neg (sub (sub CC DC) (sub DC DD)) = add (add (neg CC) (neg DD)) (add DC DC)
  rw [sub, sub, sub, neg_add, neg_add, neg_neg, neg_add, neg_neg, neg_add, neg_neg]
  rw [add_comm DC (neg DD), add_add_add_comm]

/-- **C2b (Exact Integer Hermitian Sum-of-Squares Identity):**
    In ANY unital associative *-algebra,
    `2·(8·1 - S²) = P_A*·P_A + P_B*·P_B + N*·N`.
    Every term on the right-hand side is of the form `X*·X`, with pure integer
    coefficients and no square roots or division. -/
theorem tsirelson_sos_identity :
    add (sub eight1 (mul O.S O.S)) (sub eight1 (mul O.S O.S)) =
      add (add (mul (star O.antiA) O.antiA) (mul (star O.antiB) O.antiB))
          (mul (star O.diffComm) O.diffComm) := by
  have hlhs : sub eight1 (mul O.S O.S) = add four1 (mul O.commA O.commB) := by
    rw [O.landau_identity, eight1, sub, neg_sub, sub, add_assoc]
    rw [add_comm (mul O.commA O.commB) (neg four1), ← add_assoc four1 (neg four1), add_neg_cancel, zero_add]
  rw [hlhs, add_add_add_comm, ← eight1]
  rw [O.star_antiA, O.star_antiB, O.antiA_sq, O.antiB_sq, O.diffComm_star_mul]
  let CC := mul O.commA O.commA
  let DD := mul O.commB O.commB
  let CD := mul O.commA O.commB
  change add eight1 (add CD CD) =
      add (add (add CC four1) (add DD four1)) (add (add (neg CC) (neg DD)) (add CD CD))
  have hcancel : add (add CC DD) (add (neg CC) (neg DD)) = zero := by
    rw [add_add_add_comm, add_neg_cancel, add_neg_cancel, add_zero]
  calc add eight1 (add CD CD)
      = add zero (add eight1 (add CD CD)) := by rw [zero_add]
    _ = add (add (add CC DD) (add (neg CC) (neg DD))) (add eight1 (add CD CD)) := by rw [hcancel]
    _ = add (add (add CC DD) eight1) (add (add (neg CC) (neg DD)) (add CD CD)) :=
        add_add_add_comm (add CC DD) (add (neg CC) (neg DD)) eight1 (add CD CD)
    _ = add (add (add CC four1) (add DD four1)) (add (add (neg CC) (neg DD)) (add CD CD)) := by
        rw [eight1, add_add_add_comm CC DD four1 four1]

end CHSHObservables

/-! ### Ordered Commutative Scalar Rings & Positive States -/

/-- A commutative ring equipped with a compatible partial order without 2-torsion
    (`0 ≤ x + x → 0 ≤ x`), covering `ℤ`, `ℚ`, `ℚ[√2]`, and `ℝ`. -/
class OrderedCommRing (K : Type v) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  le : K → K → Prop
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_neg_cancel : ∀ a : K, add a (neg a) = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  le_refl : ∀ a : K, le a a
  le_trans : ∀ {a b c : K}, le a b → le b c → le a c
  add_le_add_left : ∀ {a b : K} (c : K), le a b → le (add c a) (add c b)
  le_of_double_nonneg : ∀ {a : K}, le zero (add a a) → le zero a

namespace OrderedCommRing

variable {K : Type v} [OrderedCommRing K]

def sub (a b : K) : K := add a (neg b)
def twoK : K := add one one
def fourK : K := add twoK twoK
def eightK : K := add fourK fourK

theorem add_zero (a : K) : add a zero = a := by
  rw [add_comm, zero_add]

theorem neg_add_cancel (a : K) : add (neg a) a = zero := by
  rw [add_comm, add_neg_cancel]

theorem add_le_add {a b c d : K} (h1 : le a b) (h2 : le c d) : le (add a c) (add b d) := by
  have h1' : le (add a c) (add b c) := by
    rw [add_comm a c, add_comm b c]
    exact add_le_add_left c h1
  exact le_trans h1' (add_le_add_left b h2)

theorem le_of_sub_nonneg {a b : K} (h : le zero (sub b a)) : le a b := by
  have h1 := add_le_add_left a h
  rw [add_zero, sub, add_comm b (neg a), ← add_assoc, add_neg_cancel, zero_add] at h1
  exact h1

theorem sub_nonneg_of_le {a b : K} (h : le a b) : le zero (sub b a) := by
  have h1 := add_le_add_left (neg a) h
  rw [neg_add_cancel, add_comm (neg a) b] at h1
  exact h1

theorem add_nonneg {a b : K} (ha : le zero a) (hb : le zero b) : le zero (add a b) := by
  have h := add_le_add ha hb
  rw [zero_add] at h
  exact h

end OrderedCommRing

/-- A `K`-linear positive normalized state `ω : A → K` on a unital *-algebra `A`
    equipped with a real scalar action `smul : K → A → A`. -/
structure PositiveState (A : Type u) (K : Type v) [StarAlg A] [OrderedCommRing K] where
  smul : K → A → A
  ω : A → K
  star_smul : ∀ (k : K) (x : A), StarAlg.star (smul k x) = smul k (StarAlg.star x)
  smul_mul_left : ∀ (k : K) (x y : A), StarAlg.mul (smul k x) y = smul k (StarAlg.mul x y)
  smul_mul_right : ∀ (k : K) (x y : A), StarAlg.mul x (smul k y) = smul k (StarAlg.mul x y)
  smul_smul : ∀ (k1 k2 : K) (x : A), smul k1 (smul k2 x) = smul (OrderedCommRing.mul k1 k2) x
  map_add : ∀ x y : A, ω (StarAlg.add x y) = OrderedCommRing.add (ω x) (ω y)
  map_neg : ∀ x : A, ω (StarAlg.neg x) = OrderedCommRing.neg (ω x)
  map_one : ω StarAlg.one = OrderedCommRing.one
  map_smul : ∀ (k : K) (x : A), ω (smul k x) = OrderedCommRing.mul k (ω x)
  pos : ∀ x : A, OrderedCommRing.le OrderedCommRing.zero (ω (StarAlg.mul (StarAlg.star x) x))

namespace PositiveState

variable {A : Type u} {K : Type v} [StarAlg A] [OrderedCommRing K]

theorem map_sub (st : PositiveState A K) (x y : A) :
    st.ω (StarAlg.sub x y) = OrderedCommRing.sub (st.ω x) (st.ω y) := by
  rw [StarAlg.sub, st.map_add, st.map_neg, OrderedCommRing.sub]

theorem map_eight1 (st : PositiveState A K) :
    st.ω (StarAlg.eight1 : A) = OrderedCommRing.eightK := by
  simp only [StarAlg.eight1, StarAlg.four1, StarAlg.two1,
    OrderedCommRing.eightK, OrderedCommRing.fourK, OrderedCommRing.twoK,
    st.map_add, st.map_one]

/-- **Cauchy–Schwarz / Non-negative Variance for Self-Adjoint Observables:**
    For any self-adjoint `X = X*`, `ω(X)² ≤ ω(X²)`, proved without division
    by applying positivity to `X - ω(X)·1`. -/
theorem cauchy_schwarz_self_adjoint (st : PositiveState A K) {X : A} (hsa : StarAlg.star X = X) :
    OrderedCommRing.le (OrderedCommRing.mul (st.ω X) (st.ω X)) (st.ω (StarAlg.mul X X)) := by
  let v : K := st.ω X
  let Y : A := StarAlg.sub X (st.smul v StarAlg.one)
  have hstarY : StarAlg.star Y = Y := by
    change StarAlg.star (StarAlg.sub X (st.smul v StarAlg.one)) = StarAlg.sub X (st.smul v StarAlg.one)
    rw [StarAlg.star_sub, hsa, st.star_smul, StarAlg.star_one]
  have hpos : OrderedCommRing.le OrderedCommRing.zero (st.ω (StarAlg.mul Y Y)) := by
    have h := st.pos Y
    rwa [hstarY] at h
  have hexp : StarAlg.mul Y Y =
      StarAlg.add (StarAlg.sub (StarAlg.mul X X) (st.smul v X))
                  (StarAlg.sub (st.smul (OrderedCommRing.mul v v) StarAlg.one) (st.smul v X)) := by
    change StarAlg.mul (StarAlg.sub X (st.smul v StarAlg.one)) (StarAlg.sub X (st.smul v StarAlg.one)) = _
    rw [StarAlg.left_distrib_sub, StarAlg.right_distrib_sub, StarAlg.right_distrib_sub]
    rw [st.smul_mul_left, st.smul_mul_right, StarAlg.one_mul, StarAlg.mul_one]
    rw [st.smul_mul_left, StarAlg.one_mul, st.smul_smul]
    rw [StarAlg.sub, StarAlg.sub, StarAlg.sub, StarAlg.sub, StarAlg.neg_add, StarAlg.neg_neg]
    rw [StarAlg.add_comm (StarAlg.neg (st.smul v X)) (st.smul (OrderedCommRing.mul v v) StarAlg.one)]
  have hval : st.ω (StarAlg.mul Y Y) =
      OrderedCommRing.sub (st.ω (StarAlg.mul X X)) (OrderedCommRing.mul v v) := by
    rw [hexp, st.map_add, st.map_sub, st.map_sub, st.map_smul, st.map_smul, st.map_one]
    rw [OrderedCommRing.mul_comm (OrderedCommRing.mul v v) OrderedCommRing.one,
        OrderedCommRing.one_mul]
    let a := st.ω (StarAlg.mul X X)
    let vv := OrderedCommRing.mul v v
    change OrderedCommRing.add (OrderedCommRing.sub a vv) (OrderedCommRing.sub vv vv) =
      OrderedCommRing.sub a vv
    rw [OrderedCommRing.sub, OrderedCommRing.sub, OrderedCommRing.add_neg_cancel, OrderedCommRing.add_zero]
  rw [hval] at hpos
  exact OrderedCommRing.le_of_sub_nonneg hpos

/-- **C2c (Tsirelson Operator-Square Bound):**
    For any CHSH observable quadruple in any *-algebra and any positive state `ω`,
    `ω(S²) ≤ 8`. -/
theorem tsirelson_operator_sq_bound (st : PositiveState A K) (O : CHSHObservables A) :
    OrderedCommRing.le (st.ω (StarAlg.mul O.S O.S)) OrderedCommRing.eightK := by
  have hsos := congrArg st.ω O.tsirelson_sos_identity
  rw [st.map_add, st.map_sub, st.map_eight1, st.map_add, st.map_add] at hsos
  have hrhs : OrderedCommRing.le OrderedCommRing.zero
      (OrderedCommRing.add
        (OrderedCommRing.add (st.ω (StarAlg.mul (StarAlg.star O.antiA) O.antiA))
                             (st.ω (StarAlg.mul (StarAlg.star O.antiB) O.antiB)))
        (st.ω (StarAlg.mul (StarAlg.star O.diffComm) O.diffComm))) :=
    OrderedCommRing.add_nonneg
      (OrderedCommRing.add_nonneg (st.pos O.antiA) (st.pos O.antiB))
      (st.pos O.diffComm)
  rw [← hsos] at hrhs
  exact OrderedCommRing.le_of_sub_nonneg (OrderedCommRing.le_of_double_nonneg hrhs)

/-- **C2d (Universal Dimension-Independent Tsirelson Bound):**
    For ANY unital *-algebra (any finite- or infinite-dimensional Hilbert space),
    ANY four dichotomic observables with `[A_i, B_j] = 0`, and ANY positive normalized
    state `ω`,
    `ω(S)² ≤ 8` (equivalently `|ω(S)| ≤ 2√2`). -/
theorem tsirelson_expectation_sq_bound (st : PositiveState A K) (O : CHSHObservables A) :
    OrderedCommRing.le (OrderedCommRing.mul (st.ω O.S) (st.ω O.S)) OrderedCommRing.eightK :=
  OrderedCommRing.le_trans (st.cauchy_schwarz_self_adjoint O.star_S) (st.tsirelson_operator_sq_bound O)

end PositiveState

end SchneewolfPhysics.Quantum
