import SchneewolfPhysics.Quantum.TsirelsonAlgebra

/-!
# Exact Ordered Commutative Ring `QSqrt2 = ℚ[√2]`

Self-contained Mathlib-free construction of:
- `Q`: exact rationals via `Quot` over `Int × Nat` (`n / (d + 1)`),
- `QSqrt2`: exact quadratic ring `ℚ[√2] = { a + b√2 | a, b ∈ Q }`,
- `OrderedCommRing QSqrt2` instance compatible with `TsirelsonAlgebra.lean`,
- `QSqrt2.nonneg_sq : ∀ x, nonneg (mul x x)` (needed for `PositiveState`).
-/

namespace SchneewolfPhysics.Quantum

/-! ### Exact Rationals `Q` via `Quot` -/

/-- Raw fraction `(n, dPred)` representing `n / (dPred + 1)`. -/
structure QRaw where
  num : Int
  denPred : Nat

def QRaw.den (x : QRaw) : Int := (x.denPred : Int) + 1

def qRel (x y : QRaw) : Prop := x.num * y.den = y.num * x.den

/-- Exact rational numbers as a quotient of `QRaw`. -/
def Q : Type := Quot qRel

namespace Q

def mk (n : Int) (dPred : Nat) : Q := Quot.mk qRel ⟨n, dPred⟩
def ofInt (n : Int) : Q := mk n 0
def zero : Q := ofInt 0
def one : Q := ofInt 1
def half : Q := mk 1 1

theorem den_pos (x : QRaw) : 0 < x.den := by
  unfold QRaw.den; omega

def addRaw (x y : QRaw) : QRaw :=
  ⟨x.num * y.den + y.num * x.den, x.denPred * y.denPred + x.denPred + y.denPred⟩

theorem addRaw_den (x y : QRaw) : (addRaw x y).den = x.den * y.den := by
  simp only [addRaw, QRaw.den, Int.natCast_add, Int.natCast_mul]
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  omega

def negRaw (x : QRaw) : QRaw := ⟨-x.num, x.denPred⟩

def mulRaw (x y : QRaw) : QRaw :=
  ⟨x.num * y.num, x.denPred * y.denPred + x.denPred + y.denPred⟩

theorem mulRaw_den (x y : QRaw) : (mulRaw x y).den = x.den * y.den := by
  simp only [mulRaw, QRaw.den, Int.natCast_add, Int.natCast_mul]
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  omega

private theorem addRaw_resp_left {x1 x2 : QRaw} (y : QRaw) (h : qRel x1 x2) :
    qRel (addRaw x1 y) (addRaw x2 y) := by
  unfold qRel at *
  rw [addRaw_den, addRaw_den]; simp only [addRaw]
  rw [Int.add_mul, Int.add_mul]
  have t1 : x1.num * y.den * (x2.den * y.den) = x2.num * y.den * (x1.den * y.den) := by
    calc x1.num * y.den * (x2.den * y.den) = (x1.num * x2.den) * (y.den * y.den) := by ac_rfl
      _ = (x2.num * x1.den) * (y.den * y.den) := by rw [h]
      _ = x2.num * y.den * (x1.den * y.den) := by ac_rfl
  have t2 : y.num * x1.den * (x2.den * y.den) = y.num * x2.den * (x1.den * y.den) := by ac_rfl
  rw [t1, t2]

private theorem addRaw_resp_right (x : QRaw) {y1 y2 : QRaw} (h : qRel y1 y2) :
    qRel (addRaw x y1) (addRaw x y2) := by
  unfold qRel at *
  rw [addRaw_den, addRaw_den]; simp only [addRaw]
  rw [Int.add_mul, Int.add_mul]
  have t1 : x.num * y1.den * (x.den * y2.den) = x.num * y2.den * (x.den * y1.den) := by ac_rfl
  have t2 : y1.num * x.den * (x.den * y2.den) = y2.num * x.den * (x.den * y1.den) := by
    calc y1.num * x.den * (x.den * y2.den) = (y1.num * y2.den) * (x.den * x.den) := by ac_rfl
      _ = (y2.num * y1.den) * (x.den * x.den) := by rw [h]
      _ = y2.num * x.den * (x.den * y1.den) := by ac_rfl
  rw [t1, t2]

def add : Q → Q → Q :=
  Quot.lift (fun x => Quot.lift (fun y => Quot.mk qRel (addRaw x y))
    (fun _ _ h => Quot.sound (addRaw_resp_right x h)))
    (fun _ _ h => funext fun qy => by
      induction qy using Quot.ind with | _ y => exact Quot.sound (addRaw_resp_left y h))

private theorem negRaw_resp {x1 x2 : QRaw} (h : qRel x1 x2) : qRel (negRaw x1) (negRaw x2) := by
  unfold qRel at *
  simp only [negRaw, QRaw.den] at *
  rw [Int.neg_mul, Int.neg_mul, h]

def neg : Q → Q :=
  Quot.lift (fun x => Quot.mk qRel (negRaw x)) (fun _ _ h => Quot.sound (negRaw_resp h))

def sub (a b : Q) : Q := add a (neg b)

private theorem mulRaw_resp_left {x1 x2 : QRaw} (y : QRaw) (h : qRel x1 x2) :
    qRel (mulRaw x1 y) (mulRaw x2 y) := by
  unfold qRel at *
  rw [mulRaw_den, mulRaw_den]; simp only [mulRaw]
  calc x1.num * y.num * (x2.den * y.den) = (x1.num * x2.den) * (y.num * y.den) := by ac_rfl
    _ = (x2.num * x1.den) * (y.num * y.den) := by rw [h]
    _ = x2.num * y.num * (x1.den * y.den) := by ac_rfl

private theorem mulRaw_resp_right (x : QRaw) {y1 y2 : QRaw} (h : qRel y1 y2) :
    qRel (mulRaw x y1) (mulRaw x y2) := by
  unfold qRel at *
  rw [mulRaw_den, mulRaw_den]; simp only [mulRaw]
  calc x.num * y1.num * (x.den * y2.den) = (y1.num * y2.den) * (x.num * x.den) := by ac_rfl
    _ = (y2.num * y1.den) * (x.num * x.den) := by rw [h]
    _ = x.num * y2.num * (x.den * y1.den) := by ac_rfl

def mul : Q → Q → Q :=
  Quot.lift (fun x => Quot.lift (fun y => Quot.mk qRel (mulRaw x y))
    (fun _ _ h => Quot.sound (mulRaw_resp_right x h)))
    (fun _ _ h => funext fun qy => by
      induction qy using Quot.ind with | _ y => exact Quot.sound (mulRaw_resp_left y h))

private theorem sound_qRel {x y : QRaw} (h : qRel x y) : Quot.mk qRel x = Quot.mk qRel y :=
  Quot.sound h

private theorem addRaw_num (x y : QRaw) : (addRaw x y).num = x.num * y.den + y.num * x.den := rfl
private theorem mulRaw_num (x y : QRaw) : (mulRaw x y).num = x.num * y.num := rfl
private theorem negRaw_num (x : QRaw) : (negRaw x).num = -x.num := rfl
private theorem negRaw_den (x : QRaw) : (negRaw x).den = x.den := rfl

theorem add_assoc (a b c : Q) : add (add a b) c = add a (add b c) := by
  induction a using Quot.ind with | _ x =>
  induction b using Quot.ind with | _ y =>
  induction c using Quot.ind with | _ z =>
  apply sound_qRel; unfold qRel
  simp only [addRaw_num, addRaw_den]
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
  have h1 : x.num * y.den * z.den * (x.den * (y.den * z.den)) =
      x.num * (y.den * z.den) * (x.den * y.den * z.den) := by ac_rfl
  have h2 : y.num * x.den * z.den * (x.den * (y.den * z.den)) =
      y.num * z.den * x.den * (x.den * y.den * z.den) := by ac_rfl
  have h3 : z.num * (x.den * y.den) * (x.den * (y.den * z.den)) =
      z.num * y.den * x.den * (x.den * y.den * z.den) := by ac_rfl
  rw [h1, h2, h3, Int.add_assoc]

theorem add_comm (a b : Q) : add a b = add b a := by
  induction a using Quot.ind with | _ x =>
  induction b using Quot.ind with | _ y =>
  apply sound_qRel; unfold qRel; rw [addRaw_den, addRaw_den]; simp only [addRaw]
  rw [Int.add_mul, Int.add_mul]
  have h1 : x.num * y.den * (y.den * x.den) = x.num * y.den * (x.den * y.den) := by ac_rfl
  have h2 : y.num * x.den * (y.den * x.den) = y.num * x.den * (x.den * y.den) := by ac_rfl
  rw [h1, h2, Int.add_comm]

theorem zero_add (a : Q) : add zero a = a := by
  induction a using Quot.ind with | _ x =>
  apply sound_qRel; unfold qRel; rw [addRaw_den]
  simp only [addRaw, QRaw.den, Int.ofNat_zero, Int.zero_add, Int.zero_mul, Int.mul_one, Int.one_mul]

theorem add_zero (a : Q) : add a zero = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : Q) : add a (neg a) = zero := by
  induction a using Quot.ind with | _ x =>
  apply sound_qRel; unfold qRel; rw [addRaw_den]; simp only [addRaw, negRaw, QRaw.den]
  rw [Int.neg_mul]; omega

theorem neg_add_cancel (a : Q) : add (neg a) a = zero := by rw [add_comm, add_neg_cancel]

theorem mul_assoc (a b c : Q) : mul (mul a b) c = mul a (mul b c) := by
  induction a using Quot.ind with | _ x =>
  induction b using Quot.ind with | _ y =>
  induction c using Quot.ind with | _ z =>
  apply sound_qRel; unfold qRel
  rw [mulRaw_den, mulRaw_den, mulRaw_den, mulRaw_den]; simp only [mulRaw]; ac_rfl

theorem mul_comm (a b : Q) : mul a b = mul b a := by
  induction a using Quot.ind with | _ x =>
  induction b using Quot.ind with | _ y =>
  apply sound_qRel; unfold qRel; rw [mulRaw_den, mulRaw_den]; simp only [mulRaw]; ac_rfl

theorem one_mul (a : Q) : mul one a = a := by
  induction a using Quot.ind with | _ x =>
  apply sound_qRel; unfold qRel; rw [mulRaw_den]
  simp only [mulRaw, QRaw.den, Int.ofNat_zero, Int.zero_add, Int.one_mul]

theorem mul_one (a : Q) : mul a one = a := by rw [mul_comm, one_mul]

theorem left_distrib (a b c : Q) : mul a (add b c) = add (mul a b) (mul a c) := by
  induction a using Quot.ind with | _ x =>
  induction b using Quot.ind with | _ y =>
  induction c using Quot.ind with | _ z =>
  apply sound_qRel; unfold qRel
  simp only [mulRaw_num, mulRaw_den, addRaw_num, addRaw_den]
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  have h1 : x.num * (y.num * z.den) * (x.den * y.den * (x.den * z.den)) =
      x.num * y.num * (x.den * z.den) * (x.den * (y.den * z.den)) := by ac_rfl
  have h2 : x.num * (z.num * y.den) * (x.den * y.den * (x.den * z.den)) =
      x.num * z.num * (x.den * y.den) * (x.den * (y.den * z.den)) := by ac_rfl
  rw [h1, h2]

theorem right_distrib (a b c : Q) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem neg_neg (a : Q) : neg (neg a) = a := by
  induction a using Quot.ind with | _ x =>
  apply sound_qRel; unfold qRel; simp only [negRaw_num, negRaw_den, Int.neg_neg]

theorem neg_add (a b : Q) : neg (add a b) = add (neg a) (neg b) := by
  induction a using Quot.ind with | _ x =>
  induction b using Quot.ind with | _ y =>
  apply sound_qRel; unfold qRel
  simp only [negRaw_num, negRaw_den, addRaw_num, addRaw_den]
  rw [Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.add_mul, Int.add_mul, Int.neg_add, Int.neg_mul, Int.neg_mul]

theorem mul_neg (a b : Q) : mul a (neg b) = neg (mul a b) := by
  induction a using Quot.ind with | _ x =>
  induction b using Quot.ind with | _ y =>
  apply sound_qRel; unfold qRel
  simp only [negRaw_num, negRaw_den, mulRaw_num, mulRaw_den]
  rw [Int.mul_neg, Int.neg_mul]

theorem neg_mul (a b : Q) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : Q) : mul (neg a) (neg b) = mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem zero_mul (a : Q) : mul zero a = zero := by
  induction a using Quot.ind with | _ x =>
  apply sound_qRel; unfold qRel; simp only [mulRaw, QRaw.den]; omega

theorem mul_zero (a : Q) : mul a zero = zero := by rw [mul_comm, zero_mul]

theorem add4 (u v w z : Q) :
    add (add u v) (add w z) = add (add u w) (add v z) := by
  rw [add_assoc, ← add_assoc v w z, add_comm v w, add_assoc w v z, ← add_assoc]

theorem ofInt_two_mul (a : Q) : mul (ofInt 2) a = add a a := by
  have h2 : ofInt 2 = add one one := sound_qRel (by unfold qRel addRaw QRaw.den; rfl)
  rw [h2, right_distrib, one_mul]

private def nonnegRaw (x : QRaw) : Prop := 0 ≤ x.num

private theorem nonnegRaw_resp {x1 x2 : QRaw} (h : qRel x1 x2) :
    nonnegRaw x1 = nonnegRaw x2 := by
  apply propext; unfold nonnegRaw qRel at *
  have hd1 : 0 < x1.den := den_pos x1
  have hd2 : 0 < x2.den := den_pos x2
  constructor
  · intro h1
    have hmul : 0 ≤ x1.num * x2.den := Int.mul_nonneg h1 (by omega)
    rw [h] at hmul
    by_cases h2 : 0 ≤ x2.num
    · exact h2
    · have hneg : x2.num * x1.den < 0 := Int.mul_neg_of_neg_of_pos (by omega) hd1; omega
  · intro h2
    have hmul : 0 ≤ x2.num * x1.den := Int.mul_nonneg h2 (by omega)
    rw [← h] at hmul
    by_cases h1 : 0 ≤ x1.num
    · exact h1
    · have hneg : x1.num * x2.den < 0 := Int.mul_neg_of_neg_of_pos (by omega) hd2; omega

def nonneg : Q → Prop :=
  Quot.lift nonnegRaw (fun _ _ h => nonnegRaw_resp h)

def le (a b : Q) : Prop := nonneg (sub b a)
def lt (a b : Q) : Prop := le a b ∧ a ≠ b

theorem nonneg_zero : nonneg zero := by change (0 : Int) ≤ 0; omega
theorem nonneg_two : nonneg (ofInt 2) := by change (0 : Int) ≤ 2; omega

theorem nonneg_add {a b : Q} (ha : nonneg a) (hb : nonneg b) : nonneg (add a b) := by
  induction a using Quot.ind with | _ x =>
  induction b using Quot.ind with | _ y =>
  change 0 ≤ x.num * y.den + y.num * x.den
  have hd1 : 0 ≤ x.den := by have := den_pos x; omega
  have hd2 : 0 ≤ y.den := by have := den_pos y; omega
  have h1 := Int.mul_nonneg ha hd2
  have h2 := Int.mul_nonneg hb hd1
  omega

theorem nonneg_mul {a b : Q} (ha : nonneg a) (hb : nonneg b) : nonneg (mul a b) := by
  induction a using Quot.ind with | _ x =>
  induction b using Quot.ind with | _ y =>
  exact Int.mul_nonneg ha hb

theorem nonneg_sq (a : Q) : nonneg (mul a a) := by
  induction a using Quot.ind with | _ x =>
  change 0 ≤ x.num * x.num
  by_cases h : 0 ≤ x.num
  · exact Int.mul_nonneg h h
  · have h1 : 0 ≤ -x.num := by omega
    have h2 : (-x.num) * (-x.num) = x.num * x.num := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← h2]; exact Int.mul_nonneg h1 h1

theorem nonneg_of_double {a : Q} (h : nonneg (add a a)) : nonneg a := by
  induction a using Quot.ind with | _ x =>
  change 0 ≤ x.num
  have h1 : 0 ≤ x.num * x.den + x.num * x.den := h
  have hd : 0 < x.den := den_pos x
  by_cases h2 : 0 ≤ x.num
  · exact h2
  · have hneg : x.num * x.den < 0 := Int.mul_neg_of_neg_of_pos (by omega) hd; omega

theorem nonneg_total (a : Q) : nonneg a ∨ nonneg (neg a) := by
  induction a using Quot.ind with | _ x =>
  change 0 ≤ x.num ∨ 0 ≤ -x.num; omega

theorem le_refl (a : Q) : le a a := by
  unfold le sub; rw [add_neg_cancel]; exact nonneg_zero

theorem le_trans {a b c : Q} (h1 : le a b) (h2 : le b c) : le a c := by
  unfold le sub at *
  have h := nonneg_add h1 h2
  have heq : add (add b (neg a)) (add c (neg b)) = add c (neg a) := by
    calc add (add b (neg a)) (add c (neg b))
        = add (add b (neg b)) (add (neg a) c) := by rw [add_comm c (neg b), add4]
      _ = add zero (add (neg a) c) := by rw [add_neg_cancel]
      _ = add c (neg a) := by rw [zero_add, add_comm]
  rwa [heq] at h

theorem le_antisymm {a b : Q} (h1 : le a b) (h2 : le b a) : a = b := by
  induction a using Quot.ind with | _ x =>
  induction b using Quot.ind with | _ y =>
  apply sound_qRel; unfold qRel
  have p1 : 0 ≤ y.num * x.den + (-x.num) * y.den := h1
  have p2 : 0 ≤ x.num * y.den + (-y.num) * x.den := h2
  rw [Int.neg_mul] at p1 p2
  omega

theorem le_total (a b : Q) : le a b ∨ le b a := by
  rcases nonneg_total (sub b a) with h | h
  · exact Or.inl h
  · right
    have heq : neg (sub b a) = sub a b := by
      rw [sub, neg_add, neg_neg, add_comm, sub]
    rwa [heq] at h

theorem le_add_of_le {a1 b1 a2 b2 : Q} (h1 : le a1 b1) (h2 : le a2 b2) :
    le (add a1 a2) (add b1 b2) := by
  unfold le sub at *
  have h := nonneg_add h1 h2
  have heq : add (add b1 (neg a1)) (add b2 (neg a2)) =
      add (add b1 b2) (neg (add a1 a2)) := by
    rw [neg_add, add4]
  rwa [heq] at h

theorem mul_le_mul_of_nonneg {a b c : Q} (hab : le a b) (hc : nonneg c) :
    le (mul c a) (mul c b) := by
  unfold le sub at *
  have h := nonneg_mul hc hab
  rw [left_distrib, mul_neg] at h
  exact h

theorem nonneg_of_le {a b : Q} (ha : nonneg a) (hab : le a b) : nonneg b := by
  have h := nonneg_add ha hab
  have heq : add a (sub b a) = b := by
    rw [sub, add_comm b (neg a), ← add_assoc, add_neg_cancel, zero_add]
  rwa [heq] at h

theorem sq_le_sq_of_nonneg {a b : Q} (ha : nonneg a) (hab : le a b) :
    le (mul a a) (mul b b) := by
  have hb : nonneg b := nonneg_of_le ha hab
  have hprod := nonneg_mul (nonneg_add hb ha) hab
  have heq : mul (add b a) (sub b a) = sub (mul b b) (mul a a) := by
    rw [sub, sub, right_distrib, left_distrib, left_distrib, mul_neg, mul_neg, mul_comm a b]
    rw [add_assoc, ← add_assoc (neg (mul b a)) (mul b a), neg_add_cancel, zero_add]
  rwa [heq] at hprod

theorem le_of_sq_le_sq {a b : Q} (ha : nonneg a) (hb : nonneg b)
    (hsq : le (mul a a) (mul b b)) : le a b := by
  induction a using Quot.ind with | _ xa =>
  induction b using Quot.ind with | _ xb =>
  change 0 ≤ xb.num * xa.den + (-xa.num) * xb.den
  have h1 : 0 ≤ xa.num := ha
  have h2 : 0 ≤ xb.num := hb
  have hd1 : 0 < xa.den := den_pos xa
  have hd2 : 0 < xb.den := den_pos xb
  have hsq' : 0 ≤ (xb.num * xb.num) * (xa.den * xa.den) + (-(xa.num * xa.num)) * (xb.den * xb.den) := by
    change 0 ≤ (xb.num * xb.num) * (mulRaw xa xa).den + (-(xa.num * xa.num)) * (mulRaw xb xb).den at hsq
    rwa [mulRaw_den, mulRaw_den] at hsq
  let P := xb.num * xa.den
  let R := xa.num * xb.den
  have hP : 0 ≤ P := Int.mul_nonneg h2 (by omega)
  have hR : 0 ≤ R := Int.mul_nonneg h1 (by omega)
  have hPR : R * R ≤ P * P := by
    have hP2 : P * P = (xb.num * xb.num) * (xa.den * xa.den) := by dsimp only [P]; ac_rfl
    have hR2 : R * R = (xa.num * xa.num) * (xb.den * xb.den) := by dsimp only [R]; ac_rfl
    rw [Int.neg_mul] at hsq'; omega
  by_cases hle : R ≤ P
  · rw [Int.neg_mul]; omega
  · have h1' : P * P ≤ P * R := Int.mul_le_mul_of_nonneg_left (by omega) hP
    have h2' : P * R < R * R := by
      have hm : 0 < (R - P) * R := Int.mul_pos (by omega) (by omega)
      rw [Int.sub_mul] at hm; omega
    omega

theorem add_left_cancel {a b c : Q} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem lt_add_of_lt_of_le {a1 b1 a2 b2 : Q} (h1 : lt a1 b1) (h2 : le a2 b2) :
    lt (add a1 a2) (add b1 b2) := by
  refine ⟨le_add_of_le h1.1 h2, ?_⟩
  intro heq
  have hle_back : le b1 a1 := by
    have h3 : le (add b1 a2) (add a1 a2) := by rw [heq]; exact le_add_of_le (le_refl b1) h2
    unfold le sub at h3 ⊢
    have h4 : add (add a1 a2) (neg (add b1 a2)) = add a1 (neg b1) := by
      rw [neg_add, add4, add_neg_cancel, add_zero]
    rwa [h4] at h3
  exact h1.2 (le_antisymm h1.1 hle_back)

theorem lt_irrefl (a : Q) : ¬ lt a a := fun h => h.2 rfl

theorem not_lt_of_le {a b : Q} (h : le b a) : ¬ lt a b := by
  intro hlt
  exact hlt.2 (le_antisymm hlt.1 h)

theorem lt_or_le (a b : Q) : lt a b ∨ le b a := by
  rcases le_total a b with h | h
  · by_cases heq : a = b
    · right; rw [heq]; exact le_refl b
    · exact Or.inl ⟨h, heq⟩
  · exact Or.inr h

theorem neg_sub (a b : Q) : neg (sub a b) = sub b a := by
  rw [sub, neg_add, neg_neg, add_comm, sub]

theorem nonneg_iff_le (a : Q) : nonneg a ↔ le zero a := by
  unfold le sub
  have h0 : neg zero = zero := sound_qRel (by unfold qRel negRaw QRaw.den; rfl)
  rw [h0, add_zero]

theorem sq_sub_identity (x y : Q) :
    sub (mul (add x y) (add x y)) (mul (ofInt 2) (mul (ofInt 2) (mul x y))) =
      mul (sub x y) (sub x y) := by
  unfold sub
  rw [ofInt_two_mul, ofInt_two_mul, left_distrib, right_distrib, right_distrib, mul_comm y x]
  rw [left_distrib, right_distrib, right_distrib, mul_neg, neg_mul, neg_mul_neg, mul_comm y x]
  rw [neg_add, neg_add]
  let xx := mul x x
  let yy := mul y y
  let xy := mul x y
  change add (add (add xx xy) (add xy yy)) (add (add (neg xy) (neg xy)) (add (neg xy) (neg xy))) =
      add (add xx (neg xy)) (add (neg xy) yy)
  calc add (add (add xx xy) (add xy yy)) (add (add (neg xy) (neg xy)) (add (neg xy) (neg xy)))
      = add (add (add xx xy) (add (neg xy) (neg xy))) (add (add xy yy) (add (neg xy) (neg xy))) :=
          add4 _ _ _ _
    _ = add (add (add xx (neg xy)) (add xy (neg xy))) (add (add (neg xy) yy) (add xy (neg xy))) := by
          rw [add4 xx xy (neg xy) (neg xy)]
          rw [add_comm xy yy, add4 yy xy (neg xy) (neg xy), add_comm yy (neg xy)]
    _ = add (add (add xx (neg xy)) zero) (add (add (neg xy) yy) zero) := by
          rw [add_neg_cancel]
    _ = add (add xx (neg xy)) (add (neg xy) yy) := by
          rw [add_zero, add_zero]

private theorem mul4 (u v w z : Q) :
    mul (mul u v) (mul w z) = mul (mul u w) (mul v z) := by
  rw [mul_assoc, ← mul_assoc v w z, mul_comm v w, mul_assoc w v z, ← mul_assoc]

private theorem mul_two_sq (b d : Q) :
    mul (mul (ofInt 2) (mul b d)) (mul (ofInt 2) (mul b d)) =
      mul (mul (ofInt 2) (mul b b)) (mul (ofInt 2) (mul d d)) := by
  rw [mul4 (ofInt 2) (mul b d) (ofInt 2) (mul b d),
      mul4 (ofInt 2) (mul b b) (ofInt 2) (mul d d),
      mul4 b d b d]

private theorem sq_add_expand (a c : Q) :
    mul (add a c) (add a c) = add (add (mul a a) (mul c c)) (add (mul a c) (mul a c)) := by
  rw [left_distrib, right_distrib, right_distrib, mul_comm c a, add_comm (mul a c) (mul c c), add4]

private theorem two_sq_add_expand (b d : Q) :
    mul (ofInt 2) (mul (add b d) (add b d)) =
      add (add (mul (ofInt 2) (mul b b)) (mul (ofInt 2) (mul d d)))
          (add (mul (ofInt 2) (mul b d)) (mul (ofInt 2) (mul b d))) := by
  rw [sq_add_expand, left_distrib, left_distrib, left_distrib]

/-- If `a, b, c, d ≥ 0`, `2 b² ≤ a²`, `2 d² ≤ c²`, then `2 (b + d)² ≤ (a + c)²`. -/
theorem two_sq_add_le {a b c d : Q}
    (ha : nonneg a) (hb : nonneg b) (hc : nonneg c) (hd : nonneg d)
    (h1 : le (mul (ofInt 2) (mul b b)) (mul a a))
    (h2 : le (mul (ofInt 2) (mul d d)) (mul c c)) :
    le (mul (ofInt 2) (mul (add b d) (add b d))) (mul (add a c) (add a c)) := by
  have h2bd_le_ac : le (mul (ofInt 2) (mul b d)) (mul a c) := by
    have h4 : le (mul (mul (ofInt 2) (mul b d)) (mul (ofInt 2) (mul b d)))
                 (mul (mul a c) (mul a c)) := by
      rw [mul_two_sq, mul4 a c a c]
      have s1 := mul_le_mul_of_nonneg h2 (nonneg_mul nonneg_two (nonneg_mul hb hb))
      have s2 := mul_le_mul_of_nonneg h1 (nonneg_mul hc hc)
      rw [mul_comm (mul c c) (mul (ofInt 2) (mul b b)), mul_comm (mul c c) (mul a a)] at s2
      exact le_trans s1 s2
    exact le_of_sq_le_sq (nonneg_mul nonneg_two (nonneg_mul hb hd)) (nonneg_mul ha hc) h4
  have hsum := le_add_of_le (le_add_of_le h1 h2) (le_add_of_le h2bd_le_ac h2bd_le_ac)
  rwa [← two_sq_add_expand b d, ← sq_add_expand a c] at hsum

/-- Dual of `two_sq_add_le`: if `a, b, c, d ≥ 0`, `a² ≤ 2 b²`, `c² ≤ 2 d²`,
    then `(a + c)² ≤ 2 (b + d)²`. -/
theorem sq_add_le_two {a b c d : Q}
    (ha : nonneg a) (hb : nonneg b) (hc : nonneg c) (hd : nonneg d)
    (h1 : le (mul a a) (mul (ofInt 2) (mul b b)))
    (h2 : le (mul c c) (mul (ofInt 2) (mul d d))) :
    le (mul (add a c) (add a c)) (mul (ofInt 2) (mul (add b d) (add b d))) := by
  have hac_le_2bd : le (mul a c) (mul (ofInt 2) (mul b d)) := by
    have h4 : le (mul (mul a c) (mul a c))
                 (mul (mul (ofInt 2) (mul b d)) (mul (ofInt 2) (mul b d))) := by
      rw [mul4 a c a c, mul_two_sq]
      have s1 := mul_le_mul_of_nonneg h2 (nonneg_mul ha ha)
      have s2 := mul_le_mul_of_nonneg h1 (nonneg_mul nonneg_two (nonneg_mul hd hd))
      rw [mul_comm (mul (ofInt 2) (mul d d)) (mul a a),
          mul_comm (mul (ofInt 2) (mul d d)) (mul (ofInt 2) (mul b b))] at s2
      exact le_trans s1 s2
    exact le_of_sq_le_sq (nonneg_mul ha hc) (nonneg_mul nonneg_two (nonneg_mul hb hd)) h4
  have hsum := le_add_of_le (le_add_of_le h1 h2) (le_add_of_le hac_le_2bd hac_le_2bd)
  rwa [← sq_add_expand a c, ← two_sq_add_expand b d] at hsum

/-- Strict version of `two_sq_add_le`. -/
theorem two_sq_add_lt {a b c d : Q}
    (ha : nonneg a) (hb : nonneg b) (hc : nonneg c) (hd : nonneg d)
    (h1 : lt (mul (ofInt 2) (mul b b)) (mul a a))
    (h2 : le (mul (ofInt 2) (mul d d)) (mul c c)) :
    lt (mul (ofInt 2) (mul (add b d) (add b d))) (mul (add a c) (add a c)) := by
  have h2bd_le_ac : le (mul (ofInt 2) (mul b d)) (mul a c) := by
    have h4 : le (mul (mul (ofInt 2) (mul b d)) (mul (ofInt 2) (mul b d)))
                 (mul (mul a c) (mul a c)) := by
      rw [mul_two_sq, mul4 a c a c]
      have s1 := mul_le_mul_of_nonneg h2 (nonneg_mul nonneg_two (nonneg_mul hb hb))
      have s2 := mul_le_mul_of_nonneg h1.1 (nonneg_mul hc hc)
      rw [mul_comm (mul c c) (mul (ofInt 2) (mul b b)), mul_comm (mul c c) (mul a a)] at s2
      exact le_trans s1 s2
    exact le_of_sq_le_sq (nonneg_mul nonneg_two (nonneg_mul hb hd)) (nonneg_mul ha hc) h4
  have hsum := lt_add_of_lt_of_le (lt_add_of_lt_of_le h1 h2) (le_add_of_le h2bd_le_ac h2bd_le_ac)
  rwa [← two_sq_add_expand b d, ← sq_add_expand a c] at hsum

/-- Strict version of `sq_add_le_two`. -/
theorem sq_add_lt_two {a b c d : Q}
    (ha : nonneg a) (hb : nonneg b) (hc : nonneg c) (hd : nonneg d)
    (h1 : lt (mul a a) (mul (ofInt 2) (mul b b)))
    (h2 : le (mul c c) (mul (ofInt 2) (mul d d))) :
    lt (mul (add a c) (add a c)) (mul (ofInt 2) (mul (add b d) (add b d))) := by
  have hac_le_2bd : le (mul a c) (mul (ofInt 2) (mul b d)) := by
    have h4 : le (mul (mul a c) (mul a c))
                 (mul (mul (ofInt 2) (mul b d)) (mul (ofInt 2) (mul b d))) := by
      rw [mul4 a c a c, mul_two_sq]
      have s1 := mul_le_mul_of_nonneg h2 (nonneg_mul ha ha)
      have s2 := mul_le_mul_of_nonneg h1.1 (nonneg_mul nonneg_two (nonneg_mul hd hd))
      rw [mul_comm (mul (ofInt 2) (mul d d)) (mul a a),
          mul_comm (mul (ofInt 2) (mul d d)) (mul (ofInt 2) (mul b b))] at s2
      exact le_trans s1 s2
    exact le_of_sq_le_sq (nonneg_mul ha hc) (nonneg_mul nonneg_two (nonneg_mul hb hd)) h4
  have hsum := lt_add_of_lt_of_le (lt_add_of_lt_of_le h1 h2) (le_add_of_le hac_le_2bd hac_le_2bd)
  rwa [← sq_add_expand a c, ← two_sq_add_expand b d] at hsum

end Q

/-! ### Exact Quadratic Ring `QSqrt2 = ℚ[√2]` -/

/-- Element `a + b√2 ∈ ℚ[√2]`. -/
structure QSqrt2 where
  a : Q
  b : Q

namespace QSqrt2

def zero : QSqrt2 := ⟨Q.zero, Q.zero⟩
def one : QSqrt2 := ⟨Q.one, Q.zero⟩
def ofInt (n : Int) : QSqrt2 := ⟨Q.ofInt n, Q.zero⟩
def invSqrt2 : QSqrt2 := ⟨Q.zero, Q.half⟩
def twoSqrt2 : QSqrt2 := ⟨Q.zero, Q.ofInt 2⟩

def add (x y : QSqrt2) : QSqrt2 := ⟨Q.add x.a y.a, Q.add x.b y.b⟩
def neg (x : QSqrt2) : QSqrt2 := ⟨Q.neg x.a, Q.neg x.b⟩
def sub (x y : QSqrt2) : QSqrt2 := add x (neg y)

def mul (x y : QSqrt2) : QSqrt2 :=
  ⟨Q.add (Q.mul x.a y.a) (Q.mul (Q.ofInt 2) (Q.mul x.b y.b)),
   Q.add (Q.mul x.a y.b) (Q.mul x.b y.a)⟩

theorem add_assoc (x y z : QSqrt2) : add (add x y) z = add x (add y z) := by
  cases x; cases y; cases z; simp only [add, Q.add_assoc]

theorem add_comm (x y : QSqrt2) : add x y = add y x := by
  cases x; cases y; simp only [add, Q.add_comm]

theorem zero_add (x : QSqrt2) : add zero x = x := by
  cases x; simp only [add, zero, Q.zero_add]

theorem add_zero (x : QSqrt2) : add x zero = x := by rw [add_comm, zero_add]

theorem add_neg_cancel (x : QSqrt2) : add x (neg x) = zero := by
  cases x; simp only [add, neg, zero, Q.add_neg_cancel]

theorem neg_add_cancel (x : QSqrt2) : add (neg x) x = zero := by rw [add_comm, add_neg_cancel]

theorem neg_add (x y : QSqrt2) : neg (add x y) = add (neg x) (neg y) := by
  cases x; cases y; simp only [neg, add, Q.neg_add]

theorem mul_comm (x y : QSqrt2) : mul x y = mul y x := by
  cases x with | mk xa xb =>
  cases y with | mk ya yb =>
  simp only [mul]
  congr 1
  · rw [Q.mul_comm xa ya, Q.mul_comm xb yb]
  · rw [Q.mul_comm xa yb, Q.mul_comm xb ya, Q.add_comm]

theorem one_mul (x : QSqrt2) : mul one x = x := by
  cases x with | mk xa xb =>
  simp only [mul, one, Q.one_mul, Q.zero_mul, Q.mul_zero, Q.add_zero]

theorem mul_one (x : QSqrt2) : mul x one = x := by rw [mul_comm, one_mul]

theorem zero_mul (x : QSqrt2) : mul zero x = zero := by
  cases x; simp only [mul, zero, Q.zero_mul, Q.mul_zero, Q.add_zero]

theorem mul_zero (x : QSqrt2) : mul x zero = zero := by rw [mul_comm, zero_mul]

theorem left_distrib (x y z : QSqrt2) : mul x (add y z) = add (mul x y) (mul x z) := by
  cases x with | mk xa xb =>
  cases y with | mk ya yb =>
  cases z with | mk za zb =>
  simp only [mul, add]
  congr 1
  · rw [Q.left_distrib, Q.left_distrib, Q.left_distrib, Q.add4]
  · rw [Q.left_distrib, Q.left_distrib, Q.add4]

theorem right_distrib (x y z : QSqrt2) : mul (add x y) z = add (mul x z) (mul y z) := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem mul_assoc (x y z : QSqrt2) : mul (mul x y) z = mul x (mul y z) := by
  cases x with | mk xa xb =>
  cases y with | mk ya yb =>
  cases z with | mk za zb =>
  simp only [mul]
  congr 1
  · rw [Q.right_distrib, Q.right_distrib, Q.left_distrib, Q.left_distrib, Q.left_distrib, Q.left_distrib]
    have t1 : Q.mul (Q.mul xa ya) za = Q.mul xa (Q.mul ya za) := Q.mul_assoc _ _ _
    have t2 : Q.mul (Q.mul (Q.ofInt 2) (Q.mul xb yb)) za =
        Q.mul (Q.ofInt 2) (Q.mul xb (Q.mul yb za)) := by rw [Q.mul_assoc, Q.mul_assoc]
    have t3 : Q.mul (Q.ofInt 2) (Q.mul (Q.mul xa yb) zb) =
        Q.mul xa (Q.mul (Q.ofInt 2) (Q.mul yb zb)) := by
      rw [Q.mul_assoc xa yb zb, ← Q.mul_assoc (Q.ofInt 2) xa, Q.mul_comm (Q.ofInt 2) xa, Q.mul_assoc]
    have t4 : Q.mul (Q.ofInt 2) (Q.mul (Q.mul xb ya) zb) =
        Q.mul (Q.ofInt 2) (Q.mul xb (Q.mul ya zb)) := by rw [Q.mul_assoc]
    rw [t1, t2, t3, t4, Q.add4, Q.add_comm (Q.mul (Q.ofInt 2) (Q.mul xb (Q.mul yb za)))]
  · rw [Q.right_distrib, Q.right_distrib, Q.left_distrib, Q.left_distrib]
    have t1 : Q.mul (Q.mul xa ya) zb = Q.mul xa (Q.mul ya zb) := Q.mul_assoc _ _ _
    have t2 : Q.mul (Q.mul (Q.ofInt 2) (Q.mul xb yb)) zb =
        Q.mul xb (Q.mul (Q.ofInt 2) (Q.mul yb zb)) := by
      rw [Q.mul_assoc, Q.mul_assoc, ← Q.mul_assoc (Q.ofInt 2) xb, Q.mul_comm (Q.ofInt 2) xb, Q.mul_assoc]
    have t3 : Q.mul (Q.mul xa yb) za = Q.mul xa (Q.mul yb za) := Q.mul_assoc _ _ _
    have t4 : Q.mul (Q.mul xb ya) za = Q.mul xb (Q.mul ya za) := Q.mul_assoc _ _ _
    rw [t1, t2, t3, t4, Q.add4, Q.add_comm (Q.mul xb (Q.mul (Q.ofInt 2) (Q.mul yb zb)))]

/-- Exact non-negativity predicate `a + b√2 ≥ 0` over `ℚ[√2]`. -/
def nonneg (x : QSqrt2) : Prop :=
  (Q.nonneg x.b ∧ (Q.nonneg x.a ∨ Q.le (Q.mul x.a x.a) (Q.mul (Q.ofInt 2) (Q.mul x.b x.b)))) ∨
  (Q.nonneg (Q.neg x.b) ∧ Q.nonneg x.a ∧ Q.le (Q.mul (Q.ofInt 2) (Q.mul x.b x.b)) (Q.mul x.a x.a))

def le (x y : QSqrt2) : Prop := nonneg (sub y x)
def lt (x y : QSqrt2) : Prop := le x y ∧ x ≠ y

theorem nonneg_zero : nonneg zero := Or.inl ⟨Q.nonneg_zero, Or.inl Q.nonneg_zero⟩

/-- Helper for Case 3 (`b ≥ 0`, `d ≤ 0`) of `nonneg_add`. -/
private theorem nonneg_add_mixed {a b c d : Q}
    (hb : Q.nonneg b)
    (ha_cond : Q.nonneg a ∨ Q.le (Q.mul a a) (Q.mul (Q.ofInt 2) (Q.mul b b)))
    (hd : Q.nonneg (Q.neg d)) (hc : Q.nonneg c)
    (hc_cond : Q.le (Q.mul (Q.ofInt 2) (Q.mul d d)) (Q.mul c c)) :
    nonneg ⟨Q.add a c, Q.add b d⟩ := by
  have hd_sq : Q.mul (Q.neg d) (Q.neg d) = Q.mul d d := Q.neg_mul_neg d d
  rw [← hd_sq] at hc_cond
  rcases Q.nonneg_total (Q.add b d) with hbd | hbd_neg
  · -- Subcase 1: b + d ≥ 0
    left; refine ⟨hbd, ?_⟩
    rcases Q.nonneg_total (Q.add a c) with hac | hac_neg
    · exact Or.inl hac
    · right
      dsimp only
      -- a + c ≤ 0 and c ≥ 0 => a ≤ 0
      have ha_neg : Q.nonneg (Q.neg a) := by
        have h := Q.nonneg_add hac_neg hc
        have heq : Q.add (Q.neg (Q.add a c)) c = Q.neg a := by
          rw [Q.neg_add, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
        rwa [heq] at h
      have ha_le : Q.le (Q.mul (Q.neg a) (Q.neg a)) (Q.mul (Q.ofInt 2) (Q.mul b b)) := by
        rcases ha_cond with ha_nn | hle
        · have ha0 : a = Q.zero := Q.le_antisymm
            (by unfold Q.le Q.sub; rw [Q.zero_add]; exact ha_neg)
            (by rwa [← Q.nonneg_iff_le])
          rw [ha0]; simp only [Q.neg_mul_neg, Q.zero_mul]
          rw [← Q.nonneg_iff_le]; exact Q.nonneg_mul Q.nonneg_two (Q.nonneg_sq b)
        · rwa [Q.neg_mul_neg]
      -- Set u = -(a + c) ≥ 0, v = b + d ≥ 0, e = -d ≥ 0. Notice -a = u + c and b = v + e!
      let u := Q.neg (Q.add a c)
      let v := Q.add b d
      let e := Q.neg d
      have hu_eq : Q.add u c = Q.neg a := by
        dsimp only [u]; rw [Q.neg_add, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
      have hv_eq : Q.add v e = b := by
        dsimp only [v, e]; rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      have hu2 : Q.mul (Q.add a c) (Q.add a c) = Q.mul u u := (Q.neg_mul_neg _ _).symm
      rw [hu2]
      rcases Q.lt_or_le (Q.mul (Q.ofInt 2) (Q.mul v v)) (Q.mul u u) with hlt | hle
      · exfalso
        have hstrict := Q.two_sq_add_lt hac_neg hbd hc hd hlt hc_cond
        rw [hv_eq, hu_eq] at hstrict
        exact Q.not_lt_of_le ha_le hstrict
      · exact hle
  · -- Subcase 2: b + d ≤ 0, i.e., e := -(b + d) ≥ 0, so -d = b + e
    right
    dsimp only
    let e := Q.neg (Q.add b d)
    have he : Q.nonneg e := hbd_neg
    have hnd_eq : Q.add b e = Q.neg d := by
      dsimp only [e]; rw [Q.neg_add, ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
    have he_sq : Q.mul (Q.add b d) (Q.add b d) = Q.mul e e := (Q.neg_mul_neg _ _).symm
    rcases Q.nonneg_total a with ha_nn | ha_neg
    · -- a ≥ 0 => a + c ≥ 0, and 2 e^2 ≤ 2(b+e)^2 = 2(-d)^2 ≤ c^2 ≤ (a+c)^2
      have hac : Q.nonneg (Q.add a c) := Q.nonneg_add ha_nn hc
      refine ⟨hbd_neg, hac, ?_⟩
      rw [he_sq]
      have h1 : Q.le e (Q.neg d) := by
        rw [← hnd_eq]; unfold Q.le Q.sub
        rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero]; exact hb
      have h2 : Q.le (Q.mul (Q.ofInt 2) (Q.mul e e)) (Q.mul (Q.ofInt 2) (Q.mul (Q.neg d) (Q.neg d))) :=
        Q.mul_le_mul_of_nonneg (Q.sq_le_sq_of_nonneg he h1) Q.nonneg_two
      have h3 : Q.le c (Q.add a c) := by
        unfold Q.le Q.sub; rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero]; exact ha_nn
      have h4 : Q.le (Q.mul c c) (Q.mul (Q.add a c) (Q.add a c)) :=
        Q.sq_le_sq_of_nonneg hc h3
      exact Q.le_trans (Q.le_trans h2 hc_cond) h4
    · -- a ≤ 0 => (-a)^2 ≤ 2 b^2
      have ha_le : Q.le (Q.mul (Q.neg a) (Q.neg a)) (Q.mul (Q.ofInt 2) (Q.mul b b)) := by
        rcases ha_cond with ha_nn | hle
        · have ha0 : a = Q.zero := Q.le_antisymm
            (by unfold Q.le Q.sub; rw [Q.zero_add]; exact ha_neg)
            (by rwa [← Q.nonneg_iff_le])
          rw [ha0]; simp only [Q.neg_mul_neg, Q.zero_mul]
          rw [← Q.nonneg_iff_le]; exact Q.nonneg_mul Q.nonneg_two (Q.nonneg_sq b)
        · rwa [Q.neg_mul_neg]
      -- First prove 0 ≤ a + c:
      have hac : Q.nonneg (Q.add a c) := by
        rcases Q.nonneg_total (Q.add a c) with hok | hneg
        · exact hok
        · -- c ≤ -a => c^2 ≤ (-a)^2 ≤ 2 b^2 ≤ 2 (b+e)^2 ≤ c^2 => c = -a => a + c = 0!
          have hc_le_na : Q.le c (Q.neg a) := by
            unfold Q.le Q.sub
            have heq : Q.add (Q.neg a) (Q.neg c) = Q.neg (Q.add a c) := (Q.neg_add a c).symm
            rwa [heq]
          have hb_le_nd : Q.le b (Q.neg d) := by
            rw [← hnd_eq]; unfold Q.le Q.sub
            rw [Q.add_comm b e, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]; exact he
          have hchain1 : Q.le (Q.mul c c) (Q.mul (Q.neg a) (Q.neg a)) :=
            Q.sq_le_sq_of_nonneg hc hc_le_na
          have hchain2 : Q.le (Q.mul (Q.ofInt 2) (Q.mul b b))
                              (Q.mul (Q.ofInt 2) (Q.mul (Q.neg d) (Q.neg d))) :=
            Q.mul_le_mul_of_nonneg (Q.sq_le_sq_of_nonneg hb hb_le_nd) Q.nonneg_two
          have hsq_eq : Q.mul c c = Q.mul (Q.neg a) (Q.neg a) :=
            Q.le_antisymm hchain1 (Q.le_trans ha_le (Q.le_trans hchain2 hc_cond))
          have hna_le_c : Q.le (Q.neg a) c := Q.le_of_sq_le_sq ha_neg hc (by rw [hsq_eq]; exact Q.le_refl _)
          have heq_ac : c = Q.neg a := Q.le_antisymm hc_le_na hna_le_c
          rw [heq_ac, Q.add_neg_cancel]; exact Q.nonneg_zero
      refine ⟨hbd_neg, hac, ?_⟩
      rw [he_sq]
      rcases Q.lt_or_le (Q.mul (Q.add a c) (Q.add a c)) (Q.mul (Q.ofInt 2) (Q.mul e e)) with hlt | hle
      · exfalso
        have hstrict := Q.sq_add_lt_two hac he ha_neg hb hlt ha_le
        have h1 : Q.add (Q.add a c) (Q.neg a) = c := by
          rw [Q.add_comm a c, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
        have h2 : Q.add e b = Q.neg d := by rw [Q.add_comm, hnd_eq]
        rw [h1, h2] at hstrict
        exact Q.not_lt_of_le hc_cond hstrict
      · exact hle

theorem nonneg_add {x y : QSqrt2} (hx : nonneg x) (hy : nonneg y) : nonneg (add x y) := by
  cases x with | mk a b =>
  cases y with | mk c d =>
  dsimp only [add]
  rcases hx with ⟨hb, ha_cond⟩ | ⟨hb_neg, ha, ha_cond⟩
  · rcases hy with ⟨hd, hc_cond⟩ | ⟨hd_neg, hc, hc_cond⟩
    · -- Both b ≥ 0 and d ≥ 0
      left; refine ⟨Q.nonneg_add hb hd, ?_⟩
      rcases Q.nonneg_total (Q.add a c) with hac | hac_neg
      · exact Or.inl hac
      · right
        dsimp only
        rcases Q.nonneg_total a with ha_nn | ha_neg
        · -- a ≥ 0 and a + c ≤ 0 => c ≤ 0, 0 ≤ -(a+c) ≤ -c
          have hc_neg : Q.nonneg (Q.neg c) := by
            have h := Q.nonneg_add hac_neg ha_nn
            have heq : Q.add (Q.neg (Q.add a c)) a = Q.neg c := by
              rw [Q.neg_add, Q.add_comm (Q.neg a) (Q.neg c), Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
            rwa [heq] at h
          have hc_le : Q.le (Q.mul (Q.neg c) (Q.neg c)) (Q.mul (Q.ofInt 2) (Q.mul d d)) := by
            rcases hc_cond with hc_nn | hle
            · have hc0 : c = Q.zero := Q.le_antisymm
                (by unfold Q.le Q.sub; rw [Q.zero_add]; exact hc_neg)
                (by rwa [← Q.nonneg_iff_le])
              rw [hc0]; simp only [Q.neg_mul_neg, Q.zero_mul]
              rw [← Q.nonneg_iff_le]; exact Q.nonneg_mul Q.nonneg_two (Q.nonneg_sq d)
            · rwa [Q.neg_mul_neg]
          have hle1 : Q.le (Q.neg (Q.add a c)) (Q.neg c) := by
            unfold Q.le Q.sub
            rw [Q.neg_neg, Q.add_comm (Q.neg c) (Q.add a c), Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
            exact ha_nn
          have hle2 : Q.le d (Q.add b d) := by
            unfold Q.le Q.sub; rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero]; exact hb
          rw [← Q.neg_mul_neg (Q.add a c)]
          exact Q.le_trans (Q.sq_le_sq_of_nonneg hac_neg hle1)
            (Q.le_trans hc_le (Q.mul_le_mul_of_nonneg (Q.sq_le_sq_of_nonneg hd hle2) Q.nonneg_two))
        · rcases Q.nonneg_total c with hc_nn | hc_neg
          · -- c ≥ 0 and a + c ≤ 0 => a ≤ 0, 0 ≤ -(a+c) ≤ -a
            have ha_le : Q.le (Q.mul (Q.neg a) (Q.neg a)) (Q.mul (Q.ofInt 2) (Q.mul b b)) := by
              rcases ha_cond with ha_nn | hle
              · have ha0 : a = Q.zero := Q.le_antisymm
                  (by unfold Q.le Q.sub; rw [Q.zero_add]; exact ha_neg)
                  (by rwa [← Q.nonneg_iff_le])
                rw [ha0]; simp only [Q.neg_mul_neg, Q.zero_mul]
                rw [← Q.nonneg_iff_le]; exact Q.nonneg_mul Q.nonneg_two (Q.nonneg_sq b)
              · rwa [Q.neg_mul_neg]
            have hle1 : Q.le (Q.neg (Q.add a c)) (Q.neg a) := by
              unfold Q.le Q.sub
              rw [Q.neg_neg, Q.add_comm a c, Q.add_comm (Q.neg a) (Q.add c a),
                  Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
              exact hc_nn
            have hle2 : Q.le b (Q.add b d) := by
              unfold Q.le Q.sub; rw [Q.add_comm b d, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]; exact hd
            rw [← Q.neg_mul_neg (Q.add a c)]
            exact Q.le_trans (Q.sq_le_sq_of_nonneg hac_neg hle1)
              (Q.le_trans ha_le (Q.mul_le_mul_of_nonneg (Q.sq_le_sq_of_nonneg hb hle2) Q.nonneg_two))
          · -- Both a ≤ 0 and c ≤ 0
            have ha_le : Q.le (Q.mul (Q.neg a) (Q.neg a)) (Q.mul (Q.ofInt 2) (Q.mul b b)) := by
              rcases ha_cond with ha_nn | hle
              · have ha0 : a = Q.zero := Q.le_antisymm
                  (by unfold Q.le Q.sub; rw [Q.zero_add]; exact ha_neg)
                  (by rwa [← Q.nonneg_iff_le])
                rw [ha0]; simp only [Q.neg_mul_neg, Q.zero_mul]
                rw [← Q.nonneg_iff_le]; exact Q.nonneg_mul Q.nonneg_two (Q.nonneg_sq b)
              · rwa [Q.neg_mul_neg]
            have hc_le : Q.le (Q.mul (Q.neg c) (Q.neg c)) (Q.mul (Q.ofInt 2) (Q.mul d d)) := by
              rcases hc_cond with hc_nn | hle
              · have hc0 : c = Q.zero := Q.le_antisymm
                  (by unfold Q.le Q.sub; rw [Q.zero_add]; exact hc_neg)
                  (by rwa [← Q.nonneg_iff_le])
                rw [hc0]; simp only [Q.neg_mul_neg, Q.zero_mul]
                rw [← Q.nonneg_iff_le]; exact Q.nonneg_mul Q.nonneg_two (Q.nonneg_sq d)
              · rwa [Q.neg_mul_neg]
            have h := Q.sq_add_le_two ha_neg hb hc_neg hd ha_le hc_le
            rwa [← Q.neg_add, Q.neg_mul_neg] at h
    · -- b ≥ 0, d ≤ 0
      exact nonneg_add_mixed hb ha_cond hd_neg hc hc_cond
  · rcases hy with ⟨hd, hc_cond⟩ | ⟨hd_neg, hc, hc_cond⟩
    · -- b ≤ 0, d ≥ 0 (symmetric to b ≥ 0, d ≤ 0)
      rw [Q.add_comm a c, Q.add_comm b d]
      exact nonneg_add_mixed hd hc_cond hb_neg ha ha_cond
    · -- Both b ≤ 0 and d ≤ 0
      right; dsimp only
      refine ⟨by rw [Q.neg_add]; exact Q.nonneg_add hb_neg hd_neg, Q.nonneg_add ha hc, ?_⟩
      rw [← Q.neg_mul_neg b] at ha_cond
      rw [← Q.neg_mul_neg d] at hc_cond
      have h := Q.two_sq_add_le ha hb_neg hc hd_neg ha_cond hc_cond
      rwa [← Q.neg_add, Q.neg_mul_neg] at h

theorem nonneg_of_double {x : QSqrt2} (h : nonneg (add x x)) : nonneg x := by
  cases x with | mk a b =>
  dsimp only [nonneg, add] at h ⊢
  have hcancel4 :
      Q.le (Q.mul (Q.ofInt 2) (Q.mul (Q.add b b) (Q.add b b))) (Q.mul (Q.add a a) (Q.add a a)) →
      Q.le (Q.mul (Q.ofInt 2) (Q.mul b b)) (Q.mul a a) := by
    intro hle
    unfold Q.le Q.sub at hle ⊢
    have ha4 : Q.mul (Q.add a a) (Q.add a a) =
        Q.add (Q.add (Q.mul a a) (Q.mul a a)) (Q.add (Q.mul a a) (Q.mul a a)) := by
      rw [Q.left_distrib, Q.right_distrib]
    have hb4 : Q.mul (Q.ofInt 2) (Q.mul (Q.add b b) (Q.add b b)) =
        Q.add (Q.add (Q.mul (Q.ofInt 2) (Q.mul b b)) (Q.mul (Q.ofInt 2) (Q.mul b b)))
              (Q.add (Q.mul (Q.ofInt 2) (Q.mul b b)) (Q.mul (Q.ofInt 2) (Q.mul b b))) := by
      rw [Q.left_distrib, Q.right_distrib, Q.left_distrib, Q.left_distrib]
    have h4 : Q.add (Q.mul (Q.add a a) (Q.add a a))
                    (Q.neg (Q.mul (Q.ofInt 2) (Q.mul (Q.add b b) (Q.add b b)))) =
              Q.add (Q.add (Q.add (Q.mul a a) (Q.neg (Q.mul (Q.ofInt 2) (Q.mul b b))))
                           (Q.add (Q.mul a a) (Q.neg (Q.mul (Q.ofInt 2) (Q.mul b b)))))
                    (Q.add (Q.add (Q.mul a a) (Q.neg (Q.mul (Q.ofInt 2) (Q.mul b b))))
                           (Q.add (Q.mul a a) (Q.neg (Q.mul (Q.ofInt 2) (Q.mul b b))))) := by
      rw [ha4, hb4, Q.neg_add, Q.neg_add, Q.add4]
      rw [Q.add4 (Q.mul a a)]
    rw [h4] at hle
    exact Q.nonneg_of_double (Q.nonneg_of_double hle)
  have hcancel4' :
      Q.le (Q.mul (Q.add a a) (Q.add a a)) (Q.mul (Q.ofInt 2) (Q.mul (Q.add b b) (Q.add b b))) →
      Q.le (Q.mul a a) (Q.mul (Q.ofInt 2) (Q.mul b b)) := by
    intro hle
    unfold Q.le Q.sub at hle ⊢
    have ha4 : Q.mul (Q.add a a) (Q.add a a) =
        Q.add (Q.add (Q.mul a a) (Q.mul a a)) (Q.add (Q.mul a a) (Q.mul a a)) := by
      rw [Q.left_distrib, Q.right_distrib]
    have hb4 : Q.mul (Q.ofInt 2) (Q.mul (Q.add b b) (Q.add b b)) =
        Q.add (Q.add (Q.mul (Q.ofInt 2) (Q.mul b b)) (Q.mul (Q.ofInt 2) (Q.mul b b)))
              (Q.add (Q.mul (Q.ofInt 2) (Q.mul b b)) (Q.mul (Q.ofInt 2) (Q.mul b b))) := by
      rw [Q.left_distrib, Q.right_distrib, Q.left_distrib, Q.left_distrib]
    have h4 : Q.add (Q.mul (Q.ofInt 2) (Q.mul (Q.add b b) (Q.add b b)))
                    (Q.neg (Q.mul (Q.add a a) (Q.add a a))) =
              Q.add (Q.add (Q.add (Q.mul (Q.ofInt 2) (Q.mul b b)) (Q.neg (Q.mul a a)))
                           (Q.add (Q.mul (Q.ofInt 2) (Q.mul b b)) (Q.neg (Q.mul a a))))
                    (Q.add (Q.add (Q.mul (Q.ofInt 2) (Q.mul b b)) (Q.neg (Q.mul a a)))
                           (Q.add (Q.mul (Q.ofInt 2) (Q.mul b b)) (Q.neg (Q.mul a a)))) := by
      rw [ha4, hb4, Q.neg_add, Q.neg_add, Q.add4]
      rw [Q.add4 (Q.mul (Q.ofInt 2) (Q.mul b b))]
    rw [h4] at hle
    exact Q.nonneg_of_double (Q.nonneg_of_double hle)
  rcases h with ⟨hbb, haa | hle⟩ | ⟨hbb_neg, haa, hle⟩
  · exact Or.inl ⟨Q.nonneg_of_double hbb, Or.inl (Q.nonneg_of_double haa)⟩
  · exact Or.inl ⟨Q.nonneg_of_double hbb, Or.inr (hcancel4' hle)⟩
  · rw [Q.neg_add] at hbb_neg
    exact Or.inr ⟨Q.nonneg_of_double hbb_neg, Q.nonneg_of_double haa, hcancel4 hle⟩

/-- Every square in `ℚ[√2]` is non-negative: `0 ≤ x * x`. -/
theorem nonneg_sq (x : QSqrt2) : nonneg (mul x x) := by
  cases x with | mk a b =>
  dsimp only [nonneg, mul]
  have h1 : Q.nonneg (Q.add (Q.mul a a) (Q.mul (Q.ofInt 2) (Q.mul b b))) :=
    Q.nonneg_add (Q.nonneg_sq a) (Q.nonneg_mul Q.nonneg_two (Q.nonneg_sq b))
  rcases Q.nonneg_total (Q.add (Q.mul a b) (Q.mul b a)) with hpos | hneg
  · exact Or.inl ⟨hpos, Or.inl h1⟩
  · right
    refine ⟨hneg, h1, ?_⟩
    have h2ab : Q.add (Q.mul a b) (Q.mul b a) = Q.mul (Q.ofInt 2) (Q.mul a b) := by
      rw [Q.mul_comm b a, Q.ofInt_two_mul]
    rw [h2ab]
    have hmid : Q.mul (Q.ofInt 2) (Q.mul (Q.mul (Q.ofInt 2) (Q.mul a b)) (Q.mul (Q.ofInt 2) (Q.mul a b))) =
        Q.mul (Q.ofInt 2) (Q.mul (Q.ofInt 2) (Q.mul (Q.mul a a) (Q.mul (Q.ofInt 2) (Q.mul b b)))) := by
      have hab2 : Q.mul (Q.mul a b) (Q.mul a b) = Q.mul (Q.mul a a) (Q.mul b b) := by
        rw [Q.mul_assoc a b (Q.mul a b), ← Q.mul_assoc b a b, Q.mul_comm b a, Q.mul_assoc a b b, ← Q.mul_assoc]
      have hpull : Q.mul (Q.mul (Q.ofInt 2) (Q.mul a b)) (Q.mul (Q.ofInt 2) (Q.mul a b)) =
          Q.mul (Q.ofInt 2) (Q.mul (Q.ofInt 2) (Q.mul (Q.mul a b) (Q.mul a b))) := by
        rw [Q.mul_assoc (Q.ofInt 2), ← Q.mul_assoc (Q.mul a b) (Q.ofInt 2),
            Q.mul_comm (Q.mul a b) (Q.ofInt 2), Q.mul_assoc (Q.ofInt 2)]
      rw [hpull, hab2]
      congr 1; congr 1
      rw [← Q.mul_assoc (Q.ofInt 2) (Q.mul a a), Q.mul_comm (Q.ofInt 2) (Q.mul a a), Q.mul_assoc]
    rw [hmid]
    unfold Q.le
    rw [Q.sq_sub_identity (Q.mul a a) (Q.mul (Q.ofInt 2) (Q.mul b b))]
    exact Q.nonneg_sq _

instance instOrderedCommRing : OrderedCommRing QSqrt2 where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  le := le
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg_cancel := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := left_distrib
  le_refl := fun x => by unfold le sub; rw [add_neg_cancel]; exact nonneg_zero
  le_trans := fun {a b c} h1 h2 => by
    unfold le sub at h1 h2 ⊢
    have h := nonneg_add h1 h2
    have heq : add (add b (neg a)) (add c (neg b)) = add c (neg a) := by
      calc add (add b (neg a)) (add c (neg b))
          = add (add b (neg b)) (add (neg a) c) := by
              rw [add_comm c (neg b), add_assoc, ← add_assoc (neg a) (neg b) c,
                  add_comm (neg a) (neg b), add_assoc (neg b) (neg a) c, ← add_assoc]
        _ = add zero (add (neg a) c) := by rw [add_neg_cancel]
        _ = add c (neg a) := by rw [zero_add, add_comm]
    rwa [heq] at h
  add_le_add_left := fun {a b} c h => by
    unfold le sub at h ⊢
    have heq : add (add c b) (neg (add c a)) = add b (neg a) := by
      rw [neg_add, add_assoc, ← add_assoc b (neg c) (neg a), add_comm b (neg c),
          add_assoc (neg c) b (neg a), ← add_assoc, add_neg_cancel, zero_add]
    rwa [heq]
  le_of_double_nonneg := fun {a} h => by
    unfold le sub at h ⊢
    have h0 : neg zero = zero := by
      simp only [neg, zero]; congr 1 <;> exact Quot.sound (show qRel _ _ by unfold qRel negRaw QRaw.den; rfl)
    rw [h0, add_zero] at h ⊢
    exact nonneg_of_double h

end QSqrt2

end SchneewolfPhysics.Quantum

