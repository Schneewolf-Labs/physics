import SchneewolfPhysics.Quantum.QSqrt2

/-!
# Claim C3 — Exact 2-Qubit Quantum Witness Saturating Tsirelson's Bound

We construct an exact 2-qubit quantum witness over the ordered commutative ring
`QSqrt2 = ℚ[√2]` (zero floating-point approximation, zero Mathlib):

- `Mat4`: `4 × 4` real matrices over `QSqrt2`, instantiating `StarAlg Mat4`
  with matrix transpose as the *-involution.
- `witnessObs : CHSHObservables Mat4`:
  `A0 = Z ⊗ I`, `A1 = X ⊗ I`, `B0 = I ⊗ (Z + X)/√2`, `B1 = I ⊗ (Z - X)/√2`.
- `phiPlus : Vec4`: the maximally entangled Bell state `|Φ⁺⟩ = (1/√2, 0, 0, 1/√2)`.
- `omegaPhiPlus : PositiveState Mat4 QSqrt2`: the exact pure quantum state
  `ω(M) = ⟨Φ⁺| M |Φ⁺⟩`, with positivity proved algebraically via
  `⟨Φ⁺| Mᵀ M |Φ⁺⟩ = ∑_{k=0}^3 (M |Φ⁺⟩)_k² ≥ 0`.

Headline verified theorems:
1. `tsirelson_witness_eigenvector`: `S |Φ⁺⟩ = 2√2 |Φ⁺⟩`.
2. `tsirelson_witness_expectation`: `ω(S) = 2√2`.
3. `tsirelson_witness_sq_eq_eight`: `ω(S)² = 8` (exact zero-slack saturation of C2).
4. `tsirelson_witness_violates_bell`: `4 < ω(S)²` (strict violation of C1).
5. `tsirelson_witness_annihilates_sos`: all three SOS certificate operators
   `P_A = {A0, A1}`, `P_B = {B0, B1}`, and `N = [A0, A1] - [B0, B1]` annihilate `|Φ⁺⟩`.
-/

namespace SchneewolfPhysics.Quantum

/-! ### Exact `QSqrt2` Equality Helper & 4-Term Sums -/

private theorem q_eq_of_raw {x y : QRaw} (h : x.num * y.den = y.num * x.den) :
    Quot.mk qRel x = Quot.mk qRel y :=
  Quot.sound h

private theorem qsqrt2_eq_of_raw {a1 b1 a2 b2 : QRaw}
    (ha : a1.num * a2.den = a2.num * a1.den)
    (hb : b1.num * b2.den = b2.num * b1.den) :
    (⟨Quot.mk qRel a1, Quot.mk qRel b1⟩ : QSqrt2) = ⟨Quot.mk qRel a2, Quot.mk qRel b2⟩ := by
  congr 1
  · exact q_eq_of_raw ha
  · exact q_eq_of_raw hb

private theorem qsqrt2_neg_zero : QSqrt2.neg QSqrt2.zero = QSqrt2.zero :=
  qsqrt2_eq_of_raw rfl rfl

private theorem qsqrt2_neg_neg (x : QSqrt2) : QSqrt2.neg (QSqrt2.neg x) = x := by
  cases x; simp only [QSqrt2.neg, Q.neg_neg]

private theorem qsqrt2_mul_neg (x y : QSqrt2) :
    QSqrt2.mul x (QSqrt2.neg y) = QSqrt2.neg (QSqrt2.mul x y) := by
  cases x; cases y
  simp only [QSqrt2.mul, QSqrt2.neg, Q.mul_neg, Q.neg_add]

private theorem qsqrt2_neg_mul (x y : QSqrt2) :
    QSqrt2.mul (QSqrt2.neg x) y = QSqrt2.neg (QSqrt2.mul x y) := by
  rw [QSqrt2.mul_comm, qsqrt2_mul_neg, QSqrt2.mul_comm]

private theorem qsqrt2_add4 (u v w z : QSqrt2) :
    QSqrt2.add (QSqrt2.add u v) (QSqrt2.add w z) =
      QSqrt2.add (QSqrt2.add u w) (QSqrt2.add v z) := by
  rw [QSqrt2.add_assoc, ← QSqrt2.add_assoc v w z, QSqrt2.add_comm v w,
      QSqrt2.add_assoc w v z, ← QSqrt2.add_assoc]

private theorem qsqrt2_mul_rearrange (vi Mki Mkj vj : QSqrt2) :
    QSqrt2.mul vi (QSqrt2.mul (QSqrt2.mul Mki Mkj) vj) =
      QSqrt2.mul (QSqrt2.mul Mki vi) (QSqrt2.mul Mkj vj) := by
  calc QSqrt2.mul vi (QSqrt2.mul (QSqrt2.mul Mki Mkj) vj)
      = QSqrt2.mul vi (QSqrt2.mul Mki (QSqrt2.mul Mkj vj)) := by rw [QSqrt2.mul_assoc]
    _ = QSqrt2.mul (QSqrt2.mul vi Mki) (QSqrt2.mul Mkj vj) := by rw [← QSqrt2.mul_assoc]
    _ = QSqrt2.mul (QSqrt2.mul Mki vi) (QSqrt2.mul Mkj vj) := by rw [QSqrt2.mul_comm vi Mki]

/-- Explicit 4-term sum over `Fin 4` (no `List` dependency). -/
def sum4 (f : Fin 4 → QSqrt2) : QSqrt2 :=
  QSqrt2.add (QSqrt2.add (f 0) (f 1)) (QSqrt2.add (f 2) (f 3))

theorem sum4_add (f g : Fin 4 → QSqrt2) :
    sum4 (fun i => QSqrt2.add (f i) (g i)) = QSqrt2.add (sum4 f) (sum4 g) := by
  unfold sum4
  rw [qsqrt2_add4 (f 0) (g 0) (f 1) (g 1),
      qsqrt2_add4 (f 2) (g 2) (f 3) (g 3),
      qsqrt2_add4]

theorem sum4_neg (f : Fin 4 → QSqrt2) :
    sum4 (fun i => QSqrt2.neg (f i)) = QSqrt2.neg (sum4 f) := by
  unfold sum4
  rw [QSqrt2.neg_add, QSqrt2.neg_add, QSqrt2.neg_add]

theorem sum4_mul_left (c : QSqrt2) (f : Fin 4 → QSqrt2) :
    sum4 (fun i => QSqrt2.mul c (f i)) = QSqrt2.mul c (sum4 f) := by
  unfold sum4
  rw [QSqrt2.left_distrib, QSqrt2.left_distrib, QSqrt2.left_distrib]

theorem sum4_mul_right (f : Fin 4 → QSqrt2) (c : QSqrt2) :
    sum4 (fun i => QSqrt2.mul (f i) c) = QSqrt2.mul (sum4 f) c := by
  unfold sum4
  rw [QSqrt2.right_distrib, QSqrt2.right_distrib, QSqrt2.right_distrib]

theorem sum4_swap (f : Fin 4 → Fin 4 → QSqrt2) :
    sum4 (fun i => sum4 (fun j => f i j)) = sum4 (fun j => sum4 (fun i => f i j)) := by
  let r0 := fun j => f 0 j
  let r1 := fun j => f 1 j
  let r2 := fun j => f 2 j
  let r3 := fun j => f 3 j
  have h01 : QSqrt2.add (sum4 r0) (sum4 r1) = sum4 (fun j => QSqrt2.add (r0 j) (r1 j)) :=
    (sum4_add r0 r1).symm
  have h23 : QSqrt2.add (sum4 r2) (sum4 r3) = sum4 (fun j => QSqrt2.add (r2 j) (r3 j)) :=
    (sum4_add r2 r3).symm
  have hall : QSqrt2.add (sum4 (fun j => QSqrt2.add (r0 j) (r1 j)))
                         (sum4 (fun j => QSqrt2.add (r2 j) (r3 j))) =
      sum4 (fun j => QSqrt2.add (QSqrt2.add (r0 j) (r1 j)) (QSqrt2.add (r2 j) (r3 j))) :=
    (sum4_add _ _).symm
  calc sum4 (fun i => sum4 (fun j => f i j))
      = QSqrt2.add (QSqrt2.add (sum4 r0) (sum4 r1)) (QSqrt2.add (sum4 r2) (sum4 r3)) := rfl
    _ = sum4 (fun j => QSqrt2.add (QSqrt2.add (r0 j) (r1 j)) (QSqrt2.add (r2 j) (r3 j))) := by
        rw [h01, h23, hall]
    _ = sum4 (fun j => sum4 (fun i => f i j)) := rfl

theorem sum4_nonneg {f : Fin 4 → QSqrt2} (h : ∀ i : Fin 4, QSqrt2.nonneg (f i)) :
    QSqrt2.nonneg (sum4 f) :=
  QSqrt2.nonneg_add (QSqrt2.nonneg_add (h 0) (h 1)) (QSqrt2.nonneg_add (h 2) (h 3))

/-! ### `4 × 4` Matrices and Vectors over `QSqrt2` -/

abbrev Vec4 := Fin 4 → QSqrt2
abbrev Mat4 := Fin 4 → Fin 4 → QSqrt2

def vecZero : Vec4 := fun _ => QSqrt2.zero
def vecSmul (c : QSqrt2) (v : Vec4) : Vec4 := fun i => QSqrt2.mul c (v i)
def dot4 (u v : Vec4) : QSqrt2 := sum4 (fun i => QSqrt2.mul (u i) (v i))
def matVec (M : Mat4) (v : Vec4) : Vec4 := fun i => sum4 (fun j => QSqrt2.mul (M i j) (v j))

def zeroM : Mat4 := fun _ _ => QSqrt2.zero
def oneM : Mat4 := fun i j => if i = j then QSqrt2.one else QSqrt2.zero
def addM (M N : Mat4) : Mat4 := fun i j => QSqrt2.add (M i j) (N i j)
def negM (M : Mat4) : Mat4 := fun i j => QSqrt2.neg (M i j)
def transM (M : Mat4) : Mat4 := fun i j => M j i
def smulM (c : QSqrt2) (M : Mat4) : Mat4 := fun i j => QSqrt2.mul c (M i j)
def mulM (M N : Mat4) : Mat4 := fun i j => sum4 (fun k => QSqrt2.mul (M i k) (N k j))

private theorem sum4_kronecker_left (i : Fin 4) (f : Fin 4 → QSqrt2) :
    sum4 (fun k => QSqrt2.mul (if i = k then QSqrt2.one else QSqrt2.zero) (f k)) = f i := by
  unfold sum4
  match i with
  | ⟨0, _⟩ => simp [QSqrt2.one_mul, QSqrt2.zero_mul, QSqrt2.add_zero, QSqrt2.zero_add]
  | ⟨1, _⟩ => simp [QSqrt2.one_mul, QSqrt2.zero_mul, QSqrt2.add_zero, QSqrt2.zero_add]
  | ⟨2, _⟩ => simp [QSqrt2.one_mul, QSqrt2.zero_mul, QSqrt2.add_zero, QSqrt2.zero_add]
  | ⟨3, _⟩ => simp [QSqrt2.one_mul, QSqrt2.zero_mul, QSqrt2.add_zero, QSqrt2.zero_add]

private theorem sum4_kronecker_right (j : Fin 4) (f : Fin 4 → QSqrt2) :
    sum4 (fun k => QSqrt2.mul (f k) (if k = j then QSqrt2.one else QSqrt2.zero)) = f j := by
  unfold sum4
  match j with
  | ⟨0, _⟩ => simp [QSqrt2.mul_one, QSqrt2.mul_zero, QSqrt2.add_zero, QSqrt2.zero_add]
  | ⟨1, _⟩ => simp [QSqrt2.mul_one, QSqrt2.mul_zero, QSqrt2.add_zero, QSqrt2.zero_add]
  | ⟨2, _⟩ => simp [QSqrt2.mul_one, QSqrt2.mul_zero, QSqrt2.add_zero, QSqrt2.zero_add]
  | ⟨3, _⟩ => simp [QSqrt2.mul_one, QSqrt2.mul_zero, QSqrt2.add_zero, QSqrt2.zero_add]

instance instStarAlgMat4 : StarAlg Mat4 where
  zero := zeroM
  one := oneM
  add := addM
  neg := negM
  mul := mulM
  star := transM
  add_assoc := fun A B C => funext fun i => funext fun j => QSqrt2.add_assoc _ _ _
  add_comm := fun A B => funext fun i => funext fun j => QSqrt2.add_comm _ _
  zero_add := fun A => funext fun i => funext fun j => QSqrt2.zero_add _
  add_neg_cancel := fun A => funext fun i => funext fun j => QSqrt2.add_neg_cancel _
  mul_assoc := fun A B C => funext fun i => funext fun j => by
    unfold mulM
    have h1 : sum4 (fun k => QSqrt2.mul (sum4 (fun l => QSqrt2.mul (A i l) (B l k))) (C k j)) =
        sum4 (fun k => sum4 (fun l => QSqrt2.mul (QSqrt2.mul (A i l) (B l k)) (C k j))) := by
      congr 1; funext k; rw [← sum4_mul_right]
    have h2 : sum4 (fun l => QSqrt2.mul (A i l) (sum4 (fun k => QSqrt2.mul (B l k) (C k j)))) =
        sum4 (fun l => sum4 (fun k => QSqrt2.mul (A i l) (QSqrt2.mul (B l k) (C k j)))) := by
      congr 1; funext l; rw [← sum4_mul_left]
    rw [h1, h2, sum4_swap]
    congr 1; funext l; congr 1; funext k; exact QSqrt2.mul_assoc _ _ _
  one_mul := fun A => funext fun i => funext fun j => sum4_kronecker_left i (fun k => A k j)
  mul_one := fun A => funext fun i => funext fun j => sum4_kronecker_right j (fun k => A i k)
  left_distrib := fun A B C => funext fun i => funext fun j => by
    unfold mulM addM
    rw [← sum4_add]
    congr 1; funext k; exact QSqrt2.left_distrib _ _ _
  right_distrib := fun A B C => funext fun i => funext fun j => by
    unfold mulM addM
    rw [← sum4_add]
    congr 1; funext k; exact QSqrt2.right_distrib _ _ _
  star_add := fun _ _ => rfl
  star_neg := fun _ => rfl
  star_mul := fun A B => funext fun i => funext fun j => by
    unfold transM mulM
    congr 1; funext k; exact QSqrt2.mul_comm _ _
  star_one := funext fun i => funext fun j => by
    unfold transM oneM
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := fun heq => h heq.symm
      simp [h, h']
  star_star := fun _ => rfl

/-! ### Exact Bell State `|Φ⁺⟩` and `PositiveState Mat4 QSqrt2` -/

/-- The maximally entangled two-qubit Bell state `|Φ⁺⟩ = (1/√2, 0, 0, 1/√2)`. -/
def phiPlus : Vec4 := fun i =>
  match i.val with
  | 0 => QSqrt2.invSqrt2
  | 3 => QSqrt2.invSqrt2
  | _ => QSqrt2.zero

private theorem dot4_transpose_mul (M : Mat4) (v : Vec4) :
    dot4 v (matVec (mulM (transM M) M) v) =
      sum4 (fun k => QSqrt2.mul (matVec M v k) (matVec M v k)) := by
  unfold dot4 matVec mulM transM
  have hlhs : sum4 (fun i => QSqrt2.mul (v i)
        (sum4 (fun j => QSqrt2.mul (sum4 (fun k => QSqrt2.mul (M k i) (M k j))) (v j)))) =
      sum4 (fun i => sum4 (fun j => sum4 (fun k =>
        QSqrt2.mul (QSqrt2.mul (M k i) (v i)) (QSqrt2.mul (M k j) (v j))))) := by
    congr 1; funext i
    rw [← sum4_mul_left]
    congr 1; funext j
    rw [← sum4_mul_right, ← sum4_mul_left]
    congr 1; funext k
    exact qsqrt2_mul_rearrange (v i) (M k i) (M k j) (v j)
  have hrhs : sum4 (fun k => QSqrt2.mul (sum4 (fun i => QSqrt2.mul (M k i) (v i)))
        (sum4 (fun j => QSqrt2.mul (M k j) (v j)))) =
      sum4 (fun k => sum4 (fun i => sum4 (fun j =>
        QSqrt2.mul (QSqrt2.mul (M k i) (v i)) (QSqrt2.mul (M k j) (v j))))) := by
    congr 1; funext k
    rw [← sum4_mul_right]
    congr 1; funext i
    rw [← sum4_mul_left]
  rw [hlhs, hrhs]
  rw [sum4_swap (fun i j => sum4 (fun k => QSqrt2.mul (QSqrt2.mul (M k i) (v i)) (QSqrt2.mul (M k j) (v j))))]
  have hswap1 : sum4 (fun j => sum4 (fun i => sum4 (fun k =>
      QSqrt2.mul (QSqrt2.mul (M k i) (v i)) (QSqrt2.mul (M k j) (v j))))) =
    sum4 (fun j => sum4 (fun k => sum4 (fun i =>
      QSqrt2.mul (QSqrt2.mul (M k i) (v i)) (QSqrt2.mul (M k j) (v j))))) := by
    congr 1; funext j; exact sum4_swap _
  rw [hswap1, sum4_swap]
  congr 1; funext k; exact sum4_swap _

private theorem phiPlus_norm_one : dot4 phiPlus phiPlus = QSqrt2.one := by
  exact qsqrt2_eq_of_raw rfl rfl

/-- The exact pure quantum state `ω(M) = ⟨Φ⁺| M |Φ⁺⟩` as a `PositiveState Mat4 QSqrt2`. -/
noncomputable def omegaPhiPlus : PositiveState Mat4 QSqrt2 where
  smul := smulM
  ω := fun M => dot4 phiPlus (matVec M phiPlus)
  star_smul := fun _ _ => rfl
  smul_mul_left := fun k M N => funext fun i => funext fun j => by
    change sum4 (fun l => QSqrt2.mul (QSqrt2.mul k (M i l)) (N l j)) =
      QSqrt2.mul k (sum4 (fun l => QSqrt2.mul (M i l) (N l j)))
    rw [← sum4_mul_left]
    congr 1; funext l; exact QSqrt2.mul_assoc _ _ _
  smul_mul_right := fun k M N => funext fun i => funext fun j => by
    change sum4 (fun l => QSqrt2.mul (M i l) (QSqrt2.mul k (N l j))) =
      QSqrt2.mul k (sum4 (fun l => QSqrt2.mul (M i l) (N l j)))
    rw [← sum4_mul_left]
    congr 1; funext l
    rw [← QSqrt2.mul_assoc, QSqrt2.mul_comm (M i l) k, QSqrt2.mul_assoc]
  smul_smul := fun k1 k2 M => funext fun i => funext fun j => by
    change QSqrt2.mul k1 (QSqrt2.mul k2 (M i j)) = QSqrt2.mul (QSqrt2.mul k1 k2) (M i j)
    exact (QSqrt2.mul_assoc k1 k2 (M i j)).symm
  map_add := fun M N => by
    change sum4 (fun i => QSqrt2.mul (phiPlus i)
        (sum4 (fun j => QSqrt2.mul (QSqrt2.add (M i j) (N i j)) (phiPlus j)))) =
      QSqrt2.add (sum4 (fun i => QSqrt2.mul (phiPlus i) (sum4 (fun j => QSqrt2.mul (M i j) (phiPlus j)))))
                 (sum4 (fun i => QSqrt2.mul (phiPlus i) (sum4 (fun j => QSqrt2.mul (N i j) (phiPlus j)))))
    have h1 : ∀ i, sum4 (fun j => QSqrt2.mul (QSqrt2.add (M i j) (N i j)) (phiPlus j)) =
        QSqrt2.add (sum4 (fun j => QSqrt2.mul (M i j) (phiPlus j)))
                   (sum4 (fun j => QSqrt2.mul (N i j) (phiPlus j))) := fun i => by
      rw [← sum4_add]; congr 1; funext j; exact QSqrt2.right_distrib _ _ _
    simp only [h1, QSqrt2.left_distrib, sum4_add]
  map_neg := fun M => by
    change sum4 (fun i => QSqrt2.mul (phiPlus i)
        (sum4 (fun j => QSqrt2.mul (QSqrt2.neg (M i j)) (phiPlus j)))) =
      QSqrt2.neg (sum4 (fun i => QSqrt2.mul (phiPlus i) (sum4 (fun j => QSqrt2.mul (M i j) (phiPlus j)))))
    have h1 : ∀ i, sum4 (fun j => QSqrt2.mul (QSqrt2.neg (M i j)) (phiPlus j)) =
        QSqrt2.neg (sum4 (fun j => QSqrt2.mul (M i j) (phiPlus j))) := fun i => by
      rw [← sum4_neg]; congr 1; funext j; exact qsqrt2_neg_mul _ _
    simp only [h1, qsqrt2_mul_neg, sum4_neg]
  map_one := by
    have h1 : matVec oneM phiPlus = phiPlus := funext fun i => sum4_kronecker_left i phiPlus
    change dot4 phiPlus (matVec oneM phiPlus) = QSqrt2.one
    rw [h1]
    exact phiPlus_norm_one
  map_smul := fun k M => by
    change sum4 (fun i => QSqrt2.mul (phiPlus i)
        (sum4 (fun j => QSqrt2.mul (QSqrt2.mul k (M i j)) (phiPlus j)))) =
      QSqrt2.mul k (sum4 (fun i => QSqrt2.mul (phiPlus i) (sum4 (fun j => QSqrt2.mul (M i j) (phiPlus j)))))
    have h1 : ∀ i, sum4 (fun j => QSqrt2.mul (QSqrt2.mul k (M i j)) (phiPlus j)) =
        QSqrt2.mul k (sum4 (fun j => QSqrt2.mul (M i j) (phiPlus j))) := fun i => by
      rw [← sum4_mul_left]; congr 1; funext j; exact QSqrt2.mul_assoc _ _ _
    have h2 : ∀ i, QSqrt2.mul (phiPlus i) (QSqrt2.mul k (sum4 (fun j => QSqrt2.mul (M i j) (phiPlus j)))) =
        QSqrt2.mul k (QSqrt2.mul (phiPlus i) (sum4 (fun j => QSqrt2.mul (M i j) (phiPlus j)))) := fun i => by
      rw [← QSqrt2.mul_assoc, QSqrt2.mul_comm (phiPlus i) k, QSqrt2.mul_assoc]
    simp only [h1, h2, sum4_mul_left]
  pos := fun M => by
    change QSqrt2.nonneg (QSqrt2.add (dot4 phiPlus (matVec (mulM (transM M) M) phiPlus)) (QSqrt2.neg QSqrt2.zero))
    rw [qsqrt2_neg_zero, QSqrt2.add_zero, dot4_transpose_mul]
    exact sum4_nonneg (fun k => QSqrt2.nonneg_sq (matVec M phiPlus k))

/-! ### Exact 2-Qubit CHSH Observables Over `QSqrt2` -/

private def s : QSqrt2 := QSqrt2.invSqrt2
private def ns : QSqrt2 := QSqrt2.neg QSqrt2.invSqrt2
private def o : QSqrt2 := QSqrt2.zero
private def p1 : QSqrt2 := QSqrt2.one
private def m1 : QSqrt2 := QSqrt2.neg QSqrt2.one
private def hQ : QSqrt2 := ⟨Q.half, Q.zero⟩
private def nhQ : QSqrt2 := QSqrt2.neg hQ
private def r2 : QSqrt2 := ⟨Q.zero, Q.one⟩
private def nr2 : QSqrt2 := ⟨Q.zero, Q.neg Q.one⟩

-- Micro-table of exact identities over `{o, p1, m1, s, ns, hQ, nhQ, r2, nr2}` (instantaneous kernel checks)
private theorem mul_o_l (x : QSqrt2) : QSqrt2.mul o x = o := QSqrt2.zero_mul x
private theorem mul_o_r (x : QSqrt2) : QSqrt2.mul x o = o := QSqrt2.mul_zero x
private theorem add_o_l (x : QSqrt2) : QSqrt2.add o x = x := QSqrt2.zero_add x
private theorem add_o_r (x : QSqrt2) : QSqrt2.add x o = x := QSqrt2.add_zero x
private theorem mul_p1_l (x : QSqrt2) : QSqrt2.mul p1 x = x := QSqrt2.one_mul x
private theorem mul_p1_r (x : QSqrt2) : QSqrt2.mul x p1 = x := QSqrt2.mul_one x
private theorem mul_m1_l (x : QSqrt2) : QSqrt2.mul m1 x = QSqrt2.neg x := by
  change QSqrt2.mul (QSqrt2.neg QSqrt2.one) x = QSqrt2.neg x
  rw [qsqrt2_neg_mul, QSqrt2.one_mul]
private theorem mul_m1_r (x : QSqrt2) : QSqrt2.mul x m1 = QSqrt2.neg x := by
  rw [QSqrt2.mul_comm, mul_m1_l]
private theorem neg_o : QSqrt2.neg o = o := qsqrt2_neg_zero
private theorem neg_p1 : QSqrt2.neg p1 = m1 := rfl
private theorem neg_m1 : QSqrt2.neg m1 = p1 := qsqrt2_neg_neg p1
private theorem neg_s : QSqrt2.neg s = ns := rfl
private theorem neg_ns : QSqrt2.neg ns = s := qsqrt2_neg_neg s
private theorem neg_r2 : QSqrt2.neg r2 = nr2 := qsqrt2_eq_of_raw rfl rfl
private theorem neg_nr2 : QSqrt2.neg nr2 = r2 := qsqrt2_eq_of_raw rfl rfl
private theorem mul_s_s : QSqrt2.mul s s = hQ := qsqrt2_eq_of_raw rfl rfl
private theorem mul_s_ns : QSqrt2.mul s ns = nhQ := qsqrt2_eq_of_raw rfl rfl
private theorem mul_ns_s : QSqrt2.mul ns s = nhQ := qsqrt2_eq_of_raw rfl rfl
private theorem mul_ns_ns : QSqrt2.mul ns ns = hQ := qsqrt2_eq_of_raw rfl rfl
private theorem add_hQ_hQ : QSqrt2.add hQ hQ = p1 := qsqrt2_eq_of_raw rfl rfl
private theorem add_hQ_nhQ : QSqrt2.add hQ nhQ = o := QSqrt2.add_neg_cancel hQ
private theorem add_nhQ_hQ : QSqrt2.add nhQ hQ = o := QSqrt2.neg_add_cancel hQ
private theorem add_nhQ_nhQ : QSqrt2.add nhQ nhQ = m1 := qsqrt2_eq_of_raw rfl rfl
private theorem add_s_s : QSqrt2.add s s = r2 := qsqrt2_eq_of_raw rfl rfl
private theorem add_ns_ns : QSqrt2.add ns ns = nr2 := qsqrt2_eq_of_raw rfl rfl
private theorem add_s_ns : QSqrt2.add s ns = o := QSqrt2.add_neg_cancel s
private theorem add_ns_s : QSqrt2.add ns s = o := QSqrt2.neg_add_cancel s
private theorem add_p1_m1 : QSqrt2.add p1 m1 = o := QSqrt2.add_neg_cancel p1
private theorem add_m1_p1 : QSqrt2.add m1 p1 = o := QSqrt2.neg_add_cancel p1
private theorem add_p1_p1 : QSqrt2.add p1 p1 = QSqrt2.ofInt 2 := qsqrt2_eq_of_raw rfl rfl
private theorem add_m1_m1 : QSqrt2.add m1 m1 = QSqrt2.ofInt (-2) := qsqrt2_eq_of_raw rfl rfl
private theorem add_r2_s : QSqrt2.add r2 s = ⟨Q.zero, Q.mk 3 1⟩ := qsqrt2_eq_of_raw rfl rfl
private theorem add_r2_ns : QSqrt2.add r2 ns = s := qsqrt2_eq_of_raw rfl rfl
private theorem add_nr2_s : QSqrt2.add nr2 s = ns := qsqrt2_eq_of_raw rfl rfl
private theorem add_nr2_ns : QSqrt2.add nr2 ns = ⟨Q.zero, Q.mk (-3) 1⟩ := qsqrt2_eq_of_raw rfl rfl

/-- `A0 = Z ⊗ I = diag(1, 1, -1, -1)`. -/
def matA0 : Mat4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => p1
  | 1, 1 => p1
  | 2, 2 => m1
  | 3, 3 => m1
  | _, _ => o

/-- `A1 = X ⊗ I`. -/
def matA1 : Mat4 := fun i j =>
  match i.val, j.val with
  | 0, 2 => p1
  | 1, 3 => p1
  | 2, 0 => p1
  | 3, 1 => p1
  | _, _ => o

/-- `B0 = I ⊗ (Z + X)/√2`. -/
def matB0 : Mat4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => s  | 0, 1 => s
  | 1, 0 => s  | 1, 1 => ns
  | 2, 2 => s  | 2, 3 => s
  | 3, 2 => s  | 3, 3 => ns
  | _, _ => o

/-- `B1 = I ⊗ (Z - X)/√2`. -/
def matB1 : Mat4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => s  | 0, 1 => ns
  | 1, 0 => ns | 1, 1 => ns
  | 2, 2 => s  | 2, 3 => ns
  | 3, 2 => ns | 3, 3 => ns
  | _, _ => o

private theorem mat4_eq_entries {M N : Mat4}
    (h : ∀ (i j : Fin 4), M i j = N i j) : M = N :=
  funext fun i => funext fun j => h i j

/-- Concrete 2-qubit CHSH observable quadruple instantiating `CHSHObservables Mat4`. -/
def witnessObs : CHSHObservables Mat4 where
  A0 := matA0
  A1 := matA1
  B0 := matB0
  B1 := matB1
  star_A0 := mat4_eq_entries fun i j => by
    match i, j with
    | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩
    | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩
    | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩
    | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ => rfl
  star_A1 := mat4_eq_entries fun i j => by
    match i, j with
    | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩
    | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩
    | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩
    | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ => rfl
  star_B0 := mat4_eq_entries fun i j => by
    match i, j with
    | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩
    | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩
    | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩
    | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ => rfl
  star_B1 := mat4_eq_entries fun i j => by
    match i, j with
    | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩
    | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩
    | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩
    | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ => rfl
  A0_sq := mat4_eq_entries fun i j => by
    change sum4 (fun k => QSqrt2.mul (matA0 i k) (matA0 k j)) = oneM i j
    unfold sum4 oneM
    match i, j with
    | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩
    | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩
    | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩
    | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ =>
      simp only [matA0, Fin.mk.injEq, ite_true, ite_false,
        mul_o_l, mul_o_r, add_o_l, add_o_r, mul_p1_l, mul_p1_r, mul_m1_l, neg_m1]; rfl
  A1_sq := mat4_eq_entries fun i j => by
    change sum4 (fun k => QSqrt2.mul (matA1 i k) (matA1 k j)) = oneM i j
    unfold sum4 oneM
    match i, j with
    | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩
    | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩
    | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩
    | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ =>
      simp only [matA1, Fin.mk.injEq, ite_true, ite_false,
        mul_o_l, mul_o_r, add_o_l, add_o_r, mul_p1_l, mul_p1_r]; rfl
  B0_sq := mat4_eq_entries fun i j => by
    change sum4 (fun k => QSqrt2.mul (matB0 i k) (matB0 k j)) = oneM i j
    unfold sum4 oneM
    match i, j with
    | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩
    | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩
    | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩
    | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ =>
      simp only [matB0, Fin.mk.injEq, ite_true, ite_false,
        mul_o_l, mul_o_r, add_o_l, add_o_r,
        mul_s_s, mul_s_ns, mul_ns_s, mul_ns_ns,
        add_hQ_hQ, add_hQ_nhQ, add_nhQ_hQ, add_nhQ_nhQ]; rfl
  B1_sq := mat4_eq_entries fun i j => by
    change sum4 (fun k => QSqrt2.mul (matB1 i k) (matB1 k j)) = oneM i j
    unfold sum4 oneM
    match i, j with
    | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩
    | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩
    | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩
    | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ =>
      simp only [matB1, Fin.mk.injEq, ite_true, ite_false,
        mul_o_l, mul_o_r, add_o_l, add_o_r,
        mul_s_s, mul_s_ns, mul_ns_s, mul_ns_ns,
        add_hQ_hQ, add_hQ_nhQ, add_nhQ_hQ, add_nhQ_nhQ]; rfl
  comm_00 := mat4_eq_entries fun i j => by
    change sum4 (fun k => QSqrt2.mul (matA0 i k) (matB0 k j)) =
      sum4 (fun k => QSqrt2.mul (matB0 i k) (matA0 k j))
    unfold sum4
    match i, j with
    | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩
    | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩
    | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩
    | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ =>
      simp only [matA0, matB0, mul_o_l, mul_o_r, add_o_l, add_o_r,
        mul_p1_l, mul_p1_r, mul_m1_l, mul_m1_r, neg_o, neg_s, neg_ns]
  comm_01 := mat4_eq_entries fun i j => by
    change sum4 (fun k => QSqrt2.mul (matA0 i k) (matB1 k j)) =
      sum4 (fun k => QSqrt2.mul (matB1 i k) (matA0 k j))
    unfold sum4
    match i, j with
    | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩
    | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩
    | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩
    | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ =>
      simp only [matA0, matB1, mul_o_l, mul_o_r, add_o_l, add_o_r,
        mul_p1_l, mul_p1_r, mul_m1_l, mul_m1_r, neg_o, neg_s, neg_ns]
  comm_10 := mat4_eq_entries fun i j => by
    change sum4 (fun k => QSqrt2.mul (matA1 i k) (matB0 k j)) =
      sum4 (fun k => QSqrt2.mul (matB0 i k) (matA1 k j))
    unfold sum4
    match i, j with
    | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩
    | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩
    | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩
    | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ =>
      simp only [matA1, matB0, mul_o_l, mul_o_r, add_o_l, add_o_r, mul_p1_l, mul_p1_r]
  comm_11 := mat4_eq_entries fun i j => by
    change sum4 (fun k => QSqrt2.mul (matA1 i k) (matB1 k j)) =
      sum4 (fun k => QSqrt2.mul (matB1 i k) (matA1 k j))
    unfold sum4
    match i, j with
    | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩
    | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩
    | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩
    | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ =>
      simp only [matA1, matB1, mul_o_l, mul_o_r, add_o_l, add_o_r, mul_p1_l, mul_p1_r]

/-! ### Exact Closed Forms of `S`, `P_A`, `P_B`, `N` and Headline C3 Theorems -/

private def matA0B0 : Mat4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => s  | 0, 1 => s
  | 1, 0 => s  | 1, 1 => ns
  | 2, 2 => ns | 2, 3 => ns
  | 3, 2 => ns | 3, 3 => s
  | _, _ => o

private def matA0B1 : Mat4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => s  | 0, 1 => ns
  | 1, 0 => ns | 1, 1 => ns
  | 2, 2 => ns | 2, 3 => s
  | 3, 2 => s  | 3, 3 => s
  | _, _ => o

private def matA1B0 : Mat4 := fun i j =>
  match i.val, j.val with
  | 0, 2 => s  | 0, 3 => s
  | 1, 2 => s  | 1, 3 => ns
  | 2, 0 => s  | 2, 1 => s
  | 3, 0 => s  | 3, 1 => ns
  | _, _ => o

private def matA1B1 : Mat4 := fun i j =>
  match i.val, j.val with
  | 0, 2 => s  | 0, 3 => ns
  | 1, 2 => ns | 1, 3 => ns
  | 2, 0 => s  | 2, 1 => ns
  | 3, 0 => ns | 3, 1 => ns
  | _, _ => o

private theorem mul_A0_B0 : mulM matA0 matB0 = matA0B0 := mat4_eq_entries fun i j => by
  unfold mulM sum4
  match i, j with
  | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩
  | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩
  | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩
  | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ =>
    simp only [matA0, matB0, matA0B0, mul_o_l, mul_o_r, add_o_l, add_o_r,
      mul_p1_l, mul_m1_l, neg_s, neg_ns]

private theorem mul_A0_B1 : mulM matA0 matB1 = matA0B1 := mat4_eq_entries fun i j => by
  unfold mulM sum4
  match i, j with
  | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩
  | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩
  | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩
  | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ =>
    simp only [matA0, matB1, matA0B1, mul_o_l, mul_o_r, add_o_l, add_o_r,
      mul_p1_l, mul_m1_l, neg_s, neg_ns]

private theorem mul_A1_B0 : mulM matA1 matB0 = matA1B0 := mat4_eq_entries fun i j => by
  unfold mulM sum4
  match i, j with
  | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩
  | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩
  | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩
  | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ =>
    simp only [matA1, matB0, matA1B0, mul_o_l, mul_o_r, add_o_l, add_o_r, mul_p1_l]

private theorem mul_A1_B1 : mulM matA1 matB1 = matA1B1 := mat4_eq_entries fun i j => by
  unfold mulM sum4
  match i, j with
  | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩
  | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩
  | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩
  | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ =>
    simp only [matA1, matB1, matA1B1, mul_o_l, mul_o_r, add_o_l, add_o_r, mul_p1_l]

/-- Simplified exact closed form of the CHSH Bell operator `S` for `witnessObs`. -/
private def matSClosed : Mat4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => r2  | 0, 3 => r2
  | 1, 1 => nr2 | 1, 2 => r2
  | 2, 1 => r2  | 2, 2 => nr2
  | 3, 0 => r2  | 3, 3 => r2
  | _, _ => o

private theorem witness_S_eq : witnessObs.S = matSClosed := by
  change addM (addM (addM (mulM matA0 matB0) (mulM matA0 matB1)) (mulM matA1 matB0))
      (negM (mulM matA1 matB1)) = matSClosed
  rw [mul_A0_B0, mul_A0_B1, mul_A1_B0, mul_A1_B1]
  refine mat4_eq_entries fun i j => ?_
  unfold addM negM
  match i, j with
  | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩
  | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩
  | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩
  | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ =>
    simp only [matA0B0, matA0B1, matA1B0, matA1B1, matSClosed,
      neg_o, neg_s, neg_ns, add_o_l, add_o_r, add_s_s, add_ns_ns, add_s_ns, add_ns_s]

/-- **C3a (Exact Eigenvector Equation):**
    The Bell state `|Φ⁺⟩` is an exact eigenvector of the CHSH operator `S`
    with eigenvalue `2√2`: `S |Φ⁺⟩ = 2√2 |Φ⁺⟩`. -/
theorem tsirelson_witness_eigenvector :
    matVec witnessObs.S phiPlus = vecSmul QSqrt2.twoSqrt2 phiPlus := by
  rw [witness_S_eq]
  funext i
  unfold matVec vecSmul sum4
  match i with
  | ⟨0, _⟩ => exact qsqrt2_eq_of_raw rfl rfl
  | ⟨1, _⟩ => exact qsqrt2_eq_of_raw rfl rfl
  | ⟨2, _⟩ => exact qsqrt2_eq_of_raw rfl rfl
  | ⟨3, _⟩ => exact qsqrt2_eq_of_raw rfl rfl

/-- **C3b (Exact Tsirelson Expectation Value):**
    `ω(S) = ⟨Φ⁺| S |Φ⁺⟩ = 2√2`. -/
theorem tsirelson_witness_expectation :
    omegaPhiPlus.ω witnessObs.S = QSqrt2.twoSqrt2 := by
  change dot4 phiPlus (matVec witnessObs.S phiPlus) = QSqrt2.twoSqrt2
  rw [tsirelson_witness_eigenvector]
  unfold dot4 vecSmul
  have h : sum4 (fun i => QSqrt2.mul (phiPlus i) (QSqrt2.mul QSqrt2.twoSqrt2 (phiPlus i))) =
      QSqrt2.mul QSqrt2.twoSqrt2 (dot4 phiPlus phiPlus) := by
    unfold dot4
    rw [← sum4_mul_left]
    congr 1; funext i
    rw [← QSqrt2.mul_assoc, QSqrt2.mul_comm (phiPlus i) QSqrt2.twoSqrt2, QSqrt2.mul_assoc]
  rw [h, phiPlus_norm_one, QSqrt2.mul_one]

/-- **C3c (Exact Zero-Slack Saturation of Tsirelson's Bound C2):**
    `ω(S)² = 8` in `ℚ[√2]`, proving that the universal algebraic bound C2
    (`ω(S)² ≤ 8`) is tight with zero slack. -/
theorem tsirelson_witness_sq_eq_eight :
    OrderedCommRing.mul (omegaPhiPlus.ω witnessObs.S) (omegaPhiPlus.ω witnessObs.S) =
      OrderedCommRing.eightK := by
  rw [tsirelson_witness_expectation]
  exact qsqrt2_eq_of_raw rfl rfl

/-- **C3d (Strict Quantum Violation of Bell's Classical Bound C1):**
    `4 < ω(S)²` in the exact ordered ring `ℚ[√2]`, strictly exceeding the
    classical local hidden-variable ceiling `E[S]² ≤ 4` of Claim C1. -/
theorem tsirelson_witness_violates_bell :
    QSqrt2.lt (OrderedCommRing.fourK : QSqrt2)
      (OrderedCommRing.mul (omegaPhiPlus.ω witnessObs.S) (omegaPhiPlus.ω witnessObs.S)) := by
  rw [tsirelson_witness_sq_eq_eight]
  constructor
  · have h4 : QSqrt2.sub (OrderedCommRing.eightK : QSqrt2) OrderedCommRing.fourK = QSqrt2.ofInt 4 :=
      qsqrt2_eq_of_raw rfl rfl
    change QSqrt2.nonneg (QSqrt2.sub OrderedCommRing.eightK OrderedCommRing.fourK)
    rw [h4]
    exact Or.inl ⟨Q.nonneg_zero, Or.inl (by change (0 : Int) ≤ 4; omega)⟩
  · intro heq
    have ha : (OrderedCommRing.fourK : QSqrt2).a = (OrderedCommRing.eightK : QSqrt2).a :=
      congrArg QSqrt2.a heq
    have h4 : (OrderedCommRing.fourK : QSqrt2).a = Q.ofInt 4 := q_eq_of_raw rfl
    have h8 : (OrderedCommRing.eightK : QSqrt2).a = Q.ofInt 8 := q_eq_of_raw rfl
    rw [h4, h8] at ha
    have hnn : Q.nonneg (Q.sub (Q.ofInt 4) (Q.ofInt 8)) := by
      rw [ha, Q.sub, Q.add_neg_cancel]; exact Q.nonneg_zero
    have hneg : (0 : Int) ≤ 4 * 1 + (-8) * 1 := hnn
    omega

/-- **C3e (Exact SOS Optimality Certificate):**
    All three Hermitian sum-of-squares certificate operators from C2
    (`P_A = {A0, A1}`, `P_B = {B0, B1}`, and `N = [A0, A1] - [B0, B1]`)
    annihilate the Bell state `|Φ⁺⟩`. -/
theorem tsirelson_witness_annihilates_sos :
    matVec witnessObs.antiA phiPlus = vecZero ∧
    matVec witnessObs.antiB phiPlus = vecZero ∧
    matVec witnessObs.diffComm phiPlus = vecZero := by
  have hPA : witnessObs.antiA = zeroM := mat4_eq_entries fun i j => by
    change QSqrt2.add (sum4 (fun k => QSqrt2.mul (matA0 i k) (matA1 k j)))
                      (sum4 (fun k => QSqrt2.mul (matA1 i k) (matA0 k j))) = zeroM i j
    unfold sum4 zeroM
    match i, j with
    | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩
    | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩
    | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩
    | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ =>
      simp only [matA0, matA1, mul_o_l, mul_o_r, add_o_l, add_o_r,
        mul_p1_l, mul_p1_r, mul_m1_l, mul_m1_r, neg_p1, add_p1_m1, add_m1_p1]; rfl
  have hPB : witnessObs.antiB = zeroM := mat4_eq_entries fun i j => by
    change QSqrt2.add (sum4 (fun k => QSqrt2.mul (matB0 i k) (matB1 k j)))
                      (sum4 (fun k => QSqrt2.mul (matB1 i k) (matB0 k j))) = zeroM i j
    unfold sum4 zeroM
    match i, j with
    | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩
    | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩
    | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩
    | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ =>
      simp only [matB0, matB1, mul_o_l, mul_o_r, add_o_l, add_o_r,
        mul_s_s, mul_s_ns, mul_ns_s, mul_ns_ns,
        add_hQ_hQ, add_hQ_nhQ, add_nhQ_hQ, add_nhQ_nhQ, add_p1_m1, add_m1_p1]; rfl
  let matCommA : Mat4 := fun i j =>
    match i.val, j.val with
    | 0, 2 => QSqrt2.ofInt 2  | 1, 3 => QSqrt2.ofInt 2
    | 2, 0 => QSqrt2.ofInt (-2) | 3, 1 => QSqrt2.ofInt (-2)
    | _, _ => o
  let matCommB : Mat4 := fun i j =>
    match i.val, j.val with
    | 0, 1 => QSqrt2.ofInt (-2) | 1, 0 => QSqrt2.ofInt 2
    | 2, 3 => QSqrt2.ofInt (-2) | 3, 2 => QSqrt2.ofInt 2
    | _, _ => o
  have hCA : witnessObs.commA = matCommA := mat4_eq_entries fun i j => by
    change QSqrt2.add (sum4 (fun k => QSqrt2.mul (matA0 i k) (matA1 k j)))
                      (QSqrt2.neg (sum4 (fun k => QSqrt2.mul (matA1 i k) (matA0 k j)))) = matCommA i j
    unfold sum4
    match i, j with
    | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩
    | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩
    | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩
    | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ =>
      simp only [matA0, matA1, matCommA, mul_o_l, mul_o_r, add_o_l, add_o_r,
        mul_p1_l, mul_p1_r, mul_m1_l, mul_m1_r, neg_o, neg_p1, neg_m1, add_p1_p1, add_m1_m1]
  have hCB : witnessObs.commB = matCommB := mat4_eq_entries fun i j => by
    change QSqrt2.add (sum4 (fun k => QSqrt2.mul (matB0 i k) (matB1 k j)))
                      (QSqrt2.neg (sum4 (fun k => QSqrt2.mul (matB1 i k) (matB0 k j)))) = matCommB i j
    unfold sum4
    match i, j with
    | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩
    | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩
    | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩
    | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ =>
      simp only [matB0, matB1, matCommB, mul_o_l, mul_o_r, add_o_l, add_o_r,
        mul_s_s, mul_s_ns, mul_ns_s, mul_ns_ns,
        add_hQ_hQ, add_hQ_nhQ, add_nhQ_hQ, add_nhQ_nhQ, neg_o, neg_p1, neg_m1,
        add_p1_p1, add_m1_m1]
  refine ⟨?_, ?_, ?_⟩
  · rw [hPA]; funext i; unfold matVec zeroM vecZero sum4
    simp only [QSqrt2.zero_mul, QSqrt2.add_zero]
  · rw [hPB]; funext i; unfold matVec zeroM vecZero sum4
    simp only [QSqrt2.zero_mul, QSqrt2.add_zero]
  · change matVec (StarAlg.sub witnessObs.commA witnessObs.commB) phiPlus = vecZero
    rw [hCA, hCB]
    funext i; unfold matVec vecZero sum4
    match i with
    | ⟨0, _⟩ => exact qsqrt2_eq_of_raw rfl rfl
    | ⟨1, _⟩ => exact qsqrt2_eq_of_raw rfl rfl
    | ⟨2, _⟩ => exact qsqrt2_eq_of_raw rfl rfl
    | ⟨3, _⟩ => exact qsqrt2_eq_of_raw rfl rfl

end SchneewolfPhysics.Quantum
