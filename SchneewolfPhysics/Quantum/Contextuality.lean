/-!
# Claim C4 — State-Independent Quantum Contextuality (Peres–Mermin & Kochen–Specker)

We formalize two landmark no-go theorems proving that quantum mechanics admits no
noncontextual hidden-variable (NCHV) model in dimension `d ≥ 4`, independently of the
quantum state:

1. **C4a — Peres–Mermin Magic Square (Two-Qubit Contextuality over `ℤ[i]`):**
   Nine concrete `4 × 4` two-qubit Pauli observables over the Gaussian integers `ℤ[i]`,
   arranged in a `3 × 3` grid:
   - Row 0: `X ⊗ I`, `I ⊗ X`, `X ⊗ X`
   - Row 1: `I ⊗ Y`, `Y ⊗ I`, `Y ⊗ Y`
   - Row 2: `X ⊗ Y`, `Y ⊗ X`, `Z ⊗ Z`
   We kernel-verify that every observable is Hermitian (`M† = M`) and involutory (`M² = I`),
   that observables within each row or column mutually commute (forming 6 measurement contexts),
   that every row and the first two columns multiply to `+I`, while the third column multiplies
   to `-I`, and that NO noncontextual value assignment `v : Fin 3 → Fin 3 → Int` can satisfy
   all 6 operator-product constraints (`+1 = -1` parity obstruction).

2. **C4b — Cabello–Esteban–García-Alcaine 18-Vector Kochen–Specker Theorem in `ℤ⁴ ⊂ ℝ⁴`:**
   Eighteen concrete nonzero integer vectors in `ℤ⁴` forming 9 mutually orthogonal bases
   (tetrads) of `ℝ⁴`, with every ray appearing in exactly 2 bases:
   - All 18 vectors are nonzero (`u · u > 0`).
   - All 18 rays are projectively distinct via strict Cauchy–Schwarz
     (`(u · v)² < (u · u)(v · v)` for all `i ≠ j`).
   - Every one of the 9 tetrads is pairwise orthogonal (`u · v = 0`), defining a rank-1
     projective measurement resolution of the identity on `ℝ⁴`.
   - NO noncontextual integer-valued coloring `c : Fin 18 → Int` assigns sum `1` to every
     orthogonal basis (double-counting parity obstruction `2 · ∑ c_i = 9`).
-/

namespace SchneewolfPhysics.Quantum

/-! ### Part 1: C4a — Peres–Mermin Magic Square over `ℤ[i]` -/

/-- Exact Gaussian integer `re + im·i ∈ ℤ[i]`. -/
structure GaussianInt where
  re : Int
  im : Int
  deriving DecidableEq

namespace GaussianInt

def zero : GaussianInt := ⟨0, 0⟩
def one : GaussianInt := ⟨1, 0⟩
def negOne : GaussianInt := ⟨-1, 0⟩
def imag : GaussianInt := ⟨0, 1⟩
def negImag : GaussianInt := ⟨0, -1⟩

def add (a b : GaussianInt) : GaussianInt := ⟨a.re + b.re, a.im + b.im⟩
def neg (a : GaussianInt) : GaussianInt := ⟨-a.re, -a.im⟩
def conj (a : GaussianInt) : GaussianInt := ⟨a.re, -a.im⟩
def mul (a b : GaussianInt) : GaussianInt :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

end GaussianInt

abbrev Mat2G := Fin 2 → Fin 2 → GaussianInt
abbrev Mat4G := Fin 4 → Fin 4 → GaussianInt

/-- Kronecker tensor product `A ⊗ B` of two `2 × 2` Gaussian-integer matrices. -/
def kron2 (A B : Mat2G) : Mat4G := fun i j =>
  GaussianInt.mul
    (A ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩)
    (B ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩)

def sum4G (f : Fin 4 → GaussianInt) : GaussianInt :=
  GaussianInt.add (GaussianInt.add (f 0) (f 1)) (GaussianInt.add (f 2) (f 3))

def mul4G (A B : Mat4G) : Mat4G := fun i j =>
  sum4G (fun k => GaussianInt.mul (A i k) (B k j))

def dagger4G (A : Mat4G) : Mat4G := fun i j => GaussianInt.conj (A j i)

def neg4G (A : Mat4G) : Mat4G := fun i j => GaussianInt.neg (A i j)

def one4G : Mat4G := fun i j => if i = j then GaussianInt.one else GaussianInt.zero

private theorem mat4G_ext {A B : Mat4G} (h : ∀ i j : Fin 4, A i j = B i j) : A = B :=
  funext fun i => funext fun j => h i j

/-- Single-qubit Pauli matrices `I, X, Y, Z` over `ℤ[i]`. -/
def pauliI : Mat2G := fun i j =>
  match i.val, j.val with
  | 0, 0 => GaussianInt.one | 1, 1 => GaussianInt.one
  | _, _ => GaussianInt.zero

def pauliX : Mat2G := fun i j =>
  match i.val, j.val with
  | 0, 1 => GaussianInt.one | 1, 0 => GaussianInt.one
  | _, _ => GaussianInt.zero

def pauliY : Mat2G := fun i j =>
  match i.val, j.val with
  | 0, 1 => GaussianInt.negImag | 1, 0 => GaussianInt.imag
  | _, _ => GaussianInt.zero

def pauliZ : Mat2G := fun i j =>
  match i.val, j.val with
  | 0, 0 => GaussianInt.one | 1, 1 => GaussianInt.negOne
  | _, _ => GaussianInt.zero

/-- The 9 two-qubit observables of the Peres–Mermin Magic Square. -/
def pmOp (r c : Fin 3) : Mat4G :=
  match r.val, c.val with
  | 0, 0 => kron2 pauliX pauliI
  | 0, 1 => kron2 pauliI pauliX
  | 0, 2 => kron2 pauliX pauliX
  | 1, 0 => kron2 pauliI pauliY
  | 1, 1 => kron2 pauliY pauliI
  | 1, 2 => kron2 pauliY pauliY
  | 2, 0 => kron2 pauliX pauliY
  | 2, 1 => kron2 pauliY pauliX
  | _, _ => kron2 pauliZ pauliZ

/-- Every Peres–Mermin observable is Hermitian (`M† = M`). -/
theorem pmOp_hermitian : ∀ r c : Fin 3, dagger4G (pmOp r c) = pmOp r c := by
  intro r c
  apply mat4G_ext
  revert r c
  decide

/-- Every Peres–Mermin observable is involutory (`M² = I`, eigenvalues in `{-1, +1}`). -/
theorem pmOp_involutory : ∀ r c : Fin 3, mul4G (pmOp r c) (pmOp r c) = one4G := by
  intro r c
  apply mat4G_ext
  revert r c
  decide

/-- All observables in the same row mutually commute (jointly measurable contexts). -/
theorem pmOp_rows_commute :
    ∀ r c1 c2 : Fin 3, mul4G (pmOp r c1) (pmOp r c2) = mul4G (pmOp r c2) (pmOp r c1) := by
  intro r c1 c2
  apply mat4G_ext
  revert r c1 c2
  decide

/-- All observables in the same column mutually commute (jointly measurable contexts). -/
theorem pmOp_cols_commute :
    ∀ c r1 r2 : Fin 3, mul4G (pmOp r1 c) (pmOp r2 c) = mul4G (pmOp r2 c) (pmOp r1 c) := by
  intro c r1 r2
  apply mat4G_ext
  revert c r1 r2
  decide

/-- Every row of the Peres–Mermin square multiplies to `+I₄`. -/
theorem pmOp_row_products :
    ∀ r : Fin 3, mul4G (mul4G (pmOp r 0) (pmOp r 1)) (pmOp r 2) = one4G := by
  intro r
  apply mat4G_ext
  revert r
  decide

/-- Columns 0 and 1 multiply to `+I₄`, while column 2 multiplies to `-I₄`. -/
theorem pmOp_col_products :
    mul4G (mul4G (pmOp 0 0) (pmOp 1 0)) (pmOp 2 0) = one4G ∧
    mul4G (mul4G (pmOp 0 1) (pmOp 1 1)) (pmOp 2 1) = one4G ∧
    mul4G (mul4G (pmOp 0 2) (pmOp 1 2)) (pmOp 2 2) = neg4G one4G := by
  refine ⟨?_, ?_, ?_⟩ <;> (apply mat4G_ext; decide)

/-- **C4a (Peres–Mermin State-Independent Contextuality Theorem):**
    No noncontextual assignment `v : Fin 3 → Fin 3 → Int` can simultaneously satisfy
    the 3 row-product constraints (`+1`) and 3 column-product constraints (`+1, +1, -1`)
    realized by the 9 Hermitian two-qubit observables `pmOp`. -/
theorem peres_mermin_no_noncontextual_assignment
    (v : Fin 3 → Fin 3 → Int)
    (hr0 : v 0 0 * v 0 1 * v 0 2 = 1)
    (hr1 : v 1 0 * v 1 1 * v 1 2 = 1)
    (hr2 : v 2 0 * v 2 1 * v 2 2 = 1)
    (hc0 : v 0 0 * v 1 0 * v 2 0 = 1)
    (hc1 : v 0 1 * v 1 1 * v 2 1 = 1)
    (hc2 : v 0 2 * v 1 2 * v 2 2 = -1) : False := by
  have hprod :
      (v 0 0 * v 0 1 * v 0 2) * (v 1 0 * v 1 1 * v 1 2) * (v 2 0 * v 2 1 * v 2 2) =
      (v 0 0 * v 1 0 * v 2 0) * (v 0 1 * v 1 1 * v 2 1) * (v 0 2 * v 1 2 * v 2 2) := by
    ac_rfl
  rw [hr0, hr1, hr2, hc0, hc1, hc2] at hprod
  omega

/-! ### Part 2: C4b — Cabello–Esteban–García-Alcaine 18-Vector Kochen–Specker Set in `ℤ⁴` -/

/-- Exact 4D integer vector in `ℤ⁴ ⊂ ℝ⁴`. -/
structure Vec4Z where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  deriving DecidableEq

/-- Standard Euclidean inner product on `ℤ⁴ ⊂ ℝ⁴`. -/
def dot4Z (u v : Vec4Z) : Int :=
  u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3

/-- The 18 rays in `ℤ⁴ ⊂ ℝ⁴` of Cabello, Estebaranz, and García-Alcaine (1996). -/
def cabelloVec (i : Fin 18) : Vec4Z :=
  match i.val with
  | 0  => ⟨0, 0, 0, 1⟩
  | 1  => ⟨0, 0, 1, 0⟩
  | 2  => ⟨1, 1, 0, 0⟩
  | 3  => ⟨1, -1, 0, 0⟩
  | 4  => ⟨0, 1, 0, 0⟩
  | 5  => ⟨1, 0, 1, 0⟩
  | 6  => ⟨1, 0, -1, 0⟩
  | 7  => ⟨1, -1, 1, -1⟩
  | 8  => ⟨1, -1, -1, 1⟩
  | 9  => ⟨0, 0, 1, 1⟩
  | 10 => ⟨1, 1, 1, 1⟩
  | 11 => ⟨0, 1, 0, -1⟩
  | 12 => ⟨1, 0, 0, 1⟩
  | 13 => ⟨1, 0, 0, -1⟩
  | 14 => ⟨0, 1, -1, 0⟩
  | 15 => ⟨1, 1, -1, 1⟩
  | 16 => ⟨1, 1, 1, -1⟩
  | _  => ⟨-1, 1, 1, 1⟩

/-- The 9 mutually orthogonal bases (tetrads) formed by the 18 Cabello rays. -/
def cabelloBasis (b : Fin 9) (k : Fin 4) : Fin 18 :=
  match b.val, k.val with
  | 0, 0 => ⟨0, by omega⟩  | 0, 1 => ⟨1, by omega⟩  | 0, 2 => ⟨2, by omega⟩  | 0, 3 => ⟨3, by omega⟩
  | 1, 0 => ⟨0, by omega⟩  | 1, 1 => ⟨4, by omega⟩  | 1, 2 => ⟨5, by omega⟩  | 1, 3 => ⟨6, by omega⟩
  | 2, 0 => ⟨7, by omega⟩  | 2, 1 => ⟨8, by omega⟩  | 2, 2 => ⟨2, by omega⟩  | 2, 3 => ⟨9, by omega⟩
  | 3, 0 => ⟨7, by omega⟩  | 3, 1 => ⟨10, by omega⟩ | 3, 2 => ⟨6, by omega⟩  | 3, 3 => ⟨11, by omega⟩
  | 4, 0 => ⟨1, by omega⟩  | 4, 1 => ⟨4, by omega⟩  | 4, 2 => ⟨12, by omega⟩ | 4, 3 => ⟨13, by omega⟩
  | 5, 0 => ⟨8, by omega⟩  | 5, 1 => ⟨10, by omega⟩ | 5, 2 => ⟨13, by omega⟩ | 5, 3 => ⟨14, by omega⟩
  | 6, 0 => ⟨15, by omega⟩ | 6, 1 => ⟨16, by omega⟩ | 6, 2 => ⟨3, by omega⟩  | 6, 3 => ⟨9, by omega⟩
  | 7, 0 => ⟨15, by omega⟩ | 7, 1 => ⟨17, by omega⟩ | 7, 2 => ⟨5, by omega⟩  | 7, 3 => ⟨11, by omega⟩
  | _, 0 => ⟨16, by omega⟩ | _, 1 => ⟨17, by omega⟩ | _, 2 => ⟨12, by omega⟩ | _, _ => ⟨14, by omega⟩

/-- All 18 Cabello vectors are nonzero (`u · u > 0`). -/
theorem cabello_nonzero : ∀ i : Fin 18, 0 < dot4Z (cabelloVec i) (cabelloVec i) := by
  decide

/-- All 18 Cabello rays are projectively distinct in `ℝ⁴` (strict Cauchy–Schwarz inequality:
    `(u · v)² < (u · u)(v · v)` for every pair `i ≠ j`, so no two vectors are proportional). -/
theorem cabello_distinct_rays :
    ∀ i j : Fin 18, i ≠ j →
      dot4Z (cabelloVec i) (cabelloVec j) * dot4Z (cabelloVec i) (cabelloVec j) <
        dot4Z (cabelloVec i) (cabelloVec i) * dot4Z (cabelloVec j) (cabelloVec j) := by
  decide

/-- Every one of the 9 tetrads is pairwise mutually orthogonal (`u · v = 0`),
    hence defines an orthogonal basis (rank-1 projective measurement) of `ℝ⁴`. -/
theorem cabello_bases_orthogonal :
    ∀ b : Fin 9, ∀ k1 k2 : Fin 4, k1 ≠ k2 →
      dot4Z (cabelloVec (cabelloBasis b k1)) (cabelloVec (cabelloBasis b k2)) = 0 := by
  decide

/-- **C4b (Kochen–Specker 18-Vector Uncolorability Theorem in `ℝ⁴`):**
    No noncontextual integer-valued assignment `c : Fin 18 → Int` (in particular, no
    `{0, 1}` Kochen–Specker coloring) can assign sum `1` to every one of the 9 orthogonal
    bases `cabelloBasis b`. Proof by exact double-counting parity (`2 · ∑ c_i = 9`). -/
theorem kochen_specker_18_uncolorable
    (c : Fin 18 → Int)
    (hbasis : ∀ b : Fin 9,
      c (cabelloBasis b 0) + c (cabelloBasis b 1) +
      c (cabelloBasis b 2) + c (cabelloBasis b 3) = 1) : False := by
  have hb0 := hbasis ⟨0, by omega⟩
  have hb1 := hbasis ⟨1, by omega⟩
  have hb2 := hbasis ⟨2, by omega⟩
  have hb3 := hbasis ⟨3, by omega⟩
  have hb4 := hbasis ⟨4, by omega⟩
  have hb5 := hbasis ⟨5, by omega⟩
  have hb6 := hbasis ⟨6, by omega⟩
  have hb7 := hbasis ⟨7, by omega⟩
  have hb8 := hbasis ⟨8, by omega⟩
  dsimp only [cabelloBasis] at hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8
  omega

end SchneewolfPhysics.Quantum
