# Claim C4 — State-Independent Quantum Contextuality (Peres–Mermin & Kochen–Specker)

- **Status:** `lean-verified`
- **Lean Module:** [`SchneewolfPhysics/Quantum/Contextuality.lean`](../../../SchneewolfPhysics/Quantum/Contextuality.lean)
- **Computational Script:** [`scripts/verify.py`](../scripts/verify.py) (Parts D1 and D2)

## Statement

Quantum mechanics admits no noncontextual hidden-variable (NCHV) assignment in Hilbert space dimension `d ≥ 4`, independently of the prepared quantum state:

### C4a — Peres–Mermin Magic Square (Two-Qubit Contextuality over `ℤ[i]`)

Consider the `3 × 3` grid `pmOp : Fin 3 → Fin 3 → Mat4G` of exact two-qubit Pauli observables over the Gaussian integers `ℤ[i]`:

| | Col 0 | Col 1 | Col 2 | Row product |
|---|---|---|---|---|
| **Row 0** | `X ⊗ I` | `I ⊗ X` | `X ⊗ X` | `+I₄` |
| **Row 1** | `I ⊗ Y` | `Y ⊗ I` | `Y ⊗ Y` | `+I₄` |
| **Row 2** | `X ⊗ Y` | `Y ⊗ X` | `Z ⊗ Z` | `+I₄` |
| **Col product** | `+I₄` | `+I₄` | `-I₄` | |

1. Every entry is Hermitian (`M† = M`) and involutory (`M² = I₄`, eigenvalues in `{-1, +1}`).
2. Entries within each row or column mutually commute (forming 6 jointly measurable contexts).
3. All three rows and columns 0 and 1 multiply to `+I₄`, while column 2 multiplies to `-I₄`.
4. **No-go theorem:** No noncontextual assignment `v : Fin 3 → Fin 3 → Int` can satisfy all 6 product constraints (`+1 = -1` contradiction).

### C4b — Cabello–Estebaranz–García-Alcaine 18-Vector Kochen–Specker Set in `ℤ⁴ ⊂ ℝ⁴`

Consider the 18 integer vectors `cabelloVec : Fin 18 → Vec4Z` and 9 tetrads `cabelloBasis : Fin 9 → Fin 4 → Fin 18`:

1. Every vector is nonzero (`u · u > 0`).
2. All 18 rays are projectively distinct in `ℝ⁴` via strict Cauchy–Schwarz: `(u · v)² < (u · u)(v · v)` for all `i ≠ j`.
3. Every tetrad is pairwise orthogonal (`u · v = 0`), defining a 4-outcome rank-1 projective measurement basis of `ℝ⁴`.
4. **No-go theorem:** No noncontextual integer assignment `c : Fin 18 → Int` (in particular, no `{0, 1}` Kochen–Specker coloring) assigns sum `1` to every one of the 9 orthogonal bases (`2 · ∑ c_i = 9` parity obstruction).

## Verified Lean 4 Headlines

- `SchneewolfPhysics.Quantum.pmOp_hermitian` — axioms: `[propext, Quot.sound]`
- `SchneewolfPhysics.Quantum.pmOp_involutory` — axioms: `[propext, Quot.sound]`
- `SchneewolfPhysics.Quantum.pmOp_rows_commute` — axioms: `[propext, Quot.sound]`
- `SchneewolfPhysics.Quantum.pmOp_cols_commute` — axioms: `[propext, Quot.sound]`
- `SchneewolfPhysics.Quantum.pmOp_row_products` — axioms: `[propext, Quot.sound]`
- `SchneewolfPhysics.Quantum.pmOp_col_products` — axioms: `[propext, Quot.sound]`
- `SchneewolfPhysics.Quantum.peres_mermin_no_noncontextual_assignment` — axioms: `[propext, Quot.sound]`
- `SchneewolfPhysics.Quantum.cabello_nonzero` — axioms: `[]`
- `SchneewolfPhysics.Quantum.cabello_distinct_rays` — axioms: `[]`
- `SchneewolfPhysics.Quantum.cabello_bases_orthogonal` — axioms: `[propext, Quot.sound]`
- `SchneewolfPhysics.Quantum.kochen_specker_18_uncolorable` — axioms: `[propext, Quot.sound]`

## Proof Sketch

All finite matrix identities in `ℤ[i]` and inner-product / Cauchy–Schwarz checks in `ℤ⁴` are discharged directly by kernel `decide` (no `native_decide`). Peres–Mermin unassignability follows by regrouping the product of all 9 entries via `ac_rfl` (`1 = -1`). Kochen–Specker uncolorability follows by summing the 9 basis equations, where each of the 18 rays appears with exact multiplicity `2` (`2 · ∑ c_i = 9`), closed by `omega`.
