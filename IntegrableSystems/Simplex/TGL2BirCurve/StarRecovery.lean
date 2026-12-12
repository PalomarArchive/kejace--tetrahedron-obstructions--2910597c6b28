module

public import IntegrableSystems.Simplex.TrackT.LastStarLaxEmbedding

/-!
# Star recovery for shared families with all four entries varying

For an arbitrary invertible shared family `A = [[a, b], [c, d]]` the canonical six-factor
product `M = A₀₁ A₀₂ A₁₂ A₀₃ A₁₃ A₂₃` (state slots `0, …, 5`) and its inverse contain
four explicit monomial strings:

* column `0` of `M` is `(a₀a₁a₃, c₀a₁a₃, c₁a₃, c₃)` (`forward_first_column`);
* row `0` of `M⁻¹` is `(δ₀δ₁δ₃, -β₀δ₁δ₃, -β₁δ₃, -β₃)` (`inverse_first_row`);
* row `3` of `M` is `(c₃, d₃c₄, d₃d₄c₅, d₃d₄d₅)` (`forward_last_row`);
* column `3` of `M⁻¹` is `(-β₃, -α₃β₄, -α₃α₄β₅, α₃α₄α₅)` (`inverse_last_column`),

where `α = a / det A`, `β = b / det A`, `δ = d / det A` are entries of `A⁻¹` up to sign.
So the canonical product determines the lower-left entries `c` and the ratios `β = b / det A`
on the first vertex star `{0, 1, 3}` and on the last vertex star `{3, 4, 5}`, provided the
diagonal entries used as multipliers do not vanish. If the pair `(c, b / det A)` (or one of
its two coordinates) determines the block, the existing star-recovery theorems and the original
global local iff give the tetrahedron equation.

Theorems (all on an arbitrary carrier `X`, over every field, with the original global local
iff `∀ q q', LocalEquation A q q' ↔ q' = R q` as the only hypothesis on `R`):

* `tetrahedron_of_pair_graph`: `a ≠ 0`, `d ≠ 0`, and `(c, b / det A)` determines `A`;
* `tetrahedron_of_lower_graph_first`: `a ≠ 0` and `c` determines `A`;
* `tetrahedron_of_lower_graph_last`: `d ≠ 0` and `c` determines `A` (this extends
  `GraphLaxRecovery.tetrahedron_of_lower_coordinate` from a constant to a varying `d`);
* `tetrahedron_of_upper_ratio_first`: `d ≠ 0` and `b / det A` determines `A`;
* `tetrahedron_of_upper_ratio_last`: `a ≠ 0` and `b / det A` determines `A`.

The statements are pointwise ("for every input of the carrier"), not generic. They are the
recovery half of conjecture T-GL2-BIR for label curves: a curve family whose lower-left entry,
or whose ratio `b / det A`, is a coordinate of the curve falls under one of them.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2BirCurve

open Matrix
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TrackT.InvertibleLaxEmbedding

variable {K X : Type*} [Field K]

section Units

variable (A : X → Matrix (Fin 2) (Fin 2) K) (hdet : ∀ x, (A x).det ≠ 0)

/-- `a / det A`, the lower-right entry of `A⁻¹`. -/
def alpha (x : X) : K := A x 0 0 / (A x).det

/-- `b / det A`, minus the upper-right entry of `A⁻¹`. -/
def beta (x : X) : K := A x 0 1 / (A x).det

/-- `d / det A`, the upper-left entry of `A⁻¹`. -/
def delta (x : X) : K := A x 1 1 / (A x).det

/-- `c / det A`, minus the lower-left entry of `A⁻¹`. -/
def gamma (x : X) : K := A x 1 0 / (A x).det

/-- The block with its explicit adjugate inverse. -/
def blockUnit (x : X) : (Matrix (Fin 2) (Fin 2) K)ˣ where
  val := A x
  inv := !![delta A x, -beta A x; -gamma A x, alpha A x]
  val_inv := by
    have h := hdet x
    have e := Matrix.det_fin_two (A x)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [alpha, beta, gamma, delta, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      field_simp <;> first | ring1 | linear_combination -e
  inv_val := by
    have h := hdet x
    have e := Matrix.det_fin_two (A x)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [alpha, beta, gamma, delta, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      field_simp <;> first | ring1 | linear_combination -e

/-- The six plane factors as units. -/
def unitFactor (i : Fin 6) (x : X) : (Matrix (Fin 4) (Fin 4) K)ˣ :=
  Units.map (embedding i) (blockUnit A hdet x)

theorem val_unitFactor (i : Fin 6) (x : X) :
    (unitFactor A hdet i x).val = factor A i x :=
  embedding_factor A i x

theorem val_canonicalProduct (s : State X) :
    (canonicalProduct (unitFactor A hdet) s).val = canonicalProduct (factor A) s := by
  simp only [canonicalProduct, word, Units.val_mul, val_unitFactor]

/-- Equal canonical products have equal unit products. -/
theorem unit_eq_of_product_eq (s t : State X)
    (hp : canonicalProduct (factor A) s = canonicalProduct (factor A) t) :
    canonicalProduct (unitFactor A hdet) s = canonicalProduct (unitFactor A hdet) t :=
  Units.ext ((val_canonicalProduct A hdet s).trans
    (hp.trans (val_canonicalProduct A hdet t).symm))

end Units

section Formulas

variable (A : X → Matrix (Fin 2) (Fin 2) K)

/-- Column `0` of the canonical product: the first vertex star, lower-left entries. -/
theorem forward_first_column (s : State X) (i : Fin 4) :
    canonicalProduct (factor A) s i 0 =
      ![A (s 0) 0 0 * A (s 1) 0 0 * A (s 3) 0 0, A (s 0) 1 0 * A (s 1) 0 0 * A (s 3) 0 0,
        A (s 1) 1 0 * A (s 3) 0 0, A (s 3) 1 0] i := by
  fin_cases i <;>
    simp [canonicalProduct, word, factor, planeFactor, Matrix.mul_apply,
      Fin.sum_univ_succ] <;> ring

/-- Row `3` of the canonical product: the last vertex star, lower-left entries. -/
theorem forward_last_row (s : State X) (j : Fin 4) :
    canonicalProduct (factor A) s 3 j =
      ![A (s 3) 1 0, A (s 3) 1 1 * A (s 4) 1 0, A (s 3) 1 1 * A (s 4) 1 1 * A (s 5) 1 0,
        A (s 3) 1 1 * A (s 4) 1 1 * A (s 5) 1 1] j := by
  fin_cases j <;>
    simp [canonicalProduct, word, factor, planeFactor, Matrix.mul_apply,
      Fin.sum_univ_succ] <;> ring

variable (hdet : ∀ x, (A x).det ≠ 0)

/-- Row `0` of the inverse product: the first vertex star, ratios `b / det A`. -/
theorem inverse_first_row (s : State X) (j : Fin 4) :
    ((canonicalProduct (unitFactor A hdet) s)⁻¹).val 0 j =
      ![delta A (s 0) * delta A (s 1) * delta A (s 3),
        -beta A (s 0) * delta A (s 1) * delta A (s 3),
        -beta A (s 1) * delta A (s 3), -beta A (s 3)] j := by
  fin_cases j <;>
    simp [canonicalProduct, word, _root_.mul_inv_rev, unitFactor, Units.val_mul,
      embedding, blockUnit, factor, planeFactor, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    ring

/-- Column `3` of the inverse product: the last vertex star, ratios `b / det A`. -/
theorem inverse_last_column (s : State X) (i : Fin 4) :
    ((canonicalProduct (unitFactor A hdet) s)⁻¹).val i 3 =
      ![-beta A (s 3), -alpha A (s 3) * beta A (s 4),
        -alpha A (s 3) * alpha A (s 4) * beta A (s 5),
        alpha A (s 3) * alpha A (s 4) * alpha A (s 5)] i := by
  fin_cases i <;>
    simp [canonicalProduct, word, _root_.mul_inv_rev, unitFactor, Units.val_mul,
      embedding, blockUnit, factor, planeFactor, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    ring

end Formulas

section Recovery

variable (A : X → Matrix (Fin 2) (Fin 2) K)

theorem alpha_congr {x y : X} (h : A x = A y) : alpha A x = alpha A y := by simp [alpha, h]

theorem beta_congr {x y : X} (h : A x = A y) : beta A x = beta A y := by simp [beta, h]

theorem delta_congr {x y : X} (h : A x = A y) : delta A x = delta A y := by simp [delta, h]

variable (hdet : ∀ x, (A x).det ≠ 0)

include hdet in
theorem alpha_ne_zero (ha : ∀ x, A x 0 0 ≠ 0) (x : X) : alpha A x ≠ 0 :=
  div_ne_zero (ha x) (hdet x)

include hdet in
theorem delta_ne_zero (hd : ∀ x, A x 1 1 ≠ 0) (x : X) : delta A x ≠ 0 :=
  div_ne_zero (hd x) (hdet x)

/-- First vertex star from column `0`: a nonzero upper-left entry and a lower-left entry that
determines the block. -/
theorem first_star_of_lower (ha : ∀ x, A x 0 0 ≠ 0)
    (hgraph : ∀ x y, A x 1 0 = A y 1 0 → A x = A y) (s t : State X)
    (hp : canonicalProduct (factor A) s = canonicalProduct (factor A) t) :
    A (s 0) = A (t 0) ∧ A (s 1) = A (t 1) ∧ A (s 3) = A (t 3) := by
  have hf (i : Fin 4) := congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M i 0) hp
  simp only [forward_first_column] at hf
  have h3 : A (s 3) = A (t 3) := hgraph _ _ (hf 3)
  have h1 : A (s 1) = A (t 1) := by
    have e : A (s 1) 1 0 * A (s 3) 0 0 = A (t 1) 1 0 * A (t 3) 0 0 := hf 2
    rw [h3] at e
    exact hgraph _ _ (mul_right_cancel₀ (ha _) e)
  have h0 : A (s 0) = A (t 0) := by
    have e : A (s 0) 1 0 * A (s 1) 0 0 * A (s 3) 0 0 =
        A (t 0) 1 0 * A (t 1) 0 0 * A (t 3) 0 0 := hf 1
    rw [h1, h3] at e
    exact hgraph _ _ (mul_right_cancel₀ (ha _) (mul_right_cancel₀ (ha _) e))
  exact ⟨h0, h1, h3⟩

/-- Last vertex star from row `3`: a nonzero lower-right entry and a lower-left entry that
determines the block. -/
theorem last_star_of_lower (hd : ∀ x, A x 1 1 ≠ 0)
    (hgraph : ∀ x y, A x 1 0 = A y 1 0 → A x = A y) (s t : State X)
    (hp : canonicalProduct (factor A) s = canonicalProduct (factor A) t) :
    A (s 3) = A (t 3) ∧ A (s 4) = A (t 4) ∧ A (s 5) = A (t 5) := by
  have hf (j : Fin 4) := congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M 3 j) hp
  simp only [forward_last_row] at hf
  have h3 : A (s 3) = A (t 3) := hgraph _ _ (hf 0)
  have h4 : A (s 4) = A (t 4) := by
    have e : A (s 3) 1 1 * A (s 4) 1 0 = A (t 3) 1 1 * A (t 4) 1 0 := hf 1
    rw [h3] at e
    exact hgraph _ _ (mul_left_cancel₀ (hd _) e)
  have h5 : A (s 5) = A (t 5) := by
    have e : A (s 3) 1 1 * A (s 4) 1 1 * A (s 5) 1 0 =
        A (t 3) 1 1 * A (t 4) 1 1 * A (t 5) 1 0 := hf 2
    rw [h3, h4] at e
    exact hgraph _ _ (mul_left_cancel₀ (mul_ne_zero (hd _) (hd _)) e)
  exact ⟨h3, h4, h5⟩

include hdet in
/-- First vertex star from row `0` of the inverse: a nonzero lower-right entry and a ratio
`b / det A` that determines the block. -/
theorem first_star_of_upper_ratio (hd : ∀ x, A x 1 1 ≠ 0)
    (hgraph : ∀ x y, beta A x = beta A y → A x = A y) (s t : State X)
    (hp : canonicalProduct (factor A) s = canonicalProduct (factor A) t) :
    A (s 0) = A (t 0) ∧ A (s 1) = A (t 1) ∧ A (s 3) = A (t 3) := by
  have hu := unit_eq_of_product_eq A hdet s t hp
  have hi (j : Fin 4) := congrArg (fun U : (Matrix (Fin 4) (Fin 4) K)ˣ ↦ U⁻¹.val 0 j) hu
  simp only [inverse_first_row] at hi
  have h3 : A (s 3) = A (t 3) := hgraph _ _ (neg_injective (hi 3))
  have h1 : A (s 1) = A (t 1) := by
    have e : -beta A (s 1) * delta A (s 3) = -beta A (t 1) * delta A (t 3) := hi 2
    rw [delta_congr A h3] at e
    exact hgraph _ _ (neg_injective (mul_right_cancel₀ (delta_ne_zero A hdet hd _) e))
  have h0 : A (s 0) = A (t 0) := by
    have e : -beta A (s 0) * delta A (s 1) * delta A (s 3) =
        -beta A (t 0) * delta A (t 1) * delta A (t 3) := hi 1
    rw [delta_congr A h1, delta_congr A h3] at e
    exact hgraph _ _ (neg_injective (mul_right_cancel₀ (delta_ne_zero A hdet hd _)
      (mul_right_cancel₀ (delta_ne_zero A hdet hd _) e)))
  exact ⟨h0, h1, h3⟩

include hdet in
/-- Last vertex star from column `3` of the inverse: a nonzero upper-left entry and a ratio
`b / det A` that determines the block. -/
theorem last_star_of_upper_ratio (ha : ∀ x, A x 0 0 ≠ 0)
    (hgraph : ∀ x y, beta A x = beta A y → A x = A y) (s t : State X)
    (hp : canonicalProduct (factor A) s = canonicalProduct (factor A) t) :
    A (s 3) = A (t 3) ∧ A (s 4) = A (t 4) ∧ A (s 5) = A (t 5) := by
  have hu := unit_eq_of_product_eq A hdet s t hp
  have hi (i : Fin 4) := congrArg (fun U : (Matrix (Fin 4) (Fin 4) K)ˣ ↦ U⁻¹.val i 3) hu
  simp only [inverse_last_column] at hi
  have h3 : A (s 3) = A (t 3) := hgraph _ _ (neg_injective (hi 0))
  have h4 : A (s 4) = A (t 4) := by
    have e : -alpha A (s 3) * beta A (s 4) = -alpha A (t 3) * beta A (t 4) := hi 1
    rw [alpha_congr A h3] at e
    exact hgraph _ _ (mul_left_cancel₀ (neg_ne_zero.mpr (alpha_ne_zero A hdet ha _)) e)
  have h5 : A (s 5) = A (t 5) := by
    have e : -alpha A (s 3) * alpha A (s 4) * beta A (s 5) =
        -alpha A (t 3) * alpha A (t 4) * beta A (t 5) := hi 2
    rw [alpha_congr A h3, alpha_congr A h4] at e
    exact hgraph _ _ (mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr
      (alpha_ne_zero A hdet ha _)) (alpha_ne_zero A hdet ha _)) e)
  exact ⟨h3, h4, h5⟩

include hdet in
/-- First vertex star from column `0` and from row `0` of the inverse: both diagonal entries
nonzero and the pair `(c, b / det A)` determines the block. Neither coordinate alone needs
to determine it. -/
theorem first_star_of_pair (ha : ∀ x, A x 0 0 ≠ 0) (hd : ∀ x, A x 1 1 ≠ 0)
    (hpair : ∀ x y, A x 1 0 = A y 1 0 → beta A x = beta A y → A x = A y) (s t : State X)
    (hp : canonicalProduct (factor A) s = canonicalProduct (factor A) t) :
    A (s 0) = A (t 0) ∧ A (s 1) = A (t 1) ∧ A (s 3) = A (t 3) := by
  have hf (i : Fin 4) := congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M i 0) hp
  simp only [forward_first_column] at hf
  have hu := unit_eq_of_product_eq A hdet s t hp
  have hi (j : Fin 4) := congrArg (fun U : (Matrix (Fin 4) (Fin 4) K)ˣ ↦ U⁻¹.val 0 j) hu
  simp only [inverse_first_row] at hi
  have h3 : A (s 3) = A (t 3) := hpair _ _ (hf 3) (neg_injective (hi 3))
  have h1 : A (s 1) = A (t 1) := by
    have e : A (s 1) 1 0 * A (s 3) 0 0 = A (t 1) 1 0 * A (t 3) 0 0 := hf 2
    have e' : -beta A (s 1) * delta A (s 3) = -beta A (t 1) * delta A (t 3) := hi 2
    rw [h3] at e
    rw [delta_congr A h3] at e'
    exact hpair _ _ (mul_right_cancel₀ (ha _) e)
      (neg_injective (mul_right_cancel₀ (delta_ne_zero A hdet hd _) e'))
  have h0 : A (s 0) = A (t 0) := by
    have e : A (s 0) 1 0 * A (s 1) 0 0 * A (s 3) 0 0 =
        A (t 0) 1 0 * A (t 1) 0 0 * A (t 3) 0 0 := hf 1
    have e' : -beta A (s 0) * delta A (s 1) * delta A (s 3) =
        -beta A (t 0) * delta A (t 1) * delta A (t 3) := hi 1
    rw [h1, h3] at e
    rw [delta_congr A h1, delta_congr A h3] at e'
    exact hpair _ _ (mul_right_cancel₀ (ha _) (mul_right_cancel₀ (ha _) e))
      (neg_injective (mul_right_cancel₀ (delta_ne_zero A hdet hd _)
        (mul_right_cancel₀ (delta_ne_zero A hdet hd _) e')))
  exact ⟨h0, h1, h3⟩

end Recovery

section Tetrahedron

variable (A : X → Matrix (Fin 2) (Fin 2) K) (hdet : ∀ x, (A x).det ≠ 0)
  (R : Triple X → Triple X) (h : ∀ q q', LocalEquation A q q' ↔ q' = R q)

include hdet h

/-- **Pair recovery.** An invertible shared family with nonzero diagonal entries, whose pair
`(c, b / det A)` determines the block, has a tetrahedron map whenever the original local
equation has exactly one output for every input. -/
theorem tetrahedron_of_pair_graph (ha : ∀ x, A x 0 0 ≠ 0) (hd : ∀ x, A x 1 1 ≠ 0)
    (hpair : ∀ x y, A x 1 0 = A y 1 0 → beta A x = beta A y → A x = A y) :
    IsTetrahedronMap R :=
  tetrahedron_of_matrix_star_recovery A R hdet h (first_star_of_pair A hdet ha hd hpair)

/-- The lower-left entry determines the block and the upper-left entry never vanishes. -/
theorem tetrahedron_of_lower_graph_first (ha : ∀ x, A x 0 0 ≠ 0)
    (hgraph : ∀ x y, A x 1 0 = A y 1 0 → A x = A y) : IsTetrahedronMap R :=
  tetrahedron_of_matrix_star_recovery A R hdet h (first_star_of_lower A ha hgraph)

/-- The lower-left entry determines the block and the lower-right entry never vanishes. The
lower-right entry may vary (`GraphLaxRecovery.tetrahedron_of_lower_coordinate` is the case of
a constant one). -/
theorem tetrahedron_of_lower_graph_last (hd : ∀ x, A x 1 1 ≠ 0)
    (hgraph : ∀ x y, A x 1 0 = A y 1 0 → A x = A y) : IsTetrahedronMap R :=
  tetrahedron_of_matrix_last_star_recovery A R hdet h (last_star_of_lower A hd hgraph)

/-- The ratio `b / det A` determines the block and the lower-right entry never vanishes. -/
theorem tetrahedron_of_upper_ratio_first (hd : ∀ x, A x 1 1 ≠ 0)
    (hgraph : ∀ x y, beta A x = beta A y → A x = A y) : IsTetrahedronMap R :=
  tetrahedron_of_matrix_star_recovery A R hdet h (first_star_of_upper_ratio A hdet hd hgraph)

/-- The ratio `b / det A` determines the block and the upper-left entry never vanishes. -/
theorem tetrahedron_of_upper_ratio_last (ha : ∀ x, A x 0 0 ≠ 0)
    (hgraph : ∀ x y, beta A x = beta A y → A x = A y) : IsTetrahedronMap R :=
  tetrahedron_of_matrix_last_star_recovery A R hdet h (last_star_of_upper_ratio A hdet ha hgraph)

end Tetrahedron

end IntegrableSystems.Simplex.TGL2BirCurve
