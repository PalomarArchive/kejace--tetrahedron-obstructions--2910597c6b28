module

public import IntegrableSystems.Simplex.TrackT.InvertibleLaxEmbedding

/-!
# A regular constant-determinant case of the shared Lax implication

The blocks have the form `[[κ + b*c, b], [c, 1]]`, with `κ ≠ 0` and
nonzero upper-left entry. Both off-diagonal entries may vary independently.
The inverse product recovers the three upper-right entries incident to the
first vertex; the forward product then recovers their lower-left entries.
The original local iff, rather than global six-factor injectivity, finishes
the tetrahedron proof. Global local solvability remains an explicit hypothesis.

The matrix family is the equal-parameter leaf of Konstantinou-Rizos,
*Nonlinear Schrödinger type tetrahedron maps*, arXiv:2005.13574, §4.2.
The result here retains arbitrary carriers, all field characteristics, and
the original global local iff; no novelty of the matrix family is claimed.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.RegularConstantDeterminantLax

open Matrix GroupTetrahedronMaps RefactorizationPrinciple LaxEmbeddingBridge
open InvertibleLaxEmbedding

variable {K X : Type*} [Field K]

/-- Two varying entries with fixed determinant and lower-right entry one. -/
def matrix (κ b c : K) : Matrix (Fin 2) (Fin 2) K := !![κ + b * c, b; c, 1]

/-- The family has constant determinant. -/
theorem det_matrix (κ b c : K) : (matrix κ b c).det = κ := by
  simp [matrix, Matrix.det_fin_two]

/-- The explicit inverse, packaged as a unit for use in every plane. -/
def matrixUnit (κ : K) (hκ : κ ≠ 0) (b c : K) : (Matrix (Fin 2) (Fin 2) K)ˣ where
  val := matrix κ b c
  inv := !![κ⁻¹, -b * κ⁻¹; -c * κ⁻¹, (κ + b * c) * κ⁻¹]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrix, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp <;> ring
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrix, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp <;> ring

/-- The six actual plane factors, retaining their inverses. -/
def unitFactor (κ : K) (hκ : κ ≠ 0) (b c : X → K) (i : Fin 6) (x : X) :
    (Matrix (Fin 4) (Fin 4) K)ˣ :=
  Units.map (embedding i) (matrixUnit κ hκ (b x) (c x))

/-- Forgetting the unit structure gives the original prescribed factor. -/
theorem val_unitFactor (κ : K) (hκ : κ ≠ 0) (b c : X → K) (i : Fin 6) (x : X) :
    (unitFactor κ hκ b c i x).val = factor (fun x ↦ matrix κ (b x) (c x)) i x :=
  embedding_factor (fun x ↦ matrix κ (b x) (c x)) i x

/-- The unit product is precisely the original canonical matrix product. -/
theorem val_canonicalProduct (κ : K) (hκ : κ ≠ 0) (b c : X → K) (s : State X) :
    (canonicalProduct (unitFactor κ hκ b c) s).val =
      canonicalProduct (factor (fun x ↦ matrix κ (b x) (c x))) s := by
  simp only [canonicalProduct, word, Units.val_mul, val_unitFactor]

/-- The first row of the inverse isolates three upper-right entries, even when
some upper-left entries vanish. -/
theorem inverse_first_row (κ : K) (hκ : κ ≠ 0) (b c : X → K) (s : State X)
    (j : Fin 4) :
    ((canonicalProduct (unitFactor κ hκ b c) s)⁻¹).val 0 j =
      ![κ⁻¹ ^ 3, -b (s 0) * κ⁻¹ ^ 3, -b (s 1) * κ⁻¹ ^ 2, -b (s 3) * κ⁻¹] j := by
  fin_cases j <;>
    simp [canonicalProduct, word, _root_.mul_inv_rev, unitFactor, Units.val_mul,
      embedding, matrixUnit, factor, planeFactor,
      Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- The first column gives the lower-left entries successively when the next
upper-left entry is nonzero. -/
theorem forward_first_column (κ : K) (b c : X → K) (s : State X) (i : Fin 4) :
    canonicalProduct (factor (fun x ↦ matrix κ (b x) (c x))) s i 0 =
      ![(κ + b (s 0) * c (s 0)) * (κ + b (s 1) * c (s 1)) *
          (κ + b (s 3) * c (s 3)),
        c (s 0) * (κ + b (s 1) * c (s 1)) * (κ + b (s 3) * c (s 3)),
        c (s 1) * (κ + b (s 3) * c (s 3)), c (s 3)] i := by
  fin_cases i <;>
    simp [canonicalProduct, word, factor, planeFactor, matrix,
      Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- The three upper-right entries are always recoverable from the product;
this statement needs no nonvanishing condition on individual entries. -/
theorem upper_right_star_recovery (κ : K) (hκ : κ ≠ 0) (b c : X → K)
    (s t : State X)
    (hp : canonicalProduct (factor (fun x ↦ matrix κ (b x) (c x))) s =
      canonicalProduct (factor (fun x ↦ matrix κ (b x) (c x))) t) :
    b (s 0) = b (t 0) ∧ b (s 1) = b (t 1) ∧ b (s 3) = b (t 3) := by
  have hu : canonicalProduct (unitFactor κ hκ b c) s =
      canonicalProduct (unitFactor κ hκ b c) t :=
    Units.ext ((val_canonicalProduct κ hκ b c s).trans
      (hp.trans (val_canonicalProduct κ hκ b c t).symm))
  have hi (j : Fin 4) := congrArg (fun U : (Matrix (Fin 4) (Fin 4) K)ˣ ↦ U⁻¹.val 0 j) hu
  simp only [inverse_first_row] at hi
  exact ⟨neg_injective (mul_right_cancel₀ (pow_ne_zero 3 (inv_ne_zero hκ)) (hi 1)),
    neg_injective (mul_right_cancel₀ (pow_ne_zero 2 (inv_ne_zero hκ)) (hi 2)),
    neg_injective (mul_right_cancel₀ (inv_ne_zero hκ) (hi 3))⟩

/-- On the regular stratum the canonical product determines the three blocks
incident to the first vertex. No injectivity of the carrier coordinates is used. -/
theorem matrix_star_recovery (κ : K) (hκ : κ ≠ 0) (b c : X → K)
    (ha : ∀ x, κ + b x * c x ≠ 0) (s t : State X)
    (hp : canonicalProduct (factor (fun x ↦ matrix κ (b x) (c x))) s =
      canonicalProduct (factor (fun x ↦ matrix κ (b x) (c x))) t) :
    matrix κ (b (s 0)) (c (s 0)) = matrix κ (b (t 0)) (c (t 0)) ∧
    matrix κ (b (s 1)) (c (s 1)) = matrix κ (b (t 1)) (c (t 1)) ∧
    matrix κ (b (s 3)) (c (s 3)) = matrix κ (b (t 3)) (c (t 3)) := by
  obtain ⟨hb0, hb1, hb3⟩ := upper_right_star_recovery κ hκ b c s t hp
  have hf (i : Fin 4) := congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M i 0) hp
  simp only [forward_first_column] at hf
  have hc3 : c (s 3) = c (t 3) := hf 3
  have hc1 : c (s 1) = c (t 1) := by
    apply mul_right_cancel₀ (ha (t 3))
    simpa [hb3, hc3] using hf 2
  have hc0 : c (s 0) = c (t 0) := by
    apply mul_right_cancel₀ (ha (t 1))
    apply mul_right_cancel₀ (ha (t 3))
    simpa [hb1, hc1, hb3, hc3] using hf 1
  simp only [hb0, hb1, hb3, hc0, hc1, hc3, and_self]

/-- The original everywhere local existence-and-uniqueness iff implies TE for
this regular, potentially nontriangular two-entry family over every field.
Neither a formula for the local map nor global label injectivity is assumed. -/
theorem tetrahedron_of_local_iff (κ : K) (hκ : κ ≠ 0) (b c : X → K)
    (ha : ∀ x, κ + b x * c x ≠ 0) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation (fun x ↦ matrix κ (b x) (c x)) q q' ↔ q' = R q) :
    IsTetrahedronMap R :=
  tetrahedron_of_matrix_star_recovery _ R (fun x ↦ (det_matrix κ (b x) (c x)).trans_ne hκ)
    h (matrix_star_recovery κ hκ b c ha)

end IntegrableSystems.Simplex.TrackT.RegularConstantDeterminantLax
