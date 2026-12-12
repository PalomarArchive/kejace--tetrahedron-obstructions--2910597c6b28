module

public import IntegrableSystems.Simplex.TGL2BirCurveGeneric2.UpperRight

/-!
# Sergeev's cases (α) and (ε) in the generic form of T-GL2-BIR

Instances of `birationalClaim_upperRight` and `birationalClaim_lowerLeft` (Sergeev,
solv-int/9709006 §3). The pointwise forms are `TGL2BirCurve.sergeevAlpha` and
`TGL2BirCurve.sergeevEpsilon`; here the local iff is assumed only for generic input and generic
output, as in `TGL2Birational.BirationalClaim K 1`, and the local maps are arbitrary elsewhere.

* (α) `[[1, t], [0, k]]`, `k ≠ 0`: the upper-right entry is the coordinate (`UpperRight.lean`).
  The lower-left entry is constant, so `LowerLeft.lean` does not apply.
* (ε) `[[t, 1 + i t], [1 - i t, t]]`, `i² = -1`: both off-diagonal entries have degree one;
  `LowerLeft.lean` applies.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2BirCurveGeneric2

open MvPolynomial Matrix
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic (Generically stateOf tripleOf evalBlock)

variable {K : Type*} [Field K]

/-- Sergeev (α) as a polynomial family. -/
noncomputable def alphaBlock (k : K) : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K) :=
  !![1, X 0; 0, C k]

/-- Sergeev (ε) as a polynomial family. -/
noncomputable def epsilonBlock (i : K) : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K) :=
  !![X 0, 1 + C i * X 0; 1 - C i * X 0, X 0]

theorem alphaBlock_det (k : K) (hk : k ≠ 0) : (alphaBlock k).det ≠ 0 := by
  rw [alphaBlock, Matrix.det_fin_two_of, one_mul, mul_zero, sub_zero]
  exact (map_ne_zero_iff _ (C_injective _ _)).mpr hk

theorem epsilonBlock_det (i : K) (hi : i * i = -1) : (epsilonBlock i).det ≠ 0 := by
  have e : C i * C i = (-1 : MvPolynomial (Fin 1) K) := by
    rw [← map_mul, hi, map_neg, map_one]
  have hd : (epsilonBlock i).det = -1 := by
    rw [epsilonBlock, Matrix.det_fin_two_of]
    linear_combination (X 0 : MvPolynomial (Fin 1) K) ^ 2 * e
  rw [hd]
  exact neg_ne_zero.mpr one_ne_zero

variable [Infinite K]

/-- **Sergeev (α), generic form.** -/
theorem birational_sergeevAlpha (k : K) (hk : k ≠ 0)
    (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (evalBlock (alphaBlock k)) (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hinv : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q, LocalEquation (evalBlock (alphaBlock k)) q (tripleOf y) ↔ q = R' (tripleOf y)) :
    Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) :=
  birationalClaim_upperRight (alphaBlock k) (b₁ := 1) (b₀ := 0) one_ne_zero
    (by simp [alphaBlock]) (by simp [alphaBlock])
    (by simpa [alphaBlock] using (map_ne_zero_iff _ (C_injective (Fin 1) K)).mpr hk) R R'
    (alphaBlock_det k hk) hloc hinv

/-- **Sergeev (ε), generic form.** -/
theorem birational_sergeevEpsilon (i : K) (hi : i * i = -1)
    (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (evalBlock (epsilonBlock i)) (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hinv : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q, LocalEquation (evalBlock (epsilonBlock i)) q (tripleOf y) ↔ q = R' (tripleOf y)) :
    Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  have hi0 : i ≠ 0 := by
    rintro rfl
    simp at hi
  refine birationalClaim_lowerLeft (epsilonBlock i) (c₁ := -i) (c₀ := 1) (neg_ne_zero.mpr hi0)
    ?_ ?_ ?_ R R' (epsilonBlock_det i hi) hloc hinv
  · simp only [epsilonBlock, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one, map_neg, map_one]
    ring
  · exact X_ne_zero (R := K) (0 : Fin 1)
  · exact X_ne_zero (R := K) (0 : Fin 1)

end IntegrableSystems.Simplex.TGL2BirCurveGeneric2
