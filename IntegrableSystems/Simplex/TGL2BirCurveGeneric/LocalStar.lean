module

public import IntegrableSystems.Simplex.TGL2BirCurve.StarRecovery

/-!
# Star recovery at one state, with the local iff only on a set of inputs

`TGL2BirCurve.StarRecovery` assumes the local iff `LocalEquation A q q' ↔ q' = R q` for every
input `q`. For the generic form of T-GL2-BIR the iff holds only on a set `G` of inputs (the
complement of a hypersurface). This file proves the tetrahedron equation at one state `s`
under the hypotheses that

* the eight inputs of the two paths at `s` lie in `G` (`PathsDomain R G s`), and
* the blocks at three endpoint labels are invertible.

Both theorems assume that the lower-left entry `c` separates labels (`hc`, for example
`c(t) = c₁ t + c₀` with `c₁ ≠ 0` on the affine line).

* `paths_eq_of_last_star`: the lower-right entry `d` never vanishes. The row `3` of the canonical
  product recovers the labels `3, 4, 5`; uniqueness at the last input of the right path
  recovers labels `0, 1, 2`.
* `paths_eq_of_first_star`: the upper-left entry `a` never vanishes. Column `0` recovers the
  labels `0, 1, 3`; uniqueness at the last input of the left path recovers labels `2, 4, 5`.

No global uniqueness and no global invertibility is used.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2BirCurveGeneric

open Matrix
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TrackT.InvertibleLaxEmbedding
open IntegrableSystems.Simplex.TGL2BirCurve

variable {K X : Type*} [Field K]

variable (A : X → Matrix (Fin 2) (Fin 2) K) (R : Triple X → Triple X) (G : Triple X → Prop)
  (hG : ∀ q, G q → ∀ q', LocalEquation A q q' ↔ q' = R q)

include hG

/-- **Last-star recovery at one state.** -/
theorem paths_eq_of_last_star (hd : ∀ x, A x 1 1 ≠ 0)
    (hc : ∀ x y, A x 1 0 = A y 1 0 → x = y) (s : State X) (hs : PathsDomain R G s)
    (hdet : ∀ m : Fin 6, (A (rightPath R s m)).det ≠ 0) :
    leftPath R s = rightPath R s := by
  have hloc : ∀ q, G q → LocalEquation A q (R q) := fun q hq ↦ (hG q hq (R q)).mpr rfl
  have hp := canonicalProduct_paths_of_local A R G hloc s hs
  have hf (j : Fin 4) := congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M 3 j) hp
  simp only [forward_last_row] at hf
  have h3 : leftPath R s 3 = rightPath R s 3 := hc _ _ (hf 0)
  have h4 : leftPath R s 4 = rightPath R s 4 := by
    have e : A (leftPath R s 3) 1 1 * A (leftPath R s 4) 1 0 =
        A (rightPath R s 3) 1 1 * A (rightPath R s 4) 1 0 := hf 1
    rw [h3] at e
    exact hc _ _ (mul_left_cancel₀ (hd _) e)
  have h5 : leftPath R s 5 = rightPath R s 5 := by
    have e : A (leftPath R s 3) 1 1 * A (leftPath R s 4) 1 1 * A (leftPath R s 5) 1 0 =
        A (rightPath R s 3) 1 1 * A (rightPath R s 4) 1 1 * A (rightPath R s 5) 1 0 := hf 2
    rw [h3, h4] at e
    exact hc _ _ (mul_left_cancel₀ (mul_ne_zero (hd _) (hd _)) e)
  have he := face_product_eq_of_last_star (factor A) _ _
    (congrArg (factor A 3) h3) (congrArg (factor A 4) h4) (congrArg (factor A 5) h5)
    (factor_isUnit_of_det A _ _ (hdet 3)) (factor_isUnit_of_det A _ _ (hdet 4))
    (factor_isUnit_of_det A _ _ (hdet 5)) hp
  let q := readTriple (step₁₂₄ R (step₁₃₄ R (step₂₃₄ R s))) 0 1 2
  have hGq : G q := (hs 3).2
  have hq : readTriple (rightPath R s) 0 1 2 = R q := by
    simp [q, rightPath, step₁₂₃, onTriple, readTriple]
  have hl : LocalUniqueness.LocalRelation (factor A) 0 1 2 q
      (readTriple (leftPath R s) 0 1 2) := by
    simpa only [LocalUniqueness.LocalRelation, LocalRefactorization, ← hq,
      readTriple, mul_assoc, ← he] using (refactorizes_of_local A R G hloc).face123 q hGq
  have ht := ((hG q hGq _).mp ((localRelation_iff A 0 q _).mp hl)).trans hq.symm
  funext i
  fin_cases i
  · simpa [readTriple] using congrArg (fun q : Triple X ↦ q.1) ht
  · exact congrArg (fun q : Triple X ↦ q.2.1) ht
  · exact congrArg (fun q : Triple X ↦ q.2.2) ht
  · exact h3
  · exact h4
  · exact h5

/-- **First-star recovery at one state.** -/
theorem paths_eq_of_first_star (ha : ∀ x, A x 0 0 ≠ 0)
    (hc : ∀ x y, A x 1 0 = A y 1 0 → x = y) (s : State X) (hs : PathsDomain R G s)
    (hdet : ∀ m : Fin 6, (A (rightPath R s m)).det ≠ 0) :
    leftPath R s = rightPath R s := by
  have hloc : ∀ q, G q → LocalEquation A q (R q) := fun q hq ↦ (hG q hq (R q)).mpr rfl
  have hp := canonicalProduct_paths_of_local A R G hloc s hs
  have hf (i : Fin 4) := congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M i 0) hp
  simp only [forward_first_column] at hf
  have h3 : leftPath R s 3 = rightPath R s 3 := hc _ _ (hf 3)
  have h1 : leftPath R s 1 = rightPath R s 1 := by
    have e : A (leftPath R s 1) 1 0 * A (leftPath R s 3) 0 0 =
        A (rightPath R s 1) 1 0 * A (rightPath R s 3) 0 0 := hf 2
    rw [h3] at e
    exact hc _ _ (mul_right_cancel₀ (ha _) e)
  have h0 : leftPath R s 0 = rightPath R s 0 := by
    have e : A (leftPath R s 0) 1 0 * A (leftPath R s 1) 0 0 * A (leftPath R s 3) 0 0 =
        A (rightPath R s 0) 1 0 * A (rightPath R s 1) 0 0 * A (rightPath R s 3) 0 0 := hf 1
    rw [h1, h3] at e
    exact hc _ _ (mul_right_cancel₀ (ha _) (mul_right_cancel₀ (ha _) e))
  have he := face_product_eq_of_star (factor A) (disjointCommute A) _ _
    (congrArg (factor A 0) h0) (congrArg (factor A 1) h1) (congrArg (factor A 3) h3)
    (factor_isUnit_of_det A _ _ (hdet 0)) (factor_isUnit_of_det A _ _ (hdet 1))
    (factor_isUnit_of_det A _ _ (hdet 3)) hp
  let q := readTriple (step₁₃₄ R (step₁₂₄ R (step₁₂₃ R s))) 2 4 5
  have hGq : G q := (hs 3).1
  have hq : readTriple (leftPath R s) 2 4 5 = R q := by
    simp [q, leftPath, step₂₃₄, onTriple, readTriple]
  have hl : LocalUniqueness.LocalRelation (factor A) 2 4 5 q
      (readTriple (rightPath R s) 2 4 5) := by
    simpa only [LocalUniqueness.LocalRelation, LocalRefactorization, ← hq,
      readTriple, mul_assoc, he] using (refactorizes_of_local A R G hloc).face234 q hGq
  have ht := ((hG q hGq _).mp ((localRelation_iff A 3 q _).mp hl)).trans hq.symm
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact (congrArg (fun q : Triple X ↦ q.1) ht).symm
  · exact h3
  · exact (congrArg (fun q : Triple X ↦ q.2.1) ht).symm
  · exact (congrArg (fun q : Triple X ↦ q.2.2) ht).symm

end IntegrableSystems.Simplex.TGL2BirCurveGeneric
