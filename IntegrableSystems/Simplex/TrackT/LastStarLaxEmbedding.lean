module

public import IntegrableSystems.Simplex.TrackT.InvertibleLaxEmbedding

/-!
# Recovery of the vertex star at the end of the Lax product

Recovering the last three factors allows right cancellation. The original
local uniqueness then recovers the opposite face from the right path's last step.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.InvertibleLaxEmbedding

open Matrix GroupTetrahedronMaps RefactorizationPrinciple LaxEmbeddingBridge
open LaxOutputSeparation

/-- The last three factors form a suffix of the canonical word. Recovering
this vertex star leaves the opposite face by right cancellation. -/
theorem face_product_eq_of_last_star {X M : Type*} [Monoid M]
    (L : Fin 6 → X → M) (s t : State X)
    (h3 : L 3 (s 3) = L 3 (t 3)) (h4 : L 4 (s 4) = L 4 (t 4))
    (h5 : L 5 (s 5) = L 5 (t 5))
    (hu3 : IsUnit (L 3 (t 3))) (hu4 : IsUnit (L 4 (t 4)))
    (hu5 : IsUnit (L 5 (t 5)))
    (hp : canonicalProduct L s = canonicalProduct L t) :
    L 0 (s 0) * (L 1 (s 1) * L 2 (s 2)) =
      L 0 (t 0) * (L 1 (t 1) * L 2 (t 2)) := by
  apply (hu3.mul (hu4.mul hu5)).mul_right_cancel
  simpa only [canonicalProduct, word, h3, h4, h5, mul_assoc] using hp

/-- Recovering the matrices incident to the last vertex also suffices for TE.
The last step of the right path supplies the remaining face output. -/
theorem tetrahedron_of_matrix_last_star_recovery {F X : Type*} [Field F]
    (A : X → Matrix (Fin 2) (Fin 2) F) (R : Triple X → Triple X)
    (hdet : ∀ x, (A x).det ≠ 0)
    (h : ∀ q q', LocalEquation A q q' ↔ q' = R q)
    (hr : ∀ s t : State X,
      canonicalProduct (factor A) s = canonicalProduct (factor A) t →
        A (s 3) = A (t 3) ∧ A (s 4) = A (t 4) ∧ A (s 5) = A (t 5)) :
    IsTetrahedronMap R := by
  intro s
  have hp := canonicalProduct_paths_of_local A R (fun _ ↦ True)
    (fun q _ ↦ (h q (R q)).mpr rfl) s (fun _ ↦ ⟨trivial, trivial⟩)
  obtain ⟨hm3, hm4, hm5⟩ := hr _ _ hp
  obtain ⟨h3, h4, h5⟩ :
      leftPath R s 3 = rightPath R s 3 ∧ leftPath R s 4 = rightPath R s 4 ∧
        leftPath R s 5 = rightPath R s 5 :=
    ⟨eq_of_output_of_matrix_eq A R h _ _ (outputLabel_leftPath R s 3) hm3,
      eq_of_output_of_matrix_eq A R h _ _ (outputLabel_leftPath R s 4) hm4,
      eq_of_output_of_matrix_eq A R h _ _ (outputLabel_leftPath R s 5) hm5⟩
  have he := face_product_eq_of_last_star (factor A) _ _
    (congrArg (factor A 3) h3) (congrArg (factor A 4) h4) (congrArg (factor A 5) h5)
    (factor_isUnit_of_det A _ _ (hdet _)) (factor_isUnit_of_det A _ _ (hdet _))
    (factor_isUnit_of_det A _ _ (hdet _)) hp
  let q := readTriple (step₁₂₄ R (step₁₃₄ R (step₂₃₄ R s))) 0 1 2
  have hq : readTriple (rightPath R s) 0 1 2 = R q := by
    simp [q, rightPath, step₁₂₃, onTriple, readTriple]
  have hl : LocalUniqueness.LocalRelation (factor A) 0 1 2 q
      (readTriple (leftPath R s) 0 1 2) := by
    simpa only [LocalUniqueness.LocalRelation, LocalRefactorization, ← hq,
      readTriple, mul_assoc, ← he] using
      (uniqueLocalSolution_of_local_iff A R h).refactorizes.face123 q trivial
  have ht := ((uniqueLocalSolution_of_local_iff A R h).unique123 q _ hl).trans hq.symm
  funext i
  fin_cases i
  · simpa [readTriple] using congrArg (fun q : Triple X ↦ q.1) ht
  · exact congrArg (fun q : Triple X ↦ q.2.1) ht
  · exact congrArg (fun q : Triple X ↦ q.2.2) ht
  · exact h3
  · exact h4
  · exact h5

end IntegrableSystems.Simplex.TrackT.InvertibleLaxEmbedding
