module

public import IntegrableSystems.Simplex.TrackT.InvertibleLax
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Invertible plane embeddings and recovery of one remaining face

The prescribed embeddings preserve multiplication and units. Invertibility
allows cancellation of three recovered factors; local uniqueness then recovers
the remaining face. This separates the matrix-recovery problem from a stronger
assumption of injectivity of the entire six-factor product.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.InvertibleLaxEmbedding

open Matrix GroupTetrahedronMaps RefactorizationPrinciple LaxEmbeddingBridge
open LaxOutputSeparation

variable {K : Type*} [Ring K]

/-- Each of the six prescribed plane embeddings is a monoid homomorphism. -/
def embedding (i : Fin 6) : Matrix (Fin 2) (Fin 2) K →* Matrix (Fin 4) (Fin 4) K where
  toFun M := factor (fun _ : Unit ↦ M) i ()
  map_one' := by
    fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [factor, planeFactor]
  map_mul' := by
    intro A B
    fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [factor, planeFactor, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The homomorphism uses exactly the original plane-factor convention. -/
theorem embedding_factor {X : Type*} (A : X → Matrix (Fin 2) (Fin 2) K)
    (i : Fin 6) (x : X) : embedding i (A x) = factor A i x := by
  fin_cases i <;> rfl

/-- Invertibility of a block implies invertibility of its prescribed plane factor. -/
theorem factor_isUnit {X : Type*} (A : X → Matrix (Fin 2) (Fin 2) K)
    (i : Fin 6) (x : X) (h : IsUnit (A x)) : IsUnit (factor A i x) :=
  embedding_factor A i x ▸ IsUnit.map (embedding i) h

/-- Nonzero determinant is sufficient; no entry-wise nonvanishing is needed. -/
theorem factor_isUnit_of_det {F X : Type*} [Field F]
    (A : X → Matrix (Fin 2) (Fin 2) F) (i : Fin 6) (x : X)
    (h : (A x).det ≠ 0) : IsUnit (factor A i x) :=
  factor_isUnit A i x ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))

/-- Recovering the three factors incident to the first vertex leaves an equality
of products on the opposite face. Only those three factors need to be units. -/
theorem face_product_eq_of_star {X M : Type*} [Monoid M]
    (L : Fin 6 → X → M) (hc : DisjointCommute L) (s t : State X)
    (h0 : L 0 (s 0) = L 0 (t 0)) (h1 : L 1 (s 1) = L 1 (t 1))
    (h3 : L 3 (s 3) = L 3 (t 3))
    (hu0 : IsUnit (L 0 (t 0))) (hu1 : IsUnit (L 1 (t 1)))
    (hu3 : IsUnit (L 3 (t 3)))
    (hp : canonicalProduct L s = canonicalProduct L t) :
    L 2 (s 2) * (L 4 (s 4) * L 5 (s 5)) =
      L 2 (t 2) * (L 4 (t 4) * L 5 (t 5)) := by
  apply hu3.mul_left_cancel
  apply hu1.mul_left_cancel
  apply hu0.mul_left_cancel
  simpa only [canonicalProduct, word, h0, h1, h3,
    (hc.plane23_14 (s 2) (t 3)).left_comm, (hc.plane23_14 (t 2) (t 3)).left_comm] using hp

/-- Equality of the three vertex labels, equality of the canonical products, and
one actual local output determine the entire state. -/
theorem state_eq_of_star_of_output {X M : Type*} [Monoid M]
    (L : Fin 6 → X → M) (R : Triple X → Triple X)
    (hc : DisjointCommute L) (hu : LocalUniqueness.UniqueLocalSolution L R)
    (hunit : ∀ i x, IsUnit (L i x)) (s t : State X)
    (h0 : s 0 = t 0) (h1 : s 1 = t 1) (h3 : s 3 = t 3)
    (hp : canonicalProduct L s = canonicalProduct L t)
    (q : Triple X) (hq : readTriple s 2 4 5 = R q) : s = t := by
  have he := face_product_eq_of_star L hc s t (congrArg (L 0) h0)
    (congrArg (L 1) h1) (congrArg (L 3) h3) (hunit 0 _) (hunit 1 _) (hunit 3 _) hp
  have hl : LocalUniqueness.LocalRelation L 2 4 5 q (readTriple t 2 4 5) := by
    simpa only [LocalUniqueness.LocalRelation, LocalRefactorization, ← hq, readTriple,
      mul_assoc, he] using hu.refactorizes.face234 q trivial
  have ht := (hu.unique234 q _ hl).trans hq.symm
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact (congrArg Prod.fst ht).symm
  · exact h3
  · exact (congrArg (fun q : Triple X ↦ q.2.1) ht).symm
  · exact (congrArg (fun q : Triple X ↦ q.2.2) ht).symm

/-- For invertible blocks, recovery of the three matrix labels incident to the
first vertex suffices. The original local iff supplies the remaining face and
separates actual output labels; global label injectivity is not assumed. -/
theorem tetrahedron_of_matrix_star_recovery {F X : Type*} [Field F]
    (A : X → Matrix (Fin 2) (Fin 2) F) (R : Triple X → Triple X)
    (hdet : ∀ x, (A x).det ≠ 0)
    (h : ∀ q q', LocalEquation A q q' ↔ q' = R q)
    (hr : ∀ s t : State X,
      canonicalProduct (factor A) s = canonicalProduct (factor A) t →
        A (s 0) = A (t 0) ∧ A (s 1) = A (t 1) ∧ A (s 3) = A (t 3)) :
    IsTetrahedronMap R := by
  intro s
  have hp := canonicalProduct_paths_of_local A R (fun _ ↦ True)
    (fun q _ ↦ (h q (R q)).mpr rfl) s (fun _ ↦ ⟨trivial, trivial⟩)
  obtain ⟨h0, h1, h3⟩ := hr _ _ hp
  apply state_eq_of_star_of_output (factor A) R (disjointCommute A)
    (uniqueLocalSolution_of_local_iff A R h)
    (fun i x ↦ factor_isUnit_of_det A i x (hdet x)) _ _
    (eq_of_output_of_matrix_eq A R h _ _ (outputLabel_leftPath R s 0) h0)
    (eq_of_output_of_matrix_eq A R h _ _ (outputLabel_leftPath R s 1) h1)
    (eq_of_output_of_matrix_eq A R h _ _ (outputLabel_leftPath R s 3) h3) hp
    (readTriple (step₁₃₄ R (step₁₂₄ R (step₁₂₃ R s))) 2 4 5)
  simp [leftPath, step₂₃₄, onTriple, readTriple]

end IntegrableSystems.Simplex.TrackT.InvertibleLaxEmbedding
