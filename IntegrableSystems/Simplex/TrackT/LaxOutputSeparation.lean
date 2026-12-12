module

public import IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
public import Mathlib.Tactic

/-!
# Original local uniqueness separates labels at actual outputs

No global injectivity of the matrix label is inferred. Every final path coordinate is an
actual local output, and equality of matrix labels suffices to separate such coordinates.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.LaxOutputSeparation

open GroupTetrahedronMaps RefactorizationPrinciple LaxEmbeddingBridge

variable {K X : Type*} [Ring K]

/-- The carrier labels which occur in at least one coordinate of an actual local output. -/
def OutputLabel (R : Triple X → Triple X) (x : X) : Prop :=
  ∃ q, x = (R q).1 ∨ x = (R q).2.1 ∨ x = (R q).2.2

/-- Original local uniqueness separates an actual output from every carrier point with
the same matrix label. Surjectivity of the local map is not required. -/
theorem eq_of_output_of_matrix_eq (A : X → Matrix (Fin 2) (Fin 2) K)
    (R : Triple X → Triple X) (h : ∀ q q', LocalEquation A q q' ↔ q' = R q)
    (x y : X) (hx : OutputLabel R x) (he : A x = A y) : x = y := by
  obtain ⟨q, hx | hx | hx⟩ := hx
  · subst x
    have hl : LocalEquation A q (y, (R q).2.1, (R q).2.2) := by
      simpa only [LocalEquation, ← he] using (h q (R q)).mpr rfl
    exact (congrArg (fun t : Triple X ↦ t.1) ((h q _).mp hl)).symm
  · subst x
    have hl : LocalEquation A q ((R q).1, y, (R q).2.2) := by
      simpa only [LocalEquation, ← he] using (h q (R q)).mpr rfl
    exact (congrArg (fun t : Triple X ↦ t.2.1) ((h q _).mp hl)).symm
  · subst x
    have hl : LocalEquation A q ((R q).1, (R q).2.1, y) := by
      simpa only [LocalEquation, ← he] using (h q (R q)).mpr rfl
    exact (congrArg (fun t : Triple X ↦ t.2.2) ((h q _).mp hl)).symm

omit [Ring K] in
/-- All six coordinates of the final left path were written by an actual local call. -/
theorem outputLabel_leftPath (R : Triple X → Triple X) (s : State X) (i : Fin 6) :
    OutputLabel R (leftPath R s i) := by
  let s₁ := step₁₂₃ R s
  let s₂ := step₁₂₄ R s₁
  let s₃ := step₁₃₄ R s₂
  fin_cases i
  · refine ⟨readTriple s₁ 0 3 4, Or.inl ?_⟩
    simp [leftPath, step₂₃₄, step₁₃₄, step₁₂₄, onTriple, s₁]
  · refine ⟨readTriple s₂ 1 3 5, Or.inl ?_⟩
    simp [leftPath, step₂₃₄, step₁₃₄, onTriple, s₂, s₁]
  · refine ⟨readTriple s₃ 2 4 5, Or.inl ?_⟩
    simp [leftPath, step₂₃₄, onTriple, s₃, s₂, s₁]
  · refine ⟨readTriple s₂ 1 3 5, Or.inr (Or.inl ?_)⟩
    simp [leftPath, step₂₃₄, step₁₃₄, onTriple, s₂, s₁]
  · refine ⟨readTriple s₃ 2 4 5, Or.inr (Or.inl ?_)⟩
    simp [leftPath, step₂₃₄, onTriple, s₃, s₂, s₁]
  · refine ⟨readTriple s₃ 2 4 5, Or.inr (Or.inr ?_)⟩
    simp [leftPath, step₂₃₄, onTriple, s₃, s₂, s₁]

/-- Recovering matrix labels from the actual six-factor product suffices for the original
literal Lax implication. Carrier-label injectivity is unnecessary: the original uniqueness
hypothesis separates each actual endpoint coordinate after matrix-label recovery. -/
theorem tetrahedron_of_local_iff_of_matrix_recovery
    (A : X → Matrix (Fin 2) (Fin 2) K) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation A q q' ↔ q' = R q)
    (hr : ∀ s t : State X,
      canonicalProduct (factor A) s = canonicalProduct (factor A) t →
        ∀ i, A (s i) = A (t i)) : IsTetrahedronMap R := by
  intro s
  have hp := canonicalProduct_paths_of_local A R (fun _ ↦ True)
    (fun q _ ↦ (h q (R q)).mpr rfl) s (fun _ ↦ ⟨trivial, trivial⟩)
  funext i
  exact eq_of_output_of_matrix_eq A R h _ _ (outputLabel_leftPath R s i)
    (hr _ _ hp i)

end IntegrableSystems.Simplex.TrackT.LaxOutputSeparation
