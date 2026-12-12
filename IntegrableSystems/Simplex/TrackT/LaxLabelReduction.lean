module

public import IntegrableSystems.Simplex.TrackT.LaxOutputSeparation

/-!+# Removing repeated labels from a shared matrix family

The literal all-input/all-output local iff descends to the image of the single
matrix family, and tetrahedron consistency on that image recovers the original
labels. No cancellation, invertibility, finiteness or surjectivity is assumed.
This preserves the prescribed plane embeddings, unlike a passage to arbitrary
six group-valued factors.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.LaxLabelReduction

open GroupTetrahedronMaps RefactorizationPrinciple LaxEmbeddingBridge LaxOutputSeparation

variable {K X : Type*}

/-- The carrier of distinct matrices in the original family. -/
abbrev Labels (A : X → Matrix (Fin 2) (Fin 2) K) := Set.range A

/-- Project an original carrier point to its matrix. -/
def project (A : X → Matrix (Fin 2) (Fin 2) K) (x : X) : Labels A := ⟨A x, x, rfl⟩

/-- Choose a representative of each actual matrix label. -/
def representative (A : X → Matrix (Fin 2) (Fin 2) K) (x : Labels A) : X :=
  x.property.choose

/-- The representative has exactly the original matrix value. -/
theorem representative_value (A : X → Matrix (Fin 2) (Fin 2) K) (x : Labels A) :
    A (representative A x) = x.val := x.property.choose_spec

@[simp] theorem project_representative (A : X → Matrix (Fin 2) (Fin 2) K)
    (x : Labels A) : project A (representative A x) = x :=
  Subtype.ext (representative_value A x)

/-- Apply a carrier map to all three local coordinates. -/
def mapTriple {Y Z : Type*} (f : Y → Z) (q : Triple Y) : Triple Z :=
  (f q.1, f q.2.1, f q.2.2)

/-- The local update on distinct matrix labels. -/
def reducedMap (A : X → Matrix (Fin 2) (Fin 2) K) (R : Triple X → Triple X)
    (q : Triple (Labels A)) : Triple (Labels A) :=
  mapTriple (project A) (R (mapTriple (representative A) q))

variable [Ring K] (A : X → Matrix (Fin 2) (Fin 2) K) (R : Triple X → Triple X)
variable (h : ∀ q q', LocalEquation A q q' ↔ q' = R q)

include h

/-- Choosing representatives of input matrices leaves the original output unchanged. -/
theorem map_representative_project (q : Triple X) :
    R (mapTriple (representative A) (mapTriple (project A) q)) = R q := by
  apply ((h q _).mp ?_)
  simpa only [LocalEquation, mapTriple, representative_value, project] using
    (h (mapTriple (representative A) (mapTriple (project A) q)) _).mpr rfl

/-- Each actual output is the representative of its own matrix label. -/
theorem representative_project_map (q : Triple X) :
    mapTriple (representative A) (mapTriple (project A) (R q)) = R q :=
  Prod.ext
    (eq_of_output_of_matrix_eq A R h _ _ ⟨q, Or.inl rfl⟩
      (representative_value A (project A (R q).1)).symm).symm
    (Prod.ext
      (eq_of_output_of_matrix_eq A R h _ _ ⟨q, Or.inr (Or.inl rfl)⟩
        (representative_value A (project A (R q).2.1)).symm).symm
      (eq_of_output_of_matrix_eq A R h _ _ ⟨q, Or.inr (Or.inr rfl)⟩
        (representative_value A (project A (R q).2.2)).symm).symm)

/-- The single inclusion family on the image has the original global local iff. -/
theorem reduced_local_iff (q q' : Triple (Labels A)) :
    LocalEquation Subtype.val q q' ↔ q' = reducedMap A R q := by
  have he : LocalEquation Subtype.val q q' ↔
      LocalEquation A (mapTriple (representative A) q)
        (mapTriple (representative A) q') := by
    simp only [LocalEquation, mapTriple, representative_value]
  rw [he, h]
  exact ⟨fun e ↦ by
    simpa only [mapTriple, project_representative, reducedMap] using
      congrArg (mapTriple (project A)) e,
    fun e ↦ (congrArg (mapTriple (representative A)) e).trans
      (representative_project_map A R h (mapTriple (representative A) q))⟩

/-- Projection commutes with the local update. -/
theorem project_map (q : Triple X) :
    mapTriple (project A) (R q) = reducedMap A R (mapTriple (project A) q) := by
  simp only [reducedMap, map_representative_project A R h]

private theorem project_onTriple (s : State X) (i j k : Fin 6) :
    project A ∘ onTriple R i j k s =
      onTriple (reducedMap A R) i j k (project A ∘ s) := by
  have he := project_map A R h (readTriple s i j k)
  simp only [Prod.ext_iff, mapTriple, readTriple] at he
  simp only [onTriple, Function.comp_update, readTriple, Function.comp_apply,
    he.1, he.2.1, he.2.2]

/-- Projection intertwines both actual tetrahedron paths. -/
theorem project_paths (s : State X) :
    project A ∘ leftPath R s = leftPath (reducedMap A R) (project A ∘ s) ∧
      project A ∘ rightPath R s = rightPath (reducedMap A R) (project A ∘ s) := by
  constructor <;> simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
    project_onTriple A R h]

/-- Tetrahedron consistency on distinct matrices is equivalent to the original claim.
Actual-output separation recovers labels even when the original family is not injective. -/
theorem reduced_isTetrahedronMap_iff :
    IsTetrahedronMap (reducedMap A R) ↔ IsTetrahedronMap R := by
  constructor
  · exact fun ht s ↦ funext fun i ↦
      eq_of_output_of_matrix_eq A R h _ _ (outputLabel_leftPath R s i)
        (congrArg (fun f ↦ (f i).val)
          ((project_paths A R h s).1.trans ((ht _).trans (project_paths A R h s).2.symm)))
  · intro ht s
    simpa only [Function.comp_def, project_representative] using
      (project_paths A R h (representative A ∘ s)).1.symm.trans
        ((congrArg (fun t ↦ project A ∘ t) (ht _)).trans
          (project_paths A R h (representative A ∘ s)).2)

end IntegrableSystems.Simplex.TrackT.LaxLabelReduction
