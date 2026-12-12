module

public import IntegrableSystems.Simplex.FourSimplexFaces
public import IntegrableSystems.Simplex.FourSimplexHirota

/-!
# The published Hirota map on three-faces of a five-cube

Konstantinou-Rizos, arXiv:2303.13333v2, Proposition 4.1, equation (16), supplies
the quadruple map already verified in `FourSimplexHirota`. Here its local graph
is placed on all ten four-facets of an actual five-cube. Ten prescribed mixed
three-faces, each carrying a pair of field elements, determine all forty
three-face values exactly on the verified `Regular` domain. Every denominator
condition is tested at the actual local input. A single global reflection gives
the uniform alternating facet orientation proved in `FourSimplexFaces`.

This proves the specified block initial-value problem, not scalar vertex BHCC,
arbitrary seven-to-one facet solvability, or a global lattice reconstruction.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.FourSimplex.Hirota

variable {K : Type*} [Field K]

/-- Exact admissibility: a regular forty-face completion exists uniquely precisely
on the domain of all ten local map evaluations, expressed by `Regular`. -/
theorem face_completion_unique_iff (x : State (K × K)) :
    (∃! f : Faces.Field (K × K),
      Faces.RegularCompletion (fun _ ↦ map) (fun _ ↦ Domain) x f) ↔ Regular x := by
  rw [Faces.regular_completion_unique_iff, familyPathsRegular_const,
    familyLeftPath_const, familyRightPath_const]
  constructor
  · exact fun h ↦ regular_of_pathsRegular x h.1
  · intro h
    exact ⟨pathsRegular_of_regular x h, fourSimplex x h⟩

/-- The thirty missing face values are given by the explicit trace-based construction. -/
theorem face_candidate_regular (x : State (K × K)) (hx : Regular x) :
    Faces.RegularCompletion (fun _ ↦ map) (fun _ ↦ Domain) x
      (Faces.candidate (fun _ ↦ map) x) := by
  have he : familyLeftPath (fun _ ↦ map) x = familyRightPath (fun _ ↦ map) x :=
    fourSimplex x hx
  have hm := Faces.candidate_matches (fun _ ↦ map) x
  have hr := Faces.relations_of_slices (fun _ ↦ map) x _
    (Faces.candidate_slices (fun _ ↦ map) x he)
  exact ⟨⟨hm, hr⟩, (Faces.domains_iff_pathsRegular _ _ x _ hm hr).mpr
    (pathsRegular_of_regular x hx)⟩

/-- The outgoing geometric boundary is the previously verified common rational endpoint. -/
theorem face_completion_final (x : State (K × K)) (f : Faces.Field (K × K))
    (hf : Faces.RegularCompletion (fun _ ↦ map) (fun _ ↦ Domain) x f) :
    Faces.finalBoundary f = common x := by
  have hp := (Faces.domains_iff_pathsRegular _ _ x f hf.1.1 hf.1.2).mp hf.2
  have hx := regular_of_pathsRegular x hp
  have h := Faces.slices_eq_trace (fun _ ↦ map) x f hf.1.1 hf.1.2 false 5
  simpa only [Faces.slice_last, Faces.trace_false_last, familyLeftPath_const,
    leftPath_eq_common x hx] using h

/-- Nonvacuous rational cell data: all ten prescribed pairs equal `(1,1)`. -/
theorem rational_face_completion :
    ∃! f : Faces.Field (ℚ × ℚ), Faces.RegularCompletion (fun _ ↦ map) (fun _ ↦ Domain)
      (fun _ : Fin 10 ↦ (1, 1)) f :=
  (face_completion_unique_iff _).mpr regular_one

/-- Even for this reversible published map, arbitrary other seven local face values
need not admit a completion when a single output is omitted. -/
theorem face_local_not_singleSite_solvable :
    ∃ a : Configuration (SingleSite.InputSite ((1, true) : Faces.LocalSite)) (K × K),
      ∀ y, ¬ Faces.LocalGraph map (SingleSite.fill a y) :=
  Faces.localGraph_not_singleSite_solvable map

end IntegrableSystems.Simplex.FourSimplex.Hirota
