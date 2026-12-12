module

public import IntegrableSystems.Simplex.TrackT.ABCorePathChart

/-!
# The actual selected A/B common core satisfies the tetrahedron equation

The eight original local block charts imply both the local refactorization
identities and membership of the endpoints in the same injectivity chart.
The middle block determinant and arbitrary first entries may vanish.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.ABPlaneRefactorization

open NormalizedSixBlockFactorization

variable {K : Type*} [Field K]

/-- The literal common A/B core satisfies the tetrahedron equation on its exact
eight-call domain, without scalar or additional genericity hypotheses. -/
theorem core_tetrahedron (s : RefactorizationPrinciple.State (Block K))
    (h : RefactorizationPrinciple.PathsDomain core CoreRegular s) :
    RefactorizationPrinciple.leftPath core s = RefactorizationPrinciple.rightPath core s := by
  obtain ⟨hl, hr⟩ := core_paths_factorChart s h
  exact canonical_injOn (fun i ↦ det (s i)) hl hr (core_canonical_products s h)

end IntegrableSystems.Simplex.TrackT.ABPlaneRefactorization
