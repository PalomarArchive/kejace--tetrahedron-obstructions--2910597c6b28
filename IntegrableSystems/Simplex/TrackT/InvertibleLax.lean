module

public import IntegrableSystems.Simplex.TrackT.LaxLabelReduction
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The shared invertible two-by-two formulation

This records the full strengthened target with every original local input and
candidate output retained. The only extra hypothesis is nonzero determinant of
each matrix. The target is equivalent to the inclusion-family problem on sets of
invertible matrices. The equivalence does not prove either formulation.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.InvertibleLax

open GroupTetrahedronMaps RefactorizationPrinciple LaxEmbeddingBridge LaxLabelReduction

/-- The literal shared-family claim with invertibility, without any other extra premise. -/
def Claim (K X : Type*) [Field K] : Prop :=
  ∀ (A : X → Matrix (Fin 2) (Fin 2) K) (R : Triple X → Triple X),
    (∀ x, (A x).det ≠ 0) →
    (∀ q q', LocalEquation A q q' ↔ q' = R q) → IsTetrahedronMap R

/-- The unresolved universal invertible shared-family obligation. -/
def Obligation : Prop := ∀ (K X : Type) [Field K], Claim K X

/-- The same target on subsets of matrices with the label map equal to inclusion. -/
def InclusionClaim (K : Type*) [Field K] : Prop :=
  ∀ S : Set (Matrix (Fin 2) (Fin 2) K), (∀ M ∈ S, M.det ≠ 0) →
    ∀ R : Triple S → Triple S,
      (∀ q q', LocalEquation Subtype.val q q' ↔ q' = R q) → IsTetrahedronMap R

/-- Solving the inclusion problem solves the original statement on every carrier,
including infinite carriers and families with repeated matrix labels. -/
theorem claim_of_inclusion {K : Type*} [Field K] (hi : InclusionClaim K) (X : Type*) :
    Claim K X := fun A R ha h ↦
  (reduced_isTetrahedronMap_iff A R h).mp
    (hi (Set.range A) (fun _ ⟨x, hx⟩ ↦ hx ▸ ha x)
      (reducedMap A R) (reduced_local_iff A R h))

/-- The exact universal target is equivalent to its inclusion-family formulation.
No extra injectivity, reversibility, chart, or six-factor recovery assumption is added. -/
theorem obligation_iff_inclusion : Obligation ↔ ∀ (K : Type) [Field K], InclusionClaim K := by
  constructor
  · exact fun h K _ S hS R hR ↦ h K S Subtype.val R (fun x ↦ hS x.val x.property) hR
  · exact fun hi K X _ ↦ claim_of_inclusion (hi K) X

end IntegrableSystems.Simplex.TrackT.InvertibleLax
