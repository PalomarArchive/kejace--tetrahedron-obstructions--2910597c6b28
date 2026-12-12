module

public import IntegrableSystems.Simplex.FourSimplexFaces
public import IntegrableSystems.Simplex.FourSimplexRefactorization
public import IntegrableSystems.Simplex.FourSimplexHirota
public import IntegrableSystems.Geometry.Problem

/-!
# Parameterized completion families for three-face fields

This connects the actual forty-face construction to the common completion API.
Its ten prescribed sites are the mixed three-faces. The equations retain every
local domain condition. Parameter specialization therefore reuses the same
incidence and admissibility data, rather than introducing new field records.

The refactorization corollary supplies a conditional construction of this face
problem. It does not assert a concrete ten-factor model or single-field local
solvability.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.FourSimplex.Faces

variable {P X : Type*}

/-- A family of forty-face completion problems, with the ten actual mixed faces
embedded as prescribed sites and all local domains retained in the equation. -/
def completionProblem (F : P → MapFamily X) (D : P → Fin 5 → Quadruple X → Prop) :
    CompletionProblem Site (Fin 10) P X where
  input := ⟨fun e ↦ (e, false, true), fun _ _ h ↦ congrArg Prod.fst h⟩
  equation p f := Relations (F p) f ∧ Domains (D p) f
  admissible p x := FamilyPathsRegular (F p) (D p) x

/-- The shared API expresses exactly the actual regular face completion. -/
theorem completionProblem_solves_iff (F : P → MapFamily X)
    (D : P → Fin 5 → Quadruple X → Prop) (p : P) (x : State X) (f : Field X) :
    (completionProblem F D).Solves p x f ↔ RegularCompletion (F p) (D p) x f := by
  change (_ ∧ (_ ∧ _)) ↔ ((_ ∧ _) ∧ _)
  exact and_assoc.symm

/-- Exact unique completion, including the full local-domain predicate. -/
theorem completionProblem_unique_iff (F : P → MapFamily X)
    (D : P → Fin 5 → Quadruple X → Prop) (p : P) (x : State X) :
    (completionProblem F D).HasUniqueCompletion p x ↔
      FamilyPathsRegular (F p) (D p) x ∧ familyLeftPath (F p) x = familyRightPath (F p) x := by
  have h : (completionProblem F D).HasUniqueCompletion p x ↔
      ∃! f, RegularCompletion (F p) (D p) x f :=
    (Equiv.refl _).existsUnique_congr (completionProblem_solves_iff F D p x)
  exact h.trans (regular_completion_unique_iff (F p) (D p) x)

/-- Consistency of the parameterized face problem is precisely the functional
identity on its actual path domain, for every parameter value. -/
theorem completionProblem_consistent_iff (F : P → MapFamily X)
    (D : P → Fin 5 → Quadruple X → Prop) :
    (completionProblem F D).Consistent ↔
      ∀ p x, FamilyPathsRegular (F p) (D p) x →
        familyLeftPath (F p) x = familyRightPath (F p) x := by
  constructor
  · intro h p x hx
    exact ((completionProblem_unique_iff F D p x).mp (h p x hx)).2
  · intro h p x hx
    exact (completionProblem_unique_iff F D p x).mpr ⟨hx, h p x hx⟩

/-- The algebraic refactorization principle now yields an actual unique coloring
of all forty three-faces from the ten prescribed ones, on the stated chart. -/
theorem regular_completion_of_refactorization {M : Type*} [Monoid M]
    (L : Fin 10 → X → M) (R : Quadruple X → Quadruple X) (domain : Quadruple X → Prop)
    (hc : Refactorization.DisjointCommute L) (hf : Refactorization.Refactorizes L R domain)
    (U : Set (State X)) (hU : Set.InjOn (Refactorization.canonicalProduct L) U)
    (x : State X) (hx : PathsRegular R domain x)
    (hleft : leftPath R x ∈ U) (hright : rightPath R x ∈ U) :
    ∃! f, RegularCompletion (fun _ ↦ R) (fun _ ↦ domain) x f :=
  (regular_completion_unique_iff _ _ x).mpr
    ⟨hx, Refactorization.fourSimplex_of_refactorization hc hf U hU x hx hleft hright⟩

/-- A parameterized factor model with proved endpoint uniqueness supplies a family
of consistent face problems. No single-field local solvability is inferred. -/
theorem completionProblem_consistent_of_refactorization {M : Type*} [Monoid M]
    (L : P → Fin 10 → X → M) (R : P → Quadruple X → Quadruple X)
    (domain : P → Quadruple X → Prop) (U : P → Set (State X))
    (hc : ∀ p, Refactorization.DisjointCommute (L p))
    (hf : ∀ p, Refactorization.Refactorizes (L p) (R p) (domain p))
    (hU : ∀ p, Set.InjOn (Refactorization.canonicalProduct (L p)) (U p))
    (hreach : ∀ p x, PathsRegular (R p) (domain p) x →
      leftPath (R p) x ∈ U p ∧ rightPath (R p) x ∈ U p) :
    (completionProblem (fun p _ ↦ R p) (fun p _ ↦ domain p)).Consistent := by
  apply (completionProblem_consistent_iff _ _).mpr
  intro p x hx
  exact Refactorization.fourSimplex_of_refactorization (hc p) (hf p) (U p) (hU p) x hx
    (hreach p x hx).1 (hreach p x hx).2

end IntegrableSystems.Simplex.FourSimplex.Faces

namespace IntegrableSystems.Simplex.FourSimplex.Hirota

variable {K : Type*} [Field K]

/-- The published map as one instance of the shared geometric completion family. -/
def faceCompletionProblem (K : Type*) [Field K] :
    CompletionProblem Faces.Site (Fin 10) Unit (K × K) :=
  Faces.completionProblem (fun _ _ ↦ map) (fun _ _ ↦ Domain)

/-- The generic API retains exactly the previously verified denominator chart. -/
theorem faceCompletionProblem_admissible_iff (x : State (K × K)) :
    (faceCompletionProblem K).admissible () x ↔ Regular x :=
  (regular_iff_pathsRegular x).symm

/-- The shared completion problem has a unique regular forty-face solution for
every admissible input, by the actual published functional identity. -/
theorem faceCompletionProblem_consistent : (faceCompletionProblem K).Consistent := by
  apply (Faces.completionProblem_consistent_iff _ _).mpr
  intro _ x hx
  exact fourSimplex_of_pathsRegular x hx

/-- The concrete rational instance has a verified admissible ten-face input. -/
theorem faceCompletionProblem_nonempty :
    ∃ x, (faceCompletionProblem ℚ).admissible () x :=
  ⟨fun _ ↦ (1, 1), (faceCompletionProblem_admissible_iff _).mpr regular_one⟩

end IntegrableSystems.Simplex.FourSimplex.Hirota
