module

public import IntegrableSystems.Simplex.LocalUniqueness

/-!
# The literal Lax equation on all four coordinate faces

An arbitrary two-by-two matrix family is embedded on the six planes of four
coordinates. Its original three-by-three local equation is equivalent to each
actual face relation, and disjoint plane factors commute. Thus the abstract
refactorization principle applies with its original orientation and explicit
six-product injectivity hypothesis. No injectivity is inferred from local uniqueness.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge

open Matrix RefactorizationPrinciple GroupTetrahedronMaps LocalUniqueness

variable {K X : Type*} [Ring K]

/-- Put a two-by-two block on an ordered pair of coordinate lines, with identity
on the other two lines. Every use below has distinct plane indices. -/
def planeFactor (p q : Fin 4) (M : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 4) (Fin 4) K :=
  fun i j ↦ if i = p then
      if j = p then M 0 0 else if j = q then M 0 1 else 0
    else if i = q then
      if j = p then M 1 0 else if j = q then M 1 1 else 0
    else if i = j then 1 else 0

/-- The six actual plane factors in order `(01,02,12,03,13,23)`. -/
def factor (A : X → Matrix (Fin 2) (Fin 2) K) :
    Fin 6 → X → Matrix (Fin 4) (Fin 4) K :=
  ![fun x ↦ planeFactor 0 1 (A x), fun x ↦ planeFactor 0 2 (A x),
    fun x ↦ planeFactor 1 2 (A x), fun x ↦ planeFactor 0 3 (A x),
    fun x ↦ planeFactor 1 3 (A x), fun x ↦ planeFactor 2 3 (A x)]

/-- The literal three-by-three equation in `FolkloreClaimLax`, with output factors
in increasing order on the left and input factors in decreasing order on the right. -/
def LocalEquation (A : X → Matrix (Fin 2) (Fin 2) K) (q q' : Triple X) : Prop :=
  emb12 (A q'.1) * emb13 (A q'.2.1) * emb23 (A q'.2.2) =
    emb23 (A q.2.2) * emb13 (A q.2.1) * emb12 (A q.1)

/-- The four triples of plane indices of actual coordinate faces. -/
def facePlanes : Fin 4 → Triple (Fin 6) :=
  ![(0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5)]

/-- Disjoint coordinate-plane factors commute for arbitrary matrix entries, including
over noncommutative coefficient rings. -/
theorem disjointCommute (A : X → Matrix (Fin 2) (Fin 2) K) :
    DisjointCommute (factor A) := by
  constructor <;> intro x y
  all_goals change _ * _ = _ * _
  all_goals ext i j
  all_goals fin_cases i <;> fin_cases j
  all_goals simp [factor, planeFactor, Matrix.mul_apply, Fin.sum_univ_succ]

set_option maxHeartbeats 1000000 in
/-- Every actual four-dimensional coordinate face carries exactly the original local
equation. The equality is reversed only to match `LocalRelation`'s input-first notation. -/
theorem localRelation_iff (A : X → Matrix (Fin 2) (Fin 2) K)
    (f : Fin 4) (q q' : Triple X) :
    LocalRelation (factor A) (facePlanes f).1 (facePlanes f).2.1
      (facePlanes f).2.2 q q' ↔ LocalEquation A q q' := by
  simp only [LocalRelation, LocalEquation]
  rw [eq_comm]
  fin_cases f <;>
    simp only [← Matrix.ext_iff, Fin.forall_fin_succ] <;>
    simp [facePlanes, factor, planeFactor, emb12, emb13, emb23,
      Matrix.mul_apply, Fin.sum_univ_succ]

/-- Local solutions of the literal equation refactorize all four coordinate faces
on exactly their given domain. No local uniqueness is required for this implication. -/
theorem refactorizes_of_local (A : X → Matrix (Fin 2) (Fin 2) K)
    (R : Triple X → Triple X) (D : Triple X → Prop)
    (h : ∀ q, D q → LocalEquation A q (R q)) : Refactorizes (factor A) R D :=
  ⟨fun q hq ↦ (localRelation_iff A 0 q (R q)).mpr (h q hq),
    fun q hq ↦ (localRelation_iff A 1 q (R q)).mpr (h q hq),
    fun q hq ↦ (localRelation_iff A 2 q (R q)).mpr (h q hq),
    fun q hq ↦ (localRelation_iff A 3 q (R q)).mpr (h q hq)⟩

/-- Original everywhere local existence and uniqueness give the abstract four-face
unique-solution structure for these actual matrix factors. -/
theorem uniqueLocalSolution_of_local_iff (A : X → Matrix (Fin 2) (Fin 2) K)
    (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation A q q' ↔ q' = R q) :
    UniqueLocalSolution (factor A) R where
  refactorizes := refactorizes_of_local A R (fun _ ↦ True)
    (fun q _ ↦ (h q (R q)).mpr rfl)
  unique123 := fun q q' hq ↦ (h q q').mp ((localRelation_iff A 0 q q').mp hq)
  unique124 := fun q q' hq ↦ (h q q').mp ((localRelation_iff A 1 q q').mp hq)
  unique134 := fun q q' hq ↦ (h q q').mp ((localRelation_iff A 2 q q').mp hq)
  unique234 := fun q q' hq ↦ (h q q').mp ((localRelation_iff A 3 q q').mp hq)

/-- The two actual four-step paths have equal canonical matrix products whenever
all eight original local equations hold along those paths. -/
theorem canonicalProduct_paths_of_local (A : X → Matrix (Fin 2) (Fin 2) K)
    (R : Triple X → Triple X) (D : Triple X → Prop)
    (h : ∀ q, D q → LocalEquation A q (R q)) (x : State X) (hx : PathsDomain R D x) :
    canonicalProduct (factor A) (leftPath R x) =
      canonicalProduct (factor A) (rightPath R x) :=
  canonicalProduct_paths (disjointCommute A) (refactorizes_of_local A R D h) x hx

/-- A reachable-endpoint factorization chart suffices for the literal local Lax equation.
The eight local-domain checks and both endpoint memberships remain explicit. -/
theorem tetrahedron_of_local_of_injOn (A : X → Matrix (Fin 2) (Fin 2) K)
    (R : Triple X → Triple X) (D : Triple X → Prop)
    (h : ∀ q, D q → LocalEquation A q (R q))
    (U : Set (State X)) (hinj : Set.InjOn (canonicalProduct (factor A)) U)
    (x : State X) (hx : PathsDomain R D x)
    (hl : leftPath R x ∈ U) (hr : rightPath R x ∈ U) :
    leftPath R x = rightPath R x :=
  tetrahedron_of_refactorization (disjointCommute A) (refactorizes_of_local A R D h)
    U hinj x hx hl hr

/-- The literal hypothesis of `FolkloreClaimLax` implies the tetrahedron equation
when injectivity of this family's canonical six-factor product is proved separately. -/
theorem tetrahedron_of_local_iff_of_injective
    (A : X → Matrix (Fin 2) (Fin 2) K) (R : Triple X → Triple X)
    (h : ∀ q q' : Triple X,
      emb12 (A q'.1) * emb13 (A q'.2.1) * emb23 (A q'.2.2) =
        emb23 (A q.2.2) * emb13 (A q.2.1) * emb12 (A q.1) ↔ q' = R q)
    (hinj : Function.Injective (canonicalProduct (factor A))) : IsTetrahedronMap R :=
  tetrahedron_of_uniqueLocal_of_injective (disjointCommute A)
    (uniqueLocalSolution_of_local_iff A R h) hinj

end IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
