module

public import IntegrableSystems.Simplex.TrackT.LocalTetrahedronABReduction
public import IntegrableSystems.Simplex.TrackT.NormalizedSixBlockFactorization

/-!
# The selected A/B core as an actual plane refactorization

The core uses four block coordinates. The fifth scalar coordinate is padded by
zero only to reuse the established literal formulas; it is not part of the core
domain. The original determinant and common-denominator pivots are retained.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.ABPlaneRefactorization

open LocalTetrahedron3x3 LocalTetrahedron3x3.Selected NormalizedSixBlockFactorization

variable {K : Type*} [Field K]

/-- Forget the separate scalar coordinate of a selected-map factor. -/
def block (x : Fin 5 → K) : Block K := fun i ↦ x i.castSucc

/-- Supply an irrelevant zero scalar to the literal block formulas. -/
def pad (x : Block K) : Fin 5 → K := ![x 0, x 1, x 2, x 3, 0]

/-- The literal common three-block update, in the six-plane parameter type. -/
def core (q : Triple (Block K)) : Triple (Block K) :=
  (block (abU (pad q.1) (pad q.2.1) (pad q.2.2)),
    block (abV (pad q.1) (pad q.2.1) (pad q.2.2)),
    block (abW (pad q.1) (pad q.2.1) (pad q.2.2) 0))

/-- Exactly the three original block pivots, with no first-entry or middle-determinant guard. -/
def CoreRegular (q : Triple (Block K)) : Prop :=
  abDet (pad q.1) ≠ 0 ∧ abDet (pad q.2.2) ≠ 0 ∧
    abDenom (pad q.1) (pad q.2.1) (pad q.2.2) ≠ 0

/-- Padding and projecting do not change a block. -/
theorem block_pad (x : Block K) : block (pad x) = x := by
  ext i
  fin_cases i <;> rfl

/-- The block determinant agrees with the selected-map determinant. -/
theorem det_block (x : Fin 5 → K) : det (block x) = abDet x := rfl

/-- Padding leaves the determinant unchanged. -/
theorem abDet_pad (x : Block K) : abDet (pad x) = det x := rfl

/-- All three pairs of disjoint plane factors commute. -/
theorem disjointCommute : RefactorizationPrinciple.DisjointCommute (factor (K := K)) := by
  constructor <;> intro x y
  all_goals change _ * _ = _ * _
  all_goals ext i j
  all_goals fin_cases i <;> fin_cases j
  all_goals simp [factor, planeFactor, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The nine established local equations in the four-coordinate block type. -/
def CoreRelation (q out : Triple (Block K)) : Prop :=
  CoreA (pad q.1) (pad q.2.1) (pad q.2.2)
    (pad out.1) (pad out.2.1) (pad out.2.2)

/-- The literal core satisfies those equations on its original three pivots. -/
theorem core_relation (q : Triple (Block K)) (h : CoreRegular q) :
    CoreRelation q (core q) := by
  simpa [CoreRelation, CoreA, core, block, pad] using
    abCore_local (pad q.1) (pad q.2.1) (pad q.2.2) 0 h.1 h.2.1 h.2.2

set_option maxHeartbeats 1000000 in
private theorem relation_face123 (R : Triple (Block K) → Triple (Block K))
    (q : Triple (Block K)) (h : CoreRelation q (R q)) :
    RefactorizationPrinciple.LocalRefactorization factor R 0 1 2 q := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  unfold RefactorizationPrinciple.LocalRefactorization
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [factor, planeFactor, Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals
    simp only [pad, mul_comm, mul_assoc, add_comm]
      at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢
    symm
    assumption

set_option maxHeartbeats 1000000 in
private theorem relation_face124 (R : Triple (Block K) → Triple (Block K))
    (q : Triple (Block K)) (h : CoreRelation q (R q)) :
    RefactorizationPrinciple.LocalRefactorization factor R 0 3 4 q := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  unfold RefactorizationPrinciple.LocalRefactorization
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [factor, planeFactor, Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals
    simp only [pad, mul_comm, mul_assoc, add_comm]
      at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢
    symm
    assumption

set_option maxHeartbeats 1000000 in
private theorem relation_face134 (R : Triple (Block K) → Triple (Block K))
    (q : Triple (Block K)) (h : CoreRelation q (R q)) :
    RefactorizationPrinciple.LocalRefactorization factor R 1 3 5 q := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  unfold RefactorizationPrinciple.LocalRefactorization
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [factor, planeFactor, Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals
    simp only [pad, mul_comm, mul_assoc, add_comm]
      at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢
    symm
    assumption

set_option maxHeartbeats 1000000 in
private theorem relation_face234 (R : Triple (Block K) → Triple (Block K))
    (q : Triple (Block K)) (h : CoreRelation q (R q)) :
    RefactorizationPrinciple.LocalRefactorization factor R 2 4 5 q := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  unfold RefactorizationPrinciple.LocalRefactorization
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [factor, planeFactor, Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals
    simp only [pad, mul_comm, mul_assoc, add_comm]
      at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢
    symm
    assumption

/-- The nine local block equations imply every embedded triangle refactorization. -/
theorem refactorizes_of_relation (R : Triple (Block K) → Triple (Block K))
    (domain : Triple (Block K) → Prop)
    (hR : ∀ q, domain q → CoreRelation q (R q)) :
    RefactorizationPrinciple.Refactorizes (factor (K := K)) R domain :=
  ⟨fun q h ↦ relation_face123 R q (hR q h), fun q h ↦ relation_face124 R q (hR q h),
    fun q h ↦ relation_face134 R q (hR q h), fun q h ↦ relation_face234 R q (hR q h)⟩

/-- The literal common core refactorizes all four triangles on exactly its original block chart. -/
theorem refactorizes : RefactorizationPrinciple.Refactorizes
    (factor (K := K)) core CoreRegular :=
  refactorizes_of_relation core CoreRegular core_relation

/-- Both actual core paths have equal canonical matrix products; uniqueness is separate. -/
theorem core_canonical_products (s : RefactorizationPrinciple.State (Block K))
    (h : RefactorizationPrinciple.PathsDomain core CoreRegular s) :
    RefactorizationPrinciple.canonicalProduct factor (RefactorizationPrinciple.leftPath core s) =
      RefactorizationPrinciple.canonicalProduct factor (RefactorizationPrinciple.rightPath core s) :=
  RefactorizationPrinciple.canonicalProduct_paths disjointCommute refactorizes s h

end IntegrableSystems.Simplex.TrackT.ABPlaneRefactorization
