module

public import IntegrableSystems.Simplex.TrackT.LaxFamilyObstruction
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Tactic

/-!
# The group counterexample over arbitrary modules over the field of three elements

The finite witness extends to every nontrivial abelian group annihilated by three.
The formulas use only addition and negation. The module formulation supplies the
coefficient calculus; a final wrapper installs it from the exponent hypothesis.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.ExponentThreeGroupCounterexample

open GroupTetrahedronMaps RefactorizationPrinciple LocalUniqueness

variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]

/-- Five independent permutation coordinates, with no finiteness assumption. -/
abbrev Ambient (V : Type*) := Fin 5 → Equiv.Perm V

/-- A translation or a translated reflection on the additive carrier. -/
def affine (negative : Bool) (offset : V) : Equiv.Perm V where
  toFun y := (if negative then -y else y) + offset
  invFun y := if negative then -y + offset else y - offset
  left_inv := by cases negative <;> intro y <;> simp
  right_inv := by cases negative <;> intro y <;> simp

/-- Negative slopes, listed by factor and by permutation coordinate. -/
def negative : Fin 6 → Fin 5 → Bool :=
  ![![false, false, false, false, false],
    ![false, false, false, false, true],
    ![false, false, false, true, false],
    ![false, false, false, true, false],
    ![false, false, true, false, true],
    ![false, true, false, false, false]]

/-- Translation coefficients in the field of three elements. -/
def translation : Fin 6 → Fin 5 → ZMod 3 :=
  ![![0, 0, 0, 1, 1], ![0, 0, 0, 1, 0], ![0, 1, 1, 0, 1],
    ![0, 0, 0, 0, 1], ![0, 1, 0, 1, 0], ![1, 0, 1, 1, 1]]

/-- The same finite coefficient tables acting on arbitrary vectors. -/
def factors (i : Fin 6) (x : V) : Ambient V :=
  fun j ↦ affine (negative i j) (translation i j • x)

/-- The common linear local map on the entire carrier. -/
def map (q : Triple V) : Triple V := (-q.1 - q.2.2, -q.2.1 + q.2.2, q.2.2)

/-- Existence on the first face for arbitrary vectors. -/
theorem first_exists (q : Triple V) : LocalRelation factors 0 1 2 q (map q) := by
  ext j y
  fin_cases j <;> simp [factors, affine, negative, translation, map, Pi.mul_apply,
    Equiv.Perm.mul_apply]
  all_goals module_nf with ZMod 3
  all_goals norm_num
  all_goals simp [show (2 : ZMod 3) = -1 by decide]

/-- The four ordered factor triples in the original T-GROUP predicate. -/
def face : Fin 4 → Triple (Fin 6) := ![(0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5)]

/-- The forward product on one of the four faces. -/
def forward (f : Fin 4) (q : Triple V) : Ambient V :=
  factors (face f).1 q.1 * factors (face f).2.1 q.2.1 * factors (face f).2.2 q.2.2

/-- Explicit recovery of all three labels from the forward product, by evaluating at zero. -/
def decode (f : Fin 4) (g : Ambient V) : Triple V :=
  ![(g 4 0 + g 1 0, g 3 0 - g 4 0 - g 1 0, g 1 0),
    (g 3 0 + g 1 0, g 4 0 - g 3 0 - g 1 0, g 1 0),
    (g 3 0 + g 0 0, -g 4 0 - g 0 0, g 0 0),
    (g 2 0 + g 0 0, g 1 0 - g 2 0 - g 0 0, g 0 0)] f

/-- Forward three-factor products have the displayed left inverses on every face. -/
theorem decode_forward (f : Fin 4) (q : Triple V) : decode f (forward f q) = q := by
  fin_cases f <;> simp [decode, forward, face, factors, affine, negative, translation,
    Pi.mul_apply, Equiv.Perm.mul_apply]

/-- Existence on every one of the four original faces, for arbitrary vectors. -/
theorem exists_face (f : Fin 4) (q : Triple V) :
    LocalRelation factors (face f).1 (face f).2.1 (face f).2.2 q (map q) := by
  fin_cases f <;> ext j y
  all_goals fin_cases j <;> simp [factors, affine, negative, translation, map, face,
    Pi.mul_apply, Equiv.Perm.mul_apply]
  all_goals module_nf with ZMod 3
  all_goals norm_num
  all_goals simp [show (2 : ZMod 3) = -1 by decide]

/-- Each forward product is injective on the whole triple carrier. -/
theorem forward_injective (f : Fin 4) : Function.Injective (forward (V := V) f) :=
  (show Function.LeftInverse (decode f) (forward f) from decode_forward f).injective

/-- Every original input and every candidate output are covered, on all four faces. -/
theorem local_iff (f : Fin 4) (q q' : Triple V) :
    LocalRelation factors (face f).1 (face f).2.1 (face f).2.2 q q' ↔ q' = map q :=
  ⟨fun h ↦ forward_injective f (h.symm.trans (exists_face f q)),
    fun h ↦ h.symm ▸ exists_face f q⟩

/-- The original four-face unique-local-solution predicate holds without a chart restriction. -/
theorem uniqueLocalSolution : UniqueLocalSolution (factors (V := V)) map where
  refactorizes := {
    face123 := fun q _ ↦ exists_face 0 q
    face124 := fun q _ ↦ exists_face 1 q
    face134 := fun q _ ↦ exists_face 2 q
    face234 := fun q _ ↦ exists_face 3 q }
  unique123 := fun q q' ↦ (local_iff 0 q q').mp
  unique124 := fun q q' ↦ (local_iff 1 q q').mp
  unique134 := fun q q' ↦ (local_iff 2 q q').mp
  unique234 := fun q q' ↦ (local_iff 3 q q').mp

/-- All three required opposite pairs commute for every pair of labels. -/
theorem disjointCommute : DisjointCommute (factors (V := V)) := by
  constructor <;> intro a b <;> ext j y
  all_goals fin_cases j <;> simp [factors, affine, negative, translation,
    Pi.mul_apply, Equiv.Perm.mul_apply, add_comm, add_left_comm]

/-- Every factor label is recovered by evaluating one permutation coordinate at zero. -/
theorem factors_injective (i : Fin 6) : Function.Injective (factors (V := V) i) := by
  intro x y h
  have he := congrArg (fun g : Ambient V ↦ g (![3, 3, 1, 4, 1, 0] i) 0) h
  fin_cases i <;> simpa [factors, affine, negative, translation] using he

omit [Module (ZMod 3) V] in
/-- The common local rule is an involution on every additive carrier. -/
theorem map_involutive : Function.Involutive (map (V := V)) :=
  fun ⟨x, y, z⟩ ↦ by simp [map, sub_eq_add_neg, add_assoc]

/-- The full original local relation also has a unique input for every prescribed output. -/
theorem reverse_local_iff (f : Fin 4) (q q' : Triple V) :
    LocalRelation factors (face f).1 (face f).2.1 (face f).2.2 q q' ↔ q = map q' :=
  (local_iff f q q').trans (eq_comm.trans map_involutive.eq_iff)

omit [Module (ZMod 3) V] in
/-- The left tetrahedron path on a state supported in its last coordinate. -/
theorem left_path_control (a : V) :
    leftPath map ![0, 0, 0, 0, 0, a] = ![0, -a, -a, a, a, a] := by
  ext i
  fin_cases i <;> simp [leftPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
    onTriple, readTriple, map]

/-- The right path on the same state, using the exponent-three scalar identity. -/
theorem right_path_control (a : V) :
    rightPath map ![0, 0, 0, 0, 0, a] = ![-a, 0, -a, 0, a, a] := by
  ext i
  fin_cases i <;> simp [rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
    onTriple, readTriple, map]
  all_goals module_nf with ZMod 3
  all_goals simp [show (2 : ZMod 3) = -1 by decide]

/-- Any nonzero label witnesses a genuine tetrahedron failure. -/
theorem not_isTetrahedronMap [Nontrivial V] : ¬ IsTetrahedronMap (map (V := V)) :=
  fun h ↦ (exists_ne (0 : V)).elim fun a ha ↦
    ha (neg_eq_zero.mp
      (congrFun ((left_path_control a).symm.trans ((h _).trans (right_path_control a))) 0).symm)

/-- The original group folklore implication fails on every nontrivial vector space over F₃. -/
theorem not_folkloreClaim [Nontrivial V] : ¬ FolkloreClaim V (Ambient V) :=
  fun h ↦ not_isTetrahedronMap (h factors map disjointCommute uniqueLocalSolution)

/-- The vector-space structure can be derived from an exponent-three hypothesis alone. -/
theorem not_folklore_of_exponent_three (A : Type*) [AddCommGroup A] [Nontrivial A]
    (h : ∀ a : A, (3 : ℕ) • a = 0) : ¬ FolkloreClaim A (Ambient A) := by
  let : Module (ZMod 3) A := AddCommGroup.zmodModule h
  exact not_folkloreClaim (V := A)

end IntegrableSystems.Simplex.TrackT.ExponentThreeGroupCounterexample
