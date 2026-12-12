module

public import IntegrableSystems.Simplex.TrackT.LaxFamilyObstruction
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic

/-!
# A three-label group counterexample to local uniqueness implying tetrahedron consistency

The six factors lie in a product of five permutation groups on `ZMod 3`. Each
coordinate is an affine permutation with slope one or minus one. The same
involutive linear rule solves all four original local relations globally and
uniquely, but its actual tetrahedron paths disagree.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.FiniteGroupCounterexample

open GroupTetrahedronMaps RefactorizationPrinciple LocalUniqueness

/-- The finite group containing all six factor families. -/
abbrev Ambient := Fin 5 → Equiv.Perm (ZMod 3)

/-- An affine permutation, with a Boolean choice of negative slope. -/
def affine (negative : Bool) (offset : ZMod 3) : Equiv.Perm (ZMod 3) where
  toFun y := (if negative then -y else y) + offset
  invFun y := if negative then -y + offset else y - offset
  left_inv := by cases negative <;> intro y <;> simp
  right_inv := by cases negative <;> intro y <;> simp

/-- Negative slopes, listed by factor and then by the five permutation coordinates. -/
def negative : Fin 6 → Fin 5 → Bool :=
  ![![false, false, false, false, false],
    ![false, false, false, false, true],
    ![false, false, false, true, false],
    ![false, false, false, true, false],
    ![false, false, true, false, true],
    ![false, true, false, false, false]]

/-- Translation coefficients, in the same factor/coordinate order. -/
def translation : Fin 6 → Fin 5 → ZMod 3 :=
  ![![0, 0, 0, 1, 1], ![0, 0, 0, 1, 0], ![0, 1, 1, 0, 1],
    ![0, 0, 0, 0, 1], ![0, 1, 0, 1, 0], ![1, 0, 1, 1, 1]]

/-- The actual six group-valued factor maps, defined on every one of the three labels. -/
def factors (i : Fin 6) (x : ZMod 3) : Ambient :=
  fun j ↦ affine (negative i j) (x * translation i j)

/-- The common globally defined local rule. -/
def map (q : Triple (ZMod 3)) : Triple (ZMod 3) :=
  (-q.1 - q.2.2, -q.2.1 + q.2.2, q.2.2)

/-- The literal local iff on the first face, with every input and output included. -/
theorem first_face : ∀ q q', LocalRelation factors 0 1 2 q q' ↔ q' = map q := by
  unfold LocalRelation
  decide

/-- The literal local iff on the second face. -/
theorem second_face : ∀ q q', LocalRelation factors 0 3 4 q q' ↔ q' = map q := by
  unfold LocalRelation
  decide

/-- The literal local iff on the third face. -/
theorem third_face : ∀ q q', LocalRelation factors 1 3 5 q q' ↔ q' = map q := by
  unfold LocalRelation
  decide

/-- The literal local iff on the fourth face. -/
theorem fourth_face : ∀ q q', LocalRelation factors 2 4 5 q q' ↔ q' = map q := by
  unfold LocalRelation
  decide

/-- The common rule is reversible: it is its own inverse. -/
theorem map_involutive : Function.Involutive map := by
  unfold Function.Involutive
  decide

/-- In particular the common local rule is bijective. -/
theorem map_bijective : Function.Bijective map := map_involutive.bijective

/-- Every proved local iff also has a globally unique input for every prescribed output. -/
theorem reverse_local_iff (i j k : Fin 6)
    (h : ∀ q q', LocalRelation factors i j k q q' ↔ q' = map q)
    (q q' : Triple (ZMod 3)) :
    LocalRelation factors i j k q q' ↔ q = map q' :=
  (h q q').trans (eq_comm.trans map_involutive.eq_iff)

/-- Each of the six factor maps has three distinct group labels. -/
theorem factors_injective : ∀ i, Function.Injective (factors i) := by
  decide

/-- The actual left tetrahedron endpoint of the displayed state. -/
theorem left_path_control :
    leftPath map ![0, 0, 0, 0, 0, 1] = ![0, 2, 2, 1, 1, 1] := by
  decide

/-- The actual right tetrahedron endpoint of the same state. -/
theorem right_path_control :
    rightPath map ![0, 0, 0, 0, 0, 1] = ![2, 0, 2, 0, 1, 1] := by
  decide

set_option maxRecDepth 4096 in
/-- The exact defect on every state is a single direction, multiplied by its last label. -/
theorem path_defect : ∀ (x : State (ZMod 3)) (i : Fin 6),
    leftPath map x i - rightPath map x i = x 5 * ![1, 2, 0, 1, 0, 0] i := by
  decide

/-- All three opposite pairs commute, for all choices of their labels. -/
theorem disjointCommute : DisjointCommute factors := by
  constructor <;> unfold Commute SemiconjBy <;> decide

/-- The six group factors satisfy the exact original global four-face premise. -/
theorem uniqueLocalSolution : UniqueLocalSolution factors map where
  refactorizes := {
    face123 := fun q _ ↦ (first_face q (map q)).mpr rfl
    face124 := fun q _ ↦ (second_face q (map q)).mpr rfl
    face134 := fun q _ ↦ (third_face q (map q)).mpr rfl
    face234 := fun q _ ↦ (fourth_face q (map q)).mpr rfl }
  unique123 := fun q q' ↦ (first_face q q').mp
  unique124 := fun q q' ↦ (second_face q q').mp
  unique134 := fun q q' ↦ (third_face q q').mp
  unique234 := fun q q' ↦ (fourth_face q q').mp

/-- The two actual tetrahedron paths disagree. -/
theorem not_isTetrahedronMap : ¬ IsTetrahedronMap map := by
  intro h
  exact (by decide : (0 : ZMod 3) ≠ 2)
    (congrFun (left_path_control.symm.trans ((h _).trans right_path_control)) 0)

/-- The exact original folklore predicate fails for the finite group `S₃⁵`. -/
theorem not_folkloreClaim : ¬ FolkloreClaim (ZMod 3) Ambient :=
  fun h ↦ not_isTetrahedronMap (h factors map disjointCommute uniqueLocalSolution)

/-- The original arbitrary-group T-GROUP obligation is false, with no change to its statement. -/
theorem not_groupFolkloreObligation : ¬ LaxFamilyObstruction.GroupFolkloreObligation :=
  fun h ↦ not_folkloreClaim (h (ZMod 3) Ambient)

/-- The distinct reachable endpoints have exactly the same canonical six-factor product. -/
theorem reachable_product_collision :
    canonicalProduct factors ![0, 2, 2, 1, 1, 1] =
      canonicalProduct factors ![2, 0, 2, 0, 1, 1] := by
  decide

end IntegrableSystems.Simplex.TrackT.FiniteGroupCounterexample
