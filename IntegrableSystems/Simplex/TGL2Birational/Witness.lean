module

public import IntegrableSystems.Simplex.TGL2Birational.Generic

/-!
# The birational family `[[b + c, b], [c, d]]` fails the tetrahedron equation generically

Over a field of characteristic zero the six labels `(b, c, d)`

    (-1/2, -1/2, -2), (-2, 1/2, 1), (-1, 1/2, -1), (2, -2, -2), (-1, 1, 1), (1, -1, -1)

form a state at which all eight local steps of the two tetrahedron paths lie in the domain of
generic local uniqueness (`pathsDomain_witness`), and the two paths end at different states
(`leftPath_ne_rightPath`): the label of slot 0 (plane `12`) is `(2, -2, -8/5)` on the left
path and `(2/3, -2/3, -8/15)` on the right path.

Consequences, by `RationalLocal.nearAt_discrepancy`:

* `generically_discrepancy`: for a generic state in `K¹⁸` all eight local steps lie in the
  domain and the two paths end at different states.
* `not_generically_tetrahedron`: the tetrahedron equation does not hold generically.

Every intermediate state is stated and checked by exact arithmetic in the kernel
(`norm_num`). The witness was found by an exact rational search
(`scripts/cas/tgl2_birational/h11.py`), which is discovery data only.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2Birational

open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TGL2Algebraic

variable (K : Type*) [Field K]

/-- The witness state, labels `(b, c, d)` in the plane order `(12,13,23,14,24,34)`. -/
def witness : State (Label K) :=
  ![(-1 / 2, -1 / 2, -2), (-2, 1 / 2, 1), (-1, 1 / 2, -1), (2, -2, -2), (-1, 1, 1),
    (1, -1, -1)]

/-- The left path after the update on face `123`. -/
def left1 : State (Label K) :=
  ![(-9, -9, -8), (-1 / 3, 1 / 4, 3), (0, -1 / 4, -1 / 3), (2, -2, -2), (-1, 1, 1),
    (1, -1, -1)]

/-- The left path after the updates on faces `123, 124`. -/
def left2 : State (Label K) :=
  ![(2, -2, -8 / 5), (-1 / 3, 1 / 4, 3), (0, -1 / 4, -1 / 3), (-9, 27, -10), (1, -1, 1 / 5),
    (1, -1, -1)]

/-- The left path after the updates on faces `123, 124, 134`. -/
def left3 : State (Label K) :=
  ![(2, -2, -8 / 5), (-3 / 4, 9 / 4, -15 / 4), (0, -1 / 4, -1 / 3), (-3, 2, 9 / 2),
    (1, -1, 1 / 5), (-4 / 3, 4 / 3, 20 / 9)]

/-- The end of the left path. -/
def left4 : State (Label K) :=
  ![(2, -2, -8 / 5), (-3 / 4, 9 / 4, -15 / 4), (3 / 2, -3 / 2, -2 / 5), (-3, 2, 9 / 2),
    (0, 2 / 9, 2 / 3), (2 / 3, -2 / 3, 2 / 3)]

/-- The right path after the update on face `234`. -/
def right1 : State (Label K) :=
  ![(-1 / 2, -1 / 2, -2), (-2, 1 / 2, 1), (1 / 2, -1 / 2, -1 / 4), (2, -2, -2), (1, 0, 1),
    (-2, 2, -1)]

/-- The right path after the updates on faces `234, 134`. -/
def right2 : State (Label K) :=
  ![(-1 / 2, -1 / 2, -2), (-1, 1, 2), (1 / 2, -1 / 2, -1 / 4), (-4, -2, -1), (1, 0, 1),
    (-2, 2, -2)]

/-- The right path after the updates on faces `234, 134, 124`. -/
def right3 : State (Label K) :=
  ![(-9 / 2, -3 / 2, -9), (-1, 1, 2), (1 / 2, -1 / 2, -1 / 4), (-3, 2, 9 / 2),
    (0, 2 / 9, -2 / 9), (-2, 2, -2)]

/-- The end of the right path. -/
def right4 : State (Label K) :=
  ![(2 / 3, -2 / 3, -8 / 15), (9 / 4, 9 / 4, 15 / 4), (-3 / 2, 3 / 2, -2 / 15), (-3, 2, 9 / 2),
    (0, 2 / 9, -2 / 9), (-2, 2, -2)]

variable [CharZero K]

/-- Evaluate the local map or its guard at explicit rational labels. -/
local macro "local_eval" : tactic =>
  `(tactic| (simp only [localMap, solve, reverse, Domain, Entries.guard, Entries.Q, Entries.N,
    Entries.G, Entries.S, Entries.P, Entries.T, Entries.E, Entries.Δ, Entries.det,
    Prod.mk.injEq]; norm_num))

theorem local_left1 :
    localMap (K := K) ((-1 / 2, -1 / 2, -2), (-2, 1 / 2, 1), (-1, 1 / 2, -1)) =
      ((-9, -9, -8), (-1 / 3, 1 / 4, 3), (0, -1 / 4, -1 / 3)) := by local_eval

theorem local_left2 :
    localMap (K := K) ((-9, -9, -8), (2, -2, -2), (-1, 1, 1)) =
      ((2, -2, -8 / 5), (-9, 27, -10), (1, -1, 1 / 5)) := by local_eval

theorem local_left3 :
    localMap (K := K) ((-1 / 3, 1 / 4, 3), (-9, 27, -10), (1, -1, -1)) =
      ((-3 / 4, 9 / 4, -15 / 4), (-3, 2, 9 / 2), (-4 / 3, 4 / 3, 20 / 9)) := by local_eval

theorem local_left4 :
    localMap (K := K) ((0, -1 / 4, -1 / 3), (1, -1, 1 / 5), (-4 / 3, 4 / 3, 20 / 9)) =
      ((3 / 2, -3 / 2, -2 / 5), (0, 2 / 9, 2 / 3), (2 / 3, -2 / 3, 2 / 3)) := by local_eval

theorem local_right1 :
    localMap (K := K) ((-1, 1 / 2, -1), (-1, 1, 1), (1, -1, -1)) =
      ((1 / 2, -1 / 2, -1 / 4), (1, 0, 1), (-2, 2, -1)) := by local_eval

theorem local_right2 :
    localMap (K := K) ((-2, 1 / 2, 1), (2, -2, -2), (-2, 2, -1)) =
      ((-1, 1, 2), (-4, -2, -1), (-2, 2, -2)) := by local_eval

theorem local_right3 :
    localMap (K := K) ((-1 / 2, -1 / 2, -2), (-4, -2, -1), (1, 0, 1)) =
      ((-9 / 2, -3 / 2, -9), (-3, 2, 9 / 2), (0, 2 / 9, -2 / 9)) := by local_eval

theorem local_right4 :
    localMap (K := K) ((-9 / 2, -3 / 2, -9), (-1, 1, 2), (1 / 2, -1 / 2, -1 / 4)) =
      ((2 / 3, -2 / 3, -8 / 15), (9 / 4, 9 / 4, 15 / 4), (-3 / 2, 3 / 2, -2 / 15)) := by
  local_eval

theorem domain_left1 :
    Domain (K := K) ((-1 / 2, -1 / 2, -2), (-2, 1 / 2, 1), (-1, 1 / 2, -1)) := by
  local_eval

theorem domain_left2 : Domain (K := K) ((-9, -9, -8), (2, -2, -2), (-1, 1, 1)) := by
  local_eval

theorem domain_left3 :
    Domain (K := K) ((-1 / 3, 1 / 4, 3), (-9, 27, -10), (1, -1, -1)) := by
  local_eval

theorem domain_left4 :
    Domain (K := K) ((0, -1 / 4, -1 / 3), (1, -1, 1 / 5), (-4 / 3, 4 / 3, 20 / 9)) := by
  local_eval

theorem domain_right1 :
    Domain (K := K) ((-1, 1 / 2, -1), (-1, 1, 1), (1, -1, -1)) := by
  local_eval

theorem domain_right2 :
    Domain (K := K) ((-2, 1 / 2, 1), (2, -2, -2), (-2, 2, -1)) := by
  local_eval

theorem domain_right3 :
    Domain (K := K) ((-1 / 2, -1 / 2, -2), (-4, -2, -1), (1, 0, 1)) := by
  local_eval

theorem domain_right4 :
    Domain (K := K) ((-9 / 2, -3 / 2, -9), (-1, 1, 2), (1 / 2, -1 / 2, -1 / 4)) := by
  local_eval

theorem step_left1 : step₁₂₃ (localMap (K := K)) (witness K) = left1 K := by
  rw [step₁₂₃, onTriple_eq _ 0 1 2 _ _ _ _ (local_left1 K)]
  funext i
  fin_cases i <;> rfl

theorem step_left2 : step₁₂₄ (localMap (K := K)) (left1 K) = left2 K := by
  rw [step₁₂₄, onTriple_eq _ 0 3 4 _ _ _ _ (local_left2 K)]
  funext i
  fin_cases i <;> rfl

theorem step_left3 : step₁₃₄ (localMap (K := K)) (left2 K) = left3 K := by
  rw [step₁₃₄, onTriple_eq _ 1 3 5 _ _ _ _ (local_left3 K)]
  funext i
  fin_cases i <;> rfl

theorem step_left4 : step₂₃₄ (localMap (K := K)) (left3 K) = left4 K := by
  rw [step₂₃₄, onTriple_eq _ 2 4 5 _ _ _ _ (local_left4 K)]
  funext i
  fin_cases i <;> rfl

theorem step_right1 : step₂₃₄ (localMap (K := K)) (witness K) = right1 K := by
  rw [step₂₃₄, onTriple_eq _ 2 4 5 _ _ _ _ (local_right1 K)]
  funext i
  fin_cases i <;> rfl

theorem step_right2 : step₁₃₄ (localMap (K := K)) (right1 K) = right2 K := by
  rw [step₁₃₄, onTriple_eq _ 1 3 5 _ _ _ _ (local_right2 K)]
  funext i
  fin_cases i <;> rfl

theorem step_right3 : step₁₂₄ (localMap (K := K)) (right2 K) = right3 K := by
  rw [step₁₂₄, onTriple_eq _ 0 3 4 _ _ _ _ (local_right3 K)]
  funext i
  fin_cases i <;> rfl

theorem step_right4 : step₁₂₃ (localMap (K := K)) (right3 K) = right4 K := by
  rw [step₁₂₃, onTriple_eq _ 0 1 2 _ _ _ _ (local_right4 K)]
  funext i
  fin_cases i <;> rfl

/-- The actual left tetrahedron path of the witness. -/
theorem leftPath_witness : leftPath (localMap (K := K)) (witness K) = left4 K := by
  rw [leftPath, step_left1, step_left2, step_left3, step_left4]

/-- The actual right tetrahedron path of the witness. -/
theorem rightPath_witness : rightPath (localMap (K := K)) (witness K) = right4 K := by
  rw [rightPath, step_right1, step_right2, step_right3, step_right4]

/-- All eight local steps of the two paths of the witness lie in the domain of generic
local uniqueness. -/
theorem pathsDomain_witness : PathsDomain (localMap (K := K)) Domain (witness K) := by
  rw [pathsDomain_iff, step_left1, step_left2, step_left3, step_right1, step_right2,
    step_right3]
  exact ⟨⟨domain_left1 K, domain_left2 K, domain_left3 K, domain_left4 K⟩,
    domain_right1 K, domain_right2 K, domain_right3 K, domain_right4 K⟩

/-- The `b`-coordinate of slot 0 is `2` on the left path and `2/3` on the right path. -/
theorem leftPath_ne_rightPath :
    leftPath (localMap (K := K)) (witness K) ≠ rightPath (localMap (K := K)) (witness K) := by
  rw [leftPath_witness, rightPath_witness]
  intro h
  have he : (2 : K) = 2 / 3 := congrArg (fun s : State (Label K) ↦ (s 0).1) h
  norm_num at he

/-- The explicit rational local map of the family `[[b + c, b], [c, d]]` is not a tetrahedron
map. -/
theorem not_isTetrahedronMap : ¬ IsTetrahedronMap (localMap (K := K)) :=
  fun h ↦ leftPath_ne_rightPath K (h (witness K))

/-- The coordinates of the witness state. -/
def witnessPoint : Fin 6 × Fin 3 → K := fun i ↦
  if i.2 = 0 then (witness K i.1).1 else if i.2 = 1 then (witness K i.1).2.1
  else (witness K i.1).2.2

omit [CharZero K] in
theorem coordState_witnessPoint : coordState (witnessPoint K) = witness K := by
  funext k
  simp [coordState, labelOf, witnessPoint]

/-- Near the witness, all eight local steps of the two paths lie in the domain of local
uniqueness and the two paths end at different states. -/
theorem nearAt_discrepancy :
    NearAt (witnessPoint K) fun x ↦
      PathsDomain (localMap (K := K)) Domain (coordState x) ∧
        leftPath (localMap (K := K)) (coordState x) ≠
          rightPath (localMap (K := K)) (coordState x) := by
  refine (rationalLocal (Fin 6 × Fin 3) K).nearAt_discrepancy (ratState_coordState _) ?_ ?_
  · rw [coordState_witnessPoint]
    exact pathsDomain_witness K
  · rw [coordState_witnessPoint]
    exact leftPath_ne_rightPath K

/-- **Generic tetrahedron discrepancy.** For a generic state of the family
`[[b + c, b], [c, d]]`, all eight local steps of the two tetrahedron paths lie in the domain of
local uniqueness, and the two paths end at different states. -/
theorem generically_discrepancy :
    Generically fun x : Fin 6 × Fin 3 → K ↦
      PathsDomain (localMap (K := K)) Domain (coordState x) ∧
        leftPath (localMap (K := K)) (coordState x) ≠
          rightPath (localMap (K := K)) (coordState x) :=
  (nearAt_discrepancy K).generically

/-- The tetrahedron equation is not a generic identity for the local map of the family
`[[b + c, b], [c, d]]`. -/
theorem not_generically_tetrahedron :
    ¬ Generically fun x : Fin 6 × Fin 3 → K ↦
      leftPath (localMap (K := K)) (coordState x) =
        rightPath (localMap (K := K)) (coordState x) :=
  Generically.not_of_not ((generically_discrepancy K).mono fun _ hx ↦ hx.2)

end IntegrableSystems.Simplex.TGL2Birational
