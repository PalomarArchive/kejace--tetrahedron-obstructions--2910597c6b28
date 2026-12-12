module

public import IntegrableSystems.Simplex.TGL2Algebraic.HypersurfaceGeneric

/-!
# The hypersurface family `[[a, a - 1], [c, d]]` fails the tetrahedron equation generically

For `γ = -1` the family of `HypersurfaceSlice.lean` is `A(a, c, d) = [[a, a - 1], [c, d]]`: all
`2 × 2` matrices whose first row is `(a, a - 1)`. Over a field of characteristic zero the six
labels `(a, c, d)`

    (1, 1, -1/2), (-1/2, -1, 1), (2, -2, -2), (-1, -1, -1), (1, -2, -2), (-1, -2, 2)

form a state with every lower-left entry nonzero, at which all eight local steps of the two
tetrahedron paths lie in the domain of generic local uniqueness (`pathsDomain_witness`), and
the two paths end at different states (`leftPath_ne_rightPath`): the label of slot 1 is
`(31/21, 31, -10)` on the left path and `(-10/21, -10, 31)` on the right path.

Consequences, by `RationalLocal.nearAt_discrepancy`:

* `generically_discrepancy`: for a generic state in `K¹⁸` all eight local steps lie in the
  domain and the two paths end at different states.
* `not_generically_tetrahedron`: the tetrahedron equation does not hold generically.

Every intermediate state is stated and checked by exact arithmetic in the kernel
(`norm_num`). The witness was found by an exact rational point search
(`scripts/cas/tgl2_algebraic/hypersurface_witness.py`), which is discovery data only.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2Algebraic.Hypersurface

open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps

variable (K : Type*) [Field K]

/-- The witness state, labels `(a, c, d)` in the plane order `(12,13,23,14,24,34)`. -/
def witness : State (Label K) :=
  ![(1, 1, -1 / 2), (-1 / 2, -1, 1), (2, -2, -2), (-1, -1, -1), (1, -2, -2), (-1, -2, 2)]

/-- The left path after the update on face `123`. -/
def left1 : State (Label K) :=
  ![(11 / 8, -11 / 4, 1 / 4), (-4 / 11, 0, -5), (-1, -1 / 5, 2 / 5), (-1, -1, -1),
    (1, -2, -2), (-1, -2, 2)]

/-- The left path after the updates on faces `123, 124`. -/
def left2 : State (Label K) :=
  ![(7 / 4, 7 / 2, -3 / 2), (-4 / 11, 0, -5), (-1, -1 / 5, 2 / 5), (-11 / 14, 33 / 4, 25 / 4),
    (-1 / 3, 1 / 25, 8 / 25), (-1, -2, 2)]

/-- The left path after the updates on faces `123, 124, 134`. -/
def left3 : State (Label K) :=
  ![(7 / 4, 7 / 2, -3 / 2), (31 / 21, 31, -10), (-1, -1 / 5, 2 / 5), (6 / 31, -6, 25 / 2),
    (-1 / 3, 1 / 25, 8 / 25), (-1 / 4, -1, 1)]

/-- The end of the left path. -/
def left4 : State (Label K) :=
  ![(7 / 4, 7 / 2, -3 / 2), (31 / 21, 31, -10), (-1 / 3, -1 / 10, -3 / 5),
    (6 / 31, -6, 25 / 2), (-1, 4 / 25, -4 / 25), (1, 3, -2)]

/-- The right path after the update on face `234`. -/
def right1 : State (Label K) :=
  ![(1, 1, -1 / 2), (-1 / 2, -1, 1), (-2, -10, -18), (-1, -1, -1), (-1, -4, 4),
    (-1 / 3, 0, -1)]

/-- The right path after the updates on faces `234, 134`. -/
def right2 : State (Label K) :=
  ![(1, 1, -1 / 2), (-1 / 2, 1 / 3, -1 / 3), (-2, -10, -18), (-1, -1 / 2, -1 / 2),
    (-1, -4, 4), (1, 3, -2)]

/-- The right path after the updates on faces `234, 134, 124`. -/
def right3 : State (Label K) :=
  ![(5 / 3, 0, -1 / 2), (-1 / 2, 1 / 3, -1 / 3), (-2, -10, -18), (-3 / 5, -6, -8),
    (-1, -1 / 4, 1 / 4), (1, 3, -2)]

/-- The end of the right path. -/
def right4 : State (Label K) :=
  ![(7 / 4, 7 / 2, -3 / 2), (-10 / 21, -10, 31), (-1 / 3, 1 / 31, 6 / 31), (-3 / 5, -6, -8),
    (-1, -1 / 4, 1 / 4), (1, 3, -2)]

variable [CharZero K]

/-- Evaluate the local map or its guard at explicit rational labels. -/
local macro "local_eval" : tactic =>
  `(tactic| (simp only [localMap, solve, reverse, Domain, Entries.guard, Entries.F3,
    Entries.F2, Entries.F1, Entries.G, Entries.E, Entries.Δ, Entries.N, Entries.P,
    Prod.mk.injEq]; norm_num))

theorem local_left1 : localMap (-1 : K) ((1, 1, -1 / 2), (-1 / 2, -1, 1), (2, -2, -2)) =
    ((11 / 8, -11 / 4, 1 / 4), (-4 / 11, 0, -5), (-1, -1 / 5, 2 / 5)) := by local_eval

theorem local_left2 :
    localMap (-1 : K) ((11 / 8, -11 / 4, 1 / 4), (-1, -1, -1), (1, -2, -2)) =
      ((7 / 4, 7 / 2, -3 / 2), (-11 / 14, 33 / 4, 25 / 4), (-1 / 3, 1 / 25, 8 / 25)) := by
  local_eval

theorem local_left3 :
    localMap (-1 : K) ((-4 / 11, 0, -5), (-11 / 14, 33 / 4, 25 / 4), (-1, -2, 2)) =
      ((31 / 21, 31, -10), (6 / 31, -6, 25 / 2), (-1 / 4, -1, 1)) := by local_eval

theorem local_left4 :
    localMap (-1 : K) ((-1, -1 / 5, 2 / 5), (-1 / 3, 1 / 25, 8 / 25), (-1 / 4, -1, 1)) =
      ((-1 / 3, -1 / 10, -3 / 5), (-1, 4 / 25, -4 / 25), (1, 3, -2)) := by local_eval

theorem local_right1 : localMap (-1 : K) ((2, -2, -2), (1, -2, -2), (-1, -2, 2)) =
    ((-2, -10, -18), (-1, -4, 4), (-1 / 3, 0, -1)) := by local_eval

theorem local_right2 : localMap (-1 : K) ((-1 / 2, -1, 1), (-1, -1, -1), (-1 / 3, 0, -1)) =
    ((-1 / 2, 1 / 3, -1 / 3), (-1, -1 / 2, -1 / 2), (1, 3, -2)) := by local_eval

theorem local_right3 :
    localMap (-1 : K) ((1, 1, -1 / 2), (-1, -1 / 2, -1 / 2), (-1, -4, 4)) =
      ((5 / 3, 0, -1 / 2), (-3 / 5, -6, -8), (-1, -1 / 4, 1 / 4)) := by local_eval

theorem local_right4 :
    localMap (-1 : K) ((5 / 3, 0, -1 / 2), (-1 / 2, 1 / 3, -1 / 3), (-2, -10, -18)) =
      ((7 / 4, 7 / 2, -3 / 2), (-10 / 21, -10, 31), (-1 / 3, 1 / 31, 6 / 31)) := by local_eval

theorem domain_left1 : Domain (-1 : K) ((1, 1, -1 / 2), (-1 / 2, -1, 1), (2, -2, -2)) := by
  local_eval

theorem domain_left2 :
    Domain (-1 : K) ((11 / 8, -11 / 4, 1 / 4), (-1, -1, -1), (1, -2, -2)) := by
  local_eval

theorem domain_left3 :
    Domain (-1 : K) ((-4 / 11, 0, -5), (-11 / 14, 33 / 4, 25 / 4), (-1, -2, 2)) := by
  local_eval

theorem domain_left4 :
    Domain (-1 : K) ((-1, -1 / 5, 2 / 5), (-1 / 3, 1 / 25, 8 / 25), (-1 / 4, -1, 1)) := by
  local_eval

theorem domain_right1 : Domain (-1 : K) ((2, -2, -2), (1, -2, -2), (-1, -2, 2)) := by
  local_eval

theorem domain_right2 : Domain (-1 : K) ((-1 / 2, -1, 1), (-1, -1, -1), (-1 / 3, 0, -1)) := by
  local_eval

theorem domain_right3 :
    Domain (-1 : K) ((1, 1, -1 / 2), (-1, -1 / 2, -1 / 2), (-1, -4, 4)) := by
  local_eval

theorem domain_right4 :
    Domain (-1 : K) ((5 / 3, 0, -1 / 2), (-1 / 2, 1 / 3, -1 / 3), (-2, -10, -18)) := by
  local_eval

theorem step_left1 : step₁₂₃ (localMap (-1 : K)) (witness K) = left1 K := by
  rw [step₁₂₃, onTriple_eq _ 0 1 2 _ _ _ _ (local_left1 K)]
  funext i
  fin_cases i <;> rfl

theorem step_left2 : step₁₂₄ (localMap (-1 : K)) (left1 K) = left2 K := by
  rw [step₁₂₄, onTriple_eq _ 0 3 4 _ _ _ _ (local_left2 K)]
  funext i
  fin_cases i <;> rfl

theorem step_left3 : step₁₃₄ (localMap (-1 : K)) (left2 K) = left3 K := by
  rw [step₁₃₄, onTriple_eq _ 1 3 5 _ _ _ _ (local_left3 K)]
  funext i
  fin_cases i <;> rfl

theorem step_left4 : step₂₃₄ (localMap (-1 : K)) (left3 K) = left4 K := by
  rw [step₂₃₄, onTriple_eq _ 2 4 5 _ _ _ _ (local_left4 K)]
  funext i
  fin_cases i <;> rfl

theorem step_right1 : step₂₃₄ (localMap (-1 : K)) (witness K) = right1 K := by
  rw [step₂₃₄, onTriple_eq _ 2 4 5 _ _ _ _ (local_right1 K)]
  funext i
  fin_cases i <;> rfl

theorem step_right2 : step₁₃₄ (localMap (-1 : K)) (right1 K) = right2 K := by
  rw [step₁₃₄, onTriple_eq _ 1 3 5 _ _ _ _ (local_right2 K)]
  funext i
  fin_cases i <;> rfl

theorem step_right3 : step₁₂₄ (localMap (-1 : K)) (right2 K) = right3 K := by
  rw [step₁₂₄, onTriple_eq _ 0 3 4 _ _ _ _ (local_right3 K)]
  funext i
  fin_cases i <;> rfl

theorem step_right4 : step₁₂₃ (localMap (-1 : K)) (right3 K) = right4 K := by
  rw [step₁₂₃, onTriple_eq _ 0 1 2 _ _ _ _ (local_right4 K)]
  funext i
  fin_cases i <;> rfl

/-- The actual left tetrahedron path of the witness. -/
theorem leftPath_witness : leftPath (localMap (-1 : K)) (witness K) = left4 K := by
  rw [leftPath, step_left1, step_left2, step_left3, step_left4]

/-- The actual right tetrahedron path of the witness. -/
theorem rightPath_witness : rightPath (localMap (-1 : K)) (witness K) = right4 K := by
  rw [rightPath, step_right1, step_right2, step_right3, step_right4]

/-- All eight local steps of the two paths of the witness lie in the domain of generic
local uniqueness. -/
theorem pathsDomain_witness :
    PathsDomain (localMap (-1 : K)) (Domain (-1 : K)) (witness K) := by
  rw [pathsDomain_iff, step_left1, step_left2, step_left3, step_right1, step_right2,
    step_right3]
  exact ⟨⟨domain_left1 K, domain_left2 K, domain_left3 K, domain_left4 K⟩,
    domain_right1 K, domain_right2 K, domain_right3 K, domain_right4 K⟩

/-- The lower-left entry of slot 1 is `31` on the left path and `-10` on the right path. -/
theorem leftPath_ne_rightPath :
    leftPath (localMap (-1 : K)) (witness K) ≠ rightPath (localMap (-1 : K)) (witness K) := by
  rw [leftPath_witness, rightPath_witness]
  intro h
  have he : (31 : K) = -10 := congrArg (fun s : State (Label K) ↦ (s 1).2.1) h
  norm_num at he

/-- The explicit rational local map of the family `[[a, a - 1], [c, d]]` is not a tetrahedron
map. -/
theorem not_isTetrahedronMap : ¬ IsTetrahedronMap (localMap (-1 : K)) :=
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
      PathsDomain (localMap (-1 : K)) (Domain (-1 : K)) (coordState x) ∧
        leftPath (localMap (-1 : K)) (coordState x) ≠
          rightPath (localMap (-1 : K)) (coordState x) := by
  refine (rationalLocal (Fin 6 × Fin 3) (-1 : K)).nearAt_discrepancy
    (ratState_coordState _ _) ?_ ?_
  · rw [coordState_witnessPoint]
    exact pathsDomain_witness K
  · rw [coordState_witnessPoint]
    exact leftPath_ne_rightPath K

/-- **Generic tetrahedron discrepancy.** For a generic state of the family
`[[a, a - 1], [c, d]]`, all eight local steps of the two tetrahedron paths lie in the domain
of local uniqueness, and the two paths end at different states. -/
theorem generically_discrepancy :
    Generically fun x : Fin 6 × Fin 3 → K ↦
      PathsDomain (localMap (-1 : K)) (Domain (-1 : K)) (coordState x) ∧
        leftPath (localMap (-1 : K)) (coordState x) ≠
          rightPath (localMap (-1 : K)) (coordState x) :=
  (nearAt_discrepancy K).generically

/-- The tetrahedron equation is not a generic identity for the local map of the family
`[[a, a - 1], [c, d]]`. -/
theorem not_generically_tetrahedron :
    ¬ Generically fun x : Fin 6 × Fin 3 → K ↦
      leftPath (localMap (-1 : K)) (coordState x) =
        rightPath (localMap (-1 : K)) (coordState x) :=
  Generically.not_of_not ((generically_discrepancy K).mono fun _ hx ↦ hx.2)

end IntegrableSystems.Simplex.TGL2Algebraic.Hypersurface
