module

public import IntegrableSystems.Simplex.TGL2Algebraic.Generic
public import IntegrableSystems.Simplex.TGL2Algebraic.TriangularSlice

/-!
# The triangular family `[[a, a - 1], [0, d]]` fails the tetrahedron equation at a rational point

For `γ = -1` the family of `TriangularSlice.lean` is `A(a, d) = [[a, a - 1], [0, d]]`.
Over a field of characteristic zero the six labels `(a, d)`

    (-1, 1), (-1/2, 1/2), (1/2, 1), (2, 1), (2, 1/2), (1/2, 2)

form a state at which all eight local steps of the two tetrahedron paths lie in the domain
`Domain (-1)` of generic local uniqueness (`pathsDomain_witness`), and the two paths end at

    (2, 1/2), (2, -1/4), (-1, -2), (1/4, 1),  (-2, 3), (1/2, 1/3)     (left),
    (7, 3),   (-1/7, 1), (2/3, 1/2), (-1, -2/3), (1/2, 3), (1/2, -1/2)  (right).

So `leftPath_ne_rightPath`: the two actual paths differ. Every intermediate state is stated and
checked by exact arithmetic in the kernel (`norm_num`); nothing is imported from a CAS.
The witness was found by an exact rational point search
(`scripts/cas/tgl2_algebraic/`), which is discovery data only.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2Algebraic

open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps

variable (K : Type*) [Field K]

/-- The witness state, labels `(a, d)` in the plane order `(12,13,23,14,24,34)`. -/
def witness : State (Label K) :=
  ![(-1, 1), (-1 / 2, 1 / 2), (1 / 2, 1), (2, 1), (2, 1 / 2), (1 / 2, 2)]

/-- The left path after the update on face `123`. -/
def left1 : State (Label K) :=
  ![(5 / 2, 3 / 4), (1 / 5, 1), (2 / 3, 1 / 2), (2, 1), (2, 1 / 2), (1 / 2, 2)]

/-- The left path after the updates on faces `123, 124`. -/
def left2 : State (Label K) :=
  ![(2, 1 / 2), (1 / 5, 1), (2 / 3, 1 / 2), (5 / 2, -3 / 2), (3, -1 / 3), (1 / 2, 2)]

/-- The left path after the updates on faces `123, 124, 134`. -/
def left3 : State (Label K) :=
  ![(2, 1 / 2), (2, -1 / 4), (2 / 3, 1 / 2), (1 / 4, 1), (3, -1 / 3), (-2, -3)]

/-- The end of the left path. -/
def left4 : State (Label K) :=
  ![(2, 1 / 2), (2, -1 / 4), (-1, -2), (1 / 4, 1), (-2, 3), (1 / 2, 1 / 3)]

/-- The right path after the update on face `234`. -/
def right1 : State (Label K) :=
  ![(-1, 1), (-1 / 2, 1 / 2), (-1 / 2, 3 / 4), (2, 1), (-2, 3), (2 / 3, 1 / 3)]

/-- The right path after the updates on faces `234, 134`. -/
def right2 : State (Label K) :=
  ![(-1, 1), (-5, 2 / 3), (-1 / 2, 3 / 4), (1 / 5, -2 / 3), (-2, 3), (1 / 2, -1 / 2)]

/-- The right path after the updates on faces `234, 134, 124`. -/
def right3 : State (Label K) :=
  ![(1 / 5, -4), (-5, 2 / 3), (-1 / 2, 3 / 4), (-1, -2 / 3), (1 / 2, 3), (1 / 2, -1 / 2)]

/-- The end of the right path. -/
def right4 : State (Label K) :=
  ![(7, 3), (-1 / 7, 1), (2 / 3, 1 / 2), (-1, -2 / 3), (1 / 2, 3), (1 / 2, -1 / 2)]

variable [CharZero K]

/-- Evaluate the local map or its guard at explicit rational labels. -/
local macro "local_eval" : tactic =>
  `(tactic| (simp only [localMap, Domain, guard, g1, g2, g3, g4, Prod.mk.injEq]; norm_num))

theorem local_left1 : localMap (-1 : K) ((-1, 1), (-1 / 2, 1 / 2), (1 / 2, 1)) =
    ((5 / 2, 3 / 4), (1 / 5, 1), (2 / 3, 1 / 2)) := by local_eval

theorem local_left2 : localMap (-1 : K) ((5 / 2, 3 / 4), (2, 1), (2, 1 / 2)) =
    ((2, 1 / 2), (5 / 2, -3 / 2), (3, -1 / 3)) := by local_eval

theorem local_left3 : localMap (-1 : K) ((1 / 5, 1), (5 / 2, -3 / 2), (1 / 2, 2)) =
    ((2, -1 / 4), (1 / 4, 1), (-2, -3)) := by local_eval

theorem local_left4 : localMap (-1 : K) ((2 / 3, 1 / 2), (3, -1 / 3), (-2, -3)) =
    ((-1, -2), (-2, 3), (1 / 2, 1 / 3)) := by local_eval

theorem local_right1 : localMap (-1 : K) ((1 / 2, 1), (2, 1 / 2), (1 / 2, 2)) =
    ((-1 / 2, 3 / 4), (-2, 3), (2 / 3, 1 / 3)) := by local_eval

theorem local_right2 : localMap (-1 : K) ((-1 / 2, 1 / 2), (2, 1), (2 / 3, 1 / 3)) =
    ((-5, 2 / 3), (1 / 5, -2 / 3), (1 / 2, -1 / 2)) := by local_eval

theorem local_right3 : localMap (-1 : K) ((-1, 1), (1 / 5, -2 / 3), (-2, 3)) =
    ((1 / 5, -4), (-1, -2 / 3), (1 / 2, 3)) := by local_eval

theorem local_right4 : localMap (-1 : K) ((1 / 5, -4), (-5, 2 / 3), (-1 / 2, 3 / 4)) =
    ((7, 3), (-1 / 7, 1), (2 / 3, 1 / 2)) := by local_eval

theorem domain_left1 : Domain (-1 : K) ((-1, 1), (-1 / 2, 1 / 2), (1 / 2, 1)) := by local_eval

theorem domain_left2 : Domain (-1 : K) ((5 / 2, 3 / 4), (2, 1), (2, 1 / 2)) := by local_eval

theorem domain_left3 : Domain (-1 : K) ((1 / 5, 1), (5 / 2, -3 / 2), (1 / 2, 2)) := by local_eval

theorem domain_left4 : Domain (-1 : K) ((2 / 3, 1 / 2), (3, -1 / 3), (-2, -3)) := by local_eval

theorem domain_right1 : Domain (-1 : K) ((1 / 2, 1), (2, 1 / 2), (1 / 2, 2)) := by local_eval

theorem domain_right2 : Domain (-1 : K) ((-1 / 2, 1 / 2), (2, 1), (2 / 3, 1 / 3)) := by
  local_eval

theorem domain_right3 : Domain (-1 : K) ((-1, 1), (1 / 5, -2 / 3), (-2, 3)) := by local_eval

theorem domain_right4 : Domain (-1 : K) ((1 / 5, -4), (-5, 2 / 3), (-1 / 2, 3 / 4)) := by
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

/-- The `a`-coordinate of the first slot is `2` on the left path and `7` on the right path. -/
theorem leftPath_ne_rightPath :
    leftPath (localMap (-1 : K)) (witness K) ≠ rightPath (localMap (-1 : K)) (witness K) := by
  rw [leftPath_witness, rightPath_witness]
  intro h
  have he : (2 : K) = 7 := congrArg (fun s : State (Label K) ↦ (s 0).1) h
  norm_num at he

/-- The explicit rational local map of the family `[[a, a - 1], [0, d]]` is not a
tetrahedron map. -/
theorem not_isTetrahedronMap : ¬ IsTetrahedronMap (localMap (-1 : K)) :=
  fun h ↦ leftPath_ne_rightPath K (h (witness K))

/-- The pointwise counterexample: at the witness state every one of the eight local
equations of the two paths has exactly one solution among all candidate outputs,
all blocks involved are invertible, and the two paths end at different states. -/
theorem witness_counterexample :
    PathsDomain (localMap (-1 : K)) (Domain (-1 : K)) (witness K) ∧
      (∀ q : Triple (Label K), Domain (-1 : K) q → ∀ q' : Triple (Label K),
        TrackT.LaxEmbeddingBridge.LocalEquation (block (-1 : K)) q q' ↔
          q' = localMap (-1 : K) q) ∧
      leftPath (localMap (-1 : K)) (witness K) ≠ rightPath (localMap (-1 : K)) (witness K) :=
  ⟨pathsDomain_witness K, fun q hq q' ↦ local_iff (neg_ne_zero.mpr one_ne_zero) q hq q',
    leftPath_ne_rightPath K⟩

end IntegrableSystems.Simplex.TGL2Algebraic
