module

public import IntegrableSystems.Simplex.ThreeFold.Fam4Generic

/-!
# Family 4 (`a d + b c + b d + c d = 0`) fails `GL₂`-TE and `PGL₂`-TE generically

Over every field `K` of characteristic zero, at `(β, γ, δ) = (1, 1, 1)`, the six labels `(p, c, d)`

    (1/2, -1/2, 1), (2, -1, 1/2), (2, 1/2, -1), (1, -1/2, 1/2), (-2, 1, 1/2), (1, 1, -1)

form a state at which all eight local steps of both tetrahedron paths lie in `Domain 1 1 1`, and:
* **Slot `0` differs by a pure scalar** (`p = -2` on both paths, `c/d = -3` on both paths, ratio
  `-35793 / 540722`), illustrating `slot0_scalar_of_projRightRigidAt`.
* **Slot `1` differs non-scalarly** (`p = -1/7` on the left path vs `p = 77246 / 35793` on the
  right path), directly refuting projective `PGL₂`-TE as well as `GL₂`-TE!
* `generically_discrepancy`, `not_generically_tetrahedron`: generic `GL₂`-TE failure.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.Fam4

open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TGL2Algebraic
open IntegrableSystems.Simplex.TGL2Birational (coordState)

variable (K : Type*) [Field K]

def witness : State (Label K) :=
  ![(1 / 2, -1 / 2, 1), (2, -1, 1 / 2), (2, 1 / 2, -1), (1, -1 / 2, 1 / 2), (-2, 1, 1 / 2),
    (1, 1, -1)]

def left1 : State (Label K) :=
  ![(-6, -1 / 4, 1 / 8), (-5, 0, -1 / 5), (-6 / 5, -5, 5 / 2), (1, -1 / 2, 1 / 2), (-2, 1, 1 / 2),
    (1, 1, -1)]

def left2 : State (Label K) :=
  ![(-2, 12, -4), (-5, 0, -1 / 5), (-6 / 5, -5, 5 / 2), (-1 / 14, -1 / 8, -5 / 2),
    (-5 / 7, -1 / 8, -1 / 10), (1, 1, -1)]

def left3 : State (Label K) :=
  ![(-2, 12, -4), (-1 / 7, -416 / 1265, -208 / 253), (-6 / 5, -5, 5 / 2),
    (759 / 416, -1 / 8, -15 / 1012), (-5 / 7, -1 / 8, -1 / 10), (3 / 104, 253 / 50, -506 / 3)]

def left4 : State (Label K) :=
  ![(-2, 12, -4), (-1 / 7, -416 / 1265, -208 / 253), (-468 / 1771, -61479 / 487900, -8604783 / 25370800),
    (759 / 416, -1 / 8, -15 / 1012), (-34850 / 88803, 253 / 15, -2868261 / 87125),
    (-2, 17425 / 11337, -17425 / 34011)]

def right1 : State (Label K) :=
  ![(1 / 2, -1 / 2, 1), (2, -1, 1 / 2), (-3, -1 / 10, 1 / 10), (1, -1 / 2, 1 / 2), (-25, 0, 2 / 5),
    (-6, 5 / 2, -5 / 4)]

def right2 : State (Label K) :=
  ![(1 / 2, -1 / 2, 1), (1 / 5, 100 / 21, -80 / 3), (-3, -1 / 10, 1 / 10), (-3 / 10, -5 / 4, -35 / 3),
    (-25, 0, 2 / 5), (-2, -9 / 56, 3 / 56)]

def right3 : State (Label K) :=
  ![(-3 / 20, -834 / 355, -6672 / 355), (1 / 5, 100 / 21, -80 / 3), (-3, -1 / 10, 1 / 10),
    (1065 / 278, -1 / 8, -18 / 355), (-6 / 139, 355 / 72, 2485 / 27), (-2, -9 / 56, 3 / 56)]

def right4 : State (Label K) :=
  ![(-2, -214758 / 270361, 71586 / 270361), (77246 / 35793, -278 / 1775, 30024 / 38623),
    (-15012 / 3977, 154492 / 37275, -38623 / 11259), (1065 / 278, -1 / 8, -18 / 355),
    (-6 / 139, 355 / 72, 2485 / 27), (-2, -9 / 56, 3 / 56)]

variable [CharZero K]

local macro "fam4_eval" : tactic =>
  `(tactic| (simp only [localMap, solve, reverse, alpha, Domain, Entries.guard, Entries.Su,
    Entries.Sw, Entries.Sv, Entries.Q4, Entries.N, Entries.Δ, Entries.E, Entries.Km, Entries.T,
    Entries.P, Entries.det, Prod.mk.injEq]; norm_num))

theorem local_left1 :
    localMap (1 : K) 1 1 ((1 / 2, -1 / 2, 1), (2, -1, 1 / 2), (2, 1 / 2, -1)) =
      ((-6, -1 / 4, 1 / 8), (-5, 0, -1 / 5), (-6 / 5, -5, 5 / 2)) := by fam4_eval

theorem local_left2 :
    localMap (1 : K) 1 1 ((-6, -1 / 4, 1 / 8), (1, -1 / 2, 1 / 2), (-2, 1, 1 / 2)) =
      ((-2, 12, -4), (-1 / 14, -1 / 8, -5 / 2), (-5 / 7, -1 / 8, -1 / 10)) := by fam4_eval

theorem local_left3 :
    localMap (1 : K) 1 1 ((-5, 0, -1 / 5), (-1 / 14, -1 / 8, -5 / 2), (1, 1, -1)) =
      ((-1 / 7, -416 / 1265, -208 / 253), (759 / 416, -1 / 8, -15 / 1012),
        (3 / 104, 253 / 50, -506 / 3)) := by fam4_eval

theorem local_left4 :
    localMap (1 : K) 1 1 ((-6 / 5, -5, 5 / 2), (-5 / 7, -1 / 8, -1 / 10), (3 / 104, 253 / 50, -506 / 3)) =
      ((-468 / 1771, -61479 / 487900, -8604783 / 25370800),
        (-34850 / 88803, 253 / 15, -2868261 / 87125), (-2, 17425 / 11337, -17425 / 34011)) := by
  fam4_eval

theorem local_right1 :
    localMap (1 : K) 1 1 ((2, 1 / 2, -1), (-2, 1, 1 / 2), (1, 1, -1)) =
      ((-3, -1 / 10, 1 / 10), (-25, 0, 2 / 5), (-6, 5 / 2, -5 / 4)) := by fam4_eval

theorem local_right2 :
    localMap (1 : K) 1 1 ((2, -1, 1 / 2), (1, -1 / 2, 1 / 2), (-6, 5 / 2, -5 / 4)) =
      ((1 / 5, 100 / 21, -80 / 3), (-3 / 10, -5 / 4, -35 / 3), (-2, -9 / 56, 3 / 56)) := by
  fam4_eval

theorem local_right3 :
    localMap (1 : K) 1 1 ((1 / 2, -1 / 2, 1), (-3 / 10, -5 / 4, -35 / 3), (-25, 0, 2 / 5)) =
      ((-3 / 20, -834 / 355, -6672 / 355), (1065 / 278, -1 / 8, -18 / 355),
        (-6 / 139, 355 / 72, 2485 / 27)) := by fam4_eval

theorem local_right4 :
    localMap (1 : K) 1 1 ((-3 / 20, -834 / 355, -6672 / 355), (1 / 5, 100 / 21, -80 / 3),
      (-3, -1 / 10, 1 / 10)) =
      ((-2, -214758 / 270361, 71586 / 270361), (77246 / 35793, -278 / 1775, 30024 / 38623),
        (-15012 / 3977, 154492 / 37275, -38623 / 11259)) := by fam4_eval

theorem domain_left1 : Domain (1 : K) 1 1 ((1 / 2, -1 / 2, 1), (2, -1, 1 / 2), (2, 1 / 2, -1)) := by
  fam4_eval

theorem domain_left2 : Domain (1 : K) 1 1 ((-6, -1 / 4, 1 / 8), (1, -1 / 2, 1 / 2), (-2, 1, 1 / 2)) := by
  fam4_eval

theorem domain_left3 : Domain (1 : K) 1 1 ((-5, 0, -1 / 5), (-1 / 14, -1 / 8, -5 / 2), (1, 1, -1)) := by
  fam4_eval

theorem domain_left4 :
    Domain (1 : K) 1 1 ((-6 / 5, -5, 5 / 2), (-5 / 7, -1 / 8, -1 / 10), (3 / 104, 253 / 50, -506 / 3)) := by
  fam4_eval

theorem domain_right1 : Domain (1 : K) 1 1 ((2, 1 / 2, -1), (-2, 1, 1 / 2), (1, 1, -1)) := by
  fam4_eval

theorem domain_right2 : Domain (1 : K) 1 1 ((2, -1, 1 / 2), (1, -1 / 2, 1 / 2), (-6, 5 / 2, -5 / 4)) := by
  fam4_eval

theorem domain_right3 :
    Domain (1 : K) 1 1 ((1 / 2, -1 / 2, 1), (-3 / 10, -5 / 4, -35 / 3), (-25, 0, 2 / 5)) := by
  fam4_eval

theorem domain_right4 :
    Domain (1 : K) 1 1 ((-3 / 20, -834 / 355, -6672 / 355), (1 / 5, 100 / 21, -80 / 3),
      (-3, -1 / 10, 1 / 10)) := by fam4_eval

theorem step_left1 : step₁₂₃ (localMap (1 : K) 1 1) (witness K) = left1 K := by
  rw [step₁₂₃, onTriple_eq _ 0 1 2 _ _ _ _ (local_left1 K)]; funext i; fin_cases i <;> rfl
theorem step_left2 : step₁₂₄ (localMap (1 : K) 1 1) (left1 K) = left2 K := by
  rw [step₁₂₄, onTriple_eq _ 0 3 4 _ _ _ _ (local_left2 K)]; funext i; fin_cases i <;> rfl
theorem step_left3 : step₁₃₄ (localMap (1 : K) 1 1) (left2 K) = left3 K := by
  rw [step₁₃₄, onTriple_eq _ 1 3 5 _ _ _ _ (local_left3 K)]; funext i; fin_cases i <;> rfl
theorem step_left4 : step₂₃₄ (localMap (1 : K) 1 1) (left3 K) = left4 K := by
  rw [step₂₃₄, onTriple_eq _ 2 4 5 _ _ _ _ (local_left4 K)]; funext i; fin_cases i <;> rfl

theorem step_right1 : step₂₃₄ (localMap (1 : K) 1 1) (witness K) = right1 K := by
  rw [step₂₃₄, onTriple_eq _ 2 4 5 _ _ _ _ (local_right1 K)]; funext i; fin_cases i <;> rfl
theorem step_right2 : step₁₃₄ (localMap (1 : K) 1 1) (right1 K) = right2 K := by
  rw [step₁₃₄, onTriple_eq _ 1 3 5 _ _ _ _ (local_right2 K)]; funext i; fin_cases i <;> rfl
theorem step_right3 : step₁₂₄ (localMap (1 : K) 1 1) (right2 K) = right3 K := by
  rw [step₁₂₄, onTriple_eq _ 0 3 4 _ _ _ _ (local_right3 K)]; funext i; fin_cases i <;> rfl
theorem step_right4 : step₁₂₃ (localMap (1 : K) 1 1) (right3 K) = right4 K := by
  rw [step₁₂₃, onTriple_eq _ 0 1 2 _ _ _ _ (local_right4 K)]; funext i; fin_cases i <;> rfl

theorem leftPath_witness : leftPath (localMap (1 : K) 1 1) (witness K) = left4 K := by
  simp only [leftPath, step_left1, step_left2, step_left3, step_left4]

theorem rightPath_witness : rightPath (localMap (1 : K) 1 1) (witness K) = right4 K := by
  simp only [rightPath, step_right1, step_right2, step_right3, step_right4]

theorem pathsDomain_witness : PathsDomain (localMap (1 : K) 1 1) (Domain (1 : K) 1 1) (witness K) := by
  rw [pathsDomain_iff, step_left1, step_left2, step_left3, step_right1, step_right2, step_right3]
  exact ⟨⟨domain_left1 K, domain_left2 K, domain_left3 K, domain_left4 K⟩,
    domain_right1 K, domain_right2 K, domain_right3 K, domain_right4 K⟩

theorem leftPath_ne_rightPath :
    leftPath (localMap (1 : K) 1 1) (witness K) ≠ rightPath (localMap (1 : K) 1 1) (witness K) := by
  rw [leftPath_witness, rightPath_witness]
  intro h
  have h1 : (left4 K 1).1 = (right4 K 1).1 := congrArg (fun s ↦ (s 1).1) h
  simp only [left4, right4, Matrix.cons_val_one] at h1
  norm_num at h1

/-- Slot `1` of the two endpoints is NOT even a scalar multiple (refuting `PGL₂`-TE on Family 4!). -/
theorem slot1_not_scalar :
    ∀ l : K, block (1 : K) 1 1 (rightPath (localMap (1 : K) 1 1) (witness K) 1) ≠
      l • block (1 : K) 1 1 (leftPath (localMap (1 : K) 1 1) (witness K) 1) := by
  intro l h
  rw [leftPath_witness, rightPath_witness] at h
  have h01 := congrFun (congrFun h 0) 1
  have h11 := congrFun (congrFun h 1) 1
  simp only [left4, right4, block, Matrix.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply] at h01 h11
  have hl : l = (30024 / 38623 : K) / (-208 / 253) := by
    have hne : (-208 / 253 : K) ≠ 0 := by norm_num
    exact eq_div_of_mul_eq hne h11.symm
  rw [hl] at h01
  norm_num at h01

def witnessCoord : Fin 6 × Fin 3 → K :=
  fun i ↦
    ![![1 / 2, -1 / 2, 1], ![2, -1, 1 / 2], ![2, 1 / 2, -1], ![1, -1 / 2, 1 / 2],
      ![-2, 1, 1 / 2], ![1, 1, -1]] i.1 i.2

omit [CharZero K] in
theorem coordState_witnessCoord : coordState (witnessCoord K) = witness K := by
  funext i; fin_cases i <;> rfl

/-- **Generic tetrahedron failure for Family 4 at `(1, 1, 1)`.** -/
theorem generically_discrepancy :
    Generically fun x : Fin 6 × Fin 3 → K ↦
      PathsDomain (localMap (1 : K) 1 1) (Domain (1 : K) 1 1) (coordState x) ∧
      leftPath (localMap (1 : K) 1 1) (coordState x) ≠
        rightPath (localMap (1 : K) 1 1) (coordState x) := by
  have h1 : (1 : K) ≠ 0 := one_ne_zero
  have hnear := (rationalLocal (Fin 6 × Fin 3) (1 : K) h1 h1).nearAt_discrepancy
    (ratState_coordState' (1 : K) h1 h1 (witnessCoord K))
    (by rw [coordState_witnessCoord]; exact pathsDomain_witness K)
    (by rw [coordState_witnessCoord]; exact leftPath_ne_rightPath K)
  exact hnear.generically

theorem not_generically_tetrahedron :
    ¬ Generically fun x : Fin 6 × Fin 3 → K ↦
      leftPath (localMap (1 : K) 1 1) (coordState x) =
        rightPath (localMap (1 : K) 1 1) (coordState x) :=
  Generically.not_of_not ((generically_discrepancy K).mono fun _ h ↦ h.2)

end IntegrableSystems.Simplex.ThreeFold.Fam4
