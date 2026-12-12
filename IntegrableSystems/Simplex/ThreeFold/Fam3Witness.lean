module

public import IntegrableSystems.Simplex.ThreeFold.Fam3Generic

/-!
# The 3-fold cylinder over `X₁` (`a d = d + c - 2 c d`, `b` free) fails TE generically

Whereas the surface `X₁ = {[[a, 0], [c, d]] : a d = d + c - 2 c d}` inside `{b = 0}` is birational
and **satisfies** the tetrahedron equation (`GaugeClass7.Tri.sRigid_counterexample`), freeing the
upper-right entry `b` produces a birational 3-fold (Family 3 at `g = 1, e = -2`) whose tetrahedron
paths **differ generically**!

Witness state in the `(t, b, d)` chart:
    (1, -2, 1), (1, -1, 2), (-1, 1, -2), (-1/2, 1, 2), (-1, -2, 2), (-1, -1/2, 1).

All eight local steps lie in `Domain 1 (-2)`, and slot `0` ends at `(3, -1/3, 2/3)` on the left
path versus `(45/263, -77/45, 154/45)` on the right path.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.Fam3

open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TGL2Algebraic
open IntegrableSystems.Simplex.TGL2Birational (coordState)

variable (K : Type*) [Field K]

def witness : State (Label K) :=
  ![(1, -2, 1), (1, -1, 2), (-1, 1, -2), (-1 / 2, 1, 2), (-1, -2, 2), (-1, -1 / 2, 1)]

def left1 : State (Label K) :=
  ![(97 / 31, -32 / 97, 64 / 97), (17 / 16, 0, 32 / 17), (-5 / 2, 97 / 32, -17 / 8),
    (-1 / 2, 1, 2), (-1, -2, 2), (-1, -1 / 2, 1)]

def left2 : State (Label K) :=
  ![(3, -1 / 3, 2 / 3), (17 / 16, 0, 32 / 17), (-5 / 2, 97 / 32, -17 / 8),
    (-159 / 31, -32 / 159, 128 / 159), (-16 / 97, -3, 159 / 32), (-1, -1 / 2, 1)]

def left3 : State (Label K) :=
  ![(3, -1 / 3, 2 / 3), (0, -128 / 111, 256 / 37), (-5 / 2, 97 / 32, -17 / 8),
    (3, -2 / 3, 2), (-16 / 97, -3, 159 / 32), (-159 / 68, -37 / 636, 64 / 159)]

def left4 : State (Label K) :=
  ![(3, -1 / 3, 2 / 3), (0, -128 / 111, 256 / 37), (-416 / 213, 6 / 13, -37 / 832),
    (3, -2 / 3, 2), (189 / 8, -71 / 126, -8 / 189), (1 / 2, 117 / 2, -189 / 4)]

def right1 : State (Label K) :=
  ![(1, -2, 1), (1, -1, 2), (0, 4, -3), (-1 / 2, 1, 2), (-5, 2, -6 / 5), (0, 1 / 3, -5 / 3)]

def right2 : State (Label K) :=
  ![(1, -2, 1), (-212 / 205, -21 / 53, 14 / 53), (0, 4, -3), (-122 / 7, -205 / 183, 35 / 183),
    (-5, 2, -6 / 5), (1 / 2, 159 / 7, -122 / 7)]

def right3 : State (Label K) :=
  ![(45 / 263, -451 / 27, 154 / 45), (-212 / 205, -21 / 53, 14 / 53), (0, 4, -3),
    (-1257 / 77, 526 / 1257, -154 / 419), (61 / 7, 45 / 671, 419 / 671), (1 / 2, 159 / 7, -122 / 7)]

def right4 : State (Label K) :=
  ![(45 / 263, -77 / 45, 154 / 45), (0, 263 / 224, -33 / 16), (2332 / 135, 135 / 583, 224 / 583),
    (-1257 / 77, 526 / 1257, -154 / 419), (61 / 7, 45 / 671, 419 / 671), (1 / 2, 159 / 7, -122 / 7)]

variable [CharZero K]

local macro "fam3_eval" : tactic =>
  `(tactic| (simp only [localMap, solve, reverse, alpha, Domain, Entries.guard, Entries.Au,
    Entries.Bv, Entries.Cw, Entries.H, Entries.N1, Entries.N2, Entries.N3, Entries.N, Entries.Δ,
    Entries.E, Entries.Km, Entries.T, Entries.P, Entries.det, Prod.mk.injEq]; norm_num))

theorem local_left1 :
    localMap (1 : K) (-2) ((1, -2, 1), (1, -1, 2), (-1, 1, -2)) =
      ((97 / 31, -32 / 97, 64 / 97), (17 / 16, 0, 32 / 17), (-5 / 2, 97 / 32, -17 / 8)) := by
  fam3_eval

theorem local_left2 :
    localMap (1 : K) (-2) ((97 / 31, -32 / 97, 64 / 97), (-1 / 2, 1, 2), (-1, -2, 2)) =
      ((3, -1 / 3, 2 / 3), (-159 / 31, -32 / 159, 128 / 159), (-16 / 97, -3, 159 / 32)) := by
  fam3_eval

theorem local_left3 :
    localMap (1 : K) (-2) ((17 / 16, 0, 32 / 17), (-159 / 31, -32 / 159, 128 / 159), (-1, -1 / 2, 1)) =
      ((0, -128 / 111, 256 / 37), (3, -2 / 3, 2), (-159 / 68, -37 / 636, 64 / 159)) := by
  fam3_eval

theorem local_left4 :
    localMap (1 : K) (-2) ((-5 / 2, 97 / 32, -17 / 8), (-16 / 97, -3, 159 / 32),
      (-159 / 68, -37 / 636, 64 / 159)) =
      ((-416 / 213, 6 / 13, -37 / 832), (189 / 8, -71 / 126, -8 / 189), (1 / 2, 117 / 2, -189 / 4)) := by
  fam3_eval

theorem local_right1 :
    localMap (1 : K) (-2) ((-1, 1, -2), (-1, -2, 2), (-1, -1 / 2, 1)) =
      ((0, 4, -3), (-5, 2, -6 / 5), (0, 1 / 3, -5 / 3)) := by fam3_eval

theorem local_right2 :
    localMap (1 : K) (-2) ((1, -1, 2), (-1 / 2, 1, 2), (0, 1 / 3, -5 / 3)) =
      ((-212 / 205, -21 / 53, 14 / 53), (-122 / 7, -205 / 183, 35 / 183),
        (1 / 2, 159 / 7, -122 / 7)) := by fam3_eval

theorem local_right3 :
    localMap (1 : K) (-2) ((1, -2, 1), (-122 / 7, -205 / 183, 35 / 183), (-5, 2, -6 / 5)) =
      ((45 / 263, -451 / 27, 154 / 45), (-1257 / 77, 526 / 1257, -154 / 419),
        (61 / 7, 45 / 671, 419 / 671)) := by fam3_eval

theorem local_right4 :
    localMap (1 : K) (-2) ((45 / 263, -451 / 27, 154 / 45), (-212 / 205, -21 / 53, 14 / 53),
      (0, 4, -3)) =
      ((45 / 263, -77 / 45, 154 / 45), (0, 263 / 224, -33 / 16),
        (2332 / 135, 135 / 583, 224 / 583)) := by fam3_eval

theorem domain_left1 : Domain (1 : K) (-2) ((1, -2, 1), (1, -1, 2), (-1, 1, -2)) := by fam3_eval

theorem domain_left2 :
    Domain (1 : K) (-2) ((97 / 31, -32 / 97, 64 / 97), (-1 / 2, 1, 2), (-1, -2, 2)) := by fam3_eval

theorem domain_left3 :
    Domain (1 : K) (-2) ((17 / 16, 0, 32 / 17), (-159 / 31, -32 / 159, 128 / 159), (-1, -1 / 2, 1)) := by
  fam3_eval

theorem domain_left4 :
    Domain (1 : K) (-2) ((-5 / 2, 97 / 32, -17 / 8), (-16 / 97, -3, 159 / 32),
      (-159 / 68, -37 / 636, 64 / 159)) := by fam3_eval

theorem domain_right1 : Domain (1 : K) (-2) ((-1, 1, -2), (-1, -2, 2), (-1, -1 / 2, 1)) := by
  fam3_eval

theorem domain_right2 : Domain (1 : K) (-2) ((1, -1, 2), (-1 / 2, 1, 2), (0, 1 / 3, -5 / 3)) := by
  fam3_eval

theorem domain_right3 :
    Domain (1 : K) (-2) ((1, -2, 1), (-122 / 7, -205 / 183, 35 / 183), (-5, 2, -6 / 5)) := by
  fam3_eval

theorem domain_right4 :
    Domain (1 : K) (-2) ((45 / 263, -451 / 27, 154 / 45), (-212 / 205, -21 / 53, 14 / 53),
      (0, 4, -3)) := by fam3_eval

theorem step_left1 : step₁₂₃ (localMap (1 : K) (-2)) (witness K) = left1 K := by
  rw [step₁₂₃, onTriple_eq _ 0 1 2 _ _ _ _ (local_left1 K)]; funext i; fin_cases i <;> rfl
theorem step_left2 : step₁₂₄ (localMap (1 : K) (-2)) (left1 K) = left2 K := by
  rw [step₁₂₄, onTriple_eq _ 0 3 4 _ _ _ _ (local_left2 K)]; funext i; fin_cases i <;> rfl
theorem step_left3 : step₁₃₄ (localMap (1 : K) (-2)) (left2 K) = left3 K := by
  rw [step₁₃₄, onTriple_eq _ 1 3 5 _ _ _ _ (local_left3 K)]; funext i; fin_cases i <;> rfl
theorem step_left4 : step₂₃₄ (localMap (1 : K) (-2)) (left3 K) = left4 K := by
  rw [step₂₃₄, onTriple_eq _ 2 4 5 _ _ _ _ (local_left4 K)]; funext i; fin_cases i <;> rfl

theorem step_right1 : step₂₃₄ (localMap (1 : K) (-2)) (witness K) = right1 K := by
  rw [step₂₃₄, onTriple_eq _ 2 4 5 _ _ _ _ (local_right1 K)]; funext i; fin_cases i <;> rfl
theorem step_right2 : step₁₃₄ (localMap (1 : K) (-2)) (right1 K) = right2 K := by
  rw [step₁₃₄, onTriple_eq _ 1 3 5 _ _ _ _ (local_right2 K)]; funext i; fin_cases i <;> rfl
theorem step_right3 : step₁₂₄ (localMap (1 : K) (-2)) (right2 K) = right3 K := by
  rw [step₁₂₄, onTriple_eq _ 0 3 4 _ _ _ _ (local_right3 K)]; funext i; fin_cases i <;> rfl
theorem step_right4 : step₁₂₃ (localMap (1 : K) (-2)) (right3 K) = right4 K := by
  rw [step₁₂₃, onTriple_eq _ 0 1 2 _ _ _ _ (local_right4 K)]; funext i; fin_cases i <;> rfl

theorem leftPath_witness : leftPath (localMap (1 : K) (-2)) (witness K) = left4 K := by
  simp only [leftPath, step_left1, step_left2, step_left3, step_left4]

theorem rightPath_witness : rightPath (localMap (1 : K) (-2)) (witness K) = right4 K := by
  simp only [rightPath, step_right1, step_right2, step_right3, step_right4]

theorem pathsDomain_witness :
    PathsDomain (localMap (1 : K) (-2)) (Domain (1 : K) (-2)) (witness K) := by
  rw [pathsDomain_iff, step_left1, step_left2, step_left3, step_right1, step_right2, step_right3]
  exact ⟨⟨domain_left1 K, domain_left2 K, domain_left3 K, domain_left4 K⟩,
    domain_right1 K, domain_right2 K, domain_right3 K, domain_right4 K⟩

theorem leftPath_ne_rightPath :
    leftPath (localMap (1 : K) (-2)) (witness K) ≠ rightPath (localMap (1 : K) (-2)) (witness K) := by
  rw [leftPath_witness, rightPath_witness]
  intro h
  have h0 : (left4 K 0).1 = (right4 K 0).1 := congrArg (fun s ↦ (s 0).1) h
  simp only [left4, right4, Matrix.cons_val_zero] at h0
  norm_num at h0

def witnessCoord : Fin 6 × Fin 3 → K :=
  fun i ↦
    ![![1, -2, 1], ![1, -1, 2], ![-1, 1, -2], ![-1 / 2, 1, 2], ![-1, -2, 2], ![-1, -1 / 2, 1]]
      i.1 i.2

omit [CharZero K] in
theorem coordState_witnessCoord : coordState (witnessCoord K) = witness K := by
  funext i; fin_cases i <;> rfl

/-- **Generic tetrahedron failure for the `X₁`-cylinder `a d = d + c - 2 c d` (`b` free).** -/
theorem generically_discrepancy :
    Generically fun x : Fin 6 × Fin 3 → K ↦
      PathsDomain (localMap (1 : K) (-2)) (Domain (1 : K) (-2)) (coordState x) ∧
      leftPath (localMap (1 : K) (-2)) (coordState x) ≠
        rightPath (localMap (1 : K) (-2)) (coordState x) := by
  have h1 : (1 : K) ≠ 0 := one_ne_zero
  have hnear := (rationalLocal (Fin 6 × Fin 3) (-2 : K) h1).nearAt_discrepancy
    (ratState_coordState' (-2 : K) h1 (witnessCoord K))
    (by rw [coordState_witnessCoord]; exact pathsDomain_witness K)
    (by rw [coordState_witnessCoord]; exact leftPath_ne_rightPath K)
  exact hnear.generically

theorem not_generically_tetrahedron :
    ¬ Generically fun x : Fin 6 × Fin 3 → K ↦
      leftPath (localMap (1 : K) (-2)) (coordState x) =
        rightPath (localMap (1 : K) (-2)) (coordState x) :=
  Generically.not_of_not ((generically_discrepancy K).mono fun _ h ↦ h.2)

end IntegrableSystems.Simplex.ThreeFold.Fam3
