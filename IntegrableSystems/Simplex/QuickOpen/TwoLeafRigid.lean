module

public import IntegrableSystems.Simplex.QuickOpen.TwoLeaf
public import IntegrableSystems.Simplex.QuickOpen.HypNonrigid

/-!
# The two-leaf family is rigid on neither side

Notation of `TwoLeaf`: labels `Lab K = Bool × (K × K)`, blocks `blk`, variety
`X K = {(d - 1) (d - 2) = 0, det = d + 1}`. Assume `2 ≠ 0` and `3 ≠ 0` in `K`.

*Relation sets.* `rightRel x` is the set of `(α, β) ∈ Kˣ × Kˣ` with `blk x · diag(α, β)` in the
family; `leftRel x` is the same with `diag(α, β) · blk x`. Both are equal to

    {(1, 1), jump x.1},   jump = (3/4, 2) on the leaf d = 1,   jump = (4/3, 1/2) on the leaf d = 2

(`rightRel_eq`, `leftRel_eq`). The element `jump` moves a point to the other leaf: right
multiplication by `diag(α, β)` multiplies `d` by `β` and `det` by `α β`. So the relation sets

* have two elements (`jump_ne_one`), hence are finite (`rightRel_finite`, `leftRel_finite`);
* depend only on the leaf (`rightRel_eq_of_leaf`, `leftRel_eq_of_leaf`);
* are not subgroups of `Kˣ × Kˣ`, because `jump · jump` is not in them
  (`rightRel_not_subgroup`, `leftRel_not_subgroup`).

*No rigid point* (`not_rightRigidAt`, `not_leftRigidAt` for the labels; `not_rightRigidAt_X`,
`not_leftRigidAt_X` for the inclusion `X K → M₂(K)`): every point is neither right rigid nor left
rigid in the sense of `GaugeClass3.RightRigidAt`, `GaugeClass3.LeftRigidAt`.

*Each leaf is rigid* (`rightRigid_of_leaf`, `leftRigid_of_leaf`): a relation between two labels of
the same leaf is trivial.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.QuickOpen.TwoLeaf

open Matrix
open IntegrableSystems.Simplex.GaugeClass (dg)
open IntegrableSystems.Simplex.GaugeClass3 (RightRigidAt LeftRigidAt)

variable {K : Type*} [Field K]

theorem four_ne_zero_of (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  have h : (4 : K) = 2 * 2 := by norm_num
  rw [h]
  exact mul_ne_zero h2 h2

variable (K) in
/-- The first coordinate of the nontrivial relation of a leaf. -/
def jumpA (ℓ : Bool) : K := cond ℓ (4 / 3) (3 / 4)

variable (K) in
/-- The second coordinate of the nontrivial relation of a leaf. -/
def jumpB (ℓ : Bool) : K := cond ℓ (1 / 2) 2

@[simp] theorem jumpA_false : jumpA K false = 3 / 4 := rfl
@[simp] theorem jumpA_true : jumpA K true = 4 / 3 := rfl
@[simp] theorem jumpB_false : jumpB K false = 2 := rfl
@[simp] theorem jumpB_true : jumpB K true = 1 / 2 := rfl

theorem jumpA_ne_zero (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (ℓ : Bool) : jumpA K ℓ ≠ 0 := by
  cases ℓ
  · exact div_ne_zero h3 (four_ne_zero_of h2)
  · exact div_ne_zero (four_ne_zero_of h2) h3

theorem jumpB_ne_zero (h2 : (2 : K) ≠ 0) (ℓ : Bool) : jumpB K ℓ ≠ 0 := by
  cases ℓ
  · exact h2
  · exact div_ne_zero one_ne_zero h2

theorem jumpB_ne_one (h2 : (2 : K) ≠ 0) (ℓ : Bool) : jumpB K ℓ ≠ 1 := by
  cases ℓ
  · intro h
    rw [jumpB_false] at h
    exact one_ne_zero (by linear_combination h : (1 : K) = 0)
  · intro h
    rw [jumpB_true, div_eq_iff h2] at h
    exact one_ne_zero (by linear_combination -h : (1 : K) = 0)

theorem jumpB_mul_self_ne_one (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (ℓ : Bool) :
    jumpB K ℓ * jumpB K ℓ ≠ 1 := by
  cases ℓ
  · intro h
    rw [jumpB_false] at h
    exact h3 (by linear_combination h)
  · intro h
    rw [jumpB_true] at h
    field_simp at h
    exact h3 (by linear_combination -h)

/-! ### Relations between two labels -/

/-- A right relation `blk y = blk x · diag(α, β)` is trivial if `x`, `y` are on the same leaf, and
is the jump of the leaf of `x` otherwise. -/
theorem right_rel_cases (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {x y : Lab K} {α β : K}
    (h : blk y = blk x * dg α β) :
    (y.1 = x.1 ∧ α = 1 ∧ β = 1) ∨ (y.1 = !x.1 ∧ α = jumpA K x.1 ∧ β = jumpB K x.1) := by
  have h4 := four_ne_zero_of h2
  have h11 := congrArg (fun M ↦ M 1 1) h
  have hdet := congrArg Matrix.det h
  simp only [GaugeClass.mul_dg_apply_one, blk_one_one] at h11
  rw [Matrix.det_mul, blk_det h2, blk_det h2, GaugeClass.det_dg] at hdet
  obtain ⟨ℓ, l⟩ := x
  obtain ⟨m, l'⟩ := y
  cases ℓ <;> cases m <;> simp only [del_false, del_true] at h11 hdet
  · have hβ : β = 1 := by linear_combination -h11
    subst hβ
    exact Or.inl ⟨rfl, mul_left_cancel₀ h2 (by linear_combination -hdet), rfl⟩
  · have hβ : β = 2 := by linear_combination -h11
    subst hβ
    refine Or.inr ⟨rfl, ?_, rfl⟩
    rw [jumpA_false, eq_div_iff h4]
    linear_combination -hdet
  · refine Or.inr ⟨rfl, ?_, ?_⟩
    · rw [jumpA_true, eq_div_iff h3]
      linear_combination -2 * hdet + 3 * α * h11
    · rw [jumpB_true, eq_div_iff h2]
      linear_combination -h11
  · have hβ : β = 1 := mul_left_cancel₀ h2 (by linear_combination -h11)
    subst hβ
    exact Or.inl ⟨rfl, mul_left_cancel₀ h3 (by linear_combination -hdet), rfl⟩

theorem dg_transpose (a b : K) : (dg a b)ᵀ = dg a b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dg]

/-- A left relation `blk y = diag(α, β) · blk x` is trivial if `x`, `y` are on the same leaf, and
is the jump of the leaf of `x` otherwise. -/
theorem left_rel_cases (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {x y : Lab K} {α β : K}
    (h : blk y = dg α β * blk x) :
    (y.1 = x.1 ∧ α = 1 ∧ β = 1) ∨ (y.1 = !x.1 ∧ α = jumpA K x.1 ∧ β = jumpB K x.1) := by
  have ht : blk (swapLab y) = blk (swapLab x) * dg α β := by
    rw [blk_swapLab, blk_swapLab, h, Matrix.transpose_mul, dg_transpose]
  have key := right_rel_cases h2 h3 ht
  exact key

/-- The label on the other leaf reached by the right jump. -/
def rightJump (x : Lab K) : Lab K := (!x.1, (x.2.1 * jumpB K x.1, x.2.2 * jumpA K x.1))

/-- The label on the other leaf reached by the left jump. -/
def leftJump (x : Lab K) : Lab K := (!x.1, (x.2.1 * jumpA K x.1, x.2.2 * jumpB K x.1))

theorem blk_rightJump (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (x : Lab K) :
    blk (rightJump x) = blk x * dg (jumpA K x.1) (jumpB K x.1) := by
  have h4 := four_ne_zero_of h2
  obtain ⟨ℓ, b, c⟩ := x
  cases ℓ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [blk, gblock, rightJump, dg] <;> field_simp <;> ring

theorem blk_leftJump (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (x : Lab K) :
    blk (leftJump x) = dg (jumpA K x.1) (jumpB K x.1) * blk x := by
  have h4 := four_ne_zero_of h2
  obtain ⟨ℓ, b, c⟩ := x
  cases ℓ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [blk, gblock, leftJump, dg] <;> field_simp <;> ring

/-! ### The relation sets -/

/-- The right relation set of a label: all `(α, β)` with `blk x · diag(α, β)` in the family. -/
def rightRel (x : Lab K) : Set (Kˣ × Kˣ) := {g | ∃ y, blk y = blk x * dg (g.1 : K) (g.2 : K)}

/-- The left relation set of a label: all `(α, β)` with `diag(α, β) · blk x` in the family. -/
def leftRel (x : Lab K) : Set (Kˣ × Kˣ) := {g | ∃ y, blk y = dg (g.1 : K) (g.2 : K) * blk x}

/-- The nontrivial relation of a leaf: `(3/4, 2)` on the leaf `d = 1`, `(4/3, 1/2)` on the leaf
`d = 2`. -/
def jump (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (ℓ : Bool) : Kˣ × Kˣ :=
  (Units.mk0 (jumpA K ℓ) (jumpA_ne_zero h2 h3 ℓ), Units.mk0 (jumpB K ℓ) (jumpB_ne_zero h2 ℓ))

theorem jump_ne_one (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (ℓ : Bool) : jump h2 h3 ℓ ≠ 1 := by
  intro h
  have hb := congrArg (fun g : Kˣ × Kˣ ↦ (g.2 : K)) h
  exact jumpB_ne_one h2 ℓ (by simpa [jump] using hb)

theorem jump_mul_self_ne_one (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (ℓ : Bool) :
    jump h2 h3 ℓ * jump h2 h3 ℓ ≠ 1 := by
  intro h
  have hb := congrArg (fun g : Kˣ × Kˣ ↦ (g.2 : K)) h
  exact jumpB_mul_self_ne_one h2 h3 ℓ (by simpa [jump] using hb)

theorem eq_one_or_jump (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {ℓ : Bool} {g : Kˣ × Kˣ}
    (h : ((g.1 : K) = 1 ∧ (g.2 : K) = 1) ∨ ((g.1 : K) = jumpA K ℓ ∧ (g.2 : K) = jumpB K ℓ)) :
    g = 1 ∨ g = jump h2 h3 ℓ := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl (Prod.ext (Units.ext ha) (Units.ext hb))
  · exact Or.inr (Prod.ext (Units.ext ha) (Units.ext hb))

/-- **The right relation set** of a label is `{(1, 1), jump}`. -/
theorem rightRel_eq (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (x : Lab K) :
    rightRel x = {1, jump h2 h3 x.1} := by
  ext g
  simp only [rightRel, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, hy⟩
    refine eq_one_or_jump h2 h3 ?_
    rcases right_rel_cases h2 h3 hy with ⟨-, ha, hb⟩ | ⟨-, ha, hb⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
  · rintro (rfl | rfl)
    · exact ⟨x, by simp [GaugeClass.dg_one_one]⟩
    · exact ⟨rightJump x, blk_rightJump h2 h3 x⟩

/-- **The left relation set** of a label is `{(1, 1), jump}`. -/
theorem leftRel_eq (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (x : Lab K) :
    leftRel x = {1, jump h2 h3 x.1} := by
  ext g
  simp only [leftRel, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, hy⟩
    refine eq_one_or_jump h2 h3 ?_
    rcases left_rel_cases h2 h3 hy with ⟨-, ha, hb⟩ | ⟨-, ha, hb⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
  · rintro (rfl | rfl)
    · exact ⟨x, by simp [GaugeClass.dg_one_one]⟩
    · exact ⟨leftJump x, blk_leftJump h2 h3 x⟩

theorem rightRel_finite (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (x : Lab K) :
    (rightRel x).Finite := by
  rw [rightRel_eq h2 h3]
  exact Set.toFinite _

theorem leftRel_finite (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (x : Lab K) :
    (leftRel x).Finite := by
  rw [leftRel_eq h2 h3]
  exact Set.toFinite _

/-- The right relation set is constant on each leaf. -/
theorem rightRel_eq_of_leaf (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {x y : Lab K}
    (h : x.1 = y.1) : rightRel x = rightRel y := by
  rw [rightRel_eq h2 h3, rightRel_eq h2 h3, h]

/-- The left relation set is constant on each leaf. -/
theorem leftRel_eq_of_leaf (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {x y : Lab K}
    (h : x.1 = y.1) : leftRel x = leftRel y := by
  rw [leftRel_eq h2 h3, leftRel_eq h2 h3, h]

theorem pair_not_subgroup (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (ℓ : Bool) :
    ¬ ∃ H : Subgroup (Kˣ × Kˣ), (H : Set (Kˣ × Kˣ)) = {1, jump h2 h3 ℓ} := by
  rintro ⟨H, hH⟩
  have hj : jump h2 h3 ℓ ∈ H := by
    rw [← SetLike.mem_coe, hH]
    exact Set.mem_insert_of_mem _ rfl
  have hjj : jump h2 h3 ℓ * jump h2 h3 ℓ ∈ (H : Set (Kˣ × Kˣ)) := H.mul_mem hj hj
  rw [hH] at hjj
  rcases hjj with h | h
  · exact jump_mul_self_ne_one h2 h3 ℓ h
  · exact jump_ne_one h2 h3 ℓ (mul_eq_left.mp h)

/-- **The right relation set is not a group.** -/
theorem rightRel_not_subgroup (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (x : Lab K) :
    ¬ ∃ H : Subgroup (Kˣ × Kˣ), (H : Set (Kˣ × Kˣ)) = rightRel x := by
  rw [rightRel_eq h2 h3]
  exact pair_not_subgroup h2 h3 x.1

/-- **The left relation set is not a group.** -/
theorem leftRel_not_subgroup (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (x : Lab K) :
    ¬ ∃ H : Subgroup (Kˣ × Kˣ), (H : Set (Kˣ × Kˣ)) = leftRel x := by
  rw [leftRel_eq h2 h3]
  exact pair_not_subgroup h2 h3 x.1

/-- The right relation set in terms of the variety `X`. -/
theorem mem_rightRel_iff_mem_X (h2 : (2 : K) ≠ 0) (x : Lab K) (g : Kˣ × Kˣ) :
    g ∈ rightRel x ↔ blk x * dg (g.1 : K) (g.2 : K) ∈ X K :=
  ⟨fun ⟨y, hy⟩ ↦ hy ▸ blk_mem_X h2 y, fun h ↦ exists_blk_eq h2 h⟩

/-- The left relation set in terms of the variety `X`. -/
theorem mem_leftRel_iff_mem_X (h2 : (2 : K) ≠ 0) (x : Lab K) (g : Kˣ × Kˣ) :
    g ∈ leftRel x ↔ dg (g.1 : K) (g.2 : K) * blk x ∈ X K :=
  ⟨fun ⟨y, hy⟩ ↦ hy ▸ blk_mem_X h2 y, fun h ↦ exists_blk_eq h2 h⟩

/-! ### No rigid point; each leaf is rigid -/

/-- **No label is right rigid.** -/
theorem not_rightRigidAt (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (x : Lab K) :
    ¬ RightRigidAt blk x := by
  intro hR
  have h := hR (rightJump x) (jump h2 h3 x.1).1 (jump h2 h3 x.1).2 (blk_rightJump h2 h3 x)
  exact jump_ne_one h2 h3 x.1 (Prod.ext h.1 h.2)

/-- **No label is left rigid.** -/
theorem not_leftRigidAt (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (x : Lab K) :
    ¬ LeftRigidAt blk x := by
  intro hL
  have h := hL (leftJump x) (jump h2 h3 x.1).1 (jump h2 h3 x.1).2 (blk_leftJump h2 h3 x)
  exact jump_ne_one h2 h3 x.1 (Prod.ext h.1 h.2)

/-- **No point of `X` is right rigid** for the inclusion `X → M₂(K)`. -/
theorem not_rightRigidAt_X (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (M : X K) :
    ¬ RightRigidAt (fun N : X K ↦ (N : Matrix (Fin 2) (Fin 2) K)) M := by
  obtain ⟨x, hx⟩ := exists_blk_eq h2 M.2
  have hne : (jump h2 h3 x.1).1 ≠ 1 ∨ (jump h2 h3 x.1).2 ≠ 1 := by
    by_contra hcon
    push Not at hcon
    exact jump_ne_one h2 h3 x.1 (Prod.ext hcon.1 hcon.2)
  refine HypNonrigid.not_rightRigidAt_of_mem M hne ?_
  rw [← hx]
  exact blk_rightJump h2 h3 x ▸ blk_mem_X h2 (rightJump x)

/-- **No point of `X` is left rigid** for the inclusion `X → M₂(K)`. -/
theorem not_leftRigidAt_X (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (M : X K) :
    ¬ LeftRigidAt (fun N : X K ↦ (N : Matrix (Fin 2) (Fin 2) K)) M := by
  obtain ⟨x, hx⟩ := exists_blk_eq h2 M.2
  have hne : (jump h2 h3 x.1).1 ≠ 1 ∨ (jump h2 h3 x.1).2 ≠ 1 := by
    by_contra hcon
    push Not at hcon
    exact jump_ne_one h2 h3 x.1 (Prod.ext hcon.1 hcon.2)
  refine HypNonrigid.not_leftRigidAt_of_mem M hne ?_
  rw [← hx]
  exact blk_leftJump h2 h3 x ▸ blk_mem_X h2 (leftJump x)

/-- **Each leaf is right rigid.** A right relation between two labels of the same leaf is
trivial. -/
theorem rightRigid_of_leaf (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {x y : Lab K} (hl : y.1 = x.1)
    {α β : Kˣ} (h : blk y = blk x * dg (α : K) (β : K)) : α = 1 ∧ β = 1 := by
  rcases right_rel_cases h2 h3 h with ⟨-, ha, hb⟩ | ⟨hne, -, -⟩
  · exact ⟨Units.ext ha, Units.ext hb⟩
  · rw [hl] at hne
    cases hx : x.1 <;> simp [hx] at hne

/-- **Each leaf is left rigid.** A left relation between two labels of the same leaf is trivial. -/
theorem leftRigid_of_leaf (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {x y : Lab K} (hl : y.1 = x.1)
    {α β : Kˣ} (h : blk y = dg (α : K) (β : K) * blk x) : α = 1 ∧ β = 1 := by
  rcases left_rel_cases h2 h3 h with ⟨-, ha, hb⟩ | ⟨hne, -, -⟩
  · exact ⟨Units.ext ha, Units.ext hb⟩
  · rw [hl] at hne
    cases hx : x.1 <;> simp [hx] at hne

end IntegrableSystems.Simplex.QuickOpen.TwoLeaf

#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.rightRel_eq
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.leftRel_eq
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.rightRel_not_subgroup
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.leftRel_not_subgroup
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.not_rightRigidAt
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.not_leftRigidAt
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.not_rightRigidAt_X
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.not_leftRigidAt_X
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.rightRigid_of_leaf
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.leftRigid_of_leaf
