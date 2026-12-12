module

public import IntegrableSystems.Simplex.OP4FiniteFields.ZModThreeCerts

/-!
# T-GL2-FIN holds over the field with three elements

This file proves `FiniteInclusionClaim (ZMod 3)`: every subset `S ⊆ GL₂(ZMod 3)` whose inclusion
family satisfies the original all-input/all-output local Lax iff yields a tetrahedron map.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.OP4FiniteFields

open GroupTetrahedronMaps RefactorizationPrinciple
open TrackT TrackT.LaxEmbeddingBridge TGL2Finite ZModThree

namespace ZModThree

/-- The unit `-1 = 2` in `(ZMod 3)ˣ`. -/
def negOneUnit : (ZMod 3)ˣ := -1

private theorem diagScale_negOne_apply (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) :
    diagScale negOneUnit M = !![2 * M 0 0, M 0 1; M 1 0, 2 * M 1 1] := by
  have h2 : (negOneUnit : ZMod 3) = 2 := by decide
  have h2i : (2 : ZMod 3)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by decide)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagScale, h2, h2i]

private theorem toMat_00 (m : M3) : (toMat m) 0 0 = m.1.toZMod := rfl

private theorem toMat_11 (m : M3) : (toMat m) 1 1 = m.2.2.2.toZMod := rfl

private theorem diagScale_negOne_00 (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) :
    (diagScale negOneUnit M) 0 0 = 2 * M 0 0 := by
  simp [diagScale_negOne_apply]

private theorem diagScale_negOne_11 (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) :
    (diagScale negOneUnit M) 1 1 = 2 * M 1 1 := by
  simp [diagScale_negOne_apply]

private theorem toMat_zero_eq_swap : toMat (gl2f 0) = swapMat (ZMod 3) := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem eq_zero_of_forbJ {i : Fin 48} (hi : forbJ i = true) : i = 0 := by
  have h : ∀ j : Fin 48, forbJ j = true → j = 0 := by decide
  exact h i hi

private theorem diagScale_negOne_swap :
    diagScale negOneUnit (swapMat (ZMod 3)) = swapMat (ZMod 3) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagScale_negOne_apply, swapMat]

private theorem antiTranspose_swap :
    antiTranspose (swapMat (ZMod 3)) = swapMat (ZMod 3) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [antiTranspose, swapMat]

private theorem det_image_diagScale (S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)))
    (hdet : ∀ M ∈ S, M.det ≠ 0) :
    ∀ M ∈ diagScale negOneUnit '' S, M.det ≠ 0 := by
  rintro _ ⟨M, hM, rfl⟩
  rw [diagScale_det]
  exact hdet M hM

private theorem det_image_antiTranspose (S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3)))
    (hdet : ∀ M ∈ S, M.det ≠ 0) :
    ∀ M ∈ antiTranspose '' S, M.det ≠ 0 := by
  rintro _ ⟨M, hM, rfl⟩
  rw [antiTranspose_det]
  exact hdet M hM

private theorem swap_not_mem_image_diagScale {S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    (hJ : swapMat (ZMod 3) ∉ S) : swapMat (ZMod 3) ∉ diagScale negOneUnit '' S := by
  rintro ⟨M, hM, hEq⟩
  have : M = swapMat (ZMod 3) := by
    have := congrArg (diagScale negOneUnit⁻¹) hEq
    rw [diagScale_inv] at this
    have hinv : negOneUnit⁻¹ = negOneUnit := by decide
    rw [hinv, diagScale_negOne_swap] at this
    exact this
  exact hJ (this ▸ hM)

private theorem swap_not_mem_image_antiTranspose {S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))}
    (hJ : swapMat (ZMod 3) ∉ S) : swapMat (ZMod 3) ∉ antiTranspose '' S := by
  rintro ⟨M, hM, hEq⟩
  have : M = swapMat (ZMod 3) := by
    have := congrArg antiTranspose hEq
    rw [antiTranspose_involutive, antiTranspose_swap] at this
    exact this
  exact hJ (this ▸ hM)

private theorem toZMod_eq_zero_iff (x : F3) : x.toZMod = 0 ↔ x = .z0 := by
  cases x <;> decide

private theorem toZMod_ne_zero_iff (x : F3) : x.toZMod ≠ 0 ↔ x ≠ .z0 := by
  cases x <;> decide

private theorem not_UL_of_not_swap_rep
    (S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))) (hdet : ∀ M ∈ S, M.det ≠ 0)
    (R : Triple S → Triple S) (hloc : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = R q)
    (hJ : swapMat (ZMod 3) ∉ S)
    {u l : Fin 48} (hu : u ∈ ([18, 24, 19, 25] : List (Fin 48))) (hl : isStrictL l = true)
    (huS : toMat (gl2f u) ∈ S) (hlS : toMat (gl2f l) ∈ S) : False := by
  obtain ⟨t, ht⟩ := ul_covered u l hu hl
  have hchk := List.all_eq_true.mp check_ulCerts (u, l, t) ht
  refine refTree_sound S hdet R hloc forbJ ?_ 4 t [u, l] ?_ hchk
  · intro i hi
    rw [eq_zero_of_forbJ hi, toMat_zero_eq_swap]
    exact hJ
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> assumption

private theorem strictU_rep_or_scaled (i : Fin 48) (hi : isStrictU i = true) :
    i ∈ ([18, 24, 19, 25] : List (Fin 48)) ∨
    ∃ j ∈ ([18, 24, 19, 25] : List (Fin 48)),
      toMat (gl2f j) = diagScale negOneUnit (toMat (gl2f i)) := by
  have h : allIdx.all (fun a ↦ !isStrictU a ||
      ([18, 24, 19, 25] : List (Fin 48)).elem a ||
      ([18, 24, 19, 25] : List (Fin 48)).any fun b ↦
        gl2f b == (F3.mul .z2 (gl2f a).1, (gl2f a).2.1, (gl2f a).2.2.1,
          F3.mul .z2 (gl2f a).2.2.2)) = true := by decide
  have h1 := List.all_eq_true.mp h i (mem_allIdx i)
  simp only [hi, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.elem_eq_mem,
    decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at h1
  rcases h1 with hmem | ⟨j, hj, heq⟩
  · exact Or.inl hmem
  · refine Or.inr ⟨j, hj, ?_⟩
    have hz2 : F3.z2.toZMod = 2 := rfl
    rw [diagScale_negOne_apply, heq]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [toMat, F3.toZMod_mul, hz2]

private theorem strictL_rep_or_scaled (i : Fin 48) (hi : isStrictL i = true) :
    i ∈ ([14, 16, 15, 17] : List (Fin 48)) ∨
    ∃ j ∈ ([14, 16, 15, 17] : List (Fin 48)),
      toMat (gl2f j) = diagScale negOneUnit (toMat (gl2f i)) := by
  have h : allIdx.all (fun a ↦ !isStrictL a ||
      ([14, 16, 15, 17] : List (Fin 48)).elem a ||
      ([14, 16, 15, 17] : List (Fin 48)).any fun b ↦
        gl2f b == (F3.mul .z2 (gl2f a).1, (gl2f a).2.1, (gl2f a).2.2.1,
          F3.mul .z2 (gl2f a).2.2.2)) = true := by decide
  have h1 := List.all_eq_true.mp h i (mem_allIdx i)
  simp only [hi, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.elem_eq_mem,
    decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at h1
  rcases h1 with hmem | ⟨j, hj, heq⟩
  · exact Or.inl hmem
  · refine Or.inr ⟨j, hj, ?_⟩
    have hz2 : F3.z2.toZMod = 2 := rfl
    rw [diagScale_negOne_apply, heq]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [toMat, F3.toZMod_mul, hz2]

private theorem diag_rep_or_scaled (i : Fin 48)
    (hd : (gl2f i).2.1 = .z0 ∧ (gl2f i).2.2.1 = .z0) :
    i = 12 ∨ i = 13 ∨
    diagScale negOneUnit (toMat (gl2f i)) = toMat (gl2f 12) ∨
    diagScale negOneUnit (toMat (gl2f i)) = toMat (gl2f 13) := by
  have h : allIdx.all (fun a ↦ !((gl2f a).2.1 == .z0 && (gl2f a).2.2.1 == .z0) ||
      a == 12 || a == 13 ||
      ((F3.mul .z2 (gl2f a).1, (gl2f a).2.1, (gl2f a).2.2.1, F3.mul .z2 (gl2f a).2.2.2) == gl2f 12) ||
      ((F3.mul .z2 (gl2f a).1, (gl2f a).2.1, (gl2f a).2.2.1, F3.mul .z2 (gl2f a).2.2.2) == gl2f 13)) = true := by
    decide
  have h1 := List.all_eq_true.mp h i (mem_allIdx i)
  have hd' : ((gl2f i).2.1 == .z0 && (gl2f i).2.2.1 == .z0) = true := by simp [hd.1, hd.2]
  simp only [hd', Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at h1
  have hz2 : F3.z2.toZMod = 2 := rfl
  rcases h1 with ((h12 | h13) | hs12) | hs13
  · exact Or.inl h12
  · exact Or.inr (Or.inl h13)
  · refine Or.inr (Or.inr (Or.inl ?_))
    rw [diagScale_negOne_apply, ← hs12]
    ext r s; fin_cases r <;> fin_cases s <;> simp [toMat, F3.toZMod_mul, hz2]
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [diagScale_negOne_apply, ← hs13]
    ext r s; fin_cases r <;> fin_cases s <;> simp [toMat, F3.toZMod_mul, hz2]

/-- No strictly upper-triangular matrix and strictly lower-triangular matrix can coexist in `S`
when `J ∉ S`. -/
private theorem not_UL_of_not_swap
    (S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))) (hdet : ∀ M ∈ S, M.det ≠ 0)
    (R : Triple S → Triple S) (hloc : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = R q)
    (hJ : swapMat (ZMod 3) ∉ S)
    {u l : Fin 48} (hu : isStrictU u = true) (hl : isStrictL l = true)
    (huS : toMat (gl2f u) ∈ S) (hlS : toMat (gl2f l) ∈ S) : False := by
  rcases strictU_rep_or_scaled u hu with hrep | ⟨u', hu', hequ⟩
  · exact not_UL_of_not_swap_rep S hdet R hloc hJ hrep hl huS hlS
  · obtain ⟨R', hloc'⟩ := local_iff_image_diagScale negOneUnit S R hloc
    obtain ⟨l', hl'⟩ := exists_gl2_eq (diagScale negOneUnit (toMat (gl2f l)))
      (by rw [diagScale_det]; exact hdet _ hlS)
    have hl'Strict : isStrictL l' = true := by
      have h01 : (gl2f l').2.1 = (gl2f l).2.1 := F3.toZMod_injective <| by
        have := congrArg (fun M ↦ M 0 1) hl'
        simpa [toMat, diagScale_negOne_apply] using this.symm
      have h10 : (gl2f l').2.2.1 = (gl2f l).2.2.1 := F3.toZMod_injective <| by
        have := congrArg (fun M ↦ M 1 0) hl'
        simpa [toMat, diagScale_negOne_apply] using this.symm
      simp only [isStrictL, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
        beq_eq_false_iff_ne] at hl ⊢
      rw [h01, h10]; exact hl
    exact not_UL_of_not_swap_rep (diagScale negOneUnit '' S) (det_image_diagScale S hdet)
      R' hloc' (swap_not_mem_image_diagScale hJ) hu' hl'Strict
      ⟨toMat (gl2f u), huS, hequ.symm⟩ ⟨toMat (gl2f l), hlS, hl'⟩

/-- No matrix with all four entries nonzero can lie in `S` when `J ∉ S`. -/
private theorem not_full_of_not_swap
    (S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))) (hdet : ∀ M ∈ S, M.det ≠ 0)
    (R : Triple S → Triple S) (hloc : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = R q)
    (hJ : swapMat (ZMod 3) ∉ S)
    {m : Fin 48} (hm : isFullB m = true) (hmS : toMat (gl2f m) ∈ S) : False := by
  rcases hR : R (⟨_, hmS⟩, ⟨_, hmS⟩, ⟨_, hmS⟩) with ⟨u, v, w⟩
  have heq := (hloc _ _).mpr hR.symm
  obtain ⟨iu, hiu⟩ := exists_gl2_eq u.1 (hdet u.1 u.2)
  obtain ⟨iv, hiv⟩ := exists_gl2_eq v.1 (hdet v.1 v.2)
  obtain ⟨iw, hiw⟩ := exists_gl2_eq w.1 (hdet w.1 w.2)
  have heq9 : fwd9 (gl2f iu) (gl2f iv) (gl2f iw) = rev9 (gl2f m) (gl2f m) (gl2f m) := by
    rw [← local_toMat_iff, ← hiu, ← hiv, ← hiw]
    exact heq
  have hmem := mem_solsOf (forb := fun _ ↦ false) rfl rfl rfl heq9
  have hall := List.all_eq_true.mp full_forces_UL m (mem_allIdx m)
  simp only [hm, Bool.not_true, Bool.false_or, List.all_eq_true] at hall
  have hpair := hall (iu, iv, iw) hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hpair
  rcases hpair with ⟨huU, hvL⟩ | ⟨huL, hvU⟩
  · exact not_UL_of_not_swap S hdet R hloc hJ huU hvL (hiu ▸ u.2) (hiv ▸ v.2)
  · exact not_UL_of_not_swap S hdet R hloc hJ hvU huL (hiv ▸ v.2) (hiu ▸ u.2)

private theorem forbJFull_not_mem
    (S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))) (hdet : ∀ M ∈ S, M.det ≠ 0)
    (R : Triple S → Triple S) (hloc : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = R q)
    (hJ : swapMat (ZMod 3) ∉ S) :
    ∀ i : Fin 48, forbJFull i = true → toMat (gl2f i) ∉ S := by
  intro i hi hmem
  simp only [forbJFull, Bool.or_eq_true] at hi
  rcases hi with hforbJ | hfull
  · rw [eq_zero_of_forbJ hforbJ, toMat_zero_eq_swap] at hmem; exact hJ hmem
  · exact not_full_of_not_swap S hdet R hloc hJ hfull hmem

/-- No antidiagonal matrix can lie in `S` when `J ∉ S`. -/
private theorem not_anti_of_not_swap
    (S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))) (hdet : ∀ M ∈ S, M.det ≠ 0)
    (R : Triple S → Triple S) (hloc : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = R q)
    (hJ : swapMat (ZMod 3) ∉ S)
    {m : Fin 48} (ha : (gl2f m).1 = .z0) (hd : (gl2f m).2.2.2 = .z0) (hmS : toMat (gl2f m) ∈ S) :
    False := by
  rcases hR : R (⟨_, hmS⟩, ⟨_, hmS⟩, ⟨_, hmS⟩) with ⟨u, v, w⟩
  have heq := (hloc _ _).mpr hR.symm
  obtain ⟨iu, hiu⟩ := exists_gl2_eq u.1 (hdet u.1 u.2)
  obtain ⟨iv, hiv⟩ := exists_gl2_eq v.1 (hdet v.1 v.2)
  obtain ⟨iw, hiw⟩ := exists_gl2_eq w.1 (hdet w.1 w.2)
  have heq9 : fwd9 (gl2f iu) (gl2f iv) (gl2f iw) = rev9 (gl2f m) (gl2f m) (gl2f m) := by
    rw [← local_toMat_iff, ← hiu, ← hiv, ← hiw]
    exact heq
  have hnotJ : ∀ i, toMat (gl2f i) ∈ S → forbJ i = false := fun i hi ↦ by
    cases hf : forbJ i
    · rfl
    · rw [eq_zero_of_forbJ hf, toMat_zero_eq_swap] at hi; exact (hJ hi).elim
  have hmem := mem_solsOf (hnotJ iu (hiu ▸ u.2)) (hnotJ iv (hiv ▸ v.2)) (hnotJ iw (hiw ▸ w.2)) heq9
  have hall := List.all_eq_true.mp anti_forces_A2 m (mem_allIdx m)
  have hcond : ((gl2f m).1 == .z0 && (gl2f m).2.2.2 == .z0) = true := by simp [ha, hd]
  simp only [hcond, Bool.not_true, Bool.false_or, List.all_eq_true, beq_iff_eq] at hall
  have hv6 : iv = 6 := hall (iu, iv, iw) hmem
  have hA2S : toMat (gl2f 6) ∈ S := hv6 ▸ hiv ▸ v.2
  refine refTree_sound S hdet R hloc forbJFull (forbJFull_not_mem S hdet R hloc hJ)
    4 certA2 [6] (fun i hi ↦ ?_) check_certA2
  simp only [List.mem_singleton] at hi
  rwa [hi]

/-- No matrix with `a = 0` and `d ≠ 0` can lie in `S` when `J ∉ S`. -/
private theorem not_aZero_dNeZero_of_not_swap
    (S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))) (hdet : ∀ M ∈ S, M.det ≠ 0)
    (R : Triple S → Triple S) (hloc : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = R q)
    (hJ : swapMat (ZMod 3) ∉ S)
    {m : Fin 48} (ha : (gl2f m).1 = .z0) (hd : (gl2f m).2.2.2 ≠ .z0) (hmS : toMat (gl2f m) ∈ S) :
    False := by
  have killH1 : ∀ (T : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))) (hdetT : ∀ M ∈ T, M.det ≠ 0)
      (RT : Triple T → Triple T) (hlocT : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = RT q),
      swapMat (ZMod 3) ∉ T → toMat (gl2f 1) ∈ T → False := fun T hdetT RT hlocT hJT h1T ↦
    refTree_sound T hdetT RT hlocT forbJFull (forbJFull_not_mem T hdetT RT hlocT hJT)
      4 certH1 [1] (fun i hi ↦ by simp only [List.mem_singleton] at hi; rwa [hi]) check_certH1
  have killH2 : ∀ (T : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))) (hdetT : ∀ M ∈ T, M.det ≠ 0)
      (RT : Triple T → Triple T) (hlocT : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = RT q),
      swapMat (ZMod 3) ∉ T → toMat (gl2f 7) ∈ T → False := fun T hdetT RT hlocT hJT h7T ↦
    refTree_sound T hdetT RT hlocT forbJFull (forbJFull_not_mem T hdetT RT hlocT hJT)
      4 certH2 [7] (fun i hi ↦ by simp only [List.mem_singleton] at hi; rwa [hi]) check_certH2
  rcases hR : R (⟨_, hmS⟩, ⟨_, hmS⟩, ⟨_, hmS⟩) with ⟨u, v, w⟩
  have heq := (hloc _ _).mpr hR.symm
  obtain ⟨iu, hiu⟩ := exists_gl2_eq u.1 (hdet u.1 u.2)
  obtain ⟨iv, hiv⟩ := exists_gl2_eq v.1 (hdet v.1 v.2)
  obtain ⟨iw, hiw⟩ := exists_gl2_eq w.1 (hdet w.1 w.2)
  have heq9 : fwd9 (gl2f iu) (gl2f iv) (gl2f iw) = rev9 (gl2f m) (gl2f m) (gl2f m) := by
    rw [← local_toMat_iff, ← hiu, ← hiv, ← hiw]
    exact heq
  have hnotJ : ∀ i, toMat (gl2f i) ∈ S → forbJ i = false := fun i hi ↦ by
    cases hf : forbJ i
    · rfl
    · rw [eq_zero_of_forbJ hf, toMat_zero_eq_swap] at hi; exact (hJ hi).elim
  have hmem := mem_solsOf (hnotJ iu (hiu ▸ u.2)) (hnotJ iv (hiv ▸ v.2)) (hnotJ iw (hiw ▸ w.2)) heq9
  have hall := List.all_eq_true.mp halfZero_forces_H m (mem_allIdx m)
  have hcond : ((gl2f m).1 == .z0 && !(gl2f m).2.2.2 == .z0) = true := by
    simp [ha, beq_false_of_ne hd]
  simp only [hcond, Bool.not_true, Bool.false_or, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq] at hall
  have hvS : toMat (gl2f iv) ∈ S := hiv ▸ v.2
  rcases hall (iu, iv, iw) hmem with ((hv1 | hv2) | hv7) | hv8
  · exact killH1 S hdet R hloc hJ (hv1 ▸ hvS)
  · obtain ⟨R', hloc'⟩ := local_iff_image_diagScale negOneUnit S R hloc
    have hsc : diagScale negOneUnit (toMat (gl2f 2)) = toMat (gl2f 1) := by
      rw [diagScale_negOne_apply]; ext r s; fin_cases r <;> fin_cases s <;> decide
    exact killH1 (diagScale negOneUnit '' S) (det_image_diagScale S hdet) R' hloc'
      (swap_not_mem_image_diagScale hJ) ⟨toMat (gl2f 2), hv2 ▸ hvS, hsc⟩
  · exact killH2 S hdet R hloc hJ (hv7 ▸ hvS)
  · obtain ⟨R', hloc'⟩ := local_iff_image_diagScale negOneUnit S R hloc
    have hsc : diagScale negOneUnit (toMat (gl2f 8)) = toMat (gl2f 7) := by
      rw [diagScale_negOne_apply]; ext r s; fin_cases r <;> fin_cases s <;> decide
    exact killH2 (diagScale negOneUnit '' S) (det_image_diagScale S hdet) R' hloc'
      (swap_not_mem_image_diagScale hJ) ⟨toMat (gl2f 8), hv8 ▸ hvS, hsc⟩

/-- Every subset `S ⊆ GL₂(ZMod 3)` with the local iff and `J ∉ S` is upper-triangular or
lower-triangular. -/
private theorem triangular_of_not_swap
    (S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))) (hdet : ∀ M ∈ S, M.det ≠ 0)
    (R : Triple S → Triple S) (hloc : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = R q)
    (hJ : swapMat (ZMod 3) ∉ S) :
    (∀ M ∈ S, M 1 0 = 0) ∨ (∀ M ∈ S, M 0 1 = 0) := by
  have hno_mixed : ∀ M ∈ S, M 0 1 = 0 ∨ M 1 0 = 0 := by
    intro M hM
    obtain ⟨m, hm⟩ := exists_gl2_eq M (hdet M hM)
    have hmS : toMat (gl2f m) ∈ S := hm ▸ hM
    rw [hm]
    change (gl2f m).2.1.toZMod = 0 ∨ (gl2f m).2.2.1.toZMod = 0
    by_contra hboth
    push Not at hboth
    obtain ⟨hb, hc⟩ := hboth
    rw [toZMod_ne_zero_iff] at hb hc
    by_cases ha : (gl2f m).1 = .z0
    · by_cases hd : (gl2f m).2.2.2 = .z0
      · exact not_anti_of_not_swap S hdet R hloc hJ ha hd hmS
      · exact not_aZero_dNeZero_of_not_swap S hdet R hloc hJ ha hd hmS
    · by_cases hd : (gl2f m).2.2.2 = .z0
      · obtain ⟨R', hloc'⟩ := local_iff_image_antiTranspose S R hloc
        obtain ⟨m', hm'⟩ := exists_gl2_eq (antiTranspose (toMat (gl2f m)))
          (by rw [antiTranspose_det]; exact hdet _ hmS)
        have ha' : (gl2f m').1 = .z0 := F3.toZMod_injective <| by
          have := congrArg (fun X ↦ X 0 0) hm'
          simpa [toMat, antiTranspose, hd, F3.toZMod] using this.symm
        have hd' : (gl2f m').2.2.2 ≠ .z0 := fun h0 ↦ ha <| F3.toZMod_injective <| by
          have := congrArg (fun X ↦ X 1 1) hm'
          have h' : (gl2f m').2.2.2.toZMod = (gl2f m).1.toZMod := by
            simpa [toMat, antiTranspose] using this.symm
          rw [h0] at h'
          exact h'.symm
        exact not_aZero_dNeZero_of_not_swap (antiTranspose '' S) (det_image_antiTranspose S hdet)
          R' hloc' (swap_not_mem_image_antiTranspose hJ) ha' hd'
          ⟨toMat (gl2f m), hmS, hm'⟩
      · exact not_full_of_not_swap S hdet R hloc hJ
          (by simp [isFullB, beq_false_of_ne ha, beq_false_of_ne hb, beq_false_of_ne hc,
            beq_false_of_ne hd]) hmS
  by_contra hntri
  push Not at hntri
  obtain ⟨⟨M₁, hM₁, hc₁⟩, ⟨M₂, hM₂, hb₂⟩⟩ := hntri
  have hb₁ : M₁ 0 1 = 0 := (hno_mixed M₁ hM₁).resolve_right hc₁
  have hc₂ : M₂ 1 0 = 0 := (hno_mixed M₂ hM₂).resolve_left hb₂
  obtain ⟨i₁, hi₁⟩ := exists_gl2_eq M₁ (hdet M₁ hM₁)
  obtain ⟨i₂, hi₂⟩ := exists_gl2_eq M₂ (hdet M₂ hM₂)
  have hL : isStrictL i₁ = true := by
    simp only [isStrictL, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne]
    rw [hi₁] at hb₁ hc₁
    exact ⟨(toZMod_eq_zero_iff _).mp hb₁, (toZMod_ne_zero_iff _).mp hc₁⟩
  have hU : isStrictU i₂ = true := by
    simp only [isStrictU, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne]
    rw [hi₂] at hb₂ hc₂
    exact ⟨(toZMod_ne_zero_iff _).mp hb₂, (toZMod_eq_zero_iff _).mp hc₂⟩
  exact not_UL_of_not_swap S hdet R hloc hJ hU hL (hi₂ ▸ hM₂) (hi₁ ▸ hM₁)

/-! ### Triangular sets over `ZMod 3` -/

/-- Any two diagonal matrices in a subset of `GL₂(ZMod 3)` with the local iff are equal. -/
private theorem eq_of_diagonal_mem_zmod_three
    (S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))) (hdet : ∀ M ∈ S, M.det ≠ 0)
    (R : Triple S → Triple S) (hloc : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = R q)
    {D₁ D₂ : Matrix (Fin 2) (Fin 2) (ZMod 3)} (hD₁ : D₁ ∈ S) (hD₂ : D₂ ∈ S)
    (h1b : D₁ 0 1 = 0) (h1c : D₁ 1 0 = 0) (h2b : D₂ 0 1 = 0) (h2c : D₂ 1 0 = 0) :
    D₁ = D₂ := by
  have htri_eq : ∀ D : Matrix (Fin 2) (Fin 2) (ZMod 3), D 0 1 = 0 → D 1 0 = 0 →
      D = tri (D 0 0) 0 (D 1 1) := fun D hb hc ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [tri, hb, hc]
  have hrig : RigidDiagonal (fun M : {M ∈ S | M 0 1 = 0 ∧ M 1 0 = 0} ↦ M.1 0 0)
      (fun M : {M ∈ S | M 0 1 = 0 ∧ M 1 0 = 0} ↦ M.1 1 1) := by
    intro x y z u v w h1 h2 h3
    let xS : S := ⟨x.1, x.2.1⟩; let yS : S := ⟨y.1, y.2.1⟩; let zS : S := ⟨z.1, z.2.1⟩
    let uS : S := ⟨u.1, u.2.1⟩; let vS : S := ⟨v.1, v.2.1⟩; let wS : S := ⟨w.1, w.2.1⟩
    have hself : LocalEquation Subtype.val (xS, yS, zS) (xS, yS, zS) := by
      change emb12 x.1 * emb13 y.1 * emb23 z.1 = emb23 z.1 * emb13 y.1 * emb12 x.1
      rw [htri_eq x.1 x.2.2.1 x.2.2.2, htri_eq y.1 y.2.2.1 y.2.2.2, htri_eq z.1 z.2.2.1 z.2.2.2]
      exact (tri_local_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
        ⟨rfl, by ring, by ring, by ring, by ring, rfl⟩
    have hsol : LocalEquation Subtype.val (xS, yS, zS) (uS, vS, wS) := by
      change emb12 u.1 * emb13 v.1 * emb23 w.1 = emb23 z.1 * emb13 y.1 * emb12 x.1
      rw [htri_eq x.1 x.2.2.1 x.2.2.2, htri_eq y.1 y.2.2.1 y.2.2.2, htri_eq z.1 z.2.2.1 z.2.2.2,
        htri_eq u.1 u.2.2.1 u.2.2.2, htri_eq v.1 v.2.2.1 v.2.2.2, htri_eq w.1 w.2.2.1 w.2.2.2]
      exact (tri_local_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
        ⟨h1, by ring, by ring, h2, by ring, h3⟩
    have heq : (uS, vS, wS) = (xS, yS, zS) :=
      ((hloc _ _).mp hsol).trans ((hloc _ _).mp hself).symm
    have eu : u.1 = x.1 := congrArg (fun p : Triple S ↦ p.1.1) heq
    have ev : v.1 = y.1 := congrArg (fun p : Triple S ↦ p.2.1.1) heq
    have ew : w.1 = z.1 := congrArg (fun p : Triple S ↦ p.2.2.1) heq
    dsimp only; rw [eu, ev, ew]; exact ⟨rfl, rfl, rfl⟩
  have hdiag_nz : ∀ D : Matrix (Fin 2) (Fin 2) (ZMod 3), D.det ≠ 0 → D 0 1 = 0 → D 1 0 = 0 →
      D 0 0 ≠ 0 ∧ D 1 1 ≠ 0 := fun D hd hb hc ↦ by
    rw [Matrix.det_fin_two, hb, hc, mul_zero, sub_zero] at hd
    exact ⟨left_ne_zero_of_mul hd, right_ne_zero_of_mul hd⟩
  have hn1 := hdiag_nz D₁ (hdet D₁ hD₁) h1b h1c
  have hn2 := hdiag_nz D₂ (hdet D₂ hD₂) h2b h2c
  have hpair : (D₁ 0 0, D₁ 1 1) = (D₂ 0 0, D₂ 1 1) := by
    let x1 : {M ∈ S | M 0 1 = 0 ∧ M 1 0 = 0} := ⟨D₁, hD₁, h1b, h1c⟩
    let x2 : {M ∈ S | M 0 1 = 0 ∧ M 1 0 = 0} := ⟨D₂, hD₂, h2b, h2c⟩
    have hor : ∀ x y : ZMod 3, x ≠ 0 → y ≠ 0 → x = y ∨ y = -x := by
      intro x y hx hy
      have hx' : x = 1 ∨ x = 2 := by
        fin_cases x
        · exact (hx rfl).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hy' : y = 1 ∨ y = 2 := by
        fin_cases y
        · exact (hy rfl).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (by decide)
      · exact Or.inr (by decide)
      · exact Or.inl rfl
    rcases hor _ _ hn1.1 hn2.1 with ha | hnegA
    · exact hrig.pair_eq_of_a_eq (x := x1) (y := x2) ha
    · rcases hor _ _ hn1.2 hn2.2 with hd | hnegD
      · exact hrig.pair_eq_of_d_eq (x := x1) (y := x2) hd
      · exact (hrig x1 x1 x1 x2 x2 x2
          (by dsimp [x1, x2]; rw [hnegA]; ring)
          (by dsimp [x1, x2]; rw [hnegA, hnegD]; ring)
          (by dsimp [x1, x2]; rw [hnegD]; ring)).1.symm
  have ha : D₁ 0 0 = D₂ 0 0 := congrArg Prod.fst hpair
  have hd : D₁ 1 1 = D₂ 1 1 := congrArg Prod.snd hpair
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha, hd, h1b, h1c, h2b, h2c]

private theorem upper_triangular_tetrahedron_zmod_three
    (S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))) (hdet : ∀ M ∈ S, M.det ≠ 0)
    (hup : ∀ M ∈ S, M 1 0 = 0)
    (R : Triple S → Triple S) (hloc : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = R q) :
    IsTetrahedronMap R := by
  by_cases hdiag : ∃ D₀ ∈ S, D₀ 0 1 = 0
  · obtain ⟨D₀, hD₀S, hD₀b⟩ := hdiag
    have hconst : ∀ M ∈ S, (M 0 0, M 1 1) = (D₀ 0 0, D₀ 1 1) := by
      have kill_rep : ∀ (T : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))) (hdetT : ∀ M ∈ T, M.det ≠ 0)
          (hupT : ∀ M ∈ T, M 1 0 = 0) (RT : Triple T → Triple T)
          (hlocT : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = RT q)
          (d0 : Fin 48) (hd0 : d0 = 12 ∨ d0 = 13) (hd0T : toMat (gl2f d0) ∈ T)
          (m : Fin 48) (hmU : isStrictU m = true) (hmT : toMat (gl2f m) ∈ T),
          (gl2f m).1 = (gl2f d0).1 ∧ (gl2f m).2.2.2 = (gl2f d0).2.2.2 := by
        intro T hdetT hupT RT hlocT d0 hd0 hd0T m hmU hmT
        by_contra hne
        have hforb : ∀ i, forbNotB2Keep d0 i = true → toMat (gl2f i) ∉ T := by
          intro i hi hmem
          simp only [forbNotB2Keep, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
            beq_iff_eq, beq_eq_false_iff_ne] at hi
          rcases hi with hc | ⟨hb, hne_d0⟩
          · exact hc ((toZMod_eq_zero_iff _).mp (hupT _ hmem))
          · have hd0b : (toMat (gl2f d0)) 0 1 = 0 := by rcases hd0 with rfl | rfl <;> rfl
            have hEq := eq_of_diagonal_mem_zmod_three T hdetT RT hlocT
              hmem hd0T ((toZMod_eq_zero_iff _).mpr hb) (hupT _ hmem) hd0b (hupT _ hd0T)
            exact hne_d0 (gl2_injective hEq)
        have hK : ∀ i ∈ ([d0, m] : List (Fin 48)), toMat (gl2f i) ∈ T := by
          intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> assumption
        rcases hd0 with rfl | rfl
        · have hne' : (gl2f m).1 ≠ .z1 ∨ (gl2f m).2.2.2 ≠ .z1 := by
            by_contra h; push Not at h; exact hne h
          obtain ⟨t, ht⟩ := b2Diag11_covered m hmU hne'
          exact refTree_sound T hdetT RT hlocT _ hforb 4 t [12, m] hK
            (List.all_eq_true.mp check_b2Diag11Certs (m, t) ht)
        · have hne' : (gl2f m).1 ≠ .z1 ∨ (gl2f m).2.2.2 ≠ .z2 := by
            by_contra h; push Not at h; exact hne h
          obtain ⟨t, ht⟩ := b2Diag12_covered m hmU hne'
          exact refTree_sound T hdetT RT hlocT _ hforb 4 t [13, m] hK
            (List.all_eq_true.mp check_b2Diag12Certs (m, t) ht)
      intro M hM
      by_cases hMb : M 0 1 = 0
      · have hEq := eq_of_diagonal_mem_zmod_three S hdet R hloc
          hM hD₀S hMb (hup M hM) hD₀b (hup D₀ hD₀S)
        rw [hEq]
      · obtain ⟨d0, hd0⟩ := exists_gl2_eq D₀ (hdet D₀ hD₀S)
        obtain ⟨m, hm⟩ := exists_gl2_eq M (hdet M hM)
        have hmU : isStrictU m = true := by
          simp only [isStrictU, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
            beq_eq_false_iff_ne]
          have hc := hup M hM
          rw [hm] at hMb hc
          exact ⟨(toZMod_ne_zero_iff _).mp hMb, (toZMod_eq_zero_iff _).mp hc⟩
        have hd0_diag : (gl2f d0).2.1 = .z0 ∧ (gl2f d0).2.2.1 = .z0 := by
          have hc := hup D₀ hD₀S
          rw [hd0] at hD₀b hc
          exact ⟨(toZMod_eq_zero_iff _).mp hD₀b, (toZMod_eq_zero_iff _).mp hc⟩
        rcases diag_rep_or_scaled d0 hd0_diag with rfl | rfl | h12 | h13
        · have hEq := kill_rep S hdet hup R hloc 12 (Or.inl rfl) (hd0 ▸ hD₀S) m hmU (hm ▸ hM)
          rw [hm, hd0]; exact Prod.ext (congrArg F3.toZMod hEq.1) (congrArg F3.toZMod hEq.2)
        · have hEq := kill_rep S hdet hup R hloc 13 (Or.inr rfl) (hd0 ▸ hD₀S) m hmU (hm ▸ hM)
          rw [hm, hd0]; exact Prod.ext (congrArg F3.toZMod hEq.1) (congrArg F3.toZMod hEq.2)
        · obtain ⟨R', hloc'⟩ := local_iff_image_diagScale negOneUnit S R hloc
          have hup' : ∀ X ∈ diagScale negOneUnit '' S, X 1 0 = 0 := by
            rintro _ ⟨X, hX, rfl⟩; simp [diagScale_negOne_apply, hup X hX]
          obtain ⟨m', hm'⟩ := exists_gl2_eq (diagScale negOneUnit (toMat (gl2f m)))
            (by rw [diagScale_det]; exact hdet _ (hm ▸ hM))
          have hm'U : isStrictU m' = true := by
            have h01 : (gl2f m').2.1 = (gl2f m).2.1 := F3.toZMod_injective <| by
              have := congrArg (fun X ↦ X 0 1) hm'
              simpa [toMat, diagScale_negOne_apply] using this.symm
            have h10 : (gl2f m').2.2.1 = (gl2f m).2.2.1 := F3.toZMod_injective <| by
              have := congrArg (fun X ↦ X 1 0) hm'
              simpa [toMat, diagScale_negOne_apply] using this.symm
            simp only [isStrictU, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
              beq_eq_false_iff_ne] at hmU ⊢
            rw [h01, h10]; exact hmU
          have hcancel : ∀ a b : ZMod 3, (2 : ZMod 3) * a = 2 * b → a = b := by decide
          have hEq := kill_rep (diagScale negOneUnit '' S) (det_image_diagScale S hdet) hup'
            R' hloc' 12 (Or.inl rfl) ⟨toMat (gl2f d0), hd0 ▸ hD₀S, h12⟩ m' hm'U
            ⟨toMat (gl2f m), hm ▸ hM, hm'⟩
          have ha : 2 * M 0 0 = 2 * D₀ 0 0 := by
            have h1 := congrArg (fun X ↦ X 0 0) hm'
            have h2 := congrArg (fun X ↦ X 0 0) h12
            simp only [diagScale_negOne_00, toMat_00] at h1 h2
            rw [hm, hd0, toMat_00, toMat_00, h1, hEq.1, ← h2]
          have hd : 2 * M 1 1 = 2 * D₀ 1 1 := by
            have h1 := congrArg (fun X ↦ X 1 1) hm'
            have h2 := congrArg (fun X ↦ X 1 1) h12
            simp only [diagScale_negOne_11, toMat_11] at h1 h2
            rw [hm, hd0, toMat_11, toMat_11, h1, hEq.2, ← h2]
          exact Prod.ext (hcancel _ _ ha) (hcancel _ _ hd)
        · obtain ⟨R', hloc'⟩ := local_iff_image_diagScale negOneUnit S R hloc
          have hup' : ∀ X ∈ diagScale negOneUnit '' S, X 1 0 = 0 := by
            rintro _ ⟨X, hX, rfl⟩; simp [diagScale_negOne_apply, hup X hX]
          obtain ⟨m', hm'⟩ := exists_gl2_eq (diagScale negOneUnit (toMat (gl2f m)))
            (by rw [diagScale_det]; exact hdet _ (hm ▸ hM))
          have hm'U : isStrictU m' = true := by
            have h01 : (gl2f m').2.1 = (gl2f m).2.1 := F3.toZMod_injective <| by
              have := congrArg (fun X ↦ X 0 1) hm'
              simpa [toMat, diagScale_negOne_apply] using this.symm
            have h10 : (gl2f m').2.2.1 = (gl2f m).2.2.1 := F3.toZMod_injective <| by
              have := congrArg (fun X ↦ X 1 0) hm'
              simpa [toMat, diagScale_negOne_apply] using this.symm
            simp only [isStrictU, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
              beq_eq_false_iff_ne] at hmU ⊢
            rw [h01, h10]; exact hmU
          have hcancel : ∀ a b : ZMod 3, (2 : ZMod 3) * a = 2 * b → a = b := by decide
          have hEq := kill_rep (diagScale negOneUnit '' S) (det_image_diagScale S hdet) hup'
            R' hloc' 13 (Or.inr rfl) ⟨toMat (gl2f d0), hd0 ▸ hD₀S, h13⟩ m' hm'U
            ⟨toMat (gl2f m), hm ▸ hM, hm'⟩
          have ha : 2 * M 0 0 = 2 * D₀ 0 0 := by
            have h1 := congrArg (fun X ↦ X 0 0) hm'
            have h2 := congrArg (fun X ↦ X 0 0) h13
            simp only [diagScale_negOne_00, toMat_00] at h1 h2
            rw [hm, hd0, toMat_00, toMat_00, h1, hEq.1, ← h2]
          have hd : 2 * M 1 1 = 2 * D₀ 1 1 := by
            have h1 := congrArg (fun X ↦ X 1 1) hm'
            have h2 := congrArg (fun X ↦ X 1 1) h13
            simp only [diagScale_negOne_11, toMat_11] at h1 h2
            rw [hm, hd0, toMat_11, toMat_11, h1, hEq.2, ← h2]
          exact Prod.ext (hcancel _ _ ha) (hcancel _ _ hd)
    have hdiag_nz : ∀ x : S, x.1 0 0 ≠ 0 ∧ x.1 1 1 ≠ 0 := fun x ↦ by
      have hd := hdet x.1 x.2
      rw [Matrix.det_fin_two, hup x.1 x.2, mul_zero, sub_zero] at hd
      exact ⟨left_ne_zero_of_mul hd, right_ne_zero_of_mul hd⟩
    refine tetrahedron_of_triangular_rigid Subtype.val (Or.inl fun x ↦ hup x.1 x.2)
      (fun x ↦ (hdiag_nz x).1) (fun x ↦ (hdiag_nz x).2) R hloc ?_
    intro x y z u v w _ _ _
    exact ⟨(hconst u.1 u.2).trans (hconst x.1 x.2).symm,
      (hconst v.1 v.2).trans (hconst y.1 y.2).symm,
      (hconst w.1 w.2).trans (hconst z.1 z.2).symm⟩
  · push Not at hdiag
    have hsub : Subsingleton S := ⟨fun a b ↦ by
      by_contra hab
      obtain ⟨ia, hia⟩ := exists_gl2_eq a.1 (hdet a.1 a.2)
      obtain ⟨ib, hib⟩ := exists_gl2_eq b.1 (hdet b.1 b.2)
      have hne : ia ≠ ib := fun h ↦ hab (Subtype.ext (by rw [hia, hib, h]))
      have haU : isStrictU ia = true := by
        simp only [isStrictU, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne]
        have hb := hdiag a.1 a.2; have hc := hup a.1 a.2
        rw [hia] at hb hc; exact ⟨(toZMod_ne_zero_iff _).mp hb, (toZMod_eq_zero_iff _).mp hc⟩
      have hbU : isStrictU ib = true := by
        simp only [isStrictU, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne]
        have hb := hdiag b.1 b.2; have hc := hup b.1 b.2
        rw [hib] at hb hc; exact ⟨(toZMod_ne_zero_iff _).mp hb, (toZMod_eq_zero_iff _).mp hc⟩
      have kill_nodiag : ∀ (T : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))) (hdetT : ∀ M ∈ T, M.det ≠ 0)
          (hupT : ∀ M ∈ T, M 1 0 = 0) (hndT : ∀ M ∈ T, M 0 1 ≠ 0)
          (RT : Triple T → Triple T) (hlocT : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = RT q)
          (x y : Fin 48), x ∈ ([18, 24, 19, 25] : List (Fin 48)) → isStrictU y = true → x ≠ y →
          toMat (gl2f x) ∈ T → toMat (gl2f y) ∈ T → False := by
        intro T hdetT hupT hndT RT hlocT x y hx hy hxy hxT hyT
        obtain ⟨t, ht⟩ := b2NoDiag_covered x y hx hy hxy
        refine refTree_sound T hdetT RT hlocT forbNotB2Diag ?_ 4 t [x, y] ?_
          (List.all_eq_true.mp check_b2NoDiagCerts (x, y, t) ht)
        · intro i hi hmem
          simp only [forbNotB2Diag, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
            beq_iff_eq, beq_eq_false_iff_ne] at hi
          rcases hi with hc | ⟨hb, _⟩
          · exact hc ((toZMod_eq_zero_iff _).mp (hupT _ hmem))
          · exact hndT _ hmem ((toZMod_eq_zero_iff _).mpr hb)
        · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> assumption
      rcases strictU_rep_or_scaled ia haU with hrep | ⟨ia', hia', heqa⟩
      · exact kill_nodiag S hdet hup hdiag R hloc ia ib hrep hbU hne (hia ▸ a.2) (hib ▸ b.2)
      · obtain ⟨R', hloc'⟩ := local_iff_image_diagScale negOneUnit S R hloc
        have hup' : ∀ X ∈ diagScale negOneUnit '' S, X 1 0 = 0 := by
          rintro _ ⟨X, hX, rfl⟩; simp [diagScale_negOne_apply, hup X hX]
        have hnd' : ∀ X ∈ diagScale negOneUnit '' S, X 0 1 ≠ 0 := by
          rintro _ ⟨X, hX, rfl⟩; simp [diagScale_negOne_apply, hdiag X hX]
        obtain ⟨ib', hib'⟩ := exists_gl2_eq (diagScale negOneUnit (toMat (gl2f ib)))
          (by rw [diagScale_det]; exact hdet _ (hib ▸ b.2))
        have hib'U : isStrictU ib' = true := by
          have h01 : (gl2f ib').2.1 = (gl2f ib).2.1 := F3.toZMod_injective <| by
            have := congrArg (fun X ↦ X 0 1) hib'
            simpa [toMat, diagScale_negOne_apply] using this.symm
          have h10 : (gl2f ib').2.2.1 = (gl2f ib).2.2.1 := F3.toZMod_injective <| by
            have := congrArg (fun X ↦ X 1 0) hib'
            simpa [toMat, diagScale_negOne_apply] using this.symm
          simp only [isStrictU, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
            beq_eq_false_iff_ne] at hbU ⊢; rw [h01, h10]; exact hbU
        have hne' : ia' ≠ ib' := by
          intro hEq
          have hmat : diagScale negOneUnit (toMat (gl2f ia)) = diagScale negOneUnit (toMat (gl2f ib)) := by
            rw [← heqa, hEq, ← hib']
          have hmat2 := congrArg (diagScale negOneUnit⁻¹) hmat
          rw [diagScale_inv, diagScale_inv] at hmat2
          exact hne (gl2_injective hmat2)
        exact kill_nodiag (diagScale negOneUnit '' S) (det_image_diagScale S hdet) hup' hnd'
          R' hloc' ia' ib' hia' hib'U hne' ⟨toMat (gl2f ia), hia ▸ a.2, heqa.symm⟩
          ⟨toMat (gl2f ib), hib ▸ b.2, hib'⟩⟩
    exact isTetrahedronMap_of_subsingleton R

private theorem lower_triangular_tetrahedron_zmod_three
    (S : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))) (hdet : ∀ M ∈ S, M.det ≠ 0)
    (hlo : ∀ M ∈ S, M 0 1 = 0)
    (R : Triple S → Triple S) (hloc : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = R q) :
    IsTetrahedronMap R := by
  by_cases hdiag : ∃ D₀ ∈ S, D₀ 1 0 = 0
  · obtain ⟨D₀, hD₀S, hD₀c⟩ := hdiag
    have hconst : ∀ M ∈ S, (M 0 0, M 1 1) = (D₀ 0 0, D₀ 1 1) := by
      have kill_rep : ∀ (T : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))) (hdetT : ∀ M ∈ T, M.det ≠ 0)
          (hloT : ∀ M ∈ T, M 0 1 = 0) (RT : Triple T → Triple T)
          (hlocT : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = RT q)
          (d0 : Fin 48) (hd0 : d0 = 12 ∨ d0 = 13) (hd0T : toMat (gl2f d0) ∈ T)
          (m : Fin 48) (hmL : isStrictL m = true) (hmT : toMat (gl2f m) ∈ T),
          (gl2f m).1 = (gl2f d0).1 ∧ (gl2f m).2.2.2 = (gl2f d0).2.2.2 := by
        intro T hdetT hloT RT hlocT d0 hd0 hd0T m hmL hmT
        by_contra hne
        have hforb : ∀ i, forbNotL2Keep d0 i = true → toMat (gl2f i) ∉ T := by
          intro i hi hmem
          simp only [forbNotL2Keep, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
            beq_iff_eq, beq_eq_false_iff_ne] at hi
          rcases hi with hb | ⟨hc, hne_d0⟩
          · exact hb ((toZMod_eq_zero_iff _).mp (hloT _ hmem))
          · have hd0c : (toMat (gl2f d0)) 1 0 = 0 := by rcases hd0 with rfl | rfl <;> rfl
            have hEq := eq_of_diagonal_mem_zmod_three T hdetT RT hlocT
              hmem hd0T (hloT _ hmem) ((toZMod_eq_zero_iff _).mpr hc) (hloT _ hd0T) hd0c
            exact hne_d0 (gl2_injective hEq)
        have hK : ∀ i ∈ ([d0, m] : List (Fin 48)), toMat (gl2f i) ∈ T := by
          intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> assumption
        rcases hd0 with rfl | rfl
        · have hne' : (gl2f m).1 ≠ .z1 ∨ (gl2f m).2.2.2 ≠ .z1 := by
            by_contra h; push Not at h; exact hne h
          obtain ⟨t, ht⟩ := l2Diag11_covered m hmL hne'
          exact refTree_sound T hdetT RT hlocT _ hforb 4 t [12, m] hK
            (List.all_eq_true.mp check_l2Diag11Certs (m, t) ht)
        · have hne' : (gl2f m).1 ≠ .z1 ∨ (gl2f m).2.2.2 ≠ .z2 := by
            by_contra h; push Not at h; exact hne h
          obtain ⟨t, ht⟩ := l2Diag12_covered m hmL hne'
          exact refTree_sound T hdetT RT hlocT _ hforb 4 t [13, m] hK
            (List.all_eq_true.mp check_l2Diag12Certs (m, t) ht)
      intro M hM
      by_cases hMc : M 1 0 = 0
      · have hEq := eq_of_diagonal_mem_zmod_three S hdet R hloc
          hM hD₀S (hlo M hM) hMc (hlo D₀ hD₀S) hD₀c
        rw [hEq]
      · obtain ⟨d0, hd0⟩ := exists_gl2_eq D₀ (hdet D₀ hD₀S)
        obtain ⟨m, hm⟩ := exists_gl2_eq M (hdet M hM)
        have hmL : isStrictL m = true := by
          simp only [isStrictL, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
            beq_eq_false_iff_ne]
          have hb := hlo M hM
          rw [hm] at hb hMc
          exact ⟨(toZMod_eq_zero_iff _).mp hb, (toZMod_ne_zero_iff _).mp hMc⟩
        have hd0_diag : (gl2f d0).2.1 = .z0 ∧ (gl2f d0).2.2.1 = .z0 := by
          have hb := hlo D₀ hD₀S
          rw [hd0] at hb hD₀c
          exact ⟨(toZMod_eq_zero_iff _).mp hb, (toZMod_eq_zero_iff _).mp hD₀c⟩
        rcases diag_rep_or_scaled d0 hd0_diag with rfl | rfl | h12 | h13
        · have hEq := kill_rep S hdet hlo R hloc 12 (Or.inl rfl) (hd0 ▸ hD₀S) m hmL (hm ▸ hM)
          rw [hm, hd0]; exact Prod.ext (congrArg F3.toZMod hEq.1) (congrArg F3.toZMod hEq.2)
        · have hEq := kill_rep S hdet hlo R hloc 13 (Or.inr rfl) (hd0 ▸ hD₀S) m hmL (hm ▸ hM)
          rw [hm, hd0]; exact Prod.ext (congrArg F3.toZMod hEq.1) (congrArg F3.toZMod hEq.2)
        · obtain ⟨R', hloc'⟩ := local_iff_image_diagScale negOneUnit S R hloc
          have hlo' : ∀ X ∈ diagScale negOneUnit '' S, X 0 1 = 0 := by
            rintro _ ⟨X, hX, rfl⟩; simp [diagScale_negOne_apply, hlo X hX]
          obtain ⟨m', hm'⟩ := exists_gl2_eq (diagScale negOneUnit (toMat (gl2f m)))
            (by rw [diagScale_det]; exact hdet _ (hm ▸ hM))
          have hm'L : isStrictL m' = true := by
            have h01 : (gl2f m').2.1 = (gl2f m).2.1 := F3.toZMod_injective <| by
              have := congrArg (fun X ↦ X 0 1) hm'
              simpa [toMat, diagScale_negOne_apply] using this.symm
            have h10 : (gl2f m').2.2.1 = (gl2f m).2.2.1 := F3.toZMod_injective <| by
              have := congrArg (fun X ↦ X 1 0) hm'
              simpa [toMat, diagScale_negOne_apply] using this.symm
            simp only [isStrictL, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
              beq_eq_false_iff_ne] at hmL ⊢
            rw [h01, h10]; exact hmL
          have hcancel : ∀ a b : ZMod 3, (2 : ZMod 3) * a = 2 * b → a = b := by decide
          have hEq := kill_rep (diagScale negOneUnit '' S) (det_image_diagScale S hdet) hlo'
            R' hloc' 12 (Or.inl rfl) ⟨toMat (gl2f d0), hd0 ▸ hD₀S, h12⟩ m' hm'L
            ⟨toMat (gl2f m), hm ▸ hM, hm'⟩
          have ha : 2 * M 0 0 = 2 * D₀ 0 0 := by
            have h1 := congrArg (fun X ↦ X 0 0) hm'
            have h2 := congrArg (fun X ↦ X 0 0) h12
            simp only [diagScale_negOne_00, toMat_00] at h1 h2
            rw [hm, hd0, toMat_00, toMat_00, h1, hEq.1, ← h2]
          have hd : 2 * M 1 1 = 2 * D₀ 1 1 := by
            have h1 := congrArg (fun X ↦ X 1 1) hm'
            have h2 := congrArg (fun X ↦ X 1 1) h12
            simp only [diagScale_negOne_11, toMat_11] at h1 h2
            rw [hm, hd0, toMat_11, toMat_11, h1, hEq.2, ← h2]
          exact Prod.ext (hcancel _ _ ha) (hcancel _ _ hd)
        · obtain ⟨R', hloc'⟩ := local_iff_image_diagScale negOneUnit S R hloc
          have hlo' : ∀ X ∈ diagScale negOneUnit '' S, X 0 1 = 0 := by
            rintro _ ⟨X, hX, rfl⟩; simp [diagScale_negOne_apply, hlo X hX]
          obtain ⟨m', hm'⟩ := exists_gl2_eq (diagScale negOneUnit (toMat (gl2f m)))
            (by rw [diagScale_det]; exact hdet _ (hm ▸ hM))
          have hm'L : isStrictL m' = true := by
            have h01 : (gl2f m').2.1 = (gl2f m).2.1 := F3.toZMod_injective <| by
              have := congrArg (fun X ↦ X 0 1) hm'
              simpa [toMat, diagScale_negOne_apply] using this.symm
            have h10 : (gl2f m').2.2.1 = (gl2f m).2.2.1 := F3.toZMod_injective <| by
              have := congrArg (fun X ↦ X 1 0) hm'
              simpa [toMat, diagScale_negOne_apply] using this.symm
            simp only [isStrictL, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
              beq_eq_false_iff_ne] at hmL ⊢
            rw [h01, h10]; exact hmL
          have hcancel : ∀ a b : ZMod 3, (2 : ZMod 3) * a = 2 * b → a = b := by decide
          have hEq := kill_rep (diagScale negOneUnit '' S) (det_image_diagScale S hdet) hlo'
            R' hloc' 13 (Or.inr rfl) ⟨toMat (gl2f d0), hd0 ▸ hD₀S, h13⟩ m' hm'L
            ⟨toMat (gl2f m), hm ▸ hM, hm'⟩
          have ha : 2 * M 0 0 = 2 * D₀ 0 0 := by
            have h1 := congrArg (fun X ↦ X 0 0) hm'
            have h2 := congrArg (fun X ↦ X 0 0) h13
            simp only [diagScale_negOne_00, toMat_00] at h1 h2
            rw [hm, hd0, toMat_00, toMat_00, h1, hEq.1, ← h2]
          have hd : 2 * M 1 1 = 2 * D₀ 1 1 := by
            have h1 := congrArg (fun X ↦ X 1 1) hm'
            have h2 := congrArg (fun X ↦ X 1 1) h13
            simp only [diagScale_negOne_11, toMat_11] at h1 h2
            rw [hm, hd0, toMat_11, toMat_11, h1, hEq.2, ← h2]
          exact Prod.ext (hcancel _ _ ha) (hcancel _ _ hd)
    have hdiag_nz : ∀ x : S, x.1 0 0 ≠ 0 ∧ x.1 1 1 ≠ 0 := fun x ↦ by
      have hd := hdet x.1 x.2
      rw [Matrix.det_fin_two, hlo x.1 x.2, zero_mul, sub_zero] at hd
      exact ⟨left_ne_zero_of_mul hd, right_ne_zero_of_mul hd⟩
    refine tetrahedron_of_triangular_rigid Subtype.val (Or.inr fun x ↦ hlo x.1 x.2)
      (fun x ↦ (hdiag_nz x).1) (fun x ↦ (hdiag_nz x).2) R hloc ?_
    intro x y z u v w _ _ _
    exact ⟨(hconst u.1 u.2).trans (hconst x.1 x.2).symm,
      (hconst v.1 v.2).trans (hconst y.1 y.2).symm,
      (hconst w.1 w.2).trans (hconst z.1 z.2).symm⟩
  · push Not at hdiag
    have hsub : Subsingleton S := ⟨fun a b ↦ by
      by_contra hab
      obtain ⟨ia, hia⟩ := exists_gl2_eq a.1 (hdet a.1 a.2)
      obtain ⟨ib, hib⟩ := exists_gl2_eq b.1 (hdet b.1 b.2)
      have hne : ia ≠ ib := fun h ↦ hab (Subtype.ext (by rw [hia, hib, h]))
      have haL : isStrictL ia = true := by
        simp only [isStrictL, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne]
        have hb := hlo a.1 a.2; have hc := hdiag a.1 a.2
        rw [hia] at hb hc; exact ⟨(toZMod_eq_zero_iff _).mp hb, (toZMod_ne_zero_iff _).mp hc⟩
      have hbL : isStrictL ib = true := by
        simp only [isStrictL, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne]
        have hb := hlo b.1 b.2; have hc := hdiag b.1 b.2
        rw [hib] at hb hc; exact ⟨(toZMod_eq_zero_iff _).mp hb, (toZMod_ne_zero_iff _).mp hc⟩
      have kill_nodiag : ∀ (T : Set (Matrix (Fin 2) (Fin 2) (ZMod 3))) (hdetT : ∀ M ∈ T, M.det ≠ 0)
          (hloT : ∀ M ∈ T, M 0 1 = 0) (hndT : ∀ M ∈ T, M 1 0 ≠ 0)
          (RT : Triple T → Triple T) (hlocT : ∀ q q', LocalEquation Subtype.val q q' ↔ q' = RT q)
          (x y : Fin 48), x ∈ ([14, 16, 15, 17] : List (Fin 48)) → isStrictL y = true → x ≠ y →
          toMat (gl2f x) ∈ T → toMat (gl2f y) ∈ T → False := by
        intro T hdetT hloT hndT RT hlocT x y hx hy hxy hxT hyT
        obtain ⟨t, ht⟩ := l2NoDiag_covered x y hx hy hxy
        refine refTree_sound T hdetT RT hlocT forbNotL2Diag ?_ 4 t [x, y] ?_
          (List.all_eq_true.mp check_l2NoDiagCerts (x, y, t) ht)
        · intro i hi hmem
          simp only [forbNotL2Diag, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
            beq_iff_eq, beq_eq_false_iff_ne] at hi
          rcases hi with hb | ⟨_, hc⟩
          · exact hb ((toZMod_eq_zero_iff _).mp (hloT _ hmem))
          · exact hndT _ hmem ((toZMod_eq_zero_iff _).mpr hc)
        · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> assumption
      rcases strictL_rep_or_scaled ia haL with hrep | ⟨ia', hia', heqa⟩
      · exact kill_nodiag S hdet hlo hdiag R hloc ia ib hrep hbL hne (hia ▸ a.2) (hib ▸ b.2)
      · obtain ⟨R', hloc'⟩ := local_iff_image_diagScale negOneUnit S R hloc
        have hlo' : ∀ X ∈ diagScale negOneUnit '' S, X 0 1 = 0 := by
          rintro _ ⟨X, hX, rfl⟩; simp [diagScale_negOne_apply, hlo X hX]
        have hnd' : ∀ X ∈ diagScale negOneUnit '' S, X 1 0 ≠ 0 := by
          rintro _ ⟨X, hX, rfl⟩; simp [diagScale_negOne_apply, hdiag X hX]
        obtain ⟨ib', hib'⟩ := exists_gl2_eq (diagScale negOneUnit (toMat (gl2f ib)))
          (by rw [diagScale_det]; exact hdet _ (hib ▸ b.2))
        have hib'L : isStrictL ib' = true := by
          have h01 : (gl2f ib').2.1 = (gl2f ib).2.1 := F3.toZMod_injective <| by
            have := congrArg (fun X ↦ X 0 1) hib'
            simpa [toMat, diagScale_negOne_apply] using this.symm
          have h10 : (gl2f ib').2.2.1 = (gl2f ib).2.2.1 := F3.toZMod_injective <| by
            have := congrArg (fun X ↦ X 1 0) hib'
            simpa [toMat, diagScale_negOne_apply] using this.symm
          simp only [isStrictL, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
            beq_eq_false_iff_ne] at hbL ⊢; rw [h01, h10]; exact hbL
        have hne' : ia' ≠ ib' := by
          intro hEq
          have hmat : diagScale negOneUnit (toMat (gl2f ia)) = diagScale negOneUnit (toMat (gl2f ib)) := by
            rw [← heqa, hEq, ← hib']
          have hmat2 := congrArg (diagScale negOneUnit⁻¹) hmat
          rw [diagScale_inv, diagScale_inv] at hmat2
          exact hne (gl2_injective hmat2)
        exact kill_nodiag (diagScale negOneUnit '' S) (det_image_diagScale S hdet) hlo' hnd'
          R' hloc' ia' ib' hia' hib'L hne' ⟨toMat (gl2f ia), hia ▸ a.2, heqa.symm⟩
          ⟨toMat (gl2f ib), hib ▸ b.2, hib'⟩⟩
    exact isTetrahedronMap_of_subsingleton R

end ZModThree

open ZModThree in
/-- T-GL2-FIN holds over the field with three elements: every subset of `GL₂(ZMod 3)` whose
inclusion family satisfies the original all-input/all-output local Lax iff is a tetrahedron
map. -/
theorem finiteInclusionClaim_zmod_three : FiniteInclusionClaim (ZMod 3) := by
  intro S _ hdet R hloc
  by_cases hJ : swapMat (ZMod 3) ∈ S
  · exact tetrahedron_of_mem_swap S R hloc hJ
  · rcases triangular_of_not_swap S hdet R hloc hJ with hup | hlo
    · exact upper_triangular_tetrahedron_zmod_three S hdet hup R hloc
    · exact lower_triangular_tetrahedron_zmod_three S hdet hlo R hloc

end IntegrableSystems.Simplex.OP4FiniteFields
