module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.LevelGeometry

/-! Three distinct first-coordinate levels force a common-zero d0 support
onto one affine line. This is the coordinate form of the off-plane direction
argument and does not assume that differences are primitive. -/

@[expose] public section

noncomputable section
namespace IntegrableSystems.Simplex.TetrahedronPolytopes

private theorem two_slopes_global {α : Type*} [DecidableEq α]
    (L : Finset α) (f g : α → ℤ) {a b c : α}
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L)
    (hab : f a ≠ f b) (hac : f a ≠ f c) (hbc : f b ≠ f c)
    (h : ∀ p ∈ L, ∀ q ∈ L, f p ≠ f q →
      g q = g p ∨ g q + f q = g p + f p) :
    (∀ p ∈ L, g p = g a) ∨ (∀ p ∈ L, g p + f p = g a + f a) := by
  have hab' := h a ha b hb hab
  have hac' := h a ha c hc hac
  have hbc' := h b hb c hc hbc
  have hp (q : α) (hq : q ∈ L) (p : α) (hpl : p ∈ L) :
      f p = f q ∨ g p = g q ∨ g p + f p = g q + f q := by
    by_cases heq : f q = f p
    · exact Or.inl heq.symm
    · exact Or.inr (h q hq p hpl heq)
  rcases hab' with hab' | hab'
  · have hc' : g c = g a := by omega
    left
    intro p hpl
    have hpa := hp a ha p hpl
    have hpb := hp b hb p hpl
    have hpc := hp c hc p hpl
    omega
  · have hc' : g c + f c = g a + f a := by omega
    right
    intro p hpl
    have hpa := hp a ha p hpl
    have hpb := hp b hb p hpl
    have hpc := hp c hc p hpl
    omega

theorem d0_collinear_of_three_levels {L : Finset Z3} {a b c : Z3}
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L)
    (hab : a 0 ≠ b 0) (hac : a 0 ≠ c 0) (hbc : b 0 ≠ c 0)
    (h : ∀ p ∈ L, ∀ q ∈ L, p 0 ≠ q 0 →
      (q 1 = p 1 ∨ q 1 + q 0 = p 1 + p 0) ∧
      (q 2 = p 2 ∨ q 2 + q 0 = p 2 + p 0)) :
    Collinear ℝ (embed '' (L : Set Z3)) := by
  have hy := two_slopes_global L (fun p => p 0) (fun p => p 1) ha hb hc hab hac hbc
    (fun p hp q hq heq => (h p hp q hq heq).1)
  have hz := two_slopes_global L (fun p => p 0) (fun p => p 2) ha hb hc hab hac hbc
    (fun p hp q hq heq => (h p hp q hq heq).2)
  apply (collinear_iff_of_mem (Set.mem_image_of_mem embed ha)).mpr
  rcases hy with hy | hy <;> rcases hz with hz | hz
  · refine ⟨embed (d0Lines 0), ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨((p 0 - a 0 : ℤ) : ℝ), ?_⟩
    have hyp := hy p hp
    have hzp := hz p hp
    ext i
    fin_cases i <;> simp [embed, d0Lines, hyp, hzp]
  · refine ⟨embed (d0Lines 1), ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨((p 0 - a 0 : ℤ) : ℝ), ?_⟩
    have hyp := hy p hp
    have hzp : (p 2 : ℝ) + p 0 = (a 2 : ℝ) + a 0 := by exact_mod_cast hz p hp
    ext i
    fin_cases i <;> simp [embed, d0Lines, hyp]
    linarith
  · refine ⟨embed (d0Lines 2), ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨((p 0 - a 0 : ℤ) : ℝ), ?_⟩
    have hyp : (p 1 : ℝ) + p 0 = (a 1 : ℝ) + a 0 := by exact_mod_cast hy p hp
    have hzp := hz p hp
    ext i
    fin_cases i <;> simp [embed, d0Lines, hzp]
    linarith
  · refine ⟨embed (d0Lines 3), ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨((p 0 - a 0 : ℤ) : ℝ), ?_⟩
    have hyp : (p 1 : ℝ) + p 0 = (a 1 : ℝ) + a 0 := by exact_mod_cast hy p hp
    have hzp : (p 2 : ℝ) + p 0 = (a 2 : ℝ) + a 0 := by exact_mod_cast hz p hp
    ext i
    fin_cases i <;> simp [embed, d0Lines] <;> linarith

theorem d0_slopes_of_common_zero {p q : Z3} (hoff : p 0 ≠ q 0)
    (hzero : segmentDet d0F (q - p) = 0 ∧ segmentDet d0R (q - p) = 0) :
    (q 1 = p 1 ∨ q 1 + q 0 = p 1 + p 0) ∧
      (q 2 = p 2 ∨ q 2 + q 0 = p 2 + p 0) := by
  have hu : ![(q - p) 0, (q - p) 1, (q - p) 2] = q - p := by
    ext i
    fin_cases i <;> rfl
  have h := (d0_common_zero ((q - p) 0) ((q - p) 1) ((q - p) 2)).mp
    (by simpa only [hu] using hzero)
  simp only [Pi.sub_apply] at h
  constructor <;> omega

/-- Parity and segment lower bounds will provide the common-zero hypothesis.
Once it is available, three occupied functional levels contradict the
already-proved dimension-one exclusion. No primitivity is needed here. -/
theorem d0_levels_card_le_two_of_common_zeros {L : Finset Z3}
    (hunit : characteristicMV d0F L = 1)
    (hzero : ∀ p ∈ L, ∀ q ∈ L,
      segmentDet d0F (q - p) = 0 ∧ segmentDet d0R (q - p) = 0) :
    (L.image d0Phi).card ≤ 2 := by
  by_contra! hn
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hn
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
  apply d0_not_collinear_of_unit hunit
  exact d0_collinear_of_three_levels hp hq hr hab hac hbc
    (fun a ha b hb hoff => d0_slopes_of_common_zero hoff (hzero a ha b hb))

theorem b0_slopes_of_common_zero {p q : Z3} (hoff : b0Phi p ≠ b0Phi q)
    (hzero : segmentDet b0F (q - p) = 0 ∧ segmentDet b0R (q - p) = 0) :
    (q 1 + q 2 = p 1 + p 2 ∨ q 1 + q 2 + b0Phi q = p 1 + p 2 + b0Phi p) ∧
      (-q 0 = -p 0 ∨ -q 0 + b0Phi q = -p 0 + b0Phi p) := by
  have hu : ![(q - p) 0, (q - p) 1, (q - p) 2] = q - p := by
    ext i
    fin_cases i <;> rfl
  have h := (b0_common_zero ((q - p) 0) ((q - p) 1) ((q - p) 2)).mp
    (by simpa only [hu] using hzero)
  simp only [Pi.sub_apply] at h
  simp only [b0Phi] at hoff ⊢
  constructor <;> omega

theorem b0_collinear_of_three_levels {L : Finset Z3} {a b c : Z3}
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L)
    (hab : b0Phi a ≠ b0Phi b) (hac : b0Phi a ≠ b0Phi c) (hbc : b0Phi b ≠ b0Phi c)
    (hzero : ∀ p ∈ L, ∀ q ∈ L,
      segmentDet b0F (q - p) = 0 ∧ segmentDet b0R (q - p) = 0) :
    Collinear ℝ (embed '' (L : Set Z3)) := by
  have hy := two_slopes_global L b0Phi (fun p => p 1 + p 2) ha hb hc hab hac hbc
    (fun p hp q hq heq => (b0_slopes_of_common_zero heq (hzero p hp q hq)).1)
  have hz := two_slopes_global L b0Phi (fun p => -p 0) ha hb hc hab hac hbc
    (fun p hp q hq heq => (b0_slopes_of_common_zero heq (hzero p hp q hq)).2)
  apply (collinear_iff_of_mem (Set.mem_image_of_mem embed ha)).mpr
  rcases hy with hy | hy <;> rcases hz with hz | hz
  · refine ⟨embed (b0Lines 1), ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨((b0Phi p - b0Phi a : ℤ) : ℝ), ?_⟩
    have hyp : (p 1 : ℝ) + p 2 = (a 1 : ℝ) + a 2 := by exact_mod_cast hy p hp
    have hzp : -(p 0 : ℝ) = -(a 0 : ℝ) := by exact_mod_cast hz p hp
    ext i
    fin_cases i <;> simp [embed, b0Lines, b0Phi] <;> norm_cast at hyp hzp ⊢ <;> omega
  · refine ⟨embed (b0Lines 3), ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨((b0Phi p - b0Phi a : ℤ) : ℝ), ?_⟩
    have hyp : (p 1 : ℝ) + p 2 = (a 1 : ℝ) + a 2 := by exact_mod_cast hy p hp
    have hzp : -(p 0 : ℝ) + b0Phi p = -(a 0 : ℝ) + b0Phi a := by exact_mod_cast hz p hp
    simp only [b0Phi, Int.cast_sub] at hzp
    ext i
    fin_cases i <;> simp [embed, b0Lines, b0Phi] <;> norm_cast at hyp hzp ⊢ <;> omega
  · refine ⟨-embed (b0Lines 0), ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨((b0Phi p - b0Phi a : ℤ) : ℝ), ?_⟩
    have hyp : (p 1 : ℝ) + p 2 + b0Phi p = (a 1 : ℝ) + a 2 + b0Phi a := by
      exact_mod_cast hy p hp
    have hzp : -(p 0 : ℝ) = -(a 0 : ℝ) := by exact_mod_cast hz p hp
    simp only [b0Phi, Int.cast_sub] at hyp
    ext i
    fin_cases i <;> simp [embed, b0Lines, b0Phi] <;> norm_cast at hyp hzp ⊢ <;> omega
  · refine ⟨embed (b0Lines 2), ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨((b0Phi p - b0Phi a : ℤ) : ℝ), ?_⟩
    have hyp : (p 1 : ℝ) + p 2 + b0Phi p = (a 1 : ℝ) + a 2 + b0Phi a := by
      exact_mod_cast hy p hp
    have hzp : -(p 0 : ℝ) + b0Phi p = -(a 0 : ℝ) + b0Phi a := by exact_mod_cast hz p hp
    simp only [b0Phi, Int.cast_sub] at hyp hzp
    ext i
    fin_cases i <;> simp [embed, b0Lines, b0Phi] <;> norm_cast at hyp hzp ⊢ <;> omega

theorem b0_levels_card_le_two_of_common_zeros {L : Finset Z3}
    (hunit : characteristicMV b0F L = 1)
    (hzero : ∀ p ∈ L, ∀ q ∈ L,
      segmentDet b0F (q - p) = 0 ∧ segmentDet b0R (q - p) = 0) :
    (L.image b0Phi).card ≤ 2 := by
  by_contra! hn
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hn
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
  exact b0_not_collinear_of_unit hunit (b0_collinear_of_three_levels hp hq hr hab hac hbc hzero)

end IntegrableSystems.Simplex.TetrahedronPolytopes
