module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.DirectionGeometry

/-! The at-most-two-points-per-level argument, separated from the analytic
parallel-plane exclusion that supplies its plane-triangle hypothesis. -/

@[expose] public section

noncomputable section
namespace IntegrableSystems.Simplex.TetrahedronPolytopes

theorem detRows_eq_zero_of_collinear (p q r s : Z3)
    (hcol : Collinear ℝ ({embed p, embed q, embed r} : Set R3)) :
    detRows (p - s) (q - s) (r - s) = 0 := by
  obtain ⟨v, hv⟩ :=
    (collinear_iff_of_mem (by simp : embed p ∈ ({embed p, embed q, embed r} : Set R3))).mp hcol
  obtain ⟨a, ha⟩ := hv (embed q) (by simp)
  obtain ⟨b, hb⟩ := hv (embed r) (by simp)
  have hreal : (detRows (p - s) (q - s) (r - s) : ℝ) = 0 := by
    rw [← detRows_embed]
    simp [map_sub, ha, hb, vadd_eq_add, Matrix.det_fin_three]
    ring
  exact_mod_cast hreal

theorem detRows_same_smul (d : ℤ) (u v w : Z3) :
    detRows (d • u) (d • v) (d • w) = d ^ 3 * detRows u v w := by
  simp [detRows, Matrix.det_fin_three]
  ring

theorem three_equal_scale_directions_not_collinear (G : Fin 4 → Z3)
    (hG : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      |detRows (G a) (G b) (G c)| = 1)
    (p q r s : Z3) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (d : ℤ) (hd : d ≠ 0) (a b c : Fin 4)
    (hp : p - s = d • G a) (hq : q - s = d • G b) (hr : r - s = d • G c) :
    ¬Collinear ℝ ({embed p, embed q, embed r} : Set R3) := by
  have hab : a ≠ b := by
    intro heq
    apply hpq
    apply sub_left_injective (b := s)
    change p - s = q - s
    rw [hp, hq, heq]
  have hac : a ≠ c := by
    intro heq
    apply hpr
    apply sub_left_injective (b := s)
    change p - s = r - s
    rw [hp, hr, heq]
  have hbc : b ≠ c := by
    intro heq
    apply hqr
    apply sub_left_injective (b := s)
    change q - s = r - s
    rw [hq, hr, heq]
  have hdet := hG a b c hab hac hbc
  have hdet0 : detRows (G a) (G b) (G c) ≠ 0 := by
    intro heq
    rw [heq, abs_zero] at hdet
    norm_num at hdet
  intro hcol
  have hzero := detRows_eq_zero_of_collinear p q r s hcol
  rw [hp, hq, hr, detRows_same_smul] at hzero
  exact (mul_ne_zero (pow_ne_zero 3 hd) hdet0) hzero

private theorem exists_off_level {L : Finset Z3} (φ : Z3 → ℤ)
    (hnot : ¬Collinear ℝ (embed '' (L : Set Z3)))
    (hplane : ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ L, φ p = φ q → φ p = φ r →
      Collinear ℝ ({embed p, embed q, embed r} : Set R3))
    {p q : Z3} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    ∃ s ∈ L, φ s ≠ φ p := by
  by_contra! hall
  apply hnot
  apply (collinear_iff_of_mem (Set.mem_image_of_mem embed hp)).mpr
  refine ⟨embed q - embed p, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have hcol := hplane p hp q hq r hr (hall q hq).symm (hall r hr).symm
  have hrline := hcol.mem_affineSpan_of_mem_of_ne
    (p₁ := embed p) (p₂ := embed q) (p₃ := embed r) (by simp) (by simp) (by simp)
    (show embed p ≠ embed q from fun heq => hpq (embed_injective heq))
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hrline
  exact ⟨t, by simpa only [AffineMap.lineMap_apply_module', vsub_eq_sub, vadd_eq_add] using ht.symm⟩

theorem fibres_card_le_two_of_plane_exclusion (L : Finset Z3) (φ : Z3 → ℤ)
    (G : Fin 4 → Z3)
    (hG : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      |detRows (G a) (G b) (G c)| = 1)
    (hnot : ¬Collinear ℝ (embed '' (L : Set Z3)))
    (hplane : ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ L, φ p = φ q → φ p = φ r →
      Collinear ℝ ({embed p, embed q, embed r} : Set R3))
    (hdirs : ∀ p ∈ L, ∀ q ∈ L, φ p ≠ φ q →
      ∃ a : Fin 4, q - p = (φ q - φ p) • G a) :
    ∀ t : ℤ, (L.filter (fun p => φ p = t)).card ≤ 2 := by
  intro t
  by_contra! hn
  obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card_iff.mp hn
  obtain ⟨hp, hpt⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq, hqt⟩ := Finset.mem_filter.mp hq
  obtain ⟨hr, hrt⟩ := Finset.mem_filter.mp hr
  obtain ⟨s, hs, hsp⟩ := exists_off_level φ hnot hplane hp hq hpq
  obtain ⟨a, ha⟩ := hdirs s hs p hp hsp
  obtain ⟨b, hb⟩ := hdirs s hs q hq (by omega)
  obtain ⟨c, hc⟩ := hdirs s hs r hr (by omega)
  have hb' : q - s = (φ p - φ s) • G b := by simpa only [hpt, hqt] using hb
  have hc' : r - s = (φ p - φ s) • G c := by simpa only [hpt, hrt] using hc
  exact three_equal_scale_directions_not_collinear G hG p q r s hpq hpr hqr
    (φ p - φ s) (by omega) a b c ha hb' hc'
    (hplane p hp q hq r hr (by omega) (by omega))

theorem triangleLevelProperty_of_level_bounds {α : Type*} [DecidableEq α]
    (L : Finset α) (φ : α → ℤ) (hlevels : (L.image φ).card ≤ 2)
    (hfibres : ∀ t : ℤ, (L.filter (fun p => φ p = t)).card ≤ 2) :
    TriangleLevelProperty L φ := by
  intro p hp q hq r hr hpq hpr hqr
  constructor
  · by_contra! hn
    obtain ⟨hpq', hpr', hqr'⟩ := hn
    have hcard : ({φ p, φ q, φ r} : Finset ℤ).card = 3 :=
      Finset.card_eq_three.mpr ⟨φ p, φ q, φ r, hpq', hpr', hqr', rfl⟩
    have hsub : ({φ p, φ q, φ r} : Finset ℤ) ⊆ L.image φ := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨Finset.mem_image_of_mem φ hp, Finset.mem_image_of_mem φ hq,
        Finset.mem_image_of_mem φ hr⟩
    have := Finset.card_le_card hsub
    omega
  · rintro ⟨hpq', hqr'⟩
    have hcard : ({p, q, r} : Finset α).card = 3 :=
      Finset.card_eq_three.mpr ⟨p, q, r, hpq, hpr, hqr, rfl⟩
    have hsub : ({p, q, r} : Finset α) ⊆ L.filter (fun p' => φ p' = φ p) := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_filter]
      exact ⟨⟨hp, trivial⟩, ⟨hq, hpq'.symm⟩, ⟨hr, (hpq'.trans hqr').symm⟩⟩
    have := Finset.card_le_card hsub
    have := hfibres (φ p)
    omega

private theorem d0_direction_of_common_zero {p q : Z3} (hoff : d0Phi p ≠ d0Phi q)
    (hzero : segmentDet d0F (q - p) = 0 ∧ segmentDet d0R (q - p) = 0) :
    ∃ a : Fin 4, q - p = (d0Phi q - d0Phi p) • d0Lines a := by
  obtain ⟨hy, hz⟩ := d0_slopes_of_common_zero hoff hzero
  rcases hy with hy | hy <;> rcases hz with hz | hz
  · refine ⟨0, ?_⟩
    ext i
    fin_cases i <;> simp [d0Lines, d0Phi] <;> omega
  · refine ⟨1, ?_⟩
    ext i
    fin_cases i <;> simp [d0Lines, d0Phi] <;> omega
  · refine ⟨2, ?_⟩
    ext i
    fin_cases i <;> simp [d0Lines, d0Phi] <;> omega
  · refine ⟨3, ?_⟩
    ext i
    fin_cases i <;> simp [d0Lines, d0Phi] <;> omega

/-- Orient every b0 exceptional line to functional increment one. -/
def b0UnitLines : Fin 4 → Z3 := ![b0Lines 1, b0Lines 3, -b0Lines 0, b0Lines 2]

theorem b0UnitLines_unimodular : ∀ a b c : Fin 4,
    a ≠ b → a ≠ c → b ≠ c → |detRows (b0UnitLines a) (b0UnitLines b) (b0UnitLines c)| = 1 := by
  decide

private theorem b0_direction_of_common_zero {p q : Z3} (hoff : b0Phi p ≠ b0Phi q)
    (hzero : segmentDet b0F (q - p) = 0 ∧ segmentDet b0R (q - p) = 0) :
    ∃ a : Fin 4, q - p = (b0Phi q - b0Phi p) • b0UnitLines a := by
  have hu : ![(q - p) 0, (q - p) 1, (q - p) 2] = q - p := by
    ext i
    fin_cases i <;> rfl
  have h := (b0_common_zero ((q - p) 0) ((q - p) 1) ((q - p) 2)).mp
    (by simpa only [hu] using hzero)
  simp only [Pi.sub_apply] at h
  simp only [b0Phi] at hoff
  rcases h with hik | ⟨hik, hj⟩
  · exact (by omega : False).elim
  · rcases hik with hi | hk <;> rcases hj with hj | hj
    · refine ⟨2, ?_⟩
      ext i
      fin_cases i <;> simp [b0UnitLines, b0Lines, b0Phi] <;> omega
    · refine ⟨0, ?_⟩
      ext i
      fin_cases i <;> simp [b0UnitLines, b0Lines, b0Phi] <;> omega
    · refine ⟨3, ?_⟩
      ext i
      fin_cases i <;> simp [b0UnitLines, b0Lines, b0Phi] <;> omega
    · refine ⟨1, ?_⟩
      ext i
      fin_cases i <;> simp [b0UnitLines, b0Lines, b0Phi] <;> omega

theorem d0_triangle_levels_of_common_zeros_and_plane_exclusion {L : Finset Z3}
    (hunit : characteristicMV d0F L = 1)
    (hzero : ∀ p ∈ L, ∀ q ∈ L,
      segmentDet d0F (q - p) = 0 ∧ segmentDet d0R (q - p) = 0)
    (hplane : ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ L, d0Phi p = d0Phi q → d0Phi p = d0Phi r →
      Collinear ℝ ({embed p, embed q, embed r} : Set R3)) :
    TriangleLevelProperty L d0Phi := by
  apply triangleLevelProperty_of_level_bounds L d0Phi
    (d0_levels_card_le_two_of_common_zeros hunit hzero)
  exact fibres_card_le_two_of_plane_exclusion L d0Phi d0Lines d0Lines_unimodular
    (d0_not_collinear_of_unit hunit) hplane
    (fun p hp q hq hoff => d0_direction_of_common_zero hoff (hzero p hp q hq))

theorem b0_triangle_levels_of_common_zeros_and_plane_exclusion {L : Finset Z3}
    (hunit : characteristicMV b0F L = 1)
    (hzero : ∀ p ∈ L, ∀ q ∈ L,
      segmentDet b0F (q - p) = 0 ∧ segmentDet b0R (q - p) = 0)
    (hplane : ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ L, b0Phi p = b0Phi q → b0Phi p = b0Phi r →
      Collinear ℝ ({embed p, embed q, embed r} : Set R3)) :
    TriangleLevelProperty L b0Phi := by
  apply triangleLevelProperty_of_level_bounds L b0Phi
    (b0_levels_card_le_two_of_common_zeros hunit hzero)
  exact fibres_card_le_two_of_plane_exclusion L b0Phi b0UnitLines b0UnitLines_unimodular
    (b0_not_collinear_of_unit hunit) hplane
    (fun p hp q hq hoff => b0_direction_of_common_zero hoff (hzero p hp q hq))

end IntegrableSystems.Simplex.TetrahedronPolytopes
