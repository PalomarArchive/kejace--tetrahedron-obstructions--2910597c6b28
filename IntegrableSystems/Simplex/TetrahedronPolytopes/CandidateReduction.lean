module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.Normalization
public import IntegrableSystems.Simplex.TetrahedronPolytopes.SmallLatticeSupport
public import IntegrableSystems.Simplex.TetrahedronPolytopes.D0Enumeration
public import IntegrableSystems.Simplex.TetrahedronPolytopes.B0Enumeration
public import IntegrableSystems.Simplex.TetrahedronPolytopes.LevelGeometry
public import IntegrableSystems.Simplex.TetrahedronPolytopes.GeneratorReduction

/-!
# From two-level signed differences to the checked candidate lists

The geometric hypotheses are explicit: the triangle-level property and the
signed-generator condition on differences between distinct levels. This file
proves the remaining finite-set and translation argument.
-/

@[expose] public section

noncomputable section
open scoped Pointwise
namespace IntegrableSystems.Simplex.TetrahedronPolytopes

private theorem card_translate (p : Z3) (S : Finset Z3) : ({p} + S).card = S.card := by
  exact Finset.card_singleton_add p S

private theorem translate_of_normalize_mem {L S : Finset Z3} (p : Z3)
    (hL : L = {p} + S) {candidates : List (Finset Z3)}
    (hmem : normalizeSupport S ∈ candidates) :
    ∃ t : Z3, ∃ C ∈ candidates, L = {t} + C := by
  obtain ⟨t, ht⟩ := eq_translate_normalizeSupport S
  refine ⟨p + t, normalizeSupport S, hmem, ?_⟩
  rw [hL]
  conv_lhs => rw [ht, ← add_assoc]
  simp

private theorem red_pair_differences {φ : Z3 →+ ℤ} {p q r : Z3}
    (hqr : q ≠ r) (hlevel : φ q = φ r) (hoff : φ p ≠ φ q) :
    q - p ≠ r - p ∧ q - p ≠ -(r - p) := by
  constructor
  · intro h
    exact hqr (sub_left_injective h)
  · intro h
    have hh := congrArg φ h
    simp only [map_sub, map_neg] at hh
    omega

theorem triangle_translate_mem_candidates {G : Fin 4 → Z3}
    {candidates : List (Finset Z3)} (hEnum : EnumerationChecked G candidates)
    (φ : Z3 →+ ℤ) (p q r : Z3) (hqr : q ≠ r)
    (hlevel : φ q = φ r) (hoff : φ p ≠ φ q)
    (hz : q - p ∈ signedLineGenerators G) (hz' : r - p ∈ signedLineGenerators G) :
    ∃ t : Z3, ∃ C ∈ candidates, ({p, q, r} : Finset Z3) = {t} + C := by
  apply translate_of_normalize_mem p
  · change _ = Finset.image₂ (· + ·) {p} {0, q - p, r - p}
    simp [add_comm p, Finset.insert_comm]
  · exact triangle_mem_of_enumerationChecked hEnum hz hz'
      (red_pair_differences hqr hlevel hoff)

theorem four_point_translate_mem_candidates {G : Fin 4 → Z3}
    {candidates : List (Finset Z3)} (hEnum : EnumerationChecked G candidates)
    (φ : Z3 →+ ℤ) (p q r s : Z3) (hqr : q ≠ r)
    (hlevel : φ q = φ r) (hoff : φ p ≠ φ q)
    (hz : q - p ∈ signedLineGenerators G) (hz' : r - p ∈ signedLineGenerators G)
    (hs : s - q ∈ signedLineGenerators G)
    (hcard : ({p, q, r, s} : Finset Z3).card = 4) :
    ∃ t : Z3, ∃ C ∈ candidates, ({p, q, r, s} : Finset Z3) = {t} + C := by
  have hadd : (q - p) + (s - q) = s - p := by abel
  have htranslate : ({p, q, r, s} : Finset Z3) =
      {p} + {0, q - p, r - p, (q - p) + (s - q)} := by
    rw [hadd]
    change _ = Finset.image₂ (· + ·) {p} {0, q - p, r - p, s - p}
    simp [add_comm p, Finset.insert_comm]
  apply translate_of_normalize_mem p htranslate
  apply four_point_mem_of_enumerationChecked hEnum hz hz' hs
    (red_pair_differences hqr hlevel hoff)
  rw [htranslate, card_translate] at hcard
  exact hcard

private theorem exists_red_triple {L : Finset Z3} (φ : Z3 →+ ℤ)
    (hcard : 3 ≤ L.card) (hLevels : TriangleLevelProperty L φ) :
    ∃ p ∈ L, ∃ q ∈ L, ∃ r ∈ L, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      φ q = φ r ∧ φ p ≠ φ q := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    Finset.two_lt_card_iff.mp (show 2 < L.card by omega)
  have h := hLevels a ha b hb c hc hab hac hbc
  rcases h.1 with hab' | hac' | hbc'
  · exact ⟨c, hc, a, ha, b, hb, hac.symm, hbc.symm, hab, hab', by
      intro heq; apply h.2; constructor <;> omega⟩
  · exact ⟨b, hb, a, ha, c, hc, hab.symm, hbc, hac, hac', by
      intro heq; apply h.2; constructor <;> omega⟩
  · exact ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hbc', by
      intro heq; exact h.2 ⟨heq, hbc'⟩⟩

/-- Complete finite-set reduction once the geometric level and primitive
off-level difference properties have been supplied. All translations are
integer translations, and membership uses the checked normalized list. -/
theorem translate_mem_candidates_of_levels {G : Fin 4 → Z3}
    {candidates : List (Finset Z3)} (hEnum : EnumerationChecked G candidates)
    (φ : Z3 →+ ℤ) {L : Finset Z3} (hcard : 3 ≤ L.card)
    (hLevels : TriangleLevelProperty L φ)
    (hOff : ∀ p ∈ L, ∀ q ∈ L, φ p ≠ φ q → q - p ∈ signedLineGenerators G) :
    ∃ t : Z3, ∃ C ∈ candidates, L = {t} + C := by
  have hupper := card_le_four_of_triangle_levels L φ hLevels
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr, hlevel, hoff⟩ :=
    exists_red_triple φ hcard hLevels
  have htri : ({p, q, r} : Finset Z3).card = 3 :=
    Finset.card_eq_three.mpr ⟨p, q, r, hpq, hpr, hqr, rfl⟩
  have hsub : ({p, q, r} : Finset Z3) ⊆ L := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hp, hq, hr⟩
  have hz := hOff p hp q hq hoff
  have hz' := hOff p hp r hr (by omega)
  have h34 : L.card = 3 ∨ L.card = 4 := by omega
  rcases h34 with h3 | h4
  · have hL : L = {p, q, r} :=
      (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    rw [hL]
    exact triangle_translate_mem_candidates hEnum φ p q r hqr hlevel hoff hz hz'
  · obtain ⟨s, hs, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({p, q, r} : Finset Z3).card < L.card by omega)
    have hsp : s ≠ p := by intro heq; subst s; simp at hnot
    have hsq : s ≠ q := by intro heq; subst s; simp at hnot
    have hsr : s ≠ r := by intro heq; subst s; simp at hnot
    have hquad : ({p, q, r, s} : Finset Z3).card = 4 :=
      Finset.card_eq_four.mpr ⟨p, q, r, s, hpq, hpr, hsp.symm,
        hqr, hsq.symm, hsr.symm, rfl⟩
    have hL : L = {p, q, r, s} := by
      apply Eq.symm
      apply Finset.eq_of_subset_of_card_le
      · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hp, hq, hr, hs⟩
      · omega
    have hsqLevel : φ s ≠ φ q := by
      intro heq
      apply (hLevels q hq r hr s hs hqr hsq.symm hsr.symm).2
      exact ⟨hlevel, by omega⟩
    have hsdiff := hOff q hq s hs hsqLevel.symm
    rw [hL]
    exact four_point_translate_mem_candidates hEnum φ p q r s hqr hlevel hoff
      hz hz' hsdiff hquad

theorem d0_translate_mem_candidates_of_levels {L : Finset Z3}
    (hunit : characteristicMV d0F L = 1) (hLevels : TriangleLevelProperty L d0Phi)
    (hOff : ∀ p ∈ L, ∀ q ∈ L, d0Phi p ≠ d0Phi q →
      q - p ∈ signedLineGenerators d0Lines) :
    ∃ t : Z3, ∃ C ∈ d0Candidates, L = {t} + C := by
  let φ : Z3 →+ ℤ := { toFun := d0Phi, map_zero' := rfl, map_add' := by intros; rfl }
  exact translate_mem_candidates_of_levels d0_enumeration_checked φ
    (d0_three_le_card_of_unit hunit) hLevels hOff

theorem b0_translate_mem_candidates_of_levels {L : Finset Z3}
    (hunit : characteristicMV b0F L = 1) (hLevels : TriangleLevelProperty L b0Phi)
    (hOff : ∀ p ∈ L, ∀ q ∈ L, b0Phi p ≠ b0Phi q →
      q - p ∈ signedLineGenerators b0Lines) :
    ∃ t : Z3, ∃ C ∈ b0Candidates, L = {t} + C := by
  let φ : Z3 →+ ℤ :=
    { toFun := b0Phi, map_zero' := rfl, map_add' := by intros; simp [b0Phi]; ring }
  exact translate_mem_candidates_of_levels b0_enumeration_checked φ
    (b0_three_le_card_of_unit hunit) hLevels hOff

theorem d0_candidates_of_common_zeros_and_levels {L : Finset Z3}
    (hsat : LatticeSaturated L) (hunit : characteristicMV d0F L = 1)
    (hLevels : TriangleLevelProperty L d0Phi)
    (hzero : ∀ p ∈ L, ∀ q ∈ L,
      segmentDet d0F (q - p) = 0 ∧ segmentDet d0R (q - p) = 0) :
    ∃ t : Z3, ∃ C ∈ d0Candidates, L = {t} + C := by
  apply d0_translate_mem_candidates_of_levels hunit hLevels
  intro p hp q hq hoff
  have hpq : p ≠ q := fun heq => hoff (congrArg d0Phi heq)
  have hprim := d0_primitive_difference_of_triangle_levels hsat hLevels hp hq hpq
  let u := q - p
  have hu : ![u 0, u 1, u 2] = u := by ext i; fin_cases i <;> rfl
  have hz := hzero p hp q hq
  apply hu ▸ d0_primitive_common_zero_mem_generators (u 0) (u 1) (u 2)
    (hu.symm ▸ hprim) _ (hu.symm ▸ hz.1) (hu.symm ▸ hz.2)
  change q 0 - p 0 ≠ 0
  simp only [d0Phi] at hoff
  omega

theorem b0_candidates_of_common_zeros_and_levels {L : Finset Z3}
    (hsat : LatticeSaturated L) (hunit : characteristicMV b0F L = 1)
    (hLevels : TriangleLevelProperty L b0Phi)
    (hzero : ∀ p ∈ L, ∀ q ∈ L,
      segmentDet b0F (q - p) = 0 ∧ segmentDet b0R (q - p) = 0) :
    ∃ t : Z3, ∃ C ∈ b0Candidates, L = {t} + C := by
  apply b0_translate_mem_candidates_of_levels hunit hLevels
  intro p hp q hq hoff
  have hpq : p ≠ q := fun heq => hoff (congrArg b0Phi heq)
  have hprim := b0_primitive_difference_of_triangle_levels hsat hLevels hp hq hpq
  let u := q - p
  have hu : ![u 0, u 1, u 2] = u := by ext i; fin_cases i <;> rfl
  have hz := hzero p hp q hq
  apply hu ▸ b0_primitive_common_zero_mem_generators (u 0) (u 1) (u 2)
    (hu.symm ▸ hprim) _ (hu.symm ▸ hz.1) (hu.symm ▸ hz.2)
  change q 0 - p 0 ≠ q 2 - p 2
  simp only [b0Phi] at hoff
  omega

end IntegrableSystems.Simplex.TetrahedronPolytopes
