module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.CertificateSoundness
public import IntegrableSystems.Simplex.TetrahedronPolytopes.Candidates

/-! Exact finite classification, using the proved geometric soundness of
the segment, rank, two-cell, and unimodular-simplex certificates. -/

@[expose] public section

namespace IntegrableSystems.Simplex.TetrahedronPolytopes

private theorem unit_on_side {F R : Fin 3 → Mat3} {A : Finset Z3}
    (h : characteristicMV F A = 1 ∧ characteristicMV R A = 1) (reverse : Bool) :
    characteristicMV (if reverse then R else F) A = 1 := by
  cases reverse
  · exact h.1
  · exact h.2

private theorem unit_of_simplex_data {F R : Fin 3 → Mat3}
    {W : List SimplexWitness} {S : Finset (Finset Z3)}
    (hchecked : W.Forall (·.Valid F R))
    (hcoverage : (W.map (fun c => (c.support, c.reverse))).toFinset =
      S.product ({false, true} : Finset Bool))
    {A : Finset Z3} (hA : A ∈ S) :
    characteristicMV F A = 1 ∧ characteristicMV R A = 1 := by
  have hside (reverse : Bool) : characteristicMV (if reverse then R else F) A = 1 := by
    have hmem : (A, reverse) ∈ (W.map (fun c => (c.support, c.reverse))).toFinset := by
      rw [hcoverage]
      exact Finset.mem_product.mpr ⟨hA, by cases reverse <;> simp⟩
    obtain ⟨c, hc, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
    have hvalid := List.forall_iff_forall_mem.mp hchecked c hc
    have hvalue := SimplexWitness.Valid.characteristicMV_eq_one hvalid
    have hsupport : c.support = A := congrArg Prod.fst heq
    have hreverse : c.reverse = reverse := congrArg Prod.snd heq
    simpa only [hsupport, hreverse] using hvalue
  exact ⟨hside false, hside true⟩

theorem d0_survivors_unit {A : Finset Z3} (hA : A ∈ d0Survivors) :
    characteristicMV d0F A = 1 ∧ characteristicMV d0R A = 1 :=
  unit_of_simplex_data d0_simplex_certificates_checked d0_simplex_coverage hA

theorem b0_survivors_unit {A : Finset Z3} (hA : A ∈ b0Survivors) :
    characteristicMV b0F A = 1 ∧ characteristicMV b0R A = 1 :=
  unit_of_simplex_data b0_simplex_certificates_checked b0_simplex_coverage hA

theorem d0_candidate_unit_iff_survivor {A : Finset Z3} (hA : A ∈ d0Candidates) :
    (characteristicMV d0F A = 1 ∧ characteristicMV d0R A = 1) ↔ A ∈ d0Survivors := by
  constructor
  · intro hunit
    have hcover : A ∈ d0Candidates.toFinset := List.mem_toFinset.mpr hA
    rw [d0_certificate_coverage] at hcover
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_map] at hcover
    rcases hcover with ((hseg | hrank) | htwo) | hsurv
    · obtain ⟨c, hc, rfl⟩ := hseg
      have hvalid := List.forall_iff_forall_mem.mp d0_segment_certificates_checked c hc
      have hlow := SegmentWitness.Valid.characteristicMV_ge_two hvalid
      have hone := unit_on_side hunit c.reverse
      linarith
    · obtain ⟨c, hc, rfl⟩ := hrank
      have hvalid := List.forall_iff_forall_mem.mp d0_rank_certificates_checked c hc
      have hzero := RankWitness.Valid.characteristicMV_eq_zero hvalid
      have hone := unit_on_side hunit c.reverse
      linarith
    · obtain ⟨c, hc, rfl⟩ := htwo
      have hvalid := List.forall_iff_forall_mem.mp d0_two_cell_certificates_checked c hc
      have hlow := TwoCellWitness.Valid.characteristicMV_ge_two hvalid
      have hone := unit_on_side hunit c.reverse
      linarith
    · exact hsurv
  · exact d0_survivors_unit

theorem b0_candidate_unit_iff_survivor {A : Finset Z3} (hA : A ∈ b0Candidates) :
    (characteristicMV b0F A = 1 ∧ characteristicMV b0R A = 1) ↔ A ∈ b0Survivors := by
  constructor
  · intro hunit
    have hcover : A ∈ b0Candidates.toFinset := List.mem_toFinset.mpr hA
    rw [b0_certificate_coverage] at hcover
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_map] at hcover
    rcases hcover with ((hseg | hrank) | htwo) | hsurv
    · obtain ⟨c, hc, rfl⟩ := hseg
      have hvalid := List.forall_iff_forall_mem.mp b0_segment_certificates_checked c hc
      have hlow := SegmentWitness.Valid.characteristicMV_ge_two hvalid
      have hone := unit_on_side hunit c.reverse
      linarith
    · obtain ⟨c, hc, rfl⟩ := hrank
      have hvalid := List.forall_iff_forall_mem.mp b0_rank_certificates_checked c hc
      have hzero := RankWitness.Valid.characteristicMV_eq_zero hvalid
      have hone := unit_on_side hunit c.reverse
      linarith
    · obtain ⟨c, hc, rfl⟩ := htwo
      have hvalid := List.forall_iff_forall_mem.mp b0_two_cell_certificates_checked c hc
      have hlow := TwoCellWitness.Valid.characteristicMV_ge_two hvalid
      have hone := unit_on_side hunit c.reverse
      linarith
    · exact hsurv
  · exact b0_survivors_unit

end IntegrableSystems.Simplex.TetrahedronPolytopes
