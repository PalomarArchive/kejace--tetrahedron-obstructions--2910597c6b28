module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.CharacterMixedVolume
public import IntegrableSystems.Simplex.TetrahedronPolytopes.Candidates
public import IntegrableSystems.Simplex.TetrahedronPolytopes.D0Enumeration
public import IntegrableSystems.Simplex.TetrahedronPolytopes.B0Enumeration
public import IntegrableSystems.Simplex.TetrahedronPolytopes.SmallLatticeSupport
public import IntegrableSystems.Simplex.TetrahedronPolytopes.Normalization
public import IntegrableSystems.Simplex.TetrahedronPolytopes.GeneratorReduction
public import IntegrableSystems.Simplex.TetrahedronPolytopes.RankDeficiency
public import IntegrableSystems.Simplex.TetrahedronPolytopes.SimplexVolume
public import IntegrableSystems.Simplex.TetrahedronPolytopes.CandidateReduction
public import IntegrableSystems.Simplex.TetrahedronPolytopes.FibreGeometry
public import IntegrableSystems.Simplex.TetrahedronPolytopes.PolytopeGeometry
public import IntegrableSystems.Simplex.TetrahedronPolytopes.NamedPolytopes
public import IntegrableSystems.Simplex.TetrahedronPolytopes.ParallelPlane
public import IntegrableSystems.Simplex.TetrahedronPolytopes.GenericLifting
public import IntegrableSystems.Simplex.TetrahedronPolytopes.SubdivisionVolume
public import IntegrableSystems.Simplex.TetrahedronPolytopes.SupportReduction
public import IntegrableSystems.Simplex.TetrahedronPolytopes.FiniteClassification
public import IntegrableSystems.Simplex.TetrahedronPolytopes.FineCellVolume

/-!
# Complete Newton-polytope classifications for d0 and b0

`thm_polytopes_d0` and `thm_polytopes_b0` classify actual real lattice
polytopes of affine dimension at least one with both characteristic mixed
volumes equal to one. Their conclusions are precisely the integer translates
of T, -T, D2, D3 and B1, B2, B3, B4 respectively.

Mixed volumes are genuine product-Lebesgue volume polarizations. The proof
includes coherent lower-face coverage, fine liftings, the full independently
scaled factorial-determinant volume formula, inclusion monotonicity, the
partial-cell lower bound, rank deficiency, and the parallel-plane triangle
bound. Lattice completion provides finite saturated supports; the two-level,
primitivity, cardinality, and normalized-candidate reductions are discharged.
All four kinds of checked finite certificates have proved geometric soundness.

Both final iff theorems assume only that their real set is a lattice polytope;
affine dimension and the two unit conditions appear on the left of the iff.
-/

@[expose] public section

noncomputable section
open scoped Pointwise
namespace IntegrableSystems.Simplex.TetrahedronPolytopes

/-- The paper's forward and reverse unit conditions in d0 coordinates. -/
def d0UnitMixedVolumes (A : Finset Z3) : Prop :=
  characteristicMV d0F A = 1 ∧ characteristicMV d0R A = 1

/-- The paper's forward and reverse unit conditions in b0 coordinates. -/
def b0UnitMixedVolumes (A : Finset Z3) : Prop :=
  characteristicMV b0F A = 1 ∧ characteristicMV b0R A = 1

/-- The dimension-one and small-cardinality exclusions need only the forward
unit condition, so in particular they apply to the simultaneous unit locus. -/
theorem d0_unit_dimension_and_card {A : Finset Z3} (h : d0UnitMixedVolumes A) :
    2 ≤ Module.finrank ℝ (affineSpan ℝ (hull A)).direction ∧ 3 ≤ A.card :=
  ⟨d0_two_le_hull_dimension_of_unit h.1, d0_three_le_card_of_unit h.1⟩

theorem b0_unit_dimension_and_card {A : Finset Z3} (h : b0UnitMixedVolumes A) :
    2 ≤ Module.finrank ℝ (affineSpan ℝ (hull A)).direction ∧ 3 ≤ A.card :=
  ⟨b0_two_le_hull_dimension_of_unit h.1, b0_three_le_card_of_unit h.1⟩

/-- Every supplied d0 rank certificate now has a semantic zero value. -/
theorem d0_rank_certificates_sound :
    d0RankWitnesses.Forall (fun c =>
      characteristicMV (if c.reverse then d0R else d0F) c.support = 0) :=
  List.Forall.imp (fun _ hc ↦ hc.characteristicMV_eq_zero) d0_rank_certificates_checked

/-- Every supplied b0 rank certificate now has a semantic zero value. -/
theorem b0_rank_certificates_sound :
    b0RankWitnesses.Forall (fun c =>
      characteristicMV (if c.reverse then b0R else b0F) c.support = 0) :=
  List.Forall.imp (fun _ hc ↦ hc.characteristicMV_eq_zero) b0_rank_certificates_checked

/-- Classification of the simultaneous unit locus for actual d0 lattice
polytopes, with the paper's affine-dimension restriction. -/
theorem thm_polytopes_d0 (N : Set R3) (hN : IsLatticePolytope N) :
    (1 ≤ Module.finrank ℝ (affineSpan ℝ N).direction ∧
      polytopeCharacteristicMV d0F N = 1 ∧ polytopeCharacteristicMV d0R N = 1) ↔
      IsLatticeTranslateOf N d0T ∨ IsLatticeTranslateOf N d0MinusT ∨
        IsLatticeTranslateOf N d0D2 ∨ IsLatticeTranslateOf N d0D3 := by
  rw [← d0_survivor_translate_iff]
  constructor
  · rintro ⟨_, hF, hR⟩
    obtain ⟨L, hsat, rfl⟩ := latticePolytope_has_saturated_support hN
    rw [polytopeCharacteristicMV_hull] at hF hR
    obtain ⟨t, C, hC, hL⟩ := d0_candidates_of_unit hsat hF hR
    have hunit : characteristicMV d0F C = 1 ∧ characteristicMV d0R C = 1 := by
      simpa only [hL, characteristicMV_translate] using And.intro hF hR
    refine ⟨C, (d0_candidate_unit_iff_survivor hC).mp hunit, t, ?_⟩
    rw [hL, hull_translate]
  · rintro ⟨C, hC, t, rfl⟩
    have hunit : characteristicMV d0F ({t} + C) = 1 ∧
        characteristicMV d0R ({t} + C) = 1 := by
      simpa only [characteristicMV_translate] using d0_survivors_unit hC
    rw [← hull_translate, polytopeCharacteristicMV_hull, polytopeCharacteristicMV_hull]
    exact ⟨(by decide : (1 : ℕ) ≤ 2).trans (d0_two_le_hull_dimension_of_unit hunit.1), hunit⟩

/-- Classification of the simultaneous unit locus for actual b0 lattice
polytopes, with the paper's affine-dimension restriction. -/
theorem thm_polytopes_b0 (N : Set R3) (hN : IsLatticePolytope N) :
    (1 ≤ Module.finrank ℝ (affineSpan ℝ N).direction ∧
      polytopeCharacteristicMV b0F N = 1 ∧ polytopeCharacteristicMV b0R N = 1) ↔
      IsLatticeTranslateOf N b0B1 ∨ IsLatticeTranslateOf N b0B2 ∨
        IsLatticeTranslateOf N b0B3 ∨ IsLatticeTranslateOf N b0B4 := by
  rw [← b0_survivor_translate_iff]
  constructor
  · rintro ⟨_, hF, hR⟩
    obtain ⟨L, hsat, rfl⟩ := latticePolytope_has_saturated_support hN
    rw [polytopeCharacteristicMV_hull] at hF hR
    obtain ⟨t, C, hC, hL⟩ := b0_candidates_of_unit hsat hF hR
    have hunit : characteristicMV b0F C = 1 ∧ characteristicMV b0R C = 1 := by
      simpa only [hL, characteristicMV_translate] using And.intro hF hR
    refine ⟨C, (b0_candidate_unit_iff_survivor hC).mp hunit, t, ?_⟩
    rw [hL, hull_translate]
  · rintro ⟨C, hC, t, rfl⟩
    have hunit : characteristicMV b0F ({t} + C) = 1 ∧
        characteristicMV b0R ({t} + C) = 1 := by
      simpa only [characteristicMV_translate] using b0_survivors_unit hC
    rw [← hull_translate, polytopeCharacteristicMV_hull, polytopeCharacteristicMV_hull]
    exact ⟨(by decide : (1 : ℕ) ≤ 2).trans (b0_two_le_hull_dimension_of_unit hunit.1), hunit⟩

end IntegrableSystems.Simplex.TetrahedronPolytopes
