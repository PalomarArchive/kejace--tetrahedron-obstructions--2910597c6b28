module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.UnitGeometry
public import IntegrableSystems.Simplex.TetrahedronPolytopes.CandidateReduction

/-! The complete small-support reduction for the simultaneous unit locus.
Every geometric input to the two-level and candidate arguments is discharged
using actual mixed-volume monotonicity and the parallel-plane triangle bound. -/

@[expose] public section

open scoped Pointwise
namespace IntegrableSystems.Simplex.TetrahedronPolytopes

theorem d0_triangle_levels_of_unit {L : Finset Z3}
    (hF : characteristicMV d0F L = 1) (hR : characteristicMV d0R L = 1) :
    TriangleLevelProperty L d0Phi :=
  d0_triangle_levels_of_common_zeros_and_plane_exclusion hF
    (d0_common_zeros_of_unit hF hR) (d0_plane_triples_collinear_of_unit hF)

theorem b0_triangle_levels_of_unit {L : Finset Z3}
    (hF : characteristicMV b0F L = 1) (hR : characteristicMV b0R L = 1) :
    TriangleLevelProperty L b0Phi :=
  b0_triangle_levels_of_common_zeros_and_plane_exclusion hF
    (b0_common_zeros_of_unit hF hR) (b0_plane_triples_collinear_of_unit hF)

theorem d0_noThreeCollinear_of_unit {L : Finset Z3}
    (hF : characteristicMV d0F L = 1) (hR : characteristicMV d0R L = 1) :
    NoThreeCollinear L :=
  d0_noThreeCollinear_of_triangle_levels (d0_triangle_levels_of_unit hF hR)

theorem b0_noThreeCollinear_of_unit {L : Finset Z3}
    (hF : characteristicMV b0F L = 1) (hR : characteristicMV b0R L = 1) :
    NoThreeCollinear L :=
  b0_noThreeCollinear_of_triangle_levels (b0_triangle_levels_of_unit hF hR)

theorem d0_primitive_difference_of_unit {L : Finset Z3} (hsat : LatticeSaturated L)
    (hF : characteristicMV d0F L = 1) (hR : characteristicMV d0R L = 1)
    {p q : Z3} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    PrimitiveLatticeVector (q - p) :=
  primitive_difference_of_saturated_no_three_collinear hsat
    (d0_noThreeCollinear_of_unit hF hR) hp hq hpq

theorem b0_primitive_difference_of_unit {L : Finset Z3} (hsat : LatticeSaturated L)
    (hF : characteristicMV b0F L = 1) (hR : characteristicMV b0R L = 1)
    {p q : Z3} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    PrimitiveLatticeVector (q - p) :=
  primitive_difference_of_saturated_no_three_collinear hsat
    (b0_noThreeCollinear_of_unit hF hR) hp hq hpq

theorem d0_card_bounds_of_unit {L : Finset Z3}
    (hF : characteristicMV d0F L = 1) (hR : characteristicMV d0R L = 1) :
    3 ≤ L.card ∧ L.card ≤ 4 :=
  ⟨d0_three_le_card_of_unit hF,
    card_le_four_of_triangle_levels L d0Phi (d0_triangle_levels_of_unit hF hR)⟩

theorem b0_card_bounds_of_unit {L : Finset Z3}
    (hF : characteristicMV b0F L = 1) (hR : characteristicMV b0R L = 1) :
    3 ≤ L.card ∧ L.card ≤ 4 :=
  ⟨b0_three_le_card_of_unit hF,
    card_le_four_of_triangle_levels L b0Phi (b0_triangle_levels_of_unit hF hR)⟩

theorem d0_candidates_of_unit {L : Finset Z3} (hsat : LatticeSaturated L)
    (hF : characteristicMV d0F L = 1) (hR : characteristicMV d0R L = 1) :
    ∃ t : Z3, ∃ C ∈ d0Candidates, L = {t} + C :=
  d0_candidates_of_common_zeros_and_levels hsat hF
    (d0_triangle_levels_of_unit hF hR) (d0_common_zeros_of_unit hF hR)

theorem b0_candidates_of_unit {L : Finset Z3} (hsat : LatticeSaturated L)
    (hF : characteristicMV b0F L = 1) (hR : characteristicMV b0R L = 1) :
    ∃ t : Z3, ∃ C ∈ b0Candidates, L = {t} + C :=
  b0_candidates_of_common_zeros_and_levels hsat hF
    (b0_triangle_levels_of_unit hF hR) (b0_common_zeros_of_unit hF hR)

end IntegrableSystems.Simplex.TetrahedronPolytopes
