module

public import IntegrableSystems.Simplex.TrackT.PartialInverseInputImage
public import IntegrableSystems.Simplex.TrackT.PartialInverseSevenHirota

/-!
# Exact reconstructed inverse-input image for literal ordered Hirota en7

The guard is evaluated at an inverse input and its recovered source.
Its positive inverse equation uses only the forward equation and exact
partial inverses. Identifying the guard with all eight inverse charts
also uses the previously checked inverse identity for the converse;
that identification is a domain/image classification, not a new proof
of the earlier inverse theorem.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.HirotaInverseInputImage

open RefactorizationPrinciple HirotaCompanionCharts PartialInversePaths
open PartialInverseInputImage

variable {K : Type*} [DivisionRing K]

/-- The literal forward en7 quadruple in fixed placement order. -/
def forwardMaps : Maps K := ![first, first, thirdInverse, thirdInverse]

/-- The literal Appendix A enn7 quadruple in fixed placement order. -/
def inverseMaps : Maps K := ![firstInverse, firstInverse, third, third]

/-- The local charts at the fixed placements, shared by the corresponding inverse pairs. -/
def callCharts : Charts K := ![FirstChart, FirstChart, ThirdChart, ThirdChart]

/-- One actual inverse path, then the forward guard at the recovered source, not at the inverse input. -/
def InputGuard (t : State K) : Prop :=
  LeftDomain inverseMaps callCharts t ∧
    HirotaDivisionRingCompanionSeven.Guard (recovered inverseMaps t)

/-- The image of exactly the existing guarded forward en7 states. -/
def GuardedForwardImage (t : State K) : Prop :=
  ∃ s, HirotaDivisionRingCompanionSeven.Guard s ∧
    EntwiningTetrahedron.leftPath first first thirdInverse thirdInverse s = t

private theorem inverseGraphs : ∀ n : Fin 4,
    PartialCompanionSeven.PartialInverse (forwardMaps (K := K) n) (inverseMaps n)
      (callCharts n) (callCharts n) := by
  have hJ : PartialCompanionSeven.PartialInverse
      (first (K := K)) firstInverse FirstChart FirstChart :=
    fun q o ↦ HirotaDivisionRingInverses.first_graph_inverse q o
  have hC : PartialCompanionSeven.PartialInverse
      (thirdInverse (K := K)) third ThirdChart ThirdChart :=
    PartialInversePaths.inverse_symm
      (fun q o ↦ HirotaDivisionRingInverses.third_graph_inverse q o)
  intro n
  fin_cases n
  · exact hJ
  · exact hJ
  · exact hC
  · exact hC

/-- Forward compatibility, including both domains, is exactly the existing ordered guard. -/
theorem forward_compatible_iff_guard (s : State K) :
    CompatibleAt forwardMaps callCharts s ↔ HirotaDivisionRingCompanionSeven.Guard s := by
  constructor
  · intro h
    apply (HirotaDivisionRingSevenGuard.guard_iff_actualCharts s).mpr
    exact (PartialEntwiningInverse.seven_domains_iff first thirdInverse FirstChart ThirdChart s).mp
      ⟨h.1, h.2.1⟩
  · intro h
    have hd := (PartialEntwiningInverse.seven_domains_iff
      first thirdInverse FirstChart ThirdChart s).mpr
      (HirotaDivisionRingCompanionSeven.actualCharts s h)
    exact ⟨hd.1, hd.2, PartialCompanionSevenHirota.ordered_entwining s h⟩

/-- This converse uses the previously checked inverse identity on its eight actual charts. -/
theorem inverse_compatible_iff_actualCharts (t : State K) :
    CompatibleAt inverseMaps callCharts t ↔ HirotaDivisionRingInverseSeven.ActualCharts t := by
  constructor
  · intro h
    exact (PartialInverseSevenHirota.ordered_charts_iff t).mp
      ((PartialEntwiningInverse.seven_domains_iff firstInverse third FirstChart ThirdChart t).mp
        ⟨h.1, h.2.1⟩)
  · intro h
    have hd := (PartialEntwiningInverse.seven_domains_iff
      firstInverse third FirstChart ThirdChart t).mpr
      ((PartialInverseSevenHirota.ordered_charts_iff t).mpr h)
    exact ⟨hd.1, hd.2, HirotaDivisionRingInverseSeven.entwining t h⟩

/-- The concrete reconstructed guard is exactly the generic complementary-domain guard. -/
theorem inputGuard_iff_genericGuard (t : State K) :
    InputGuard t ↔ InverseInputGuard forwardMaps inverseMaps callCharts callCharts t := by
  constructor
  · intro h
    have hs := (forward_compatible_iff_guard (recovered inverseMaps t)).mpr h.2
    exact ⟨h.1, hs.1, hs.2.2⟩
  · intro h
    have hs := recovered_forward_certificate forwardMaps inverseMaps callCharts callCharts
      inverseGraphs t h
    exact ⟨h.1, (forward_compatible_iff_guard _).mp hs.1⟩

/-- The guard at an inverse input is exactly the image of guarded forward states. -/
theorem inputGuard_iff_forwardImage (t : State K) : InputGuard t ↔ GuardedForwardImage t := by
  constructor
  · intro h
    obtain ⟨s, hs, ht⟩ := (guard_iff_forwardImage forwardMaps inverseMaps callCharts callCharts
      inverseGraphs t).mp ((inputGuard_iff_genericGuard t).mp h)
    exact ⟨s, (forward_compatible_iff_guard s).mp hs, ht⟩
  · rintro ⟨s, hs, ht⟩
    apply (inputGuard_iff_genericGuard t).mpr
    apply (guard_iff_forwardImage forwardMaps inverseMaps callCharts callCharts inverseGraphs t).mpr
    exact ⟨s, (forward_compatible_iff_guard s).mpr hs, ht⟩

/-- Exact inverse-domain classification; the reverse direction uses the existing inverse identity. -/
theorem inputGuard_iff_actualCharts (t : State K) :
    InputGuard t ↔ HirotaDivisionRingInverseSeven.ActualCharts t :=
  (inputGuard_iff_genericGuard t).trans
    ((guard_iff_inverseCompatible forwardMaps inverseMaps callCharts callCharts inverseGraphs t).trans
      (inverse_compatible_iff_actualCharts t))

/-- The positive reconstructed-guard direction uses forward TE and partial inverses only. -/
theorem enn7_of_inputGuard (t : State K) (h : InputGuard t) :
    EntwiningTetrahedron.leftPath firstInverse firstInverse third third t =
      EntwiningTetrahedron.rightPath firstInverse firstInverse third third t ∧
      HirotaDivisionRingInverseSeven.ActualCharts t := by
  have hi := inverse_entwining forwardMaps inverseMaps callCharts callCharts inverseGraphs t
    ((inputGuard_iff_genericGuard t).mp h)
  exact ⟨hi.1, (PartialInverseSevenHirota.ordered_charts_iff t).mp
    ((PartialEntwiningInverse.seven_domains_iff firstInverse third FirstChart ThirdChart t).mp
      ⟨hi.2.1, hi.2.2⟩)⟩

/-- Every inverse input in the reconstructed guard has one unique guarded forward preimage. -/
theorem unique_forward_preimage (t : State K) (h : InputGuard t) :
    ∃! s, HirotaDivisionRingCompanionSeven.Guard s ∧
      EntwiningTetrahedron.leftPath first first thirdInverse thirdInverse s = t := by
  have hi := (guard_iff_forwardImage forwardMaps inverseMaps callCharts callCharts
    inverseGraphs t).mp ((inputGuard_iff_genericGuard t).mp h)
  have hu := (forwardImage_iff_existsUnique forwardMaps inverseMaps callCharts callCharts
    inverseGraphs t).mp hi
  obtain ⟨s, hs, huniq⟩ := hu
  refine ⟨s, ⟨(forward_compatible_iff_guard s).mp hs.1, hs.2⟩, ?_⟩
  intro z hz
  exact huniq z ⟨(forward_compatible_iff_guard z).mpr hz.1, hz.2⟩

/-- The rational control satisfies the inverse-input guard and recovers its distinct forward source. -/
theorem rational_control :
    let s : State ℚ := ![1 / 3, 2 / 3, 1 / 2, 3 / 2, 2, 1]
    let t : State ℚ := ![1, 2, 1 / 2, 3 / 2, 2 / 3, 1 / 3]
    InputGuard t ∧ recovered inverseMaps t = s ∧ s ≠ t := by
  let s : State ℚ := ![1 / 3, 2 / 3, 1 / 2, 3 / 2, 2, 1]
  let t : State ℚ := ![1, 2, 1 / 2, 3 / 2, 2 / 3, 1 / 3]
  have hp := PartialInverseSevenHirota.rational_control
  have hr : recovered inverseMaps t = s := hp.2.1
  have hd := (PartialEntwiningInverse.seven_domains_iff
    firstInverse third FirstChart ThirdChart t).mpr
    ((PartialInverseSevenHirota.ordered_charts_iff t).mpr hp.2.2.2)
  refine ⟨⟨hd.1, ?_⟩, hr, hp.1⟩
  rw [hr]
  exact HirotaDivisionRingCompanionSeven.rational_guard

end IntegrableSystems.Simplex.TrackT.HirotaInverseInputImage
