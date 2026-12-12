module

public import IntegrableSystems.Simplex.TrackT.PartialEntwiningInverse
public import IntegrableSystems.Simplex.TrackT.PartialCompanionSevenHirota
public import IntegrableSystems.Simplex.TrackT.HirotaDivisionRingInverseSeven

/-!
# Ordered Hirota inverse en7 at its common forward endpoint

This control uses exact partial inverse graphs and the generic path-domain
bridge. It differs from scalar-opposite transport at an arbitrary input:
both literal inverse paths start at the common forward endpoint and
return to the original guarded state, with every actual inverse chart.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.PartialInverseSevenHirota

open RefactorizationPrinciple HirotaCompanionCharts

variable {K : Type*} [DivisionRing K]

/-- The generic mixed inverse charts are definitionally the literal ordered enn7 charts. -/
theorem ordered_charts_iff (s : State K) :
    PartialCompanionSeven.ActualCharts firstInverse third FirstChart ThirdChart s ↔
      HirotaDivisionRingInverseSeven.ActualCharts s := Iff.rfl

/-- Both literal inverse paths return from the forward endpoint, with every inverse input chart. -/
theorem ordered_endpoint_certificate (s : State K)
    (h : HirotaDivisionRingCompanionSeven.Guard s) :
    let t := EntwiningTetrahedron.leftPath first first thirdInverse thirdInverse s
    EntwiningTetrahedron.leftPath firstInverse firstInverse third third t = s ∧
      EntwiningTetrahedron.rightPath firstInverse firstInverse third third t = s ∧
      HirotaDivisionRingInverseSeven.ActualCharts t := by
  have hJ : PartialCompanionSeven.PartialInverse
      (first (K := K)) firstInverse FirstChart FirstChart :=
    fun q o ↦ HirotaDivisionRingInverses.first_graph_inverse q o
  have hC : PartialCompanionSeven.PartialInverse
      (thirdInverse (K := K)) third ThirdChart ThirdChart :=
    PartialInversePaths.inverse_symm
      (fun q o ↦ HirotaDivisionRingInverses.third_graph_inverse q o)
  obtain ⟨hl, hr, hd⟩ := PartialEntwiningInverse.enn7_endpoint_certificate
    PartialCompanionSevenHirota.ordered_first_graph
    PartialCompanionSevenHirota.ordered_inverseThird_graph hJ hC s
    ((PartialCompanionSevenHirota.ordered_guard_iff s).mpr h)
    (HirotaDivisionRingTetrahedron.tetrahedron _ h.2.2.2.2)
  exact ⟨hl, hr, (ordered_charts_iff _).mp hd⟩

/-- Source enn7 and all its actual charts hold at the ordered forward en7 endpoint. -/
theorem ordered_entwining_at_endpoint (s : State K)
    (h : HirotaDivisionRingCompanionSeven.Guard s) :
    let t := EntwiningTetrahedron.leftPath first first thirdInverse thirdInverse s
    EntwiningTetrahedron.leftPath firstInverse firstInverse third third t =
      EntwiningTetrahedron.rightPath firstInverse firstInverse third third t ∧
      HirotaDivisionRingInverseSeven.ActualCharts t := by
  obtain ⟨hl, hr, hd⟩ := ordered_endpoint_certificate s h
  exact ⟨hl.trans hr.symm, hd⟩

/-- A concrete endpoint distinct from its input has both inverse paths return to that input. -/
theorem rational_control :
    let s : State ℚ := ![1 / 3, 2 / 3, 1 / 2, 3 / 2, 2, 1]
    let t : State ℚ := ![1, 2, 1 / 2, 3 / 2, 2 / 3, 1 / 3]
    s ≠ t ∧ EntwiningTetrahedron.leftPath firstInverse firstInverse third third t = s ∧
      EntwiningTetrahedron.rightPath firstInverse firstInverse third third t = s ∧
      HirotaDivisionRingInverseSeven.ActualCharts t := by
  refine ⟨?_, ?_⟩
  · intro h
    have h0 := congrArg (fun q : State ℚ ↦ q 0) h
    norm_num at h0
  · have h := ordered_endpoint_certificate _ HirotaDivisionRingCompanionSeven.rational_guard
    simpa only [HirotaDivisionRingCompanionSeven.rational_endpoints.1] using h

end IntegrableSystems.Simplex.TrackT.PartialInverseSevenHirota
