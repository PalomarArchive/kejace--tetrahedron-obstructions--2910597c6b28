module

public import IntegrableSystems.Simplex.TrackT.PartialThirdCompanionEntwining
public import IntegrableSystems.Simplex.TrackT.HirotaDivisionRingThirdEntwining

/-!
# Total and ordered Hirota controls for partial third-companion transport

The full-chart specialization recovers the existing total companion
setting. The ordered Hirota specialization uses exactly the committed
division-ring graph, reconstructed seed, guard and chronological charts.
The pointwise equality is derived through the generic partial theorem.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.PartialThirdCompanionSpecializations

open RefactorizationPrinciple PartialThirdCompanionEntwining

variable {X : Type*}

/-- On universal input charts, the partial relation is exactly the total companion relation. -/
theorem total_graph_iff (T C : Triple X → Triple X) :
    PartialCompanion3 T C (fun _ ↦ True) (fun _ ↦ True) ↔
      EntwiningCompanions.Companion3 T C := by
  simp only [PartialCompanion3, LocalGraph, true_and, EntwiningCompanions.Companion3]

/-- With universal input charts, every state satisfies the reconstructed-domain guard. -/
theorem total_guard (T C : Triple X → Triple X) (s : State X) :
    Guard T C (fun _ ↦ True) (fun _ ↦ True) s :=
  ⟨trivial, trivial, trivial, fun _ ↦ ⟨trivial, trivial⟩⟩

/-- The generic partial theorem recovers the total third-companion entwining theorem. -/
theorem total_entwining (T C : Triple X → Triple X)
    (hT : GroupTetrahedronMaps.IsTetrahedronMap T)
    (hC : EntwiningCompanions.Companion3 T C) : EntwiningTetrahedron.Entwining C C C T := by
  intro s
  exact entwining ((total_graph_iff T C).mpr hC) s (total_guard T C s) (hT (seed C s))

section OrderedHirota

open HirotaCompanionCharts

variable {K : Type*} [DivisionRing K]

/-- The committed ordered Hirota partial graph supplies the generic exact charted relation. -/
theorem ordered_graph :
    PartialCompanion3 (original (K := K)) third OriginalChart ThirdChart := by
  intro x y z u v w
  exact HirotaDivisionRingGraphs.third_graph_iff x y z u v w

/-- The generic reconstructed guard is definitionally the existing ordered Hirota guard. -/
theorem ordered_guard_iff (s : State K) :
    Guard original third OriginalChart ThirdChart s ↔
      HirotaDivisionRingThirdEntwining.Guard s := Iff.rfl

/-- The generic chronological chart predicate is exactly the existing eight-call predicate. -/
theorem ordered_charts_iff (s : State K) :
    ActualCharts original third OriginalChart ThirdChart s ↔
      HirotaDivisionRingThirdEntwining.ActualCharts s := Iff.rfl

/-- Ordered Hirota `en2` follows through the generic partial theorem on the existing guard. -/
theorem ordered_entwining (s : State K) (h : HirotaDivisionRingThirdEntwining.Guard s) :
    EntwiningTetrahedron.leftPath third third third original s =
      EntwiningTetrahedron.rightPath third third third original s :=
  entwining ordered_graph s ((ordered_guard_iff s).mpr h)
    (HirotaDivisionRingTetrahedron.tetrahedron _ h.2.2.2)

/-- The same specialization recovers every original ordered Hirota call chart. -/
theorem ordered_actualCharts (s : State K) (h : HirotaDivisionRingThirdEntwining.Guard s) :
    HirotaDivisionRingThirdEntwining.ActualCharts s :=
  (ordered_charts_iff s).mp
    (actualCharts ordered_graph s ((ordered_guard_iff s).mpr h)
      (HirotaDivisionRingTetrahedron.tetrahedron _ h.2.2.2))

end OrderedHirota

end IntegrableSystems.Simplex.TrackT.PartialThirdCompanionSpecializations
