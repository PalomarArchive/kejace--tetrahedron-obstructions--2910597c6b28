module

public import IntegrableSystems.Simplex.TrackT.PartialCompanionSeven
public import IntegrableSystems.Simplex.TrackT.HirotaDivisionRingCompanionSeven

/-!
# Ordered Hirota control for generic partial en7

Both partial graph relations use the literal division-ring formulas.
The inverse-third relation is derived through generic charted graph
composition. The seed guard and chronological charts agree exactly with
the established ordered Hirota definitions; the mixed equality is then
rederived from the generic theorem and ordinary tetrahedron identity.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.PartialCompanionSevenHirota

open RefactorizationPrinciple HirotaCompanionCharts PartialCompanionSeven

variable {K : Type*} [DivisionRing K]

/-- The ordered first-companion graph is the generic partial first relation. -/
theorem ordered_first_graph :
    PartialCompanion1 (original (K := K)) first OriginalChart FirstChart := by
  intro x y z u v w
  exact HirotaDivisionRingGraphs.first_graph_iff x y z u v w

/-- Compose the literal third-companion and inverse graphs with both charts retained. -/
theorem ordered_inverseThird_graph :
    PartialInverseThird (original (K := K)) thirdInverse OriginalChart ThirdChart := by
  apply inverseThird_of_companion (C := third) (DC := ThirdChart)
  · intro x y z u v w
    exact HirotaDivisionRingGraphs.third_graph_iff x y z u v w
  · intro q o
    exact HirotaDivisionRingInverses.third_graph_inverse q o

/-- The generic seed and guard are definitionally the existing ordered Hirota ones. -/
theorem ordered_guard_iff (s : State K) :
    Guard original first thirdInverse OriginalChart FirstChart ThirdChart s ↔
      HirotaDivisionRingCompanionSeven.Guard s := Iff.rfl

/-- The generic actual chronological charts are exactly the existing eight-call charts. -/
theorem ordered_charts_iff (s : State K) :
    ActualCharts first thirdInverse FirstChart ThirdChart s ↔
      HirotaDivisionRingCompanionSeven.ActualCharts s := Iff.rfl

/-- Ordered Hirota en7 is recovered through the generic partial theorem. -/
theorem ordered_entwining (s : State K) (h : HirotaDivisionRingCompanionSeven.Guard s) :
    EntwiningTetrahedron.leftPath first first thirdInverse thirdInverse s =
      EntwiningTetrahedron.rightPath first first thirdInverse thirdInverse s :=
  entwining ordered_first_graph ordered_inverseThird_graph s ((ordered_guard_iff s).mpr h)
    (HirotaDivisionRingTetrahedron.tetrahedron _ h.2.2.2.2)

/-- The generic certificate recovers all eight literal ordered Hirota call charts. -/
theorem ordered_actualCharts (s : State K) (h : HirotaDivisionRingCompanionSeven.Guard s) :
    HirotaDivisionRingCompanionSeven.ActualCharts s :=
  (ordered_charts_iff s).mp
    (actualCharts ordered_first_graph ordered_inverseThird_graph s ((ordered_guard_iff s).mpr h)
      (HirotaDivisionRingTetrahedron.tetrahedron _ h.2.2.2.2))

end IntegrableSystems.Simplex.TrackT.PartialCompanionSevenHirota
