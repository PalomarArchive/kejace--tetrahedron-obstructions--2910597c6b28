module

public import IntegrableSystems.Simplex.TrackT.HirotaDivisionRingPathChartCriteria
public import IntegrableSystems.Simplex.TrackT.HirotaDivisionRingThirdEntwining

/-!
# Exact actual-chart domain for ordered Hirota third-companion entwining

The actual eight en2 charts recover the reconstructed ordinary seed domain
by the ordered five-call criterion. No commutative polynomial chart or total
carrier-wide companion relation is used.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.HirotaDivisionRingGuardCharacterization

open RefactorizationPrinciple HirotaCompanionCharts

variable {K : Type*} [DivisionRing K]

/-- Actual `en2` call charts force its explicit reconstructed-seed guard. -/
theorem third_guard_of_actualCharts (s : State K)
    (h : HirotaDivisionRingThirdEntwining.ActualCharts s) :
    HirotaDivisionRingThirdEntwining.Guard s := by
  have hA : ThirdChart (s 0, s 1, s 2) := by
    simpa [HirotaDivisionRingThirdEntwining.leftInputs, readTriple] using (h 0).1
  have hB : ThirdChart ((HirotaDivisionRingThirdEntwining.firstOutput s).1, s 3, s 4) := by
    simpa [HirotaDivisionRingThirdEntwining.leftInputs,
      HirotaDivisionRingThirdEntwining.firstOutput, step₁₂₃, onTriple, readTriple,
      Function.update] using (h 1).1
  have hC : ThirdChart ((HirotaDivisionRingThirdEntwining.firstOutput s).2.1,
      (HirotaDivisionRingThirdEntwining.secondOutput s).2.1, s 5) := by
    simpa [HirotaDivisionRingThirdEntwining.leftInputs,
      HirotaDivisionRingThirdEntwining.firstOutput, HirotaDivisionRingThirdEntwining.secondOutput,
      step₁₂₃, step₁₂₄, onTriple, readTriple, Function.update] using (h 2).1
  have hD : OriginalChart ((HirotaDivisionRingThirdEntwining.firstOutput s).2.2,
      (HirotaDivisionRingThirdEntwining.secondOutput s).2.2,
      (HirotaDivisionRingThirdEntwining.thirdOutput s).2.2) := by
    simpa [HirotaDivisionRingThirdEntwining.leftInputs,
      HirotaDivisionRingThirdEntwining.firstOutput, HirotaDivisionRingThirdEntwining.secondOutput,
      HirotaDivisionRingThirdEntwining.thirdOutput, step₁₂₃, step₁₂₄, step₁₃₄,
      onTriple, readTriple, Function.update] using (h 3).1
  have hE : OriginalChart (s 2, s 4, s 5) := by
    simpa [HirotaDivisionRingThirdEntwining.rightInputs, readTriple] using (h 0).2
  have ha : OriginalGraph (s 0, s 1, (HirotaDivisionRingThirdEntwining.firstOutput s).2.2)
      ((HirotaDivisionRingThirdEntwining.firstOutput s).1,
        (HirotaDivisionRingThirdEntwining.firstOutput s).2.1, s 2) :=
    (HirotaDivisionRingGraphs.third_graph_iff _ _ _ _ _ _).mpr ⟨hA, rfl⟩
  have hb : OriginalGraph ((HirotaDivisionRingThirdEntwining.firstOutput s).1, s 3,
      (HirotaDivisionRingThirdEntwining.secondOutput s).2.2)
      ((HirotaDivisionRingThirdEntwining.secondOutput s).1,
        (HirotaDivisionRingThirdEntwining.secondOutput s).2.1, s 4) :=
    (HirotaDivisionRingGraphs.third_graph_iff _ _ _ _ _ _).mpr ⟨hB, rfl⟩
  have hc : OriginalGraph ((HirotaDivisionRingThirdEntwining.firstOutput s).2.1,
      (HirotaDivisionRingThirdEntwining.secondOutput s).2.1,
      (HirotaDivisionRingThirdEntwining.thirdOutput s).2.2)
      ((HirotaDivisionRingThirdEntwining.thirdOutput s).1,
        (HirotaDivisionRingThirdEntwining.thirdOutput s).2.1, s 5) :=
    (HirotaDivisionRingGraphs.third_graph_iff _ _ _ _ _ _).mpr ⟨hC, rfl⟩
  have hl : ∀ i, OriginalChart
      (leftInputs original (HirotaDivisionRingThirdEntwining.seed s) i) := by
    intro i
    fin_cases i <;>
      simp [leftInputs, HirotaDivisionRingThirdEntwining.seed, step₁₂₃, step₁₂₄, step₁₃₄,
        onTriple, readTriple, Function.update, ha.2, hb.2, hc.2, ha.1, hb.1, hc.1, hE]
  have hr : OriginalChart
      (rightInputs original (HirotaDivisionRingThirdEntwining.seed s) 0) := by
    simpa [rightInputs, HirotaDivisionRingThirdEntwining.seed, readTriple] using hD
  exact ⟨hA, hB, hC,
    HirotaDivisionRingPathChartCriteria.pathsDomain_of_left_and_first_right _ hl hr⟩

/-- The third-companion guard is exactly its all-eight actual-call chart. -/
theorem third_guard_iff_actualCharts (s : State K) :
    HirotaDivisionRingThirdEntwining.Guard s ↔
      HirotaDivisionRingThirdEntwining.ActualCharts s :=
  ⟨HirotaDivisionRingThirdEntwining.actualCharts s, third_guard_of_actualCharts s⟩

/-- Source `en2` needs only its eight actual local-call chart memberships. -/
theorem third_entwining_of_actualCharts (s : State K)
    (h : HirotaDivisionRingThirdEntwining.ActualCharts s) :
    EntwiningTetrahedron.leftPath third third third original s =
      EntwiningTetrahedron.rightPath third third third original s :=
  HirotaDivisionRingThirdEntwining.entwining s (third_guard_of_actualCharts s h)

end IntegrableSystems.Simplex.TrackT.HirotaDivisionRingGuardCharacterization
