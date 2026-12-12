module

public import IntegrableSystems.Simplex.TrackT.HirotaPathChartCriteria
public import IntegrableSystems.Simplex.TrackT.HirotaFirstCompanionEntwining

/-!
# Exact Hirota first/third companion guard characterization

For these commutative-field formulas, all eight actual companion-call charts
force the reconstructed ordinary seed chart. The proof reconstructs five
specified ordinary calls and uses the smaller ordinary chart criterion.
This is not an assumed generic partial-companion propagation principle.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.HirotaGuardCharacterization

open RefactorizationPrinciple HirotaCompanionCharts

variable {K : Type*} [Field K]

/-- Actual `en2` call charts force its explicit reconstructed-seed guard. -/
theorem third_guard_of_actualCharts (s : State K)
    (h : HirotaThirdCompanionEntwining.ActualCharts s) :
    HirotaThirdCompanionEntwining.Guard s := by
  have hA : ThirdChart (s 0, s 1, s 2) := by
    simpa [HirotaThirdCompanionEntwining.leftInputs, readTriple] using (h 0).1
  have hB : ThirdChart ((HirotaThirdCompanionEntwining.firstOutput s).1, s 3, s 4) := by
    simpa [HirotaThirdCompanionEntwining.leftInputs,
      HirotaThirdCompanionEntwining.firstOutput, step₁₂₃, onTriple, readTriple,
      Function.update] using (h 1).1
  have hC : ThirdChart ((HirotaThirdCompanionEntwining.firstOutput s).2.1,
      (HirotaThirdCompanionEntwining.secondOutput s).2.1, s 5) := by
    simpa [HirotaThirdCompanionEntwining.leftInputs,
      HirotaThirdCompanionEntwining.firstOutput, HirotaThirdCompanionEntwining.secondOutput,
      step₁₂₃, step₁₂₄, onTriple, readTriple, Function.update] using (h 2).1
  have hD : OriginalChart ((HirotaThirdCompanionEntwining.firstOutput s).2.2,
      (HirotaThirdCompanionEntwining.secondOutput s).2.2,
      (HirotaThirdCompanionEntwining.thirdOutput s).2.2) := by
    simpa [HirotaThirdCompanionEntwining.leftInputs,
      HirotaThirdCompanionEntwining.firstOutput, HirotaThirdCompanionEntwining.secondOutput,
      HirotaThirdCompanionEntwining.thirdOutput, step₁₂₃, step₁₂₄, step₁₃₄,
      onTriple, readTriple, Function.update] using (h 3).1
  have hE : OriginalChart (s 2, s 4, s 5) := by
    simpa [HirotaThirdCompanionEntwining.rightInputs, readTriple] using (h 0).2
  have ha : OriginalGraph (s 0, s 1, (HirotaThirdCompanionEntwining.firstOutput s).2.2)
      ((HirotaThirdCompanionEntwining.firstOutput s).1,
        (HirotaThirdCompanionEntwining.firstOutput s).2.1, s 2) :=
    (third_graph_iff _ _ _ _ _ _).mpr ⟨hA, rfl⟩
  have hb : OriginalGraph ((HirotaThirdCompanionEntwining.firstOutput s).1, s 3,
      (HirotaThirdCompanionEntwining.secondOutput s).2.2)
      ((HirotaThirdCompanionEntwining.secondOutput s).1,
        (HirotaThirdCompanionEntwining.secondOutput s).2.1, s 4) :=
    (third_graph_iff _ _ _ _ _ _).mpr ⟨hB, rfl⟩
  have hc : OriginalGraph ((HirotaThirdCompanionEntwining.firstOutput s).2.1,
      (HirotaThirdCompanionEntwining.secondOutput s).2.1,
      (HirotaThirdCompanionEntwining.thirdOutput s).2.2)
      ((HirotaThirdCompanionEntwining.thirdOutput s).1,
        (HirotaThirdCompanionEntwining.thirdOutput s).2.1, s 5) :=
    (third_graph_iff _ _ _ _ _ _).mpr ⟨hC, rfl⟩
  have hl : ∀ i, OriginalChart
      (leftInputs original (HirotaThirdCompanionEntwining.seed s) i) := by
    intro i
    fin_cases i <;>
      simp [leftInputs, HirotaThirdCompanionEntwining.seed, step₁₂₃, step₁₂₄, step₁₃₄,
        onTriple, readTriple, Function.update, ha.2, hb.2, hc.2, ha.1, hb.1, hc.1, hE]
  have hr : OriginalChart
      (rightInputs original (HirotaThirdCompanionEntwining.seed s) 0) := by
    simpa [rightInputs, HirotaThirdCompanionEntwining.seed, readTriple] using hD
  exact ⟨hA, hB, hC,
    HirotaPathChartCriteria.regular_of_left_and_first_right _ hl hr⟩

/-- The third-companion guard is exactly its all-eight actual-call chart. -/
theorem third_guard_iff_actualCharts (s : State K) :
    HirotaThirdCompanionEntwining.Guard s ↔
      HirotaThirdCompanionEntwining.ActualCharts s :=
  ⟨HirotaThirdCompanionEntwining.actualCharts s, third_guard_of_actualCharts s⟩

/-- Source `en2` needs only its eight actual local-call chart memberships. -/
theorem third_entwining_of_actualCharts (s : State K)
    (h : HirotaThirdCompanionEntwining.ActualCharts s) :
    EntwiningTetrahedron.leftPath third third third original s =
      EntwiningTetrahedron.rightPath third third third original s :=
  HirotaThirdCompanionEntwining.entwining s (third_guard_of_actualCharts s h)

/-- Reflection gives the exact same necessity/sufficiency statement for the first companion. -/
theorem first_guard_iff_actualCharts (s : State K) :
    HirotaFirstCompanionEntwining.Guard s ↔
      HirotaFirstCompanionEntwining.ActualCharts s := by
  change HirotaThirdCompanionEntwining.Guard
    (HirotaFirstCompanionEntwining.reflectState s) ↔ _
  rw [third_guard_iff_actualCharts]
  exact (HirotaFirstCompanionEntwining.actualCharts_iff_reflected s).symm

/-- Source `en1` also needs only its eight actual local-call chart memberships. -/
theorem first_entwining_of_actualCharts (s : State K)
    (h : HirotaFirstCompanionEntwining.ActualCharts s) :
    EntwiningTetrahedron.leftPath original first first first s =
      EntwiningTetrahedron.rightPath original first first first s :=
  HirotaFirstCompanionEntwining.entwining s ((first_guard_iff_actualCharts s).mpr h)

end IntegrableSystems.Simplex.TrackT.HirotaGuardCharacterization
