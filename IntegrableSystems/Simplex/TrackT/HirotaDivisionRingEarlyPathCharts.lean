module

public import IntegrableSystems.Simplex.TrackT.HirotaDivisionRingPathChartCriteria

/-!
# Ordered Hirota path domain from four early calls and the middle denominator

The first two actual input charts on each ordinary path, together with `s 0 + s 2 + s 5 ≠ 0`,
give the full actual eight-call domain. The proof uses the checked ordered
identity `R * U = S * V` and the checked five-call criterion.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.HirotaDivisionRingEarlyPathCharts

open RefactorizationPrinciple HirotaCompanionCharts

variable {K : Type*} [DivisionRing K]

/-- Exactly the first two actual ordinary input charts on each path. -/
structure EarlyCharts (s : State K) : Prop where
  leftFirst : OriginalChart (leftInputs original s 0)
  leftSecond : OriginalChart (leftInputs original s 1)
  rightFirst : OriginalChart (rightInputs original s 0)
  rightSecond : OriginalChart (rightInputs original s 1)

/-- The four early calls and the common middle denominator imply all eight actual charts. -/
theorem pathsDomain_of_early (s : State K) (h : EarlyCharts s)
    (hR : s 0 + s 2 + s 5 ≠ 0) : PathsDomain original OriginalChart s := by
  let A := original (s 0, s 1, s 2)
  let B := original (A.1, s 3, s 4)
  let C := original (A.2.1, B.2.1, s 5)
  let D := original (s 2, s 4, s 5)
  have hA : OriginalChart (s 0, s 1, s 2) := h.leftFirst
  have hB : OriginalChart (A.1, s 3, s 4) := by
    simpa [leftInputs, step₁₂₃, onTriple, readTriple, A] using h.leftSecond
  have hD : OriginalChart (s 2, s 4, s 5) := h.rightFirst
  have hF : OriginalChart (s 1, s 3, D.2.2) := by
    simpa [rightInputs, step₂₃₄, onTriple, readTriple, D] using h.rightSecond
  have hP : s 0 + s 2 ≠ 0 := hA.2.2.2
  have hQ : A.1 + s 4 ≠ 0 := hB.2.2.2
  have hS : s 2 + s 5 ≠ 0 := hD.2.2.2
  have hV : s 1 + D.2.2 ≠ 0 := hF.2.2.2
  have hC : OriginalChart (A.2.1, B.2.1, s 5) :=
    ⟨hP, hQ, hD.2.2.1, hR⟩
  have hU : A.2.2 + C.2.2 ≠ 0 := by
    intro hu
    have he := HirotaDivisionRingPathChartCriteria.left_fourth_denominator
      (s 0) (s 1) (s 2) (s 4) (s 5) hP hR hS
    change (s 0 + s 2 + s 5) * (A.2.2 + C.2.2) =
      (s 2 + s 5) * (s 1 + D.2.2) at he
    rw [hu, mul_zero] at he
    exact (mul_ne_zero hS hV) he.symm
  have hE : OriginalChart (A.2.2, B.2.2, C.2.2) :=
    ⟨(HirotaDivisionRingLocal.original_preserves _ hA).2.2.1,
      (HirotaDivisionRingLocal.original_preserves _ hB).2.2.1,
      (HirotaDivisionRingLocal.original_preserves _ hC).2.2.1, hU⟩
  have hl : ∀ i, OriginalChart (leftInputs original s i) := by
    intro i
    fin_cases i
    · exact h.leftFirst
    · exact h.leftSecond
    · simpa [leftInputs, step₁₂₃, step₁₂₄, onTriple, readTriple, A, B] using hC
    · simpa [leftInputs, step₁₂₃, step₁₂₄, step₁₃₄, onTriple, readTriple, A, B, C]
        using hE
  exact HirotaDivisionRingPathChartCriteria.pathsDomain_of_left_and_first_right
    s hl h.rightFirst

/-- Restricting the full actual domain gives the four early chart hypotheses. -/
theorem early_of_pathsDomain (s : State K) (h : PathsDomain original OriginalChart s) :
    EarlyCharts s :=
  ⟨(h 0).1, (h 1).1, (h 0).2, (h 1).2⟩

/-- The third actual left chart includes the common middle denominator. -/
theorem middle_ne_zero_of_pathsDomain (s : State K)
    (h : PathsDomain original OriginalChart s) : s 0 + s 2 + s 5 ≠ 0 :=
  (h 2).1.2.2.2

/-- Exact equivalence of the early-chart criterion and the full actual path domain. -/
theorem early_and_middle_iff_pathsDomain (s : State K) :
    (EarlyCharts s ∧ s 0 + s 2 + s 5 ≠ 0) ↔ PathsDomain original OriginalChart s :=
  ⟨fun h ↦ pathsDomain_of_early s h.1 h.2,
    fun h ↦ ⟨early_of_pathsDomain s h, middle_ne_zero_of_pathsDomain s h⟩⟩

end IntegrableSystems.Simplex.TrackT.HirotaDivisionRingEarlyPathCharts
