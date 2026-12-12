module

public import IntegrableSystems.Simplex.TrackT.HirotaPathChartCriteria
public import IntegrableSystems.Simplex.TrackT.HirotaCompanionSeven

/-!
# Exact actual-call characterization of the seventh Hirota companion guard

The short product identity below uses only local output identities under
the four right-call charts. Together with the actual first left-call chart,
it forces the missing ordinary denominator and hence the reconstructed seed
chart. It avoids expanding the fourfold rational path.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.HirotaSevenGuardCharacterization

open RefactorizationPrinciple HirotaCompanionCharts HirotaCompanionSeven

variable {K : Type*} [Field K]

/-- The four actual right-call charts, without a reconstructed-seed assumption. -/
structure RightCharts (s : State K) : Prop where
  first : ThirdChart (s 2, s 4, s 5)
  second : ThirdChart (s 1, s 3, (rightFirst s).2.2)
  third : FirstChart (s 0, (rightSecond s).2.1, (rightFirst s).2.1)
  fourth : FirstChart ((rightThird s).1, (rightSecond s).1, (rightFirst s).1)

/-- A local product identity exposes precisely the remaining ordinary middle denominator. -/
theorem seed_Q_product (s : State K) (h : RightCharts s) :
    HirotaTetrahedron.Q (seed s) * (rightThird s).2.2 * (rightFourth s).2.2 =
      s 3 * s 4 * (s 1 - s 0) := by
  let a := rightFirst s
  let b := rightSecond s
  let c := rightThird s
  let d := rightFourth s
  have haSum : a.1 + s 5 = s 4 := by
    dsimp [a, rightFirst, thirdInverse]
    ring
  have haProduct : a.2.1 * s 5 = a.2.2 * s 4 := by
    dsimp [a, rightFirst, thirdInverse]
    ring
  have hbSum : b.1 + a.2.2 = s 3 := by
    change (s 3 - a.2.2) + a.2.2 = s 3
    ring
  have hbProduct : b.1 * b.2.1 = s 1 * s 3 := by
    have hbGap : s 3 - a.2.2 ≠ 0 := h.second.2.2.2
    change (s 3 - a.2.2) * ((s 3 - a.2.2)⁻¹ * s 3 * s 1) = s 1 * s 3
    field_simp
  have hcDifference : c.2.2 = b.2.1 - s 0 := rfl
  have hcProduct : c.1 * c.2.2 = a.2.1 * s 0 := by
    have hcGap : b.2.1 - s 0 ≠ 0 := h.third.2.2.2
    change a.2.1 * s 0 * (b.2.1 - s 0)⁻¹ * (b.2.1 - s 0) = a.2.1 * s 0
    field_simp
  have hdDifference : d.2.2 = b.1 - c.1 := rfl
  have hdProduct : d.1 * d.2.2 = a.1 * c.1 := by
    have hdGap : b.1 - c.1 ≠ 0 := h.fourth.2.2.2
    change a.1 * c.1 * (b.1 - c.1)⁻¹ * (b.1 - c.1) = a.1 * c.1
    field_simp
  change (d.1 + a.1 + s 5) * c.2.2 * d.2.2 = _
  calc
    (d.1 + a.1 + s 5) * c.2.2 * d.2.2 =
        (d.1 * d.2.2 + (a.1 + s 5) * d.2.2) * c.2.2 := by ring
    _ = (a.1 * c.1 + s 4 * (b.1 - c.1)) * c.2.2 := by
      rw [hdProduct, haSum, hdDifference]
    _ = s 4 * b.1 * c.2.2 - s 5 * (c.1 * c.2.2) := by
      rw [← haSum]
      ring
    _ = s 4 * b.1 * (b.2.1 - s 0) - s 5 * (a.2.1 * s 0) := by
      rw [hcProduct, hcDifference]
    _ = s 4 * (b.1 * b.2.1) - (s 4 * b.1 + a.2.1 * s 5) * s 0 := by ring
    _ = s 4 * (s 1 * s 3) - (s 4 * b.1 + a.2.2 * s 4) * s 0 := by
      rw [hbProduct, haProduct]
    _ = s 4 * s 1 * s 3 - s 4 * (b.1 + a.2.2) * s 0 := by ring
    _ = s 4 * s 1 * s 3 - s 4 * s 3 * s 0 := by rw [hbSum]
    _ = s 3 * s 4 * (s 1 - s 0) := by ring

/-- Actual call membership supplies the four right-call hypotheses used in the product identity. -/
theorem rightCharts_of_actual (s : State K) (h : ActualCharts s) : RightCharts s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [HirotaCompanionSeven.rightInputs, readTriple] using (h 0).2
  · simpa [HirotaCompanionSeven.rightInputs, rightFirst, step₂₃₄, onTriple, readTriple,
      Function.update] using (h 1).2
  · simpa [HirotaCompanionSeven.rightInputs, rightFirst, rightSecond, step₂₃₄, step₁₃₄,
      onTriple, readTriple, Function.update] using (h 2).2
  · simpa [HirotaCompanionSeven.rightInputs, rightFirst, rightSecond, rightThird,
      step₂₃₄, step₁₃₄, step₁₂₄, onTriple, readTriple, Function.update] using (h 3).2

/-- The actual first left-call chart forces the missing middle denominator to be nonzero. -/
theorem seed_Q_ne_zero (s : State K) (h : RightCharts s)
    (hl : FirstChart (s 0, s 1, s 2)) : HirotaTetrahedron.Q (seed s) ≠ 0 := by
  have hm : s 3 * s 4 * (s 1 - s 0) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h.second.2.1 h.first.2.1) hl.2.2.2
  intro hq
  apply hm
  rw [← seed_Q_product s h, hq, zero_mul, zero_mul]

private theorem seed_earlyCharts (s : State K) (h : RightCharts s) :
    HirotaPathChartCriteria.EarlyCharts (seed s) := by
  have ha : OriginalGraph ((rightFirst s).1, (rightFirst s).2.1, s 5)
      (s 2, s 4, (rightFirst s).2.2) :=
    (inverseThird_graph_iff _ _ _ _ _ _).mpr ⟨h.first, rfl⟩
  have hb : OriginalGraph ((rightSecond s).1, (rightSecond s).2.1, (rightFirst s).2.2)
      (s 1, s 3, (rightSecond s).2.2) :=
    (inverseThird_graph_iff _ _ _ _ _ _).mpr ⟨h.second, rfl⟩
  have hc : OriginalGraph ((rightThird s).1, (rightSecond s).2.1, (rightFirst s).2.1)
      (s 0, (rightThird s).2.1, (rightThird s).2.2) :=
    (first_graph_iff _ _ _ _ _ _).mpr ⟨h.third, rfl⟩
  have hd : OriginalGraph ((rightFourth s).1, (rightSecond s).1, (rightFirst s).1)
      ((rightThird s).1, (rightFourth s).2.1, (rightFourth s).2.2) :=
    (first_graph_iff _ _ _ _ _ _).mpr ⟨h.fourth, rfl⟩
  constructor
  · simpa [RefactorizationPrinciple.leftInputs, seed, readTriple] using hd.1
  · simpa [RefactorizationPrinciple.leftInputs, seed, step₁₂₃,
      onTriple, readTriple, Function.update, hd.2] using hc.1
  · simpa [RefactorizationPrinciple.rightInputs, seed, readTriple] using ha.1
  · simpa [RefactorizationPrinciple.rightInputs, seed, step₂₃₄,
      onTriple, readTriple, Function.update, ha.2] using hb.1

/-- All eight actual `en7` charts force its previous reconstructed-seed guard. -/
theorem guard_of_actualCharts (s : State K) (h : ActualCharts s) : Guard s := by
  have hr := rightCharts_of_actual s h
  have hl : FirstChart (s 0, s 1, s 2) := by
    simpa [HirotaCompanionSeven.leftInputs, readTriple] using (h 0).1
  have hSeed := HirotaPathChartCriteria.regular_of_early (seed s)
    (seed_earlyCharts s hr) (seed_Q_ne_zero s hr hl)
  exact ⟨hr.first, hr.second, hr.third, hr.fourth, hSeed⟩

/-- The seventh-equation guard is exactly the all-eight actual-call chart. -/
theorem guard_iff_actualCharts (s : State K) : Guard s ↔ ActualCharts s :=
  ⟨HirotaCompanionSeven.actualCharts s, guard_of_actualCharts s⟩

/-- Source `en7` requires only its eight actual local-call chart memberships. -/
theorem entwining_of_actualCharts (s : State K) (h : ActualCharts s) :
    EntwiningTetrahedron.leftPath first first thirdInverse thirdInverse s =
      EntwiningTetrahedron.rightPath first first thirdInverse thirdInverse s :=
  HirotaCompanionSeven.entwining s (guard_of_actualCharts s h)

end IntegrableSystems.Simplex.TrackT.HirotaSevenGuardCharacterization
