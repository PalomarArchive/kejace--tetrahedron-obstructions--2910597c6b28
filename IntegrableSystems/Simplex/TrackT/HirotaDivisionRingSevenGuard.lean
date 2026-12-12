module

public import IntegrableSystems.Simplex.TrackT.HirotaDivisionRingEarlyPathCharts
public import IntegrableSystems.Simplex.TrackT.HirotaDivisionRingCompanionSeven

/-!
# Exact actual-call domain for ordered Hirota mixed companion entwining

The four actual right charts and the first actual left chart force the
ordinary reconstructed-seed domain. The key denominator product retains
the order `R * d₃ * c₃ = s₄ * s₃ * (s₁ - s₀)` over every division ring.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.HirotaDivisionRingSevenGuard

open RefactorizationPrinciple HirotaCompanionCharts HirotaDivisionRingCompanionSeven

variable {K : Type*} [DivisionRing K]

/-- Exactly the four actual right-call charts, with no reconstructed-seed hypothesis. -/
structure RightCharts (s : State K) : Prop where
  first : ThirdChart (s 2, s 4, s 5)
  second : ThirdChart (s 1, s 3, (rightFirst s).2.2)
  third : FirstChart (s 0, (rightSecond s).2.1, (rightFirst s).2.1)
  fourth : FirstChart ((rightThird s).1, (rightSecond s).1, (rightFirst s).1)

/-- The missing ordinary middle denominator has an explicitly ordered nonzero product. -/
theorem seed_middle_product (s : State K) (h : RightCharts s) :
    (seed s 0 + seed s 2 + seed s 5) * (rightFourth s).2.2 * (rightThird s).2.2 =
      s 4 * s 3 * (s 1 - s 0) := by
  let a := rightFirst s
  let b := rightSecond s
  let c := rightThird s
  let d := rightFourth s
  have haSum : a.1 + s 5 = s 4 := by
    change (s 4 - s 5) + s 5 = s 4
    abel
  have haProduct : s 5 * a.2.1 = s 4 * a.2.2 := by
    simpa only [a, rightFirst, thirdInverse, mul_assoc] using
      congrArg (fun t ↦ t * s 2)
        (HirotaDivisionRingGraphs.parallel_difference (s 4) (s 5) h.first.2.2.2).symm
  have hbSum : b.1 + a.2.2 = s 3 := by
    change (s 3 - a.2.2) + a.2.2 = s 3
    abel
  have hbProduct : b.1 * b.2.1 = s 3 * s 1 := by
    have hbGap : s 3 - a.2.2 ≠ 0 := h.second.2.2.2
    change (s 3 - a.2.2) * ((s 3 - a.2.2)⁻¹ * s 3 * s 1) = s 3 * s 1
    simp only [← mul_assoc, mul_inv_cancel₀ hbGap, one_mul]
  have hcDifference : c.2.2 = b.2.1 - s 0 := rfl
  have hcProduct : c.1 * c.2.2 = a.2.1 * s 0 := by
    have hcGap : b.2.1 - s 0 ≠ 0 := h.third.2.2.2
    change a.2.1 * s 0 * (b.2.1 - s 0)⁻¹ * (b.2.1 - s 0) = a.2.1 * s 0
    simp only [mul_assoc, inv_mul_cancel₀ hcGap, mul_one]
  have hdDifference : d.2.2 = b.1 - c.1 := rfl
  have hdProduct : d.1 * d.2.2 = a.1 * c.1 := by
    have hdGap : b.1 - c.1 ≠ 0 := h.fourth.2.2.2
    change a.1 * c.1 * (b.1 - c.1)⁻¹ * (b.1 - c.1) = a.1 * c.1
    simp only [mul_assoc, inv_mul_cancel₀ hdGap, mul_one]
  change (d.1 + a.1 + s 5) * d.2.2 * c.2.2 = _
  calc
    _ = (d.1 * d.2.2 + (a.1 + s 5) * d.2.2) * c.2.2 := by noncomm_ring
    _ = (a.1 * c.1 + s 4 * (b.1 - c.1)) * c.2.2 := by
      rw [hdProduct, haSum, hdDifference]
    _ = s 4 * b.1 * c.2.2 - s 5 * (c.1 * c.2.2) := by
      rw [← haSum]
      noncomm_ring
    _ = s 4 * b.1 * (b.2.1 - s 0) - s 5 * (a.2.1 * s 0) := by
      rw [hcProduct, hcDifference]
    _ = s 4 * (b.1 * b.2.1) - (s 4 * b.1 + s 5 * a.2.1) * s 0 := by
      noncomm_ring
    _ = s 4 * (s 3 * s 1) - (s 4 * b.1 + s 4 * a.2.2) * s 0 := by
      rw [hbProduct, haProduct]
    _ = s 4 * (s 3 * s 1) - s 4 * (b.1 + a.2.2) * s 0 := by noncomm_ring
    _ = s 4 * (s 3 * s 1) - s 4 * s 3 * s 0 := by rw [hbSum]
    _ = s 4 * s 3 * (s 1 - s 0) := by noncomm_ring

/-- Actual right input memberships give precisely the four hypotheses of the product identity. -/
theorem rightCharts_of_actual (s : State K) (h : ActualCharts s) : RightCharts s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [HirotaDivisionRingCompanionSeven.rightInputs, readTriple] using (h 0).2
  · simpa [HirotaDivisionRingCompanionSeven.rightInputs, rightFirst, step₂₃₄,
      onTriple, readTriple, Function.update] using (h 1).2
  · simpa [HirotaDivisionRingCompanionSeven.rightInputs, rightFirst, rightSecond,
      step₂₃₄, step₁₃₄, onTriple, readTriple, Function.update] using (h 2).2
  · simpa [HirotaDivisionRingCompanionSeven.rightInputs, rightFirst, rightSecond,
      rightThird, step₂₃₄, step₁₃₄, step₁₂₄, onTriple, readTriple, Function.update]
      using (h 3).2

/-- The first actual left chart forces the missing reconstructed-seed denominator to be nonzero. -/
theorem seed_middle_ne_zero (s : State K) (h : RightCharts s)
    (hl : FirstChart (s 0, s 1, s 2)) : seed s 0 + seed s 2 + seed s 5 ≠ 0 := by
  have hm : s 4 * s 3 * (s 1 - s 0) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h.first.2.1 h.second.2.1) hl.2.2.2
  intro hR
  apply hm
  rw [← seed_middle_product s h, hR, zero_mul, zero_mul]

/-- The four actual right companion graphs supply both first-two ordinary chart pairs. -/
theorem seed_earlyCharts (s : State K) (h : RightCharts s) :
    HirotaDivisionRingEarlyPathCharts.EarlyCharts (seed s) := by
  have ha : OriginalGraph ((rightFirst s).1, (rightFirst s).2.1, s 5)
      (s 2, s 4, (rightFirst s).2.2) :=
    (inverseThird_graph_iff _ _ _ _ _ _).mpr ⟨h.first, rfl⟩
  have hb : OriginalGraph ((rightSecond s).1, (rightSecond s).2.1, (rightFirst s).2.2)
      (s 1, s 3, (rightSecond s).2.2) :=
    (inverseThird_graph_iff _ _ _ _ _ _).mpr ⟨h.second, rfl⟩
  have hc : OriginalGraph ((rightThird s).1, (rightSecond s).2.1, (rightFirst s).2.1)
      (s 0, (rightThird s).2.1, (rightThird s).2.2) :=
    (HirotaDivisionRingGraphs.first_graph_iff _ _ _ _ _ _).mpr ⟨h.third, rfl⟩
  have hd : OriginalGraph ((rightFourth s).1, (rightSecond s).1, (rightFirst s).1)
      ((rightThird s).1, (rightFourth s).2.1, (rightFourth s).2.2) :=
    (HirotaDivisionRingGraphs.first_graph_iff _ _ _ _ _ _).mpr ⟨h.fourth, rfl⟩
  constructor
  · simpa [RefactorizationPrinciple.leftInputs, seed, readTriple] using hd.1
  · simpa [RefactorizationPrinciple.leftInputs, seed, step₁₂₃,
      onTriple, readTriple, Function.update, hd.2] using hc.1
  · simpa [RefactorizationPrinciple.rightInputs, seed, readTriple] using ha.1
  · simpa [RefactorizationPrinciple.rightInputs, seed, step₂₃₄,
      onTriple, readTriple, Function.update, ha.2] using hb.1

/-- Four actual right charts and the first actual left chart recover the sufficient seed guard. -/
theorem guard_of_rightCharts_and_firstLeft (s : State K) (h : RightCharts s)
    (hl : FirstChart (s 0, s 1, s 2)) : Guard s :=
  ⟨h.first, h.second, h.third, h.fourth,
    HirotaDivisionRingEarlyPathCharts.pathsDomain_of_early (seed s)
      (seed_earlyCharts s h) (seed_middle_ne_zero s h hl)⟩

/-- The eight actual mixed-companion charts recover the full reconstructed-seed guard. -/
theorem guard_of_actualCharts (s : State K) (h : ActualCharts s) : Guard s := by
  have hl : FirstChart (s 0, s 1, s 2) := by
    simpa [HirotaDivisionRingCompanionSeven.leftInputs, readTriple] using (h 0).1
  exact guard_of_rightCharts_and_firstLeft s (rightCharts_of_actual s h) hl

/-- The seed guard is equivalent to the five specified actual local call charts. -/
theorem guard_iff_rightCharts_and_firstLeft (s : State K) :
    Guard s ↔ RightCharts s ∧ FirstChart (s 0, s 1, s 2) := by
  constructor
  · intro h
    refine ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, ?_⟩
    simpa [HirotaDivisionRingCompanionSeven.leftInputs, readTriple] using
      (HirotaDivisionRingCompanionSeven.actualCharts s h 0).1
  · rintro ⟨hr, hl⟩
    exact guard_of_rightCharts_and_firstLeft s hr hl

/-- The reconstructed-seed guard is exactly the full actual eight-call mixed-companion domain. -/
theorem guard_iff_actualCharts (s : State K) : Guard s ↔ ActualCharts s :=
  ⟨HirotaDivisionRingCompanionSeven.actualCharts s, guard_of_actualCharts s⟩

/-- Source `en7` holds over every division ring on its own eight actual input charts. -/
theorem entwining_of_actualCharts (s : State K) (h : ActualCharts s) :
    EntwiningTetrahedron.leftPath first first thirdInverse thirdInverse s =
      EntwiningTetrahedron.rightPath first first thirdInverse thirdInverse s :=
  HirotaDivisionRingCompanionSeven.entwining s (guard_of_actualCharts s h)

end IntegrableSystems.Simplex.TrackT.HirotaDivisionRingSevenGuard
