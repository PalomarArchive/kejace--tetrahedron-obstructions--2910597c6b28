module

public import IntegrableSystems.Simplex.TrackT.HirotaTetrahedron

/-!
# Smaller actual-call criteria for the Hirota ordinary path chart

The regular eight-call chart can be recovered from specified smaller sets
of actual input charts. The intermediate prefixes used below require only
their stated nonzero denominators, not the desired final path-domain conclusion.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.HirotaPathChartCriteria

open RefactorizationPrinciple HirotaCompanionCharts HirotaTetrahedron

variable {K : Type*} [Field K]

/-- Exactly the first two actual input charts on each ordinary path. -/
structure EarlyCharts (s : State K) : Prop where
  leftFirst : OriginalChart (leftInputs original s 0)
  leftSecond : OriginalChart (leftInputs original s 1)
  rightFirst : OriginalChart (rightInputs original s 0)
  rightSecond : OriginalChart (rightInputs original s 1)

private def leftOne (s : State K) : State K :=
  ![s 0 * s 1 / (s 0 + s 2), s 0 + s 2, s 1 * s 2 / (s 0 + s 2),
    s 3, s 4, s 5]

private def leftTwo (s : State K) : State K :=
  ![s 0 * s 1 * s 3 / P s, s 0 + s 2, s 1 * s 2 / (s 0 + s 2),
    P s / (s 0 + s 2), s 3 * s 4 * (s 0 + s 2) / P s, s 5]

private def leftThree (s : State K) : State K :=
  ![s 0 * s 1 * s 3 / P s, P s / Q s, s 1 * s 2 / (s 0 + s 2), Q s,
    s 3 * s 4 * (s 0 + s 2) / P s, s 5 * P s / ((s 0 + s 2) * Q s)]

private def rightOne (s : State K) : State K :=
  ![s 0, s 1, s 2 * s 4 / (s 2 + s 5), s 3, s 2 + s 5,
    s 4 * s 5 / (s 2 + s 5)]

private theorem left_one (s : State K) : step₁₂₃ original s = leftOne s := by
  ext i
  fin_cases i <;>
    simp [step₁₂₃, onTriple, readTriple, original, leftOne, div_eq_mul_inv,
      mul_comm, mul_left_comm, mul_assoc]

private theorem right_one (s : State K) : step₂₃₄ original s = rightOne s := by
  ext i
  fin_cases i <;>
    simp [step₂₃₄, onTriple, readTriple, original, rightOne, div_eq_mul_inv,
      mul_comm, mul_left_comm, mul_assoc]

private theorem left_second_denominator (s : State K) (hs : s 0 + s 2 ≠ 0) :
    s 0 * s 1 / (s 0 + s 2) + s 4 = P s / (s 0 + s 2) := by
  dsimp [P]
  field_simp

private theorem right_second_denominator (s : State K) (hr : s 2 + s 5 ≠ 0) :
    s 1 + s 4 * s 5 / (s 2 + s 5) = H s / (s 2 + s 5) := by
  dsimp [H]
  field_simp

private theorem left_fourth_denominator (s : State K)
    (hs : s 0 + s 2 ≠ 0) (hq : Q s ≠ 0) :
    s 1 * s 2 / (s 0 + s 2) + s 5 * P s / ((s 0 + s 2) * Q s) = H s / Q s := by
  field_simp
  dsimp [P, Q, H]
  ring

private theorem left_two (s : State K) (hs : s 0 + s 2 ≠ 0) (hp : P s ≠ 0) :
    step₁₂₄ original (leftOne s) = leftTwo s := by
  have hd := left_second_denominator s hs
  ext i
  fin_cases i <;>
    simp [step₁₂₄, onTriple, readTriple, original, leftOne, leftTwo, hd] <;> field_simp

private theorem left_three (s : State K) (hs : s 0 + s 2 ≠ 0) (hq : Q s ≠ 0) :
    step₁₃₄ original (leftTwo s) = leftThree s := by
  have he : s 0 + s 2 + s 5 = Q s := rfl
  ext i
  fin_cases i <;>
    simp [step₁₃₄, onTriple, readTriple, original, leftTwo, leftThree, he] <;> field_simp

private theorem base_data (s : State K)
    (hl0 : OriginalChart (leftInputs original s 0))
    (hl1 : OriginalChart (leftInputs original s 1))
    (hr0 : OriginalChart (rightInputs original s 0)) :
    (∀ i, s i ≠ 0) ∧ s 0 + s 2 ≠ 0 ∧ s 2 + s 5 ≠ 0 ∧ P s ≠ 0 := by
  change OriginalChart (s 0, s 1, s 2) at hl0
  change OriginalChart (s 2, s 4, s 5) at hr0
  have hs : s 0 + s 2 ≠ 0 := hl0.2.2.2
  change OriginalChart (readTriple (step₁₂₃ original s) 0 3 4) at hl1
  rw [left_one] at hl1
  have hpdiv : P s / (s 0 + s 2) ≠ 0 := by
    simpa [readTriple, leftOne, left_second_denominator s hs] using hl1.2.2.2
  refine ⟨?_, hs, hr0.2.2.2, fun he ↦ hpdiv (by rw [he, zero_div])⟩
  intro i
  fin_cases i
  · exact hl0.1
  · exact hl0.2.1
  · exact hl0.2.2.1
  · exact hl1.2.1
  · exact hr0.2.1
  · exact hr0.2.2.1

/-- Four early actual calls and the common middle denominator force the full regular chart. -/
theorem regular_of_early (s : State K) (h : EarlyCharts s) (hq : Q s ≠ 0) :
    RegularChart s := by
  obtain ⟨hu, hs, hr, hp⟩ := base_data s h.leftFirst h.leftSecond h.rightFirst
  have hr1 := h.rightSecond
  change OriginalChart (readTriple (step₂₃₄ original s) 1 3 5) at hr1
  rw [right_one] at hr1
  have hhdiv : H s / (s 2 + s 5) ≠ 0 := by
    simpa [readTriple, rightOne, right_second_denominator s hr] using hr1.2.2.2
  exact ⟨hu, hs, hr, hp, hq, fun he ↦ hhdiv (by rw [he, zero_div])⟩

/-- The full regular chart supplies the four early actual calls. -/
theorem early_of_regular (s : State K) (h : RegularChart s) : EarlyCharts s := by
  have hd := pathsDomain_of_regularChart s h
  exact ⟨(hd 0).1, (hd 1).1, (hd 0).2, (hd 1).2⟩

/-- Exact four-early-call characterization, with the separate middle denominator retained. -/
theorem early_and_Q_iff_regular (s : State K) :
    (EarlyCharts s ∧ Q s ≠ 0) ↔ RegularChart s :=
  ⟨fun h ↦ regular_of_early s h.1 h.2, fun h ↦ ⟨early_of_regular s h, h.2.2.2.2.1⟩⟩

/-- Four actual left charts and the first right chart force all regular-chart conditions. -/
theorem regular_of_left_and_first_right (s : State K)
    (hl : ∀ i, OriginalChart (leftInputs original s i))
    (hr : OriginalChart (rightInputs original s 0)) : RegularChart s := by
  obtain ⟨hu, hs, hr0, hp⟩ := base_data s (hl 0) (hl 1) hr
  have hl2 := hl 2
  change OriginalChart
    (readTriple (step₁₂₄ original (step₁₂₃ original s)) 1 3 5) at hl2
  rw [left_one, left_two s hs hp] at hl2
  have hq : Q s ≠ 0 := by simpa [readTriple, leftTwo, Q] using hl2.2.2.2
  have hl3 := hl 3
  change OriginalChart
    (readTriple (step₁₃₄ original (step₁₂₄ original (step₁₂₃ original s))) 2 4 5) at hl3
  rw [left_one, left_two s hs hp, left_three s hs hq] at hl3
  have hhdiv : H s / Q s ≠ 0 := by
    simpa [readTriple, leftThree, left_fourth_denominator s hs hq] using hl3.2.2.2
  exact ⟨hu, hs, hr0, hp, hq, fun he ↦ hhdiv (by rw [he, zero_div])⟩

/-- Those five actual calls imply all eight ordinary local charts. -/
theorem pathsDomain_of_left_and_first_right (s : State K)
    (hl : ∀ i, OriginalChart (leftInputs original s i))
    (hr : OriginalChart (rightInputs original s 0)) :
    PathsDomain original OriginalChart s :=
  pathsDomain_of_regularChart s (regular_of_left_and_first_right s hl hr)

/-- Exact five-call characterization of the ordinary regular chart. -/
theorem left_and_first_right_iff_regular (s : State K) :
    ((∀ i, OriginalChart (leftInputs original s i)) ∧
      OriginalChart (rightInputs original s 0)) ↔ RegularChart s := by
  constructor
  · rintro ⟨hl, hr⟩
    exact regular_of_left_and_first_right s hl hr
  · intro h
    have hd := pathsDomain_of_regularChart s h
    exact ⟨fun i ↦ (hd i).1, (hd 0).2⟩

end IntegrableSystems.Simplex.TrackT.HirotaPathChartCriteria
