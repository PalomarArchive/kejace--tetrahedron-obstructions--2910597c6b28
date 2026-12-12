module

public import IntegrableSystems.Simplex.TrackT.HirotaCompanionCharts

/-!
# The commutative Hirota tetrahedron map on actual path domains

The original Hirota map from Kassotakis, arXiv:2410.06888, §3 (`hirota`),
has a common endpoint on the two supported four-step paths. This file records
every denominator used in that computation and relates it to the actual eight
local triple charts. It does not assert a total tetrahedron identity at poles.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.HirotaTetrahedron

open RefactorizationPrinciple HirotaCompanionCharts

variable {K : Type*} [Field K]

/-- The numerator of the second left-path denominator. -/
def P (s : State K) : K := s 0 * s 1 + s 4 * (s 0 + s 2)

/-- The common middle coordinate after three updates. -/
def Q (s : State K) : K := s 0 + s 2 + s 5

/-- The numerator of the second right-path denominator. -/
def H (s : State K) : K := s 1 * s 2 + s 1 * s 5 + s 4 * s 5

/-- Five explicit nonzero polynomials suffice for the rational endpoint computation. -/
def DenominatorChart (s : State K) : Prop :=
  s 0 + s 2 ≠ 0 ∧ s 2 + s 5 ≠ 0 ∧ P s ≠ 0 ∧ Q s ≠ 0 ∧ H s ≠ 0

/-- The initial nonzero coordinates together with the five path polynomials. -/
def RegularChart (s : State K) : Prop := (∀ i, s i ≠ 0) ∧ DenominatorChart s

/-- The common six-coordinate endpoint, in support order `123,145,246,356`. -/
def endpoint (s : State K) : State K :=
  ![s 0 * s 1 * s 3 / P s, P s / Q s,
    s 1 * s 2 * s 3 * s 4 * Q s / (P s * H s), Q s, H s / Q s,
    s 3 * s 4 * s 5 / H s]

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

private def rightTwo (s : State K) : State K :=
  ![s 0, s 1 * s 3 * (s 2 + s 5) / H s, s 2 * s 4 / (s 2 + s 5),
    H s / (s 2 + s 5), s 2 + s 5, s 3 * s 4 * s 5 / H s]

private def rightThree (s : State K) : State K :=
  ![s 0 * H s / ((s 2 + s 5) * Q s), s 1 * s 3 * (s 2 + s 5) / H s,
    s 2 * s 4 / (s 2 + s 5), Q s, H s / Q s, s 3 * s 4 * s 5 / H s]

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

private theorem right_second_denominator (s : State K) (hs : s 2 + s 5 ≠ 0) :
    s 1 + s 4 * s 5 / (s 2 + s 5) = H s / (s 2 + s 5) := by
  dsimp [H]
  field_simp

private theorem left_fourth_denominator (s : State K)
    (hs : s 0 + s 2 ≠ 0) (hq : Q s ≠ 0) :
    s 1 * s 2 / (s 0 + s 2) + s 5 * P s / ((s 0 + s 2) * Q s) =
      H s / Q s := by
  field_simp
  dsimp [P, Q, H]
  ring

private theorem right_fourth_denominator (s : State K)
    (hs : s 2 + s 5 ≠ 0) (hq : Q s ≠ 0) :
    s 0 * H s / ((s 2 + s 5) * Q s) + s 2 * s 4 / (s 2 + s 5) =
      P s / Q s := by
  field_simp
  dsimp [P, Q, H]
  ring

private theorem left_two (s : State K) (hs : s 0 + s 2 ≠ 0) (hp : P s ≠ 0) :
    step₁₂₄ original (leftOne s) = leftTwo s := by
  have hd := left_second_denominator s hs
  ext i
  fin_cases i <;>
    simp [step₁₂₄, onTriple, readTriple, original, leftOne, leftTwo, hd] <;> field_simp

private theorem right_two (s : State K) (hr : s 2 + s 5 ≠ 0) (hh : H s ≠ 0) :
    step₁₃₄ original (rightOne s) = rightTwo s := by
  have hd := right_second_denominator s hr
  ext i
  fin_cases i <;>
    simp [step₁₃₄, onTriple, readTriple, original, rightOne, rightTwo, hd] <;> field_simp

private theorem left_three (s : State K) (h : DenominatorChart s) :
    step₁₃₄ original (leftTwo s) = leftThree s := by
  have he : s 0 + s 2 + s 5 = Q s := rfl
  rcases h with ⟨hs, hr, hp, hq, hh⟩
  ext i
  fin_cases i <;>
    simp [step₁₃₄, onTriple, readTriple, original, leftTwo, leftThree, he] <;> field_simp

private theorem right_three (s : State K) (h : DenominatorChart s) :
    step₁₂₄ original (rightTwo s) = rightThree s := by
  have he : s 0 + (s 2 + s 5) = Q s := by dsimp [Q]; ring
  rcases h with ⟨hs, hr, hp, hq, hh⟩
  ext i
  fin_cases i <;>
    simp [step₁₂₄, onTriple, readTriple, original, rightTwo, rightThree, he] <;> field_simp

private theorem left_four (s : State K) (h : DenominatorChart s) :
    step₂₃₄ original (leftThree s) = endpoint s := by
  have hd := left_fourth_denominator s h.1 h.2.2.2.1
  rcases h with ⟨hs, hr, hp, hq, hh⟩
  ext i
  fin_cases i <;>
    simp [step₂₃₄, onTriple, readTriple, original, leftThree, endpoint, hd] <;> field_simp

private theorem right_four (s : State K) (h : DenominatorChart s) :
    step₁₂₃ original (rightThree s) = endpoint s := by
  have hd := right_fourth_denominator s h.2.1 h.2.2.2.1
  rcases h with ⟨hs, hr, hp, hq, hh⟩
  ext i
  fin_cases i <;>
    simp [step₁₂₃, onTriple, readTriple, original, rightThree, endpoint, hd] <;> field_simp

/-- The actual left supported path has the explicit endpoint on the polynomial chart. -/
theorem left_endpoint (s : State K) (h : DenominatorChart s) :
    leftPath original s = endpoint s := by
  rw [leftPath, left_one, left_two s h.1 h.2.2.1, left_three s h, left_four s h]

/-- The actual right supported path has the same explicit endpoint. -/
theorem right_endpoint (s : State K) (h : DenominatorChart s) :
    rightPath original s = endpoint s := by
  rw [rightPath, right_one, right_two s h.2.1 h.2.2.2.2, right_three s h, right_four s h]

/-- The ordinary Hirota tetrahedron equation on five explicit polynomial guards. -/
theorem tetrahedron_on_polynomial_chart (s : State K) (h : DenominatorChart s) :
    leftPath original s = rightPath original s :=
  (left_endpoint s h).trans (right_endpoint s h).symm

/-- All five polynomial guards, and all six initial units, follow from actual local charts. -/
theorem regularChart_of_pathsDomain (s : State K)
    (h : PathsDomain original OriginalChart s) : RegularChart s := by
  have hl0 := (h 0).1
  have hr0 := (h 0).2
  change OriginalChart (s 0, s 1, s 2) at hl0
  change OriginalChart (s 2, s 4, s 5) at hr0
  have hs : s 0 + s 2 ≠ 0 := hl0.2.2.2
  have hr : s 2 + s 5 ≠ 0 := hr0.2.2.2
  have hl1 := (h 1).1
  change OriginalChart (readTriple (step₁₂₃ original s) 0 3 4) at hl1
  rw [left_one] at hl1
  have hpdiv : P s / (s 0 + s 2) ≠ 0 := by
    simpa [readTriple, leftOne, left_second_denominator s hs] using hl1.2.2.2
  have hp : P s ≠ 0 := fun he ↦ hpdiv (by rw [he, zero_div])
  have hr1 := (h 1).2
  change OriginalChart (readTriple (step₂₃₄ original s) 1 3 5) at hr1
  rw [right_one] at hr1
  have hhdiv : H s / (s 2 + s 5) ≠ 0 := by
    simpa [readTriple, rightOne, right_second_denominator s hr] using hr1.2.2.2
  have hh : H s ≠ 0 := fun he ↦ hhdiv (by rw [he, zero_div])
  have hl2 := (h 2).1
  change OriginalChart
    (readTriple (step₁₂₄ original (step₁₂₃ original s)) 1 3 5) at hl2
  rw [left_one, left_two s hs hp] at hl2
  have hq : Q s ≠ 0 := by
    simpa [readTriple, leftTwo, Q] using hl2.2.2.2
  refine ⟨?_, hs, hr, hp, hq, hh⟩
  intro i
  fin_cases i
  · exact hl0.1
  · exact hl0.2.1
  · exact hl0.2.2.1
  · exact hl1.2.1
  · exact hr0.2.1
  · exact hr0.2.2.1

/-- The eleven explicit nonzero conditions suffice for every actual intermediate chart. -/
theorem pathsDomain_of_regularChart (s : State K) (h : RegularChart s) :
    PathsDomain original OriginalChart s := by
  obtain ⟨hu, hs, hr, hp, hq, hh⟩ := h
  have hd : DenominatorChart s := ⟨hs, hr, hp, hq, hh⟩
  have hdl2 := left_second_denominator s hs
  have hdr2 := right_second_denominator s hr
  have hdl4 := left_fourth_denominator s hs hq
  have hdr4 := right_fourth_denominator s hr hq
  have hql : s 0 + s 2 + s 5 = Q s := rfl
  have hqr : s 0 + (s 2 + s 5) = Q s := by dsimp [Q]; ring
  intro i
  simp only [leftInputs, rightInputs, left_one, right_one, left_two s hs hp,
    right_two s hr hh, left_three s hd, right_three s hd]
  fin_cases i <;>
    simp [OriginalChart, readTriple, leftOne, rightOne, leftTwo, rightTwo, leftThree, rightThree,
      hdl2, hdr2, hdl4, hdr4, hql, hqr, hu, hs, hr, hp, hq, hh]

/-- Exact characterization of all eight actual local nonzero charts. -/
theorem pathsDomain_iff_regularChart (s : State K) :
    PathsDomain original OriginalChart s ↔ RegularChart s :=
  ⟨regularChart_of_pathsDomain s, pathsDomain_of_regularChart s⟩

/-- The ordinary tetrahedron identity holds on the actual eight-call nonzero chart. -/
theorem tetrahedron (s : State K) (h : PathsDomain original OriginalChart s) :
    leftPath original s = rightPath original s :=
  tetrahedron_on_polynomial_chart s (regularChart_of_pathsDomain s h).2

/-- A nonzero rational control satisfies all eight actual local charts. -/
theorem rational_regular_control :
    PathsDomain original OriginalChart (![1, 1, 1, 1, 1, 1] : State ℚ) := by
  intro i
  fin_cases i <;>
    norm_num [PathsDomain, leftInputs, rightInputs, step₁₂₃, step₁₂₄, step₁₃₄,
      step₂₃₄, onTriple, readTriple, OriginalChart, original]

end IntegrableSystems.Simplex.TrackT.HirotaTetrahedron
