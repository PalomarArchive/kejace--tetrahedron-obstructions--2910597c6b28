module

public import IntegrableSystems.Simplex.TrackT.LocalTetrahedronSelectedAB
public import Mathlib.Basic.Complex.Basic

/-!
# C2 embedding boundaries and the printed electric scalar-block obstruction

Primary source: Konstantinou-Rizos, arXiv:2303.13333, §§3.1, 4.1, 4.2 and 5,
equations (10), (11), (15), (16), (19), (23), (24). The first five pair families
lie outside the displayed selected-A denominator chart of arXiv:2403.17070,
Proposition 4.3. This is a chart exclusion, not an exclusion of their raw local
correspondences. The electric counterexample targets the scalar-q matrix printed
on page 9; it does not refute the pair maps' independent four-simplex property.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.C2EmbeddingObstructions

open LocalTetrahedron3x3 LocalTetrahedron3x3.Selected

variable {K : Type*} [Field K]

/-- The pair parameter used in the seven source maps. -/
abbrev Pair (K : Type*) := K × K

/-- The matrix preceding (9), used by the two Sergeev-type maps (10) and (11). -/
def sergeevEmbedding (k : K) (x : Pair K) : Fin 5 → K :=
  ![1, x.1 / x.2, k / x.1, 0, x.2]

/-- The matrix in §4.1, used by the two Hirota-type maps (15) and (16). -/
def hirotaEmbedding (x : Pair K) : Fin 5 → K := ![x.1 / x.2, 1, 1, 0, x.2]

/-- The matrix in §4.2, used by the noninvolutive Hirota-type map (19). -/
def hirotaNoninvolutiveEmbedding (x : Pair K) : Fin 5 → K :=
  ![x.1, 1, 1 / x.2, 0, x.2]

/-- The five source tags, in the order `(10),(11),(15),(16),(19)`. -/
def firstFiveEmbedding (tag : Fin 5) (k : K) (x : Pair K) : Fin 5 → K :=
  ![sergeevEmbedding k, sergeevEmbedding k, hirotaEmbedding, hirotaEmbedding,
    hirotaNoninvolutiveEmbedding] tag x

/-- Every one of the five source embeddings makes the selected-A denominator zero. -/
theorem firstFive_denominator_zero (tag : Fin 5) (k : K) (x y z : Pair K) :
    abDenom (firstFiveEmbedding tag k x) (firstFiveEmbedding tag k y)
      (firstFiveEmbedding tag k z) = 0 := by
  fin_cases tag <;>
    simp [firstFiveEmbedding, sergeevEmbedding, hirotaEmbedding,
      hirotaNoninvolutiveEmbedding, abDenom]

/-- These five pair families never belong to Proposition 4.3's displayed formula chart. -/
theorem firstFive_not_regular (tag : Fin 5) (k : K) (x y z : Pair K) :
    ¬ ABRegular (firstFiveEmbedding tag k x) (firstFiveEmbedding tag k y)
      (firstFiveEmbedding tag k z) := by
  intro h
  exact h.2.2.1 (firstFive_denominator_zero tag k x y z)

/-- The excluded families have a common point with invertible blocks and nonzero scalar. -/
theorem firstFive_invertible_control (tag : Fin 5) :
    abDet (firstFiveEmbedding tag (1 : K) (1, 1)) ≠ 0 ∧
      firstFiveEmbedding tag (1 : K) (1, 1) 4 ≠ 0 := by
  fin_cases tag <;>
    norm_num [firstFiveEmbedding, sergeevEmbedding, hirotaEmbedding,
      hirotaNoninvolutiveEmbedding, abDet]

/-- The common denominator of the literal electric maps (23) and (24). -/
def electricDenom (x y z : Pair K) : K :=
  x.1 * x.2 + z.1 * z.2 + x.1 * x.2 * y.1 * y.2 * z.1 * z.2

/-- The literal electric map (23a)--(23h). -/
def electric23 (q : Quadruple (Pair K)) : Quadruple (Pair K) :=
  let x := q.1
  let y := q.2.1
  let z := q.2.2.1
  let t := q.2.2.2
  let d := electricDenom x y z
  ((y.1, x.1 * x.2 * y.2 / d), (x.1, d / x.1),
    (t.1, y.1 * y.2 * z.1 * z.2 / (t.1 * d)), (z.1, t.1 * t.2 / z.1))

/-- The literal electric map (24a)--(24h). -/
def electric24 (q : Quadruple (Pair K)) : Quadruple (Pair K) :=
  let x := q.1
  let y := q.2.1
  let z := q.2.2.1
  let t := q.2.2.2
  let d := electricDenom x y z
  ((x.1 * y.1, x.2 * y.2 / d), (1, d),
    (t.1, y.1 * y.2 * z.1 * z.2 / (t.1 * d)), (z.1, t.1 * t.2 / z.1))

/-- Both coordinates of every input pair are nonzero. -/
def PairTorus (q : Quadruple (Pair K)) : Prop :=
  q.1.1 ≠ 0 ∧ q.1.2 ≠ 0 ∧ q.2.1.1 ≠ 0 ∧ q.2.1.2 ≠ 0 ∧
    q.2.2.1.1 ≠ 0 ∧ q.2.2.1.2 ≠ 0 ∧ q.2.2.2.1 ≠ 0 ∧ q.2.2.2.2 ≠ 0

/-- A sufficient common input chart for both literal electric maps. -/
def ElectricRegular (q : Quadruple (Pair K)) : Prop :=
  PairTorus q ∧ electricDenom q.1 q.2.1 q.2.2.1 ≠ 0

/-- The rational all-ones input, viewed in any field. -/
def electricOnes : Quadruple (Pair K) := ((1, 1), (1, 1), (1, 1), (1, 1))

/-- The common rational output of (23) and (24) at the all-ones input. -/
def electricOnesOutput : Quadruple (Pair K) :=
  ((1, 1 / 3), (1, 3), (1, 1 / 3), (1, 1))

/-- The page-9 printed generator has scalar block q, unlike the page-7 matrix. -/
def electricPrintedEmbedding (j : K) (x : Pair K) : Fin 5 → K :=
  ![x.1 * x.2, 1 + j * x.1 * x.2, 1 - j * x.1 * x.2, x.1 * x.2, x.2]

/-- The actual local matrix relation for the printed scalar-q electric embedding. -/
def ElectricPrintedLocal (j : K) (q o : Quadruple (Pair K)) : Prop :=
  LocalEquation shapeA
    (electricPrintedEmbedding j q.1) (electricPrintedEmbedding j q.2.1)
    (electricPrintedEmbedding j q.2.2.1) (electricPrintedEmbedding j q.2.2.2)
    (electricPrintedEmbedding j o.1) (electricPrintedEmbedding j o.2.1)
    (electricPrintedEmbedding j o.2.2.1) (electricPrintedEmbedding j o.2.2.2)

variable [CharZero K]

/-- The all-ones input is in the common denominator and nonzero-pair chart. -/
theorem electric_regular_control : ElectricRegular (electricOnes (K := K)) := by
  norm_num [ElectricRegular, PairTorus, electricOnes, electricDenom]

/-- The common output also has all eight pair coordinates nonzero. -/
theorem electric_output_torus : PairTorus (electricOnesOutput (K := K)) := by
  norm_num [PairTorus, electricOnesOutput]

/-- Exact evaluation of the literal map (23) at the rational input. -/
theorem electric23_ones : electric23 (electricOnes (K := K)) = electricOnesOutput := by
  norm_num [electric23, electricOnes, electricOnesOutput, electricDenom]

/-- Exact evaluation of the literal map (24) at the same rational input. -/
theorem electric24_ones : electric24 (electricOnes (K := K)) = electricOnesOutput := by
  norm_num [electric24, electricOnes, electricOnesOutput, electricDenom]

/-- The printed scalar-q matrix fails the local equation at the common rational output.
The obstruction is independent of `j`, so it applies in particular when `j² = -1`. -/
theorem electricPrinted_output_obstruction (j : K) :
    ¬ ElectricPrintedLocal j electricOnes electricOnesOutput := by
  intro h
  have hc := (localEquation_shapeA_iff _ _ _ _ _ _ _ _).1 h
  have he := hc.2.2.2.2.2.2.1
  norm_num [electricPrintedEmbedding, electricOnes, electricOnesOutput] at he

/-- The literal electric map (23) does not refactorize the page-9 printed matrix. -/
theorem electric23_printed_not_local (j : K) :
    ¬ ElectricPrintedLocal j electricOnes (electric23 electricOnes) := by
  rw [electric23_ones]
  exact electricPrinted_output_obstruction j

/-- The literal electric map (24) has the same printed-matrix obstruction. -/
theorem electric24_printed_not_local (j : K) :
    ¬ ElectricPrintedLocal j electricOnes (electric24 electricOnes) := by
  rw [electric24_ones]
  exact electricPrinted_output_obstruction j

/-- A concrete source instance with `j = I`, regular rational pair data and nonzero outputs. -/
theorem electricPrinted_complex_counterexample :
    Complex.I ^ 2 = (-1 : ℂ) ∧ ElectricRegular (electricOnes (K := ℂ)) ∧
      PairTorus (electricOnesOutput (K := ℂ)) ∧
      ¬ ElectricPrintedLocal Complex.I electricOnes (electric23 electricOnes) ∧
      ¬ ElectricPrintedLocal Complex.I electricOnes (electric24 electricOnes) := by
  exact ⟨Complex.I_sq, electric_regular_control, electric_output_torus,
    electric23_printed_not_local _, electric24_printed_not_local _⟩

end IntegrableSystems.Simplex.TrackT.C2EmbeddingObstructions
