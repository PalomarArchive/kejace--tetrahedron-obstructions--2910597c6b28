module

public import IntegrableSystems.Simplex.PairMap
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Unique two-factor refactorization does not imply Yang–Baxter

Konstantinou-Rizos, arXiv:2504.21094v1, Counterexample 2.2, p. 3, prints a
rational map and a matrix family that do not satisfy the asserted refactorization.
`printedMap_not_refactorization` certifies this discrepancy over the rationals.

For the same matrix family we derive a different map directly from its entries.
On an explicit sufficient regular chart it is the unique two-factor refactorization.
An exact rational witness lies in the charts for both supported three-step paths,
but the paths disagree. This repairs the intended counterexample; it does not
identify the derived map with the formula printed in that paper.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.RefactorizationCounterexample

variable {K : Type*}

/-- The two-component state at one site. -/
abbrev Point (K : Type*) := K × K

/-- The matrix family printed in Counterexample 2.2. -/
def matrix [CommRing K] (a : K) (x : Point K) : Matrix (Fin 2) (Fin 2) K :=
  !![a + x.1 * x.2 + x.1, x.1; x.2, 1]

/-- Its determinant depends on the first state coordinate. -/
theorem det_matrix [CommRing K] (a : K) (x : Point K) :
    (matrix a x).det = a + x.1 := by
  simp [matrix, Matrix.det_fin_two]
  ring

/-- The map as printed, retained to make the source discrepancy checkable. -/
def printedMap [Field K] (a b : K) (t : Point K × Point K) : Point K × Point K :=
  let x := t.1
  let y := t.2
  let d := a + x.1 + (b + x.1) * (x.2 + y.1)
  let u₁ := ((a + x.1) * (b - a + y.1) +
    (x.2 + y.1) * ((b - a) * x.1 + (a + x.1) * y.1)) / d
  let u₂ := y.2 - (a - b) * (b + y.1) / d
  let v₁ := x.1 + (a - b) / (1 + x.2 + y.1)
  let v₂ := ((a + x.1) * (a - b + x.2) +
    (x.2 + y.1) * ((a - b) * (x.1 - y.1) + x.2 * (b + x.1))) / d
  ((u₁, u₂), (v₁, v₂))

/-- All printed denominators are nonzero at this witness, but refactorization fails. -/
theorem printedMap_not_refactorization :
    let t : Point ℚ × Point ℚ := ((1, 1), (1, 1))
    let out := printedMap 1 2 t
    (1 + t.1.1 + (2 + t.1.1) * (t.1.2 + t.2.1) ≠ 0) ∧
      (1 + t.1.2 + t.2.1 ≠ 0) ∧
      matrix 1 out.1 * matrix 2 out.2 ≠ matrix 2 t.2 * matrix 1 t.1 := by
  norm_num only
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro h
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 1 1) h
  norm_num [printedMap, matrix, Matrix.mul_apply, Fin.sum_univ_two] at he

section Field

variable [Field K]

/-- First coordinate of the first factor, obtained from the determinant and top right entry. -/
def first (a b : K) (C : Matrix (Fin 2) (Fin 2) K) : K :=
  (C.det - a * b - C 0 1) / (b - C 1 1)

/-- First coordinate of the second factor, obtained from the top right entry. -/
def third (a b : K) (C : Matrix (Fin 2) (Fin 2) K) : K :=
  (C 0 1 - first a b C * C 1 1) / (a + first a b C)

/-- Second coordinate of the first factor, obtained from the bottom right entry. -/
def second (a b : K) (C : Matrix (Fin 2) (Fin 2) K) : K :=
  (C 1 1 - 1) / third a b C

/-- Second coordinate of the second factor, obtained from the bottom left entry. -/
def fourth (a b : K) (C : Matrix (Fin 2) (Fin 2) K) : K :=
  (C 1 0 - b * second a b C - (C 1 1 - 1)) / C 1 1

/-- The two factors recovered from a target product, as a totalized rational formula. -/
def factors (a b : K) (C : Matrix (Fin 2) (Fin 2) K) : Point K × Point K :=
  ((first a b C, second a b C), (third a b C, fourth a b C))

/-- A sufficient chart on which the four successive divisions are legitimate. -/
def RegularTarget (a b : K) (C : Matrix (Fin 2) (Fin 2) K) : Prop :=
  b - C 1 1 ≠ 0 ∧ a + first a b C ≠ 0 ∧ third a b C ≠ 0 ∧ C 1 1 ≠ 0

/-- The defining scalar relations of the recovered factors. -/
theorem factors_relations (a b : K) (C : Matrix (Fin 2) (Fin 2) K)
    (h : RegularTarget a b C) :
    first a b C * (b - C 1 1) = C.det - a * b - C 0 1 ∧
      (a + first a b C) * third a b C = C 0 1 - first a b C * C 1 1 ∧
      second a b C * third a b C = C 1 1 - 1 ∧
      fourth a b C * C 1 1 = C 1 0 - b * second a b C - (C 1 1 - 1) := by
  rcases h with ⟨h₁, h₂, h₃, h₄⟩
  exact ⟨div_mul_cancel₀ _ h₁, mul_div_cancel₀ _ h₂,
    div_mul_cancel₀ _ h₃, div_mul_cancel₀ _ h₄⟩

/-- The target chart gives uniqueness among all pairs of factors, without an output restriction. -/
theorem factors_unique (a b : K) (C : Matrix (Fin 2) (Fin 2) K)
    (h : RegularTarget a b C) (u v : Point K) (he : matrix a u * matrix b v = C) :
    (u, v) = factors a b C := by
  rcases h with ⟨h₁, h₂, h₃, h₄⟩
  have h₁₁ : u.2 * v.1 + 1 = C 1 1 := by
    simpa [matrix, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 1 1) he
  have h₀₁ : (a + u.1) * v.1 + u.1 * C 1 1 = C 0 1 := by
    have ht := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 1) he
    simp [matrix, Matrix.mul_apply, Fin.sum_univ_two] at ht
    linear_combination ht - u.1 * h₁₁
  have h₁₀ : b * u.2 + C 1 1 * v.2 + (C 1 1 - 1) = C 1 0 := by
    have ht := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 1 0) he
    simp [matrix, Matrix.mul_apply, Fin.sum_univ_two] at ht
    linear_combination ht - (v.2 + 1) * h₁₁
  have hd : (a + u.1) * (b + v.1) = C.det := by
    simpa only [Matrix.det_mul, det_matrix] using congrArg Matrix.det he
  have hu₁ : u.1 = first a b C := by
    apply (eq_div_iff h₁).mpr
    linear_combination hd - h₀₁
  have hv₁ : v.1 = third a b C := by
    apply (eq_div_iff h₂).mpr
    rw [hu₁] at h₀₁
    linear_combination h₀₁
  have hu₂ : u.2 = second a b C := by
    apply (eq_div_iff h₃).mpr
    rw [hv₁] at h₁₁
    linear_combination h₁₁
  have hv₂ : v.2 = fourth a b C := by
    apply (eq_div_iff h₄).mpr
    rw [hu₂] at h₁₀
    linear_combination h₁₀
  exact Prod.ext (Prod.ext hu₁ hu₂) (Prod.ext hv₁ hv₂)

/-- The recovered factors multiply to their target throughout the stated chart. -/
theorem factors_product (a b : K) (C : Matrix (Fin 2) (Fin 2) K)
    (h : RegularTarget a b C) :
    matrix a (factors a b C).1 * matrix b (factors a b C).2 = C := by
  rcases factors_relations a b C h with ⟨h₁, h₂, h₃, h₄⟩
  let M := matrix a (factors a b C).1 * matrix b (factors a b C).2
  have h₁₁ : M 1 1 = C 1 1 := by
    simp [M, factors, matrix]
    linear_combination h₃
  have h₀₁ : M 0 1 = C 0 1 := by
    simp [M, factors, matrix]
    linear_combination h₂ + first a b C * h₃
  have h₁₀ : M 1 0 = C 1 0 := by
    simp [M, factors, matrix]
    linear_combination h₄ + (fourth a b C + 1) * h₃
  have hd : M.det = C.det := by
    simp only [M, Matrix.det_mul, det_matrix, factors]
    linear_combination h₁ + h₂
  have h₀₀ : M 0 0 = C 0 0 := by
    apply mul_right_cancel₀ h.2.2.2
    rw [Matrix.det_fin_two, h₁₁, h₀₁, h₁₀, Matrix.det_fin_two] at hd
    linear_combination hd
  change M = C
  ext i j
  fin_cases i <;> fin_cases j
  · exact h₀₀
  · exact h₀₁
  · exact h₁₀
  · exact h₁₁

/-- Refactor the reversed pair product for the printed matrix family. -/
def map (a b : K) (t : Point K × Point K) : Point K × Point K :=
  factors a b (matrix b t.2 * matrix a t.1)

/-- The input chart inherited from the four divisions in the target factorization. -/
def Regular (a b : K) (t : Point K × Point K) : Prop :=
  RegularTarget a b (matrix b t.2 * matrix a t.1)

/-- On the regular chart, the matrix equation is equivalent to the recovered pair map. -/
theorem refactorization_iff (a b : K) (t out : Point K × Point K)
    (h : Regular a b t) :
    matrix a out.1 * matrix b out.2 = matrix b t.2 * matrix a t.1 ↔
      out = map a b t := by
  constructor
  · exact factors_unique a b _ h out.1 out.2
  · rintro rfl
    exact factors_product a b _ h

/-- Every regular input admits exactly one pair solving the full matrix refactorization. -/
theorem unique_refactorization (a b : K) (t : Point K × Point K)
    (h : Regular a b t) :
    ∃! out : Point K × Point K,
      matrix a out.1 * matrix b out.2 = matrix b t.2 * matrix a t.1 :=
  ⟨map a b t, (refactorization_iff a b t _ h).mpr rfl,
    fun out hout ↦ (refactorization_iff a b t out h).mp hout⟩

/-- Two field components at each of three indexed sites. -/
abbrev State (K : Type*) := Fin 3 → Point K

/-- Apply the recovered map on a specified pair, with fixed site parameters. -/
def step (p : Fin 3 → K) (i j : Fin 3) : State K → State K :=
  onPair (map (p i) (p j)) i j

/-- First supported Yang–Baxter path, evaluating pairs 01, 02, then 12. -/
def leftPath (p : Fin 3 → K) (x : State K) : State K :=
  step p 1 2 (step p 0 2 (step p 0 1 x))

/-- Opposite supported Yang–Baxter path, evaluating pairs 12, 02, then 01. -/
def rightPath (p : Fin 3 → K) (x : State K) : State K :=
  step p 0 1 (step p 0 2 (step p 1 2 x))

/-- All three left-path calls lie in the sufficient uniqueness chart. -/
def LeftDefined (p : Fin 3 → K) (x : State K) : Prop :=
  Regular (p 0) (p 1) (readPair x 0 1) ∧
    Regular (p 0) (p 2) (readPair (step p 0 1 x) 0 2) ∧
    Regular (p 1) (p 2) (readPair (step p 0 2 (step p 0 1 x)) 1 2)

/-- All three right-path calls lie in the sufficient uniqueness chart. -/
def RightDefined (p : Fin 3 → K) (x : State K) : Prop :=
  Regular (p 1) (p 2) (readPair x 1 2) ∧
    Regular (p 0) (p 2) (readPair (step p 1 2 x) 0 2) ∧
    Regular (p 0) (p 1) (readPair (step p 0 2 (step p 1 2 x)) 0 1)

/-- The distinct rational parameters used in the counterexample. -/
def witnessParameters : Fin 3 → ℚ := ![3, 5, 7]

/-- Every initial site carries the same nonzero rational state. -/
def witness : State ℚ := fun _ ↦ (1, 1)

/-- First intermediate state on the left path. -/
theorem witness_left_first :
    step witnessParameters 0 1 witness = ![(1 / 3, 5 / 11), (11 / 5, 15 / 11), (1, 1)] := by
  funext i
  fin_cases i <;>
    norm_num [step, onPair, readPair, map, factors, first, second, third, fourth,
      witnessParameters, witness, matrix, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- Second intermediate state on the left path. -/
theorem witness_left_second :
    step witnessParameters 0 2 (step witnessParameters 0 1 witness) =
      ![(5 / 17, 7 / 23), (11 / 5, 15 / 11), (23 / 21, 280 / 253)] := by
  rw [witness_left_first]
  funext i
  fin_cases i <;>
    norm_num [step, onPair, readPair, map, factors, first, second, third, fourth,
      witnessParameters, matrix, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- First intermediate state on the right path. -/
theorem witness_right_first :
    step witnessParameters 1 2 witness = ![(1, 1), (3 / 5, 7 / 11), (11 / 7, 14 / 11)] := by
  funext i
  fin_cases i <;>
    norm_num [step, onPair, readPair, map, factors, first, second, third, fourth,
      witnessParameters, witness, matrix, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- Second intermediate state on the right path. -/
theorem witness_right_second :
    step witnessParameters 0 2 (step witnessParameters 1 2 witness) =
      ![(22 / 91, 826 / 2321), (3 / 5, 7 / 11), (211 / 59, 1671 / 1055)] := by
  rw [witness_right_first]
  funext i
  fin_cases i <;>
    norm_num [step, onPair, readPair, map, factors, first, second, third, fourth,
      witnessParameters, matrix, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- The left path is entirely inside the chart where refactorization is unique. -/
theorem witness_left_defined : LeftDefined witnessParameters witness := by
  unfold LeftDefined
  rw [witness_left_second, witness_left_first]
  norm_num [Regular, RegularTarget, first, third, readPair, witnessParameters,
    witness, matrix, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- The right path is also entirely inside the same uniqueness chart. -/
theorem witness_right_defined : RightDefined witnessParameters witness := by
  unfold RightDefined
  rw [witness_right_second, witness_right_first]
  norm_num [Regular, RegularTarget, first, third, readPair, witnessParameters,
    witness, matrix, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- Exact value of the first supported three-step path. -/
theorem witness_left_value :
    leftPath witnessParameters witness =
      ![(5 / 17, 7 / 23), (138 / 287, 88088 / 131491), (5717 / 1573, 9201 / 5717)] := by
  unfold leftPath
  rw [witness_left_second]
  funext i
  fin_cases i <;>
    norm_num [step, onPair, readPair, map, factors, first, second, third, fourth,
      witnessParameters, matrix, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- Exact value of the opposite supported three-step path. -/
theorem witness_right_value :
    rightPath witnessParameters witness =
      ![(36 / 125, 822 / 2785), (2785 / 5343, 85963 / 117527),
        (211 / 59, 1671 / 1055)] := by
  unfold rightPath
  rw [witness_right_second]
  funext i
  fin_cases i <;>
    norm_num [step, onPair, readPair, map, factors, first, second, third, fourth,
      witnessParameters, matrix, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- The two regular supported paths disagree already in the first coordinate at site zero. -/
theorem witness_not_yangBaxter :
    leftPath witnessParameters witness ≠ rightPath witnessParameters witness := by
  intro h
  have he := congrArg (fun x : State ℚ ↦ (x 0).1) h
  rw [witness_left_value, witness_right_value] at he
  norm_num at he

/-- A concrete refutation of Yang–Baxter on the common regular domain. -/
theorem not_yangBaxter_on_regular_domain :
    ¬ ∀ (p : Fin 3 → ℚ) (x : State ℚ),
      LeftDefined p x → RightDefined p x → leftPath p x = rightPath p x := by
  intro h
  exact witness_not_yangBaxter
    (h witnessParameters witness witness_left_defined witness_right_defined)

/-- The ordered three-factor product whose injectivity a factorization proof would require. -/
def tripleProduct (p : Fin 3 → K) (x : State K) : Matrix (Fin 2) (Fin 2) K :=
  matrix (p 0) (x 0) * matrix (p 1) (x 1) * matrix (p 2) (x 2)

/-- Despite their different states, the two witness outputs have the same three-factor product. -/
theorem witness_same_tripleProduct :
    tripleProduct witnessParameters (leftPath witnessParameters witness) =
      tripleProduct witnessParameters (rightPath witnessParameters witness) := by
  rw [witness_left_value, witness_right_value]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [tripleProduct, witnessParameters, matrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- Two-factor uniqueness does not provide the higher-product injectivity hypothesis. -/
theorem tripleProduct_not_injective : ¬ Function.Injective (tripleProduct witnessParameters) := by
  intro h
  exact witness_not_yangBaxter (h witness_same_tripleProduct)

end Field

end IntegrableSystems.Simplex.RefactorizationCounterexample
