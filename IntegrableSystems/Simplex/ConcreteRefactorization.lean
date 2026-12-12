module

public import IntegrableSystems.Simplex.PlaneFactors
public import IntegrableSystems.Simplex.Tetrahedron

/-!
# Concrete six-factor uniqueness for the book's tetrahedron map

The `2 × 2` operator from Bobenko--Suris, Exercise 6.27, is embedded in the six
coordinate planes `(12,13,23,14,24,34)` of a four-dimensional vector space.
The canonical six-factor product determines its parameters on an explicit chart.
This supplies the previously independent uniqueness premise of the abstract
refactorization principle. It is a functional tetrahedron statement, not a scalar
four-dimensional cube equation.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.Tetrahedron.Concrete

variable {K : Type*} [Field K]

/-- Restriction to the first three coordinates recovers the previously defined book factors. -/
theorem first_triangle_factors (a b c : K) :
    (factor 0 a).submatrix Fin.castSucc Fin.castSucc = L₁₂ a ∧
      (factor 1 b).submatrix Fin.castSucc Fin.castSucc = L₁₃ b ∧
      (factor 2 c).submatrix Fin.castSucc Fin.castSucc = L₂₃ c := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j
  all_goals fin_cases i <;> fin_cases j <;> rfl

/-- The uniqueness chart for the canonical six-factor product. -/
def FactorChart (x : State K) : Prop := x 1 ≠ 0 ∧ x 3 ≠ 0 ∧ x 4 ≠ 0

/-- The three-factor front block left after removing the factors involving coordinate four. -/
def frontProduct (x : State K) : Matrix (Fin 4) (Fin 4) K :=
  factor 0 (x 0) * (factor 1 (x 1) * factor 2 (x 2))

/-- Three entries of the bottom row recover the last three plane parameters successively. -/
theorem canonical_bottom_entries (x : State K) :
    RefactorizationPrinciple.canonicalProduct factor x 3 0 = 1 + x 3 ∧
      RefactorizationPrinciple.canonicalProduct factor x 3 1 = x 3 * (1 + x 4) ∧
      RefactorizationPrinciple.canonicalProduct factor x 3 3 = x 3 * x 4 * x 5 := by
  simp [RefactorizationPrinciple.canonicalProduct, RefactorizationPrinciple.word,
    factor, planeFactor, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

/-- The remaining front block recovers its middle parameter and two products. -/
theorem front_entries (x : State K) :
    frontProduct x 2 0 = 1 + x 1 ∧ frontProduct x 0 0 = x 0 * x 1 ∧
      frontProduct x 2 2 = x 1 * x 2 := by
  simp [frontProduct, factor, planeFactor, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Group the last three factors without changing their actual order. -/
theorem canonical_front_tail (x : State K) :
    RefactorizationPrinciple.canonicalProduct factor x =
      ((frontProduct x * factor 3 (x 3)) * factor 4 (x 4)) * factor 5 (x 5) := by
  simp [RefactorizationPrinciple.canonicalProduct, RefactorizationPrinciple.word,
    frontProduct, mul_assoc]

/-- Cancellation is supplied by the actual involutive factor, without an inverse assumption. -/
theorem cancel_factor_right (i : Fin 6) (a : K) (M N : Matrix (Fin 4) (Fin 4) K)
    (h : M * factor i a = N * factor i a) : M = N := by
  have hh := congrArg (fun B ↦ B * factor i a) h
  simpa only [mul_assoc, factor_involutive, mul_one] using hh

/-- Six-factor uniqueness is derived from matrix entries. Only one factorization needs
to be in the chart; equality forces the other factorization to have the same parameters. -/
theorem parameters_eq_of_product_eq (x y : State K) (hx : FactorChart x)
    (h : RefactorizationPrinciple.canonicalProduct factor x =
      RefactorizationPrinciple.canonicalProduct factor y) : x = y := by
  have h₃₀ := congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M 3 0) h
  have h₃₁ := congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M 3 1) h
  have h₃₃ := congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M 3 3) h
  rw [(canonical_bottom_entries x).1, (canonical_bottom_entries y).1] at h₃₀
  rw [(canonical_bottom_entries x).2.1, (canonical_bottom_entries y).2.1] at h₃₁
  rw [(canonical_bottom_entries x).2.2, (canonical_bottom_entries y).2.2] at h₃₃
  have hd : x 3 = y 3 := add_left_cancel h₃₀
  rw [← hd] at h₃₁ h₃₃
  have he : x 4 = y 4 := add_left_cancel (mul_left_cancel₀ hx.2.1 h₃₁)
  rw [← he] at h₃₃
  have hf : x 5 = y 5 := mul_left_cancel₀ (mul_ne_zero hx.2.1 hx.2.2) h₃₃
  rw [canonical_front_tail, canonical_front_tail, ← hd, ← he, ← hf] at h
  have hfront := cancel_factor_right 3 (x 3) _ _
    (cancel_factor_right 4 (x 4) _ _ (cancel_factor_right 5 (x 5) _ _ h))
  have h₂₀ := congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M 2 0) hfront
  have h₀₀ := congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M 0 0) hfront
  have h₂₂ := congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M 2 2) hfront
  rw [(front_entries x).1, (front_entries y).1] at h₂₀
  rw [(front_entries x).2.1, (front_entries y).2.1] at h₀₀
  rw [(front_entries x).2.2, (front_entries y).2.2] at h₂₂
  have hb : x 1 = y 1 := add_left_cancel h₂₀
  rw [← hb] at h₀₀ h₂₂
  have ha : x 0 = y 0 := mul_right_cancel₀ hx.1 h₀₀
  have hc : x 2 = y 2 := mul_left_cancel₀ hx.1 h₂₂
  funext i
  fin_cases i <;> assumption

/-- The actual canonical matrix product is injective on the stated endpoint chart. -/
theorem canonical_injOn : Set.InjOn (RefactorizationPrinciple.canonicalProduct factor)
    {x : State K | FactorChart x} := by
  intro x hx y _ h
  exact parameters_eq_of_product_eq x y hx h

/-- The factorization chart contains the six unit parameters in every field. -/
theorem factorChart_one : FactorChart (fun _ : Fin 6 ↦ (1 : K)) := by
  simp [FactorChart]

/-- The abstract relation-domain tests are exactly the specified actual path denominators. -/
theorem pathsDomain_iff (x : State K) :
    RefactorizationPrinciple.PathsDomain map LocalDomain x ↔ PathsRegular x := by
  have hl (i : Fin 4) :
      denominator (RefactorizationPrinciple.leftInputs map x i).1
        (RefactorizationPrinciple.leftInputs map x i).2.1
        (RefactorizationPrinciple.leftInputs map x i).2.2 = leftDenominators x i := by
    fin_cases i <;> rfl
  have hr (i : Fin 4) :
      denominator (RefactorizationPrinciple.rightInputs map x i).1
        (RefactorizationPrinciple.rightInputs map x i).2.1
        (RefactorizationPrinciple.rightInputs map x i).2.2 = rightDenominators x i := by
    fin_cases i <;> rfl
  simp only [RefactorizationPrinciple.PathsDomain, LocalDomain, hl, hr, PathsRegular]

/-- The left endpoint's chart coordinates are products and ratios of actual step denominators. -/
theorem left_chart_coordinates (x : State K) :
    leftPath x 1 = leftDenominators x 0 * leftDenominators x 1 / leftDenominators x 2 ∧
      leftPath x 3 = leftDenominators x 2 ∧ leftPath x 4 = leftDenominators x 3 := by
  exact ⟨rfl, rfl, rfl⟩

/-- The right endpoint's chart coordinates use the actual denominators of the reverse path. -/
theorem right_chart_coordinates (x : State K) :
    rightPath x 1 = rightDenominators x 3 ∧ rightPath x 3 = rightDenominators x 2 ∧
      rightPath x 4 = rightDenominators x 1 * rightDenominators x 0 /
        rightDenominators x 2 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Actual path regularity places the left endpoint in the uniqueness chart. -/
theorem left_chart (x : State K) (h : PathsRegular x) : FactorChart (leftPath x) := by
  rw [FactorChart, (left_chart_coordinates x).1, (left_chart_coordinates x).2.1,
    (left_chart_coordinates x).2.2]
  exact ⟨div_ne_zero (mul_ne_zero (h 0).1 (h 1).1) (h 2).1, (h 2).1, (h 3).1⟩

/-- Actual path regularity also places the right endpoint in the uniqueness chart. -/
theorem right_chart (x : State K) (h : PathsRegular x) : FactorChart (rightPath x) := by
  rw [FactorChart, (right_chart_coordinates x).1, (right_chart_coordinates x).2.1,
    (right_chart_coordinates x).2.2]
  exact ⟨(h 3).2, (h 2).2, div_ne_zero (mul_ne_zero (h 1).2 (h 0).2) (h 2).2⟩

/-- The tetrahedron identity follows from the concrete matrix uniqueness theorem and
the abstract refactorization principle, on exactly the two actual paths' denominator domain.
No endpoint normal-form theorem or prior tetrahedron identity is used. -/
theorem tetrahedron_via_refactorization (x : State K) (h : PathsRegular x) :
    leftPath x = rightPath x := by
  exact RefactorizationPrinciple.tetrahedron_of_refactorization
    disjointCommute refactorizes {y | FactorChart y} canonical_injOn x
    ((pathsDomain_iff x).mpr h) (left_chart x h) (right_chart x h)

/-- Unit initial parameters witness the actual path domain and both endpoint charts. -/
theorem regular_path_witness :
    PathsRegular (fun _ : Fin 6 ↦ (1 : K)) ∧
      FactorChart (leftPath (fun _ : Fin 6 ↦ (1 : K))) ∧
      FactorChart (rightPath (fun _ : Fin 6 ↦ (1 : K))) := by
  have h := pathsRegular_of_regular (K := K) _ regular_one
  exact ⟨h, left_chart _ h, right_chart _ h⟩

/-- On the singular middle-factor stratum, the front block retains only the sum `a+c`.
This is an explicit obstruction to global six-factor uniqueness. -/
theorem canonical_singular_fiber (a c d e f : K) :
    RefactorizationPrinciple.canonicalProduct factor ![a, 0, c, d, e, f] =
      RefactorizationPrinciple.canonicalProduct factor ![a + c, 0, 0, d, e, f] := by
  have hf : frontProduct ![a, 0, c, d, e, f] =
      frontProduct ![a + c, 0, 0, d, e, f] := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [frontProduct, factor, planeFactor, Matrix.mul_apply, Fin.sum_univ_succ]
    all_goals ring
  rw [canonical_front_tail, canonical_front_tail, hf]
  rfl

/-- The canonical product is not globally injective, even though both tetrahedron endpoints
always lie in its proven uniqueness chart when the actual updates are regular. -/
theorem canonical_not_injective :
    ¬ Function.Injective (RefactorizationPrinciple.canonicalProduct (factor (K := K))) := by
  intro h
  have he := h (canonical_singular_fiber (0 : K) 1 1 1 1)
  have h₀ := congrFun he 0
  simp at h₀

end IntegrableSystems.Simplex.Tetrahedron.Concrete
