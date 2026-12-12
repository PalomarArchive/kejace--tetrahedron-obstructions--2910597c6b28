module

public import IntegrableSystems.Simplex.TrackT.FormalPolynomialCompletion
public import IntegrableSystems.Simplex.TrackT.BKPScalarTangentCompletion

/-!
# Exact formal completion of all eight BKP faces

The eleven prescribed series retain the actual base, singleton and pair vertices.
The original base pivot is a unit precisely when its constant coefficient is nonzero.
The five literal rational reconstruction formulas solve all eight original faces;
no redundant face is discarded. Unique completion for every prescribed series is
characterized by the same sharp singleton-background condition as tangent completion.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.BKPFormalCompletion

open MvPolynomial FormalPolynomialCompletion BKPScalarTangentCompletion
open IntegrableSystems.Variational.Multiform
open OppositePairThreeForm BKPCompletionCurves
open DilogFacePolynomials (faceVertex)
open scoped Classical

variable {K : Type*} [Field K]

private def seriesNumerator (a : Fin 11 → PowerSeries K) : Fin 5 → PowerSeries K :=
  ![a 1 * a 8 - a 2 * a 6 + a 3 * a 5,
    a 1 * a 9 - a 2 * a 7 + a 4 * a 5,
    a 1 * a 10 - a 3 * a 7 + a 4 * a 6,
    a 2 * a 10 - a 3 * a 9 + a 4 * a 8,
    a 5 * a 10 - a 6 * a 9 + a 7 * a 8]

/-- The given eleven series, indexed by the original set of initial vertices. -/
def initialSeries (a : Fin 11 → PowerSeries K) (i : initial) : PowerSeries K :=
  a ⟨i.val.val, i.property⟩

/-- The actual rational BKP reconstruction, using the unit inverse of the original base. -/
def seriesCompletion (a : Fin 11 → PowerSeries K) : Fin 16 → PowerSeries K :=
  ![a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9, a 10,
    seriesNumerator a 0 * (a 0)⁻¹, seriesNumerator a 1 * (a 0)⁻¹,
    seriesNumerator a 2 * (a 0)⁻¹, seriesNumerator a 3 * (a 0)⁻¹,
    seriesNumerator a 4 * (a 0)⁻¹]

/-- Reconstruction preserves all eleven prescribed series exactly. -/
theorem seriesCompletion_initial (a : Fin 11 → PowerSeries K) (i : initial) :
    seriesCompletion a i = initialSeries a i := by
  have hh (k : Fin 11) : seriesCompletion a (k.castLE (by decide)) = a k := by
    fin_cases k <;> rfl
  exact hh ⟨i.val.val, i.property⟩

/-- The formal reconstruction has the original scalar rational completion as background. -/
theorem constantCoeff_seriesCompletion (a : Fin 11 → PowerSeries K) :
    PowerSeries.constantCoeff ∘ seriesCompletion a =
      completion (PowerSeries.constantCoeff ∘ a) := by
  funext i
  fin_cases i <;>
    simp [seriesCompletion, seriesNumerator, completion, numerator, div_eq_mul_inv]

/-- With the original base pivot a unit, all eight original nonlinear faces vanish exactly. -/
theorem seriesCompletion_faces (a : Fin 11 → PowerSeries K)
    (h0 : PowerSeries.constantCoeff (a 0) ≠ 0) (j : Fin 8) :
    eval₂ PowerSeries.C (seriesCompletion a) (faces j) = 0 := by
  have hu := PowerSeries.mul_inv_cancel (a 0) h0
  fin_cases j
  all_goals norm_num [faces, facePolynomial, faceVertex, seriesCompletion, seriesNumerator]
  · linear_combination (a 1 * a 8 - a 2 * a 6 + a 3 * a 5) * hu
  · linear_combination (a 1 * a 9 - a 2 * a 7 + a 4 * a 5) * hu
  · linear_combination (a 1 * a 10 - a 3 * a 7 + a 4 * a 6) * hu
  · linear_combination (a 2 * a 10 - a 3 * a 9 + a 4 * a 8) * hu
  all_goals ring

/-- Every prescribed series with nonzero base background has an exact nonlinear completion,
including the degenerate singleton stratum where uniqueness may fail. -/
theorem exists_formalCompletion (z : Fin 11 → K) (h0 : z 0 ≠ 0)
    (a : Fin 11 → PowerSeries K) (ha : PowerSeries.constantCoeff ∘ a = z) :
    ∃ x : Fin 16 → PowerSeries K,
      FormalCompletion faces initial (completion z) (initialSeries a) x := by
  refine ⟨seriesCompletion a, ?_, seriesCompletion_initial a, ?_⟩
  · rw [constantCoeff_seriesCompletion, ha]
  · exact seriesCompletion_faces a ((congrFun ha 0).trans_ne h0)

/-- On the sharp singleton-background chart, arbitrary higher prescribed coefficients
have one exact completion satisfying all eight original nonlinear BKP faces. -/
theorem existsUnique_formalCompletion (z : Fin 11 → K) (h0 : z 0 ≠ 0)
    (hs : z 1 ≠ 0 ∨ z 2 ≠ 0 ∨ z 3 ≠ 0 ∨ z 4 ≠ 0)
    (a : Fin 11 → PowerSeries K) (ha : PowerSeries.constantCoeff ∘ a = z) :
    ∃! x : Fin 16 → PowerSeries K,
      FormalCompletion faces initial (completion z) (initialSeries a) x := by
  obtain ⟨x, hx⟩ := exists_formalCompletion z h0 a ha
  obtain ⟨r, hB, _⟩ := (TangentCompletionCriterion.tangentCompletion_iff_exists_pivot
    faces initial (completion z)).mp ((tangentCompletion_iff z h0).mpr hs)
  refine ⟨x, hx, ?_⟩
  intro y hy
  funext i
  ext N
  exact completionThrough_unique N faces initial (completion z) r hB
    (initialSeries a) y x (formalCompletion_through N hy) (formalCompletion_through N hx)
    i N le_rfl

private theorem faces_top_update (x : Fin 16 → PowerSeries K) (t : PowerSeries K)
    (hs : x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0) (j : Fin 8) :
    eval₂ PowerSeries.C (Function.update x 15 (x 15 + t)) (faces j) =
      eval₂ PowerSeries.C x (faces j) := by
  fin_cases j <;>
    simp [faces, facePolynomial, faceVertex, Function.update,
      hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]

private theorem zero_series_completions (a : Fin 11 → PowerSeries K)
    (h0 : PowerSeries.constantCoeff (a 0) ≠ 0)
    (hs : a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 4 = 0) :
    ∃ x y : Fin 16 → PowerSeries K,
      FormalCompletion faces initial (completion (PowerSeries.constantCoeff ∘ a))
        (initialSeries a) x ∧
      FormalCompletion faces initial (completion (PowerSeries.constantCoeff ∘ a))
        (initialSeries a) y ∧ x ≠ y := by
  let z := PowerSeries.constantCoeff ∘ a
  let x := seriesCompletion a
  let y := Function.update x 15 (x 15 + PowerSeries.X)
  have ha : PowerSeries.constantCoeff ∘ a = z := rfl
  have hx : FormalCompletion faces initial (completion z) (initialSeries a) x := by
    refine ⟨?_, seriesCompletion_initial a, seriesCompletion_faces a ?_⟩
    · rw [constantCoeff_seriesCompletion, ha]
    · exact (congrFun ha 0).trans_ne h0
  have hy : FormalCompletion faces initial (completion z) (initialSeries a) y := by
    refine ⟨?_, ?_, ?_⟩
    · funext i
      by_cases hi : i = 15
      · subst i
        simpa [y] using congrFun hx.1 15
      · simpa [y, Function.update, hi] using congrFun hx.1 i
    · intro i
      have hi : (i : Fin 16) ≠ 15 := by
        have hp : i.val.val < 11 := i.property
        intro he
        have := congrArg Fin.val he
        omega
      simpa [y, Function.update, hi] using hx.2.1 i
    · intro j
      rw [faces_top_update x PowerSeries.X (by simp [x, seriesCompletion, hs.1,
        hs.2.1, hs.2.2.1, hs.2.2.2]) j]
      exact hx.2.2 j
  refine ⟨x, y, hx, hy, ?_⟩
  intro he
  have ht : x 15 = x 15 + PowerSeries.X := by simpa [y] using congrFun he 15
  exact PowerSeries.X_ne_zero (add_eq_left.mp ht.symm)

/-- When all singleton backgrounds vanish, constant initial series admit two distinct
actual formal completions with the same background; their top values differ by `ε`. -/
theorem degenerate_formal_completions (z : Fin 11 → K) (h0 : z 0 ≠ 0)
    (hs : z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0 ∧ z 4 = 0) :
    ∃ x y : Fin 16 → PowerSeries K,
      FormalCompletion faces initial (completion z) (initialSeries (PowerSeries.C ∘ z)) x ∧
      FormalCompletion faces initial (completion z) (initialSeries (PowerSeries.C ∘ z)) y ∧
      x ≠ y := by
  have h := zero_series_completions (PowerSeries.C ∘ z) (by simpa using h0)
    (by simp [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2])
  simpa [Function.comp_def] using h

/-- Sharp exact nonlinear counterpart of the original BKP tangent-completion criterion.
For every prescribed initial formal series with the stated background, all eight original
faces have a unique exact completion iff at least one singleton background is nonzero. -/
theorem formalCompletion_iff (z : Fin 11 → K) (h0 : z 0 ≠ 0) :
    (∀ a : Fin 11 → PowerSeries K, PowerSeries.constantCoeff ∘ a = z →
      ∃! x : Fin 16 → PowerSeries K,
        FormalCompletion faces initial (completion z) (initialSeries a) x) ↔
      z 1 ≠ 0 ∨ z 2 ≠ 0 ∨ z 3 ≠ 0 ∨ z 4 ≠ 0 := by
  constructor
  · intro h
    by_contra hs
    push Not at hs
    obtain ⟨x, y, hx, hy, hne⟩ := degenerate_formal_completions z h0 hs
    have hu := h (PowerSeries.C ∘ z) (by funext i; simp)
    exact hne (hu.unique hx hy)
  · intro hs a ha
    exact existsUnique_formalCompletion z h0 hs a ha

private theorem equal_of_nonzero_singleton (x y : Fin 16 → PowerSeries K)
    (h0 : y 0 ≠ 0) (hs : y 1 ≠ 0 ∨ y 2 ≠ 0 ∨ y 3 ≠ 0 ∨ y 4 ≠ 0)
    (hi : ∀ i : Fin 16, i.val < 11 → x i = y i)
    (hx : ∀ j, eval₂ PowerSeries.C x (faces j) = 0)
    (hy : ∀ j, eval₂ PowerSeries.C y (faces j) = 0) : x = y := by
  have he (j : Fin 8) := (hx j).trans (hy j).symm
  have h11 : x 11 = y 11 := by
    apply mul_left_cancel₀ h0
    simpa [faces, facePolynomial, faceVertex, hi] using he 0
  have h12 : x 12 = y 12 := by
    apply mul_left_cancel₀ h0
    simpa [faces, facePolynomial, faceVertex, hi] using he 1
  have h13 : x 13 = y 13 := by
    apply mul_left_cancel₀ h0
    simpa [faces, facePolynomial, faceVertex, hi] using he 2
  have h14 : x 14 = y 14 := by
    apply mul_left_cancel₀ h0
    simpa [faces, facePolynomial, faceVertex, hi] using he 3
  have h15 : x 15 = y 15 := by
    rcases hs with hs | hs | hs | hs
    · apply mul_left_cancel₀ hs
      simpa [faces, facePolynomial, faceVertex, hi, h11, h12, h13, h14] using he 7
    · apply mul_left_cancel₀ hs
      simpa [faces, facePolynomial, faceVertex, hi, h11, h12, h13, h14] using he 6
    · apply mul_left_cancel₀ hs
      simpa [faces, facePolynomial, faceVertex, hi, h11, h12, h13, h14] using he 5
    · apply mul_left_cancel₀ hs
      simpa [faces, facePolynomial, faceVertex, hi, h11, h12, h13, h14] using he 4
  funext i
  fin_cases i <;> first
  | exact hi _ (by decide)
  | exact h11
  | exact h12
  | exact h13
  | exact h14
  | exact h15

/-- For fixed input series, the sharp condition is a nonzero singleton series, not a
nonzero constant singleton. Cancellation occurs in the power-series integral domain. -/
theorem fixed_series_completion_iff (a : Fin 11 → PowerSeries K)
    (h0 : PowerSeries.constantCoeff (a 0) ≠ 0) :
    (∃! x : Fin 16 → PowerSeries K,
      FormalCompletion faces initial (completion (PowerSeries.constantCoeff ∘ a))
        (initialSeries a) x) ↔ a 1 ≠ 0 ∨ a 2 ≠ 0 ∨ a 3 ≠ 0 ∨ a 4 ≠ 0 := by
  constructor
  · intro h
    by_contra hs
    push Not at hs
    obtain ⟨x, y, hx, hy, hne⟩ := zero_series_completions a h0 hs
    exact hne (h.unique hx hy)
  · intro hs
    have hx : FormalCompletion faces initial (completion (PowerSeries.constantCoeff ∘ a))
        (initialSeries a) (seriesCompletion a) :=
      ⟨constantCoeff_seriesCompletion a, seriesCompletion_initial a, seriesCompletion_faces a h0⟩
    refine ⟨seriesCompletion a, hx, ?_⟩
    intro y hy
    apply equal_of_nonzero_singleton y (seriesCompletion a)
    · change a 0 ≠ 0
      exact fun he ↦ h0 (by rw [he, map_zero])
    · simpa [seriesCompletion] using hs
    · intro i hi
      exact (hy.2.1 ⟨i, hi⟩).trans (hx.2.1 ⟨i, hi⟩).symm
    · exact hy.2.2
    · exact hx.2.2

/-- A singleton equal to `ε` restores unique formal completion at a background where
all singleton constants vanish and the original tangent-completion obligation fails. -/
theorem singular_background_deformation_control :
    let a : Fin 11 → PowerSeries K := ![1, PowerSeries.X, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    (∃! x : Fin 16 → PowerSeries K,
      FormalCompletion faces initial (completion (PowerSeries.constantCoeff ∘ a))
        (initialSeries a) x) ∧
      ¬ DualNumberConsistency.PotentialTangentCompletionObligation faces initial
        (completion (PowerSeries.constantCoeff ∘ a)) := by
  dsimp only
  constructor
  · apply (fixed_series_completion_iff _ (by simp)).mpr
    exact Or.inl PowerSeries.X_ne_zero
  · apply not_tangentCompletion_of_singletons_zero
    simp [completion]

end IntegrableSystems.Simplex.TrackT.BKPFormalCompletion
