module

public import IntegrableSystems.Simplex.TrackT.FormalPolynomialCompletion

/-!
# A genuinely implicit formal completion control

The equation `y - x - y² = 0` at the origin, with `x = ε`, has a unique formal
solution with zero constant coefficient. This applies the exact formal completion
theorem to an equation nonlinear in the unknown coordinate, over every field.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.FormalPolynomialCompletionControls

open MvPolynomial Matrix TangentCompletionJacobian FormalPolynomialCompletion
open scoped Classical

variable {K : Type*} [Field K]

private def equation : Fin 1 → MvPolynomial (Fin 2) K :=
  fun _ ↦ X 1 - X 0 - X 1 ^ 2

private def rows : {i : Fin 2 // i ∉ firstInitial 1} ≃ Fin 1 :=
  (finSuccAboveEquiv (0 : Fin 2)).symm

private theorem pivot_det :
    (pivotBlock (jacobian (equation (K := K)) 0) (firstInitial 1) rows).det = 1 := by
  have hmat : pivotBlock (jacobian (equation (K := K)) 0) (firstInitial 1) rows = 1 := by
    ext i j
    have hi0 : (i : Fin 2) ≠ 0 := i.property
    have hj0 : (j : Fin 2) ≠ 0 := j.property
    have hi : (i : Fin 2) = 1 := by omega
    have hj : (j : Fin 2) = 1 := by omega
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    subst j
    norm_num [pivotBlock, jacobian, equation, hi, pderiv_pow, Matrix.one_apply,
      Pi.single_apply]
  rw [hmat, det_one]

/-- Exact formal completion of `y - x - y² = 0` with `x = ε`, at the origin. -/
theorem existsUnique_implicit_series :
    ∃! y : PowerSeries K, PowerSeries.constantCoeff y = 0 ∧ y = PowerSeries.X + y ^ 2 := by
  obtain ⟨s, hs, huniq⟩ := existsUnique_formalCompletion
    (equation (K := K)) (firstInitial 1) 0 (by intro j; simp [equation]) rows
    (pivot_det.trans_ne one_ne_zero) (fun _ ↦ PowerSeries.X)
    (by intro i; simp)
  have hs0 : s 0 = PowerSeries.X := hs.2.1 ⟨0, by simp [firstInitial]⟩
  have he : s 1 - PowerSeries.X - s 1 ^ 2 = 0 := by
    simpa [equation, hs0] using hs.2.2 0
  refine ⟨s 1, ⟨congrFun hs.1 1, ?_⟩, ?_⟩
  · linear_combination he
  · intro y hy
    have hsol : FormalCompletion (equation (K := K)) (firstInitial 1) 0
        (fun _ ↦ PowerSeries.X) ![PowerSeries.X, y] := by
      refine ⟨?_, ?_, ?_⟩
      · funext i
        fin_cases i <;> simp [hy.1]
      · intro i
        have hi : (i : Fin 2) = 0 := i.property
        simp [hi]
      · intro j
        simp only [equation, eval₂_sub, eval₂_X, eval₂_pow, Matrix.cons_val_one,
          Matrix.cons_val_zero, Matrix.cons_val_fin_one]
        linear_combination hy.2
    exact congrFun (huniq _ hsol) 1

/-- The unique formal solution of the implicit control equation with background zero. -/
def implicitSeries : PowerSeries K := existsUnique_implicit_series.choose

/-- The chosen series satisfies the actual equation and the required background. -/
theorem implicitSeries_spec :
    PowerSeries.constantCoeff (implicitSeries (K := K)) = 0 ∧
      implicitSeries (K := K) = PowerSeries.X + implicitSeries ^ 2 :=
  existsUnique_implicit_series.choose_spec.1

/-- The first four nonconstant coefficients are `1, 1, 2, 5`, interpreted in the field. -/
theorem implicitSeries_coefficients :
    PowerSeries.coeff 1 (implicitSeries (K := K)) = 1 ∧
      PowerSeries.coeff 2 (implicitSeries (K := K)) = 1 ∧
      PowerSeries.coeff 3 (implicitSeries (K := K)) = 2 ∧
      PowerSeries.coeff 4 (implicitSeries (K := K)) = 5 := by
  have h0 := (implicitSeries_spec (K := K)).1
  have he (n : ℕ) := congrArg (PowerSeries.coeff n) (implicitSeries_spec (K := K)).2
  have h1 : PowerSeries.coeff 1 (implicitSeries (K := K)) = 1 := by
    simpa [pow_two, map_add, PowerSeries.coeff_X, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_succ, h0] using he 1
  have h2 : PowerSeries.coeff 2 (implicitSeries (K := K)) = 1 := by
    simpa [pow_two, map_add, PowerSeries.coeff_X, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_succ, h0, h1] using he 2
  have h3 : PowerSeries.coeff 3 (implicitSeries (K := K)) = 2 := by
    have h := he 3
    norm_num [pow_two, map_add, PowerSeries.coeff_X, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_succ, h0, h1, h2] at h
    exact h
  have h4 : PowerSeries.coeff 4 (implicitSeries (K := K)) = 5 := by
    have h := he 4
    norm_num [pow_two, map_add, PowerSeries.coeff_X, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_succ, h0, h1, h2, h3] at h
    exact h
  exact ⟨h1, h2, h3, h4⟩

end IntegrableSystems.Simplex.TrackT.FormalPolynomialCompletionControls
