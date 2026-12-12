module

public import IntegrableSystems.Simplex.TrackT.TangentCompletionJacobian
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Actual second-order polynomial expansion without characteristic restrictions

The coefficient of order two in a polynomial evaluated at `b + ε v + ε² w`
is its actual Jacobian applied to `w`, plus the actual quadratic coefficient at
`b + ε v`. This is an identity of formal coefficients over any commutative ring;
it uses no division by two and retains the background and first-order equations.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.SecondOrderPolynomialExpansion

open MvPolynomial Matrix

variable {K : Type*} [CommRing K] {n m : ℕ}

/-- The actual series input with prescribed background and coefficients of orders one and two. -/
def seriesInput (b v w : Fin n → K) (i : Fin n) : PowerSeries K :=
  PowerSeries.C (b i) + PowerSeries.C (v i) * PowerSeries.X +
    PowerSeries.C (w i) * PowerSeries.X ^ 2

/-- The actual formal directional derivative at the background. -/
def differential (p : MvPolynomial (Fin n) K) (b v : Fin n → K) : K :=
  ∑ i, MvPolynomial.eval b (pderiv i p) * v i

/-- The actual quadratic coefficient of a face on the straight first-order input. -/
def quadraticCoefficient (p : MvPolynomial (Fin n) K) (b v : Fin n → K) : K :=
  PowerSeries.coeff 2 (eval₂ PowerSeries.C (seriesInput b v 0) p)

private theorem seriesInput_coeff_zero (b v w : Fin n → K) (i : Fin n) :
    PowerSeries.coeff 0 (seriesInput b v w i) = b i := by
  simp [seriesInput]

private theorem seriesInput_coeff_one (b v w : Fin n → K) (i : Fin n) :
    PowerSeries.coeff 1 (seriesInput b v w i) = v i := by
  simp [seriesInput, PowerSeries.coeff_mul_C, mul_comm]

private theorem seriesInput_coeff_two (b v w : Fin n → K) (i : Fin n) :
    PowerSeries.coeff 2 (seriesInput b v w i) = w i := by
  simp [seriesInput, PowerSeries.coeff_mul_C, mul_comm, PowerSeries.coeff_X]

private theorem coeff_two_mul (f g : PowerSeries K) :
    PowerSeries.coeff 2 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 2 g +
        PowerSeries.coeff 1 f * PowerSeries.coeff 1 g +
        PowerSeries.coeff 2 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ]
  simp
  ring

private theorem differential_add (p q : MvPolynomial (Fin n) K) (b v : Fin n → K) :
    differential (p + q) b v = differential p b v + differential q b v := by
  simp [differential, add_mul, Finset.sum_add_distrib]

private theorem differential_mul_X (p : MvPolynomial (Fin n) K) (b v : Fin n → K)
    (i : Fin n) : differential (p * X i) b v = differential p b v * b i + eval b p * v i := by
  simp only [differential, pderiv_mul, map_add, map_mul, eval_X,
    add_mul, Finset.sum_add_distrib]
  simp [pderiv_X, Pi.single_apply, Finset.mul_sum, mul_comm, mul_left_comm]

/-- Coefficient zero is the original polynomial equation at the actual background. -/
theorem coeff_zero_eval (p : MvPolynomial (Fin n) K) (b v w : Fin n → K) :
    PowerSeries.coeff 0 (eval₂ PowerSeries.C (seriesInput b v w) p) = eval b p := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, eval₂_comp_left,
    PowerSeries.constantCoeff_comp_C, eval₂_id]
  have hb : PowerSeries.constantCoeff ∘ seriesInput b v w = b := by
    funext i
    simpa only [Function.comp_apply, PowerSeries.coeff_zero_eq_constantCoeff] using
      seriesInput_coeff_zero b v w i
  rw [hb]

/-- Coefficient one is exactly the actual formal linearization, regardless of the
prescribed coefficient of order two. -/
theorem coeff_one_eval (p : MvPolynomial (Fin n) K) (b v w : Fin n → K) :
    PowerSeries.coeff 1 (eval₂ PowerSeries.C (seriesInput b v w) p) = differential p b v := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [differential]
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq, differential_add]
  | mul_X p i hp =>
    rw [eval₂_mul, eval₂_X, PowerSeries.coeff_one_mul, hp,
      seriesInput_coeff_one, ← PowerSeries.coeff_zero_eq_constantCoeff,
      coeff_zero_eval, seriesInput_coeff_zero,
      differential_mul_X]
    ring

/-- Exact characteristic-free second-order expansion with the true Jacobian coefficient
and the true quadratic source. No Hessian normalization or factorial is introduced. -/
theorem coeff_two_eval (p : MvPolynomial (Fin n) K) (b v w : Fin n → K) :
    PowerSeries.coeff 2 (eval₂ PowerSeries.C (seriesInput b v w) p) =
      differential p b w + quadraticCoefficient p b v := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [differential, quadraticCoefficient]
  | add p q hp hq =>
    simp only [eval₂_add, map_add, hp, hq, differential_add, quadraticCoefficient]
    ring
  | mul_X p i hp =>
    simp only [eval₂_mul, eval₂_X, coeff_two_mul, coeff_zero_eval, coeff_one_eval,
      seriesInput_coeff_zero, seriesInput_coeff_one, seriesInput_coeff_two, hp,
      differential_mul_X, quadraticCoefficient, Pi.zero_apply]
    ring

/-- Vanishing through order two of every original face polynomial on the actual series input. -/
def SecondOrderSolves (faces : Fin m → MvPolynomial (Fin n) K)
    (b v w : Fin n → K) : Prop :=
  ∀ j k, k ≤ 2 → PowerSeries.coeff k (eval₂ PowerSeries.C (seriesInput b v w) (faces j)) = 0

/-- The full order-two condition retains the original background, tangent and quadratic
equations. In particular a coefficient-two identity alone does not supply the lower orders. -/
theorem secondOrderSolves_iff (faces : Fin m → MvPolynomial (Fin n) K)
    (b v w : Fin n → K) :
    SecondOrderSolves faces b v w ↔
      (∀ j, eval b (faces j) = 0) ∧ (∀ j, differential (faces j) b v = 0) ∧
        ∀ j, differential (faces j) b w + quadraticCoefficient (faces j) b v = 0 := by
  constructor
  · intro h
    exact ⟨fun j ↦ (coeff_zero_eval _ _ _ _).symm.trans (h j 0 (by omega)),
      fun j ↦ (coeff_one_eval _ _ _ _).symm.trans (h j 1 (by omega)),
      fun j ↦ (coeff_two_eval _ _ _ _).symm.trans (h j 2 (by omega))⟩
  · rintro ⟨h0, h1, h2⟩ j k hk
    interval_cases k
    · rw [coeff_zero_eval, h0]
    · rw [coeff_one_eval, h1]
    · rw [coeff_two_eval, h2]

end IntegrableSystems.Simplex.TrackT.SecondOrderPolynomialExpansion
