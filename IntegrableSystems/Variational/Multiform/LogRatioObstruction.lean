module

public import IntegrableSystems.Variational.Multiform.AffineQuadraticObstruction
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The real monomial-log-ratio density obstruction

On the nonzero chart, finite real linear combinations of logarithms of monomial
ratios are linear forms in the coordinate logarithms. Their unrestricted first
variation at even one full-support background determines every action coefficient.
The result excludes only this log-linear class, not products of logarithms.
-/

@[expose] public section

namespace IntegrableSystems.Variational.Multiform.LogRatioObstruction

open OppositePairThreeForm QuadraticWaveObstruction AffineQuadraticObstruction
open scoped BigOperators

/-- Coordinate logarithms, with the real absolute-value convention made explicit. -/
noncomputable def logField {ι : Type*} (f : ι → ℝ) : ι → ℝ :=
  fun i ↦ Real.log |f i|

/-- A general linear combination of logarithms of monomial ratios on the full cube. -/
noncomputable def logAction (L : CubeField ℝ →ₗ[ℝ] ℝ) (f : CubeField ℝ) : ℝ :=
  L (logField f)

/-- Its first variation on the nonzero chart. -/
noncomputable def logVariation (L : CubeField ℝ →ₗ[ℝ] ℝ) (f η : CubeField ℝ) : ℝ :=
  L (fun i ↦ η i / f i)

/-- Stationarity at all full-support BKP backgrounds, with independent vertex variations. -/
def StationaryLog (L : CubeField ℝ →ₗ[ℝ] ℝ) : Prop :=
  ∀ f, FullSupport f → BKP f → ∀ η, logVariation L f η = 0

/-- The derivative of each real `log |fᵢ+tηᵢ|` is `ηᵢ/fᵢ` on the explicit nonzero chart. -/
theorem hasDerivAt_logField (f η : CubeField ℝ) (hf : FullSupport f) :
    HasDerivAt (fun t : ℝ ↦ logField (f + t • η)) (fun i ↦ η i / f i) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  have ha : HasDerivAt (fun t : ℝ ↦ f i + t * η i) (η i) 0 := by
    simpa only [zero_add, one_mul] using!
      ((hasDerivAt_const (0 : ℝ) (f i)).add ((hasDerivAt_id (0 : ℝ)).mul_const (η i)))
  have h := ha.log (by simpa using hf i)
  simpa [logField, Real.log_abs, div_eq_mul_inv, mul_comm] using! h

/-- The action's stated corner formula is its actual derivative. -/
theorem hasDerivAt_logAction (L : CubeField ℝ →ₗ[ℝ] ℝ) (f η : CubeField ℝ)
    (hf : FullSupport f) :
    HasDerivAt (fun t : ℝ ↦ logAction L (f + t • η)) (logVariation L f η) 0 := by
  exact (L.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt 0 (hasDerivAt_logField f η hf)

/-- At any full-support background, the logarithmic tangent coordinates range over all vectors. -/
theorem logVariation_surjective (f : CubeField ℝ) (hf : FullSupport f) :
    Function.Surjective (fun η : CubeField ℝ ↦ fun i ↦ η i / f i) := by
  intro v
  refine ⟨fun i ↦ v i * f i, ?_⟩
  funext i
  exact mul_div_cancel_right₀ (v i) (hf i)

/-- Stationarity at even one full-support background forces the log-linear action coefficient to vanish. -/
theorem linear_eq_zero_of_corner (L : CubeField ℝ →ₗ[ℝ] ℝ) (f : CubeField ℝ)
    (hf : FullSupport f) (h : ∀ η, logVariation L f η = 0) : L = 0 := by
  apply LinearMap.ext
  intro v
  obtain ⟨η, rfl⟩ := logVariation_surjective f hf v
  exact h η

/-- Exact real log-linear classification on the BKP chart. -/
theorem stationaryLog_iff (L : CubeField ℝ →ₗ[ℝ] ℝ) : StationaryLog L ↔ L = 0 := by
  constructor
  · intro h
    exact linear_eq_zero_of_corner L (planeWave (fun _ ↦ 1))
      (planeWave_fullSupport _ (fun _ ↦ one_ne_zero))
      (h _ (planeWave_fullSupport _ (fun _ ↦ one_ne_zero)) (planeWave_bkp _))
  · rintro rfl
    simp [StationaryLog, logVariation]

/-- A stationary log-linear action vanishes on every field under the total real-log convention. -/
theorem logAction_eq_zero_of_stationary (L : CubeField ℝ →ₗ[ℝ] ℝ)
    (h : StationaryLog L) (f : CubeField ℝ) : logAction L f = 0 := by
  simp [logAction, (stationaryLog_iff L).1 h]

/-- Coordinate logarithms commute with restriction to every lower face. -/
theorem logField_lower (f : CubeField ℝ) (i : Fin 4) :
    logField (lower f i) = lower (logField f) i := by
  funext j
  fin_cases i <;> fin_cases j <;> rfl

/-- Coordinate logarithms commute with restriction to every upper face. -/
theorem logField_upper (f : CubeField ℝ) (i : Fin 4) :
    logField (upper f i) = upper (logField f) i := by
  funext j
  fin_cases i <;> fin_cases j <;> rfl

/-- Four independent real log-linear densities and their actual eight-face coboundary. -/
noncomputable def logCubeAction (L : Fin 4 → ((Fin 8 → ℝ) →ₗ[ℝ] ℝ))
    (f : CubeField ℝ) : ℝ :=
  (L 0 (logField (upper f 0)) - L 0 (logField (lower f 0))) -
  (L 1 (logField (upper f 1)) - L 1 (logField (lower f 1))) +
  (L 2 (logField (upper f 2)) - L 2 (logField (lower f 2))) -
  (L 3 (logField (upper f 3)) - L 3 (logField (lower f 3)))

/-- The log-density coboundary has exactly the linear pullback coefficient. -/
theorem logCubeAction_eq (L : Fin 4 → ((Fin 8 → ℝ) →ₗ[ℝ] ℝ)) (f : CubeField ℝ) :
    logCubeAction L f = logAction (linearCoboundary L) f := by
  simp only [logCubeAction, logField_lower, logField_upper]
  rfl

/-- Exact density-class criterion: stationarity holds precisely when the linear coboundary vanishes. -/
theorem log_cube_stationary_iff (L : Fin 4 → ((Fin 8 → ℝ) →ₗ[ℝ] ℝ)) :
    StationaryLog (linearCoboundary L) ↔ linearCoboundary L = 0 :=
  stationaryLog_iff _

/-- Every stationary density in this class has identically zero action, not necessarily zero density. -/
theorem logCubeAction_eq_zero_of_stationary (L : Fin 4 → ((Fin 8 → ℝ) →ₗ[ℝ] ℝ))
    (h : StationaryLog (linearCoboundary L)) (f : CubeField ℝ) : logCubeAction L f = 0 := by
  rw [logCubeAction_eq]
  exact logAction_eq_zero_of_stationary _ h f

/-- The stated logarithmic density corner is the actual derivative of the eight-face action. -/
theorem hasDerivAt_logCubeAction (L : Fin 4 → ((Fin 8 → ℝ) →ₗ[ℝ] ℝ))
    (f η : CubeField ℝ) (hf : FullSupport f) :
    HasDerivAt (fun t : ℝ ↦ logCubeAction L (f + t • η))
      (logVariation (linearCoboundary L) f η) 0 := by
  simpa only [logCubeAction_eq] using hasDerivAt_logAction (linearCoboundary L) f η hf

/-- The coefficient linear form for the logarithm of a ratio of two integer monomials. -/
noncomputable def monomialRatioLinear (m n : Fin 8 → ℤ) : (Fin 8 → ℝ) →ₗ[ℝ] ℝ where
  toFun u := ∑ i, ((m i : ℝ) - (n i : ℝ)) * u i
  map_add' u v := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' t u := by simp [Finset.mul_sum, mul_left_comm]

/-- The actual monomial-ratio logarithm belongs to the named log-linear class on the nonzero chart. -/
theorem log_monomial_ratio_eq (m n : Fin 8 → ℤ) (q : Fin 8 → ℝ)
    (hq : ∀ i, q i ≠ 0) :
    Real.log |(∏ i, q i ^ m i) / (∏ i, q i ^ n i)| =
      monomialRatioLinear m n (logField q) := by
  change Real.log |(∏ i, q i ^ m i) / (∏ i, q i ^ n i)| =
    ∑ i, ((m i : ℝ) - (n i : ℝ)) * Real.log |q i|
  rw [Real.log_abs, Real.log_div
    (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ zpow_ne_zero _ (hq i)))
    (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ zpow_ne_zero _ (hq i)))]
  rw [Real.log_prod (fun i _ ↦ zpow_ne_zero (m i) (hq i)),
    Real.log_prod (fun i _ ↦ zpow_ne_zero (n i) (hq i))]
  simp only [Real.log_zpow, ← Finset.sum_sub_distrib, sub_mul, Real.log_abs]

/-- Every finite real linear combination of actual monomial-ratio logarithms has the certified form. -/
theorem log_monomial_ratio_sum_eq {κ : Type*} [Fintype κ]
    (w : κ → ℝ) (m n : κ → Fin 8 → ℤ) (q : Fin 8 → ℝ) (hq : ∀ i, q i ≠ 0) :
    (∑ a, w a * Real.log |(∏ i, q i ^ m a i) / (∏ i, q i ^ n a i)|) =
      (∑ a, w a • monomialRatioLinear (m a) (n a)) (logField q) := by
  simp only [log_monomial_ratio_eq _ _ _ hq, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]

end IntegrableSystems.Variational.Multiform.LogRatioObstruction
