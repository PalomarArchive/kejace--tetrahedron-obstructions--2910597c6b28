module

public import IntegrableSystems.Variational.Multiform.LogRatioObstruction

/-!
# Rational BKP solution curves and their logarithmic tangents

The eleven initial coordinates determine the five remaining vertices through the
explicit BKP completion. Every face equation and every derivative used below is
proved directly; no generic tangent-space dimension assumption is used.
-/

@[expose] public section

namespace IntegrableSystems.Variational.Multiform.BKPCompletionCurves

open OppositePairThreeForm QuadraticWaveObstruction LogRatioObstruction
open scoped Topology

variable {K : Type*} [Field K]

/-- The five quadratic numerators in the eleven-input BKP completion. -/
def numerator (z : Fin 11 → K) : Fin 5 → K :=
  ![z 1 * z 8 - z 2 * z 6 + z 3 * z 5,
    z 1 * z 9 - z 2 * z 7 + z 4 * z 5,
    z 1 * z 10 - z 3 * z 7 + z 4 * z 6,
    z 2 * z 10 - z 3 * z 9 + z 4 * z 8,
    z 5 * z 10 - z 6 * z 9 + z 7 * z 8]

/-- The actual rational sixteen-vertex completion, with the base pivot `z 0`. -/
def completion (z : Fin 11 → K) : CubeField K :=
  ![z 0, z 1, z 2, z 3, z 4, z 5, z 6, z 7, z 8, z 9, z 10,
    numerator z 0 / z 0, numerator z 1 / z 0, numerator z 2 / z 0,
    numerator z 3 / z 0, numerator z 4 / z 0]

/-- Every face of the rational completion satisfies the exact oriented BKP equation. -/
theorem completion_bkp (z : Fin 11 → K) (hz : z 0 ≠ 0) : BKP (completion z) := by
  constructor <;> intro i <;> fin_cases i
  all_goals dsimp [bkp, IntegrableSystems.CubeType.miwa, lower, upper, completion, numerator]
  all_goals field_simp
  all_goals ring

/-- The polarized derivative of each numerator. -/
def numeratorVariation (z η : Fin 11 → K) (i : Fin 5) : K :=
  numerator (z + η) i - numerator z i - numerator η i

/-- Exact quadratic expansion of every completion numerator along any affine input curve. -/
theorem numerator_variation (z η : Fin 11 → K) (t : K) (i : Fin 5) :
    numerator (z + t • η) i =
      numerator z i + t * numeratorVariation z η i + t ^ 2 * numerator η i := by
  fin_cases i
  all_goals dsimp [numerator, numeratorVariation]
  all_goals ring

/-- The actual derivative of the five completion numerators. -/
theorem hasDerivAt_numerator (z η : Fin 11 → ℝ) (i : Fin 5) :
    HasDerivAt (fun t : ℝ ↦ numerator (z + t • η) i) (numeratorVariation z η i) 0 := by
  have h := HasDerivAt.add
    (HasDerivAt.add (hasDerivAt_const (0 : ℝ) (numerator z i))
      (HasDerivAt.mul_const (hasDerivAt_id (0 : ℝ)) (numeratorVariation z η i)))
    (HasDerivAt.mul_const (hasDerivAt_pow 2 (0 : ℝ)) (numerator η i))
  simpa [numerator_variation] using! h

/-- The explicit derivative of the actual rational completion along an input direction. -/
def completionDerivative (z η : Fin 11 → K) : CubeField K :=
  ![η 0, η 1, η 2, η 3, η 4, η 5, η 6, η 7, η 8, η 9, η 10,
    (numeratorVariation z η 0 * z 0 - numerator z 0 * η 0) / (z 0) ^ 2,
    (numeratorVariation z η 1 * z 0 - numerator z 1 * η 0) / (z 0) ^ 2,
    (numeratorVariation z η 2 * z 0 - numerator z 2 * η 0) / (z 0) ^ 2,
    (numeratorVariation z η 3 * z 0 - numerator z 3 * η 0) / (z 0) ^ 2,
    (numeratorVariation z η 4 * z 0 - numerator z 4 * η 0) / (z 0) ^ 2]

/-- The completion derivative is an actual analytic derivative on the base-pivot chart. -/
theorem hasDerivAt_completion (z η : Fin 11 → ℝ) (hz : z 0 ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ completion (z + t • η)) (completionDerivative z η) 0 := by
  have hc (j : Fin 11) :
      HasDerivAt (fun t : ℝ ↦ (z + t • η) j) (η j) 0 := by
    simpa only [zero_add, one_mul] using!
      ((hasDerivAt_const (0 : ℝ) (z j)).add ((hasDerivAt_id (0 : ℝ)).mul_const (η j)))
  have hd (j : Fin 5) := (hasDerivAt_numerator z η j).div (hc 0) (by simpa using hz)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hc 0
  · exact hc 1
  · exact hc 2
  · exact hc 3
  · exact hc 4
  · exact hc 5
  · exact hc 6
  · exact hc 7
  · exact hc 8
  · exact hc 9
  · exact hc 10
  · simpa only [zero_smul, add_zero] using! hd 0
  · simpa only [zero_smul, add_zero] using! hd 1
  · simpa only [zero_smul, add_zero] using! hd 2
  · simpa only [zero_smul, add_zero] using! hd 3
  · simpa only [zero_smul, add_zero] using! hd 4

/-- The rational logarithmic tangent vector used in the exact finite rank certificate. -/
def logTangent (z η : Fin 11 → K) : CubeField K :=
  fun i ↦ completionDerivative z η i / completion z i

/-- Every certified logarithmic tangent is the actual derivative of a logarithmic solution curve. -/
theorem hasDerivAt_logCompletion (z η : Fin 11 → ℝ) (hz : z 0 ≠ 0)
    (hf : FullSupport (completion z)) :
    HasDerivAt (fun t : ℝ ↦ logField (completion (z + t • η))) (logTangent z η) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  have hc := (hasDerivAt_pi.mp (hasDerivAt_completion z η hz)) i
  have hlog := hc.log (by simpa using hf i)
  simpa only [logField, logTangent, Real.log_abs, zero_smul, add_zero] using! hlog

/-- Full support persists in a genuine neighborhood of every regular completion curve. -/
theorem eventually_fullSupport (z η : Fin 11 → ℝ) (hz : z 0 ≠ 0)
    (hf : FullSupport (completion z)) :
    ∀ᶠ t : ℝ in 𝓝 0, FullSupport (completion (z + t • η)) := by
  apply Filter.eventually_all.mpr
  intro i
  exact ((hasDerivAt_pi.mp (hasDerivAt_completion z η hz)) i).continuousAt.eventually_ne
    (by simpa using hf i)

/-- The curves used in the tangent certificate are actual full-support BKP solutions near zero. -/
theorem eventually_fullSupport_BKP (z η : Fin 11 → ℝ) (hz : z 0 ≠ 0)
    (hf : FullSupport (completion z)) :
    ∀ᶠ t : ℝ in 𝓝 0, FullSupport (completion (z + t • η)) ∧
      BKP (completion (z + t • η)) := by
  filter_upwards [eventually_fullSupport z η hz hf] with t ht
  exact ⟨ht, completion_bkp _ (ht 0)⟩

/-- A linear functional constant on all log-BKP fields annihilates every certified logarithmic tangent. -/
theorem linear_logTangent_eq_zero (L : CubeField ℝ →ₗ[ℝ] ℝ) (c : ℝ)
    (h : ∀ f, FullSupport f → BKP f → L (logField f) = c)
    (z η : Fin 11 → ℝ) (hz : z 0 ≠ 0) (hf : FullSupport (completion z)) :
    L (logTangent z η) = 0 := by
  have hd := (L.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt 0
    (hasDerivAt_logCompletion z η hz hf)
  have he : (fun t : ℝ ↦ L (logField (completion (z + t • η)))) =ᶠ[𝓝 0]
      (fun _ ↦ c) := by
    filter_upwards [eventually_fullSupport_BKP z η hz hf] with t ht
    exact h _ ht.1 ht.2
  have hc := (hasDerivAt_const (0 : ℝ) c).congr_of_eventuallyEq he
  exact hd.unique hc

end IntegrableSystems.Variational.Multiform.BKPCompletionCurves
