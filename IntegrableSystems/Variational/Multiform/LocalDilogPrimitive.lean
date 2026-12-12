module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

/-!
# Anchored real dilogarithm primitives on explicit safe segments

The source real dilogarithm integrand is used directly. Every derivative theorem
states the segment exclusions needed to avoid zero and the logarithmic divisor.
No global continuation or multiform closure is asserted.
-/

@[expose] public section

namespace IntegrableSystems.Variational.Multiform.LocalDilogPrimitive

open MeasureTheory Set
open scoped Topology

/-- The real absolute-value dilogarithm integrand away from its two chart boundaries. -/
noncomputable def integrand (x : ℝ) : ℝ := -Real.log |1 - x| / x

/-- The entire anchor-to-endpoint segment avoids the two displayed singular divisors. -/
def SafeSegment (a z : ℝ) : Prop := ∀ x ∈ Set.uIcc a z, x ≠ 0 ∧ x ≠ 1

/-- A genuine anchored interval-integral primitive; branch constants are kept explicit. -/
noncomputable def primitive (a z : ℝ) : ℝ := ∫ x in a..z, integrand x

/-- The integrand is continuous at every point of the stated local chart. -/
theorem continuousAt_integrand (z : ℝ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    ContinuousAt integrand z := by
  exact (((continuousAt_const.sub continuousAt_id).abs).log
    (abs_ne_zero.mpr (sub_ne_zero.mpr hz1.symm))).neg.div continuousAt_id hz0

/-- The totalized integrand is measurable, independently of the differentiability chart. -/
theorem measurable_integrand : Measurable integrand := by
  unfold integrand
  fun_prop

/-- The displayed safe-segment chart suffices for interval integrability. -/
theorem intervalIntegrable_integrand (a z : ℝ) (h : SafeSegment a z) :
    IntervalIntegrable integrand volume a z := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  exact (continuousAt_integrand x (h x hx).1 (h x hx).2).continuousWithinAt

/-- The anchored primitive has the actual source derivative on every safe segment. -/
theorem hasDerivAt_primitive (a z : ℝ) (h : SafeSegment a z) :
    HasDerivAt (primitive a) (-Real.log |1 - z| / z) z := by
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_integrand a z h)
    measurable_integrand.stronglyMeasurable.stronglyMeasurableAtFilter
    (continuousAt_integrand z (h z Set.right_mem_uIcc).1 (h z Set.right_mem_uIcc).2)


/-- Antisymmetrize two actual anchored primitives at reciprocal arguments. -/
noncomputable def antisymmetricPrimitive (a b z : ℝ) : ℝ :=
  primitive a z - primitive b z⁻¹

/-- The reciprocal logarithm identity keeps all nonzero hypotheses explicit. -/
theorem log_inverse_difference (z : ℝ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    Real.log |1 - z⁻¹| = Real.log |1 - z| - Real.log |z| := by
  have he : 1 - z⁻¹ = -(1 - z) / z := by field_simp; ring
  rw [he, abs_div, abs_neg,
    Real.log_div (abs_ne_zero.mpr (sub_ne_zero.mpr hz1.symm)) (abs_ne_zero.mpr hz0)]

/-- The antisymmetrized integral has precisely the source's actual real derivative. -/
theorem hasDerivAt_antisymmetricPrimitive (a b z : ℝ)
    (ha : SafeSegment a z) (hb : SafeSegment b z⁻¹) :
    HasDerivAt (antisymmetricPrimitive a b)
      ((Real.log |z| - 2 * Real.log |1 - z|) / z) z := by
  have hz0 : z ≠ 0 := (ha z Set.right_mem_uIcc).1
  have hz1 : z ≠ 1 := (ha z Set.right_mem_uIcc).2
  have hi := (hasDerivAt_primitive b z⁻¹ hb).comp z (hasDerivAt_inv hz0)
  have hs : -Real.log |1 - z| / z -
      (-Real.log |1 - z⁻¹| / z⁻¹) * (-(z ^ 2)⁻¹) =
      (Real.log |z| - 2 * Real.log |1 - z|) / z := by
    rw [log_inverse_difference z hz0 hz1]
    field_simp
    ring
  simpa only [antisymmetricPrimitive, hs] using! (hasDerivAt_primitive a z ha).sub hi

/-- Reciprocal arguments exchange the anchors and reverse the sign exactly. -/
theorem antisymmetricPrimitive_inv (a b z : ℝ) :
    antisymmetricPrimitive a b z⁻¹ = -antisymmetricPrimitive b a z := by
  simp only [antisymmetricPrimitive, inv_inv]
  ring

/-- Every regular argument has a nonempty local anchor chart. -/
theorem safeSegment_self (z : ℝ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) : SafeSegment z z := by
  intro x hx
  have he : x = z := by simpa only [Set.uIcc_self, Set.mem_singleton_iff] using hx
  simpa only [he] using And.intro hz0 hz1

/-- Two negative arguments lie in one safe real branch. -/
theorem safeSegment_negative (a z : ℝ) (ha : a < 0) (hz : z < 0) : SafeSegment a z := by
  intro x hx
  have hx0 : x < 0 := lt_of_le_of_lt hx.2 (max_lt ha hz)
  exact ⟨ne_of_lt hx0, ne_of_lt (lt_trans hx0 zero_lt_one)⟩

/-- Arguments strictly between zero and one share a safe real branch. -/
theorem safeSegment_between (a z : ℝ) (ha : 0 < a ∧ a < 1) (hz : 0 < z ∧ z < 1) :
    SafeSegment a z := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le (lt_min ha.1 hz.1) hx.1
  have hx1 : x < 1 := lt_of_le_of_lt hx.2 (max_lt ha.2 hz.2)
  exact ⟨ne_of_gt hx0, ne_of_lt hx1⟩

/-- Arguments greater than one share the third safe real branch. -/
theorem safeSegment_greater (a z : ℝ) (ha : 1 < a) (hz : 1 < z) : SafeSegment a z := by
  intro x hx
  have hx1 : 1 < x := lt_of_lt_of_le (lt_min ha hz) hx.1
  exact ⟨ne_of_gt (lt_trans zero_lt_one hx1), ne_of_gt hx1⟩


/-- A genuine multiplicative ratio variation produces the stated logarithmic corner weight. -/
theorem hasDerivAt_antisymmetricPrimitive_comp (a b t v : ℝ) (r : ℝ → ℝ)
    (hr : HasDerivAt r (r t * v) t)
    (ha : SafeSegment a (r t)) (hb : SafeSegment b (r t)⁻¹) :
    HasDerivAt (fun s ↦ antisymmetricPrimitive a b (r s))
      ((Real.log |r t| - 2 * Real.log |1 - r t|) * v) t := by
  have hz : r t ≠ 0 := (ha (r t) Set.right_mem_uIcc).1
  have hs : (Real.log |r t| - 2 * Real.log |1 - r t|) / r t * (r t * v) =
      (Real.log |r t| - 2 * Real.log |1 - r t|) * v := by field_simp
  simpa only [hs] using! (hasDerivAt_antisymmetricPrimitive a b (r t) ha hb).comp t hr

/-- The source weight of a signed opposite-product ratio is an exact logarithmic binomial expression. -/
theorem signed_pair_weight (p q σ : ℝ) (hp : p ≠ 0) (hq : q ≠ 0)
    (hbin : q - σ * p ≠ 0) (hσ : σ = 1 ∨ σ = -1) :
    Real.log |σ * p / q| - 2 * Real.log |1 - σ * p / q| =
      Real.log |p| + Real.log |q| - 2 * Real.log |q - σ * p| := by
  have hs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hr : |σ * p / q| = |p| / |q| := by rw [abs_div, abs_mul, hs, one_mul]
  have hd : 1 - σ * p / q = (q - σ * p) / q := by field_simp
  rw [hr, hd, abs_div,
    Real.log_div (abs_ne_zero.mpr hp) (abs_ne_zero.mpr hq),
    Real.log_div (abs_ne_zero.mpr hbin) (abs_ne_zero.mpr hq)]
  ring

end IntegrableSystems.Variational.Multiform.LocalDilogPrimitive

