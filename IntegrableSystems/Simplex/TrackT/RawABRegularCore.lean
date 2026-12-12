module

public import IntegrableSystems.Simplex.TrackT.SelectedABSupplementedUnique
public import IntegrableSystems.Simplex.TrackT.RawACoreParametrization
public import IntegrableSystems.Simplex.TrackT.ABCorePathChart

/-!
# Raw three-block gauge orbits on the original A/B core chart

The input chart is precisely `CoreRegular`: `det X`, `det Z`, and the
literal denominator are nonzero. No `a`, `h`, `E`, or middle-determinant
condition is added. Output objects are three four-coordinate blocks;
separate fifth-coordinate freedoms are not part of this core statement.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.RawABRegularCore

open LocalTetrahedron3x3 LocalTetrahedron3x3.Selected
open NormalizedSixBlockFactorization ABPlaneRefactorization SelectedABSupplementedUnique

variable {K : Type*} [Field K]

/-- The raw elimination pivot factors polynomially through every output core. -/
theorem relation_pivot_factor (t : RawACoreParametrization.Target K) (u v w : Block K)
    (h : RawACoreParametrization.Relation t u v w) :
    RawACoreParametrization.pivotJ t = -(det u * v 0 * v 3 * det w) := by
  obtain ⟨ha, hb, hc, hd, he, hf, _, hh, hi⟩ := h
  unfold RawACoreParametrization.pivotJ
  rw [← ha, ← hb, ← hc, ← hd, ← he, ← hf, ← hh, ← hi]
  simp only [det]
  ring

/-- The literal selected denominator equals this product on every raw core solution. -/
theorem core_pivot_factor (q o : Triple (Block K)) (h : CoreRelation q o) :
    abDenom (pad q.1) (pad q.2.1) (pad q.2.2) =
      det o.1 * o.2.1 0 * o.2.1 3 * det o.2.2 := by
  have hr := (RawACoreParametrization.relation_fromInputs
    (pad q.1) (pad q.2.1) (pad q.2.2) (pad o.1) (pad o.2.1) (pad o.2.2)).2 h
  change RawACoreParametrization.Relation _
    (block (pad o.1)) (block (pad o.2.1)) (block (pad o.2.2)) at hr
  simp only [block_pad] at hr
  have hj := relation_pivot_factor _ _ _ _ hr
  rw [RawACoreParametrization.pivotJ_fromInputs] at hj
  exact neg_injective hj

/-- The original input denominator forces four output pivots, without a generic subchart. -/
theorem output_pivots (q o : Triple (Block K)) (hq : CoreRegular q) (ho : CoreRelation q o) :
    det o.1 ≠ 0 ∧ o.2.1 0 ≠ 0 ∧ o.2.1 3 ≠ 0 ∧ det o.2.2 ≠ 0 := by
  have hp := hq.2.2
  rw [core_pivot_factor q o ho] at hp
  simpa only [mul_ne_zero_iff, and_assoc] using hp

/-- The three core weights, ordered `(A,B,C)`. -/
abbrev Gauge (K : Type*) [Field K] := Fin 3 → Kˣ

/-- The global three-unit action on four-coordinate output blocks. -/
def act (g : Gauge K) (o : Triple (Block K)) : Triple (Block K) :=
  let u := o.1
  let v := o.2.1
  let w := o.2.2
  (![↑(g 0) * u 0, ↑(g 1) * u 1, ↑(g 0) * u 2, ↑(g 1) * u 3],
    ![↑((g 0)⁻¹) * v 0, ↑(g 2 * (g 0)⁻¹) * v 1, v 2, ↑(g 2) * v 3],
    ![↑((g 1)⁻¹) * w 0, ↑((g 1)⁻¹) * w 1, ↑((g 2)⁻¹) * w 2, ↑((g 2)⁻¹) * w 3])

/-- The action preserves every raw core relation, independently of the input chart. -/
theorem relation_act_iff (g : Gauge K) (q o : Triple (Block K)) :
    CoreRelation q (act g o) ↔ CoreRelation q o := by
  simp [CoreRelation, CoreA, act, pad, mul_assoc, mul_left_comm, mul_comm]

/-- The three block determinants transform by these exact unit weights. -/
theorem act_determinants (g : Gauge K) (o : Triple (Block K)) :
    det (act g o).1 = ↑(g 0 * g 1) * det o.1 ∧
      det (act g o).2.1 = ↑(g 2 * (g 0)⁻¹) * det o.2.1 ∧
      det (act g o).2.2 = ↑((g 1 * g 2)⁻¹) * det o.2.2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [act, det] <;> ring

/-- Componentwise multiplication is the composition law of the core action. -/
theorem act_mul (g h : Gauge K) (o : Triple (Block K)) :
    act (g * h) o = act g (act h o) := by
  dsimp [act]
  ext i <;> fin_cases i <;> simp [mul_assoc, mul_left_comm, mul_comm]

/-- The identity three-tuple acts identically. -/
theorem act_one (o : Triple (Block K)) : act 1 o = o := by
  ext i <;> fin_cases i <;> simp [act]

/-- Inverting the three units gives a left inverse. -/
theorem act_inv_left (g : Gauge K) (o : Triple (Block K)) : act g⁻¹ (act g o) = o := by
  rw [← act_mul, inv_mul_cancel, act_one]

/-- It is also a right inverse. -/
theorem act_inv_right (g : Gauge K) (o : Triple (Block K)) : act g (act g⁻¹ o) = o := by
  rw [← act_mul, mul_inv_cancel, act_one]

/-- Determinant conservation for the four-coordinate raw core relation. -/
theorem core_det_product (q o : Triple (Block K)) (ho : CoreRelation q o) :
    det o.1 * det o.2.1 * det o.2.2 = det q.1 * det q.2.1 * det q.2.2 := by
  simpa only [abDet_pad] using coreA_det_product
    (pad q.1) (pad q.2.1) (pad q.2.2) (pad o.1) (pad o.2.1) (pad o.2.2) ho

/-- Normalize the middle first entry and the two outside determinant labels. -/
def normalizer (q o : Triple (Block K)) (hq : CoreRegular q) (ho : CoreRelation q o) :
    Gauge K :=
  let hp := output_pivots q o hq ho
  let a := Units.mk0 (o.2.1 0) hp.2.1
  let b := Units.mk0 (det q.1) (by simpa only [abDet_pad] using hq.1) /
    (a * Units.mk0 (det o.1) hp.1)
  let c := Units.mk0 (det o.2.2) hp.2.2.2 /
    (b * Units.mk0 (det q.2.2) (by simpa only [abDet_pad] using hq.2.1))
  ![a, b, c]

/-- The normalizer realizes its three specified targets without a middle determinant pivot. -/
theorem normalizer_controls (q o : Triple (Block K))
    (hq : CoreRegular q) (ho : CoreRelation q o) :
    (act (normalizer q o hq ho) o).2.1 0 = 1 ∧
      det (act (normalizer q o hq ho) o).1 = det q.1 ∧
      det (act (normalizer q o hq ho) o).2.2 = det q.2.2 := by
  obtain ⟨hdu, hv0, _, hdw⟩ := output_pivots q o hq ho
  refine ⟨?_, ?_, ?_⟩
  · simp [normalizer, act, hv0]
  · rw [(act_determinants (normalizer q o hq ho) o).1]
    simp [normalizer, div_eq_mul_inv, hdu, mul_left_comm, mul_comm]
    rfl
  · rw [(act_determinants (normalizer q o hq ho) o).2.2]
    simp [normalizer, div_eq_mul_inv, hdw, mul_assoc, mul_left_comm, mul_comm]
    rfl

private theorem core_small_reverse (q o : Triple (Block K)) (ho : CoreRelation q o) :
    smallReverse (transposeBlock o.1) (transposeBlock o.2.1) (transposeBlock o.2.2) =
      (smallReverse q.1 q.2.1 q.2.2).transpose := by
  simpa only [block_pad] using coreA_smallReverse
    (pad q.1) (pad q.2.1) (pad q.2.2) (pad o.1) (pad o.2.1) (pad o.2.2) ho

omit [Field K] in
private theorem transpose_injective : Function.Injective (transposeBlock (K := K)) := by
  intro x y h
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 2
  · exact congrFun h 1
  · exact congrFun h 3

/-- Normalization and the two outside determinant labels uniquely select the literal core. -/
theorem normalized_unique (q o : Triple (Block K)) (hq : CoreRegular q)
    (ho : CoreRelation q o) (hv0 : o.2.1 0 = 1)
    (hu : det o.1 = det q.1) (hw : det o.2.2 = det q.2.2) : o = core q := by
  have hx : det q.1 ≠ 0 := by simpa only [abDet_pad] using hq.1
  have hz : det q.2.2 ≠ 0 := by simpa only [abDet_pad] using hq.2.1
  have hv : det o.2.1 = det q.2.1 := by
    have hp := core_det_product q o ho
    rw [hu, hw] at hp
    exact mul_left_cancel₀ hx (mul_right_cancel₀ hz hp)
  have hc := core_relation q hq
  have hd := core_det q hq
  have hp := (core_small_reverse q (core q) hc).trans (core_small_reverse q o ho).symm
  have hmid := (output_pivots q (core q) hq hc).2.2.1
  have he := small_unique
    (transposeBlock (core q).1) (transposeBlock (core q).2.1) (transposeBlock (core q).2.2)
    (transposeBlock o.1) (transposeBlock o.2.1) (transposeBlock o.2.2)
    (core_middle_zero q) hv0
    (by simpa only [det_transposeBlock, hd.1] using hx)
    (by simpa only [det_transposeBlock, hd.2.2] using hz)
    hmid
    (by simpa only [det_transposeBlock, hd.1] using hu)
    (by simpa only [det_transposeBlock, hd.2.1] using hv)
    (by simpa only [det_transposeBlock, hd.2.2] using hw) hp
  exact Prod.ext (transpose_injective he.1.symm)
    (Prod.ext (transpose_injective he.2.1.symm) (transpose_injective he.2.2.symm))

/-- Every raw core on the original three-pivot chart normalizes to the literal selected core. -/
theorem normalizer_eq_core (q o : Triple (Block K))
    (hq : CoreRegular q) (ho : CoreRelation q o) :
    act (normalizer q o hq ho) o = core q := by
  obtain ⟨h0, hu, hw⟩ := normalizer_controls q o hq ho
  exact normalized_unique q _ hq ((relation_act_iff _ q o).2 ho) h0 hu hw

/-- Three nonzero output quantities determine a gauge from its action on that output. -/
theorem act_parameters_injective (o : Triple (Block K))
    (hdu : det o.1 ≠ 0) (hv0 : o.2.1 0 ≠ 0) (hv3 : o.2.1 3 ≠ 0) :
    Function.Injective (fun g : Gauge K ↦ act g o) := by
  intro g h he
  have ha : g 0 = h 0 := by
    apply inv_injective
    apply Units.ext
    exact mul_right_cancel₀ hv0 (congrArg (fun r : Triple (Block K) ↦ r.2.1 0) he)
  have hc : g 2 = h 2 := by
    apply Units.ext
    exact mul_right_cancel₀ hv3 (congrArg (fun r : Triple (Block K) ↦ r.2.1 3) he)
  have hb : g 1 = h 1 := by
    have hd := congrArg (fun r : Triple (Block K) ↦ det r.1) he
    rw [(act_determinants g o).1, (act_determinants h o).1] at hd
    have hab : g 0 * g 1 = h 0 * h 1 := Units.ext (mul_right_cancel₀ hdu hd)
    rw [ha] at hab
    exact mul_left_cancel hab
  funext i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

/-- Every two raw cores on the original input chart are joined by exactly one three-unit gauge. -/
theorem existsUnique_gauge (q o o' : Triple (Block K))
    (hq : CoreRegular q) (ho : CoreRelation q o) (ho' : CoreRelation q o') :
    ∃! g : Gauge K, act g o = o' := by
  let a := normalizer q o hq ho
  let b := normalizer q o' hq ho'
  have ha : act a o = core q := normalizer_eq_core q o hq ho
  have hb : act b o' = core q := normalizer_eq_core q o' hq ho'
  have he : act (b⁻¹ * a) o = o' := by
    rw [act_mul, ha, ← hb, act_inv_left]
  obtain ⟨hdu, hv0, hv3, _⟩ := output_pivots q o hq ho
  exact ⟨b⁻¹ * a, he, fun g hg ↦
    act_parameters_injective o hdu hv0 hv3 (hg.trans he.symm)⟩

/-- The complete raw core relation on `CoreRegular` is the free orbit of the literal core. -/
theorem relation_iff_unique_gauge (q o : Triple (Block K)) (hq : CoreRegular q) :
    CoreRelation q o ↔ ∃! g : Gauge K, act g (core q) = o := by
  constructor
  · intro ho
    exact existsUnique_gauge q (core q) o hq (core_relation q hq) ho
  · rintro ⟨g, he, _⟩
    rw [← he]
    exact (relation_act_iff g q (core q)).2 (core_relation q hq)

/-- An original-chart input with a singular middle block. -/
def singularControl : Triple (Block K) :=
  (![1, 0, 0, 1], ![1, 1, 1, 1], ![1, 0, 0, 1])

/-- The middle determinant and two earlier chart pivots may vanish on `CoreRegular`. -/
theorem singular_control :
    CoreRegular (singularControl (K := K)) ∧ det (singularControl (K := K)).2.1 = 0 ∧
      (RawACoreParametrization.fromInputs
        (pad (singularControl (K := K)).1) (pad (singularControl (K := K)).2.1)
        (pad (singularControl (K := K)).2.2)).h = 0 ∧
      RawACoreParametrization.pivotE (RawACoreParametrization.fromInputs
        (pad (singularControl (K := K)).1) (pad (singularControl (K := K)).2.1)
        (pad (singularControl (K := K)).2.2)) = 0 := by
  norm_num [CoreRegular, singularControl, pad, abDet, abDenom, det,
    RawACoreParametrization.fromInputs, RawACoreParametrization.pivotE,
    RawACoreParametrization.pivotJ, RawACoreParametrization.minorL]

/-- An original-chart input whose first source product vanishes. -/
def zeroFirstControl : Triple (Block K) :=
  (![0, 1, 1, 0], ![1, 0, 0, 1], ![1, 0, 0, 1])

/-- The original input chart also permits `a = x₁*y₁ = 0`. -/
theorem zero_first_control :
    CoreRegular (zeroFirstControl (K := K)) ∧
      (RawACoreParametrization.fromInputs
        (pad (zeroFirstControl (K := K)).1) (pad (zeroFirstControl (K := K)).2.1)
        (pad (zeroFirstControl (K := K)).2.2)).a = 0 := by
  norm_num [CoreRegular, zeroFirstControl, pad, abDet, abDenom,
    RawACoreParametrization.fromInputs]

end IntegrableSystems.Simplex.TrackT.RawABRegularCore
