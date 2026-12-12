module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.RankDeficiency
public import IntegrableSystems.Simplex.TetrahedronPolytopes.LatticeGeometry
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Order.Compact

/-! Lebesgue volume of convex extrusion and its projected-area coefficient. -/

@[expose] public section

noncomputable section
open scoped Pointwise
open MeasureTheory

namespace IntegrableSystems.Simplex.TetrahedronPolytopes

abbrev R2 := Fin 2 → ℝ

/-- Extrusion in the final real coordinate of a product space. -/
def verticalExtrusion (K : Set (R2 × ℝ)) (t : ℝ) : Set (R2 × ℝ) :=
  K + ({0} ×ˢ Set.Icc 0 t)

private theorem verticalExtrusion_fiber (K : Set (R2 × ℝ)) (t : ℝ) (y : R2) :
    Prod.mk y ⁻¹' verticalExtrusion K t = (Prod.mk y ⁻¹' K) + Set.Icc 0 t := by
  ext r
  constructor
  · rintro ⟨⟨z, s⟩, hs, ⟨v, q⟩, ⟨hv, hq⟩, heq⟩
    have hv' : v = 0 := hv
    subst v
    have hz : z = y := by simpa using congrArg Prod.fst heq
    subst z
    exact ⟨s, hs, q, hq, congrArg Prod.snd heq⟩
  · rintro ⟨s, hs, q, hq, heq⟩
    refine ⟨(y, s), hs, (0, q), ⟨rfl, hq⟩, ?_⟩
    exact Prod.ext (add_zero y) heq

private theorem fiber_isCompact {K : Set (R2 × ℝ)} (hK : IsCompact K) (y : R2) :
    IsCompact (Prod.mk y ⁻¹' K) := by
  apply (hK.image continuous_snd).of_isClosed_subset
    (hK.isClosed.preimage (continuous_const.prodMk continuous_id))
  intro r hr
  exact ⟨(y, r), hr, rfl⟩

private theorem fiber_convex {K : Set (R2 × ℝ)} (hK : Convex ℝ K) (y : R2) :
    Convex ℝ (Prod.mk y ⁻¹' K) :=
  hK.affine_preimage ((AffineMap.const ℝ ℝ y).prod (AffineMap.id ℝ ℝ))

private theorem volume_add_interval {S : Set ℝ} (hc : IsCompact S) (hv : Convex ℝ S)
    (hne : S.Nonempty) (t : ℝ) (ht : 0 ≤ t) :
    volume (S + Set.Icc 0 t) = volume S + ENNReal.ofReal t := by
  obtain ⟨a, ha⟩ := hc.exists_isLeast hne
  obtain ⟨b, hb⟩ := hc.exists_isGreatest hne
  have hab : a ≤ b := ha.2 hb.1
  have hS : S = Set.Icc a b := by
    apply Set.Subset.antisymm
    · exact fun x hx => ⟨ha.2 hx, hb.2 hx⟩
    · exact hv.ordConnected.out ha.1 hb.1
  rw [hS, Set.Icc_add_Icc hab ht]
  simp only [add_zero, Real.volume_Icc]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hab) ht]
  congr 1
  ring

theorem verticalExtrusion_isCompact {K : Set (R2 × ℝ)} (hK : IsCompact K) (t : ℝ) :
    IsCompact (verticalExtrusion K t) :=
  hK.add (isCompact_singleton.prod isCompact_Icc)

/-- The exact projected-area coefficient of convex extrusion, proved by
Fubini with the ambient product Lebesgue measure. -/
theorem volume_verticalExtrusion {K : Set (R2 × ℝ)} (hK : IsCompact K)
    (hc : Convex ℝ K) (t : ℝ) (ht : 0 ≤ t) :
    volume (verticalExtrusion K t) = volume K +
      ENNReal.ofReal t * volume (Prod.fst '' K) := by
  have hm (y : R2) : volume (Prod.mk y ⁻¹' verticalExtrusion K t) =
      volume (Prod.mk y ⁻¹' K) +
        (Prod.fst '' K).indicator (fun _ => ENNReal.ofReal t) y := by
    rw [verticalExtrusion_fiber]
    by_cases hy : y ∈ Prod.fst '' K
    · have hn : (Prod.mk y ⁻¹' K).Nonempty := by
        obtain ⟨⟨z, r⟩, hr, rfl⟩ := hy
        exact ⟨r, hr⟩
      rw [Set.indicator_of_mem hy]
      exact volume_add_interval (fiber_isCompact hK y) (fiber_convex hc y) hn t ht
    · have he : Prod.mk y ⁻¹' K = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro r hr
        exact hy ⟨(y, r), hr, rfl⟩
      simp [he, Set.indicator_of_notMem hy]
  change ((volume : Measure R2).prod (volume : Measure ℝ)) (verticalExtrusion K t) =
    ((volume : Measure R2).prod (volume : Measure ℝ)) K + _
  rw [Measure.prod_apply (verticalExtrusion_isCompact hK t).measurableSet,
    Measure.prod_apply hK.measurableSet]
  simp_rw [hm]
  rw [lintegral_add_left (measurable_measure_prodMk_left hK.measurableSet),
    lintegral_indicator_const (hK.image continuous_fst).measurableSet]

/-- Real-valued form of the same exact Lebesgue extrusion identity. -/
theorem real_volume_verticalExtrusion {K : Set (R2 × ℝ)} (hK : IsCompact K)
    (hc : Convex ℝ K) (t : ℝ) (ht : 0 ≤ t) :
    (volume (verticalExtrusion K t)).toReal = (volume K).toReal +
      t * (volume (Prod.fst '' K)).toReal := by
  rw [volume_verticalExtrusion hK hc t ht,
    ENNReal.toReal_add hK.measure_lt_top.ne
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hK.image continuous_fst).measure_lt_top.ne),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ht]

/-- Separate the last coordinate while preserving coordinate order in the
projected plane. This is a permutation of product Lebesgue coordinates. -/
def splitLast : R3 ≃ₗ[ℝ] R2 × ℝ where
  toEquiv := (Fin.insertNthEquiv (fun _ : Fin 3 => ℝ) 2).symm.trans (Equiv.prodComm _ _)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem splitLast_apply (x : R3) : splitLast x = (![x 0, x 1], x 2) := by
  apply Prod.ext
  · ext i
    fin_cases i <;> rfl
  · rfl

theorem splitLast_measurePreserving : MeasurePreserving splitLast volume volume :=
  (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure R2))).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)

theorem volume_splitLast_image {K : Set R3} (hK : IsCompact K) :
    volume (splitLast '' K) = volume K := by
  have hm := splitLast_measurePreserving.measure_preimage
    (hK.image splitLast.toContinuousLinearEquiv.continuous).measurableSet.nullMeasurableSet
  change volume (splitLast ⁻¹' splitLast '' K) = volume (splitLast '' K) at hm
  rw [Set.preimage_image_eq _ splitLast.injective] at hm
  exact hm.symm

private theorem vertical_segment (t : ℝ) (ht : 0 ≤ t) :
    segment ℝ (0 : R2 × ℝ) (0, t) = {0} ×ˢ Set.Icc 0 t := by
  let f : ℝ →ᵃ[ℝ] R2 × ℝ := (AffineMap.const ℝ ℝ 0).prod (AffineMap.id ℝ ℝ)
  have hf : ⇑f = Prod.mk (0 : R2) := rfl
  have hm := image_segment ℝ f (0 : ℝ) t
  rw [segment_eq_Icc ht, hf, ← Set.singleton_prod] at hm
  exact hm.symm

theorem splitLast_segment (t : ℝ) (ht : 0 ≤ t) :
    splitLast '' segment ℝ (0 : R3) (t • Pi.single 2 1) = {0} ×ˢ Set.Icc 0 t := by
  change splitLast.toAffineMap '' segment ℝ (0 : R3) (t • Pi.single 2 1) = _
  rw [image_segment ℝ splitLast.toAffineMap]
  have hz : splitLast.toAffineMap (0 : R3) = 0 := map_zero splitLast
  have ht' : splitLast.toAffineMap (t • Pi.single 2 1) = (0, t) := by
    change splitLast (t • Pi.single 2 1) = _
    rw [splitLast_apply]
    simp
  rw [hz, ht', vertical_segment t ht]

/-- Actual three-dimensional Lebesgue volume increases by length times
projected area when a compact convex body is extruded along a coordinate axis. -/
theorem volume_add_last_segment {K : Set R3} (hK : IsCompact K) (hc : Convex ℝ K)
    (t : ℝ) (ht : 0 ≤ t) :
    volume (K + segment ℝ 0 (t • Pi.single 2 1)) = volume K +
      ENNReal.ofReal t * volume ((fun x : R3 => ![x 0, x 1]) '' K) := by
  have hs : splitLast '' (K + segment ℝ 0 (t • Pi.single 2 1)) =
      verticalExtrusion (splitLast '' K) t := by
    rw [Set.image_add, splitLast_segment t ht]
    rfl
  have hseg : IsCompact (segment ℝ (0 : R3) (t • Pi.single 2 1)) := by
    rw [← convexHull_pair]
    exact ((Set.finite_singleton _).insert _).isCompact_convexHull ℝ
  have hIm : IsCompact (splitLast '' K) :=
    hK.image splitLast.toContinuousLinearEquiv.continuous
  have hcIm : Convex ℝ (splitLast '' K) := hc.linear_image splitLast.toLinearMap
  rw [← volume_splitLast_image (hK.add hseg), hs,
    volume_verticalExtrusion hIm hcIm t ht,
    volume_splitLast_image hK, ← Set.image_comp]
  have hp : Prod.fst ∘ splitLast = (fun x : R3 => ![x 0, x 1]) := by
    funext x
    exact congrArg Prod.fst (splitLast_apply x)
  rw [hp]

theorem volume_image_unimodular (L : R3 →ₗ[ℝ] R3) (hL : |L.det| = 1) (K : Set R3) :
    volume (L '' K) = volume K := by
  rw [Measure.addHaar_image_linearMap, hL]
  simp

private theorem linear_image_segment (L : R3 →ₗ[ℝ] R3) (a b : R3) :
    L '' segment ℝ a b = segment ℝ (L a) (L b) := by
  change L.toAffineMap '' segment ℝ a b = _
  exact image_segment ℝ L.toAffineMap a b

/-- A unimodular coordinate change identifies a primitive extrusion direction
with the final coordinate, giving its exact quotient-area coefficient. -/
theorem volume_add_segment_unimodular {K : Set R3} (hK : IsCompact K) (hc : Convex ℝ K)
    (L : R3 →ₗ[ℝ] R3) (hL : |L.det| = 1) (u : R3) (hu : L u = Pi.single 2 1)
    (t : ℝ) (ht : 0 ≤ t) :
    volume (K + segment ℝ 0 (t • u)) = volume K + ENNReal.ofReal t *
      volume ((fun x : R3 => ![(L x) 0, (L x) 1]) '' K) := by
  have himage : L '' (K + segment ℝ 0 (t • u)) =
      L '' K + segment ℝ 0 (t • Pi.single 2 1) := by
    rw [Set.image_add, linear_image_segment, map_zero, map_smul, hu]
  rw [← volume_image_unimodular L hL (K + segment ℝ 0 (t • u)), himage,
    volume_add_last_segment (hK.image L.continuous_of_finiteDimensional) (hc.linear_image L) t ht,
    volume_image_unimodular L hL K, ← Set.image_comp]
  rfl

theorem real_volume_add_segment_unimodular {K : Set R3} (hK : IsCompact K) (hc : Convex ℝ K)
    (L : R3 →ₗ[ℝ] R3) (hL : |L.det| = 1) (u : R3) (hu : L u = Pi.single 2 1)
    (t : ℝ) (ht : 0 ≤ t) :
    (volume (K + segment ℝ 0 (t • u))).toReal = (volume K).toReal + t *
      (volume ((fun x : R3 => ![(L x) 0, (L x) 1]) '' K)).toReal := by
  have hq : Continuous (fun x : R3 => ![(L x) 0, (L x) 1]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun x : R3 => (L x) 0)
      exact (continuous_apply 0).comp L.continuous_of_finiteDimensional
    · change Continuous (fun x : R3 => (L x) 1)
      exact (continuous_apply 1).comp L.continuous_of_finiteDimensional
  rw [volume_add_segment_unimodular hK hc L hL u hu t ht,
    ENNReal.toReal_add hK.measure_lt_top.ne
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hK.image hq).measure_lt_top.ne),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ht]

private theorem real_volume_segment_zero (u : R3) :
    (volume (segment ℝ 0 u)).toReal = 0 := by
  simpa [parallelepiped_eq_sum_segment, Fin.sum_univ_succ, Matrix.det_fin_three] using
    parallelepiped_volume ![u, 0, 0]

/-- The segment/projection identity for the actual semantic polarization.
The other two summands are arbitrary nonempty lattice polytopes. -/
theorem MV_segment_projection (A B C : Finset Z3) (hB : B.Nonempty) (hC : C.Nonempty)
    (a u : R3) (t : ℝ) (ht : 0 ≤ t)
    (hA : hull A = segment ℝ a (a + t • u))
    (L : R3 →ₗ[ℝ] R3) (hL : |L.det| = 1) (hu : L u = Pi.single 2 1) :
    MV A B C = t *
      ((volume ((fun x : R3 => ![(L x) 0, (L x) 1]) '' hull (B + C))).toReal -
        (volume ((fun x : R3 => ![(L x) 0, (L x) 1]) '' hull B)).toReal -
        (volume ((fun x : R3 => ![(L x) 0, (L x) 1]) '' hull C)).toReal) := by
  have hAe : A ≠ ∅ := by
    intro he
    have hm : a ∈ hull A := hA.symm ▸ left_mem_segment ℝ a (a + t • u)
    simp [he, hull] at hm
  have hAt : hull A = {a} + segment ℝ 0 (t • u) := by
    rw [Set.singleton_add, segment_translate_image]
    simpa only [add_zero] using hA
  have hvA : supportVolume A = 0 := by
    rw [supportVolume, hAt, Set.singleton_add, Set.image_add_left, measure_preimage_add]
    exact real_volume_segment_zero _
  let area (D : Finset Z3) : ℝ :=
    (volume ((fun x : R3 => ![(L x) 0, (L x) 1]) '' hull D)).toReal
  have hv (D : Finset Z3) : supportVolume (A + D) = supportVolume D + t * area D := by
    unfold supportVolume
    rw [hull_add, hAt, add_assoc, Set.singleton_add, Set.image_add_left,
      measure_preimage_add, add_comm (segment ℝ 0 (t • u)) (hull D)]
    exact real_volume_add_segment_unimodular (hull_isCompact D)
      (convex_convexHull ℝ (embed '' (D : Set Z3))) L hL u hu t ht
  have hvABC : supportVolume (A + B + C) = supportVolume (B + C) + t * area (B + C) := by
    simpa only [add_assoc] using hv (B + C)
  simp only [MV, hAe, hB.ne_empty, hC.ne_empty, or_self, ite_false]
  rw [hvABC, hv B, hv C, hvA]
  change _ = t * (area (B + C) - area B - area C)
  ring

private def standardTriangle2 : Set R2 :=
  convexHull ℝ {0, Pi.single 0 1, Pi.single 1 1}

private theorem mem_standardTriangle2 (x : R2) :
    x ∈ standardTriangle2 ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
  constructor
  · intro hx
    have hc : Convex ℝ {x : R2 | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1} := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
        add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1), ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left hx.2.2 ha, mul_le_mul_of_nonneg_left hy.2.2 hb]
    apply convexHull_min ?_ hc hx
    rintro z (rfl | rfl | rfl) <;> norm_num [Pi.single_apply]
  · intro hx
    apply mem_convexHull_of_exists_fintype
      ![1 - x 0 - x 1, x 0, x 1] ![0, Pi.single 0 1, Pi.single 1 1]
    · intro i
      fin_cases i <;> dsimp <;> linarith [hx.1, hx.2.1, hx.2.2]
    · simp [Fin.sum_univ_succ]
    · intro i
      fin_cases i <;> simp
    · ext i
      fin_cases i <;> simp [Fin.sum_univ_succ]

private theorem standardTriangle2_isCompact : IsCompact standardTriangle2 :=
  (((Set.finite_singleton (Pi.single 1 (1 : ℝ) : R2)).insert (Pi.single 0 1)).insert 0).isCompact_convexHull ℝ

private def oppositeRectangle2 : Set R2 := Set.Icc ![0, -1] ![1, 0]

private theorem mem_oppositeRectangle2 (x : R2) :
    x ∈ oppositeRectangle2 ↔ 0 ≤ x 0 ∧ -1 ≤ x 1 ∧ x 0 ≤ 1 ∧ x 1 ≤ 0 := by
  simp [oppositeRectangle2, Set.mem_Icc, Pi.le_def, Fin.forall_fin_succ, and_assoc]

private def differencePieces (i : Fin 4) : Set R2 :=
  ![standardTriangle2, -standardTriangle2, oppositeRectangle2, -oppositeRectangle2] i

private theorem standardTriangle2_difference_cover :
    standardTriangle2 + -standardTriangle2 = ⋃ i : Fin 4, differencePieces i := by
  ext z
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    rw [mem_standardTriangle2] at hx
    change -y ∈ standardTriangle2 at hy
    rw [mem_standardTriangle2] at hy
    simp only [Pi.neg_apply] at hy
    by_cases h₀ : 0 ≤ x 0 + y 0
    · by_cases h₁ : 0 ≤ x 1 + y 1
      · apply Set.mem_iUnion.mpr
        refine ⟨0, ?_⟩
        change x + y ∈ standardTriangle2
        rw [mem_standardTriangle2]
        simp only [Pi.add_apply]
        exact ⟨h₀, h₁, by linarith [hx.2.2, hy.1, hy.2.1]⟩
      · apply Set.mem_iUnion.mpr
        refine ⟨2, ?_⟩
        change x + y ∈ oppositeRectangle2
        rw [mem_oppositeRectangle2]
        simp only [Pi.add_apply]
        refine ⟨h₀, ?_, ?_, le_of_not_ge h₁⟩ <;> linarith [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]
    · by_cases h₁ : 0 ≤ x 1 + y 1
      · apply Set.mem_iUnion.mpr
        refine ⟨3, ?_⟩
        change -(x + y) ∈ oppositeRectangle2
        rw [mem_oppositeRectangle2]
        simp only [Pi.neg_apply, Pi.add_apply]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]
      · apply Set.mem_iUnion.mpr
        refine ⟨1, ?_⟩
        change -(x + y) ∈ standardTriangle2
        rw [mem_standardTriangle2]
        simp only [Pi.neg_apply, Pi.add_apply]
        refine ⟨?_, ?_, ?_⟩ <;> linarith [hx.1, hx.2.1, hy.2.2]
  · intro hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    have h0 : (0 : R2) ∈ standardTriangle2 := by rw [mem_standardTriangle2]; norm_num
    have hn0 : (0 : R2) ∈ -standardTriangle2 := by simpa using h0
    fin_cases i
    · exact ⟨z, hi, 0, hn0, by simp⟩
    · exact ⟨0, h0, z, hi, by simp⟩
    · change z ∈ oppositeRectangle2 at hi
      rw [mem_oppositeRectangle2] at hi
      refine ⟨![z 0, 0], ?_, ![0, z 1], ?_, ?_⟩
      · simp [mem_standardTriangle2]
        exact ⟨hi.1, hi.2.2.1⟩
      · change -![0, z 1] ∈ standardTriangle2
        simp [mem_standardTriangle2]
        constructor <;> linarith [hi.2.1, hi.2.2.2]
      · ext j
        fin_cases j <;> simp
    · change -z ∈ oppositeRectangle2 at hi
      rw [mem_oppositeRectangle2] at hi
      simp only [Pi.neg_apply] at hi
      refine ⟨![0, z 1], ?_, ![z 0, 0], ?_, ?_⟩
      · simp [mem_standardTriangle2]
        constructor <;> linarith [hi.2.1, hi.2.2.2]
      · change -![z 0, 0] ∈ standardTriangle2
        simp [mem_standardTriangle2]
        constructor <;> linarith [hi.1, hi.2.2.1]
      · ext j
        fin_cases j <;> simp

private theorem coordinate_axis_volume_zero (i : Fin 2) :
    volume {x : R2 | x i = 0} = 0 := by
  have hk : (LinearMap.proj i : R2 →ₗ[ℝ] ℝ).ker ≠ ⊤ := by
    intro h
    have hm : Pi.single i (1 : ℝ) ∈ (LinearMap.proj i : R2 →ₗ[ℝ] ℝ).ker := by
      rw [h]
      trivial
    simp [LinearMap.mem_ker] at hm
  exact Measure.addHaar_submodule volume (LinearMap.proj i : R2 →ₗ[ℝ] ℝ).ker hk

private theorem differencePieces_isCompact (i : Fin 4) : IsCompact (differencePieces i) := by
  fin_cases i
  · exact standardTriangle2_isCompact
  · exact standardTriangle2_isCompact.neg
  · exact isCompact_Icc
  · exact isCompact_Icc.neg

private theorem differencePieces_aedisjoint :
    Pairwise (fun i j : Fin 4 => AEDisjoint (volume : Measure R2)
      (differencePieces i) (differencePieces j)) := by
  intro i j hij
  apply measure_mono_null (t := {x : R2 | x 0 = 0} ∪ {x : R2 | x 1 = 0})
  · intro x hx
    fin_cases i <;> fin_cases j <;>
      simp [differencePieces, mem_standardTriangle2, mem_oppositeRectangle2] at hx hij ⊢ <;> grind
  · exact measure_union_null (coordinate_axis_volume_zero 0) (coordinate_axis_volume_zero 1)

private theorem oppositeRectangle2_volume : volume oppositeRectangle2 = 1 := by
  norm_num [oppositeRectangle2, Real.volume_Icc_pi, Fin.prod_univ_succ]

private theorem neg_oppositeRectangle2_volume : volume (-oppositeRectangle2) = 1 := by
  rw [oppositeRectangle2, Set.neg_Icc]
  norm_num [Real.volume_Icc_pi, Fin.prod_univ_succ]

private theorem standardTriangle2_difference_mixed_area :
    (volume (standardTriangle2 + -standardTriangle2)).toReal -
      (volume standardTriangle2).toReal - (volume (-standardTriangle2)).toReal = 2 := by
  have hm := measure_iUnion₀ differencePieces_aedisjoint
    (fun i => (differencePieces_isCompact i).measurableSet.nullMeasurableSet)
  rw [← standardTriangle2_difference_cover, tsum_fintype] at hm
  have hr := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_sum (fun i _ => (differencePieces_isCompact i).measure_lt_top.ne)] at hr
  simp [differencePieces, Fin.sum_univ_succ, oppositeRectangle2_volume,
    neg_oppositeRectangle2_volume] at hr
  linarith

private theorem real_volume_linear_image2 (f : R2 →ₗ[ℝ] R2) (S : Set R2) :
    (volume (f '' S)).toReal = |f.det| * (volume S).toReal := by
  rw [Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- The actual planar difference-body coefficient of a triangle. The formula
includes degenerate triangles and uses ordinary two-dimensional Lebesgue area. -/
theorem triangle_difference_mixed_area (u v : R2) :
    let T := convexHull ℝ ({0, u, v} : Set R2)
    (volume (T + -T)).toReal - (volume T).toReal - (volume (-T)).toReal =
      2 * |u 0 * v 1 - u 1 * v 0| := by
  let T := convexHull ℝ ({0, u, v} : Set R2)
  let f : R2 →ₗ[ℝ] R2 := Matrix.toLin' (Matrix.of ![u, v]).transpose
  have h0 : f 0 = 0 := map_zero f
  have hu : f (Pi.single 0 1) = u := by
    ext i
    simp [f, Matrix.toLin'_apply, Matrix.col]
  have hv : f (Pi.single 1 1) = v := by
    ext i
    simp [f, Matrix.toLin'_apply, Matrix.col]
  have him : f '' standardTriangle2 = T := by
    rw [standardTriangle2, LinearMap.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton, h0, hu, hv]
    rfl
  have hneg : f '' (-standardTriangle2) = -T := by rw [Set.image_neg, him]
  have hdiff : f '' (standardTriangle2 + -standardTriangle2) = T + -T := by
    rw [Set.image_add, him, hneg]
  have hd : |f.det| = |u 0 * v 1 - u 1 * v 0| := by
    simp only [f, LinearMap.det_toLin', Matrix.det_transpose, Matrix.det_fin_two]
    rfl
  have hvol := real_volume_linear_image2 f standardTriangle2
  have hvolneg := real_volume_linear_image2 f (-standardTriangle2)
  have hvoldiff := real_volume_linear_image2 f (standardTriangle2 + -standardTriangle2)
  rw [him] at hvol
  rw [hneg] at hvolneg
  rw [hdiff] at hvoldiff
  change (volume (T + -T)).toReal - (volume T).toReal - (volume (-T)).toReal = _
  rw [hvoldiff, hvol, hvolneg, ← mul_sub, ← mul_sub,
    standardTriangle2_difference_mixed_area, hd]
  ring

/-- The quotient coordinates after a volume-preserving linear change. -/
def quotient2 (L : R3 →ₗ[ℝ] R3) : R3 →ₗ[ℝ] R2 where
  toFun x := ![(L x) 0, (L x) 1]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

/-- A segment together with two oppositely projected triangles has this exact
semantic mixed volume. This combines the extrusion/projection and planar
difference-body computations, without a mixed-volume surrogate. -/
theorem MV_segment_opposite_triangles (A B C : Finset Z3) (hB : B.Nonempty) (hC : C.Nonempty)
    (a u : R3) (t : ℝ) (ht : 0 ≤ t)
    (hA : hull A = segment ℝ a (a + t • u))
    (L : R3 →ₗ[ℝ] R3) (hL : |L.det| = 1) (hu : L u = Pi.single 2 1)
    (p q : R2)
    (hPB : quotient2 L '' hull B = convexHull ℝ ({0, p, q} : Set R2))
    (hPC : quotient2 L '' hull C = -convexHull ℝ ({0, p, q} : Set R2)) :
    MV A B C = 2 * t * |p 0 * q 1 - p 1 * q 0| := by
  rw [MV_segment_projection A B C hB hC a u t ht hA L hL hu]
  change t * ((volume (quotient2 L '' hull (B + C))).toReal -
    (volume (quotient2 L '' hull B)).toReal -
    (volume (quotient2 L '' hull C)).toReal) = _
  rw [hull_add, Set.image_add, hPB, hPC, triangle_difference_mixed_area]
  ring

theorem two_le_MV_segment_opposite_triangles (A B C : Finset Z3) (hB : B.Nonempty)
    (hC : C.Nonempty) (a u : R3) (t : ℝ) (ht : 1 ≤ t)
    (hA : hull A = segment ℝ a (a + t • u))
    (L : R3 →ₗ[ℝ] R3) (hL : |L.det| = 1) (hu : L u = Pi.single 2 1)
    (p q : R2) (hD : 1 ≤ |p 0 * q 1 - p 1 * q 0|)
    (hPB : quotient2 L '' hull B = convexHull ℝ ({0, p, q} : Set R2))
    (hPC : quotient2 L '' hull C = -convexHull ℝ ({0, p, q} : Set R2)) :
    2 ≤ MV A B C := by
  rw [MV_segment_opposite_triangles A B C hB hC a u t (by linarith) hA L hL hu p q hPB hPC]
  nlinarith

private theorem scalar_three_hull (s t : ℝ) :
    convexHull ℝ ({0, s, t} : Set ℝ) = Set.Icc (min 0 (min s t)) (max 0 (max s t)) := by
  have hmin : min 0 (min s t) ∈ ({0, s, t} : Set ℝ) := by
    rcases min_choice 0 (min s t) with h | h
    · rw [h]
      simp
    · rw [h]
      rcases min_choice s t with h' | h' <;> rw [h'] <;> simp
  have hmax : max 0 (max s t) ∈ ({0, s, t} : Set ℝ) := by
    rcases max_choice 0 (max s t) with h | h
    · rw [h]
      simp
    · rw [h]
      rcases max_choice s t with h' | h' <;> rw [h'] <;> simp
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_Icc _ _)
    rintro x (rfl | rfl | rfl)
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨(min_le_right _ _).trans (min_le_left _ _),
        (le_max_left _ _).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (min_le_right _ _),
        (le_max_right _ _).trans (le_max_right _ _)⟩
  · exact fun _ hx => segment_subset_convexHull hmin hmax (Icc_subset_segment hx)

/-- Three points on one scalar line have endpoints at their minimum and
maximum scalar parameters; interior support points cause no change. -/
theorem convexHull_three_smul (u : R3) (s t : ℝ) :
    convexHull ℝ ({0, s • u, t • u} : Set R3) =
      segment ℝ ((min 0 (min s t)) • u) ((max 0 (max s t)) • u) := by
  let f : ℝ →ₗ[ℝ] R3 := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight u
  have hm := LinearMap.image_convexHull f ({0, s, t} : Set ℝ)
  rw [scalar_three_hull] at hm
  have hn := image_segment ℝ f.toAffineMap (min 0 (min s t)) (max 0 (max s t))
  rw [segment_eq_Icc ((min_le_left 0 (min s t)).trans (le_max_left 0 (max s t)))] at hn
  simpa [f, Set.image_insert_eq] using hm.symm.trans hn

private def d0PlaneCoordinates : R3 →ₗ[ℝ] R3 :=
  Matrix.toLin' !![0, 1, 0; 0, 0, 1; 1, 0, 0]

private def b0PlaneCoordinates : R3 →ₗ[ℝ] R3 :=
  Matrix.toLin' !![0, 1, 0; 1, 0, 1; 1, 0, 0]

private theorem d0PlaneCoordinates_apply (x : R3) :
    d0PlaneCoordinates x = ![x 1, x 2, x 0] := by
  ext i
  fin_cases i <;> simp [d0PlaneCoordinates, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ]

private theorem b0PlaneCoordinates_apply (x : R3) :
    b0PlaneCoordinates x = ![x 1, x 0 + x 2, x 0] := by
  ext i
  fin_cases i <;> simp [b0PlaneCoordinates, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ]

private theorem d0_plane_rowImage (s t : ℤ) (i : Fin 3) :
    rowImage (d0F i) ![0, s, t] = ![![-t, -s, -t], ![s, 0, 0], ![0, s, t]] i := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [rowImage, d0F, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

private theorem b0_plane_rowImage (s t : ℤ) (i : Fin 3) :
    rowImage (b0F i) ![s, t, s] = ![![-s - t, -s, 0], ![s, 0, -s], ![0, s, s + t]] i := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [rowImage, b0F, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] <;> ring

private theorem MV_three_point_segment_opposite_triangles (u : Z3) (s t : ℤ)
    (B C : Finset Z3) (hB : B.Nonempty) (hC : C.Nonempty)
    (L : R3 →ₗ[ℝ] R3) (hL : |L.det| = 1) (hu : L (embed u) = Pi.single 2 1)
    (p q : R2)
    (hPB : quotient2 L '' hull B = convexHull ℝ ({0, p, q} : Set R2))
    (hPC : quotient2 L '' hull C = -convexHull ℝ ({0, p, q} : Set R2)) :
    MV {0, s • u, t • u} B C =
      2 * (max 0 (max (s : ℝ) (t : ℝ)) - min 0 (min (s : ℝ) (t : ℝ))) *
        |p 0 * q 1 - p 1 * q 0| := by
  let lo := min 0 (min (s : ℝ) (t : ℝ))
  let hi := max 0 (max (s : ℝ) (t : ℝ))
  have hle : lo ≤ hi := (min_le_left 0 _).trans (le_max_left 0 _)
  have hscalar (r : ℤ) : embed (r • u) = (r : ℝ) • embed u := by
    ext i
    simp [embed]
  have hH : hull {0, s • u, t • u} =
      convexHull ℝ ({0, (s : ℝ) • embed u, (t : ℝ) • embed u} : Set R3) := by
    simp only [hull, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
      Set.image_singleton, map_zero, hscalar]
  have hend : lo • embed u + (hi - lo) • embed u = hi • embed u := by
    rw [← add_smul]
    congr 1
    ring
  have hA : hull {0, s • u, t • u} =
      segment ℝ (lo • embed u) (lo • embed u + (hi - lo) • embed u) := by
    rw [hend, hH, convexHull_three_smul]
  exact MV_segment_opposite_triangles _ B C hB hC (lo • embed u) (embed u)
    (hi - lo) (sub_nonneg.mpr hle) hA L hL hu p q hPB hPC

private theorem rowImage_zero (B : Mat3) : rowImage B 0 = 0 := by simp [rowImage]

/-- Exact characteristic mixed volume of a triangle in the exceptional d0
plane. All volume and area coefficients are Lebesgue coefficients. -/
theorem d0F_plane_triangle (s₁ t₁ s₂ t₂ : ℤ) :
    characteristicMV d0F {0, ![0, s₁, t₁], ![0, s₂, t₂]} =
      2 * (max 0 (max (s₁ : ℝ) (s₂ : ℝ)) - min 0 (min (s₁ : ℝ) (s₂ : ℝ))) *
        |(s₁ : ℝ) * t₂ - (t₁ : ℝ) * s₂| := by
  have hproj (s t : ℤ) : quotient2 d0PlaneCoordinates (embed ![0, s, t]) = ![(s : ℝ), (t : ℝ)] := by
    ext i
    fin_cases i <;> simp [quotient2, d0PlaneCoordinates_apply, embed]
  have hneg (s t : ℤ) : quotient2 d0PlaneCoordinates (embed ![-t, -s, -t]) =
      -![(s : ℝ), (t : ℝ)] := by
    ext i
    fin_cases i <;> simp [quotient2, d0PlaneCoordinates_apply, embed]
  have hPB : quotient2 d0PlaneCoordinates '' hull {0, ![0, s₁, t₁], ![0, s₂, t₂]} =
      convexHull ℝ ({0, ![(s₁ : ℝ), (t₁ : ℝ)], ![(s₂ : ℝ), (t₂ : ℝ)]} : Set R2) := by
    simp only [hull, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
      Set.image_singleton, map_zero]
    rw [LinearMap.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton, map_zero, hproj]
  have hPC : quotient2 d0PlaneCoordinates '' hull {0, ![-t₁, -s₁, -t₁], ![-t₂, -s₂, -t₂]} =
      -convexHull ℝ ({0, ![(s₁ : ℝ), (t₁ : ℝ)], ![(s₂ : ℝ), (t₂ : ℝ)]} : Set R2) := by
    simp only [hull, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
      Set.image_singleton, map_zero]
    rw [LinearMap.image_convexHull, ← convexHull_neg]
    simp only [Set.image_insert_eq, Set.image_singleton, map_zero, hneg,
      Set.neg_insert, Set.neg_singleton, neg_zero]
  have hL : |d0PlaneCoordinates.det| = 1 := by
    norm_num [d0PlaneCoordinates, LinearMap.det_toLin', Matrix.det_fin_three]
  have hu : d0PlaneCoordinates (embed ![1, 0, 0]) = Pi.single 2 1 := by
    rw [d0PlaneCoordinates_apply]
    ext i
    fin_cases i <;> simp [embed]
  have hsmul (r : ℤ) : r • (![1, 0, 0] : Z3) = ![r, 0, 0] := by
    ext i
    fin_cases i <;> simp
  have hm := MV_three_point_segment_opposite_triangles ![1, 0, 0] s₁ s₂
    {0, ![0, s₁, t₁], ![0, s₂, t₂]} {0, ![-t₁, -s₁, -t₁], ![-t₂, -s₂, -t₂]}
    (by simp) (by simp) d0PlaneCoordinates hL hu
    ![(s₁ : ℝ), (t₁ : ℝ)] ![(s₂ : ℝ), (t₂ : ℝ)] hPB hPC
  simp only [characteristicMV, Finset.image_insert, Finset.image_singleton,
    rowImage_zero, d0_plane_rowImage]
  change MV {0, ![-t₁, -s₁, -t₁], ![-t₂, -s₂, -t₂]}
    {0, ![s₁, 0, 0], ![s₂, 0, 0]} {0, ![0, s₁, t₁], ![0, s₂, t₂]} = _
  rw [MV_comm_left, MV_comm_right]
  simpa only [hsmul, Matrix.cons_val_zero, Matrix.cons_val_one] using hm

/-- Exact characteristic mixed volume of a triangle in the exceptional b0
plane, including every degenerate case. -/
theorem b0F_plane_triangle (s₁ t₁ s₂ t₂ : ℤ) :
    characteristicMV b0F {0, ![s₁, t₁, s₁], ![s₂, t₂, s₂]} =
      2 * (max 0 (max (s₁ : ℝ) (s₂ : ℝ)) - min 0 (min (s₁ : ℝ) (s₂ : ℝ))) *
        |(s₁ : ℝ) * t₂ - (t₁ : ℝ) * s₂| := by
  have hproj (s t : ℤ) : quotient2 b0PlaneCoordinates (embed ![0, s, s + t]) =
      ![(s : ℝ), (s : ℝ) + t] := by
    ext i
    fin_cases i <;> simp [quotient2, b0PlaneCoordinates_apply, embed]
  have hneg (s t : ℤ) : quotient2 b0PlaneCoordinates (embed ![-s - t, -s, 0]) =
      -![(s : ℝ), (s : ℝ) + t] := by
    ext i
    fin_cases i <;> simp [quotient2, b0PlaneCoordinates_apply, embed]
    ring
  have hPB : quotient2 b0PlaneCoordinates '' hull {0, ![0, s₁, s₁ + t₁], ![0, s₂, s₂ + t₂]} =
      convexHull ℝ ({0, ![(s₁ : ℝ), (s₁ : ℝ) + t₁], ![(s₂ : ℝ), (s₂ : ℝ) + t₂]} : Set R2) := by
    simp only [hull, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
      Set.image_singleton, map_zero]
    rw [LinearMap.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton, map_zero, hproj]
  have hPC : quotient2 b0PlaneCoordinates '' hull {0, ![-s₁ - t₁, -s₁, 0], ![-s₂ - t₂, -s₂, 0]} =
      -convexHull ℝ ({0, ![(s₁ : ℝ), (s₁ : ℝ) + t₁], ![(s₂ : ℝ), (s₂ : ℝ) + t₂]} : Set R2) := by
    simp only [hull, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
      Set.image_singleton, map_zero]
    rw [LinearMap.image_convexHull, ← convexHull_neg]
    simp only [Set.image_insert_eq, Set.image_singleton, map_zero, hneg,
      Set.neg_insert, Set.neg_singleton, neg_zero]
  have hL : |b0PlaneCoordinates.det| = 1 := by
    norm_num [b0PlaneCoordinates, LinearMap.det_toLin', Matrix.det_fin_three]
  have hu : b0PlaneCoordinates (embed ![1, 0, -1]) = Pi.single 2 1 := by
    rw [b0PlaneCoordinates_apply]
    ext i
    fin_cases i <;> simp [embed]
  have hsmul (r : ℤ) : r • (![1, 0, -1] : Z3) = ![r, 0, -r] := by
    ext i
    fin_cases i <;> simp
  have hd : (s₁ : ℝ) * ((s₂ : ℝ) + t₂) - ((s₁ : ℝ) + t₁) * s₂ =
      (s₁ : ℝ) * t₂ - (t₁ : ℝ) * s₂ := by ring
  have hm := MV_three_point_segment_opposite_triangles ![1, 0, -1] s₁ s₂
    {0, ![0, s₁, s₁ + t₁], ![0, s₂, s₂ + t₂]}
    {0, ![-s₁ - t₁, -s₁, 0], ![-s₂ - t₂, -s₂, 0]}
    (by simp) (by simp) b0PlaneCoordinates hL hu
    ![(s₁ : ℝ), (s₁ : ℝ) + t₁] ![(s₂ : ℝ), (s₂ : ℝ) + t₂] hPB hPC
  simp only [characteristicMV, Finset.image_insert, Finset.image_singleton,
    rowImage_zero, b0_plane_rowImage]
  change MV {0, ![-s₁ - t₁, -s₁, 0], ![-s₂ - t₂, -s₂, 0]}
    {0, ![s₁, 0, -s₁], ![s₂, 0, -s₂]} {0, ![0, s₁, s₁ + t₁], ![0, s₂, s₂ + t₂]} = _
  rw [MV_comm_left, MV_comm_right]
  simpa only [hsmul, Matrix.cons_val_zero, Matrix.cons_val_one, hd] using hm

private theorem triangle_width_det_lower_bound (s₁ t₁ s₂ t₂ : ℤ)
    (hD : s₁ * t₂ - t₁ * s₂ ≠ 0) :
    2 ≤ 2 * (max 0 (max (s₁ : ℝ) (s₂ : ℝ)) - min 0 (min (s₁ : ℝ) (s₂ : ℝ))) *
      |(s₁ : ℝ) * t₂ - (t₁ : ℝ) * s₂| := by
  have hW : 1 ≤ max 0 (max s₁ s₂) - min 0 (min s₁ s₂) := by
    have hmin0 := min_le_left 0 (min s₁ s₂)
    have hmax0 := le_max_left 0 (max s₁ s₂)
    have hmin1 := (min_le_right 0 (min s₁ s₂)).trans (min_le_left s₁ s₂)
    have hmin2 := (min_le_right 0 (min s₁ s₂)).trans (min_le_right s₁ s₂)
    have hmax1 := (le_max_left s₁ s₂).trans (le_max_right 0 (max s₁ s₂))
    have hmax2 := (le_max_right s₁ s₂).trans (le_max_right 0 (max s₁ s₂))
    by_contra! h
    have hs₁ : s₁ = 0 := by omega
    have hs₂ : s₂ = 0 := by omega
    simp [hs₁, hs₂] at hD
  have hDa : (1 : ℤ) ≤ |s₁ * t₂ - t₁ * s₂| := by
    have hp := abs_pos.mpr hD
    omega
  have hWr : (1 : ℝ) ≤ max 0 (max (s₁ : ℝ) (s₂ : ℝ)) - min 0 (min (s₁ : ℝ) (s₂ : ℝ)) := by
    exact_mod_cast hW
  have hDr : (1 : ℝ) ≤ |(s₁ : ℝ) * t₂ - (t₁ : ℝ) * s₂| := by exact_mod_cast hDa
  nlinarith

theorem two_le_d0F_plane_triangle (s₁ t₁ s₂ t₂ : ℤ) (hD : s₁ * t₂ - t₁ * s₂ ≠ 0) :
    2 ≤ characteristicMV d0F {0, ![0, s₁, t₁], ![0, s₂, t₂]} := by
  rw [d0F_plane_triangle]
  exact triangle_width_det_lower_bound s₁ t₁ s₂ t₂ hD

theorem two_le_b0F_plane_triangle (s₁ t₁ s₂ t₂ : ℤ) (hD : s₁ * t₂ - t₁ * s₂ ≠ 0) :
    2 ≤ characteristicMV b0F {0, ![s₁, t₁, s₁], ![s₂, t₂, s₂]} := by
  rw [b0F_plane_triangle]
  exact triangle_width_det_lower_bound s₁ t₁ s₂ t₂ hD

private theorem collinear_of_plane_det_zero (g : R2 →ₗ[ℝ] R3) (a : R3) (u v : R2)
    (hD : u 0 * v 1 - u 1 * v 0 = 0) : Collinear ℝ ({a, a + g u, a + g v} : Set R3) := by
  have hspan : ∃ w : R2, ∃ s t : ℝ, u = s • w ∧ v = t • w := by
    by_cases hu₀ : u 0 = 0
    · by_cases hu₁ : u 1 = 0
      · have hu : u = 0 := by ext i; fin_cases i <;> simp_all
        exact ⟨v, 0, 1, by simp [hu], by simp⟩
      · have hv₀ : v 0 = 0 := by
          have hz : u 1 * v 0 = 0 := by rw [hu₀] at hD; nlinarith
          exact (mul_eq_zero.mp hz).resolve_left hu₁
        refine ⟨u, 1, v 1 / u 1, by simp, ?_⟩
        ext i
        fin_cases i
        · simp [hu₀, hv₀]
        · simp [hu₁]
    · refine ⟨u, 1, v 0 / u 0, by simp, ?_⟩
      ext i
      fin_cases i
      · simp [hu₀]
      · simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
        change v 1 * u 0 = v 0 * u 1
        linear_combination hD
  obtain ⟨w, s, t, rfl, rfl⟩ := hspan
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a, g w, ?_⟩
  rintro x (rfl | rfl | rfl)
  · exact ⟨0, by simp⟩
  · exact ⟨s, by simp [add_comm]⟩
  · exact ⟨t, by simp [add_comm]⟩

private def d0PlaneEmbedding : R2 →ₗ[ℝ] R3 where
  toFun x := ![0, x 0, x 1]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

private def b0PlaneEmbedding : R2 →ₗ[ℝ] R3 where
  toFun x := ![x 0, x 1, x 0]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

private theorem translate_three (p q r : Z3) :
    ({p} : Finset Z3) + {0, q - p, r - p} = {p, q, r} := by
  change Finset.image₂ (· + ·) {p} {0, q - p, r - p} = _
  simp [add_comm p, Finset.insert_comm]

/-- Every noncollinear lattice triangle in a translate of the exceptional
d0 plane has forward characteristic mixed volume at least two. -/
theorem d0F_plane_triple_lower_bound (p q r : Z3)
    (hpq : d0Phi p = d0Phi q) (hpr : d0Phi p = d0Phi r)
    (hline : ¬Collinear ℝ ({embed p, embed q, embed r} : Set R3)) :
    2 ≤ characteristicMV d0F {p, q, r} := by
  have hq : q - p = ![0, q 1 - p 1, q 2 - p 2] := by
    ext i
    fin_cases i
    · change q 0 - p 0 = 0
      change p 0 = q 0 at hpq
      omega
    · rfl
    · rfl
  have hr : r - p = ![0, r 1 - p 1, r 2 - p 2] := by
    ext i
    fin_cases i
    · change r 0 - p 0 = 0
      change p 0 = r 0 at hpr
      omega
    · rfl
    · rfl
  have hD : (q 1 - p 1) * (r 2 - p 2) - (q 2 - p 2) * (r 1 - p 1) ≠ 0 := by
    intro hz
    let u : R2 := ![((q 1 - p 1 : ℤ) : ℝ), ((q 2 - p 2 : ℤ) : ℝ)]
    let v : R2 := ![((r 1 - p 1 : ℤ) : ℝ), ((r 2 - p 2 : ℤ) : ℝ)]
    have hgq : d0PlaneEmbedding u = embed (q - p) := by
      rw [hq]
      ext i
      fin_cases i <;> simp [d0PlaneEmbedding, u, embed]
    have hgr : d0PlaneEmbedding v = embed (r - p) := by
      rw [hr]
      ext i
      fin_cases i <;> simp [d0PlaneEmbedding, v, embed]
    have hzR : u 0 * v 1 - u 1 * v 0 = 0 := by
      dsimp [u, v]
      exact_mod_cast hz
    have hc := collinear_of_plane_det_zero d0PlaneEmbedding (embed p) u v hzR
    have hq' : embed p + d0PlaneEmbedding u = embed q := by rw [hgq, map_sub]; abel
    have hr' : embed p + d0PlaneEmbedding v = embed r := by rw [hgr, map_sub]; abel
    rw [hq', hr'] at hc
    exact hline hc
  rw [← translate_three p q r, characteristicMV_translate, hq, hr]
  exact two_le_d0F_plane_triangle _ _ _ _ hD

/-- Every noncollinear lattice triangle in a translate of the exceptional
b0 plane has forward characteristic mixed volume at least two. -/
theorem b0F_plane_triple_lower_bound (p q r : Z3)
    (hpq : b0Phi p = b0Phi q) (hpr : b0Phi p = b0Phi r)
    (hline : ¬Collinear ℝ ({embed p, embed q, embed r} : Set R3)) :
    2 ≤ characteristicMV b0F {p, q, r} := by
  have hq : q - p = ![q 0 - p 0, q 1 - p 1, q 0 - p 0] := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · change q 2 - p 2 = q 0 - p 0
      change p 0 - p 2 = q 0 - q 2 at hpq
      omega
  have hr : r - p = ![r 0 - p 0, r 1 - p 1, r 0 - p 0] := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · change r 2 - p 2 = r 0 - p 0
      change p 0 - p 2 = r 0 - r 2 at hpr
      omega
  have hD : (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) ≠ 0 := by
    intro hz
    let u : R2 := ![((q 0 - p 0 : ℤ) : ℝ), ((q 1 - p 1 : ℤ) : ℝ)]
    let v : R2 := ![((r 0 - p 0 : ℤ) : ℝ), ((r 1 - p 1 : ℤ) : ℝ)]
    have hgq : b0PlaneEmbedding u = embed (q - p) := by
      rw [hq]
      ext i
      fin_cases i <;> simp [b0PlaneEmbedding, u, embed]
    have hgr : b0PlaneEmbedding v = embed (r - p) := by
      rw [hr]
      ext i
      fin_cases i <;> simp [b0PlaneEmbedding, v, embed]
    have hzR : u 0 * v 1 - u 1 * v 0 = 0 := by
      dsimp [u, v]
      exact_mod_cast hz
    have hc := collinear_of_plane_det_zero b0PlaneEmbedding (embed p) u v hzR
    have hq' : embed p + b0PlaneEmbedding u = embed q := by rw [hgq, map_sub]; abel
    have hr' : embed p + b0PlaneEmbedding v = embed r := by rw [hgr, map_sub]; abel
    rw [hq', hr'] at hc
    exact hline hc
  rw [← translate_three p q r, characteristicMV_translate, hq, hr]
  exact two_le_b0F_plane_triangle _ _ _ _ hD

end IntegrableSystems.Simplex.TetrahedronPolytopes
