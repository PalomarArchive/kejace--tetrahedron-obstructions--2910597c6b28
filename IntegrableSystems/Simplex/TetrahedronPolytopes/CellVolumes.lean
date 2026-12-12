module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.SimplexVolume

/-! Genuine Lebesgue volumes of the simplex product cells in dimension three. -/

@[expose] public section

noncomputable section
open scoped Pointwise
open MeasureTheory
namespace IntegrableSystems.Simplex.TetrahedronPolytopes

private def orderPrism : Set R3 :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}

private def reversePrism : Set R3 :=
  {x | 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}

private theorem orderPrism_measurable : MeasurableSet orderPrism := by
  exact (isClosed_le continuous_const (continuous_apply 0)).measurableSet.inter
    ((isClosed_le (continuous_apply 0) (continuous_apply 1)).measurableSet.inter
      ((isClosed_le (continuous_apply 1) continuous_const).measurableSet.inter
        ((isClosed_le continuous_const (continuous_apply 2)).measurableSet.inter
          (isClosed_le (continuous_apply 2) continuous_const).measurableSet)))

private theorem reversePrism_measurable : MeasurableSet reversePrism := by
  exact (isClosed_le continuous_const (continuous_apply 1)).measurableSet.inter
    ((isClosed_le (continuous_apply 1) (continuous_apply 0)).measurableSet.inter
      ((isClosed_le (continuous_apply 0) continuous_const).measurableSet.inter
        ((isClosed_le continuous_const (continuous_apply 2)).measurableSet.inter
          (isClosed_le (continuous_apply 2) continuous_const).measurableSet)))

private theorem prisms_cover_cube :
    orderPrism ∪ reversePrism = Set.Icc (0 : R3) 1 := by
  ext x
  simp [orderPrism, reversePrism, Set.mem_Icc, Pi.le_def, Fin.forall_fin_succ]
  grind

private theorem prisms_volume_eq : volume reversePrism = volume orderPrism := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ)
    (Equiv.swap 0 1)).measure_preimage orderPrism_measurable.nullMeasurableSet
  simpa [orderPrism, reversePrism, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply, Equiv.swap_apply_def] using h

private theorem coordinateDiagonal_volume : volume {x : R3 | x 0 = x 1} = 0 := by
  have hk : ((LinearMap.proj 0 : R3 →ₗ[ℝ] ℝ) - LinearMap.proj 1).ker ≠ ⊤ := by
    intro h
    have hm : (![1, 0, 0] : R3) ∈
        ((LinearMap.proj 0 : R3 →ₗ[ℝ] ℝ) - LinearMap.proj 1).ker := by rw [h]; trivial
    norm_num [LinearMap.mem_ker] at hm
  convert (Measure.addHaar_submodule volume
    ((LinearMap.proj 0 : R3 →ₗ[ℝ] ℝ) - LinearMap.proj 1).ker hk) using 1
  congr 1
  ext x
  simp [LinearMap.mem_ker, sub_eq_zero]

private theorem prisms_aedisjoint : AEDisjoint volume orderPrism reversePrism := by
  apply measure_mono_null (t := {x : R3 | x 0 = x 1})
  · intro x hx
    exact le_antisymm hx.1.2.1 hx.2.2.1
  · exact coordinateDiagonal_volume

private theorem orderPrism_volume : (volume orderPrism).toReal = 1 / 2 := by
  have h := measure_union₀ reversePrism_measurable.nullMeasurableSet prisms_aedisjoint
  rw [prisms_cover_cube, prisms_volume_eq, ← two_mul] at h
  have hr := congrArg ENNReal.toReal h
  norm_num [Real.volume_Icc_pi, ENNReal.toReal_mul] at hr
  linarith

private def orderTriangle : Set R3 :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 2 = 0}

private theorem orderTriangle_convex : Convex ℝ orderTriangle := by
  intro x hx y hy a b ha hb hab
  simp only [orderTriangle, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
    add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.1 hb),
    by nlinarith [mul_le_mul_of_nonneg_left hx.2.2.1 ha,
      mul_le_mul_of_nonneg_left hy.2.2.1 hb], by simp [hx.2.2.2, hy.2.2.2]⟩

private theorem orderTriangle_eq :
    convexHull ℝ ({0, ![0, 1, 0], ![1, 1, 0]} : Set R3) = orderTriangle := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ orderTriangle_convex
    intro x hx
    rcases hx with rfl | rfl | rfl <;> norm_num [orderTriangle]
  · intro x hx
    rcases hx with ⟨h0, h01, h1, h2⟩
    apply mem_convexHull_of_exists_fintype
      ![1 - x 1, x 1 - x 0, x 0] ![0, ![0, 1, 0], ![1, 1, 0]]
    · intro i
      fin_cases i <;> dsimp <;> linarith
    · simp [Fin.sum_univ_succ]
    · intro i
      fin_cases i <;> simp
    · ext i
      fin_cases i <;> simp [Fin.sum_univ_succ, h2]

private theorem verticalSegment_eq :
    segment ℝ (0 : R3) ![0, 0, 1] = {x : R3 | x 0 = 0 ∧ x 1 = 0 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1} := by
  rw [segment_eq_image]
  simp only [smul_zero, zero_add]
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    simpa using ht
  · rintro ⟨h0, h1, hlo, hhi⟩
    refine ⟨x 2, ⟨hlo, hhi⟩, ?_⟩
    ext i
    fin_cases i <;> simp [h0, h1]

private def realPrism (u v w : R3) : Set R3 :=
  convexHull ℝ {0, u, v} + convexHull ℝ {0, w}

private theorem orderPrism_eq :
    orderPrism = realPrism ![0, 1, 0] ![1, 1, 0] ![0, 0, 1] := by
  rw [realPrism, orderTriangle_eq, convexHull_pair, verticalSegment_eq]
  ext x
  constructor
  · intro hx
    refine ⟨![x 0, x 1, 0], ?_, ![0, 0, x 2], ?_, ?_⟩
    · exact ⟨hx.1, hx.2.1, hx.2.2.1, rfl⟩
    · exact ⟨rfl, rfl, hx.2.2.2⟩
    · ext i
      fin_cases i <;> simp
  · rintro ⟨y, hy, z, hz, rfl⟩
    rcases hy with ⟨h0, h01, h1, h2⟩
    rcases hz with ⟨hz0, hz1, hzlo, hzhi⟩
    simpa [orderPrism, hz0, hz1, h2] using ⟨h0, h01, h1, hzlo, hzhi⟩

private theorem realPrism_image (f : R3 →ₗ[ℝ] R3) (u v w : R3) :
    f '' realPrism u v w = realPrism (f u) (f v) (f w) := by
  have hs : f '' segment ℝ 0 w = segment ℝ 0 (f w) := by
    simpa using image_segment ℝ f.toAffineMap (0 : R3) w
  simp [realPrism, Set.image_add, LinearMap.image_convexHull, Set.image_insert_eq, hs]

private def standardPrism : Set R3 :=
  realPrism (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)

private theorem standardPrism_image (u v w : R3) :
    Matrix.toLin' (Matrix.of ![u, v, w]).transpose '' standardPrism = realPrism u v w := by
  rw [standardPrism, realPrism_image]
  congr 1 <;> ext i <;> simp [Matrix.toLin'_apply, Matrix.col]

private theorem standardPrism_volume : (volume standardPrism).toReal = 1 / 2 := by
  have h := Measure.addHaar_image_linearMap volume
    (Matrix.toLin' (Matrix.of ![(![0, 1, 0] : R3), ![1, 1, 0], ![0, 0, 1]]).transpose)
    standardPrism
  rw [standardPrism_image, ← orderPrism_eq] at h
  norm_num [LinearMap.det_toLin', Matrix.det_transpose, Matrix.det_fin_three] at h
  rw [← h]
  exact orderPrism_volume

private theorem realPrism_volume (u v w : R3) :
    (volume (realPrism u v w)).toReal = |(Matrix.of ![u, v, w]).det| / 2 := by
  have h := Measure.addHaar_image_linearMap volume
    (Matrix.toLin' (Matrix.of ![u, v, w]).transpose) standardPrism
  rw [standardPrism_image] at h
  have hr := congrArg ENNReal.toReal h
  simpa only [LinearMap.det_toLin', Matrix.det_transpose, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), standardPrism_volume, div_eq_mul_inv, one_mul] using hr

/-- The triangle-by-segment cell volume, with genuine product Lebesgue measure.
No independence hypothesis is required; singular cells have volume zero. -/
theorem volume_triangle_prism (u v w : R3) :
    (volume (convexHull ℝ ({0, u, v} : Set R3) + segment ℝ 0 w)).toReal =
      |(Matrix.of ![u, v, w]).det| / 2 := by
  simpa [realPrism] using realPrism_volume u v w

/-- The three-segment cell volume, including all rank-deficient cases. -/
theorem volume_three_segments (u v w : R3) :
    (volume (segment ℝ 0 u + segment ℝ 0 v + segment ℝ 0 w)).toReal =
      |(Matrix.of ![u, v, w]).det| := by
  simpa [parallelepiped_eq_sum_segment, Fin.sum_univ_succ, add_assoc] using
    parallelepiped_volume ![u, v, w]

private theorem determinant_smul_rows (u v w : R3) (a b c : ℝ) :
    (Matrix.of ![a • u, b • v, c • w]).det =
      a * b * c * (Matrix.of ![u, v, w]).det := by
  simp [Matrix.det_fin_three]
  ring

/-- Independent scaling of the triangle and segment gives degrees two and one. -/
theorem volume_triangle_prism_scaled (u v w : R3) (a b : ℝ) :
    (volume (convexHull ℝ ({0, a • u, a • v} : Set R3) + segment ℝ 0 (b • w))).toReal =
      |a| ^ 2 * |b| * |(Matrix.of ![u, v, w]).det| / 2 := by
  rw [volume_triangle_prism, determinant_smul_rows]
  simp only [abs_mul]
  ring

/-- Independent scaling of the three segment summands gives one degree in each. -/
theorem volume_three_segments_scaled (u v w : R3) (a b c : ℝ) :
    (volume (segment ℝ 0 (a • u) + segment ℝ 0 (b • v) + segment ℝ 0 (c • w))).toReal =
      |a| * |b| * |c| * |(Matrix.of ![u, v, w]).det| := by
  rw [volume_three_segments, determinant_smul_rows]
  simp only [abs_mul]

/-- The tetrahedral fine cell is cubic in its single summand scale. -/
theorem volume_tetrahedron_scaled (u v w : R3) (a : ℝ) :
    (volume (convexHull ℝ ({0, a • u, a • v, a • w} : Set R3))).toReal =
      |a| ^ 3 * |(Matrix.of ![u, v, w]).det| / 6 := by
  rw [volume_tetrahedron_zero, determinant_smul_rows]
  simp only [abs_mul]
  ring

end IntegrableSystems.Simplex.TetrahedronPolytopes
