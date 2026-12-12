module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.Segments

/-! Lebesgue volume of lattice tetrahedra, using a triangulation of the unit cube. -/

@[expose] public section

noncomputable section
open scoped Pointwise
open MeasureTheory
namespace IntegrableSystems.Simplex.TetrahedronPolytopes

private def chamber (p : Equiv.Perm (Fin 3)) : Set R3 :=
  {x | 0 ≤ x (p 0) ∧ x (p 0) ≤ x (p 1) ∧ x (p 1) ≤ x (p 2) ∧ x (p 2) ≤ 1}

private theorem chamber_measurable (p : Equiv.Perm (Fin 3)) :
    MeasurableSet (chamber p) := by
  exact (isClosed_le continuous_const (continuous_apply (p 0))).measurableSet.inter
    ((isClosed_le (continuous_apply (p 0)) (continuous_apply (p 1))).measurableSet.inter
      ((isClosed_le (continuous_apply (p 1)) (continuous_apply (p 2))).measurableSet.inter
        (isClosed_le (continuous_apply (p 2)) continuous_const).measurableSet))

private theorem chamber_volume (p : Equiv.Perm (Fin 3)) :
    volume (chamber p) = volume (chamber (Equiv.refl _)) := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) p.symm).measure_preimage
    (chamber_measurable (Equiv.refl _)).nullMeasurableSet
  simpa [chamber, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply] using h

private def chamberPerm (k : Fin 6) : Equiv.Perm (Fin 3) where
  toFun := ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]] k
  invFun := ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![2, 0, 1], ![1, 2, 0], ![2, 1, 0]] k
  left_inv := by fin_cases k <;> decide
  right_inv := by fin_cases k <;> decide

private theorem coordinateEquality_volume (i j : Fin 3) (hij : i ≠ j) :
    volume {x : R3 | x i = x j} = 0 := by
  have hk : ((LinearMap.proj i : R3 →ₗ[ℝ] ℝ) - LinearMap.proj j).ker ≠ ⊤ := by
    intro h
    have hm : Pi.single i (1 : ℝ) ∈
        ((LinearMap.proj i : R3 →ₗ[ℝ] ℝ) - LinearMap.proj j).ker := by rw [h]; trivial
    simp [LinearMap.mem_ker, Ne.symm hij] at hm
  convert (Measure.addHaar_submodule volume
    ((LinearMap.proj i : R3 →ₗ[ℝ] ℝ) - LinearMap.proj j).ker hk) using 1
  congr 1
  ext x
  simp [LinearMap.mem_ker, sub_eq_zero]

private theorem chambers_cover_cube :
    (⋃ k : Fin 6, chamber (chamberPerm k)) = Set.Icc (0 : R3) 1 := by
  ext x
  simp [chamber, chamberPerm, Fin.exists_fin_succ, Fin.forall_fin_succ, Set.mem_Icc, Pi.le_def]
  grind

private theorem chambers_aedisjoint :
    Pairwise (fun i j : Fin 6 => AEDisjoint (volume : Measure R3)
      (chamber (chamberPerm i)) (chamber (chamberPerm j))) := by
  intro i j hij
  apply measure_mono_null (t := {x : R3 | x 0 = x 1} ∪
    {x : R3 | x 0 = x 2} ∪ {x : R3 | x 1 = x 2})
  · intro x hx
    fin_cases i <;> fin_cases j <;>
      simp [chamber, chamberPerm] at hx hij ⊢ <;> grind
  · exact measure_union_null
      (measure_union_null (coordinateEquality_volume 0 1 (by decide))
        (coordinateEquality_volume 0 2 (by decide)))
      (coordinateEquality_volume 1 2 (by decide))

private theorem standard_chamber_volume :
    (volume (chamber (Equiv.refl _))).toReal = 1 / 6 := by
  have hs := measure_iUnion₀ chambers_aedisjoint
    (fun k => (chamber_measurable (chamberPerm k)).nullMeasurableSet)
  simp_rw [chamber_volume] at hs
  rw [chambers_cover_cube] at hs
  have hr := congrArg ENNReal.toReal hs
  norm_num [Real.volume_Icc_pi, tsum_fintype, ENNReal.toReal_mul] at hr
  linarith

private theorem chamber_convex (p : Equiv.Perm (Fin 3)) : Convex ℝ (chamber p) := by
  intro x hx y hy a b ha hb hab
  simp only [chamber, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
    add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.1 hb),
    add_le_add (mul_le_mul_of_nonneg_left hx.2.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.2.1 hb),
    by nlinarith [mul_le_mul_of_nonneg_left hx.2.2.2 ha,
      mul_le_mul_of_nonneg_left hy.2.2.2 hb]⟩

private def chamberVertices : Fin 4 → R3 :=
  ![0, ![0, 0, 1], ![0, 1, 1], ![1, 1, 1]]

private theorem chamber_eq_convexHull :
    chamber (Equiv.refl _) = convexHull ℝ (Set.range chamberVertices) := by
  apply Set.Subset.antisymm
  · intro x hx
    rcases hx with ⟨h0, h01, h12, h2⟩
    simp only [Equiv.refl_apply] at h0 h01 h12 h2
    apply mem_convexHull_of_exists_fintype
      ![1 - x 2, x 2 - x 1, x 1 - x 0, x 0] chamberVertices
    · intro i
      fin_cases i <;> dsimp <;> linarith
    · simp [Fin.sum_univ_succ]
    · intro i
      exact Set.mem_range_self i
    · ext i
      fin_cases i <;> simp [chamberVertices, Fin.sum_univ_succ]
  · apply convexHull_min _ (chamber_convex _)
    rintro x ⟨i, rfl⟩
    fin_cases i <;> norm_num [chamberVertices, chamber]

private def realSimplex (u v w : R3) : Set R3 := convexHull ℝ {0, u, v, w}

private theorem realSimplex_image (f : R3 →ₗ[ℝ] R3) (u v w : R3) :
    f '' realSimplex u v w = realSimplex (f u) (f v) (f w) := by
  simp [realSimplex, LinearMap.image_convexHull, Set.image_insert_eq]

private def standardSimplex : Set R3 :=
  realSimplex (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)

private theorem standardSimplex_image (u v w : R3) :
    Matrix.toLin' (Matrix.of ![u, v, w]).transpose '' standardSimplex = realSimplex u v w := by
  rw [standardSimplex, realSimplex_image]
  congr 1 <;> ext i <;>
    simp [Matrix.toLin'_apply, Matrix.col]

private theorem chamber_eq_realSimplex :
    chamber (Equiv.refl _) = realSimplex ![0, 0, 1] ![0, 1, 1] ![1, 1, 1] := by
  have hv : Set.range chamberVertices =
      ({0, ![0, 0, 1], ![0, 1, 1], ![1, 1, 1]} : Set R3) := by
    ext x
    simp [chamberVertices, or_comm, or_left_comm, or_assoc]
  rw [chamber_eq_convexHull, hv]
  rfl

private theorem standardSimplex_volume : (volume standardSimplex).toReal = 1 / 6 := by
  have h := Measure.addHaar_image_linearMap volume
    (Matrix.toLin' (Matrix.of ![(![0, 0, 1] : R3), ![0, 1, 1], ![1, 1, 1]]).transpose)
    standardSimplex
  rw [standardSimplex_image, ← chamber_eq_realSimplex] at h
  norm_num [LinearMap.det_toLin', Matrix.det_transpose, Matrix.det_fin_three] at h
  rw [← h]
  exact standard_chamber_volume

private theorem realSimplex_volume (u v w : R3) :
    (volume (realSimplex u v w)).toReal = |(Matrix.of ![u, v, w]).det| / 6 := by
  have h := Measure.addHaar_image_linearMap volume
    (Matrix.toLin' (Matrix.of ![u, v, w]).transpose) standardSimplex
  rw [standardSimplex_image] at h
  have hr := congrArg ENNReal.toReal h
  simpa only [LinearMap.det_toLin', Matrix.det_transpose, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), standardSimplex_volume, div_eq_mul_inv, one_mul] using hr

/-- The actual product Lebesgue volume of a tetrahedron, including degenerate cases. -/
theorem volume_tetrahedron_zero (u v w : R3) :
    (volume (convexHull ℝ ({0, u, v, w} : Set R3))).toReal =
      |(Matrix.of ![u, v, w]).det| / 6 :=
  realSimplex_volume u v w

/-- Ordinary volume of a lattice tetrahedron with one vertex at the origin. -/
theorem supportVolume_tetrahedron_zero (u v w : Z3) :
    supportVolume {0, u, v, w} = |(detRows u v w : ℝ)| / 6 := by
  simpa [supportVolume, hull, realSimplex, detRows_embed] using
    realSimplex_volume (embed u) (embed v) (embed w)

private theorem translate_tetrahedron (p u v w : Z3) :
    ({p} : Finset Z3) + {0, u - p, v - p, w - p} = {p, u, v, w} := by
  change Finset.image₂ (· + ·) {p} {0, u - p, v - p, w - p} = _
  simp [add_comm p, Finset.insert_comm]

/-- Ordinary Lebesgue volume of any lattice tetrahedron. -/
theorem supportVolume_tetrahedron (p u v w : Z3) :
    supportVolume {p, u, v, w} = |(detRows (u - p) (v - p) (w - p) : ℝ)| / 6 := by
  rw [← translate_tetrahedron p u v w, supportVolume_translate,
    supportVolume_tetrahedron_zero]

/-- The semantic mixed-volume self-value is the absolute edge determinant. -/
theorem MV_tetrahedron (p u v w : Z3) :
    MV {p, u, v, w} {p, u, v, w} {p, u, v, w} =
      |(detRows (u - p) (v - p) (w - p) : ℝ)| := by
  rw [MV_self, supportVolume_tetrahedron]
  ring

/-- A unimodular lattice simplex has semantic mixed-volume self-value one. -/
theorem MV_unimodular_simplex (p u v w : Z3)
    (hdet : |detRows (u - p) (v - p) (w - p)| = 1) :
    MV {p, u, v, w} {p, u, v, w} {p, u, v, w} = 1 := by
  rw [MV_tetrahedron]
  exact_mod_cast hdet

end IntegrableSystems.Simplex.TetrahedronPolytopes
