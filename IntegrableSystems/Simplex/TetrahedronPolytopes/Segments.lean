module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.MixedVolume3

/-! The genuine three-segment formula, via Lebesgue volumes of parallelepipeds. -/

@[expose] public section

noncomputable section
open scoped Pointwise
open MeasureTheory
namespace IntegrableSystems.Simplex.TetrahedronPolytopes

theorem parallelepiped_volume (v : Fin 3 → R3) :
    (volume (parallelepiped v)).toReal = |(Matrix.of v).det| := by
  have hb : (Pi.basisFun ℝ (Fin 3)).addHaar = volume := by
    rw [Module.Basis.addHaar_def, Module.Basis.parallelepiped_basisFun,
      addHaarMeasure_eq_volume_pi]
  rw [← hb, Measure.addHaar_parallelepiped, Pi.basisFun_det_apply,
    ENNReal.toReal_ofReal (abs_nonneg _)]

def latticeSegment (u : Z3) : Finset Z3 := {0, u}

theorem hull_latticeSegment (u : Z3) :
    hull (latticeSegment u) = segment ℝ 0 (embed u) := by
  simp [hull, latticeSegment, convexHull_pair]

theorem hull_three_segments (u v w : Z3) :
    hull (latticeSegment u + latticeSegment v + latticeSegment w) =
      parallelepiped ![embed u, embed v, embed w] := by
  simp [hull_add, hull_latticeSegment, parallelepiped_eq_sum_segment,
    Fin.sum_univ_succ, add_assoc]

theorem detRows_embed (u v w : Z3) :
    (Matrix.of ![embed u, embed v, embed w]).det = (detRows u v w : ℝ) := by
  unfold detRows
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp [embed]

theorem supportVolume_three_segments (u v w : Z3) :
    supportVolume (latticeSegment u + latticeSegment v + latticeSegment w) =
      |(detRows u v w : ℝ)| := by
  rw [supportVolume, hull_three_segments, parallelepiped_volume, detRows_embed]

@[simp] theorem latticeSegment_zero : latticeSegment 0 = 0 := by
  simp [latticeSegment, Finset.singleton_zero]

theorem supportVolume_two_segments (u v : Z3) :
    supportVolume (latticeSegment u + latticeSegment v) = 0 := by
  simpa [detRows, Matrix.det_fin_three]
    using supportVolume_three_segments u v 0

theorem supportVolume_latticeSegment (u : Z3) :
    supportVolume (latticeSegment u) = 0 := by
  simpa only [latticeSegment_zero, add_zero] using supportVolume_two_segments u 0

@[simp] theorem latticeSegment_ne_empty (u : Z3) : latticeSegment u ≠ ∅ := by
  simp [latticeSegment]

/-- The segment formula for the semantic Lebesgue-volume polarization,
including all rank-deficient cases. -/
theorem MV_segments (u v w : Z3) :
    MV (latticeSegment u) (latticeSegment v) (latticeSegment w) =
      |(detRows u v w : ℝ)| := by
  simp only [MV, latticeSegment_ne_empty, or_self, ite_false,
    supportVolume_three_segments, supportVolume_two_segments,
    supportVolume_latticeSegment, sub_zero, add_zero]

end IntegrableSystems.Simplex.TetrahedronPolytopes
