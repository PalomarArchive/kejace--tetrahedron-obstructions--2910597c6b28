module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.Segments

/-! Semantic mixed volumes of the three character images. -/

@[expose] public section

noncomputable section
namespace IntegrableSystems.Simplex.TetrahedronPolytopes

/-- Apply the three character maps before taking semantic mixed volume. -/
def characteristicMV (B : Fin 3 → Mat3) (A : Finset Z3) : ℝ :=
  MV (A.image (rowImage (B 0))) (A.image (rowImage (B 1))) (A.image (rowImage (B 2)))

theorem image_latticeSegment (B : Mat3) (u : Z3) :
    (latticeSegment u).image (rowImage B) = latticeSegment (rowImage B u) := by
  simp [latticeSegment, rowImage]

theorem segmentDet_eq_detRows (B : Fin 3 → Mat3) (u : Z3) :
    segmentDet B u = detRows (rowImage (B 0) u) (rowImage (B 1) u) (rowImage (B 2) u) := by
  unfold segmentDet detRows
  congr 1
  ext i j
  fin_cases i <;> rfl

/-- Character images of a source segment have the genuine determinant value. -/
theorem characteristicMV_segment (B : Fin 3 → Mat3) (u : Z3) :
    characteristicMV B (latticeSegment u) = |(segmentDet B u : ℝ)| := by
  simp only [characteristicMV, image_latticeSegment, MV_segments, segmentDet_eq_detRows]

theorem d0F_characteristicMV_segment (i j k : ℤ) :
    characteristicMV d0F (latticeSegment ![i, j, k]) = |((-i * j * (i + j) : ℤ) : ℝ)| := by
  rw [characteristicMV_segment, d0F_segmentDet]

theorem d0R_characteristicMV_segment (i j k : ℤ) :
    characteristicMV d0R (latticeSegment ![i, j, k]) = |((i * k * (i + k) : ℤ) : ℝ)| := by
  rw [characteristicMV_segment, d0R_segmentDet]

theorem b0F_characteristicMV_segment (i j k : ℤ) :
    characteristicMV b0F (latticeSegment ![i, j, k]) = |((-i * k * (i - k) : ℤ) : ℝ)| := by
  rw [characteristicMV_segment, b0F_segmentDet]

theorem b0R_characteristicMV_segment (i j k : ℤ) :
    characteristicMV b0R (latticeSegment ![i, j, k]) = |((-(i + j) * (i - k) * (j + k) : ℤ) : ℝ)| := by
  rw [characteristicMV_segment, b0R_segmentDet]

end IntegrableSystems.Simplex.TetrahedronPolytopes
