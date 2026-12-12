module

public import IntegrableSystems.Simplex.TrackT.SelectedDSlaving
public import IntegrableSystems.Simplex.TrackT.LocalTetrahedronEmbedding

/-!
# A singularity obstruction for any shared realization of the selected D map

The selected D map erases the first scalar coordinate of its second input.
Cancellation of three invertible input factors then forces a shared generator
to erase that coordinate too. The coefficient ring need not be the label field.
This concerns the prescribed local-tetrahedron embeddings, with no matrix-shape
assumption. It does not exclude singular generators or settle F-ORIGIN.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.SelectedDRealization

open LocalTetrahedron3x3 LocalTetrahedronEmbedding SelectedDSlaving

variable {K F : Type*} [Field K] [CommRing F]

/-- Existence of the literal local relation on the original selected D chart. -/
def Realizes (L : (Fin 3 → K) → Matrix (Fin 3) (Fin 3) F) : Prop :=
  ∀ q, Regular q → LocalEquation L q.1 q.2.1 q.2.2.1 q.2.2.2
    (map q).1 (map q).2.1 (map q).2.2.1 (map q).2.2.2

/-- A line of second inputs entirely inside the original rational chart. -/
def erasedLine (a : K) : Fin 3 → K := ![a, 1, 1]

/-- The selected output is independent of the first coordinate of its second input. -/
theorem map_erasedLine (x z t : Fin 3 → K) (a b : K) :
    map (x, erasedLine a, z, t) = map (x, erasedLine b, z, t) := by
  simp [map, erasedLine]

/-- One invertible block with nonzero third label coordinate collapses the erased line. -/
theorem eq_erasedLine_of_isUnit (L : (Fin 3 → K) → Matrix (Fin 3) (Fin 3) F)
    (hL : Realizes L) (p : Fin 3 → K) (hp : p 2 ≠ 0) (hu : IsUnit (L p)) (a b : K) :
    L (erasedLine a) = L (erasedLine b) := by
  have ha := hL (p, erasedLine a, p, p) (by simp [Regular, erasedLine, hp])
  have hb := hL (p, erasedLine b, p, p) (by simp [Regular, erasedLine, hp])
  dsimp only [LocalEquation] at ha hb
  rw [map_erasedLine p p p a b] at ha
  exact cancel_second _ _ _ _ _ hu hu hu (ha.symm.trans hb)

/-- Merely distinguishing two points on the erased line forces singular blocks. -/
theorem not_isUnit_of_separates (L : (Fin 3 → K) → Matrix (Fin 3) (Fin 3) F)
    (hL : Realizes L) (a b : K) (hab : L (erasedLine a) ≠ L (erasedLine b))
    (p : Fin 3 → K) (hp : p 2 ≠ 0) : ¬ IsUnit (L p) :=
  fun hu ↦ hab (eq_erasedLine_of_isUnit L hL p hp hu a b)

/-- Faithfulness excludes every invertible block on the third-coordinate chart. -/
theorem not_isUnit_of_injective (L : (Fin 3 → K) → Matrix (Fin 3) (Fin 3) F)
    (hL : Realizes L) (hi : Function.Injective L) (p : Fin 3 → K) (hp : p 2 ≠ 0) :
    ¬ IsUnit (L p) := by
  apply not_isUnit_of_separates L hL 0 1 _ p hp
  intro he
  exact zero_ne_one (congrFun (hi he) 0)

/-- A raw local iff, with no supplements and every candidate output allowed. -/
def UniqueRealizes (L : (Fin 3 → K) → Matrix (Fin 3) (Fin 3) F) : Prop :=
  ∀ q, Regular q → ∀ o, LocalEquation L q.1 q.2.1 q.2.2.1 q.2.2.2
    o.1 o.2.1 o.2.2.1 o.2.2.2 ↔ o = map q

/-- Raw unique realization includes existence on the same original chart. -/
theorem UniqueRealizes.realizes {L : (Fin 3 → K) → Matrix (Fin 3) (Fin 3) F}
    (h : UniqueRealizes L) : Realizes L := fun q hq ↦ (h q hq (map q)).mpr rfl

/-- Since the first output is the arbitrary first input, raw uniqueness forces faithfulness. -/
theorem UniqueRealizes.injective {L : (Fin 3 → K) → Matrix (Fin 3) (Fin 3) F}
    (h : UniqueRealizes L) : Function.Injective L := by
  intro x x' he
  have hq : Regular (x, 1, 1, 1) := by simp [Regular]
  have hm := h.realizes (x, 1, 1, 1) hq
  have hc : LocalEquation L x 1 1 1 x' (map (x, 1, 1, 1)).2.1
      (map (x, 1, 1, 1)).2.2.1 (map (x, 1, 1, 1)).2.2.2 := by
    unfold LocalEquation
    rw [← he]
    exact hm
  have ho := (h (x, 1, 1, 1) hq (x', (map (x, 1, 1, 1)).2)).mp hc
  exact (congrArg Prod.fst ho).symm

/-- The published singular generator is faithful and satisfies local existence. -/
theorem shapeD_faithful : Realizes (shapeD (K := K)) ∧ Function.Injective (shapeD (K := K)) := by
  refine ⟨SelectedDSlaving.localEquation, ?_⟩
  intro x y h
  funext i
  fin_cases i
  · exact congrArg (fun M ↦ M 1 0) h
  · exact congrArg (fun M ↦ M 2 1) h
  · exact congrArg (fun M ↦ M 2 2) h

/-- The published control has zero determinant at every label. -/
theorem shapeD_singular (p : Fin 3 → K) : (shapeD p).det = 0 := by
  simp [shapeD, Matrix.det_fin_three]

/-- Without faithfulness, the constant identity family satisfies local existence. -/
theorem constant_realizes : Realizes (fun _ : Fin 3 → K ↦ (1 : Matrix (Fin 3) (Fin 3) F)) := by
  intro q hq
  change embed 0 1 * embed 1 1 * embed 2 1 * embed 3 1 =
    embed 3 1 * embed 2 1 * embed 1 1 * embed 0 1
  simp only [embed_one, one_mul]

section FieldCoefficients

variable {E : Type*} [Field E]

/-- Separation of two erased-line labels forces zero determinant on the regular chart. -/
theorem det_eq_zero_of_separates (L : (Fin 3 → K) → Matrix (Fin 3) (Fin 3) E)
    (hL : Realizes L) (a b : K) (hab : L (erasedLine a) ≠ L (erasedLine b))
    (p : Fin 3 → K) (hp : p 2 ≠ 0) : (L p).det = 0 := by
  by_contra hd
  exact not_isUnit_of_separates L hL a b hab p hp
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))

/-- Any faithful shared three-by-three generator is singular wherever the third label is nonzero. -/
theorem det_eq_zero_of_injective (L : (Fin 3 → K) → Matrix (Fin 3) (Fin 3) E)
    (hL : Realizes L) (hi : Function.Injective L) (p : Fin 3 → K) (hp : p 2 ≠ 0) :
    (L p).det = 0 := by
  by_contra hd
  exact not_isUnit_of_injective L hL hi p hp
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))

/-- Raw local uniqueness supplies the faithfulness needed for the same obstruction. -/
theorem det_eq_zero_of_unique (L : (Fin 3 → K) → Matrix (Fin 3) (Fin 3) E)
    (h : UniqueRealizes L) (p : Fin 3 → K) (hp : p 2 ≠ 0) : (L p).det = 0 :=
  det_eq_zero_of_injective L h.realizes h.injective p hp

/-- No faithful everywhere-invertible shared generator realizes the selected D map. -/
theorem not_faithful_invertible (L : (Fin 3 → K) → Matrix (Fin 3) (Fin 3) E) :
    ¬ (Realizes L ∧ Function.Injective L ∧ ∀ p, (L p).det ≠ 0) := by
  rintro ⟨hL, hi, hd⟩
  exact hd 1 (det_eq_zero_of_injective L hL hi 1 one_ne_zero)

/-- The original local iff cannot hold for an everywhere-invertible shared generator. -/
theorem not_unique_invertible (L : (Fin 3 → K) → Matrix (Fin 3) (Fin 3) E) :
    ¬ (UniqueRealizes L ∧ ∀ p, (L p).det ≠ 0) := by
  rintro ⟨h, hd⟩
  exact not_faithful_invertible L ⟨h.realizes, h.injective, hd⟩

end FieldCoefficients

end IntegrableSystems.Simplex.TrackT.SelectedDRealization
