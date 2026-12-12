module

public import IntegrableSystems.Simplex.TrackT.SergeevAlpha
public import IntegrableSystems.Simplex.TrackT.RemainingCompanionEquations

/-!
# Exact total companion availability for Sergeev's triangular alpha family

Sergeev, arXiv:solv-int/9709006, §3.1, equations (15)--(17), gives
`Tₖ(x,y,z) = (x, k*y + x*z, z)`. Its tetrahedron identity is already
checked over a commutative ring for every parameter. Here first and third
total companions exist for every parameter; the second companion and a
total inverse require exactly a unit parameter, with the source inverse
written using the inverse of an explicitly supplied unit.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.SergeevAlphaCompanions

open RefactorizationPrinciple EntwiningCompanions

variable {K : Type*} [CommRing K]

/-- The source inverse for a specified unit parameter, without choosing an inverse in the ring. -/
def inverse (k : Kˣ) (q : Triple K) : Triple K :=
  (q.1, (↑k⁻¹ : K) * (q.2.1 - q.1 * q.2.2), q.2.2)

/-- The original triangular map is its own first total companion for every parameter. -/
theorem companion1 (k : K) : Companion1 (SergeevAlpha.map k) (SergeevAlpha.map k) := by
  intro x y z u v w
  simp only [SergeevAlpha.map, Prod.mk.injEq]
  constructor <;> rintro ⟨rfl, rfl, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩

/-- The original triangular map is its own third total companion for every parameter. -/
theorem companion3 (k : K) : Companion3 (SergeevAlpha.map k) (SergeevAlpha.map k) := by
  intro x y z u v w
  simp only [SergeevAlpha.map, Prod.mk.injEq]
  constructor <;> rintro ⟨rfl, rfl, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩

/-- The explicit unit-parameter inverse undoes the original map on every triple. -/
theorem inverse_left (k : Kˣ) (q : Triple K) : inverse k (SergeevAlpha.map (k : K) q) = q := by
  rcases q with ⟨x, y, z⟩
  simp [inverse, SergeevAlpha.map, Units.inv_mul_cancel_left]

/-- The original map undoes the explicit unit-parameter inverse on every triple. -/
theorem inverse_right (k : Kˣ) (q : Triple K) :
    SergeevAlpha.map (k : K) (inverse k q) = q := by
  rcases q with ⟨x, y, z⟩
  simp [inverse, SergeevAlpha.map, Units.mul_inv_cancel_left]

/-- The displayed inverse satisfies the exact total inverse graph equivalence. -/
theorem inverse_graph (k : Kˣ) : Inverse (SergeevAlpha.map (k : K)) (inverse k) := by
  intro q o
  constructor
  · intro h
    rw [← h]
    exact inverse_left k q
  · intro h
    rw [← h]
    exact inverse_right k o

/-- The same explicit inverse is the second total companion at a unit parameter. -/
theorem companion2 (k : Kˣ) : Companion2 (SergeevAlpha.map (k : K)) (inverse k) := by
  intro x y z u v w
  simp only [SergeevAlpha.map, inverse, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, hv, rfl⟩
    refine ⟨rfl, ?_, rfl⟩
    rw [← hv]
    simp [Units.inv_mul_cancel_left]
  · rintro ⟨rfl, hy, rfl⟩
    refine ⟨rfl, ?_, rfl⟩
    rw [← hy]
    simp [Units.mul_inv_cancel_left]

/-- Any total second companion forces the parameter to have a multiplicative inverse. -/
theorem isUnit_of_companion2 (k : K) (C : Triple K → Triple K)
    (hC : Companion2 (SergeevAlpha.map k) C) : IsUnit k := by
  let q := C (0, 1, 0)
  have he : SergeevAlpha.map k (0, q.2.1, 0) = (q.1, 1, q.2.2) :=
    (hC 0 q.2.1 0 q.1 1 q.2.2).mpr rfl
  have hm : k * q.2.1 = 1 := by
    simpa only [SergeevAlpha.map, zero_mul, add_zero] using
      congrArg (fun t : Triple K ↦ t.2.1) he
  exact IsUnit.of_mul_eq_one q.2.1 hm

/-- A second total companion exists exactly at unit parameters. -/
theorem existsCompanion2_iff (k : K) :
    (∃ C, Companion2 (SergeevAlpha.map k) C) ↔ IsUnit k := by
  constructor
  · rintro ⟨C, hC⟩
    exact isUnit_of_companion2 k C hC
  · rintro ⟨u, rfl⟩
    exact ⟨inverse u, companion2 u⟩

/-- Any exact total inverse graph likewise forces a unit parameter. -/
theorem isUnit_of_inverse (k : K) (I : Triple K → Triple K)
    (hI : Inverse (SergeevAlpha.map k) I) : IsUnit k := by
  let q := I (0, 1, 0)
  have he : SergeevAlpha.map k q = (0, 1, 0) := (hI q (0, 1, 0)).mpr rfl
  have hx : q.1 = 0 := congrArg Prod.fst he
  have hz : q.2.2 = 0 := congrArg (fun t : Triple K ↦ t.2.2) he
  have hm : k * q.2.1 = 1 := by
    simpa only [SergeevAlpha.map, hx, hz, zero_mul, add_zero] using
      congrArg (fun t : Triple K ↦ t.2.1) he
  exact IsUnit.of_mul_eq_one q.2.1 hm

/-- A total inverse exists exactly at unit parameters. -/
theorem existsInverse_iff (k : K) :
    (∃ I, Inverse (SergeevAlpha.map k) I) ↔ IsUnit k := by
  constructor
  · rintro ⟨I, hI⟩
    exact isUnit_of_inverse k I hI
  · rintro ⟨u, rfl⟩
    exact ⟨inverse u, inverse_graph u⟩

/-- A nonunit parameter has no second total companion, even though the original TE holds. -/
theorem noCompanion2_of_nonunit (k : K) (hk : ¬ IsUnit k) :
    ¬ ∃ C, Companion2 (SergeevAlpha.map k) C :=
  fun h ↦ hk ((existsCompanion2_iff k).mp h)

/-- A nonunit parameter has no total inverse. -/
theorem noInverse_of_nonunit (k : K) (hk : ¬ IsUnit k) :
    ¬ ∃ I, Inverse (SergeevAlpha.map k) I :=
  fun h ↦ hk ((existsInverse_iff k).mp h)

/-- The explicit inverse is also a tetrahedron map. -/
theorem inverse_isTetrahedronMap (k : Kˣ) :
    GroupTetrahedronMaps.IsTetrahedronMap (inverse k) :=
  EntwiningInverse.tetrahedron_inverse (SergeevAlpha.map (k : K)) (inverse k)
    (inverse_graph k) (SergeevAlpha.isTetrahedronMap (k : K))

/-- All fourteen literal source equations for the unit-parameter alpha family. -/
theorem all_fourteen (k : Kˣ) :
    RemainingCompanionEquations.Fourteen
      (SergeevAlpha.map (k : K)) (SergeevAlpha.map (k : K)) (inverse k)
      (SergeevAlpha.map (k : K)) (inverse k) (inverse k)
      (SergeevAlpha.map (k : K)) (inverse k) :=
  RemainingCompanionEquations.all_fourteen _ _ _ _ _ _ _ _
    (SergeevAlpha.isTetrahedronMap (k : K)) (companion1 (k : K)) (companion2 k)
    (companion3 (k : K)) (inverse_graph k) (inverse_graph k)
    (EntwiningInverse.inverse_symm _ _ (inverse_graph k)) (inverse_graph k)

/-- A nonzero nonunit control: over the integers the parameter two has neither map. -/
theorem integer_nonunit_control :
    (¬ ∃ C, Companion2 (SergeevAlpha.map (2 : ℤ)) C) ∧
      ¬ ∃ I, Inverse (SergeevAlpha.map (2 : ℤ)) I := by
  rw [existsCompanion2_iff, existsInverse_iff]
  norm_num [Int.isUnit_iff]

/-- The rational unit parameter two. -/
def rationalParameter : ℚˣ := ⟨2, 1 / 2, by norm_num, by norm_num⟩

/-- At a regular rational input the original map and its inverse have different values. -/
theorem rational_control :
    SergeevAlpha.map (rationalParameter : ℚ) (1, 1, 1) = (1, 3, 1) ∧
      inverse rationalParameter (1, 1, 1) = (1, 0, 1) := by
  norm_num [rationalParameter, SergeevAlpha.map, inverse]

/-- The concrete unit family can have two different formulas. -/
theorem rational_distinct :
    SergeevAlpha.map (rationalParameter : ℚ) ≠ inverse rationalParameter := by
  intro h
  have hm := congrArg (fun F : Triple ℚ → Triple ℚ ↦ (F (1, 1, 1)).2.1) h
  norm_num [rationalParameter, SergeevAlpha.map, inverse] at hm

end IntegrableSystems.Simplex.TrackT.SergeevAlphaCompanions
