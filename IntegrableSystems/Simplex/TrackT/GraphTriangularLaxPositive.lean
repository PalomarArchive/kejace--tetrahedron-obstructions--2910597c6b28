module

public import IntegrableSystems.Simplex.TrackT.GraphTriangularLaxFolklore

/-!
# A total nontrivial control for graph-supported triangular Lax families

The matrices `[[t,1-t],[0,1]]` with `t>1` have exactly the original local iff for the
displayed rational map. All actual denominators are positive and all three outputs remain
above one. This supplies a total nonidentity realization of the simultaneous-varying slice.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.GraphTriangularLaxPositive

open GroupTetrahedronMaps RefactorizationPrinciple GraphTriangularLaxFolklore

variable {K : Type*} [Field K]

/-- The scalar rational formula in the original local-refactorization orientation. -/
def scalarMap (q : Triple K) : Triple K :=
  ((q.2.2 - q.2.1 + q.1 * q.2.1) / q.2.2,
    q.1 * q.2.1 * q.2.2 / (q.2.2 - q.2.1 + q.1 * q.2.1), q.2.2)

/-- On the two literal denominator guards, the displayed scalar map is exactly the
unique output of the original matrix relation for `[[t,1-t],[0,1]]`. -/
theorem scalar_local_iff (q q' : Triple K) (hz : q.2.2 ≠ 0)
    (hD : q.2.2 - q.2.1 + q.1 * q.2.1 ≠ 0) :
    LocalEquation 1 id (fun t ↦ 1 - t) q q' ↔ q' = scalarMap q := by
  rw [local_iff]
  simp only [id_eq, one_mul]
  constructor
  · rintro ⟨h1, h2, _, hw, _⟩
    have hu : q'.1 = (q.2.2 - q.2.1 + q.1 * q.2.1) / q.2.2 := by
      apply (eq_div_iff hz).mpr
      rw [hw] at h2
      linear_combination -h2
    refine Prod.ext hu (Prod.ext ?_ hw)
    change q'.2.1 = q.1 * q.2.1 * q.2.2 / (q.2.2 - q.2.1 + q.1 * q.2.1)
    apply (eq_div_iff hD).mpr
    rw [hu] at h1
    field_simp [hz] at h1
    linear_combination h1
  · rintro rfl
    have hD' : q.2.2 - q.2.1 + q.2.1 * q.1 ≠ 0 := by simpa [mul_comm] using hD
    simp only [scalarMap]
    constructor
    · field_simp [hz, hD, hD']
    constructor
    · field_simp [hz]
      ring
    constructor
    · field_simp [hz, hD, hD']
      ring
    exact ⟨trivial, trivial⟩

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The carrier on which the two denominator guards and closure follow from order. -/
def AboveOne (K : Type*) [One K] [LT K] := {t : K // 1 < t}

/-- Every actual scalar output remains above one. In particular both literal
denominators are positive on this total carrier. -/
theorem scalarMap_above_one (q : Triple K)
    (hx : 1 < q.1) (hy : 1 < q.2.1) (hz : 1 < q.2.2) :
    0 < q.2.2 - q.2.1 + q.1 * q.2.1 ∧
      1 < (scalarMap q).1 ∧ 1 < (scalarMap q).2.1 ∧ 1 < (scalarMap q).2.2 := by
  have hy0 : 0 < q.2.1 := zero_lt_one.trans hy
  have hz0 : 0 < q.2.2 := zero_lt_one.trans hz
  have hxy : 1 < q.1 * q.2.1 := one_lt_mul_of_lt_of_le hx hy.le
  have hp := mul_pos (sub_pos.mpr hx) hy0
  have hD : 0 < q.2.2 - q.2.1 + q.1 * q.2.1 := by nlinarith
  refine ⟨hD, ?_, ?_, hz⟩
  · change 1 < (q.2.2 - q.2.1 + q.1 * q.2.1) / q.2.2
    apply (lt_div_iff₀ hz0).mpr
    nlinarith
  · change 1 < q.1 * q.2.1 * q.2.2 / (q.2.2 - q.2.1 + q.1 * q.2.1)
    apply (lt_div_iff₀ hD).mpr
    have hh := mul_pos (sub_pos.mpr hz) (sub_pos.mpr hxy)
    nlinarith

/-- The rational formula as a total map of triples whose entries exceed one. -/
def map (q : Triple (AboveOne K)) : Triple (AboveOne K) :=
  let v : Triple K := (q.1.val, q.2.1.val, q.2.2.val)
  let hp := (scalarMap_above_one v q.1.property q.2.1.property q.2.2.property).2
  (⟨(scalarMap v).1, hp.1⟩, ⟨(scalarMap v).2.1, hp.2.1⟩,
    ⟨(scalarMap v).2.2, hp.2.2⟩)

/-- All points of the above-one carrier satisfy exactly the original global local iff.
The local denominator guards are consequences of the actual input values. -/
theorem local_map_iff (q q' : Triple (AboveOne K)) :
    LocalEquation 1 Subtype.val (fun t : AboveOne K ↦ 1 - t.val) q q' ↔
      q' = map q := by
  let v : Triple K := (q.1.val, q.2.1.val, q.2.2.val)
  have hz : v.2.2 ≠ 0 := ne_of_gt (zero_lt_one.trans q.2.2.property)
  have hD := ne_of_gt
    (scalarMap_above_one v q.1.property q.2.1.property q.2.2.property).1
  constructor
  · intro h
    have he := (scalar_local_iff v (q'.1.val, q'.2.1.val, q'.2.2.val) hz hD).mp h
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun t : Triple K ↦ t.1) he
    · apply Prod.ext
      · apply Subtype.ext
        exact congrArg (fun t : Triple K ↦ t.2.1) he
      · apply Subtype.ext
        exact congrArg (fun t : Triple K ↦ t.2.2) he
  · rintro rfl
    exact (scalar_local_iff v (scalarMap v) hz hD).mpr rfl

/-- A total tetrahedron map with both upper-row entries varying, obtained from the
original literal local iff and the explicit graph relation between those entries. -/
theorem isTetrahedronMap_map : IsTetrahedronMap (map (K := K)) := by
  apply graphSupported 1 Subtype.val (fun t : AboveOne K ↦ 1 - t.val) map one_ne_zero
  · intro x y he
    exact sub_right_inj.mp he
  · exact local_map_iff

/-- The above-one input `(2,3,2)` is moved, so the total realization is not the identity. -/
theorem map_nonfixed :
    map (K := K) (⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨2, by norm_num⟩) ≠
      (⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨2, by norm_num⟩) := by
  intro h
  have he := congrArg (fun q : Triple (AboveOne K) ↦ q.1.val) h
  norm_num [map, scalarMap] at he

end IntegrableSystems.Simplex.TrackT.GraphTriangularLaxPositive
