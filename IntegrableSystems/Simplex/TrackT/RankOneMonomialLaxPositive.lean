module

public import IntegrableSystems.Simplex.TrackT.RankOneMonomialLaxFolklore
public import IntegrableSystems.Simplex.TrackT.HirotaPositive

/-!
# A singular Lax family with a noninjective total local map

On strictly positive labels, `[[t^2,t],[0,0]]` has exactly the original global local iff
for `(x,y,z) ↦ (x⁻¹,x²y,xy)`. Every matrix is singular and the third input is ignored.
Thus the original one-direction local iff does not imply injectivity of the local map.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.RankOneMonomialLaxPositive

open GroupTetrahedronMaps RefactorizationPrinciple RankOneMonomialLaxFolklore
open HirotaPositive (Positive)

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The monomial formula as a total map of strictly positive triples. -/
def map (q : Triple (Positive K)) : Triple (Positive K) :=
  (⟨q.1.val⁻¹, inv_pos.mpr q.1.property⟩,
    ⟨q.1.val ^ 2 * q.2.1.val, mul_pos (pow_pos q.1.property 2) q.2.1.property⟩,
    ⟨q.1.val * q.2.1.val, mul_pos q.1.property q.2.1.property⟩)

/-- Direct substitution verifies the original singular local matrix equation. -/
theorem local_map (q : Triple (Positive K)) : LocalEquation Subtype.val q (map q) := by
  rw [local_iff]
  dsimp only [map]
  constructor
  · field_simp [ne_of_gt q.1.property]
  constructor
  · field_simp [ne_of_gt q.1.property]
  · field_simp [ne_of_gt q.1.property]

/-- On the entire positive carrier, the displayed map is the unique solution of the
literal original local relation, with no omitted input or candidate-output domain. -/
theorem local_map_iff (q q' : Triple (Positive K)) :
    LocalEquation Subtype.val q q' ↔ q' = map q := by
  constructor
  · intro h
    obtain ⟨hu, hw⟩ := outer_labels Subtype.val q q' (ne_of_gt q.1.property)
      (ne_of_gt q.2.1.property) h
    have h1 := ((local_iff Subtype.val q q').mp h).1
    have h2 := ((local_iff Subtype.val q (map q)).mp (local_map q)).1
    rw [hu] at h1
    have hs : q'.2.1.val ^ 2 = (map q).2.1.val ^ 2 :=
      mul_left_cancel₀ (pow_ne_zero 2 (inv_ne_zero (ne_of_gt q.1.property)))
        (h1.trans h2.symm)
    have hv := (sq_eq_sq₀ q'.2.1.property.le (map q).2.1.property.le).mp hs
    exact Prod.ext (Subtype.ext hu) (Prod.ext (Subtype.ext hv) (Subtype.ext hw))
  · rintro rfl
    exact local_map q

/-- The singular positive realization is a total tetrahedron map under the original iff. -/
theorem isTetrahedronMap_map : IsTetrahedronMap (map (K := K)) :=
  rankOneMonomial Subtype.val map local_map_iff

/-- The original global local iff does not force a reversible local map: changing the
third positive input from one to two leaves this actual map unchanged. -/
theorem map_not_injective : ¬ Function.Injective (map (K := K)) := by
  intro h
  have he := h (show
    map (K := K) (⟨1, zero_lt_one⟩, ⟨1, zero_lt_one⟩, ⟨1, zero_lt_one⟩) =
      map (K := K) (⟨1, zero_lt_one⟩, ⟨1, zero_lt_one⟩, ⟨2, by norm_num⟩) by rfl)
  have hz := congrArg (fun q : Triple (Positive K) ↦ q.2.2.val) he
  norm_num at hz

end IntegrableSystems.Simplex.TrackT.RankOneMonomialLaxPositive
