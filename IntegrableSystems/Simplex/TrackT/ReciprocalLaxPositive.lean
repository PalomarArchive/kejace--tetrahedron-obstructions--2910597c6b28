module

public import IntegrableSystems.Simplex.TrackT.ReciprocalLaxFolklore
public import IntegrableSystems.Simplex.TrackT.HirotaPositive

/-!
# A nontrivial positive carrier for the singular reciprocal Lax family

The rational local output preserves strictly positive coordinates and has literal global
local uniqueness. Thus the singular constant-product implication has a nonvacuous total
tetrahedron-map control, distinct from the triangular strata.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.ReciprocalLaxPositive

open GroupTetrahedronMaps RefactorizationPrinciple FixedDiagonalLaxStructure
open ReciprocalLaxFolklore
open HirotaPositive (Positive tripleValue tripleValue_injective)

variable {K : Type*} [Field K]

/-- Direct substitution gives an actual local solution on exactly the displayed nonzero
scalar chart. No field structure or total chart is inferred from the rational notation. -/
theorem scalar_local (d κ : K) (q : Triple K) (hκ : κ ≠ 0)
    (hx : q.1 ≠ 0) (hy : q.2.1 ≠ 0) (hz : q.2.2 ≠ 0)
    (hs : q.1 * q.2.2 + κ * q.2.1 ≠ 0) :
    LocalEquation 0 d (fun x ↦ κ / x) id q (scalarMap κ q) := by
  rw [local_iff]
  simp only [scalarMap, id_eq, zero_mul, zero_add, add_zero, true_and]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hκ, hx, hy, hz, hs]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- A positive parameter and three positive inputs make every rational output positive. -/
theorem scalarMap_positive (κ : K) (hκ : 0 < κ) (q : Triple K)
    (hx : 0 < q.1) (hy : 0 < q.2.1) (hz : 0 < q.2.2) :
    0 < (scalarMap κ q).1 ∧ 0 < (scalarMap κ q).2.1 ∧
      0 < (scalarMap κ q).2.2 := by
  have hs := add_pos (mul_pos hx hz) (mul_pos hκ hy)
  exact ⟨div_pos (mul_pos (mul_pos hκ hx) hy) hs, mul_pos hx hz, div_pos hs hx⟩

/-- The reciprocal singular formula as a total self-map of strictly positive triples. -/
def map (κ : K) (hκ : 0 < κ) (q : Triple (Positive K)) : Triple (Positive K) :=
  let hp := scalarMap_positive κ hκ (tripleValue q) q.1.property
    q.2.1.property q.2.2.property
  (⟨(scalarMap κ (tripleValue q)).1, hp.1⟩,
    ⟨(scalarMap κ (tripleValue q)).2.1, hp.2.1⟩,
    ⟨(scalarMap κ (tripleValue q)).2.2, hp.2.2⟩)

/-- The positive carrier satisfies the original global local iff for every nonzero second
diagonal. All denominator guards follow from positivity of the actual input coordinates. -/
theorem local_map_iff (d κ : K) (hd : d ≠ 0) (hκ : 0 < κ)
    (q q' : Triple (Positive K)) :
    LocalEquation 0 d (fun x : Positive K ↦ κ / x.val) Subtype.val q q' ↔
      q' = map κ hκ q := by
  have hp (x : Positive K) : κ / x.val * x.val = κ :=
    div_mul_cancel₀ κ (ne_of_gt x.property)
  constructor
  · intro h
    apply tripleValue_injective
    exact (local_label_formula d κ _ _ hd (ne_of_gt hκ) hp q q' h).2
  · rintro rfl
    change LocalEquation 0 d (fun x ↦ κ / x) id (tripleValue q)
      (scalarMap κ (tripleValue q))
    exact scalar_local d κ (tripleValue q) (ne_of_gt hκ)
      (ne_of_gt q.1.property) (ne_of_gt q.2.1.property) (ne_of_gt q.2.2.property)
      (ne_of_gt (add_pos (mul_pos q.1.property q.2.2.property)
        (mul_pos hκ q.2.1.property)))

/-- A nontrivial total tetrahedron map on the positive carrier, obtained from the literal
singular Lax implication and its fully verified local existence and uniqueness. -/
theorem isTetrahedronMap_map (κ : K) (hκ : 0 < κ) : IsTetrahedronMap (map κ hκ) :=
  zeroFirstDiagonal_constantProduct 1 κ (fun x : Positive K ↦ κ / x.val) Subtype.val
    (map κ hκ) one_ne_zero (ne_of_gt hκ)
    (fun x ↦ div_mul_cancel₀ κ (ne_of_gt x.property)) (local_map_iff 1 κ one_ne_zero hκ)

/-- At parameter one, the positive all-one input is changed: its last output equals two. -/
theorem map_nonfixed :
    map (1 : K) zero_lt_one (⟨1, zero_lt_one⟩, ⟨1, zero_lt_one⟩, ⟨1, zero_lt_one⟩) ≠
      (⟨1, zero_lt_one⟩, ⟨1, zero_lt_one⟩, ⟨1, zero_lt_one⟩) := by
  intro h
  have he := congrArg (fun q : Triple (Positive K) ↦ q.2.2.val) h
  norm_num [map, scalarMap, tripleValue] at he

end IntegrableSystems.Simplex.TrackT.ReciprocalLaxPositive
