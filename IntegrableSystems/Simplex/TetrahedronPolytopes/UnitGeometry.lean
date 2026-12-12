module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.FibreGeometry
public import IntegrableSystems.Simplex.TetrahedronPolytopes.ParallelPlane
public import IntegrableSystems.Simplex.TetrahedronPolytopes.Monotonicity

/-! Parity and geometric lower bounds in the simultaneous unit locus. -/

@[expose] public section

noncomputable section
namespace IntegrableSystems.Simplex.TetrahedronPolytopes

theorem d0R_segmentDet_even_all (u : Z3) : Even (segmentDet d0R u) := by
  have hu : ![u 0, u 1, u 2] = u := by ext i; fin_cases i <;> rfl
  simpa only [hu] using d0R_segmentDet_even (u 0) (u 1) (u 2)

theorem b0R_segmentDet_even_all (u : Z3) : Even (segmentDet b0R u) := by
  have hu : ![u 0, u 1, u 2] = u := by ext i; fin_cases i <;> rfl
  simpa only [hu] using b0R_segmentDet_even (u 0) (u 1) (u 2)

theorem segmentDet_eq_zero_of_pair_bound (B : Fin 3 → Mat3) (p q : Z3)
    (hEven : Even (segmentDet B (q - p)))
    (hbound : characteristicMV B {p, q} ≤ 1) : segmentDet B (q - p) = 0 := by
  rw [characteristicMV_pair] at hbound
  have hbound' : |segmentDet B (q - p)| ≤ 1 := by exact_mod_cast hbound
  have hne := even_abs_ne_one hEven
  have hnonneg := abs_nonneg (segmentDet B (q - p))
  apply abs_eq_zero.mp
  omega

theorem characteristicMV_mono (B : Fin 3 → Mat3) {A C : Finset Z3}
    (h : hull A ⊆ hull C) : characteristicMV B A ≤ characteristicMV B C := by
  unfold characteristicMV
  apply MV_mono <;> rw [hull_image_rowImage, hull_image_rowImage] <;> exact Set.image_mono h

private theorem hull_pair_subset {L : Finset Z3} {p q : Z3} (hp : p ∈ L) (hq : q ∈ L) :
    hull {p, q} ⊆ hull L := by
  have hs : ({p, q} : Finset Z3) ⊆ L := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hp, hq⟩
  exact convexHull_mono (Set.image_mono hs)

private theorem hull_triple_subset {L : Finset Z3} {p q r : Z3}
    (hp : p ∈ L) (hq : q ∈ L) (hr : r ∈ L) : hull {p, q, r} ⊆ hull L := by
  have hs : ({p, q, r} : Finset Z3) ⊆ L := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hp, hq, hr⟩
  exact convexHull_mono (Set.image_mono hs)

theorem pair_determinant_zero_of_unit (B : Fin 3 → Mat3)
    (hEven : ∀ u, Even (segmentDet B u)) {L : Finset Z3}
    (hunit : characteristicMV B L = 1) {p q : Z3} (hp : p ∈ L) (hq : q ∈ L) :
    segmentDet B (q - p) = 0 := by
  apply segmentDet_eq_zero_of_pair_bound B p q (hEven (q - p))
  calc
    characteristicMV B {p, q} ≤ characteristicMV B L :=
      characteristicMV_mono B (hull_pair_subset hp hq)
    _ = 1 := hunit

theorem d0_common_zeros_of_unit {L : Finset Z3}
    (hF : characteristicMV d0F L = 1) (hR : characteristicMV d0R L = 1) :
    ∀ p ∈ L, ∀ q ∈ L, segmentDet d0F (q - p) = 0 ∧ segmentDet d0R (q - p) = 0 := by
  intro p hp q hq
  exact ⟨pair_determinant_zero_of_unit d0F d0F_segmentDet_even_all hF hp hq,
    pair_determinant_zero_of_unit d0R d0R_segmentDet_even_all hR hp hq⟩

theorem b0_common_zeros_of_unit {L : Finset Z3}
    (hF : characteristicMV b0F L = 1) (hR : characteristicMV b0R L = 1) :
    ∀ p ∈ L, ∀ q ∈ L, segmentDet b0F (q - p) = 0 ∧ segmentDet b0R (q - p) = 0 := by
  intro p hp q hq
  exact ⟨pair_determinant_zero_of_unit b0F b0F_segmentDet_even_all hF hp hq,
    pair_determinant_zero_of_unit b0R b0R_segmentDet_even_all hR hp hq⟩

theorem d0_plane_triples_collinear_of_unit {L : Finset Z3}
    (hunit : characteristicMV d0F L = 1) :
    ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ L, d0Phi p = d0Phi q → d0Phi p = d0Phi r →
      Collinear ℝ ({embed p, embed q, embed r} : Set R3) := by
  intro p hp q hq r hr hpq hpr
  by_contra hline
  have hlow := d0F_plane_triple_lower_bound p q r hpq hpr hline
  have hhigh := characteristicMV_mono d0F (hull_triple_subset hp hq hr)
  rw [hunit] at hhigh
  linarith

theorem b0_plane_triples_collinear_of_unit {L : Finset Z3}
    (hunit : characteristicMV b0F L = 1) :
    ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ L, b0Phi p = b0Phi q → b0Phi p = b0Phi r →
      Collinear ℝ ({embed p, embed q, embed r} : Set R3) := by
  intro p hp q hq r hr hpq hpr
  by_contra hline
  have hlow := b0F_plane_triple_lower_bound p q r hpq hpr hline
  have hhigh := characteristicMV_mono b0F (hull_triple_subset hp hq hr)
  rw [hunit] at hhigh
  linarith

end IntegrableSystems.Simplex.TetrahedronPolytopes
