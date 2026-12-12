module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.LatticeGeometry
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# One-dimensional exclusion and the two-level cardinality argument

The segment exclusion applies to every finite collinear support, including
supports with interior lattice points. The two-level triangle hypothesis is
still explicit: its geometric derivation needs the parallel-plane bound.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TetrahedronPolytopes

/-- Every triple of distinct points occupies exactly two functional levels. -/
def TriangleLevelProperty {α : Type*} [DecidableEq α] (L : Finset α) (φ : α → ℤ) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a ≠ b → a ≠ c → b ≠ c →
    (φ a = φ b ∨ φ a = φ c ∨ φ b = φ c) ∧ ¬(φ a = φ b ∧ φ b = φ c)

theorem levels_card_le_two {α : Type*} [DecidableEq α]
    (L : Finset α) (φ : α → ℤ) (h : TriangleLevelProperty L φ) :
    (L.image φ).card ≤ 2 := by
  by_contra! hn
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hn
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
  have hxy : x ≠ y := fun he => hab (congrArg φ he)
  have hxz : x ≠ z := fun he => hac (congrArg φ he)
  have hyz : y ≠ z := fun he => hbc (congrArg φ he)
  have ht := (h x hx y hy z hz hxy hxz hyz).1
  tauto

theorem level_fibre_card_le_two {α : Type*} [DecidableEq α]
    (L : Finset α) (φ : α → ℤ) (h : TriangleLevelProperty L φ) (t : ℤ) :
    (L.filter (fun x => φ x = t)).card ≤ 2 := by
  by_contra! hn
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hn
  obtain ⟨ha, hat⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb, hbt⟩ := Finset.mem_filter.mp hb
  obtain ⟨hc, hct⟩ := Finset.mem_filter.mp hc
  exact (h a ha b hb c hc hab hac hbc).2 ⟨hat.trans hbt.symm, hbt.trans hct.symm⟩

/-- The two-level argument: two fibres, each of size at most two. -/
theorem card_le_four_of_triangle_levels {α : Type*} [DecidableEq α]
    (L : Finset α) (φ : α → ℤ) (h : TriangleLevelProperty L φ) : L.card ≤ 4 := by
  calc
    L.card = ∑ t ∈ L.image φ, (L.filter (fun x => φ x = t)).card :=
      Finset.card_eq_sum_card_image φ L
    _ ≤ ∑ _t ∈ L.image φ, 2 :=
      Finset.sum_le_sum (fun t _ht => level_fibre_card_le_two L φ h t)
    _ = (L.image φ).card * 2 := by simp
    _ ≤ 4 := by have ht := levels_card_le_two L φ h; omega

theorem even_real_abs_ne_one {n : ℤ} (h : Even n) : |(n : ℝ)| ≠ 1 := by
  intro heq
  apply even_abs_ne_one h
  exact_mod_cast heq

theorem d0F_segmentDet_even_all (u : Z3) : Even (segmentDet d0F u) := by
  have hu : ![u 0, u 1, u 2] = u := by ext i; fin_cases i <;> rfl
  simpa only [hu] using d0F_segmentDet_even (u 0) (u 1) (u 2)

theorem b0F_segmentDet_even_all (u : Z3) : Even (segmentDet b0F u) := by
  have hu : ![u 0, u 1, u 2] = u := by ext i; fin_cases i <;> rfl
  simpa only [hu] using b0F_segmentDet_even (u 0) (u 1) (u 2)

/-- The determinant parity argument excludes all collinear finite supports,
not just supports consisting of the two endpoints. -/
theorem characteristicMV_ne_one_of_collinear (B : Fin 3 → Mat3)
    (hEven : ∀ u, Even (segmentDet B u)) (L : Finset Z3)
    (hline : Collinear ℝ (embed '' (L : Set Z3))) : characteristicMV B L ≠ 1 := by
  rcases L.eq_empty_or_nonempty with rfl | hL
  · simp [characteristicMV, MV]
  · obtain ⟨p, _, q, _, hpq⟩ := hull_eq_segment_of_collinear hL hline
    have hh : hull L = hull {p, q} := by simpa [hull, convexHull_pair] using hpq
    rw [characteristicMV_hull_congr B hh, characteristicMV_pair]
    exact even_real_abs_ne_one (hEven (q - p))

theorem d0_not_collinear_of_unit {L : Finset Z3}
    (hunit : characteristicMV d0F L = 1) : ¬Collinear ℝ (embed '' (L : Set Z3)) := by
  intro hline
  exact characteristicMV_ne_one_of_collinear d0F d0F_segmentDet_even_all L hline hunit

theorem b0_not_collinear_of_unit {L : Finset Z3}
    (hunit : characteristicMV b0F L = 1) : ¬Collinear ℝ (embed '' (L : Set Z3)) := by
  intro hline
  exact characteristicMV_ne_one_of_collinear b0F b0F_segmentDet_even_all L hline hunit

/-- Affine dimension is at least two, without a saturation assumption. -/
theorem two_le_hull_dimension_of_not_collinear {L : Finset Z3}
    (hline : ¬Collinear ℝ (embed '' (L : Set Z3))) :
    2 ≤ Module.finrank ℝ (affineSpan ℝ (hull L)).direction := by
  by_contra! hdim
  apply hline
  apply collinear_iff_finrank_le_one.mpr
  have hdim' : Module.finrank ℝ (affineSpan ℝ (hull L)).direction ≤ 1 := by omega
  unfold hull at hdim'
  rw [affineSpan_convexHull, direction_affineSpan] at hdim'
  exact hdim'

theorem d0_two_le_hull_dimension_of_unit {L : Finset Z3}
    (hunit : characteristicMV d0F L = 1) :
    2 ≤ Module.finrank ℝ (affineSpan ℝ (hull L)).direction :=
  two_le_hull_dimension_of_not_collinear (d0_not_collinear_of_unit hunit)

theorem b0_two_le_hull_dimension_of_unit {L : Finset Z3}
    (hunit : characteristicMV b0F L = 1) :
    2 ≤ Module.finrank ℝ (affineSpan ℝ (hull L)).direction :=
  two_le_hull_dimension_of_not_collinear (b0_not_collinear_of_unit hunit)

theorem three_le_card_of_not_collinear {L : Finset Z3}
    (hline : ¬Collinear ℝ (embed '' (L : Set Z3))) : 3 ≤ L.card := by
  classical
  rcases L.eq_empty_or_nonempty with rfl | hL
  · exact (hline (by simpa using collinear_empty ℝ R3)).elim
  · have hbound := finrank_vectorSpan_image_finset_le ℝ embed L
      (n := L.card - 1) (by have := hL.card_pos; omega)
    have hdim := two_le_hull_dimension_of_not_collinear hline
    unfold hull at hdim
    rw [affineSpan_convexHull, direction_affineSpan] at hdim
    rw [Finset.coe_image] at hbound
    omega

theorem d0_three_le_card_of_unit {L : Finset Z3}
    (hunit : characteristicMV d0F L = 1) : 3 ≤ L.card :=
  three_le_card_of_not_collinear (d0_not_collinear_of_unit hunit)

theorem b0_three_le_card_of_unit {L : Finset Z3}
    (hunit : characteristicMV b0F L = 1) : 3 ≤ L.card :=
  three_le_card_of_not_collinear (b0_not_collinear_of_unit hunit)

end IntegrableSystems.Simplex.TetrahedronPolytopes
