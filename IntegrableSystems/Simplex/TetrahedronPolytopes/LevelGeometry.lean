module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.LatticeSaturation

/-! An affine functional on a line is either injective or constant. Thus
the explicit two-level triangle property excludes all collinear triples,
and saturation then gives primitive differences. -/

@[expose] public section

noncomputable section
namespace IntegrableSystems.Simplex.TetrahedronPolytopes

private theorem functional_eq_on_collinear (f : R3 →ₗ[ℝ] ℝ) {a b c : R3}
    (hab : a ≠ b) (hcol : Collinear ℝ ({a, b, c} : Set R3)) (heq : f a = f b) :
    f a = f c := by
  obtain ⟨v, hv⟩ :=
    (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set R3))).mp hcol
  obtain ⟨s, hs⟩ := hv b (by simp)
  obtain ⟨t, ht⟩ := hv c (by simp)
  have hs0 : s ≠ 0 := by
    intro hs0
    rw [hs0, zero_smul, zero_vadd] at hs
    exact hab hs.symm
  have hmul : s * f v = 0 := by
    have h := heq
    rw [hs] at h
    simp only [vadd_eq_add, map_add, map_smul, smul_eq_mul] at h
    linarith
  have hv0 : f v = 0 := (mul_eq_zero.mp hmul).resolve_left hs0
  rw [ht]
  simp [hv0]

theorem noThreeCollinear_of_triangle_levels (L : Finset Z3) (φ : Z3 → ℤ)
    (f : R3 →ₗ[ℝ] ℝ) (hf : ∀ p, f (embed p) = (φ p : ℝ))
    (hLevels : TriangleLevelProperty L φ) : NoThreeCollinear L := by
  intro p hp q hq r hr hpq hpr hqr hcol
  have h := hLevels p hp q hq r hr hpq hpr hqr
  have liftEq {a b : Z3} (heq : φ a = φ b) : f (embed a) = f (embed b) := by
    rw [hf, hf, heq]
  have descend {a b : Z3} (heq : f (embed a) = f (embed b)) : φ a = φ b := by
    rw [hf, hf] at heq
    exact_mod_cast heq
  have hpq' : embed p ≠ embed q := fun heq => hpq (embed_injective heq)
  have hpr' : embed p ≠ embed r := fun heq => hpr (embed_injective heq)
  have hqr' : embed q ≠ embed r := fun heq => hqr (embed_injective heq)
  rcases h.1 with heq | heq | heq
  · have hprLevel := descend (functional_eq_on_collinear f hpq' hcol (liftEq heq))
    exact h.2 ⟨heq, heq.symm.trans hprLevel⟩
  · have hcol' : Collinear ℝ ({embed p, embed r, embed q} : Set R3) := by
      apply hcol.subset
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    have hpqLevel := descend (functional_eq_on_collinear f hpr' hcol' (liftEq heq))
    exact h.2 ⟨hpqLevel, hpqLevel.symm.trans heq⟩
  · have hcol' : Collinear ℝ ({embed q, embed r, embed p} : Set R3) := by
      apply hcol.subset
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    have hqpLevel := descend (functional_eq_on_collinear f hqr' hcol' (liftEq heq))
    exact h.2 ⟨hqpLevel.symm, heq⟩

theorem d0_noThreeCollinear_of_triangle_levels {L : Finset Z3}
    (hLevels : TriangleLevelProperty L d0Phi) : NoThreeCollinear L := by
  apply noThreeCollinear_of_triangle_levels L d0Phi (LinearMap.proj 0) _ hLevels
  intro p
  rfl

theorem b0_noThreeCollinear_of_triangle_levels {L : Finset Z3}
    (hLevels : TriangleLevelProperty L b0Phi) : NoThreeCollinear L := by
  apply noThreeCollinear_of_triangle_levels L b0Phi
    ((LinearMap.proj 0 : R3 →ₗ[ℝ] ℝ) - LinearMap.proj 2) _ hLevels
  intro p
  simp [embed, b0Phi]

theorem d0_primitive_difference_of_triangle_levels {L : Finset Z3}
    (hsat : LatticeSaturated L) (hLevels : TriangleLevelProperty L d0Phi)
    {p q : Z3} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    PrimitiveLatticeVector (q - p) :=
  primitive_difference_of_saturated_no_three_collinear hsat
    (d0_noThreeCollinear_of_triangle_levels hLevels) hp hq hpq

theorem b0_primitive_difference_of_triangle_levels {L : Finset Z3}
    (hsat : LatticeSaturated L) (hLevels : TriangleLevelProperty L b0Phi)
    {p q : Z3} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    PrimitiveLatticeVector (q - p) :=
  primitive_difference_of_saturated_no_three_collinear hsat
    (b0_noThreeCollinear_of_triangle_levels hLevels) hp hq hpq

end IntegrableSystems.Simplex.TetrahedronPolytopes
