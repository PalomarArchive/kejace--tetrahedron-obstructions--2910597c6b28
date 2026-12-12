module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.Enumeration
public import IntegrableSystems.Simplex.TetrahedronPolytopes.LatticeGeometry

/-! Coordinate-minimum normalization is an actual lattice translation, so the
finite normalized candidate lists preserve the semantic characteristic volume. -/

@[expose] public section

noncomputable section
open scoped Pointwise
namespace IntegrableSystems.Simplex.TetrahedronPolytopes

theorem normalizeSupport_eq_translate (A : Finset Z3) :
    ∃ t : Z3, normalizeSupport A = {t} + A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨0, by simp [normalizeSupport]⟩
  · refine ⟨fun i => -A.inf' hA (fun q => q i), ?_⟩
    rw [normalizeSupport, dite_eq_left hA]
    ext p
    simp only [Finset.mem_image, Finset.mem_add, Finset.mem_singleton]
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨_, rfl, q, hq, ?_⟩
      ext i
      simp [sub_eq_add_neg, add_comm]
    · rintro ⟨t, rfl, q, hq, rfl⟩
      refine ⟨q, hq, ?_⟩
      ext i
      simp [sub_eq_add_neg, add_comm]

theorem eq_translate_normalizeSupport (A : Finset Z3) :
    ∃ t : Z3, A = {t} + normalizeSupport A := by
  obtain ⟨t, ht⟩ := normalizeSupport_eq_translate A
  refine ⟨-t, ?_⟩
  rw [ht, ← add_assoc]
  simp [Finset.singleton_zero]

theorem characteristicMV_normalizeSupport (B : Fin 3 → Mat3) (A : Finset Z3) :
    characteristicMV B (normalizeSupport A) = characteristicMV B A := by
  obtain ⟨t, ht⟩ := normalizeSupport_eq_translate A
  rw [ht, characteristicMV_translate]

theorem hull_normalizeSupport (A : Finset Z3) :
    ∃ t : Z3, hull A = {embed t} + hull (normalizeSupport A) := by
  obtain ⟨t, ht⟩ := eq_translate_normalizeSupport A
  refine ⟨t, ?_⟩
  conv_lhs => rw [ht, hull_add]
  simp [hull]

end IntegrableSystems.Simplex.TetrahedronPolytopes
