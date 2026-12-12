module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Uniform vanishing in finite-dimensional spaces of functions

A descending-chain condition on the value space gives one filter-large set on which
all eventual linear identities already hold pointwise. No regularity of the functions
or topology on their values is required.
-/

@[expose] public section

namespace IntegrableSystems.FilterLinearSpan

open Filter Submodule

variable {R X V W : Type*} [Ring R] [AddCommGroup V] [Module R V]
variable [IsArtinian R V]

/-- The spans of the values on filter-large sets stabilize after one restriction. -/
theorem exists_stable (f : Filter X) (v : X → V) :
    ∃ s ∈ f, ∀ t ∈ f, span R (v '' (s ∩ t)) = span R (v '' s) := by
  obtain ⟨P, ⟨s, hs, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal
    {P : Submodule R V | ∃ s ∈ f, span R (v '' s) = P}
    ⟨span R (v '' Set.univ), Set.univ, Filter.univ_mem, rfl⟩
  exact ⟨s, hs, fun t ht ↦ (lt_or_eq_of_le
    (span_mono (Set.image_mono Set.inter_subset_left))).resolve_left
      (hmin _ ⟨s ∩ t, inter_mem hs ht, rfl⟩)⟩

/-- One filter-large set detects every eventual linear identity, uniformly in the
linear map and its target module. -/
theorem exists_uniform_vanishing (f : Filter X) (v : X → V) :
    ∃ s ∈ f, ∀ (W : Type*) [AddCommGroup W] [Module R W] (l : V →ₗ[R] W),
      (∀ᶠ x in f, l (v x) = 0) → ∀ x ∈ s, l (v x) = 0 := by
  obtain ⟨s, hs, hstable⟩ := exists_stable (R := R) f v
  refine ⟨s, hs, fun W _ _ l hl x hx ↦ ?_⟩
  exact (span_le.mpr (show v '' (s ∩ {x | l (v x) = 0}) ⊆ LinearMap.ker l from
    fun _ ⟨y, hy, hxy⟩ ↦ hxy ▸ hy.2))
      ((hstable _ hl).symm ▸ subset_span ⟨x, hx, rfl⟩)

private theorem update_four {A : Type*} (v : Fin 4 → A) (i : Fin 4) (a : A) :
    Function.update v i a = ![if 0 = i then a else v 0, if 1 = i then a else v 1,
      if 2 = i then a else v 2, if 3 = i then a else v 3] := by
  ext j; fin_cases j <;> simp [Function.update]

/-- A four-variable multilinear identity valid under iterated filter quantifiers
holds on one filter-large Cartesian domain. -/
theorem exists_rectangle_four [AddCommGroup W] [Module R W]
    (f : Filter X) (v : X → V) (m : MultilinearMap (RingHom.id R) (fun _ : Fin 4 ↦ V) W)
    (h : ∀ᶠ t in f, ∀ᶠ z in f, ∀ᶠ y in f, ∀ᶠ x in f,
      m ![v x, v y, v z, v t] = 0) :
    ∃ s ∈ f, ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, ∀ t ∈ s,
      m ![v x, v y, v z, v t] = 0 := by
  obtain ⟨s, hs, hu⟩ := exists_uniform_vanishing (R := R) f v
  refine ⟨s, hs, fun x hx y hy z hz t ht ↦ ?_⟩
  suffices he : ∀ᶠ t' in f, (m.toLinearMap ![v x, v y, v z, v t] 3) (v t') = 0 by
    simpa [update_four] using hu W (m.toLinearMap ![v x, v y, v z, v t] 3) he t ht
  have h1 : ∀ᶠ t' in f, ∀ᶠ z' in f, ∀ᶠ y' in f, m ![v x, v y', v z', v t'] = 0 :=
    h.mono (fun t' ht' ↦ ht'.mono (fun z' hz' ↦ hz'.mono (fun y' hy' ↦ by
      simpa [update_four] using hu W (m.toLinearMap ![v x, v y', v z', v t'] 0)
        (by simpa [update_four] using hy') x hx)))
  have h2 : ∀ᶠ t' in f, ∀ᶠ z' in f, m ![v x, v y, v z', v t'] = 0 :=
    h1.mono (fun t' ht' ↦ ht'.mono (fun z' hz' ↦ by
      simpa [update_four] using hu W (m.toLinearMap ![v x, v y, v z', v t'] 1)
        (by simpa [update_four] using hz') y hy))
  simpa [update_four] using h2.mono (fun t' ht' ↦ by
    simpa [update_four] using hu W (m.toLinearMap ![v x, v y, v z, v t'] 2)
      (by simpa [update_four] using ht') z hz)

end IntegrableSystems.FilterLinearSpan
