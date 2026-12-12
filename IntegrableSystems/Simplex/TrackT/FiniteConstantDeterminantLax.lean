module

public import IntegrableSystems.Simplex.TrackT.RegularConstantDeterminantLax

/-!
# Finite coordinate ranges for the constant-determinant Lax family

For `[[κ + b*c, b], [c, 1]]`, local existence closes the upper-right
coordinate range under certain translations. In characteristic zero a finite
nonempty set cannot be closed under a nonzero translation. This removes the
upper-left regularity assumption when that coordinate range is finite.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.FiniteConstantDeterminantLax

open Matrix GroupTetrahedronMaps RefactorizationPrinciple LaxEmbeddingBridge
open RegularConstantDeterminantLax
open scoped BigOperators

variable {K X : Type*} [Field K]

/-- A finite nonempty set over a characteristic-zero field has no nonzero
translation sending it into itself. -/
theorem translation_eq_zero [CharZero K] (S : Set K) (hS : S.Finite)
    (hne : S.Nonempty) (δ : K) (h : ∀ x ∈ S, x + δ ∈ S) : δ = 0 := by
  classical
  let := hS.fintype
  let : Nonempty S := hne.to_subtype
  let f : S → S := fun x ↦ ⟨x.val + δ, h x.val x.property⟩
  have hf : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext (add_right_cancel (congrArg Subtype.val hxy))
  let e : S ≃ S := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  have he : ∑ x : S, (x.val + δ) = ∑ x : S, x.val := e.sum_comp Subtype.val
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
  exact (mul_eq_zero.mp (add_eq_left.mp he)).resolve_left
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Three literal entries of the local matrix equation force a translation of
the upper-right coordinate. No nonvanishing hypothesis is needed here. -/
theorem upper_translation_relation (κ : K) (b c : X → K) (q q' : Triple X)
    (h : LocalEquation (fun x ↦ matrix κ (b x) (c x)) q q') :
    κ * b q'.1 = κ * b q.1 - b q.2.1 * c q.2.2 := by
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M 0 1) h
  have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M 0 2) h
  have h21 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M 2 1) h
  simp [matrix, emb12, emb13, emb23, Matrix.mul_apply,
    Fin.sum_univ_succ] at h01 h02 h21
  linear_combination h01 - c q'.2.2 * h02 - b q.2.1 * h21

/-- In characteristic zero, finite upper-coordinate range and local existence
force every upper/lower cross product to vanish. Uniqueness is unnecessary. -/
theorem cross_product_eq_zero [CharZero K] (κ : K) (hκ : κ ≠ 0) (b c : X → K)
    (hb : (Set.range b).Finite)
    (hex : ∀ q, ∃ q', LocalEquation (fun x ↦ matrix κ (b x) (c x)) q q')
    (y z : X) : b y * c z = 0 := by
  have hδ : -(κ⁻¹ * (b y * c z)) = 0 := by
    apply translation_eq_zero (Set.range b) hb ⟨b y, y, rfl⟩
    rintro t ⟨x, rfl⟩
    obtain ⟨q', hq'⟩ := hex (x, y, z)
    refine ⟨q'.1, ?_⟩
    apply mul_left_cancel₀ hκ
    simpa [mul_add, mul_neg, ← mul_assoc, hκ, sub_eq_add_neg] using
      upper_translation_relation κ b c (x, y, z) q' hq'
  exact (mul_eq_zero.mp (neg_eq_zero.mp hδ)).resolve_left (inv_ne_zero hκ)

/-- The entire family has one common triangular orientation. The carrier may
be infinite: only the range of its upper-right coordinate must be finite. -/
theorem common_triangular_orientation [CharZero K] (κ : K) (hκ : κ ≠ 0)
    (b c : X → K) (hb : (Set.range b).Finite)
    (hex : ∀ q, ∃ q', LocalEquation (fun x ↦ matrix κ (b x) (c x)) q q') :
    (∀ x, b x = 0) ∨ (∀ x, c x = 0) := by
  classical
  by_cases hzero : ∀ x, b x = 0
  · exact Or.inl hzero
  · push Not at hzero
    obtain ⟨y, hy⟩ := hzero
    exact Or.inr fun z ↦
      (mul_eq_zero.mp (cross_product_eq_zero κ hκ b c hb hex y z)).resolve_left hy

/-- Finite upper-coordinate range removes the upper-left regularity premise
from the constant-determinant theorem in characteristic zero. -/
theorem tetrahedron_of_finite_range [CharZero K] (κ : K) (hκ : κ ≠ 0)
    (b c : X → K) (hb : (Set.range b).Finite) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation (fun x ↦ matrix κ (b x) (c x)) q q' ↔ q' = R q) :
    IsTetrahedronMap R := by
  apply RegularConstantDeterminantLax.tetrahedron_of_local_iff κ hκ b c _ R h
  intro x
  rw [cross_product_eq_zero κ hκ b c hb (fun q ↦ ⟨R q, (h q (R q)).mpr rfl⟩) x x,
    add_zero]
  exact hκ

/-- In particular, the implication holds on every finite carrier in
characteristic zero, without any entry-wise nonvanishing assumption. -/
theorem tetrahedron_of_finite_carrier [CharZero K] [Finite X] (κ : K) (hκ : κ ≠ 0)
    (b c : X → K) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation (fun x ↦ matrix κ (b x) (c x)) q q' ↔ q' = R q) :
    IsTetrahedronMap R :=
  tetrahedron_of_finite_range κ hκ b c (Set.finite_range b) R h

end IntegrableSystems.Simplex.TrackT.FiniteConstantDeterminantLax
