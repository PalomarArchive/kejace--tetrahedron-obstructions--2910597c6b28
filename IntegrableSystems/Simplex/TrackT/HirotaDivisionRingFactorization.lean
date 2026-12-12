module

public import IntegrableSystems.Simplex.TrackT.HirotaDivisionRingLax

/-!
# Ordered Hirota six-factor uniqueness

The four-by-four product printed after Corollary 2.4 of Doliwa--Kashaev,
arXiv:2005.11840, §2.2, admits ordered recovery from three nonzero parameters.
This file proves the product and its injectivity; actual tetrahedron paths
and their chart memberships are separate obligations.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.HirotaDivisionRingFactorization

open RefactorizationPrinciple

section Ring

variable {K : Type*} [Ring K]

/-- The source block `[[y,1],[1,0]]` on planes `(12,13,23,14,24,34)`. -/
def factor (i : Fin 6) (y : K) : Matrix (Fin 4) (Fin 4) K :=
  ![!![y, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
    !![y, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1],
    !![1, 0, 0, 0; 0, y, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1],
    !![y, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, 0],
    !![1, 0, 0, 0; 0, y, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0],
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, y, 1; 0, 0, 1, 0]] i

/-- The exact reverse six-factor product, with no commutation of scalar factors. -/
theorem reverse_product (s : State K) :
    reverseProduct factor s =
      !![s 3 * s 1 * s 0, s 3 * s 1, s 3, 1;
        s 1 * s 0 + s 4 * s 0 + s 4 * s 2, s 1 + s 4, 1, 0;
        s 0 + s 2 + s 5, 1, 0, 0;
        1, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [reverseProduct, word, factor, Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals first | noncomm_ring | abel

end Ring

section DivisionRing

variable {K : Type*} [DivisionRing K]

/-- Only the second, fourth and fifth parameters are required to be nonzero. -/
def Regular (s : State K) : Prop := s 1 ≠ 0 ∧ s 3 ≠ 0 ∧ s 4 ≠ 0

/-- Ordered recovery needs the three pivots only on the first of the two tuples. -/
theorem reverse_parameters_eq (s t : State K) (hs : Regular s)
    (h : reverseProduct factor s = reverseProduct factor t) : s = t := by
  rw [reverse_product, reverse_product] at h
  have hd : s 3 = t 3 := congrArg (fun m ↦ m 0 2) h
  have hdb : s 3 * s 1 = t 3 * t 1 := congrArg (fun m ↦ m 0 1) h
  have hdba : s 3 * s 1 * s 0 = t 3 * t 1 * t 0 := congrArg (fun m ↦ m 0 0) h
  have hbe : s 1 + s 4 = t 1 + t 4 := congrArg (fun m ↦ m 1 1) h
  have hrow : s 1 * s 0 + s 4 * s 0 + s 4 * s 2 =
      t 1 * t 0 + t 4 * t 0 + t 4 * t 2 := congrArg (fun m ↦ m 1 0) h
  have hsum : s 0 + s 2 + s 5 = t 0 + t 2 + t 5 := congrArg (fun m ↦ m 2 0) h
  have hb : s 1 = t 1 := by
    apply mul_left_cancel₀ hs.2.1
    simpa only [hd] using hdb
  have ha : s 0 = t 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hs.2.1 hs.1)
    simpa only [hd, hb] using hdba
  have he : s 4 = t 4 := by
    apply add_left_cancel (a := s 1)
    simpa only [hb] using hbe
  have hc : s 2 = t 2 := by
    apply mul_left_cancel₀ hs.2.2
    apply add_left_cancel (a := s 1 * s 0 + s 4 * s 0)
    simpa only [ha, hb, he] using hrow
  have hf : s 5 = t 5 := by
    apply add_left_cancel (a := s 0 + s 2)
    simpa only [ha, hc] using hsum
  funext i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hf

/-- The reverse six-factor product is injective on the explicit three-pivot chart. -/
theorem reverse_injOn : Set.InjOn (reverseProduct (factor (K := K))) {s | Regular s} := by
  intro s hs t _ h
  exact reverse_parameters_eq s t hs h

end DivisionRing

end IntegrableSystems.Simplex.TrackT.HirotaDivisionRingFactorization
