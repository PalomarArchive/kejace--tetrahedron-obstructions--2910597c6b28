module

public import IntegrableSystems.Simplex.TGL2BirCurveGeneric.Classification

/-!
# Curve families with fibrewise rational local maps: `deg c ≤ 1` and `deg b ≤ 1`

Let `A(t) = [[a(t), b(t)], [c(t), d(t)]]` with `a, b, c, d ∈ K[t]`, labels `t ∈ K`, and let
`R : K³ → K³` be any map. `natDegree_lowerLeft_le_one`: over a field of characteristic zero,
suppose that for generic outer inputs `(x, z)` we have `a(x) d(z) ≠ 0` and there are polynomials
`N, D` in the middle input `y`, `D ≠ 0`, such that for infinitely many `y`

* `(x, y, z) ↦ R(x, y, z)` solves the original local equation, and
* the middle output is `N(y) / D(y)`.

Then `deg c ≤ 1`. `natDegree_upperRight_le_one` is the same statement for the inverse local map
`R'` (with outer outputs `(u, w)`, middle output `v` and middle input `R'(u, v, w).2.1`), giving
`deg b ≤ 1`. The hypotheses hold for a local map, or inverse local map, given by rational
functions of the three labels whose middle component does not vanish identically on the
slices; this file does not derive rationality from generic uniqueness (see the header of
`Classification.lean` for why that would fail over non-closed fields).

Consequence for T-GL2-BIR on label curves. For a birational curve family (local map and inverse
local map rational) with `a ≠ 0` and `d ≠ 0`, both `c` and `b` are constant or of degree one, so
`c` or `b` is a coordinate of the curve unless both are constant.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2BirCurveGeneric.Classification

open Polynomial
open IntegrableSystems.Simplex.TGL2Algebraic (Generically)
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge

variable {K : Type*} [Field K]

/-- Clearing the denominator in `c(n / e)`. -/
theorem pow_mul_aeval_div {F : Type*} [Field F] [Algebra K F] (c : K[X]) (n e : F) (he : e ≠ 0) :
    e ^ c.natDegree * aeval (n / e) c =
      ∑ i ∈ Finset.range (c.natDegree + 1), algebraMap K F (c.coeff i) * n ^ i *
        e ^ (c.natDegree - i) := by
  rw [aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ c.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Algebra.smul_def, div_pow, ← pow_sub_mul_pow e hi']
  field_simp

/-- The numerator of `c(N / D)`. -/
noncomputable def numer (c N D : K[X]) : K[X] :=
  ∑ i ∈ Finset.range (c.natDegree + 1), Polynomial.C (c.coeff i) * N ^ i * D ^ (c.natDegree - i)

theorem eval_numer (c N D : K[X]) (y : K) (hy : D.eval y ≠ 0) :
    (numer c N D).eval y = D.eval y ^ c.natDegree * c.eval (N.eval y / D.eval y) := by
  have e := pow_mul_aeval_div (F := K) c (N.eval y) (D.eval y) hy
  rw [coe_aeval_eq_eval] at e
  rw [e, numer, eval_finsetSum]
  simp

theorem algebraMap_numer (c N D : K[X]) (hD : D ≠ 0) :
    algebraMap K[X] (RatFunc K) (numer c N D) =
      algebraMap K[X] (RatFunc K) D ^ c.natDegree *
        aeval (algebraMap K[X] (RatFunc K) N / algebraMap K[X] (RatFunc K) D) c := by
  have hD' : algebraMap K[X] (RatFunc K) D ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hD
  rw [pow_mul_aeval_div c _ _ hD', numer, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_pow, IsScalarTower.algebraMap_apply K K[X] (RatFunc K),
    Polynomial.algebraMap_eq]

/-- **Interpolation.** If `c(N(y) / D(y)) = P(y)` at infinitely many `y` with `D(y) ≠ 0`, then
`c(N / D) = P` in `K(y)`. -/
theorem aeval_eq_of_infinite {c N D P : K[X]} (hD : D ≠ 0)
    (hS : {y | D.eval y ≠ 0 ∧ c.eval (N.eval y / D.eval y) = P.eval y}.Infinite) :
    aeval (algebraMap K[X] (RatFunc K) N / algebraMap K[X] (RatFunc K) D) c =
      algebraMap K[X] (RatFunc K) P := by
  have hH : numer c N D - P * D ^ c.natDegree = 0 := by
    refine eq_zero_of_infinite_isRoot _ (hS.mono fun y hy ↦ ?_)
    obtain ⟨hy0, hy⟩ := hy
    simp only [Set.mem_ofPred_eq, IsRoot, eval_sub, eval_mul, eval_pow, eval_numer c N D y hy0, hy]
    ring
  have hD' : algebraMap K[X] (RatFunc K) D ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hD
  have e := congrArg (algebraMap K[X] (RatFunc K)) (sub_eq_zero.mp hH)
  rw [algebraMap_numer c N D hD, map_mul, map_pow, mul_comm (algebraMap _ _ P)] at e
  exact mul_left_cancel₀ (pow_ne_zero _ hD') e

/-- The block `[[a(t), b(t)], [c(t), d(t)]]`. -/
noncomputable def curveBlock (a b c d : K[X]) (t : K) : Matrix (Fin 2) (Fin 2) K :=
  !![a.eval t, b.eval t; c.eval t, d.eval t]

variable [CharZero K]

/-- The general step: a fibrewise rational solution of `c(V(y)) = α c(y) + β`. -/
theorem natDegree_le_one_of_fibrewise (a c d : K[X]) (v : (Fin 2 → K) → K → K)
    (h : Generically fun pt : Fin 2 → K ↦ a.eval (pt 0) * d.eval (pt 1) ≠ 0 ∧
      ∃ N D : K[X], D ≠ 0 ∧ {y | D.eval y ≠ 0 ∧
        c.eval (v pt y) = a.eval (pt 0) * d.eval (pt 1) * c.eval y +
          c.eval (pt 0) * c.eval (pt 1) ∧ v pt y * D.eval y = N.eval y}.Infinite) :
    c.natDegree ≤ 1 := by
  refine natDegree_le_one_of_rational a c d (h.mono fun pt hpt ↦ ?_)
  obtain ⟨hα, N, D, hD, hS⟩ := hpt
  refine ⟨hα, algebraMap K[X] (RatFunc K) N / algebraMap K[X] (RatFunc K) D, ?_⟩
  refine aeval_eq_of_infinite hD (hS.mono fun y hy ↦ ?_)
  obtain ⟨hy0, hy, hv⟩ := hy
  refine ⟨hy0, ?_⟩
  rw [← hv, mul_div_cancel_right₀ _ hy0, hy]
  simp

/-- **`deg c ≤ 1` for fibrewise rational local maps.** -/
theorem natDegree_lowerLeft_le_one (a b c d : K[X]) (R : Triple K → Triple K)
    (h : Generically fun pt : Fin 2 → K ↦ a.eval (pt 0) * d.eval (pt 1) ≠ 0 ∧
      ∃ N D : K[X], D ≠ 0 ∧ {y | D.eval y ≠ 0 ∧
        LocalEquation (curveBlock a b c d) (pt 0, y, pt 1) (R (pt 0, y, pt 1)) ∧
          (R (pt 0, y, pt 1)).2.1 * D.eval y = N.eval y}.Infinite) :
    c.natDegree ≤ 1 := by
  refine natDegree_le_one_of_fibrewise a c d (fun pt y ↦ (R (pt 0, y, pt 1)).2.1)
    (h.mono fun pt hpt ↦ ?_)
  obtain ⟨hα, N, D, hD, hS⟩ := hpt
  refine ⟨hα, N, D, hD, hS.mono fun y hy ↦ ?_⟩
  obtain ⟨hy0, hl, hv⟩ := hy
  refine ⟨hy0, ?_, hv⟩
  have e := entry_three_one (curveBlock a b c d) hl
  simpa [curveBlock] using e

/-- **`deg b ≤ 1` for fibrewise rational inverse local maps.** Here `R'` sends an output
`(u, v, w)` to an input, and the hypothesis is the analogue of `natDegree_lowerLeft_le_one`
for the middle input as a function of the middle output `v`. -/
theorem natDegree_upperRight_le_one (a b c d : K[X]) (R' : Triple K → Triple K)
    (h : Generically fun pt : Fin 2 → K ↦ a.eval (pt 0) * d.eval (pt 1) ≠ 0 ∧
      ∃ N D : K[X], D ≠ 0 ∧ {v | D.eval v ≠ 0 ∧
        LocalEquation (curveBlock a b c d) (R' (pt 0, v, pt 1)) (pt 0, v, pt 1) ∧
          (R' (pt 0, v, pt 1)).2.1 * D.eval v = N.eval v}.Infinite) :
    b.natDegree ≤ 1 := by
  refine natDegree_le_one_of_fibrewise a b d (fun pt v ↦ (R' (pt 0, v, pt 1)).2.1)
    (h.mono fun pt hpt ↦ ?_)
  obtain ⟨hα, N, D, hD, hS⟩ := hpt
  refine ⟨hα, N, D, hD, hS.mono fun v hv' ↦ ?_⟩
  obtain ⟨hv0, hl, hv⟩ := hv'
  refine ⟨hv0, ?_, hv⟩
  have e := entry_one_three (curveBlock a b c d) hl
  simpa [curveBlock] using e

end IntegrableSystems.Simplex.TGL2BirCurveGeneric.Classification
