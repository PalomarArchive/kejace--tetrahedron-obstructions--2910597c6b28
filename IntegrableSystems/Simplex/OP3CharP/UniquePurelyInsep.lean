module

public import IntegrableSystems.Simplex.TGL2BirCurveClass.LocalSystem
public import Mathlib.FieldTheory.SeparableDegree

/-!
# Generically unique solutions in characteristic `p` are purely inseparable over `K(y)`

In characteristic zero, `TGL2BirCurveClass.UniqueRational` proves that a polynomial system over
`K[y]` with a unique solution at each `y` in an infinite set `S` has a `K(y)`-rational solution,
using separability of finite extensions of `K(y)`.

In positive characteristic `p > 0` over an algebraically closed field `K`, the exact same
`pairIdeal` / Chevalley spreading-out argument yields `Subsingleton (A →ₐ[K(y)] L)` for the
residue field `A = K(y)[V] / m` and `L = AlgebraicClosure (K(y))`, hence `Field.finSepDegree K(y) A = 1`.
By `minpoly.natSepDegree_eq_one_iff_pow_mem`, every coordinate `r j ∈ A` satisfies
`(r j) ^ (p ^ e) ∈ K(y)` for some `e : ℕ`:

* `exists_purelyInsep_point`: there exists a common zero `r : σ → A` in a finite purely
  inseparable field extension `A / K(y)` (`∀ j, ∃ e, (r j) ^ (p ^ e) ∈ (algebraMap (RatFunc K) A).range`).
* `exists_frobenius_rational_of_unique`: spreading out gives a uniform exponent `e : ℕ` and
  polynomials `N : σ → K[X]`, `D : K[X]` (`D ≠ 0`) such that
  `(s y j) ^ (p ^ e) * D.eval y = (N j).eval y` for all `y ∈ S` with `D.eval y ≠ 0`.
* `exists_frobenius_rational_output`: specialization to the local equation of a polynomial curve
  `curveBlock a b c d` along a one-parameter slice `P : Fin 3 → K[X]`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.OP3CharP

open Polynomial
open IntegrableSystems.Simplex.TGL2BirCurveClass
  (IsSol pairIdeal not_hasZeroAt_pairIdeal const_mem_span_eq_zero map_span_ne_top
    eval₂_quotient_eq_zero exists_const_mem exists_spread spec localSystem inTriple
    outCoord isSol_localSystem_iff UniqueAt)
open IntegrableSystems.Simplex.TGL2BirCurveGeneric.Classification (curveBlock)

section PurelyInsep

universe u v

variable {K : Type u} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
  {σ : Type v} [Finite σ]

/-- In characteristic `p`, `RatFunc K` has characteristic `p`. -/
instance ratFunc_charP : CharP (RatFunc K) p :=
  charP_of_injective_ringHom (RatFunc.C_injective (K := K)) p

/-- **Purely inseparable generic solution over `K(y)`.**
In characteristic `p > 0` over an algebraically closed field `K`, a polynomial system over `K[y]`
with a unique solution at every point of an infinite set `S` has a common zero in a finite
field extension `A / K(y)` in which every coordinate has a `p^e`-th power in `K(y)`. -/
theorem exists_purelyInsep_point (F : Set (MvPolynomial σ K[X])) (S : Set K) (hS : S.Infinite)
    (s : K → σ → K) (h : ∀ y ∈ S, ∀ pt, IsSol F y pt ↔ pt = s y) :
    ∃ (e : ℕ) (r : σ → RatFunc K) (A : Type (max u v)) (_ : Field A) (_ : Algebra (RatFunc K) A)
      (z : σ → A),
      (∀ f ∈ F, MvPolynomial.eval₂ ((algebraMap (RatFunc K) A).comp (algebraMap K[X] (RatFunc K))) z f = 0) ∧
      (∀ j, z j ^ (p ^ e) = algebraMap (RatFunc K) A (r j)) := by
  classical
  have hF : ∀ q, MvPolynomial.C q ∈ Ideal.span F → q = 0 :=
    const_mem_span_eq_zero hS (fun y hy ↦ (h y hy (s y)).mpr rfl)
  have hpair : ∀ j : σ, ∃ c : K[X], c ≠ 0 ∧ MvPolynomial.C c ∈ pairIdeal F j := fun j ↦
    exists_const_mem _ S hS fun y hy ↦ not_hasZeroAt_pairIdeal (h y hy) j
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ (map_span_ne_top F hF)
  let _ : Field (MvPolynomial σ (RatFunc K) ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType (RatFunc K) (MvPolynomial σ (RatFunc K) ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ _ m)
      (Ideal.Quotient.mkₐ_surjective _ m)
  have : Module.Finite (RatFunc K) (MvPolynomial σ (RatFunc K) ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing _ _
  have : Algebra.IsAlgebraic (RatFunc K) (MvPolynomial σ (RatFunc K) ⧸ m) :=
    Algebra.IsAlgebraic.of_finite (RatFunc K) _
  set L := AlgebraicClosure (RatFunc K)
  have hinj : Function.Injective
      ((algebraMap (RatFunc K) L).comp (algebraMap K[X] (RatFunc K))) :=
    (algebraMap (RatFunc K) L).injective.comp (RatFunc.algebraMap_injective K)
  have hsub : Subsingleton (MvPolynomial σ (RatFunc K) ⧸ m →ₐ[RatFunc K] L) := by
    refine ⟨fun φ ψ ↦ ?_⟩
    have hx : ∀ j, φ (Ideal.Quotient.mk m (MvPolynomial.X j)) =
        ψ (Ideal.Quotient.mk m (MvPolynomial.X j)) := by
      intro j
      by_contra hne
      obtain ⟨c, hc0, hc⟩ := hpair j
      let Z : Option (σ ⊕ σ) → L := fun o ↦ match o with
        | none => (φ (Ideal.Quotient.mk m (MvPolynomial.X j)) -
            ψ (Ideal.Quotient.mk m (MvPolynomial.X j)))⁻¹
        | some (Sum.inl i) => φ (Ideal.Quotient.mk m (MvPolynomial.X i))
        | some (Sum.inr i) => ψ (Ideal.Quotient.mk m (MvPolynomial.X i))
      have hker : pairIdeal F j ≤ RingHom.ker (MvPolynomial.eval₂Hom
          ((algebraMap (RatFunc K) L).comp (algebraMap K[X] (RatFunc K))) Z) := by
        refine Ideal.span_le.mpr ?_
        rintro g ((⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩) | hg)
        · rw [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom,
            MvPolynomial.eval₂_rename]
          exact eval₂_quotient_eq_zero F m hle φ hf
        · rw [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom,
            MvPolynomial.eval₂_rename]
          exact eval₂_quotient_eq_zero F m hle ψ hf
        · rw [Set.mem_singleton_iff] at hg
          rw [hg, SetLike.mem_coe, RingHom.mem_ker]
          simp only [map_sub, map_mul, map_one, MvPolynomial.coe_eval₂Hom,
            MvPolynomial.eval₂_X, Z]
          rw [mul_inv_cancel₀ (sub_ne_zero.mpr hne), sub_self]
      have e := RingHom.mem_ker.mp (hker hc)
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C] at e
      exact hc0 (hinj (by rw [e, map_zero]))
    refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i ↦ ?_)
    simpa using hx i
  have hcard : Field.finSepDegree (RatFunc K) (MvPolynomial σ (RatFunc K) ⧸ m) = 1 := by
    rw [Field.finSepDegree_eq_of_isAlgClosed (RatFunc K) (MvPolynomial σ (RatFunc K) ⧸ m) L]
    let _ : Unique (MvPolynomial σ (RatFunc K) ⧸ m →ₐ[RatFunc K] L) :=
      uniqueOfSubsingleton (IsAlgClosed.lift (M := L))
    exact Nat.card_unique
  have hpure : ∀ x : MvPolynomial σ (RatFunc K) ⧸ m,
      ∃ n : ℕ, x ^ (p ^ n) ∈ (algebraMap (RatFunc K) (MvPolynomial σ (RatFunc K) ⧸ m)).range := by
    intro x
    have hsep : (minpoly (RatFunc K) x).natSepDegree = 1 := by
      have hdvd := Field.finSepDegree_mul_finSepDegree_of_isAlgebraic
        (RatFunc K)
        (IntermediateField.adjoin (RatFunc K) ({x} : Set (MvPolynomial σ (RatFunc K) ⧸ m)))
        (MvPolynomial σ (RatFunc K) ⧸ m)
      rw [IntermediateField.finSepDegree_adjoin_simple_eq_natSepDegree
        (RatFunc K) (MvPolynomial σ (RatFunc K) ⧸ m)
        ((Algebra.IsAlgebraic.of_finite (RatFunc K) _).isAlgebraic x),
        hcard] at hdvd
      exact Nat.eq_one_of_mul_eq_one_right hdvd
    exact (minpoly.natSepDegree_eq_one_iff_pow_mem p).mp hsep
  let z : σ → MvPolynomial σ (RatFunc K) ⧸ m := fun j ↦ Ideal.Quotient.mk m (MvPolynomial.X j)
  choose nj rj hrj using fun j ↦ hpure (z j)
  -- Take a uniform exponent `e` ≥ every `nj j` (since `σ` is finite)!
  let _ : Fintype σ := Fintype.ofFinite σ
  set e : ℕ := Finset.univ.sup nj
  let r : σ → RatFunc K := fun j ↦ (rj j) ^ (p ^ (e - nj j))
  refine ⟨e, r, MvPolynomial σ (RatFunc K) ⧸ m, inferInstance, inferInstance, z, ?_, ?_⟩
  · intro f hf
    have ev := eval₂_quotient_eq_zero F m hle (AlgHom.id (RatFunc K) _) hf
    simpa only [AlgHom.id_apply, AlgHom.coe_id, id_eq] using ev
  · intro j
    have hle_j : nj j ≤ e := Finset.le_sup (Finset.mem_univ j)
    have hexp : p ^ e = p ^ (nj j) * p ^ (e - nj j) := by
      rw [← pow_add, Nat.add_sub_cancel' hle_j]
    calc z j ^ (p ^ e) = (z j ^ (p ^ nj j)) ^ (p ^ (e - nj j)) := by rw [hexp, pow_mul]
      _ = (algebraMap (RatFunc K) _ (rj j)) ^ (p ^ (e - nj j)) := by rw [hrj j]
      _ = algebraMap (RatFunc K) _ ((rj j) ^ (p ^ (e - nj j))) := (map_pow _ _ _).symm

/-- **Generically unique solutions in char `p` are Frobenius-rational.**
There exist `e : ℕ` and polynomials `N : σ → K[X]`, `D : K[X]` (`D ≠ 0`) such that
`(s y j) ^ (p ^ e) * D.eval y = (N j).eval y` for all `y ∈ S` with `D.eval y ≠ 0`. -/
theorem exists_frobenius_rational_of_unique (F : Set (MvPolynomial σ K[X])) (S : Set K)
    (hS : S.Infinite) (s : K → σ → K) (h : ∀ y ∈ S, ∀ pt, IsSol F y pt ↔ pt = s y) :
    ∃ (e : ℕ) (N : σ → K[X]) (D : K[X]), D ≠ 0 ∧
      ∀ y ∈ S, D.eval y ≠ 0 → ∀ j, (s y j) ^ (p ^ e) * D.eval y = (N j).eval y := by
  classical
  obtain ⟨e, r, A, _, _, z, hz, hzr⟩ := exists_purelyInsep_point (p := p) F S hS s h
  obtain ⟨⟨b, hb⟩, hint⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors K[X]) r
  choose N hN using fun j ↦ (hint j : ∃ n, algebraMap K[X] (RatFunc K) n = b • r j)
  set F' : Set (MvPolynomial σ K[X]) := F ∪ Set.range (fun j ↦
    MvPolynomial.C b * (MvPolynomial.X j) ^ (p ^ e) - MvPolynomial.C (N j)) with hF'
  have hconst : ∀ q, MvPolynomial.C q ∈ Ideal.span F' → q = 0 := by
    intro q hq
    let φ := (algebraMap (RatFunc K) A).comp (algebraMap K[X] (RatFunc K))
    have hker : Ideal.span F' ≤ RingHom.ker (MvPolynomial.eval₂Hom φ z) := by
      refine Ideal.span_le.mpr ?_
      rintro g (hg | ⟨j, rfl⟩)
      · exact RingHom.mem_ker.mpr (hz g hg)
      · rw [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_sub,
          MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_C,
          MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, hzr j, sub_eq_zero]
        simp only [φ, RingHom.comp_apply, ← map_mul]
        congr 1
        rw [hN j, Algebra.smul_def]
    have ev := RingHom.mem_ker.mp (hker hq)
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C] at ev
    exact RatFunc.algebraMap_injective K ((algebraMap (RatFunc K) A).injective (by simpa [φ] using ev))
  obtain ⟨f, hf0, hf⟩ := exists_spread (Ideal.span F') hconst
  refine ⟨e, fun j ↦ N j * f, b * f, mul_ne_zero (nonZeroDivisors.ne_zero hb) hf0,
    fun y hy hD j ↦ ?_⟩
  simp only [eval_mul] at hD ⊢
  obtain ⟨pt, hpt⟩ := hf y (right_ne_zero_of_mul hD)
  have hsol : IsSol F y pt := fun g hg ↦ hpt g (Ideal.subset_span (Set.mem_union_left _ hg))
  have hzs := (h y hy pt).mp hsol
  have hj := hpt _ (Ideal.subset_span (Set.mem_union_right _ ⟨j, rfl⟩))
  simp only [map_sub, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X, coe_evalRingHom,
    MvPolynomial.eval_C, MvPolynomial.eval_X] at hj
  rw [← hzs]
  linear_combination f.eval y * hj

/-- **Frobenius-rational outputs along a one-parameter slice of a curve family in char `p`.** -/
theorem exists_frobenius_rational_output (a b c d : K[X]) (P : Fin 3 → K[X])
    (R : Triple K → Triple K) (S : Set K) (hS : S.Infinite)
    (h : ∀ y ∈ S, UniqueAt (curveBlock a b c d) R (inTriple P y)) (j : Fin 3) :
    ∃ (e : ℕ) (N D : K[X]), D ≠ 0 ∧
      ∀ y ∈ S, D.eval y ≠ 0 → (outCoord (R (inTriple P y)) j) ^ (p ^ e) * D.eval y = N.eval y := by
  obtain ⟨e, N, D, hD, H⟩ := exists_frobenius_rational_of_unique (p := p) (localSystem a b c d P)
    S hS (fun y ↦ outCoord (R (inTriple P y))) fun y hy pt ↦ by
      rw [isSol_localSystem_iff, h y hy]
      constructor
      · intro ev
        rw [← ev]
        funext i
        fin_cases i <;> rfl
      · intro ev
        rw [ev]
        rfl
  exact ⟨e, N j, D, hD, fun y hy hy0 ↦ H y hy hy0 j⟩

end PurelyInsep

end IntegrableSystems.Simplex.OP3CharP
