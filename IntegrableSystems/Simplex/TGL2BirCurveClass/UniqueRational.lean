module

public import IntegrableSystems.Simplex.TGL2BirCurveClass.Spread
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.MvPolynomial.Localization

/-!
# A generically unique solution of a polynomial system over `K[y]` is rational in `y`

Let `K` be an algebraically closed field of characteristic zero and `F` a set of polynomials in
finitely many variables `V = (V_j)_{j ∈ σ}` with coefficients in `K[y]`. For `y₀ ∈ K` let
`IsSol F y₀ p` say that `p ∈ K^σ` is a common zero of the specialized system `F(y₀, V)`.

`exists_rational_of_unique`: suppose that for every `y₀` in an infinite set `S` the
specialized system has exactly one solution `s(y₀)`. Then there are polynomials `N_j, D ∈ K[y]`,
`D ≠ 0`, with `s(y₀)_j D(y₀) = N_j(y₀)` for every `y₀ ∈ S` with `D(y₀) ≠ 0`. So `s` agrees on
`S` with a rational map, outside finitely many points.

Proof.

1. `const_mem_span_eq_zero`: `F` generates an ideal without nonzero constants (otherwise there
   would be no solutions at almost every `y₀`). So `F` has a common zero in the residue field `A`
   of a maximal ideal of `K(y)[V]` (`map_span_ne_top`); `A` is a finite extension of `K(y)`.
2. `not_hasZeroAt_pairIdeal`, `exists_const_mem` (`Spread.lean`): for each coordinate `j` the
   doubled system "two solutions with different `j`-th coordinate" has no solution at the points
   of `S`, so its ideal contains a nonzero element of `K[y]`. Hence two `K(y)`-embeddings of `A`
   into an algebraic closure `L` of `K(y)` agree on every coordinate, so they are equal.
3. In characteristic zero `A / K(y)` is separable, so the number of embeddings is `[A : K(y)]`
   (`AlgHom.natCard_of_splits`). Hence `A = K(y)` and `F` has a common zero `r ∈ K(y)^σ`
   (`exists_ratPoint`).
4. Adding the equations `D V_j = N_j` (where `r_j = N_j / D`) keeps the ideal free of nonzero
   constants, and spreading out (`exists_spread`) gives `s(y₀) = N(y₀) / D(y₀)` at all but
   finitely many `y₀ ∈ S`.

The hypotheses are needed: over `ℝ` the equation `V³ = y³ + 1` has the unique solution
`∛(y³ + 1)`, which is not rational (`RealCube.lean`).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2BirCurveClass

open Polynomial

variable {K : Type*} [Field K] {σ : Type*}

/-- `p` is a common zero of the specialization at `y₀` of the polynomials in `F`. -/
def IsSol (F : Set (MvPolynomial σ K[X])) (y₀ : K) (p : σ → K) : Prop :=
  ∀ f ∈ F, MvPolynomial.eval p (spec y₀ f) = 0

theorem isSol_span {F : Set (MvPolynomial σ K[X])} {y₀ : K} {p : σ → K} (h : IsSol F y₀ p) :
    ∀ g ∈ Ideal.span F, MvPolynomial.eval p (spec y₀ g) = 0 := by
  have hle : Ideal.span F ≤ RingHom.ker ((MvPolynomial.eval p).comp (spec y₀)) :=
    Ideal.span_le.mpr fun f hf ↦ RingHom.mem_ker.mpr (h f hf)
  exact fun g hg ↦ RingHom.mem_ker.mp (hle hg)

/-- The doubled system: two solutions (variables `some (inl i)` and `some (inr i)`) whose
`j`-th coordinates differ (the Rabinowitsch variable `none` inverts the difference). -/
noncomputable def pairIdeal (F : Set (MvPolynomial σ K[X])) (j : σ) :
    Ideal (MvPolynomial (Option (σ ⊕ σ)) K[X]) :=
  Ideal.span (MvPolynomial.rename (fun i ↦ some (Sum.inl i)) '' F ∪
    MvPolynomial.rename (fun i ↦ some (Sum.inr i)) '' F ∪
    {(MvPolynomial.X (some (Sum.inl j)) - MvPolynomial.X (some (Sum.inr j))) *
      MvPolynomial.X none - 1})

/-- A unique solution leaves the doubled system without solutions. -/
theorem not_hasZeroAt_pairIdeal {F : Set (MvPolynomial σ K[X])} {y₀ : K} {s : σ → K}
    (h : ∀ p, IsSol F y₀ p ↔ p = s) (j : σ) : ¬ HasZeroAt (pairIdeal F j) y₀ := by
  rintro ⟨z, hz⟩
  have h1 : IsSol F y₀ (fun i ↦ z (some (Sum.inl i))) := fun f hf ↦ by
    have e := hz _ (Ideal.subset_span (Set.mem_union_left _ (Set.mem_union_left _ ⟨f, hf, rfl⟩)))
    rwa [MvPolynomial.map_rename, MvPolynomial.eval_rename] at e
  have h2 : IsSol F y₀ (fun i ↦ z (some (Sum.inr i))) := fun f hf ↦ by
    have e := hz _ (Ideal.subset_span (Set.mem_union_left _ (Set.mem_union_right _ ⟨f, hf, rfl⟩)))
    rwa [MvPolynomial.map_rename, MvPolynomial.eval_rename] at e
  have e1 : z (some (Sum.inl j)) = s j := congrFun ((h _).mp h1) j
  have e2 : z (some (Sum.inr j)) = s j := congrFun ((h _).mp h2) j
  have h3 := hz _ (Ideal.subset_span (Set.mem_union_right _ (Set.mem_singleton _)))
  simp only [map_sub, map_mul, MvPolynomial.map_X, map_one, MvPolynomial.eval_X] at h3
  rw [e1, e2, sub_self, zero_mul, zero_sub, neg_eq_zero] at h3
  exact one_ne_zero h3

/-- A system with solutions at infinitely many parameter values generates an ideal without
nonzero constants. -/
theorem const_mem_span_eq_zero {F : Set (MvPolynomial σ K[X])} {S : Set K} (hS : S.Infinite)
    {s : K → σ → K} (h : ∀ y ∈ S, IsSol F y (s y)) (p : K[X])
    (hp : MvPolynomial.C p ∈ Ideal.span F) : p = 0 := by
  by_contra hp0
  obtain ⟨y₀, hy₀S, hy₀⟩ := (hS.sdiff (p.rootSet_finite K)).nonempty
  have e := isSol_span (h y₀ hy₀S) _ hp
  simp only [MvPolynomial.map_C, coe_evalRingHom, MvPolynomial.eval_C] at e
  exact hy₀ ((mem_rootSet).mpr ⟨hp0, by simpa using e⟩)

/-- Over `K(y)`, a system generating an ideal without nonzero constants of `K[y]` generates a
proper ideal. -/
theorem map_span_ne_top (F : Set (MvPolynomial σ K[X]))
    (hF : ∀ p, MvPolynomial.C p ∈ Ideal.span F → p = 0) :
    Ideal.map (MvPolynomial.map (algebraMap K[X] (RatFunc K))) (Ideal.span F) ≠ ⊤ := by
  let _ := MvPolynomial.algebraMvPolynomial (σ := σ) (R := K[X]) (S := RatFunc K)
  have : IsLocalization ((nonZeroDivisors K[X]).map (MvPolynomial.C (σ := σ)))
      (MvPolynomial σ (RatFunc K)) := MvPolynomial.isLocalization _ _
  intro htop
  have h1 : (1 : MvPolynomial σ (RatFunc K)) ∈ Ideal.map
      (algebraMap (MvPolynomial σ K[X]) (MvPolynomial σ (RatFunc K))) (Ideal.span F) := by
    rw [MvPolynomial.algebraMap_def, htop]
    trivial
  obtain ⟨⟨⟨a, ha⟩, ⟨mm, hm⟩⟩, e⟩ := (IsLocalization.mem_map_algebraMap_iff
    (M := (nonZeroDivisors K[X]).map (MvPolynomial.C (σ := σ)))
    (S := MvPolynomial σ (RatFunc K))).mp h1
  obtain ⟨m', hm', rfl⟩ := hm
  have hCa : MvPolynomial.C m' = a := by
    refine MvPolynomial.map_injective _ (RatFunc.algebraMap_injective K) ?_
    rw [one_mul] at e
    exact e
  exact nonZeroDivisors.ne_zero hm' (hF m' (hCa ▸ ha))

section Galois

variable [Finite σ]

omit [Finite σ] in
/-- Evaluating the system at the image of the coordinates under a `K(y)`-algebra map out of the
residue field. -/
theorem eval₂_quotient_eq_zero (F : Set (MvPolynomial σ K[X]))
    (m : Ideal (MvPolynomial σ (RatFunc K)))
    (hle : Ideal.map (MvPolynomial.map (algebraMap K[X] (RatFunc K))) (Ideal.span F) ≤ m)
    {B : Type*} [CommRing B] [Algebra (RatFunc K) B]
    (φ : (MvPolynomial σ (RatFunc K) ⧸ m) →ₐ[RatFunc K] B) {f : MvPolynomial σ K[X]}
    (hf : f ∈ F) :
    MvPolynomial.eval₂ ((algebraMap (RatFunc K) B).comp (algebraMap K[X] (RatFunc K)))
      (fun i ↦ φ (Ideal.Quotient.mk m (MvPolynomial.X i))) f = 0 := by
  have hφ : φ.comp (Ideal.Quotient.mkₐ (RatFunc K) m) =
      MvPolynomial.aeval (fun i ↦ φ (Ideal.Quotient.mk m (MvPolynomial.X i))) :=
    MvPolynomial.algHom_ext fun i ↦ by simp
  have h0 : Ideal.Quotient.mk m (MvPolynomial.map (algebraMap K[X] (RatFunc K)) f) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.mem_map_of_mem _ (Ideal.subset_span hf)))
  have e := congrArg (fun g ↦ g (MvPolynomial.map (algebraMap K[X] (RatFunc K)) f)) hφ
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, h0, map_zero] at e
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at e
  exact e.symm

variable [IsAlgClosed K] [CharZero K]

/-- **The `K(y)`-rational point.** A system with exactly one solution at each point of an
infinite set of parameter values has a common zero with coordinates in `K(y)`. -/
theorem exists_ratPoint (F : Set (MvPolynomial σ K[X])) (S : Set K) (hS : S.Infinite)
    (s : K → σ → K) (h : ∀ y ∈ S, ∀ p, IsSol F y p ↔ p = s y) :
    ∃ r : σ → RatFunc K, ∀ f ∈ F, MvPolynomial.eval₂ (algebraMap K[X] (RatFunc K)) r f = 0 := by
  classical
  have hF : ∀ p, MvPolynomial.C p ∈ Ideal.span F → p = 0 :=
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
  have : Algebra.IsSeparable (RatFunc K) (MvPolynomial σ (RatFunc K) ⧸ m) :=
    (Algebra.IsAlgebraic.of_finite (RatFunc K) _).isSeparable_of_perfectField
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
  have hrank : Module.finrank (RatFunc K) (MvPolynomial σ (RatFunc K) ⧸ m) = 1 := by
    have h1 := AlgHom.natCard_of_splits (RatFunc K) (MvPolynomial σ (RatFunc K) ⧸ m) L
      (fun _ ↦ IsAlgClosed.splits _)
    have h3 : 0 < Module.finrank (RatFunc K) (MvPolynomial σ (RatFunc K) ⧸ m) :=
      Module.finrank_pos
    have : Finite (MvPolynomial σ (RatFunc K) ⧸ m →ₐ[RatFunc K] L) :=
      Nat.finite_of_card_ne_zero (by omega)
    have h2 := (Finite.card_le_one_iff_subsingleton).mpr hsub
    omega
  have hbij := (Algebra.finrank_eq_one_iff_bijective_algebraMap).mp hrank
  choose r hr using fun i ↦ hbij.2 (Ideal.Quotient.mk m (MvPolynomial.X i))
  refine ⟨r, fun f hf ↦ ?_⟩
  apply (algebraMap (RatFunc K) (MvPolynomial σ (RatFunc K) ⧸ m)).injective
  rw [MvPolynomial.eval₂_comp_left, map_zero]
  have e := eval₂_quotient_eq_zero F m hle (AlgHom.id (RatFunc K) _) hf
  simp only [AlgHom.id_apply] at e
  rw [← e]
  congr 1
  funext i
  exact hr i

/-- **Generically unique solutions are rational.** Let `K` be algebraically closed of
characteristic zero, `F` a set of polynomials in the variables `σ` (finite) over `K[y]`, and `S`
an infinite set of parameter values at each of which the specialized system has exactly one
solution `s y`. Then `s` is a rational function of `y` on `S` outside the zeros of a nonzero
polynomial `D`. -/
theorem exists_rational_of_unique (F : Set (MvPolynomial σ K[X])) (S : Set K) (hS : S.Infinite)
    (s : K → σ → K) (h : ∀ y ∈ S, ∀ p, IsSol F y p ↔ p = s y) :
    ∃ (N : σ → K[X]) (D : K[X]), D ≠ 0 ∧
      ∀ y ∈ S, D.eval y ≠ 0 → ∀ j, s y j * D.eval y = (N j).eval y := by
  classical
  obtain ⟨r, hr⟩ := exists_ratPoint F S hS s h
  obtain ⟨⟨b, hb⟩, hint⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors K[X]) r
  choose N hN using fun j ↦ (hint j : ∃ n, algebraMap K[X] (RatFunc K) n = b • r j)
  set F' : Set (MvPolynomial σ K[X]) := F ∪ Set.range (fun j ↦
    MvPolynomial.C b * MvPolynomial.X j - MvPolynomial.C (N j)) with hF'
  have hconst : ∀ p, MvPolynomial.C p ∈ Ideal.span F' → p = 0 := by
    intro p hp
    have hker : Ideal.span F' ≤
        RingHom.ker (MvPolynomial.eval₂Hom (algebraMap K[X] (RatFunc K)) r) := by
      refine Ideal.span_le.mpr ?_
      rintro g (hg | ⟨j, rfl⟩)
      · exact RingHom.mem_ker.mpr (hr g hg)
      · rw [SetLike.mem_coe, RingHom.mem_ker]
        simp only [map_sub, map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
          MvPolynomial.eval₂_X, hN j, Algebra.smul_def, sub_self]
    have e := RingHom.mem_ker.mp (hker hp)
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C] at e
    exact RatFunc.algebraMap_injective K (by rw [e, map_zero])
  obtain ⟨f, hf0, hf⟩ := exists_spread (Ideal.span F') hconst
  refine ⟨fun j ↦ N j * f, b * f, mul_ne_zero (nonZeroDivisors.ne_zero hb) hf0,
    fun y hy hD j ↦ ?_⟩
  simp only [eval_mul] at hD ⊢
  obtain ⟨z, hz⟩ := hf y (right_ne_zero_of_mul hD)
  have hsol : IsSol F y z := fun g hg ↦ hz g (Ideal.subset_span (Set.mem_union_left _ hg))
  have hzs := (h y hy z).mp hsol
  have hj := hz _ (Ideal.subset_span (Set.mem_union_right _ ⟨j, rfl⟩))
  simp only [map_sub, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, coe_evalRingHom,
    MvPolynomial.eval_C, MvPolynomial.eval_X] at hj
  rw [← hzs]
  linear_combination f.eval y * hj

end Galois

end IntegrableSystems.Simplex.TGL2BirCurveClass
