module

public import Mathlib.RingTheory.Etale.Kaehler
public import IntegrableSystems.Simplex.TetrahedronColDirVasconcelos
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.FieldTheory.RatFunc.Valuation
public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import Mathlib.RingTheory.Valuation.AlgebraInstances
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.RingTheory.Finiteness.Quotient
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Finite formally étale polynomial domains

Derivations lift uniquely through formally étale extensions. The lifted
polynomial partial derivatives commute and have coordinate slices. For locally
nilpotent derivations with a slice, this file proves the slice theorem, including
the finite exponential projection and polynomial and quotient algebra equivalences.

The lifted first partial derivative is locally nilpotent in every finite formally
étale domain over a characteristic-zero polynomial ring. Coefficient localization
reduces this assertion to a finite domain over a one-variable polynomial ring.
Finite normalization at infinity supplies finitely many discrete valuations;
the local differential estimate and the norm detect vanishing of a high iterate.

Over an algebraically closed field of characteristic zero, dimension induction
and the slice theorem show that the structure map of every finite formally étale
polynomial domain is bijective. The resulting algebra equivalence is the canonical
structure map, and the affine-plane case is exported separately.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TetrahedronColDirEtale

open scoped TensorProduct

section Derivations

variable {K A C : Type*} [CommRing K] [CommRing A] [CommRing C]
variable [Algebra K A] [Algebra K C] [Algebra A C] [IsScalarTower K A C]

/-- Pointwise local nilpotence of a derivation, allowing exponent zero. -/
def IsLocallyNilpotent (D : Derivation K C C) : Prop :=
  ∀ c : C, ∃ k : ℕ, D^[k] c = 0

omit [Algebra K A] [Algebra A C] [IsScalarTower K A C] in
/-- Once an iterate vanishes, all subsequent iterates vanish. -/
theorem iterate_eq_zero_of_le (D : Derivation K C C) {c : C} {n m : ℕ}
    (hn : D^[n] c = 0) (hnm : n ≤ m) : D^[m] c = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [add_comm, Function.iterate_add_apply, hn]
  exact Function.iterate_fixed (map_zero D) k

/-- The least vanishing iterate, or zero if there is no vanishing iterate. -/
noncomputable def nilpOrder (D : Derivation K C C) (c : C) : ℕ :=
  sInf {n : ℕ | D^[n] c = 0}

omit [Algebra K A] [Algebra A C] [IsScalarTower K A C] in
/-- Local nilpotence makes the least vanishing iterate an actual bound. -/
theorem iterate_nilpOrder (D : Derivation K C C) (hD : IsLocallyNilpotent D) (c : C) :
    D^[nilpOrder D c] c = 0 :=
  Nat.sInf_mem (s := {n : ℕ | D^[n] c = 0}) (hD c)

/-- Lift a derivation across a formally étale algebra using Kähler differentials. -/
noncomputable def liftDerivation [Algebra.FormallyEtale A C]
    (d : Derivation K A A) : Derivation K C C :=
  (((Algebra.linearMap A C).compDer d).liftKaehlerDifferential.liftBaseChange C |>.comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A C).symm.toLinearMap).compDer
      (KaehlerDifferential.D K C)

/-- The lifted derivation extends the original derivation on the base algebra. -/
theorem liftDerivation_algebraMap [Algebra.FormallyEtale A C]
    (d : Derivation K A A) (a : A) :
    liftDerivation d (algebraMap A C a) = algebraMap A C (d a) := by
  change (((Algebra.linearMap A C).compDer d).liftKaehlerDifferential.liftBaseChange C)
    ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A C).symm
      (KaehlerDifferential.D K C (algebraMap A C a))) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp

/-- Derivations of a formally étale algebra are determined by their restriction. -/
theorem derivation_ext [Algebra.FormallyEtale A C]
    {D E : Derivation K C C}
    (h : ∀ a : A, D (algebraMap A C a) = E (algebraMap A C a)) : D = E := by
  have hlinear : D.liftKaehlerDifferential = E.liftKaehlerDifferential := by
    let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A C
    apply (LinearMap.cancel_right e.surjective).mp
    ext a
    change D.liftKaehlerDifferential
        (e (1 ⊗ₜ[A] KaehlerDifferential.D K A a)) =
      E.liftKaehlerDifferential (e (1 ⊗ₜ[A] KaehlerDifferential.D K A a))
    simp only [e, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, map_smul,
      KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D, h]
  ext c
  simpa using LinearMap.congr_fun hlinear (KaehlerDifferential.D K C c)

/-- Existence and uniqueness of the extension of a derivation. -/
theorem existsUnique_liftDerivation [Algebra.FormallyEtale A C]
    (d : Derivation K A A) :
    ∃! D : Derivation K C C,
      ∀ a : A, D (algebraMap A C a) = algebraMap A C (d a) := by
  refine ⟨liftDerivation d, liftDerivation_algebraMap d, ?_⟩
  intro D hD
  exact derivation_ext fun a => (hD a).trans (liftDerivation_algebraMap d a).symm

/-- Lifting preserves the zero derivation. -/
theorem liftDerivation_zero [Algebra.FormallyEtale A C] :
    liftDerivation (0 : Derivation K A A) = (0 : Derivation K C C) := by
  apply derivation_ext (A := A)
  intro a
  simp [liftDerivation_algebraMap]

/-- Lifting preserves commutators of derivations. -/
theorem liftDerivation_lie [Algebra.FormallyEtale A C]
    (d e : Derivation K A A) :
    liftDerivation (C := C) ⁅d, e⁆ =
      ⁅liftDerivation (C := C) d, liftDerivation (C := C) e⁆ := by
  apply derivation_ext (A := A)
  intro a
  simp [Derivation.commutator_apply, liftDerivation_algebraMap]

/-- Every relative derivation of a formally unramified algebra vanishes. -/
theorem relative_derivation_eq_zero [Algebra.FormallyUnramified A C]
    (D : Derivation A C C) : D = 0 := by
  ext c
  rw [← D.liftKaehlerDifferential_comp_D c,
    Subsingleton.elim (KaehlerDifferential.D A C c) 0, map_zero]
  rfl

end Derivations

section FiniteGrowth

variable {K C ι : Type*} [CommRing K] [CommRing C] [Algebra K C] [Finite ι]

/-- Growth at finitely many integer-valued functions implies local nilpotence
when simultaneous positivity detects zero in the algebra. -/
theorem isLocallyNilpotent_of_finite_growth (D : Derivation K C C)
    (v : ι → C → WithTop ℤ)
    (hgrowth : ∀ i c, v i c + 1 ≤ v i (D c))
    (hzero : ∀ c, (∀ i, 0 < v i c) → c = 0) : IsLocallyNilpotent D := by
  classical
  let := Fintype.ofFinite ι
  have hiter (n : ℕ) (i : ι) (c : C) :
      v i c + (n : WithTop ℤ) ≤ v i (D^[n] c) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc,
        Function.iterate_succ_apply'] using
        (add_le_add ih (le_refl (1 : WithTop ℤ))).trans (hgrowth i (D^[n] c))
  refine fun c =>
    let N : ℕ := Finset.univ.sup fun i => (-(v i c).untopD 0).toNat + 1
    ⟨N, hzero _ (fun i => ?_)⟩
  refine lt_of_lt_of_le ?_ (hiter N i c)
  have hb : (-(v i c).untopD 0).toNat + 1 ≤ N :=
    Finset.le_sup (f := fun j : ι => (-(v j c).untopD 0).toNat + 1) (Finset.mem_univ i)
  by_cases hv : v i c = ⊤
  · simp [hv]
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp hv
  simp only [← hz, WithTop.untopD_coe] at hb ⊢
  norm_cast
  omega

end FiniteGrowth

section PartialDerivations

variable {K C σ : Type*} [CommRing K] [CommRing C]
variable [Algebra K C] [Algebra (MvPolynomial σ K) C]
variable [IsScalarTower K (MvPolynomial σ K) C]
variable [Algebra.FormallyEtale (MvPolynomial σ K) C]

/-- The canonical lift of a polynomial partial derivative. -/
noncomputable def liftPartialDerivation (i : σ) : Derivation K C C :=
  liftDerivation (MvPolynomial.pderiv i)

/-- The coordinate formula for the lifted partial derivatives. -/
theorem liftPartialDerivation_X [DecidableEq σ] (i j : σ) :
    liftPartialDerivation (K := K) (C := C) i
        (algebraMap (MvPolynomial σ K) C (MvPolynomial.X j)) =
      if i = j then 1 else 0 := by
  simp [liftPartialDerivation, liftDerivation_algebraMap, MvPolynomial.pderiv_X,
    Pi.single_apply, eq_comm]

/-- Each lifted partial derivative has the corresponding coordinate as a slice. -/
theorem liftPartialDerivation_slice (i : σ) :
    liftPartialDerivation (K := K) (C := C) i
      (algebraMap (MvPolynomial σ K) C (MvPolynomial.X i)) = 1 := by
  classical
  simp [liftPartialDerivation_X]

/-- Polynomial partial derivatives have zero commutator. -/
theorem pderiv_lie_eq_zero (i j : σ) :
    ⁅MvPolynomial.pderiv (R := K) i, MvPolynomial.pderiv (R := K) j⁆ = 0 := by
  classical
  apply MvPolynomial.derivation_ext
  intro k
  simp [Derivation.commutator_apply, MvPolynomial.pderiv_X, Pi.single_apply, apply_ite]

/-- The lifted partial derivatives commute pairwise. -/
theorem liftPartialDerivation_commute (i j : σ) :
    Function.Commute (liftPartialDerivation (K := K) (C := C) i)
      (liftPartialDerivation (K := K) (C := C) j) := by
  have h : ⁅liftPartialDerivation (K := K) (C := C) i,
      liftPartialDerivation (K := K) (C := C) j⁆ = 0 := by
    rw [liftPartialDerivation, liftPartialDerivation, ← liftDerivation_lie,
      pderiv_lie_eq_zero, liftDerivation_zero]
  intro c
  exact sub_eq_zero.mp (by simpa [Derivation.commutator_apply] using Derivation.congr_fun h c)

end PartialDerivations

section ZeroVariables

variable {K C : Type*} [Field K] [IsAlgClosed K] [CommRing C] [IsDomain C]
variable [Algebra K C]

/-- A finite domain algebra over an algebraically closed field is trivial. -/
theorem finite_domain_bijective [Module.Finite K C] :
    Function.Bijective (algebraMap K C) :=
  IsAlgClosed.algebraMap_bijective_of_isIntegral

/-- The canonical algebra equivalence for a finite domain algebra over an
algebraically closed field. -/
noncomputable def finiteDomainAlgEquiv [Module.Finite K C] : K ≃ₐ[K] C :=
  AlgEquiv.ofBijective (Algebra.ofId K C) finite_domain_bijective

/-- The zero-variable polynomial case; formal étaleness is not needed. -/
theorem finite_mvPolynomial_fin_zero_bijective
    [Algebra (MvPolynomial (Fin 0) K) C]
    [IsScalarTower K (MvPolynomial (Fin 0) K) C]
    [Module.Finite (MvPolynomial (Fin 0) K) C] :
    Function.Bijective (algebraMap (MvPolynomial (Fin 0) K) C) := by
  let : Module.Finite K (MvPolynomial (Fin 0) K) :=
    Module.Finite.equiv (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).symm.toLinearEquiv
  let : Module.Finite K C := Module.Finite.trans (MvPolynomial (Fin 0) K) C
  have hcomp : (algebraMap (MvPolynomial (Fin 0) K) C) ∘
      (MvPolynomial.C : K → MvPolynomial (Fin 0) K) = algebraMap K C := by
    ext k
    exact (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 0) K) C k).symm
  have hC : Function.Bijective (MvPolynomial.C : K → MvPolynomial (Fin 0) K) :=
    (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).symm.bijective
  exact (Function.Bijective.of_comp_iff _ hC).mp (hcomp ▸ finite_domain_bijective)

/-- The canonical equivalence in the zero-variable polynomial case. -/
noncomputable def finiteMvPolynomialFinZeroAlgEquiv
    [Algebra (MvPolynomial (Fin 0) K) C]
    [IsScalarTower K (MvPolynomial (Fin 0) K) C]
    [Module.Finite (MvPolynomial (Fin 0) K) C] :
    MvPolynomial (Fin 0) K ≃ₐ[K] C :=
  AlgEquiv.ofBijective (IsScalarTower.toAlgHom K (MvPolynomial (Fin 0) K) C)
    finite_mvPolynomial_fin_zero_bijective

end ZeroVariables

section IteratedLeibniz

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]

private theorem iterate_leibniz_reverse (D : Derivation K R R) (a b : R) (n : ℕ) :
    D^[n] (a * b) = ∑ k ∈ Finset.range (n + 1),
      n.choose k • (D^[n - k] a * D^[k] b) := by
  have hl (x y : R) : D (x * y) = D x * y + x * D y := by
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      D^[n + 1] (a * b) = D (∑ k ∈ Finset.range (n + 1),
          n.choose k • (D^[n - k] a * D^[k] b)) := by
        rw [Function.iterate_succ_apply', ih]
      _ = (∑ k ∈ Finset.range (n + 1),
          n.choose k • (D^[n - k + 1] a * D^[k] b)) +
          ∑ k ∈ Finset.range (n + 1),
          n.choose k • (D^[n - k] a * D^[k + 1] b) := by
        simp only [map_sum, map_nsmul, hl, smul_add, Finset.sum_add_distrib,
          Function.iterate_succ_apply']
      _ = ((∑ k ∈ Finset.range (n + 1),
          n.choose (k + 1) • (D^[n - k] a * D^[k + 1] b)) +
          D^[n + 1] a * D^[0] b) +
          ∑ k ∈ Finset.range (n + 1),
          n.choose k • (D^[n - k] a * D^[k + 1] b) := by
        congr 1
        refine (Finset.sum_range_succ' _ _).trans (congrArg₂ (· + ·) ?_ ?_)
        · rw [Finset.sum_range_succ, Nat.choose_succ_self, zero_smul, add_zero]
          apply Finset.sum_congr rfl
          intro k hk
          have hk' := Finset.mem_range.mp hk
          have he : n - (k + 1) + 1 = n - k := by omega
          rw [he]
        · simp
      _ = (∑ k ∈ Finset.range (n + 1),
          (n + 1).choose (k + 1) • (D^[n + 1 - (k + 1)] a * D^[k + 1] b)) +
          D^[n + 1] a * D^[0] b := by
        simp only [Nat.choose_succ_succ, Nat.add_sub_add_right, add_smul,
          Finset.sum_add_distrib]
        abel
      _ = _ := by
        rw [Finset.sum_range_succ' _ (n + 1), Nat.choose_zero_right, Nat.sub_zero,
          one_smul]

/-- The binomial Leibniz rule for iterates of an arbitrary derivation. -/
theorem iterate_leibniz (D : Derivation K R R) (a b : R) (n : ℕ) :
    D^[n] (a * b) = ∑ k ∈ Finset.range (n + 1),
      n.choose k • (D^[k] a * D^[n - k] b) := by
  simpa only [mul_comm] using iterate_leibniz_reverse D b a n

end IteratedLeibniz

section Slice

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

/-- The subalgebra of constants of a derivation. -/
def constants (D : Derivation K R R) : Subalgebra K R where
  carrier := {r | D r = 0}
  zero_mem' := map_zero D
  one_mem' := D.map_one_eq_zero
  add_mem' ha hb := by change D _ = 0 at *; simp [ha, hb]
  mul_mem' ha hb := by change D _ = 0 at *; simp [D.leibniz, ha, hb]
  algebraMap_mem' := D.map_algebraMap

@[simp]
theorem mem_constants (D : Derivation K R R) (r : R) :
    r ∈ constants D ↔ D r = 0 := Iff.rfl

/-- Evaluation at a proposed slice, with coefficients in the constants. -/
noncomputable def sliceEval (D : Derivation K R R) (s : R) :
    Polynomial (constants D) →ₐ[K] R :=
  Polynomial.aevalTower (constants D).val s

@[simp]
theorem sliceEval_C (D : Derivation K R R) (s : R) (a : constants D) :
    sliceEval D s (Polynomial.C a) = a := by
  simp [sliceEval]

@[simp]
theorem sliceEval_X (D : Derivation K R R) (s : R) :
    sliceEval D s Polynomial.X = s := by
  simp [sliceEval]

/-- Differentiation of a polynomial in a slice differentiates its variable only. -/
theorem derivation_sliceEval (D : Derivation K R R) {s : R} (hs : D s = 1)
    (p : Polynomial (constants D)) :
    D (sliceEval D s p) = sliceEval D s p.derivative := by
  induction p using Polynomial.induction_on with
  | C a => simp [show D (a : R) = 0 from a.property]
  | add p q hp hq => simp [hp, hq]
  | monomial n a _ =>
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X_pow, zero_mul, zero_add, map_mul, map_pow,
      sliceEval_C, sliceEval_X, D.leibniz, D.leibniz_pow, hs,
      show D (a : R) = 0 from a.property, smul_eq_mul,
      mul_one, map_natCast, nsmul_eq_mul]
    ring

variable [CharZero K]

include K in
/-- Polynomials over a characteristic-zero field algebra have primitives. -/
theorem exists_polynomial_primitive (p : Polynomial R) :
    ∃ q : Polynomial R, q.derivative = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨u, hu⟩ := hp
    obtain ⟨v, hv⟩ := hq
    exact ⟨u + v, by simp [hu, hv]⟩
  | monomial n a =>
    refine ⟨Polynomial.monomial (n + 1) (((n + 1 : ℕ) : K)⁻¹ • a), ?_⟩
    rw [Polynomial.derivative_monomial_succ]
    congr 1
    rw [← Nat.cast_add_one, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul K, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_smul]

/-- Local nilpotence and a slice give polynomial expressions in that slice. -/
theorem sliceEval_surjective (D : Derivation K R R) (hD : IsLocallyNilpotent D)
    {s : R} (hs : D s = 1) : Function.Surjective (sliceEval D s) := by
  have hex : ∀ n (r : R), D^[n] r = 0 → ∃ p, sliceEval D s p = r := by
    intro n
    induction n with
    | zero =>
      intro r hr
      exact ⟨0, by simpa using hr.symm⟩
    | succ n ih =>
      intro r hr
      obtain ⟨p, hp⟩ := ih (D r) (by simpa [Function.iterate_succ_apply] using hr)
      obtain ⟨q, hq⟩ := exists_polynomial_primitive (K := K) p
      have hc : D (r - sliceEval D s q) = 0 := by
        rw [map_sub, derivation_sliceEval D hs, hq, hp, sub_self]
      refine ⟨Polynomial.C ⟨r - sliceEval D s q, hc⟩ + q, ?_⟩
      simp
  intro r
  obtain ⟨n, hn⟩ := hD r
  exact hex n r hn

local instance constants_hasUniqueDiv (D : Derivation K R R) :
    HasUniqueDiv (constants D) where
  nsmul_right_injective n hn x y hxy := by
    have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simpa only [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hnK,
      one_smul] using congrArg (fun z : constants D => (n : K)⁻¹ • z) hxy

/-- Evaluation at a slice is injective; this does not require local nilpotence. -/
theorem sliceEval_injective (D : Derivation K R R) {s : R} (hs : D s = 1) :
    Function.Injective (sliceEval D s) := by
  have hzero : ∀ n (p : Polynomial (constants D)), p.natDegree = n →
      sliceEval D s p = 0 → p = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p hp hz
      by_cases hdeg : p.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hz ⊢
        have hc : p.coeff 0 = 0 := Subtype.ext (by simpa using hz)
        simp [hc]
      · have hd : sliceEval D s p.derivative = 0 := by
          rw [← derivation_sliceEval D hs, hz, map_zero]
        have hd0 : p.derivative = 0 :=
          ih p.derivative.natDegree (hp ▸ Polynomial.natDegree_derivative_lt hdeg)
            p.derivative rfl hd
        exact (hdeg (Polynomial.derivative_eq_zero.mp hd0)).elim
  intro p q hpq
  exact sub_eq_zero.mp (hzero (p - q).natDegree (p - q) rfl (by simp [hpq]))

/-- The slice theorem: the ambient algebra is a polynomial algebra over its constants. -/
noncomputable def sliceAlgEquiv (D : Derivation K R R) (hD : IsLocallyNilpotent D)
    {s : R} (hs : D s = 1) : Polynomial (constants D) ≃ₐ[K] R :=
  AlgEquiv.ofBijective (sliceEval D s)
    ⟨sliceEval_injective D hs, sliceEval_surjective D hD hs⟩

/-- Projection to constants along a slice, obtained by setting the slice equal to zero. -/
noncomputable def sliceProj (D : Derivation K R R) (hD : IsLocallyNilpotent D)
    {s : R} (hs : D s = 1) : R →ₐ[K] constants D :=
  (Polynomial.aevalTower (AlgHom.id K (constants D)) 0).comp
    (sliceAlgEquiv D hD hs).symm.toAlgHom

/-- Projection extracts the constant coefficient of a polynomial in the slice. -/
@[simp]
theorem sliceProj_sliceEval (D : Derivation K R R) (hD : IsLocallyNilpotent D)
    {s : R} (hs : D s = 1) (p : Polynomial (constants D)) :
    sliceProj D hD hs (sliceEval D s p) = p.coeff 0 := by
  change Polynomial.aevalTower (AlgHom.id K (constants D)) 0
    ((sliceAlgEquiv D hD hs).symm ((sliceAlgEquiv D hD hs) p)) = _
  rw [AlgEquiv.symm_apply_apply]
  simp [Polynomial.aevalTower, Polynomial.eval₂AlgHom]

omit [CharZero K] in
/-- Iterated differentiation commutes with evaluation at a slice. -/
theorem iterate_sliceEval (D : Derivation K R R) {s : R} (hs : D s = 1)
    (p : Polynomial (constants D)) (n : ℕ) :
    D^[n] (sliceEval D s p) = sliceEval D s (Polynomial.derivative^[n] p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, derivation_sliceEval D hs,
      Function.iterate_succ_apply']

/-- The coefficients in the slice expansion are projected iterated derivatives. -/
theorem sliceProj_iterate_sliceEval (D : Derivation K R R) (hD : IsLocallyNilpotent D)
    {s : R} (hs : D s = 1) (p : Polynomial (constants D)) (n : ℕ) :
    sliceProj D hD hs (D^[n] (sliceEval D s p)) = n.factorial • p.coeff n := by
  rw [iterate_sliceEval D hs, sliceProj_sliceEval, Polynomial.coeff_iterate_derivative]
  simp [Nat.descFactorial_self]

/-- Recover a coefficient by dividing its projected derivative by the factorial. -/
theorem coeff_eq_sliceProj_iterate (D : Derivation K R R) (hD : IsLocallyNilpotent D)
    {s : R} (hs : D s = 1) (p : Polynomial (constants D)) (n : ℕ) :
    p.coeff n = ((n.factorial : K)⁻¹) •
      sliceProj D hD hs (D^[n] (sliceEval D s p)) := by
  rw [sliceProj_iterate_sliceEval, ← Nat.cast_smul_eq_nsmul K, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]

/-- The Taylor expansion in a slice, valid for any vanishing-iterate bound. -/
theorem eq_sum_sliceProj_of_iterate_eq_zero (D : Derivation K R R)
    (hD : IsLocallyNilpotent D) {s : R} (hs : D s = 1) (r : R) (N : ℕ)
    (hN : D^[N] r = 0) :
    r = ∑ k ∈ Finset.range N,
      (((k.factorial : K)⁻¹) • (sliceProj D hD hs (D^[k] r) : R)) * s ^ k := by
  obtain ⟨p, rfl⟩ := sliceEval_surjective D hD hs r
  have hsupp : p.support ⊆ Finset.range N := by
    intro k hk
    apply Finset.mem_range.mpr
    by_contra! hle
    have hz := coeff_eq_sliceProj_iterate D hD hs p k
    rw [iterate_eq_zero_of_le D hN hle, map_zero, smul_zero] at hz
    exact Polynomial.mem_support_iff.mp hk hz
  have hp : p = ∑ k ∈ Finset.range N, Polynomial.C (p.coeff k) * Polynomial.X ^ k := by
    refine p.as_sum_support_C_mul_X_pow.trans (Finset.sum_subset hsupp ?_)
    intro k _ hk
    simp [Polynomial.notMem_support_iff.mp hk]
  calc
    sliceEval D s p = ∑ k ∈ Finset.range N, (p.coeff k : R) * s ^ k := by
      simpa only [map_sum, map_mul, map_pow, sliceEval_C, sliceEval_X]
        using congrArg (sliceEval D s) hp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      exact congrArg (fun a : constants D => (a : R))
        (coeff_eq_sliceProj_iterate D hD hs p k)

/-- The finite slice expansion with its least possible vanishing bound. -/
theorem eq_sum_sliceProj (D : Derivation K R R) (hD : IsLocallyNilpotent D)
    {s : R} (hs : D s = 1) (r : R) :
    r = ∑ k ∈ Finset.range (nilpOrder D r),
      (((k.factorial : K)⁻¹) • (sliceProj D hD hs (D^[k] r) : R)) * s ^ k :=
  eq_sum_sliceProj_of_iterate_eq_zero D hD hs r _ (iterate_nilpOrder D hD r)

@[simp]
theorem sliceProj_const (D : Derivation K R R) (hD : IsLocallyNilpotent D)
    {s : R} (hs : D s = 1) (a : constants D) :
    sliceProj D hD hs (a : R) = a := by
  simpa using sliceProj_sliceEval D hD hs (Polynomial.C a)

@[simp]
theorem sliceProj_slice (D : Derivation K R R) (hD : IsLocallyNilpotent D)
    {s : R} (hs : D s = 1) : sliceProj D hD hs s = 0 := by
  simpa using sliceProj_sliceEval D hD hs Polynomial.X

/-- The projection takes values annihilated by the derivation. -/
theorem derivation_sliceProj (D : Derivation K R R) (hD : IsLocallyNilpotent D)
    {s : R} (hs : D s = 1) (r : R) : D (sliceProj D hD hs r : R) = 0 :=
  (sliceProj D hD hs r).property

/-- Every element is its constant term plus a multiple of the slice. -/
theorem eq_sliceProj_add_slice_mul (D : Derivation K R R) (hD : IsLocallyNilpotent D)
    {s : R} (hs : D s = 1) (r : R) :
    ∃ q : R, r = (sliceProj D hD hs r : R) + s * q := by
  obtain ⟨p, rfl⟩ := sliceEval_surjective D hD hs r
  refine ⟨sliceEval D s p.divX, ?_⟩
  have hp := congrArg (sliceEval D s) (Polynomial.X_mul_divX_add p)
  simp only [map_add, map_mul, sliceEval_X, sliceEval_C] at hp
  simpa only [sliceProj_sliceEval, add_comm] using hp.symm

/-- The kernel of projection is the ideal generated by the slice. -/
theorem ker_sliceProj (D : Derivation K R R) (hD : IsLocallyNilpotent D)
    {s : R} (hs : D s = 1) :
    RingHom.ker (sliceProj D hD hs) = Ideal.span {s} := by
  apply le_antisymm
  · intro r hr
    obtain ⟨q, hq⟩ := eq_sliceProj_add_slice_mul D hD hs r
    have hz : sliceProj D hD hs r = 0 := hr
    exact Ideal.mem_span_singleton.mpr ⟨q, by simpa [hz] using hq⟩
  · apply Ideal.span_le.mpr
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact sliceProj_slice D hD hs

/-- The constants are the quotient by the slice. -/
noncomputable def constantsQuotientSliceAlgEquiv (D : Derivation K R R)
    (hD : IsLocallyNilpotent D) {s : R} (hs : D s = 1) :
    constants D ≃ₐ[K] R ⧸ Ideal.span {s} :=
  (Ideal.quotientKerAlgEquivOfSurjective
    (show Function.Surjective (sliceProj D hD hs) from
      fun a => ⟨a, sliceProj_const D hD hs a⟩)).symm.trans
    (Ideal.quotientEquivAlgOfEq K (ker_sliceProj D hD hs))

@[simp]
theorem constantsQuotientSliceAlgEquiv_apply (D : Derivation K R R)
    (hD : IsLocallyNilpotent D) {s : R} (hs : D s = 1) (a : constants D) :
    constantsQuotientSliceAlgEquiv D hD hs a =
      Ideal.Quotient.mk (Ideal.span {s}) (a : R) := by
  have h := Ideal.quotientKerAlgEquivOfSurjective_symm_apply
    (f := sliceProj D hD hs)
    (fun b => ⟨b, sliceProj_const D hD hs b⟩) (a : R)
  simpa only [constantsQuotientSliceAlgEquiv, AlgEquiv.trans_apply,
    sliceProj_const, Ideal.quotientEquivAlgOfEq_mk] using
    congrArg (Ideal.quotientEquivAlgOfEq K (ker_sliceProj D hD hs)) h

private theorem slice_coefficient_succ (n : ℕ) :
    ((-1 : K) ^ (n + 1) / ((n + 1).factorial : K)) * ((n + 1 : ℕ) : K) =
      -((-1 : K) ^ n / (n.factorial : K)) := by
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  field_simp

private theorem derivation_slice_sum (D : Derivation K R R) {s : R} (hs : D s = 1)
    (r : R) (N : ℕ) :
    D (∑ k ∈ Finset.range (N + 1),
      ((-1 : K) ^ k / (k.factorial : K)) • (s ^ k * D^[k] r)) =
      ((-1 : K) ^ N / (N.factorial : K)) • (s ^ N * D^[N + 1] r) := by
  have ht (k : ℕ) :
      D (((-1 : K) ^ (k + 1) / ((k + 1).factorial : K)) •
          (s ^ (k + 1) * D^[k + 1] r)) =
        ((-1 : K) ^ (k + 1) / ((k + 1).factorial : K)) •
          (s ^ (k + 1) * D^[k + 1 + 1] r) -
        ((-1 : K) ^ k / (k.factorial : K)) • (s ^ k * D^[k + 1] r) := by
    have hp : D (s ^ (k + 1)) = ((k + 1 : ℕ) : K) • s ^ k := by
      rw [Nat.cast_smul_eq_nsmul K, D.leibniz_pow, hs, Nat.add_sub_cancel,
        smul_eq_mul, mul_one]
    rw [D.map_smul_of_tower, D.leibniz, hp]
    simp only [smul_eq_mul, mul_smul_comm, smul_add, smul_smul,
      slice_coefficient_succ, neg_smul, Function.iterate_succ_apply', sub_eq_add_neg]
    simp only [mul_comm]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, map_add, ih, ht]
    abel

/-- The constant projection is the finite exponential Taylor sum. -/
theorem sliceProj_eq_sum_of_iterate_eq_zero (D : Derivation K R R)
    (hD : IsLocallyNilpotent D) {s : R} (hs : D s = 1) (r : R) (N : ℕ)
    (hN : D^[N] r = 0) :
    (sliceProj D hD hs r : R) = ∑ k ∈ Finset.range N,
      ((-1 : K) ^ k / (k.factorial : K)) • (s ^ k * D^[k] r) := by
  cases N with
  | zero => simpa using congrArg (fun x => (sliceProj D hD hs x : R)) hN
  | succ N =>
    let t : R := ∑ k ∈ Finset.range (N + 1),
      ((-1 : K) ^ k / (k.factorial : K)) • (s ^ k * D^[k] r)
    have ht : D t = 0 := by
      dsimp [t]
      rw [derivation_slice_sum D hs, hN, mul_zero, smul_zero]
    have hp : sliceProj D hD hs t = sliceProj D hD hs r := by
      dsimp [t]
      rw [map_sum]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk
        simp [map_smul, sliceProj_slice, zero_pow hk]
      · simp
    have hc : sliceProj D hD hs t = ⟨t, ht⟩ := sliceProj_const D hD hs ⟨t, ht⟩
    exact (congrArg (fun a : constants D => (a : R)) hp).symm.trans
      (congrArg (fun a : constants D => (a : R)) hc)

/-- The exponential projection sum at the least vanishing iterate. -/
theorem sliceProj_eq_sum (D : Derivation K R R) (hD : IsLocallyNilpotent D)
    {s : R} (hs : D s = 1) (r : R) :
    (sliceProj D hD hs r : R) = ∑ k ∈ Finset.range (nilpOrder D r),
      ((-1 : K) ^ k / (k.factorial : K)) • (s ^ k * D^[k] r) :=
  sliceProj_eq_sum_of_iterate_eq_zero D hD hs r _ (iterate_nilpOrder D hD r)

/-- Extending the cutoff of the exponential projection sum leaves it unchanged. -/
theorem sliceProj_sum_stable (D : Derivation K R R) (hD : IsLocallyNilpotent D)
    {s : R} (hs : D s = 1) (r : R) (N : ℕ) (hN : nilpOrder D r ≤ N) :
    (∑ k ∈ Finset.range N,
      ((-1 : K) ^ k / (k.factorial : K)) • (s ^ k * D^[k] r)) =
    ∑ k ∈ Finset.range (nilpOrder D r),
      ((-1 : K) ^ k / (k.factorial : K)) • (s ^ k * D^[k] r) := by
  rw [← sliceProj_eq_sum_of_iterate_eq_zero D hD hs r N
    (iterate_eq_zero_of_le D (iterate_nilpOrder D hD r) hN),
    ← sliceProj_eq_sum D hD hs]

end Slice

section PolynomialQuotient

variable {B R : Type*} [CommRing B] [CommRing R]
variable [Algebra B R] [Algebra (Polynomial B) R]
variable [IsScalarTower B (Polynomial B) R]

/-- Setting the polynomial variable to zero preserves finiteness and formal étaleness. -/
theorem finite_formallyEtale_polynomial_quotient
    [Module.Finite (Polynomial B) R] [Algebra.FormallyEtale (Polynomial B) R] :
    Module.Finite B (R ⧸ Ideal.span {algebraMap (Polynomial B) R Polynomial.X}) ∧
      Algebra.FormallyEtale B
        (R ⧸ Ideal.span {algebraMap (Polynomial B) R Polynomial.X}) := by
  let I : Ideal (Polynomial B) := Ideal.span {Polynomial.X}
  let Q := Polynomial B ⧸ I
  let eQ : Q ≃ₐ[B] B :=
    (Ideal.quotientEquivAlgOfEq B
      (show I = Ideal.span {Polynomial.X - Polynomial.C (0 : B)} by simp [I])).trans
      (Polynomial.quotientSpanXSubCAlgEquiv (0 : B))
  let : Module.Finite B Q := Module.Finite.equiv eQ.symm.toLinearEquiv
  let : Algebra.FormallyEtale B Q := Algebra.FormallyEtale.of_equiv eQ.symm
  let : Module.Finite B (Q ⊗[Polynomial B] R) :=
    Module.Finite.trans Q (Q ⊗[Polynomial B] R)
  let : Algebra.FormallyEtale B (Q ⊗[Polynomial B] R) :=
    Algebra.FormallyEtale.comp B Q (Q ⊗[Polynomial B] R)
  let e : (R ⧸ Ideal.span {algebraMap (Polynomial B) R Polynomial.X}) ≃ₐ[B]
      Q ⊗[Polynomial B] R :=
    (Ideal.quotientEquivAlgOfEq B
      (show Ideal.span {algebraMap (Polynomial B) R Polynomial.X} =
        I.map (algebraMap (Polynomial B) R) by
          simp only [I, Ideal.map_span, Set.image_singleton])).trans
      (((Algebra.TensorProduct.quotIdealMapEquivQuotTensor R I).restrictScalars
        (Polynomial B)).restrictScalars B)
  exact ⟨Module.Finite.equiv e.symm.toLinearEquiv,
    Algebra.FormallyEtale.of_equiv (A := Q ⊗[Polynomial B] R) e.symm⟩

end PolynomialQuotient

section SliceDescent

variable {K B R : Type*} [Field K] [CharZero K] [CommRing B] [CommRing R]
variable [Algebra K B] [Algebra K R] [Algebra B R] [IsScalarTower K B R]
variable [Algebra (Polynomial B) R] [IsScalarTower B (Polynomial B) R]

/-- Surjectivity on the zero fiber lifts to the whole algebra in the presence of a
locally nilpotent derivation with the polynomial variable as a slice. -/
theorem polynomial_surjective_of_slice_quotient
    (D : Derivation K R R) (hD : IsLocallyNilpotent D)
    (hs : D (algebraMap (Polynomial B) R Polynomial.X) = 1)
    (hB : ∀ b : B, D (algebraMap B R b) = 0)
    (hq : Function.Surjective (algebraMap B
      (R ⧸ Ideal.span {algebraMap (Polynomial B) R Polynomial.X}))) :
    Function.Surjective (algebraMap (Polynomial B) R) := by
  have hc : ∀ a : constants D, ∃ b : B, algebraMap B R b = (a : R) := by
    intro a
    obtain ⟨b, hb⟩ := hq (constantsQuotientSliceAlgEquiv D hD hs a)
    refine ⟨b, congrArg Subtype.val
      ((constantsQuotientSliceAlgEquiv D hD hs).injective
        (a₁ := ⟨algebraMap B R b, hB b⟩) (a₂ := a) ?_)⟩
    simpa only [constantsQuotientSliceAlgEquiv_apply, Ideal.Quotient.mk_algebraMap] using hb
  let f : B →ₐ[K] constants D :=
    (IsScalarTower.toAlgHom K B R).codRestrict (constants D) hB
  have hf : Function.Surjective f := fun a =>
    let ⟨b, hb⟩ := hc a
    ⟨b, Subtype.ext hb⟩
  have he : (sliceEval D (algebraMap (Polynomial B) R Polynomial.X)).toRingHom.comp
      (Polynomial.mapRingHom f.toRingHom) = algebraMap (Polynomial B) R := by
    ext b <;> simp [f]
    exact IsScalarTower.algebraMap_apply B (Polynomial B) R b
  rw [← he]
  exact (sliceEval_surjective D hD hs).comp (Polynomial.map_surjective f.toRingHom hf)

end SliceDescent

section PolynomialExtension

variable {K C : Type*} [Field K] [CommRing C] [Nontrivial C]

/-- The structure map of a finite formally étale polynomial algebra is injective. -/
theorem finite_formallyEtale_mvPolynomial_injective (n : ℕ)
    [Algebra (MvPolynomial (Fin n) K) C]
    [Module.Finite (MvPolynomial (Fin n) K) C]
    [Algebra.FormallyEtale (MvPolynomial (Fin n) K) C] :
    Function.Injective (algebraMap (MvPolynomial (Fin n) K) C) := by
  let : Algebra.FinitePresentation (MvPolynomial (Fin n) K) C :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let : Algebra.Smooth (MvPolynomial (Fin n) K) C := {}
  exact FaithfulSMul.algebraMap_injective _ _

end PolynomialExtension

section ValuationSubringGrowth

variable {L E : Type*} [Field L] [CharZero L] [Field E] [Algebra L E]

private theorem valuation_growth_on_subring (v : AddValuation E (WithTop ℤ))
    (O : ValuationSubring E) (hO : O = v.toValuation.valuationSubring)
    [Algebra L O] [IsScalarTower L O E]
    [Algebra.IsSeparable L (IsLocalRing.ResidueField O)]
    (D : Derivation L E E) (π : O) (hπ : v (π : E) = 1)
    (hbounded : ∃ N : ℤ, ∀ a : O, (N : WithTop ℤ) ≤ v (D a))
    (t : O) (e : ℤ) (he : 0 < e) (htval : v (t : E) = e)
    (ht : D t = -(t : E) ^ 2) (x : E) : v x + (e : WithTop ℤ) ≤ v (D x) := by
  subst O
  exact TetrahedronColDirVasconcelos.valuation_growth_of_inverse_square v D π hπ
    (TetrahedronColDirVasconcelos.maximalIdeal_eq_span_of_valuation_one v π hπ)
    hbounded t e he htval ht x

end ValuationSubringGrowth

section InfinityNormalization

/-- The local ring of the rational function field at infinity. -/
noncomputable abbrev InfinityRing (L : Type*) [Field L] [DecidableEq (RatFunc L)] :=
  (RatFunc.inftyValuation L).valuationSubring

variable (L : Type*) [Field L] [DecidableEq (RatFunc L)]

instance infinityRing_isDiscreteValuationRing : IsDiscreteValuationRing (InfinityRing L) := by
  infer_instance

private theorem ratio_infty_lt {p q : Polynomial L} (hq : q ≠ 0)
    (hdeg : p.degree < q.degree) : RatFunc.inftyValuation L
      (algebraMap (Polynomial L) (RatFunc L) p /
        algebraMap (Polynomial L) (RatFunc L) q) < 1 := by
  by_cases hp : p = 0
  · simp [hp]
  rw [(RatFunc.inftyValuation L).map_div]
  change RatFunc.inftyValuationDef L (algebraMap (Polynomial L) (RatFunc L) p) /
    RatFunc.inftyValuationDef L (algebraMap (Polynomial L) (RatFunc L) q) < 1
  rw [RatFunc.inftyValuation.polynomial L hp, RatFunc.inftyValuation.polynomial L hq,
    ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  rw [Polynomial.degree_eq_natDegree hp, Polynomial.degree_eq_natDegree hq] at hdeg
  norm_cast at hdeg
  omega

/-- Every rational function regular at infinity has a constant residue. -/
theorem residue_infty_constant (r : RatFunc L) (hv : RatFunc.inftyValuation L r ≤ 1) :
    ∃ c : L, RatFunc.inftyValuation L (r - RatFunc.C c) < 1 := by
  by_cases hr : r = 0
  · exact ⟨0, by simp [hr]⟩
  have hp : r.num ≠ 0 := RatFunc.num_ne_zero hr
  have hdeg : r.num.natDegree ≤ r.denom.natDegree := by
    have he : WithZero.exp r.intDegree ≤ WithZero.exp (0 : ℤ) := by
      simpa only [RatFunc.inftyValuation_apply,
        RatFunc.inftyValuation_of_ne_zero L hr, WithZero.exp_zero] using hv
    have hi := WithZero.exp_le_exp.mp he
    dsimp only [RatFunc.intDegree] at hi
    omega
  by_cases hlt : r.num.natDegree < r.denom.natDegree
  · refine ⟨0, ?_⟩
    have hd : r.num.degree < r.denom.degree := by
      rw [Polynomial.degree_eq_natDegree hp,
        Polynomial.degree_eq_natDegree (RatFunc.denom_ne_zero r)]
      exact_mod_cast hlt
    simpa only [map_zero, sub_zero, RatFunc.num_div_denom] using
      ratio_infty_lt L (RatFunc.denom_ne_zero r) hd
  have heq : r.num.natDegree = r.denom.natDegree := by omega
  have hc : r.num.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hd : r.num.degree = r.denom.degree := by
    rw [Polynomial.degree_eq_natDegree hp,
      Polynomial.degree_eq_natDegree (RatFunc.denom_ne_zero r), heq]
  have hdrop : (r.num - Polynomial.C r.num.leadingCoeff * r.denom).degree <
      r.denom.degree := by
    have hh := Polynomial.degree_sub_lt_left
      (p := r.num) (q := Polynomial.C r.num.leadingCoeff * r.denom)
      (by rw [Polynomial.degree_C_mul hc, hd]) hp
      ((RatFunc.monic_denom r).leadingCoeff_C_mul r.num.leadingCoeff).symm
    exact hh.trans_le hd.le
  refine ⟨r.num.leadingCoeff, ?_⟩
  have hrat : r - RatFunc.C r.num.leadingCoeff =
      algebraMap (Polynomial L) (RatFunc L)
        (r.num - Polynomial.C r.num.leadingCoeff * r.denom) /
      algebraMap (Polynomial L) (RatFunc L) r.denom := by
    nth_rw 1 [← RatFunc.num_div_denom r]
    rw [map_sub, map_mul, RatFunc.algebraMap_C, sub_div,
      mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r))]
  rw [hrat]
  exact ratio_infty_lt L (RatFunc.denom_ne_zero r) hdrop

noncomputable instance infinityRing_algebra : Algebra L (InfinityRing L) :=
  ((algebraMap L (RatFunc L)).codRestrict (RatFunc.inftyValuation L).valuationSubring
    fun c => by
      change RatFunc.inftyValuation L (RatFunc.C c) ≤ 1
      by_cases hc : c = 0
      · simp [hc]
      · exact (RatFunc.inftyValuation.C L hc).le).toAlgebra

instance infinityRing_isScalarTower : IsScalarTower L (InfinityRing L) (RatFunc L) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The residue field at infinity is generated by the coefficient field. -/
theorem infinityRing_residue_algebraMap_surjective :
    Function.Surjective (algebraMap L (IsLocalRing.ResidueField (InfinityRing L))) := by
  intro y
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨c, hc⟩ := residue_infty_constant L (r : RatFunc L) r.property
  refine ⟨c, ?_⟩
  change IsLocalRing.residue (InfinityRing L) (algebraMap L (InfinityRing L) c) =
    IsLocalRing.residue (InfinityRing L) r
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (IsLocalRing.residue_eq_zero_iff _).mpr
    ((Valuation.mem_maximalIdeal_iff (v := RatFunc.inftyValuation L)).mpr hc)

instance infinityRing_finite_residue :
    Module.Finite L (IsLocalRing.ResidueField (InfinityRing L)) :=
  Module.Finite.of_surjective (Algebra.linearMap L
    (IsLocalRing.ResidueField (InfinityRing L))) (infinityRing_residue_algebraMap_surjective L)

variable (E : Type*) [Field E] [Algebra (RatFunc L) E]

/-- Normalize the infinity local ring in a finite rational function field extension. -/
noncomputable abbrev InfinityNormalization := integralClosure (InfinityRing L) E

noncomputable instance infinityNormalization_algebra :
    Algebra L (InfinityNormalization L E) :=
  Algebra.compHom (InfinityNormalization L E) (algebraMap L (InfinityRing L))

instance infinityNormalization_isScalarTower :
    IsScalarTower L (InfinityRing L) (InfinityNormalization L E) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

variable [FiniteDimensional (RatFunc L) E] [Algebra.IsSeparable (RatFunc L) E]

instance infinityNormalization_finite : Module.Finite (InfinityRing L)
    (InfinityNormalization L E) :=
  IsIntegralClosure.finite (InfinityRing L) (RatFunc L) E (InfinityNormalization L E)

instance infinityNormalization_isDedekindDomain : IsDedekindDomain
    (InfinityNormalization L E) :=
  IsIntegralClosure.isDedekindDomain (InfinityRing L) (RatFunc L) E
    (InfinityNormalization L E)

instance infinityNormalization_isFractionRing :
    IsFractionRing (InfinityNormalization L E) E :=
  IsIntegralClosure.isFractionRing_of_finite_extension (InfinityRing L) (RatFunc L) E
    (InfinityNormalization L E)

omit [FiniteDimensional (RatFunc L) E] [Algebra.IsSeparable (RatFunc L) E] in
/-- Every infinity prime contracts to the maximal ideal at infinity. -/
theorem infinityNormalization_heightOne_under
    (P : IsDedekindDomain.HeightOneSpectrum (InfinityNormalization L E)) :
    P.asIdeal.under (InfinityRing L) = IsLocalRing.maximalIdeal (InfinityRing L) :=
  IsLocalRing.eq_maximalIdeal (P.under (InfinityRing L)).isMaximal

instance infinityNormalization_finite_heightOneSpectrum :
    Finite (IsDedekindDomain.HeightOneSpectrum (InfinityNormalization L E)) := by
  let f : IsDedekindDomain.HeightOneSpectrum (InfinityNormalization L E) →
      (IsLocalRing.maximalIdeal (InfinityRing L)).primesOver (InfinityNormalization L E) :=
    fun P => ⟨P.asIdeal, P.isPrime,
      (Ideal.liesOver_iff _ _).mpr (infinityNormalization_heightOne_under L E P).symm⟩
  exact Finite.of_injective f fun P Q h =>
    IsDedekindDomain.HeightOneSpectrum.ext (congrArg Subtype.val h)

instance infinityNormalization_nonempty_heightOneSpectrum :
    Nonempty (IsDedekindDomain.HeightOneSpectrum (InfinityNormalization L E)) := by
  obtain ⟨P, hP, hPm⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (R := InfinityRing L) (S := InfinityNormalization L E)
    (IsLocalRing.maximalIdeal (InfinityRing L))
  exact ⟨⟨P, hP.isPrime, Ideal.ne_bot_of_mem_primesOver
    (IsDiscreteValuationRing.not_a_field (InfinityRing L)) ⟨hP.isPrime, hPm⟩⟩⟩

noncomputable instance infinityPrimeRing_algebra
    (P : IsDedekindDomain.HeightOneSpectrum (InfinityNormalization L E)) :
    Algebra L (P.valuationSubringAtPrime E) :=
  Algebra.compHom (P.valuationSubringAtPrime E)
    (algebraMap L (InfinityNormalization L E))

instance infinityPrimeRing_isScalarTower
    (P : IsDedekindDomain.HeightOneSpectrum (InfinityNormalization L E)) :
    IsScalarTower L (InfinityNormalization L E) (P.valuationSubringAtPrime E) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The residue field at an infinity prime is finite over the coefficient field;
the localized normalization itself is not asserted to be finite. -/
noncomputable instance infinityPrimeRing_finite_residue
    (P : IsDedekindDomain.HeightOneSpectrum (InfinityNormalization L E)) :
    Module.Finite L (IsLocalRing.ResidueField (P.valuationSubringAtPrime E)) := by
  let : P.asIdeal.LiesOver (IsLocalRing.maximalIdeal (InfinityRing L)) :=
    (Ideal.liesOver_iff _ _).mpr (infinityNormalization_heightOne_under L E P).symm
  let : Algebra (IsLocalRing.ResidueField (InfinityRing L))
      (InfinityNormalization L E ⧸ P.asIdeal) :=
    inferInstanceAs (Algebra (InfinityRing L ⧸ IsLocalRing.maximalIdeal (InfinityRing L))
      (InfinityNormalization L E ⧸ P.asIdeal))
  let : IsScalarTower L (IsLocalRing.ResidueField (InfinityRing L))
      (InfinityNormalization L E ⧸ P.asIdeal) :=
    inferInstanceAs (IsScalarTower L
      (InfinityRing L ⧸ IsLocalRing.maximalIdeal (InfinityRing L))
      (InfinityNormalization L E ⧸ P.asIdeal))
  let : Module.Finite (IsLocalRing.ResidueField (InfinityRing L))
      (InfinityNormalization L E ⧸ P.asIdeal) :=
    inferInstanceAs (Module.Finite
      (InfinityRing L ⧸ IsLocalRing.maximalIdeal (InfinityRing L))
      (InfinityNormalization L E ⧸ P.asIdeal))
  let : Module.Finite L (InfinityNormalization L E ⧸ P.asIdeal) :=
    Module.Finite.trans (IsLocalRing.ResidueField (InfinityRing L))
      (InfinityNormalization L E ⧸ P.asIdeal)
  exact Module.Finite.equiv
    ((IsLocalization.AtPrime.equivQuotMaximalIdeal P.asIdeal
      (P.valuationSubringAtPrime E)).restrictScalars L).toLinearEquiv

/-- Positivity at all infinity primes forces the field norm into the maximal
ideal of the infinity valuation ring. -/
theorem norm_inftyValuation_lt_one_of_infinity_primes (z : E)
    (hz : ∀ P : IsDedekindDomain.HeightOneSpectrum (InfinityNormalization L E),
      P.valuation E z < 1) :
    RatFunc.inftyValuation L (Algebra.norm (RatFunc L) z) < 1 := by
  obtain ⟨a, ha⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := InfinityNormalization L E) E z (fun P => (hz P).le)
  let P : IsDedekindDomain.HeightOneSpectrum (InfinityNormalization L E) :=
    Classical.choice inferInstance
  have haP : a ∈ P.asIdeal := by
    apply (P.valuation_lt_one_iff_mem (K := E) a).mp
    simpa only [ha] using hz P
  have hnP : algebraMap (InfinityRing L) (InfinityNormalization L E)
      (Algebra.intNorm (InfinityRing L) (InfinityNormalization L E) a) ∈ P.asIdeal :=
    Ideal.mem_of_dvd _ (Algebra.dvd_algebraMap_intNorm_self
      (InfinityRing L) (InfinityNormalization L E) a) haP
  have hn : Algebra.intNorm (InfinityRing L) (InfinityNormalization L E) a ∈
      IsLocalRing.maximalIdeal (InfinityRing L) := by
    rw [← infinityNormalization_heightOne_under L E P]
    exact hnP
  have hsmall := (Valuation.mem_maximalIdeal_iff (v := RatFunc.inftyValuation L)).mp hn
  change RatFunc.inftyValuation L (algebraMap (InfinityRing L) (RatFunc L)
    (Algebra.intNorm (InfinityRing L) (InfinityNormalization L E) a)) < 1 at hsmall
  rw [Algebra.algebraMap_intNorm (L := E), ha] at hsmall
  exact hsmall

/-- Integral elements at an infinity prime have fractions with unit denominators
in the finite normalization. -/
theorem infinityPrime_integer_fraction
    (P : IsDedekindDomain.HeightOneSpectrum (InfinityNormalization L E))
    (a : E) (ha : P.valuation E a ≤ 1) :
    ∃ s t : InfinityNormalization L E,
      P.valuation E (algebraMap (InfinityNormalization L E) E t) = 1 ∧
      a = algebraMap (InfinityNormalization L E) E s /
        algebraMap (InfinityNormalization L E) E t := by
  obtain ⟨s, t, hst⟩ := P.exists_primeCompl_mul_eq_of_integer a ha
  have ht : P.valuation E (algebraMap (InfinityNormalization L E) E t) = 1 := by
    rw [P.valuation_of_algebraMap]
    exact (P.intValuation_eq_one_iff_mem_primeCompl t).mpr t.property
  have htne : algebraMap (InfinityNormalization L E) E t ≠ 0 := by
    intro h
    simp only [h, map_zero, zero_ne_one] at ht
  exact ⟨s, t, ht, (eq_div_iff htne).mpr hst⟩

section CoefficientTowers

variable [Algebra L E] [IsScalarTower L (RatFunc L) E]

instance infinityNormalization_isScalarTower_field :
    IsScalarTower L (InfinityNormalization L E) E :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap L E c = algebraMap (RatFunc L) E (algebraMap L (RatFunc L) c)
    exact IsScalarTower.algebraMap_apply L (RatFunc L) E c

instance infinityPrimeRing_isScalarTower_field
    (P : IsDedekindDomain.HeightOneSpectrum (InfinityNormalization L E)) :
    IsScalarTower L (P.valuationSubringAtPrime E) E :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap L E c = algebraMap (InfinityNormalization L E) E
      (algebraMap L (InfinityNormalization L E) c)
    exact IsScalarTower.algebraMap_apply L (InfinityNormalization L E) E c

/-- A derivation extending differentiation of the rational coordinate increases
every normalized infinity valuation by at least one. -/
theorem infinityPrime_derivation_growth [CharZero L]
    (d : Derivation L (RatFunc L) (RatFunc L)) (hdX : d RatFunc.X = 1)
    (D : Derivation L E E)
    (hd : ∀ r : RatFunc L, D (algebraMap (RatFunc L) E r) =
      algebraMap (RatFunc L) E (d r))
    (P : IsDedekindDomain.HeightOneSpectrum (InfinityNormalization L E)) (x : E) :
    TetrahedronColDirVasconcelos.intAddValuation (P.valuation E) x + 1 ≤
      TetrahedronColDirVasconcelos.intAddValuation (P.valuation E) (D x) := by
  let R := InfinityRing L
  let S := InfinityNormalization L E
  let w := P.valuation E
  let v := TetrahedronColDirVasconcelos.intAddValuation w
  let O := P.valuationSubringAtPrime E
  have hS (s : S) : 0 ≤ v (algebraMap S E s) := by
    apply (TetrahedronColDirVasconcelos.intAddValuation_nonneg_iff w _).mpr
    change P.valuation E (algebraMap S E s) ≤ 1
    rw [P.valuation_of_algebraMap]
    exact P.intValuation_le_one s
  have hR (r : R) : 0 ≤ v (D (algebraMap R E r)) := by
    let dr : R := ⟨d (r : RatFunc L),
      TetrahedronColDirVasconcelos.inftyValuation_derivation_preserves_integerRing
        d hdX r.property⟩
    have hDr : D (algebraMap R E r) = algebraMap S E (algebraMap R S dr) := by
      change D (algebraMap (RatFunc L) E (r : RatFunc L)) =
        algebraMap (RatFunc L) E (d (r : RatFunc L))
      exact hd _
    rw [hDr]
    exact hS _
  have hfractions (a : v.toValuation.valuationSubring) : ∃ s t : S,
      v (algebraMap S E t) = 0 ∧ (a : E) = algebraMap S E s / algebraMap S E t := by
    obtain ⟨s, t, ht, ha⟩ := infinityPrime_integer_fraction L E P (a : E)
      ((TetrahedronColDirVasconcelos.intAddValuation_nonneg_iff w _).mp a.property)
    exact ⟨s, t, (TetrahedronColDirVasconcelos.intAddValuation_eq_zero_iff w _).mpr ht, ha⟩
  obtain ⟨N, hN⟩ :=
    TetrahedronColDirVasconcelos.exists_derivative_lower_bound_of_finite_localization
      v D hS hR hfractions
  have hbounded : ∃ N : ℤ, ∀ a : O, (N : WithTop ℤ) ≤ v (D a) := by
    refine ⟨N, fun a => ?_⟩
    have ha : w (a : E) ≤ 1 := P.valuationSubringAtPrime_le_valuation a.property
    exact hN ⟨a, (TetrahedronColDirVasconcelos.intAddValuation_nonneg_iff w _).mpr ha⟩
  have hO : O = v.toValuation.valuationSubring :=
    P.valuationSubringAtPrime_eq_valuationSubring.trans
      (TetrahedronColDirVasconcelos.intAddValuation_valuationSubring w).symm
  let : Algebra.IsSeparable L (IsLocalRing.ResidueField O) := inferInstance
  obtain ⟨π₀, hπ₀⟩ := P.valuation_exists_uniformizer E
  have hπv : v π₀ = 1 :=
    TetrahedronColDirVasconcelos.intAddValuation_uniformizer w hπ₀
  let π : O := ⟨π₀, by
    rw [hO]
    change 0 ≤ v π₀
    rw [hπv]
    exact zero_le_one⟩
  have htRsmall : RatFunc.inftyValuation L (1 / RatFunc.X) < 1 := by
    rw [RatFunc.inftyValuation.X_inv, ← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr (by norm_num)
  let tR : R := ⟨1 / RatFunc.X, htRsmall.le⟩
  have htSP : algebraMap R S tR ∈ P.asIdeal := by
    change tR ∈ P.asIdeal.under R
    rw [infinityNormalization_heightOne_under L E P]
    exact (Valuation.mem_maximalIdeal_iff (v := RatFunc.inftyValuation L)).mpr htRsmall
  let t : O := algebraMap S O (algebraMap R S tR)
  have htpos : 0 < v (t : E) := by
    apply (TetrahedronColDirVasconcelos.intAddValuation_pos_iff w _).mpr
    change P.valuation E (algebraMap S E (algebraMap R S tR)) < 1
    exact (P.valuation_lt_one_iff_mem (algebraMap R S tR)).mpr htSP
  have htne : (t : E) ≠ 0 := by
    change algebraMap (RatFunc L) E (1 / RatFunc.X) ≠ 0
    intro h
    apply (one_div_ne_zero (RatFunc.X_ne_zero (K := L)))
    exact (algebraMap (RatFunc L) E).injective (by simpa only [map_zero] using h)
  obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr htne)
  have hepos : 0 < e := by
    rw [← he] at htpos
    exact WithTop.coe_lt_coe.mp htpos
  have ht : D t = -(t : E) ^ 2 := by
    change D (algebraMap (RatFunc L) E (1 / RatFunc.X)) =
      -(algebraMap (RatFunc L) E (1 / RatFunc.X)) ^ 2
    rw [hd]
    simp only [one_div, d.leibniz_inv, hdX, smul_eq_mul, mul_one, map_neg, map_pow]
  have hgrowth := valuation_growth_on_subring v O hO D π hπv hbounded
    t e hepos he.symm ht x
  have hle : (1 : WithTop ℤ) ≤ (e : WithTop ℤ) := by
    exact_mod_cast (show 1 ≤ e by omega)
  exact (add_le_add le_rfl hle).trans hgrowth

end CoefficientTowers

end InfinityNormalization

section PolynomialLocalNilpotence

section ChangeBase

variable {K B A M : Type*} [CommRing K] [CommRing B] [CommRing A] [AddCommGroup M]
variable [Algebra K A] [Module A M] [Module K M]
variable [Algebra B A] [Module B M] [IsScalarTower B A M]

/-- A derivation annihilating a larger coefficient ring is linear over that ring. -/
def derivationOverBase (D : Derivation K A M)
    (h : ∀ b : B, D (algebraMap B A b) = 0) : Derivation B A M where
  toFun := D
  map_add' := map_add D
  map_smul' b a := by
    rw [Algebra.smul_def, D.leibniz, h, smul_zero, add_zero, algebraMap_smul]
    rfl
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

end ChangeBase

/-- A derivation killing the original coefficients also kills a formally
unramified coefficient extension, including localization to a fraction field. -/
theorem derivation_annihilates_formallyUnramified_coefficients
    {K B L E : Type*} [CommRing K] [CommRing B] [CommRing L] [CommRing E]
    [Algebra K L] [Algebra K E] [Algebra B L] [Algebra B E] [Algebra L E]
    [IsScalarTower K L E] [IsScalarTower B L E]
    [Algebra.FormallyUnramified B L]
    (D : Derivation K E E) (h : ∀ b : B, D (algebraMap B E b) = 0) :
    ∀ l : L, D (algebraMap L E l) = 0 := by
  let F : Derivation B L E := derivationOverBase (D.compAlgebraMap L) fun b => by
    change D (algebraMap L E (algebraMap B L b)) = 0
    rw [← IsScalarTower.algebraMap_apply B L E]
    exact h b
  have hz : F = 0 := by
    ext l
    rw [← F.liftKaehlerDifferential_comp_D l,
      Subsingleton.elim (KaehlerDifferential.D B L l) 0, map_zero]
    rfl
  exact fun l => Derivation.congr_fun hz l

theorem derivation_ratFunc_map
    {L E : Type*} [Field L] [Field E]
    [Algebra L E] [Algebra (RatFunc L) E] [IsScalarTower L (RatFunc L) E]
    [Algebra (Polynomial L) E] [IsScalarTower (Polynomial L) (RatFunc L) E]
    [IsScalarTower L (Polynomial L) E]
    (D : Derivation L E E) (d : Derivation L (RatFunc L) (RatFunc L))
    (hX : D (algebraMap (RatFunc L) E RatFunc.X) =
      algebraMap (RatFunc L) E (d RatFunc.X)) :
    ∀ r : RatFunc L, D (algebraMap (RatFunc L) E r) =
      algebraMap (RatFunc L) E (d r) := by
  have hpoly : ∀ p : Polynomial L,
      D (algebraMap (RatFunc L) E (algebraMap (Polynomial L) (RatFunc L) p)) =
      algebraMap (RatFunc L) E (d (algebraMap (Polynomial L) (RatFunc L) p)) := by
    have he : D.compAlgebraMap (Polynomial L) =
        ((Algebra.linearMap (RatFunc L) E).compDer d).compAlgebraMap (Polynomial L) := by
      apply Polynomial.derivation_ext
      change D (algebraMap (Polynomial L) E Polynomial.X) =
        algebraMap (RatFunc L) E (d RatFunc.X)
      rw [IsScalarTower.algebraMap_apply (Polynomial L) (RatFunc L) E]
      exact hX
    intro p
    rw [← IsScalarTower.algebraMap_apply (Polynomial L) (RatFunc L) E]
    exact Derivation.congr_fun he p
  intro r
  induction r using RatFunc.induction_on with
  | f p q _ =>
    simp only [map_div₀, D.leibniz_div, d.leibniz_div, smul_eq_mul,
      map_mul, map_pow, map_inv₀, map_sub, hpoly]

variable {L C : Type*} [Field L] [CharZero L] [CommRing C] [IsDomain C]
variable [Algebra L C] [Algebra (Polynomial L) C]
variable [IsScalarTower L (Polynomial L) C] [Module.Finite (Polynomial L) C]

/-- Differentiation of the coordinate is locally nilpotent in a finite domain
over a characteristic-zero polynomial ring. -/
theorem polynomial_derivation_isLocallyNilpotent
    (hinj : Function.Injective (algebraMap (Polynomial L) C))
    (D : Derivation L C C) (hDX : D (algebraMap (Polynomial L) C Polynomial.X) = 1) :
    IsLocallyNilpotent D := by
  classical
  let A := Polynomial L
  let M := Algebra.algebraMapSubmonoid C (nonZeroDivisors A)
  let E := Localization M
  have hM : M ≤ nonZeroDivisors C :=
    map_le_nonZeroDivisors_of_injective (algebraMap A C) hinj le_rfl
  let : IsDomain E := IsLocalization.isDomain_of_le_nonZeroDivisors E hM
  let : IsLocalization ((nonZeroDivisors A).map (algebraMap A C)) E :=
    inferInstanceAs (IsLocalization M (Localization M))
  let φ : RatFunc L →+* E := IsLocalization.map E (algebraMap A C)
    (Submonoid.le_comap_map (nonZeroDivisors A))
  let : Algebra (RatFunc L) E := φ.toAlgebra
  let : IsScalarTower A (RatFunc L) E := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap A E a = φ (algebraMap A (RatFunc L) a)
    exact (IsLocalization.map_eq (Q := E) (g := algebraMap A C)
      (Submonoid.le_comap_map (nonZeroDivisors A)) a).symm
  let : Module.Finite (RatFunc L) E :=
    Module.Finite.of_isLocalization A C (nonZeroDivisors A)
  let : Field E := fieldOfFiniteDimensional (RatFunc L) E
  let : IsScalarTower L (RatFunc L) E := IsScalarTower.of_algebraMap_eq fun l => by
    rw [IsScalarTower.algebraMap_apply L A E,
      IsScalarTower.algebraMap_apply A (RatFunc L) E,
      ← IsScalarTower.algebraMap_apply L A (RatFunc L)]
  have hCE : Function.Injective (algebraMap C E) := IsLocalization.injective E hM
  let : Algebra.FormallyEtale C E :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := E) M
  let DE : Derivation L E E := liftDerivation (A := C) D
  have hD (c : C) : DE (algebraMap C E c) = algebraMap C E (D c) :=
    liftDerivation_algebraMap D c
  let : Algebra.FormallyEtale A (RatFunc L) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  let d : Derivation L (RatFunc L) (RatFunc L) :=
    liftDerivation (A := A) (Polynomial.derivative' (R := L))
  have hdX : d RatFunc.X = 1 := by
    change liftDerivation (A := A) (Polynomial.derivative' (R := L))
      (algebraMap A (RatFunc L) Polynomial.X) = 1
    rw [liftDerivation_algebraMap]
    simp [Polynomial.derivative']
  have hXmap : algebraMap (RatFunc L) E RatFunc.X =
      algebraMap C E (algebraMap A C Polynomial.X) := by
    rw [← IsScalarTower.algebraMap_apply A C E,
      IsScalarTower.algebraMap_apply A (RatFunc L) E]
    rfl
  have hDEX : DE (algebraMap (RatFunc L) E RatFunc.X) = 1 := by
    rw [hXmap, hD, hDX, map_one]
  have hd : ∀ r : RatFunc L, DE (algebraMap (RatFunc L) E r) =
      algebraMap (RatFunc L) E (d r) :=
    derivation_ratFunc_map DE d (by simpa only [hdX, map_one] using hDEX)
  let v : IsDedekindDomain.HeightOneSpectrum (InfinityNormalization L E) →
      C → WithTop ℤ := fun P c =>
    TetrahedronColDirVasconcelos.intAddValuation (P.valuation E) (algebraMap C E c)
  refine isLocallyNilpotent_of_finite_growth D v ?_ ?_
  · intro P c
    change TetrahedronColDirVasconcelos.intAddValuation (P.valuation E)
        (algebraMap C E c) + 1 ≤
      TetrahedronColDirVasconcelos.intAddValuation (P.valuation E)
        (algebraMap C E (D c))
    rw [← hD]
    exact infinityPrime_derivation_growth L E d hdX DE hd P (algebraMap C E c)
  · intro c hc
    have hsmall : RatFunc.inftyValuation L
        (Algebra.norm (RatFunc L) (algebraMap C E c)) < 1 :=
      norm_inftyValuation_lt_one_of_infinity_primes L E (algebraMap C E c) fun P =>
        (TetrahedronColDirVasconcelos.intAddValuation_pos_iff (P.valuation E) _).mp (hc P)
    have hi : IsIntegral A (algebraMap C E c) :=
      (IsIntegral.of_finite A c).algebraMap
    have hz := TetrahedronColDirVasconcelos.eq_zero_of_integral_of_norm_inftyValuation_lt_one
      hi hsmall
    exact hCE (by simpa only [map_zero] using hz)

end PolynomialLocalNilpotence

section MvPolynomialLocalNilpotence

attribute [local instance] Polynomial.algebra Polynomial.isLocalization

variable {K C : Type*} [Field K] [CharZero K] [CommRing C] [IsDomain C] [Algebra K C]

/-- Lifted first polynomial partial derivatives are locally nilpotent in finite
formally étale domains over characteristic-zero polynomial rings. -/
theorem liftPartialDerivation_isLocallyNilpotent (n : ℕ)
    [Algebra (MvPolynomial (Fin (n + 1)) K) C]
    [IsScalarTower K (MvPolynomial (Fin (n + 1)) K) C]
    [Module.Finite (MvPolynomial (Fin (n + 1)) K) C]
    [Algebra.FormallyEtale (MvPolynomial (Fin (n + 1)) K) C] :
    IsLocallyNilpotent (liftPartialDerivation (K := K) (C := C) (0 : Fin (n + 1))) := by
  let D := liftPartialDerivation (K := K) (C := C) (0 : Fin (n + 1))
  let B := MvPolynomial (Fin n) K
  let A := MvPolynomial (Fin (n + 1)) K
  let P := Polynomial B
  let e : A ≃ₐ[K] P := MvPolynomial.finSuccEquiv K n
  let gP : P →ₐ[K] C := (IsScalarTower.toAlgHom K A C).comp e.symm.toAlgHom
  let : Algebra P C := gP.toRingHom.toAlgebra
  let : IsScalarTower K P C := IsScalarTower.of_algHom gP
  let gB : B →ₐ[K] C := gP.comp Polynomial.CAlgHom
  let : Algebra B C := gB.toRingHom.toAlgebra
  let : IsScalarTower K B C := IsScalarTower.of_algHom gB
  let : IsScalarTower B P C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Module.Finite P C := Module.Finite.of_equiv_equiv e.toRingEquiv
    (RingEquiv.refl C) (RingHom.ext fun a => by
      change gP (e a) = algebraMap A C a
      simp [gP])
  have hPinj : Function.Injective (algebraMap P C) :=
    (finite_formallyEtale_mvPolynomial_injective (n + 1)).comp e.symm.injective
  have heX : e.symm Polynomial.X = MvPolynomial.X 0 :=
    e.symm_apply_eq.mpr MvPolynomial.finSuccEquiv_X_zero.symm
  have hs : D (algebraMap P C Polynomial.X) = 1 := by
    change D (algebraMap A C (e.symm Polynomial.X)) = 1
    rw [heX]
    exact liftPartialDerivation_slice (0 : Fin (n + 1))
  have hB : ∀ b : B, D (algebraMap B C b) = 0 := by
    have hz : D.compAlgebraMap B = 0 := by
      apply MvPolynomial.derivation_ext
      intro i
      change D (algebraMap A C (e.symm (Polynomial.C (MvPolynomial.X i)))) = 0
      have hei : e.symm (Polynomial.C (MvPolynomial.X i)) =
          MvPolynomial.X i.succ :=
        e.symm_apply_eq.mpr MvPolynomial.finSuccEquiv_X_succ.symm
      rw [hei]
      change liftPartialDerivation (K := K) (C := C) (0 : Fin (n + 1))
        (algebraMap (MvPolynomial (Fin (n + 1)) K) C (MvPolynomial.X i.succ)) = 0
      simp only [liftPartialDerivation_X, ite_eq_right (Ne.symm (Fin.succ_ne_zero i))]
    exact fun b => congrArg (fun d : Derivation K B C => d b) hz
  let L := FractionRing B
  let CL := TetrahedronColDirVasconcelos.CoefficientLocalization.Ring B C
  let : IsDomain CL :=
    TetrahedronColDirVasconcelos.CoefficientLocalization.isDomain B C hPinj
  let : IsScalarTower K L CL := IsScalarTower.of_algebraMap_eq fun k => by
    rw [IsScalarTower.algebraMap_apply K B CL,
      IsScalarTower.algebraMap_apply B L CL,
      ← IsScalarTower.algebraMap_apply K B L]
  let : Algebra.FormallyUnramified B L :=
    Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors B)
  let : Algebra.FormallyEtale C CL := Algebra.FormallyEtale.of_isLocalization
    (Algebra.algebraMapSubmonoid C (nonZeroDivisors B))
  let DK : Derivation K CL CL := liftDerivation (A := C) D
  have hBCL : ∀ b : B, DK (algebraMap B CL b) = 0 := by
    intro b
    change liftDerivation (A := C) D (algebraMap B CL b) = 0
    rw [IsScalarTower.algebraMap_apply B C CL, liftDerivation_algebraMap, hB, map_zero]
  have hL : ∀ l : L, DK (algebraMap L CL l) = 0 :=
    derivation_annihilates_formallyUnramified_coefficients DK hBCL
  let DL : Derivation L CL CL := derivationOverBase DK hL
  have hsL : DL (algebraMap (Polynomial L) CL Polynomial.X) = 1 := by
    change DK (algebraMap (Polynomial L) CL Polynomial.X) = 1
    rw [TetrahedronColDirVasconcelos.CoefficientLocalization.algebraMap_X B C]
    change liftDerivation (A := C) D
      (algebraMap C CL (algebraMap P C Polynomial.X)) = 1
    rw [liftDerivation_algebraMap, hs, map_one]
  have hDL : IsLocallyNilpotent DL := polynomial_derivation_isLocallyNilpotent
    (TetrahedronColDirVasconcelos.CoefficientLocalization.polynomial_algebraMap_injective
      B C hPinj) DL hsL
  have hCI := TetrahedronColDirVasconcelos.CoefficientLocalization.algebraMap_injective
    B C hPinj
  intro c
  obtain ⟨j, hj⟩ := hDL (algebraMap C CL c)
  refine ⟨j, hCI ?_⟩
  have hiter (j : ℕ) : DL^[j] (algebraMap C CL c) = algebraMap C CL (D^[j] c) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [Function.iterate_succ_apply', ih]
      exact liftDerivation_algebraMap D _
  simpa only [map_zero] using (hiter j).symm.trans hj

end MvPolynomialLocalNilpotence

section DimensionInduction

universe u v

variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]

/-- Dimension induction, with the local nilpotence input stated explicitly. -/
theorem finite_formallyEtale_mvPolynomial_bijective_of_locallyNilpotent
    (hV : ∀ (m : ℕ) (S : Type v) [CommRing S] [IsDomain S] [Algebra K S]
      [Algebra (MvPolynomial (Fin (m + 1)) K) S]
      [IsScalarTower K (MvPolynomial (Fin (m + 1)) K) S]
      [Module.Finite (MvPolynomial (Fin (m + 1)) K) S]
      [Algebra.FormallyEtale (MvPolynomial (Fin (m + 1)) K) S],
      IsLocallyNilpotent (liftPartialDerivation (K := K) (C := S) (0 : Fin (m + 1))))
    (n : ℕ) {C : Type v} [CommRing C] [IsDomain C] [Algebra K C]
    [Algebra (MvPolynomial (Fin n) K) C]
    [IsScalarTower K (MvPolynomial (Fin n) K) C]
    [Module.Finite (MvPolynomial (Fin n) K) C]
    [Algebra.FormallyEtale (MvPolynomial (Fin n) K) C] :
    Function.Bijective (algebraMap (MvPolynomial (Fin n) K) C) := by
  induction n generalizing C with
  | zero => exact finite_mvPolynomial_fin_zero_bijective
  | succ n ih =>
    let D := liftPartialDerivation (K := K) (C := C) (0 : Fin (n + 1))
    have hD : IsLocallyNilpotent D := hV n C
    let B := MvPolynomial (Fin n) K
    let A := MvPolynomial (Fin (n + 1)) K
    let P := Polynomial B
    let e : A ≃ₐ[K] P := MvPolynomial.finSuccEquiv K n
    let gP : P →ₐ[K] C := (IsScalarTower.toAlgHom K A C).comp e.symm.toAlgHom
    let : Algebra P C := gP.toRingHom.toAlgebra
    let : IsScalarTower K P C := IsScalarTower.of_algHom gP
    let gB : B →ₐ[K] C := gP.comp Polynomial.CAlgHom
    let : Algebra B C := gB.toRingHom.toAlgebra
    let : IsScalarTower K B C := IsScalarTower.of_algHom gB
    let : IsScalarTower B P C := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let : Module.Finite P C := Module.Finite.of_equiv_equiv e.toRingEquiv
      (RingEquiv.refl C) (RingHom.ext fun a => by
        change gP (e a) = algebraMap A C a
        simp [gP])
    let : Algebra A P := e.toRingHom.toAlgebra
    let : IsScalarTower A P C := IsScalarTower.of_algebraMap_eq fun a => by
      change algebraMap A C a = gP (e a)
      simp [gP]
    let : Algebra.FormallyUnramified A P :=
      Algebra.FormallyUnramified.of_surjective (Algebra.ofId A P) e.surjective
    let : Algebra.FormallyEtale P C := Algebra.FormallyEtale.of_restrictScalars (R := A)
    have heX : e.symm Polynomial.X = MvPolynomial.X 0 :=
      e.symm_apply_eq.mpr MvPolynomial.finSuccEquiv_X_zero.symm
    have hs : D (algebraMap P C Polynomial.X) = 1 := by
      change D (algebraMap A C (e.symm Polynomial.X)) = 1
      rw [heX]
      exact liftPartialDerivation_slice (0 : Fin (n + 1))
    have hB : ∀ b : B, D (algebraMap B C b) = 0 := by
      have hz : D.compAlgebraMap B = 0 := by
        apply MvPolynomial.derivation_ext
        intro i
        change D (algebraMap A C (e.symm (Polynomial.C (MvPolynomial.X i)))) = 0
        have hei : e.symm (Polynomial.C (MvPolynomial.X i)) =
            MvPolynomial.X i.succ :=
          e.symm_apply_eq.mpr MvPolynomial.finSuccEquiv_X_succ.symm
        rw [hei]
        change liftPartialDerivation (K := K) (C := C) (0 : Fin (n + 1))
          (algebraMap (MvPolynomial (Fin (n + 1)) K) C (MvPolynomial.X i.succ)) = 0
        simp only [liftPartialDerivation_X, ite_eq_right (Ne.symm (Fin.succ_ne_zero i))]
      exact fun b => congrArg (fun d : Derivation K B C => d b) hz
    let Q := C ⧸ Ideal.span {algebraMap P C Polynomial.X}
    let : IsDomain Q :=
      (constantsQuotientSliceAlgEquiv D hD hs).symm.toMulEquiv.isDomain (constants D)
    obtain ⟨hfin, het⟩ := finite_formallyEtale_polynomial_quotient (B := B) (R := C)
    let : Module.Finite B Q := hfin
    let : Algebra.FormallyEtale B Q := het
    have hq : Function.Bijective (algebraMap B Q) := ih
    have hP : Function.Surjective (algebraMap P C) :=
      polynomial_surjective_of_slice_quotient D hD hs hB hq.2
    refine ⟨finite_formallyEtale_mvPolynomial_injective (n + 1), ?_⟩
    intro c
    obtain ⟨p, hp⟩ := hP c
    exact ⟨e.symm p, hp⟩

/-- A finite formally étale domain over affine space in characteristic zero is
trivial when the coefficient field is algebraically closed. -/
theorem finite_formallyEtale_mvPolynomial_bijective
    (n : ℕ) {C : Type v} [CommRing C] [IsDomain C] [Algebra K C]
    [Algebra (MvPolynomial (Fin n) K) C]
    [IsScalarTower K (MvPolynomial (Fin n) K) C]
    [Module.Finite (MvPolynomial (Fin n) K) C]
    [Algebra.FormallyEtale (MvPolynomial (Fin n) K) C] :
    Function.Bijective (algebraMap (MvPolynomial (Fin n) K) C) := by
  apply finite_formallyEtale_mvPolynomial_bijective_of_locallyNilpotent ?_ n
  intro m S _ _ _ _ _ _ _
  exact liftPartialDerivation_isLocallyNilpotent m

/-- The canonical equivalence furnished by finite formally étale triviality. -/
noncomputable def finite_formallyEtale_mvPolynomial_algEquiv
    (n : ℕ) {C : Type v} [CommRing C] [IsDomain C] [Algebra K C]
    [Algebra (MvPolynomial (Fin n) K) C]
    [IsScalarTower K (MvPolynomial (Fin n) K) C]
    [Module.Finite (MvPolynomial (Fin n) K) C]
    [Algebra.FormallyEtale (MvPolynomial (Fin n) K) C] :
    MvPolynomial (Fin n) K ≃ₐ[K] C :=
  AlgEquiv.ofBijective (IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) C)
    (finite_formallyEtale_mvPolynomial_bijective n)

/-- The affine-plane case of finite formally étale triviality. -/
theorem finite_formallyEtale_affinePlane_bijective
    {C : Type v} [CommRing C] [IsDomain C] [Algebra K C]
    [Algebra (MvPolynomial (Fin 2) K) C]
    [IsScalarTower K (MvPolynomial (Fin 2) K) C]
    [Module.Finite (MvPolynomial (Fin 2) K) C]
    [Algebra.FormallyEtale (MvPolynomial (Fin 2) K) C] :
    Function.Bijective (algebraMap (MvPolynomial (Fin 2) K) C) :=
  finite_formallyEtale_mvPolynomial_bijective 2

end DimensionInduction

end IntegrableSystems.Simplex.TetrahedronColDirEtale
