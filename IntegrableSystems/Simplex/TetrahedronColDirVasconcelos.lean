module

public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.FieldTheory.RatFunc.Valuation
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Valuation and coefficient localization for local nilpotence

The leading term of a bounded derivation at a discrete valuation defines a
derivation into the residue field. Detecting that derivation on a uniformizer
proves the local differential valuation estimate at infinity without using
completions. Finite module generators bound derivatives on a normalization,
and the quotient rule preserves that bound when denominators have valuation
zero. A norm lemma detects zero among elements integral over a polynomial
ring. Coefficient localization supplies the domain, scalar towers, finiteness,
and injective polynomial structure map needed to pass from a coefficient
domain to its fraction field. The growth theorem keeps its local valuation
data explicit; this file does not assert the full local nilpotence theorem.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TetrahedronColDirVasconcelos

open Polynomial IsLocalRing

variable {K O : Type*} [Field K] [CommRing O] [IsLocalRing O] [Algebra K O]
variable [Algebra.IsSeparable K (ResidueField O)]

/-- A residue-valued derivation is detected by a generator of the maximal
ideal when the residue field is separable algebraic over the coefficient field. -/
theorem residueDerivation_eq_zero_of_uniformizer
    (D : Derivation K O (ResidueField O)) {π : O}
    (hπ : maximalIdeal O = Ideal.span {π}) (hD : D π = 0) : D = 0 := by
  have hπzero : residue O π = 0 :=
    (residue_eq_zero_iff π).mpr (hπ.symm ▸ Ideal.subset_span (Set.mem_singleton π))
  have hzero : ∀ a ∈ maximalIdeal O, D a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp (hπ ▸ ha)
    simp [D.leibniz, hD, Algebra.smul_def, hπzero]
  ext a
  let p := minpoly K (residue O a)
  have hp : aeval a p ∈ maximalIdeal O := by
    apply (residue_eq_zero_iff _).mp
    change (IsScalarTower.toAlgHom K O (ResidueField O)) (aeval a p) = 0
    rw [← aeval_algHom_apply]
    exact minpoly.aeval K (residue O a)
  have heq := D.comp_aeval_eq (a := a) p
  have hne : aeval (residue O a) p.derivative ≠ 0 :=
    (Algebra.IsSeparable.isSeparable K (residue O a)).aeval_derivative_ne_zero
      (minpoly.aeval K (residue O a))
  rw [hzero _ hp, Algebra.smul_def] at heq
  have hmap : algebraMap O (ResidueField O) (aeval a p.derivative) =
      aeval (residue O a) p.derivative := by
    exact (aeval_algHom_apply (IsScalarTower.toAlgHom K O (ResidueField O)) a
      p.derivative).symm
  rw [hmap] at heq
  exact (mul_eq_zero.mp heq.symm).resolve_left hne

/-- To test whether all derivatives lie in the maximal ideal, it suffices to
test a generator. Applied to a scaled bounded derivation, this detects its
least possible derivative valuation. -/
theorem derivation_mem_maximalIdeal_iff
    (D : Derivation K O O) {π : O}
    (hπ : maximalIdeal O = Ideal.span {π}) :
    (∀ a : O, D a ∈ maximalIdeal O) ↔ D π ∈ maximalIdeal O := by
  refine ⟨fun h => h π, ?_⟩
  intro hD a
  let E : Derivation K O (ResidueField O) :=
    (Algebra.linearMap O (ResidueField O)).compDer D
  have hE : E π = 0 := (residue_eq_zero_iff _).mpr hD
  have hzero := residueDerivation_eq_zero_of_uniformizer E hπ hE
  exact (residue_eq_zero_iff _).mp (Derivation.congr_fun hzero a)

section DiscreteValuationConversion

open Multiplicative WithZero

def negIntegerExponentHom :
    Multiplicative ℤ →* Multiplicative (WithTop ℤ)ᵒᵈ where
  toFun n := Multiplicative.ofAdd (OrderDual.toDual (((-n.toAdd : ℤ) : WithTop ℤ)))
  map_one' := by change ((-(0 : ℤ) : ℤ) : WithTop ℤ) = 0; simp
  map_mul' a b := by
    change ((-(a.toAdd + b.toAdd) : ℤ) : WithTop ℤ) =
      ((-a.toAdd : ℤ) : WithTop ℤ) + ((-b.toAdd : ℤ) : WithTop ℤ)
    norm_cast
    omega

def negLogHom : ℤᵐ⁰ →*₀o Multiplicative (WithTop ℤ)ᵒᵈ where
  toMonoidWithZeroHom := WithZero.lift' negIntegerExponentHom
  monotone' := by
    intro x y h
    cases x with
    | zero => exact zero_le
    | coe a =>
      cases y with
      | zero => exact False.elim (WithZero.not_coe_le_zero a h)
      | coe b =>
        change ((-b.toAdd : ℤ) : WithTop ℤ) ≤ ((-a.toAdd : ℤ) : WithTop ℤ)
        exact WithTop.coe_le_coe.mpr (neg_le_neg (WithZero.coe_le_coe.mp h))

private lemma negLogHom_strictMono : StrictMono negLogHom := by
  intro x y h
  cases x with
  | zero =>
    cases y with
    | zero => exact False.elim (lt_irrefl _ h)
    | coe b =>
      change ((-b.toAdd : ℤ) : WithTop ℤ) < ⊤
      exact WithTop.coe_lt_top _
  | coe a =>
    cases y with
    | zero => exact False.elim (not_lt_of_ge zero_le h)
    | coe b =>
      change ((-b.toAdd : ℤ) : WithTop ℤ) < ((-a.toAdd : ℤ) : WithTop ℤ)
      exact WithTop.coe_lt_coe.mpr (neg_lt_neg (WithZero.coe_lt_coe.mp h))

/-- The normalized additive valuation associated to an integer multiplicative
valuation: `exp n` becomes `-n`, and zero becomes infinity. -/
def intAddValuation {A : Type*} [Ring A] (w : Valuation A ℤᵐ⁰) :
    AddValuation A (WithTop ℤ) :=
  AddValuation.ofValuation (w.map negLogHom)

/-- Evaluate the additive conversion on a specified finite valuation. -/
theorem intAddValuation_apply_of_exp {A : Type*} [Ring A]
    (w : Valuation A ℤᵐ⁰) {a : A} {n : ℤ} (ha : w a = WithZero.exp n) :
    intAddValuation w a = ((-n : ℤ) : WithTop ℤ) := by
  change negLogHom (w a) = _
  rw [ha]
  rfl

/-- A multiplicative uniformizer has additive valuation one. -/
theorem intAddValuation_uniformizer {A : Type*} [Ring A]
    (w : Valuation A ℤᵐ⁰) {a : A} (ha : w a = WithZero.exp (-1)) :
    intAddValuation w a = 1 := by
  simpa using intAddValuation_apply_of_exp w ha

/-- Nonnegative additive valuation is the original integrality condition. -/
theorem intAddValuation_nonneg_iff {A : Type*} [Ring A]
    (w : Valuation A ℤᵐ⁰) (a : A) : 0 ≤ intAddValuation w a ↔ w a ≤ 1 := by
  change (w.map negLogHom) a ≤ 1 ↔ w a ≤ 1
  exact (Valuation.isEquiv_map_self_of_strictMono negLogHom
    negLogHom_strictMono.injective).le_one_iff_le_one

/-- Positive additive valuation is the original maximal-ideal condition. -/
theorem intAddValuation_pos_iff {A : Type*} [Ring A]
    (w : Valuation A ℤᵐ⁰) (a : A) : 0 < intAddValuation w a ↔ w a < 1 := by
  change (w.map negLogHom) a < 1 ↔ w a < 1
  exact (Valuation.isEquiv_map_self_of_strictMono negLogHom
    negLogHom_strictMono.injective).lt_one_iff_lt_one

/-- Zero additive valuation is the original unit condition. -/
theorem intAddValuation_eq_zero_iff {A : Type*} [Ring A]
    (w : Valuation A ℤᵐ⁰) (a : A) : intAddValuation w a = 0 ↔ w a = 1 := by
  change (w.map negLogHom) a = 1 ↔ w a = 1
  exact (Valuation.isEquiv_map_self_of_strictMono negLogHom
    negLogHom_strictMono.injective).eq_one_iff_eq_one

/-- The conversion preserves the valuation ring as an actual subring of the
field, so its residue field and maximal ideal need no separate transport. -/
theorem intAddValuation_valuationSubring {F : Type*} [Field F]
    (w : Valuation F ℤᵐ⁰) :
    (intAddValuation w).toValuation.valuationSubring = w.valuationSubring := by
  apply (Valuation.isEquiv_iff_valuationSubring _ _).mp
  exact Valuation.isEquiv_map_self_of_strictMono negLogHom negLogHom_strictMono.injective

end DiscreteValuationConversion

section ValuationGrowth

variable {E : Type*} [Field E] [Algebra K E]
variable (v : AddValuation E (WithTop ℤ))

local notation "𝒪(" w ")" => Valuation.valuationSubring (AddValuation.toValuation w)

variable [Algebra K 𝒪(v)] [IsScalarTower K 𝒪(v) E]

omit [Algebra K 𝒪(v)] [IsScalarTower K 𝒪(v) E] in
/-- An element of additive valuation one generates the maximal ideal of an
integer-valued valuation ring. -/
theorem maximalIdeal_eq_span_of_valuation_one (π : 𝒪(v)) (hπ : v (π : E) = 1) :
    maximalIdeal 𝒪(v) = Ideal.span {π} := by
  ext a
  rw [Valuation.mem_maximalIdeal_iff, Ideal.mem_span_singleton,
    (Valuation.valuationSubring.integers v.toValuation).dvd_iff_le]
  change 0 < v (a : E) ↔ v (π : E) ≤ v (a : E)
  rw [hπ]
  by_cases ha : v (a : E) = ⊤
  · simp [ha]
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ha
  rw [← hn]
  norm_cast

private lemma valuation_zpow_of_uniformizer {π : E} (hπ : v π = 1) (n : ℤ) :
    v (π ^ n) = (n : WithTop ℤ) := by
  cases n with
  | ofNat n => simp [AddValuation.map_pow, hπ]
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast, AddValuation.map_inv, AddValuation.map_pow, hπ]
    simp

/-- Restrict a scalar multiple of a field derivation to its valuation ring,
when the supplied bound says that all its values are integral. -/
noncomputable def scaledIntegralDerivation (D : Derivation K E E) (c : E)
    (hc : ∀ a : 𝒪(v), 0 ≤ v (c * D a)) : Derivation K 𝒪(v) 𝒪(v) where
  toFun a := ⟨c * D a, hc a⟩
  map_add' a b := by
    apply Subtype.ext
    simp [map_add, mul_add]
  map_smul' r a := by
    apply Subtype.ext
    change c * (D.compAlgebraMap 𝒪(v)).toLinearMap (r • a) =
      ((Algebra.linearMap 𝒪(v) E).restrictScalars K)
        (r • (⟨c * D a, hc a⟩ : 𝒪(v)))
    rw [map_smul, map_smul]
    change c * (r • D a) = r • (c * D a)
    simp only [Algebra.smul_def]
    ring
  map_one_eq_zero' := by
    apply Subtype.ext
    simp
  leibniz' a b := by
    apply Subtype.ext
    change c * D ((a : E) * b) =
      (a : E) * (c * D b) + (b : E) * (c * D a)
    rw [D.leibniz]
    change c * ((a : E) * D b + (b : E) * D a) =
      (a : E) * (c * D b) + (b : E) * (c * D a)
    ring

/-- A bounded nonzero derivation has its least derivative valuation at a
uniformizer. The residue field hypothesis rules out a lower-order derivative
coming from a unit. -/
theorem uniformizer_attains_derivative_lower_bound
    [Algebra.IsSeparable K (ResidueField 𝒪(v))]
    (D : Derivation K E E) (π : 𝒪(v))
    (hπ : v (π : E) = 1)
    (hmax : maximalIdeal 𝒪(v) = Ideal.span {π})
    (hbounded : ∃ N : ℤ, ∀ a : 𝒪(v), (N : WithTop ℤ) ≤ v (D a))
    (hne : ∃ a : 𝒪(v), D a ≠ 0) :
    ∃ q : ℤ, v (D π) = q ∧ ∀ a : 𝒪(v), (q : WithTop ℤ) ≤ v (D a) := by
  let P : ℤ → Prop := fun q => ∃ a : 𝒪(v), v (D a) = q
  have hPbounded : ∃ N : ℤ, ∀ q : ℤ, P q → N ≤ q := by
    obtain ⟨N, hN⟩ := hbounded
    refine ⟨N, ?_⟩
    rintro q ⟨a, ha⟩
    exact WithTop.coe_le_coe.mp (ha ▸ hN a)
  have hPne : ∃ q : ℤ, P q := by
    obtain ⟨a, ha⟩ := hne
    obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr ha)
    exact ⟨q, a, hq.symm⟩
  obtain ⟨q, ⟨a₀, ha₀⟩, hq⟩ := Int.exists_least_of_bdd hPbounded hPne
  have hbound : ∀ a : 𝒪(v), (q : WithTop ℤ) ≤ v (D a) := by
    intro a
    by_cases ha : D a = 0
    · simp [ha]
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr ha)
    rw [← hn]
    exact WithTop.coe_le_coe.mpr (hq n ⟨a, hn.symm⟩)
  let c : E := (π : E) ^ (-q)
  have hcval : v c = ((-q : ℤ) : WithTop ℤ) :=
    valuation_zpow_of_uniformizer v hπ (-q)
  have hc : ∀ a : 𝒪(v), 0 ≤ v (c * D a) := by
    intro a
    rw [v.map_mul, hcval]
    calc
      0 = ((-q : ℤ) : WithTop ℤ) + (q : WithTop ℤ) := by norm_cast; omega
      _ ≤ _ := add_le_add le_rfl (hbound a)
  let F := scaledIntegralDerivation v D c hc
  have hFval (a : 𝒪(v)) : v ((F a : 𝒪(v)) : E) = v c + v (D a) :=
    v.map_mul c (D a)
  have hFzero : v ((F a₀ : 𝒪(v)) : E) = 0 := by
    rw [hFval, hcval, ha₀]
    norm_cast
    omega
  have hFπ : F π ∉ maximalIdeal 𝒪(v) := by
    intro hmem
    have hall := (derivation_mem_maximalIdeal_iff F hmax).mpr hmem a₀
    have hpos : 0 < v ((F a₀ : 𝒪(v)) : E) :=
      (Valuation.mem_maximalIdeal_iff (v := v.toValuation)).mp hall
    simp [hFzero] at hpos
  have hFπzero : v ((F π : 𝒪(v)) : E) = 0 := by
    apply le_antisymm
    · exact le_of_not_gt (fun h => hFπ
        ((Valuation.mem_maximalIdeal_iff (v := v.toValuation)).mpr h))
    · exact (F π).property
  have hsum : ((-q : ℤ) : WithTop ℤ) + v (D π) = 0 := by
    simpa only [hFval, hcval] using hFπzero
  have hDπ : v (D π) ≠ ⊤ := by
    intro htop
    simp [htop] at hsum
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hDπ
  refine ⟨q, ?_, hbound⟩
  rw [← hn] at hsum ⊢
  norm_cast at hsum ⊢
  omega

omit [Algebra K 𝒪(v)] [IsScalarTower K 𝒪(v) E] in
/-- A bound on integral derivatives, attained at a normalized uniformizer,
gives the corresponding bound on every element of the valued field. -/
theorem derivative_valuation_lower_bound
    (D : Derivation K E E) (π : 𝒪(v)) (hπ : v (π : E) = 1) (q : ℤ)
    (hDπ : v (D π) = q)
    (hbound : ∀ a : 𝒪(v), (q : WithTop ℤ) ≤ v (D a)) (x : E) :
    v x + ((q - 1 : ℤ) : WithTop ℤ) ≤ v (D x) := by
  by_cases hx : x = 0
  · simp [hx]
  have hπne : (π : E) ≠ 0 := by
    intro hz
    simp [hz] at hπ
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hx)
  have haval : v (x * (π : E) ^ (-n)) = 0 := by
    rw [v.map_mul, ← hn, valuation_zpow_of_uniformizer v hπ]
    norm_cast
    omega
  let a : 𝒪(v) := ⟨x * (π : E) ^ (-n), haval.ge⟩
  have ha : v (a : E) = 0 := haval
  have hxform : x = (π : E) ^ n * (a : E) := by
    dsimp [a]
    rw [zpow_neg]
    field_simp
  have hfirst : ((n + q - 1 : ℤ) : WithTop ℤ) ≤
      v ((π : E) ^ n * D a) := by
    rw [v.map_mul, valuation_zpow_of_uniformizer v hπ]
    calc
      ((n + q - 1 : ℤ) : WithTop ℤ) ≤ (n : WithTop ℤ) + (q : WithTop ℤ) := by
        norm_cast
        omega
      _ ≤ _ := add_le_add le_rfl (hbound a)
  have hint : 0 ≤ v (n : E) := (n : 𝒪(v)).property
  have hsecond : ((n + q - 1 : ℤ) : WithTop ℤ) ≤
      v ((a : E) * ((n : E) * (π : E) ^ (n - 1) * D π)) := by
    rw [v.map_mul, ha, zero_add, v.map_mul, v.map_mul,
      valuation_zpow_of_uniformizer v hπ, hDπ]
    calc
      ((n + q - 1 : ℤ) : WithTop ℤ) =
          (0 : WithTop ℤ) + ((n - 1 : ℤ) : WithTop ℤ) + (q : WithTop ℤ) := by
        norm_cast
        omega
      _ ≤ _ := add_le_add (add_le_add hint le_rfl) le_rfl
  have hderiv : D x = (π : E) ^ n * D a +
      (a : E) * ((n : E) * (π : E) ^ (n - 1) * D π) := by
    conv_lhs => rw [hxform]
    rw [D.leibniz, D.leibniz_zpow]
    simp only [smul_eq_mul, zsmul_eq_mul]
    ring
  rw [hderiv, ← hn]
  have heq : (n : WithTop ℤ) + ((q - 1 : ℤ) : WithTop ℤ) =
      ((n + q - 1 : ℤ) : WithTop ℤ) := by norm_cast; omega
  rw [heq]
  exact v.map_le_add hfirst hsecond

/-- The local differential valuation estimate at infinity. The derivative of
the inverse coordinate is its negative square, and its positive valuation is
the ramification index. Boundedness and separability determine the exact loss
at a uniformizer, yielding growth by that index everywhere in the field. -/
theorem valuation_growth_of_inverse_square
    [Algebra.IsSeparable K (ResidueField 𝒪(v))] [CharZero K]
    (D : Derivation K E E) (π : 𝒪(v))
    (hπ : v (π : E) = 1) (hmax : maximalIdeal 𝒪(v) = Ideal.span {π})
    (hbounded : ∃ N : ℤ, ∀ a : 𝒪(v), (N : WithTop ℤ) ≤ v (D a))
    (t : 𝒪(v)) (e : ℤ) (he : 0 < e) (htval : v (t : E) = e)
    (ht : D t = -(t : E) ^ 2) (x : E) :
    v x + (e : WithTop ℤ) ≤ v (D x) := by
  let : CharZero (ResidueField 𝒪(v)) :=
    Algebra.charZero_of_charZero K (ResidueField 𝒪(v))
  have htne : (t : E) ≠ 0 := by intro hz; simp [hz] at htval
  have hπne : (π : E) ≠ 0 := by intro hz; simp [hz] at hπ
  have hDne : D t ≠ 0 := by rw [ht]; exact neg_ne_zero.mpr (pow_ne_zero 2 htne)
  obtain ⟨q, hDπ, hbound⟩ := uniformizer_attains_derivative_lower_bound v D π hπ hmax
    hbounded ⟨t, hDne⟩
  have haval : v ((t : E) * (π : E) ^ (-e)) = 0 := by
    rw [v.map_mul, htval, valuation_zpow_of_uniformizer v hπ]
    norm_cast
    omega
  let a : 𝒪(v) := ⟨(t : E) * (π : E) ^ (-e), haval.ge⟩
  have ha : v (a : E) = 0 := haval
  have htform : (t : E) = (π : E) ^ e * (a : E) := by
    dsimp [a]
    rw [zpow_neg]
    field_simp
  have hemax : (e : 𝒪(v)) ∉ maximalIdeal 𝒪(v) := by
    rw [← residue_eq_zero_iff, map_intCast]
    exact Int.cast_ne_zero.mpr (ne_of_gt he)
  have heval : v (e : E) = 0 := by
    apply le_antisymm
    · exact le_of_not_gt (fun h => hemax
        ((Valuation.mem_maximalIdeal_iff (v := v.toValuation)).mpr h))
    · exact (e : 𝒪(v)).property
  have hfirst : ((e + q : ℤ) : WithTop ℤ) ≤
      v ((π : E) ^ e * D a) := by
    rw [v.map_mul, valuation_zpow_of_uniformizer v hπ, WithTop.coe_add]
    exact add_le_add le_rfl (hbound a)
  have hsecond : v ((a : E) * ((e : E) * (π : E) ^ (e - 1) * D π)) =
      ((e + q - 1 : ℤ) : WithTop ℤ) := by
    rw [v.map_mul, ha, zero_add, v.map_mul, v.map_mul, heval, zero_add,
      valuation_zpow_of_uniformizer v hπ, hDπ]
    norm_cast
    omega
  have hderiv : D t = (π : E) ^ e * D a +
      (a : E) * ((e : E) * (π : E) ^ (e - 1) * D π) := by
    conv_lhs => rw [htform]
    rw [D.leibniz, D.leibniz_zpow]
    simp only [smul_eq_mul, zsmul_eq_mul]
    ring
  have hval : v (D t) = ((e + q - 1 : ℤ) : WithTop ℤ) := by
    rw [hderiv, v.map_add_eq_of_lt_right, hsecond]
    rw [hsecond]
    exact lt_of_lt_of_le (by norm_cast; omega) hfirst
  have hsquare : v (D t) = ((e + e : ℤ) : WithTop ℤ) := by
    rw [ht, v.map_neg, v.map_pow, htval]
    simp [two_nsmul]
  have hq : q - 1 = e := by
    have h := WithTop.coe_inj.mp (hval.symm.trans hsquare)
    omega
  simpa only [hq] using derivative_valuation_lower_bound v D π hπ q hDπ hbound x

/-- Every nonzero field element has strictly increasing valuation under the
derivation in the local infinity setting. -/
theorem valuation_strict_growth_of_inverse_square
    [Algebra.IsSeparable K (ResidueField 𝒪(v))] [CharZero K]
    (D : Derivation K E E) (π : 𝒪(v))
    (hπ : v (π : E) = 1) (hmax : maximalIdeal 𝒪(v) = Ideal.span {π})
    (hbounded : ∃ N : ℤ, ∀ a : 𝒪(v), (N : WithTop ℤ) ≤ v (D a))
    (t : 𝒪(v)) (e : ℤ) (he : 0 < e) (htval : v (t : E) = e)
    (ht : D t = -(t : E) ^ 2) {x : E} (hx : x ≠ 0) : v x < v (D x) := by
  have hgrowth := valuation_growth_of_inverse_square v D π hπ hmax hbounded t e he htval ht x
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hx)
  apply lt_of_lt_of_le ?_ hgrowth
  rw [← hn]
  norm_cast
  omega

end ValuationGrowth

section Boundedness

variable {R S E : Type*} [CommRing R] [CommRing S] [Field E] [Algebra K E]
variable [Algebra R S] [Algebra R E] [Algebra S E] [IsScalarTower R S E]
variable (v : AddValuation E (WithTop ℤ))

/-- Finite module generators bound all derivatives, provided the coefficients
and their derivatives are integral at the chosen valuation. No local
normalization is asserted to be finite over the base. -/
theorem exists_derivative_lower_bound_of_moduleFinite [Module.Finite R S]
    (D : Derivation K E E)
    (hS : ∀ s : S, 0 ≤ v (algebraMap S E s))
    (hR : ∀ r : R, 0 ≤ v (D (algebraMap R E r))) :
    ∃ m : ℤ, m ≤ 0 ∧ ∀ s : S, (m : WithTop ℤ) ≤ v (D (algebraMap S E s)) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := S)
  let b : WithTop ℤ := min 0 (s.inf fun a => v (D (algebraMap S E a)))
  have hb : b ≤ 0 := min_le_left _ _
  have hbfin : b ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hb (by exact WithTop.coe_lt_top 0))
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hbfin
  have hmzero : (m : WithTop ℤ) ≤ 0 := hm ▸ hb
  let Q : Submodule R S :=
    { carrier := {a | (m : WithTop ℤ) ≤ v (D (algebraMap S E a))}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        change (m : WithTop ℤ) ≤ v (D (algebraMap S E (a + b)))
        rw [map_add, map_add]
        exact v.map_le_add ha hb
      smul_mem' := by
        intro r a ha
        have hr : 0 ≤ v (algebraMap R E r) := by
          rw [IsScalarTower.algebraMap_apply R S E]
          exact hS _
        change (m : WithTop ℤ) ≤ v (D (algebraMap S E (r • a)))
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R S E]
        rw [D.leibniz]
        change (m : WithTop ℤ) ≤ v
          (algebraMap R E r * D (algebraMap S E a) +
            algebraMap S E a * D (algebraMap R E r))
        apply v.map_le_add
        · rw [v.map_mul]
          simpa only [zero_add] using add_le_add hr ha
        · rw [v.map_mul]
          exact hmzero.trans (add_nonneg (hS a) (hR r)) }
  have htop : (⊤ : Submodule R S) ≤ Q := by
    rw [← hs]
    apply Submodule.span_le.mpr
    intro a ha
    change (m : WithTop ℤ) ≤ v (D (algebraMap S E a))
    rw [hm]
    exact (min_le_right _ _).trans (Finset.inf_le ha)
  exact ⟨m, WithTop.coe_le_coe.mp hmzero, fun a => htop (by trivial)⟩

/-- A uniform derivative bound survives division by an integral element of
valuation zero, so it applies after localization at a prime of a normalization. -/
theorem derivative_lower_bound_on_unit_denominators
    (D : Derivation K E E) (hS : ∀ s : S, 0 ≤ v (algebraMap S E s)) (m : ℤ)
    (hbound : ∀ s : S, (m : WithTop ℤ) ≤ v (D (algebraMap S E s)))
    (s t : S) (ht : v (algebraMap S E t) = 0) :
    (m : WithTop ℤ) ≤ v (D (algebraMap S E s / algebraMap S E t)) := by
  rw [D.leibniz_div]
  change (m : WithTop ℤ) ≤ v ((algebraMap S E t)⁻¹ ^ 2 *
    (algebraMap S E t * D (algebraMap S E s) -
      algebraMap S E s * D (algebraMap S E t)))
  rw [v.map_mul, v.map_pow, v.map_inv, ht, neg_zero, nsmul_zero, zero_add]
  apply v.map_le_sub
  · simpa only [v.map_mul, ht, zero_add] using hbound s
  · rw [v.map_mul]
    simpa only [zero_add] using add_le_add (hS s) (hbound t)

/-- Derivatives are bounded below on a local normalization using finiteness
of the semilocal normalization and a denominator of valuation zero. -/
theorem exists_derivative_lower_bound_of_finite_localization [Module.Finite R S]
    (D : Derivation K E E)
    (hS : ∀ s : S, 0 ≤ v (algebraMap S E s))
    (hR : ∀ r : R, 0 ≤ v (D (algebraMap R E r)))
    (hfractions : ∀ a : v.toValuation.valuationSubring, ∃ s t : S,
      v (algebraMap S E t) = 0 ∧ (a : E) = algebraMap S E s / algebraMap S E t) :
    ∃ m : ℤ, ∀ a : v.toValuation.valuationSubring, (m : WithTop ℤ) ≤ v (D a) := by
  obtain ⟨m, _, hm⟩ := exists_derivative_lower_bound_of_moduleFinite v D hS hR
  refine ⟨m, ?_⟩
  intro a
  obtain ⟨s, t, ht, ha⟩ := hfractions a
  rw [ha]
  exact derivative_lower_bound_on_unit_denominators v D hS m hm s t ht

end Boundedness

section NormAtInfinity

variable {L F : Type*} [Field L] [Field F]
variable [DecidableEq (RatFunc L)]
variable [Algebra (RatFunc L) F] [FiniteDimensional (RatFunc L) F]
variable [Algebra (Polynomial L) F] [IsScalarTower (Polynomial L) (RatFunc L) F]

/-- An element integral over a polynomial ring vanishes if its norm has
positive additive order at infinity. -/
theorem eq_zero_of_integral_of_norm_inftyValuation_lt_one {z : F}
    (hz : IsIntegral (Polynomial L) z)
    (hsmall : RatFunc.inftyValuation L (Algebra.norm (RatFunc L) z) < 1) : z = 0 := by
  classical
  by_contra hne
  have hnorm : Algebra.norm (RatFunc L) z ≠ 0 := Algebra.norm_ne_zero_iff.mpr hne
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_norm (RatFunc L) hz)
  have hpne : p ≠ 0 := by intro h; apply hnorm; rw [← hp, h, map_zero]
  rw [← hp, RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial L hpne] at hsmall
  have hnonneg : 1 ≤ WithZero.exp (p.natDegree : ℤ) :=
    WithZero.one_le_exp_iff.mpr (Int.natCast_nonneg p.natDegree)
  exact (not_lt_of_ge hnonneg) hsmall

end NormAtInfinity

section RationalDifferentiation

variable {L : Type*} [Field L] [DecidableEq (RatFunc L)]

omit [DecidableEq (RatFunc L)] in
/-- A derivation that sends the rational coordinate to one restricts to the
ordinary formal derivative on polynomials. -/
theorem derivation_algebraMap_polynomial
    (D : Derivation L (RatFunc L) (RatFunc L)) (hX : D RatFunc.X = 1) (p : Polynomial L) :
    D (algebraMap (Polynomial L) (RatFunc L) p) =
      algebraMap (Polynomial L) (RatFunc L) p.derivative := by
  have hD : D.compAlgebraMap (Polynomial L) =
      (Algebra.linearMap (Polynomial L) (RatFunc L)).compDer Polynomial.derivative' := by
    apply Polynomial.derivation_ext
    change D (algebraMap (Polynomial L) (RatFunc L) Polynomial.X) =
      algebraMap (Polynomial L) (RatFunc L) (Polynomial.derivative Polynomial.X)
    simpa using hX
  exact Derivation.congr_fun hD p

/-- Formal differentiation cannot increase a polynomial's pole at infinity,
including when the derivative vanishes in positive characteristic. -/
theorem inftyValuation_polynomial_derivative_le (p : Polynomial L) :
    RatFunc.inftyValuation L (algebraMap (Polynomial L) (RatFunc L) p.derivative) ≤
      RatFunc.inftyValuation L (algebraMap (Polynomial L) (RatFunc L) p) := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hd : p.derivative = 0
  · simp only [hd, map_zero]
    exact bot_le
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial L hd,
    RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial L hp]
  apply WithZero.exp_le_exp.mpr
  exact_mod_cast (Polynomial.natDegree_derivative_le p).trans (Nat.sub_le _ _)

/-- Differentiation of rational functions cannot increase the valuation at
infinity in the multiplicative convention. -/
theorem inftyValuation_derivation_le
    (D : Derivation L (RatFunc L) (RatFunc L)) (hX : D RatFunc.X = 1) (r : RatFunc L) :
    RatFunc.inftyValuation L (D r) ≤ RatFunc.inftyValuation L r := by
  let w := RatFunc.inftyValuation L
  have hp (p : Polynomial L) : w (D (algebraMap (Polynomial L) (RatFunc L) p)) ≤
      w (algebraMap (Polynomial L) (RatFunc L) p) := by
    rw [derivation_algebraMap_polynomial D hX]
    exact inftyValuation_polynomial_derivative_le p
  induction r using RatFunc.induction_on with
  | f p q hq =>
    let a := algebraMap (Polynomial L) (RatFunc L) p
    let b := algebraMap (Polynomial L) (RatFunc L) q
    have hb : w b ≠ 0 := w.ne_zero_iff.mpr (by simpa [b] using hq)
    change w (D (a / b)) ≤ w (a / b)
    rw [D.leibniz_div]
    change w (b⁻¹ ^ 2 * (b * D a - a * D b)) ≤ w (a / b)
    rw [w.map_mul, w.map_pow, w.map_inv, w.map_div]
    have hsub : w (b * D a - a * D b) ≤ w b * w a := by
      apply w.map_sub_le
      · rw [w.map_mul]
        exact mul_le_mul le_rfl (hp p) zero_le zero_le
      · rw [w.map_mul, mul_comm (w b)]
        exact mul_le_mul le_rfl (hp q) zero_le zero_le
    calc
      (w b)⁻¹ ^ 2 * w (b * D a - a * D b) ≤ (w b)⁻¹ ^ 2 * (w b * w a) :=
        mul_le_mul le_rfl hsub zero_le zero_le
      _ = w a / w b := by
        rw [pow_two, div_eq_mul_inv]
        calc
          (w b)⁻¹ * (w b)⁻¹ * (w b * w a) = w a * (w b)⁻¹ * ((w b)⁻¹ * w b) := by
            ac_rfl
          _ = w a * (w b)⁻¹ := by rw [inv_mul_cancel₀ hb, mul_one]

/-- The infinity valuation ring is preserved by the coordinate derivation. -/
theorem inftyValuation_derivation_preserves_integerRing
    (D : Derivation L (RatFunc L) (RatFunc L)) (hX : D RatFunc.X = 1) {r : RatFunc L}
    (hr : r ∈ (RatFunc.inftyValuation L).valuationSubring) :
    D r ∈ (RatFunc.inftyValuation L).valuationSubring :=
  (inftyValuation_derivation_le D hX r).trans hr

end RationalDifferentiation

namespace CoefficientLocalization
variable (B C : Type*) [CommRing B] [CommRing C]
variable [Algebra B C] [Algebra (Polynomial B) C] [IsScalarTower B (Polynomial B) C]

/-- Localize the algebra only at nonzero coefficient denominators. -/
abbrev Ring := Localization (Algebra.algebraMapSubmonoid C (nonZeroDivisors B))

/-- The canonical coefficient fraction-ring map into the localized algebra. -/
noncomputable def fractionMap : FractionRing B →+* Ring B C :=
  IsLocalization.map (M := nonZeroDivisors B) (S := FractionRing B)
    (T := Algebra.algebraMapSubmonoid C (nonZeroDivisors B)) (Ring B C) (algebraMap B C) (Submonoid.le_comap_map _)

/-- Coefficient fractions act through the canonical localization map. -/
noncomputable instance fractionAlgebra : Algebra (FractionRing B) (Ring B C) :=
  (fractionMap B C).toAlgebra

/-- The original coefficient action factors through its fraction ring. -/
instance fractionTower : IsScalarTower B (FractionRing B) (Ring B C) :=
  IsScalarTower.of_algebraMap_eq fun b => by
    change algebraMap B (Ring B C) b = fractionMap B C (algebraMap B (FractionRing B) b)
    rw [IsScalarTower.algebraMap_apply B C (Ring B C)]
    exact (IsLocalization.map_eq (M := nonZeroDivisors B) (S := FractionRing B)
      (T := Algebra.algebraMapSubmonoid C (nonZeroDivisors B))
      (Q := Ring B C) (Submonoid.le_comap_map _) b).symm

/-- Polynomial coefficients are localized while the variable retains its image. -/
noncomputable instance polynomialAlgebra : Algebra (Polynomial (FractionRing B)) (Ring B C) :=
  (Polynomial.aeval (algebraMap C (Ring B C) (algebraMap (Polynomial B) C Polynomial.X))).toRingHom.toAlgebra

attribute [local instance] Polynomial.algebra Polynomial.isLocalization

/-- The localized polynomial action restricts to the fraction-field action. -/
instance polynomialFractionTower : IsScalarTower (FractionRing B) (Polynomial (FractionRing B)) (Ring B C) :=
  IsScalarTower.of_algebraMap_eq fun b => by
    change algebraMap (FractionRing B) (Ring B C) b =
      Polynomial.aeval _ (Polynomial.C b)
    simp

/-- The original polynomial action factors through coefficient localization. -/
instance polynomialBaseTower : IsScalarTower (Polynomial B) (Polynomial (FractionRing B)) (Ring B C) :=
  IsScalarTower.of_algebraMap_eq' (Polynomial.ringHom_ext (fun b => by
    change algebraMap C (Ring B C) (algebraMap (Polynomial B) C (Polynomial.C b)) =
      Polynomial.aeval _ (Polynomial.map (algebraMap B (FractionRing B)) (Polynomial.C b))
    rw [Polynomial.map_C, Polynomial.aeval_C]
    change algebraMap C (Ring B C) (algebraMap (Polynomial B) C
      (algebraMap B (Polynomial B) b)) =
        algebraMap (FractionRing B) (Ring B C) (algebraMap B (FractionRing B) b)
    rw [← IsScalarTower.algebraMap_apply B (Polynomial B) C,
      ← IsScalarTower.algebraMap_apply B C (Ring B C),
      ← IsScalarTower.algebraMap_apply B (FractionRing B) (Ring B C)])
    (by
      change algebraMap C (Ring B C) (algebraMap (Polynomial B) C Polynomial.X) =
        Polynomial.aeval _ (Polynomial.map (algebraMap B (FractionRing B)) Polynomial.X)
      simp))

omit [IsScalarTower B (Polynomial B) C] in
/-- The localized polynomial variable is the image of the original variable. -/
theorem algebraMap_X :
    algebraMap (Polynomial (FractionRing B)) (Ring B C) Polynomial.X =
      algebraMap C (Ring B C) (algebraMap (Polynomial B) C Polynomial.X) := by
  change Polynomial.aeval _ Polynomial.X = _
  simp

/-- Injectivity of the polynomial structure map makes every denominator regular. -/
theorem denominators_le_nonZeroDivisors [IsDomain C] (hinj : Function.Injective (algebraMap (Polynomial B) C)) :
    Algebra.algebraMapSubmonoid C (nonZeroDivisors B) ≤ nonZeroDivisors C := by
  apply map_le_nonZeroDivisors_of_injective (algebraMap B C) _ le_rfl
  rw [IsScalarTower.algebraMap_eq B (Polynomial B) C]
  exact hinj.comp Polynomial.C_injective

/-- Localizing nonzero coefficients of a domain produces a domain. -/
theorem isDomain [IsDomain C] (hinj : Function.Injective (algebraMap (Polynomial B) C)) : IsDomain (Ring B C) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (Ring B C) (denominators_le_nonZeroDivisors B C hinj)

/-- The algebra embeds in its coefficient localization. -/
theorem algebraMap_injective [IsDomain C] (hinj : Function.Injective (algebraMap (Polynomial B) C)) :
    Function.Injective (algebraMap C (Ring B C)) :=
  IsLocalization.injective (Ring B C) (denominators_le_nonZeroDivisors B C hinj)

/-- The coefficient localization is also localization along polynomial constants. -/
instance isLocalization_polynomialConstants :
    IsLocalization (Algebra.algebraMapSubmonoid C
      ((nonZeroDivisors B).map Polynomial.C)) (Ring B C) := by
  change IsLocalization (Algebra.algebraMapSubmonoid C
    (Algebra.algebraMapSubmonoid (Polynomial B) (nonZeroDivisors B))) (Ring B C)
  rw [Algebra.algebraMapSubmonoid_map_map]
  infer_instance

/-- Finiteness over the polynomial ring survives coefficient localization. -/
instance moduleFinite [Module.Finite (Polynomial B) C] :
    Module.Finite (Polynomial (FractionRing B)) (Ring B C) :=
  Module.Finite.of_isLocalization (Polynomial B) C ((nonZeroDivisors B).map Polynomial.C)

/-- The localized polynomial structure map remains injective. -/
theorem polynomial_algebraMap_injective (hinj : Function.Injective (algebraMap (Polynomial B) C)) :
    Function.Injective (algebraMap (Polynomial (FractionRing B)) (Ring B C)) := by
  let M : Submonoid (Polynomial B) := (nonZeroDivisors B).map Polynomial.C
  let : IsLocalization (M.map (algebraMap (Polynomial B) C)) (Ring B C) := by
    change IsLocalization (Algebra.algebraMapSubmonoid C M) (Ring B C)
    infer_instance
  have hmap : algebraMap (Polynomial (FractionRing B)) (Ring B C) =
      IsLocalization.map (M := M) (S := Polynomial (FractionRing B))
        (T := M.map (algebraMap (Polynomial B) C)) (Ring B C)
        (algebraMap (Polynomial B) C) (Submonoid.le_comap_map M) := by
    apply IsLocalization.ringHom_ext M
    rw [← IsScalarTower.algebraMap_eq (Polynomial B) (Polynomial (FractionRing B)) (Ring B C),
      IsLocalization.map_comp, ← IsScalarTower.algebraMap_eq (Polynomial B) C (Ring B C)]
  rw [hmap]
  exact IsLocalization.map_injective_of_injective M (Polynomial (FractionRing B)) (Ring B C) hinj

end CoefficientLocalization

end IntegrableSystems.Simplex.TetrahedronColDirVasconcelos
