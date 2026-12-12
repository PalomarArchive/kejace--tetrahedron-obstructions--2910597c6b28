module

public import IntegrableSystems.Simplex.CoordinatewiseGenericShapeA
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Basic.Complex.Basic

/-!
# Translation and shape A: from points of a Zariski-open set to rational identities

`CoordinatewiseGenericShapeA.lean` excludes a birational shape-A generator of the translation
map `S(x, y, z, t) = (x + 1, y + 1, z + 1, t + 1)` when the local equation holds as an identity
of rational functions. Here the hypothesis is stated at points.

Let `k` be an infinite field, and let the five entries be `Aᵢ / Bᵢ` with polynomials `Aᵢ`,
`Bᵢ ≠ 0` in one label; the fractions need not be reduced. `RealizesOnOpen A B` says: there is a
nonzero polynomial `D` in the four input coordinates such that the matrix equation holds at
every input `p = (x, y, z, t) ∈ k⁴` with `D ≠ 0` at which no denominator `Bᵢ` vanishes at any of
the eight labels `x, y, z, t, x + 1, y + 1, z + 1, t + 1` (`BlocksDefined`). The translation
map itself has no denominator, so there is no further guard.

* `realizesAt_of_realizesOnOpen`: the pointwise hypothesis implies the identity of rational
  functions; `localEquation_of_realizesAt`, `realizesOnOpen_iff_realizesAt`: conversely the
  identity gives the equation at every input where the eight blocks are defined.
* `exists_blocksDefined`, `RealizesOnOpen.exists_point`: for every nonzero `D` the set of
  inputs with `D ≠ 0` and all blocks defined is nonempty, so the hypothesis is never vacuous.
* `period_two_of_realizesOnOpen`, `adjoin_ne_top_of_realizesOnOpen_of_two_ne_zero`,
  `adjoin_ne_top_of_realizesOnOpen`, `eq_C_mul_of_realizesOnOpen`: the resulting obstructions.
* `realizesOnOpen_identity`, `realizesOnOpen_frobenius`: controls.
* `complex_translation`: the statements over `ℂ`.

The regular-value and identity-principle lemmas (`HasValue`, `Generically`) are the ones of
`SelectedDGenericShapeAPointwise.lean`, restated for an arbitrary set of coordinates.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.CoordinatewiseGenericShapeA

open IntegrableSystems.Simplex.TrackT
open LocalTetrahedron3x3
open MvPolynomial

section Values

variable {k : Type*} [Field k] {σ : Type*}

/-- A polynomial in the coordinates `σ`, as a rational function. -/
local notation "ι" => algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k))

theorem algebraMap_fractionRing_ne_zero {d : MvPolynomial σ k} (hd : d ≠ 0) :
    (ι d : FractionRing (MvPolynomial σ k)) ≠ 0 := fun h0 ↦
  hd (IsFractionRing.injective (MvPolynomial σ k) (FractionRing (MvPolynomial σ k))
    (h0.trans (map_zero _).symm))

/-- The rational function `ω` of the coordinates `σ` is regular at the point `p`, with value
`c`. -/
def HasValue (p : σ → k) (ω : FractionRing (MvPolynomial σ k)) (c : k) : Prop :=
  ∃ n d : MvPolynomial σ k, eval p d ≠ 0 ∧ ω * ι d = ι n ∧ c * eval p d = eval p n

namespace HasValue

variable {p : σ → k} {ω ω₁ ω₂ : FractionRing (MvPolynomial σ k)} {c c₁ c₂ : k}

theorem unique (h₁ : HasValue p ω c₁) (h₂ : HasValue p ω c₂) : c₁ = c₂ := by
  obtain ⟨n₁, d₁, hd₁, e₁, v₁⟩ := h₁
  obtain ⟨n₂, d₂, hd₂, e₂, v₂⟩ := h₂
  have hpoly : n₁ * d₂ = n₂ * d₁ := by
    apply IsFractionRing.injective (MvPolynomial σ k) (FractionRing (MvPolynomial σ k))
    rw [map_mul, map_mul, ← e₁, ← e₂]
    ring
  have hev := congrArg (eval p) hpoly
  rw [map_mul, map_mul, ← v₁, ← v₂] at hev
  have h3 : (c₁ - c₂) * (eval p d₁ * eval p d₂) = 0 := by linear_combination hev
  rcases mul_eq_zero.mp h3 with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h (mul_ne_zero hd₁ hd₂)

theorem of_polynomial (P : MvPolynomial σ k) : HasValue p (ι P) (eval p P) :=
  ⟨P, 1, by simp, by simp, by simp⟩

theorem coordinate (j : σ) : HasValue p (ι (X j)) (p j) := by
  simpa using of_polynomial (p := p) (X j)

theorem one : HasValue p (1 : FractionRing (MvPolynomial σ k)) 1 := by
  simpa using of_polynomial (p := p) (1 : MvPolynomial σ k)

theorem add (h₁ : HasValue p ω₁ c₁) (h₂ : HasValue p ω₂ c₂) :
    HasValue p (ω₁ + ω₂) (c₁ + c₂) := by
  obtain ⟨n₁, d₁, hd₁, e₁, v₁⟩ := h₁
  obtain ⟨n₂, d₂, hd₂, e₂, v₂⟩ := h₂
  refine ⟨n₁ * d₂ + n₂ * d₁, d₁ * d₂, by simp [hd₁, hd₂], ?_, ?_⟩
  · simp only [map_mul, map_add]
    rw [← e₁, ← e₂]
    ring
  · simp only [map_mul, map_add]
    rw [← v₁, ← v₂]
    ring

theorem mul (h₁ : HasValue p ω₁ c₁) (h₂ : HasValue p ω₂ c₂) :
    HasValue p (ω₁ * ω₂) (c₁ * c₂) := by
  obtain ⟨n₁, d₁, hd₁, e₁, v₁⟩ := h₁
  obtain ⟨n₂, d₂, hd₂, e₂, v₂⟩ := h₂
  refine ⟨n₁ * n₂, d₁ * d₂, by simp [hd₁, hd₂], ?_, ?_⟩
  · simp only [map_mul]
    rw [← e₁, ← e₂]
    ring
  · simp only [map_mul]
    rw [← v₁, ← v₂]
    ring

theorem div (h₁ : HasValue p ω₁ c₁) (h₂ : HasValue p ω₂ c₂) (hc : c₂ ≠ 0) :
    HasValue p (ω₁ / ω₂) (c₁ / c₂) := by
  obtain ⟨n₁, d₁, hd₁, e₁, v₁⟩ := h₁
  obtain ⟨n₂, d₂, hd₂, e₂, v₂⟩ := h₂
  have hn₂ : eval p n₂ ≠ 0 := by
    rw [← v₂]
    exact mul_ne_zero hc hd₂
  have hω₂ : ω₂ ≠ 0 := by
    rintro rfl
    rw [zero_mul] at e₂
    exact algebraMap_fractionRing_ne_zero (fun h0 ↦ hn₂ (by rw [h0, map_zero])) e₂.symm
  refine ⟨n₁ * d₂, d₁ * n₂, by simp [hd₁, hn₂], ?_, ?_⟩
  · simp only [map_mul]
    rw [← e₁, ← e₂]
    field_simp
  · simp only [map_mul]
    rw [← v₁, ← v₂]
    field_simp

end HasValue

/-- A property of the points of `k^σ` holds outside the zero set of a nonzero polynomial. -/
def Generically (P : (σ → k) → Prop) : Prop :=
  ∃ D : MvPolynomial σ k, D ≠ 0 ∧ ∀ p, eval p D ≠ 0 → P p

namespace Generically

variable {P Q : (σ → k) → Prop}

theorem mono (h : Generically P) (hPQ : ∀ p, P p → Q p) : Generically Q :=
  let ⟨D, hD, H⟩ := h
  ⟨D, hD, fun p hp ↦ hPQ p (H p hp)⟩

theorem and (h₁ : Generically P) (h₂ : Generically Q) : Generically fun p ↦ P p ∧ Q p := by
  obtain ⟨D₁, hD₁, H₁⟩ := h₁
  obtain ⟨D₂, hD₂, H₂⟩ := h₂
  refine ⟨D₁ * D₂, mul_ne_zero hD₁ hD₂, fun p hp ↦ ?_⟩
  rw [map_mul] at hp
  exact ⟨H₁ p (left_ne_zero_of_mul hp), H₂ p (right_ne_zero_of_mul hp)⟩

theorem forall_fintype {J : Type*} [Fintype J] {P : J → (σ → k) → Prop}
    (h : ∀ i, Generically (P i)) : Generically fun p ↦ ∀ i, P i p := by
  choose D hD H using h
  refine ⟨∏ i, D i, Finset.prod_ne_zero_iff.mpr fun i _ ↦ hD i, fun p hp i ↦ H i p ?_⟩
  rw [map_prod] at hp
  exact Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ i)

/-- Over an infinite field, a generic property holds at some point of every nonempty principal
open set: generic sets are Zariski dense, in particular nonempty. -/
theorem exists_point [Infinite k] (h : Generically P) {D : MvPolynomial σ k} (hD : D ≠ 0) :
    ∃ p, eval p D ≠ 0 ∧ P p := by
  obtain ⟨D', hD', H⟩ := h
  by_contra hcon
  push Not at hcon
  refine mul_ne_zero hD hD' (MvPolynomial.funext fun p ↦ ?_)
  rw [map_mul, map_zero]
  by_cases hp : eval p D = 0
  · rw [hp, zero_mul]
  · by_cases hp' : eval p D' = 0
    · rw [hp', mul_zero]
    · exact absurd (H p hp') (hcon p hp)

/-- The identity principle: a rational function with value zero at the points of a nonempty
principal open set is zero. -/
theorem eq_zero [Infinite k] {ω : FractionRing (MvPolynomial σ k)}
    (h : Generically fun p ↦ HasValue p ω 0) : ω = 0 := by
  obtain ⟨D, hD, H⟩ := h
  obtain ⟨n, d, hdm, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ k) ω
  have hd : (ι d : FractionRing (MvPolynomial σ k)) ≠ 0 :=
    algebraMap_fractionRing_ne_zero (nonZeroDivisors.ne_zero hdm)
  have hn : n * D = 0 := by
    apply MvPolynomial.funext
    intro p
    rw [map_mul, map_zero]
    by_cases hp : eval p D = 0
    · rw [hp, mul_zero]
    obtain ⟨n', d', hd', e', v'⟩ := H p hp
    have hpoly : n * d' = n' * d := by
      apply IsFractionRing.injective (MvPolynomial σ k) (FractionRing (MvPolynomial σ k))
      rw [map_mul, map_mul, ← e']
      field_simp
    have hev := congrArg (eval p) hpoly
    rw [map_mul, map_mul, ← v', zero_mul, zero_mul] at hev
    rcases mul_eq_zero.mp hev with h0 | h0
    · rw [h0, zero_mul]
    · exact absurd h0 hd'
  have hn0 : n = 0 := (mul_eq_zero.mp hn).resolve_right hD
  simp [hn0]

/-- Two rational functions with equal values at the points of a nonempty principal open set
are equal. -/
theorem eq [Infinite k] {ω₁ ω₂ : FractionRing (MvPolynomial σ k)}
    (h : Generically fun p ↦ ∃ c₁ c₂, HasValue p ω₁ c₁ ∧ HasValue p ω₂ c₂ ∧ c₁ = c₂) :
    ω₁ = ω₂ := by
  have hneg : ∀ {p : σ → k} {ω : FractionRing (MvPolynomial σ k)} {c : k}, HasValue p ω c →
      HasValue p (-ω) (-c) := by
    intro p ω c hω
    have h1 := (HasValue.of_polynomial (p := p) (-1)).mul hω
    simpa using h1
  refine sub_eq_zero.mp (eq_zero (h.mono ?_))
  rintro p ⟨c₁, c₂, h₁, h₂, rfl⟩
  have h3 := h₁.add (hneg h₂)
  rwa [add_neg_cancel, ← sub_eq_add_neg] at h3

/-- A nonzero rational function has a nonzero value at the points of a nonempty principal
open set. -/
theorem hasValue_ne_zero {ω : FractionRing (MvPolynomial σ k)} (hω : ω ≠ 0) :
    Generically fun p ↦ ∃ c, HasValue p ω c ∧ c ≠ 0 := by
  obtain ⟨n, d, hdm, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ k) ω
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hdm
  have hd : (ι d : FractionRing (MvPolynomial σ k)) ≠ 0 := algebraMap_fractionRing_ne_zero hd0
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hω
  refine ⟨n * d, mul_ne_zero hn0 hd0, fun p hp ↦ ?_⟩
  rw [map_mul] at hp
  have hnp := left_ne_zero_of_mul hp
  have hdp := right_ne_zero_of_mul hp
  refine ⟨eval p n / eval p d, ⟨n, d, hdp, ?_, ?_⟩, div_ne_zero hnp hdp⟩
  · field_simp
  · field_simp

end Generically

/-- Substituting a regular function into a polynomial of one variable gives a regular
function, whose value is the polynomial evaluated at the value. -/
theorem hasValue_aeval {p : σ → k} {g : FractionRing (MvPolynomial σ k)} {γ : k}
    (hg : HasValue p g γ) (P : Polynomial k) :
    HasValue p (Polynomial.aeval g P) (P.eval γ) := by
  induction P using Polynomial.induction_on with
  | C a =>
    have h := HasValue.of_polynomial (p := p) (C a)
    rw [eval_C] at h
    rw [Polynomial.aeval_C, Polynomial.eval_C,
      IsScalarTower.algebraMap_apply k (MvPolynomial σ k)]
    exact h
  | add P Q hP hQ =>
    rw [map_add, Polynomial.eval_add]
    exact hP.add hQ
  | monomial n a hP =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.eval_mul, Polynomial.aeval_X,
      Polynomial.eval_X]
    exact hP.mul hg

/-- Membership of a sum of products of entries in the regular functions with given values. -/
local macro "value_tac" : tactic =>
  `(tactic| repeat' first
    | apply HasValue.add
    | apply HasValue.mul
    | apply_assumption)

/-- The fourteen shape-A equations between rational functions follow from the same equations
between their values at the points of a nonempty principal open set. -/
theorem corrA_of_generically [Infinite k]
    {x y z t u v w r : Fin 5 → FractionRing (MvPolynomial σ k)}
    {x' y' z' t' u' v' w' r' : (σ → k) → Fin 5 → k}
    (h : Generically fun p ↦
      (∀ i, HasValue p (x i) (x' p i)) ∧ (∀ i, HasValue p (y i) (y' p i)) ∧
      (∀ i, HasValue p (z i) (z' p i)) ∧ (∀ i, HasValue p (t i) (t' p i)) ∧
      (∀ i, HasValue p (u i) (u' p i)) ∧ (∀ i, HasValue p (v i) (v' p i)) ∧
      (∀ i, HasValue p (w i) (w' p i)) ∧ (∀ i, HasValue p (r i) (r' p i)) ∧
      CorrA (x' p) (y' p) (z' p) (t' p) (u' p) (v' p) (w' p) (r' p)) :
    CorrA x y z t u v w r := by
  unfold CorrA
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine Generically.eq (h.mono ?_) <;>
    rintro p ⟨hx, hy, hz, ht, hu, hv, hw, hr,
      P1, P2, P3, P4, P5, P6, P7, P8, P9, P10, P11, P12, P13, P14⟩
  · exact ⟨_, _, by value_tac, by value_tac, P1⟩
  · exact ⟨_, _, by value_tac, by value_tac, P2⟩
  · exact ⟨_, _, by value_tac, by value_tac, P3⟩
  · exact ⟨_, _, by value_tac, by value_tac, P4⟩
  · exact ⟨_, _, by value_tac, by value_tac, P5⟩
  · exact ⟨_, _, by value_tac, by value_tac, P6⟩
  · exact ⟨_, _, by value_tac, by value_tac, P7⟩
  · exact ⟨_, _, by value_tac, by value_tac, P8⟩
  · exact ⟨_, _, by value_tac, by value_tac, P9⟩
  · exact ⟨_, _, by value_tac, by value_tac, P10⟩
  · exact ⟨_, _, by value_tac, by value_tac, P11⟩
  · exact ⟨_, _, by value_tac, by value_tac, P12⟩
  · exact ⟨_, _, by value_tac, by value_tac, P13⟩
  · exact ⟨_, _, by value_tac, by value_tac, P14⟩

/-- Conversely, the fourteen equations between rational functions give the same equations
between their values at every point where all the entries are regular. -/
theorem corrA_of_hasValue {p : σ → k}
    {x y z t u v w r : Fin 5 → FractionRing (MvPolynomial σ k)}
    {x' y' z' t' u' v' w' r' : Fin 5 → k}
    (hx : ∀ i, HasValue p (x i) (x' i)) (hy : ∀ i, HasValue p (y i) (y' i))
    (hz : ∀ i, HasValue p (z i) (z' i)) (ht : ∀ i, HasValue p (t i) (t' i))
    (hu : ∀ i, HasValue p (u i) (u' i)) (hv : ∀ i, HasValue p (v i) (v' i))
    (hw : ∀ i, HasValue p (w i) (w' i)) (hr : ∀ i, HasValue p (r i) (r' i))
    (h : CorrA x y z t u v w r) : CorrA x' y' z' t' u' v' w' r' := by
  unfold CorrA at h ⊢
  obtain ⟨E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13, E14⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact HasValue.unique (by value_tac) (by rw [E1]; value_tac)
  · exact HasValue.unique (by value_tac) (by rw [E2]; value_tac)
  · exact HasValue.unique (by value_tac) (by rw [E3]; value_tac)
  · exact HasValue.unique (by value_tac) (by rw [E4]; value_tac)
  · exact HasValue.unique (by value_tac) (by rw [E5]; value_tac)
  · exact HasValue.unique (by value_tac) (by rw [E6]; value_tac)
  · exact HasValue.unique (by value_tac) (by rw [E7]; value_tac)
  · exact HasValue.unique (by value_tac) (by rw [E8]; value_tac)
  · exact HasValue.unique (by value_tac) (by rw [E9]; value_tac)
  · exact HasValue.unique (by value_tac) (by rw [E10]; value_tac)
  · exact HasValue.unique (by value_tac) (by rw [E11]; value_tac)
  · exact HasValue.unique (by value_tac) (by rw [E12]; value_tac)
  · exact HasValue.unique (by value_tac) (by rw [E13]; value_tac)
  · exact HasValue.unique (by value_tac) (by rw [E14]; value_tac)

end Values

section Pointwise

variable {k : Type*} [Field k]

/-- The rational family with numerators `A` and denominators `B`. -/
noncomputable def ratFamily (A B : Fin 5 → Polynomial k) : Fin 5 → RatFunc k :=
  fun i ↦ algebraMap (Polynomial k) (RatFunc k) (A i) /
    algebraMap (Polynomial k) (RatFunc k) (B i)

/-- Every family of five rational functions is given by numerators and nonzero
denominators. -/
theorem exists_ratFamily (f : Fin 5 → RatFunc k) :
    ∃ A B : Fin 5 → Polynomial k, (∀ i, B i ≠ 0) ∧ f = ratFamily A B := by
  have h := fun i ↦ IsFractionRing.div_surjective (A := Polynomial k) (f i)
  choose A B hB hf using h
  exact ⟨A, B, fun i ↦ nonZeroDivisors.ne_zero (hB i), funext fun i ↦ (hf i).symm⟩

/-- The five entries `Aᵢ / Bᵢ` at a label in `k`. -/
def entries (A B : Fin 5 → Polynomial k) (g : k) : Fin 5 → k :=
  fun i ↦ (A i).eval g / (B i).eval g

/-- The shape-A generator with entries `Aᵢ / Bᵢ`, at a label in `k`. -/
def pointGenerator (A B : Fin 5 → Polynomial k) (g : k) : Matrix (Fin 3) (Fin 3) k :=
  shapeA (entries A B g)

theorem localEquation_pointGenerator_iff (A B : Fin 5 → Polynomial k) (x y z t u v w r : k) :
    LocalEquation (pointGenerator A B) x y z t u v w r ↔
      CorrA (entries A B x) (entries A B y) (entries A B z) (entries A B t)
        (entries A B u) (entries A B v) (entries A B w) (entries A B r) :=
  localEquation_shapeA_iff _ _ _ _ _ _ _ _

/-- No denominator vanishes at any of the eight labels `x, y, z, t, x + 1, y + 1, z + 1, t + 1`
of the input `p = (x, y, z, t)`: all eight blocks are defined. -/
def BlocksDefined (B : Fin 5 → Polynomial k) (p : Fin 4 → k) : Prop :=
  ∀ i j, (B i).eval (p j) ≠ 0 ∧ (B i).eval (p j + 1) ≠ 0

/-- The local equation holds at the points of a nonempty principal open subset of `k⁴` at which
all eight blocks are defined. The translation map itself has no denominator. -/
def RealizesOnOpen (A B : Fin 5 → Polynomial k) : Prop :=
  ∃ D : MvPolynomial (Fin 4) k, D ≠ 0 ∧ ∀ p : Fin 4 → k, eval p D ≠ 0 → BlocksDefined B p →
    LocalEquation (pointGenerator A B) (p 0) (p 1) (p 2) (p 3)
      (p 0 + 1) (p 1 + 1) (p 2 + 1) (p 3 + 1)

/-- At a point where a transcendental label is regular and no denominator vanishes at its
value, the substituted entries are regular and have the pointwise values. -/
theorem hasValue_subst_ratFamily {g : InputField k} (hg : Transcendental k g)
    {p : Fin 4 → k} {γ : k} (hγ : HasValue p g γ) (A B : Fin 5 → Polynomial k)
    (hBne : ∀ i, (B i).eval γ ≠ 0) (i : Fin 5) :
    HasValue p (subst g hg (ratFamily A B i)) (entries A B γ i) := by
  rw [ratFamily, map_div₀, subst_algebraMap, subst_algebraMap]
  exact (hasValue_aeval hγ (A i)).div (hasValue_aeval hγ (B i)) (hBne i)

/-- At the points of a nonempty principal open set, the denominators do not vanish at the value
of a transcendental label, and the substituted entries have the pointwise values. -/
theorem generically_label {g : InputField k} (hg : Transcendental k g)
    {γ : (Fin 4 → k) → k} (hγ : ∀ p, HasValue p g (γ p)) (A B : Fin 5 → Polynomial k)
    (hB : ∀ i, B i ≠ 0) :
    Generically fun p ↦ (∀ i, (B i).eval (γ p) ≠ 0) ∧
      ∀ i, HasValue p (subst g hg (ratFamily A B i)) (entries A B (γ p) i) := by
  have hne : ∀ i, Generically fun p ↦ ∃ c, HasValue p (Polynomial.aeval g (B i)) c ∧ c ≠ 0 :=
    fun i ↦ Generically.hasValue_ne_zero fun h0 ↦
      hB i (transcendental_iff_injective.mp hg (h0.trans (map_zero _).symm))
  refine (Generically.forall_fintype hne).mono ?_
  intro p hBp
  have hBne : ∀ i, (B i).eval (γ p) ≠ 0 := by
    intro i
    obtain ⟨c, hc, hc0⟩ := hBp i
    rw [(hasValue_aeval (hγ p) (B i)).unique hc]
    exact hc0
  exact ⟨hBne, hasValue_subst_ratFamily hg (hγ p) A B hBne⟩

/-- The values of the eight labels of the tautological input at a point. -/
theorem hasValue_coord (p : Fin 4 → k) (j : Fin 4) :
    HasValue p (coord k j) (p j) ∧ HasValue p (coord k j + 1) (p j + 1) :=
  ⟨HasValue.coordinate j, (HasValue.coordinate j).add HasValue.one⟩

/-- **From points to rational functions.** Over an infinite field, if the local equation holds
at the points of a nonempty principal open subset of `k⁴` where it is defined, then it holds as
an identity of rational functions of the four input coordinates. -/
theorem realizesAt_of_realizesOnOpen [Infinite k] (A B : Fin 5 → Polynomial k)
    (hB : ∀ i, B i ≠ 0) (h : RealizesOnOpen A B) : RealizesAt (ratFamily A B) (coord k) := by
  have hξ := algebraicIndependent_coord k
  obtain ⟨D, hD, H⟩ := h
  have L := fun j ↦ generically_label (k := k) (hξ.transcendental j) (γ := fun p ↦ p j)
    (fun p ↦ (hasValue_coord p j).1) A B hB
  have L1 := fun j ↦ generically_label (k := k) (transcendental_add_one (hξ.transcendental j))
    (γ := fun p ↦ p j + 1) (fun p ↦ (hasValue_coord p j).2) A B hB
  have hD' : Generically fun p : Fin 4 → k ↦ eval p D ≠ 0 := ⟨D, hD, fun _ hp ↦ hp⟩
  rw [realizesAt_iff_subst hξ]
  refine corrA_of_generically
    (x' := fun p ↦ entries A B (p 0)) (y' := fun p ↦ entries A B (p 1))
    (z' := fun p ↦ entries A B (p 2)) (t' := fun p ↦ entries A B (p 3))
    (u' := fun p ↦ entries A B (p 0 + 1)) (v' := fun p ↦ entries A B (p 1 + 1))
    (w' := fun p ↦ entries A B (p 2 + 1)) (r' := fun p ↦ entries A B (p 3 + 1))
    (((hD'.and (Generically.forall_fintype L)).and (Generically.forall_fintype L1)).mono ?_)
  rintro p ⟨⟨hDp, hL⟩, hL1⟩
  exact ⟨(hL 0).2, (hL 1).2, (hL 2).2, (hL 3).2, (hL1 0).2, (hL1 1).2, (hL1 2).2, (hL1 3).2,
    (localEquation_pointGenerator_iff A B _ _ _ _ _ _ _ _).mp
      (H p hDp fun i j ↦ ⟨(hL j).1 i, (hL1 j).1 i⟩)⟩

/-- **From rational functions to points.** Conversely, over any field, if the local equation
holds as an identity of rational functions, it holds at every input at which all eight blocks
are defined. -/
theorem localEquation_of_realizesAt (A B : Fin 5 → Polynomial k)
    (h : RealizesAt (ratFamily A B) (coord k)) (p : Fin 4 → k) (hp : BlocksDefined B p) :
    LocalEquation (pointGenerator A B) (p 0) (p 1) (p 2) (p 3)
      (p 0 + 1) (p 1 + 1) (p 2 + 1) (p 3 + 1) := by
  have hξ := algebraicIndependent_coord k
  have L := fun j ↦ hasValue_subst_ratFamily (k := k) (hξ.transcendental j) (hasValue_coord p j).1 A B
    fun i ↦ (hp i j).1
  have L1 := fun j ↦ hasValue_subst_ratFamily (k := k) (transcendental_add_one (hξ.transcendental j))
    (hasValue_coord p j).2 A B fun i ↦ (hp i j).2
  rw [localEquation_pointGenerator_iff]
  exact corrA_of_hasValue (L 0) (L 1) (L 2) (L 3) (L1 0) (L1 1) (L1 2) (L1 3)
    ((realizesAt_iff_subst hξ _).mp h)

/-- Over an infinite field, the pointwise hypothesis is equivalent to the identity of rational
functions. -/
theorem realizesOnOpen_iff_realizesAt [Infinite k] (A B : Fin 5 → Polynomial k)
    (hB : ∀ i, B i ≠ 0) : RealizesOnOpen A B ↔ RealizesAt (ratFamily A B) (coord k) :=
  ⟨realizesAt_of_realizesOnOpen A B hB, fun h ↦
    ⟨1, one_ne_zero, fun p _ hp ↦ localEquation_of_realizesAt A B h p hp⟩⟩

/-- All eight blocks are defined at the points of a nonempty principal open subset of `k⁴`. -/
theorem generically_blocksDefined (B : Fin 5 → Polynomial k) (hB : ∀ i, B i ≠ 0) :
    Generically fun p : Fin 4 → k ↦ BlocksDefined B p := by
  have hξ := algebraicIndependent_coord k
  have L := fun j ↦ generically_label (k := k) (hξ.transcendental j) (γ := fun p ↦ p j)
    (fun p ↦ (hasValue_coord p j).1) B B hB
  have L1 := fun j ↦ generically_label (k := k) (transcendental_add_one (hξ.transcendental j))
    (γ := fun p ↦ p j + 1) (fun p ↦ (hasValue_coord p j).2) B B hB
  refine ((Generically.forall_fintype L).and (Generically.forall_fintype L1)).mono ?_
  rintro p ⟨hL, hL1⟩ i j
  exact ⟨(hL j).1 i, (hL1 j).1 i⟩

/-- **The common domain is nonempty.** Over an infinite field, for every nonzero polynomial `D`
and all nonzero denominators there is an input with `D ≠ 0` at which all eight blocks are
defined. So the hypothesis `RealizesOnOpen` is never vacuous: its domain is Zariski dense. -/
theorem exists_blocksDefined [Infinite k] (B : Fin 5 → Polynomial k) (hB : ∀ i, B i ≠ 0)
    {D : MvPolynomial (Fin 4) k} (hD : D ≠ 0) :
    ∃ p : Fin 4 → k, eval p D ≠ 0 ∧ BlocksDefined B p :=
  (generically_blocksDefined B hB).exists_point hD

/-- A family satisfying the pointwise hypothesis satisfies the local equation, with all eight
blocks defined, at an actual input. -/
theorem RealizesOnOpen.exists_point [Infinite k] {A B : Fin 5 → Polynomial k}
    (hB : ∀ i, B i ≠ 0) (h : RealizesOnOpen A B) :
    ∃ p : Fin 4 → k, BlocksDefined B p ∧
      LocalEquation (pointGenerator A B) (p 0) (p 1) (p 2) (p 3)
        (p 0 + 1) (p 1 + 1) (p 2 + 1) (p 3 + 1) := by
  obtain ⟨D, hD, H⟩ := h
  obtain ⟨p, hp, hdef⟩ := exists_blocksDefined B hB hD
  exact ⟨p, hdef, H p hp hdef⟩

/-- **Pointwise period two.** Over an infinite field, the entries of a shape-A family of
rational functions satisfying the translation local equation on a nonempty Zariski-open set of
inputs are invariant under `T ↦ T + 2`. -/
theorem period_two_of_realizesOnOpen [Infinite k] (A B : Fin 5 → Polynomial k)
    (hB : ∀ i, B i ≠ 0) (h : RealizesOnOpen A B) (i : Fin 5) :
    shift 2 (ratFamily A B i) = ratFamily A B i :=
  period_two_of_realizesAt (algebraicIndependent_coord k) (realizesAt_of_realizesOnOpen A B hB h) i

/-- **Pointwise obstruction, by the automorphism `T ↦ T + 2`.** Over an infinite field in which
`2 ≠ 0`, such a family is not birational onto its image: its entries do not generate `k(T)`. -/
theorem adjoin_ne_top_of_realizesOnOpen_of_two_ne_zero [Infinite k] (h2 : (2 : k) ≠ 0)
    (A B : Fin 5 → Polynomial k) (hB : ∀ i, B i ≠ 0) (h : RealizesOnOpen A B) :
    IntermediateField.adjoin k (Set.range (ratFamily A B)) ≠ ⊤ :=
  adjoin_ne_top_of_two_ne_zero h2 (algebraicIndependent_coord k)
    (realizesAt_of_realizesOnOpen A B hB h)

/-- **Pointwise obstruction, over every infinite field.** -/
theorem adjoin_ne_top_of_realizesOnOpen [Infinite k] (A B : Fin 5 → Polynomial k)
    (hB : ∀ i, B i ≠ 0) (h : RealizesOnOpen A B) :
    IntermediateField.adjoin k (Set.range (ratFamily A B)) ≠ ⊤ :=
  adjoin_ne_top_of_realizesAt (algebraicIndependent_coord k)
    (realizesAt_of_realizesOnOpen A B hB h)

/-- **Pointwise constancy in characteristic zero.** Over a field of characteristic zero, every
entry of such a family is constant: `Aᵢ = aᵢ Bᵢ` with `aᵢ ∈ k`. -/
theorem eq_C_mul_of_realizesOnOpen [CharZero k] (A B : Fin 5 → Polynomial k)
    (hB : ∀ i, B i ≠ 0) (h : RealizesOnOpen A B) (i : Fin 5) :
    ∃ a : k, A i = Polynomial.C a * B i := by
  obtain ⟨a, ha⟩ := eq_C_of_realizesAt (algebraicIndependent_coord k)
    (realizesAt_of_realizesOnOpen A B hB h) i
  refine ⟨a, RatFunc.algebraMap_injective k ?_⟩
  have hBι : algebraMap (Polynomial k) (RatFunc k) (B i) ≠ 0 := fun h0 ↦
    hB i (RatFunc.algebraMap_injective k (h0.trans (map_zero _).symm))
  rw [map_mul, RatFunc.algebraMap_C, ← ha, ratFamily, div_mul_cancel₀ _ hBι]

/-- **Local-existence control.** The identity-matrix family `(1, 0, 0, 1, 1)` satisfies the
local equation at every input, so the pointwise hypothesis is satisfiable. -/
theorem realizesOnOpen_identity :
    RealizesOnOpen (k := k) ![1, 0, 0, 1, 1] ![1, 1, 1, 1, 1] := by
  refine ⟨1, one_ne_zero, fun p _ _ ↦ ?_⟩
  rw [localEquation_pointGenerator_iff]
  simp [CorrA, entries]

/-- **Positive-characteristic control.** In characteristic `p` the polynomial family
`(T ^ p - T, 0, 0, 0, 0)` satisfies the local equation at every input, and its first entry is
not a constant multiple of its denominator `1`. So `eq_C_mul_of_realizesOnOpen` fails in
characteristic `p`. -/
theorem realizesOnOpen_frobenius (p : ℕ) [Fact p.Prime] [CharP k p] :
    RealizesOnOpen (k := k) ![Polynomial.X ^ p - Polynomial.X, 0, 0, 0, 0] ![1, 1, 1, 1, 1] := by
  refine ⟨1, one_ne_zero, fun q _ _ ↦ ?_⟩
  rw [localEquation_pointGenerator_iff]
  simp [CorrA, entries, add_pow_char]

end Pointwise

section Complex

/-- **The answer over `ℂ`.** For the translation map on `ℂ`: a shape-A family of rational
functions satisfying the local equation on a nonempty Zariski-open set of inputs satisfies it
as an identity of rational functions; no family satisfying that identity is birational; and
every such family is constant. -/
theorem complex_translation :
    (∀ A B : Fin 5 → Polynomial ℂ, (∀ i, B i ≠ 0) → RealizesOnOpen A B →
      RealizesAt (ratFamily A B) (coord ℂ)) ∧
    (¬ ∃ f : Fin 5 → RatFunc ℂ,
      RealizesAt f (coord ℂ) ∧ IntermediateField.adjoin ℂ (Set.range f) = ⊤) ∧
    ∀ f : Fin 5 → RatFunc ℂ, RealizesAt f (coord ℂ) → ∀ i, ∃ a : ℂ, f i = RatFunc.C a :=
  ⟨fun A B hB h ↦ realizesAt_of_realizesOnOpen A B hB h,
    not_exists_birational_shapeA_of_two_ne_zero ℂ two_ne_zero,
    fun _ h ↦ forall_eq_C_of_realizesAt_coord ℂ h⟩

end Complex

end IntegrableSystems.Simplex.CoordinatewiseGenericShapeA
