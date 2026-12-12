module

public import IntegrableSystems.Simplex.SelectedDGenericShapeA
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Selected D and shape A: from points of a Zariski-open set to rational identities

`SelectedDGenericShapeA.lean` excludes a birational shape-A generator when the local equation
holds as an identity of rational functions. Here the hypothesis is stated at points.

Let `k` be an infinite field, and let the five entries be `Aᵢ / Bᵢ` with polynomials `Aᵢ`,
`Bᵢ ≠ 0` in the three label coordinates. `RealizesOnOpen A B` says: there is a nonzero
polynomial `D` in the twelve input coordinates such that the matrix equation holds at every
input `(x, y, z, t) ∈ k¹²` with `D ≠ 0` which lies in the original chart `y₂ y₃ z₃ ≠ 0` and at
which no denominator `Bᵢ` vanishes at any of the eight labels. Every nonempty Zariski-open
subset of `k¹²` contains such a set `D ≠ 0`, and the fractions need not be reduced.

`realizesAt_of_realizesOnOpen` deduces the identity of rational functions, and
`adjoin_ne_top_of_realizesOnOpen`, `trdeg_le_two_of_realizesOnOpen` are the resulting
obstructions. `exists_ratFamily` records that every rational family has this form.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.SelectedDGenericShapeA

open IntegrableSystems.Simplex.TrackT
open LocalTetrahedron3x3
open MvPolynomial

section Values

variable {k : Type*} [Field k]

/-- A polynomial in the twelve input coordinates, as a rational function. -/
local notation "ι" => algebraMap (MvPolynomial (Fin 4 × Fin 3) k) (InputField k)

theorem algebraMap_inputField_ne_zero {d : MvPolynomial (Fin 4 × Fin 3) k} (hd : d ≠ 0) :
    (ι d : InputField k) ≠ 0 := fun h0 ↦
  hd (IsFractionRing.injective (MvPolynomial (Fin 4 × Fin 3) k) (InputField k)
    (h0.trans (map_zero _).symm))

/-- The rational function `ω` of the twelve input coordinates is regular at the point `p`,
with value `c`. -/
def HasValue (p : Fin 4 × Fin 3 → k) (ω : InputField k) (c : k) : Prop :=
  ∃ n d : MvPolynomial (Fin 4 × Fin 3) k, eval p d ≠ 0 ∧ ω * ι d = ι n ∧
    c * eval p d = eval p n

namespace HasValue

variable {p : Fin 4 × Fin 3 → k} {ω ω₁ ω₂ : InputField k} {c c₁ c₂ : k}

theorem unique (h₁ : HasValue p ω c₁) (h₂ : HasValue p ω c₂) : c₁ = c₂ := by
  obtain ⟨n₁, d₁, hd₁, e₁, v₁⟩ := h₁
  obtain ⟨n₂, d₂, hd₂, e₂, v₂⟩ := h₂
  have hpoly : n₁ * d₂ = n₂ * d₁ := by
    apply IsFractionRing.injective (MvPolynomial (Fin 4 × Fin 3) k) (InputField k)
    rw [map_mul, map_mul, ← e₁, ← e₂]
    ring
  have hev := congrArg (eval p) hpoly
  rw [map_mul, map_mul, ← v₁, ← v₂] at hev
  have h3 : (c₁ - c₂) * (eval p d₁ * eval p d₂) = 0 := by linear_combination hev
  rcases mul_eq_zero.mp h3 with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h (mul_ne_zero hd₁ hd₂)

theorem of_polynomial (P : MvPolynomial (Fin 4 × Fin 3) k) :
    HasValue p (ι P) (eval p P) :=
  ⟨P, 1, by simp, by simp, by simp⟩

theorem coordinate (j : Fin 4 × Fin 3) : HasValue p (ι (X j)) (p j) := by
  simpa using of_polynomial (p := p) (X j)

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
    exact algebraMap_inputField_ne_zero (fun h0 ↦ hn₂ (by rw [h0, map_zero])) e₂.symm
  refine ⟨n₁ * d₂, d₁ * n₂, by simp [hd₁, hn₂], ?_, ?_⟩
  · simp only [map_mul]
    rw [← e₁, ← e₂]
    field_simp
  · simp only [map_mul]
    rw [← v₁, ← v₂]
    field_simp

end HasValue

/-- A property of the points of `k¹²` holds outside the zero set of a nonzero polynomial. -/
def Generically (P : (Fin 4 × Fin 3 → k) → Prop) : Prop :=
  ∃ D : MvPolynomial (Fin 4 × Fin 3) k, D ≠ 0 ∧ ∀ p, eval p D ≠ 0 → P p

namespace Generically

variable {P Q : (Fin 4 × Fin 3 → k) → Prop}

theorem mono (h : Generically P) (hPQ : ∀ p, P p → Q p) : Generically Q :=
  let ⟨D, hD, H⟩ := h
  ⟨D, hD, fun p hp ↦ hPQ p (H p hp)⟩

theorem and (h₁ : Generically P) (h₂ : Generically Q) : Generically fun p ↦ P p ∧ Q p := by
  obtain ⟨D₁, hD₁, H₁⟩ := h₁
  obtain ⟨D₂, hD₂, H₂⟩ := h₂
  refine ⟨D₁ * D₂, mul_ne_zero hD₁ hD₂, fun p hp ↦ ?_⟩
  rw [map_mul] at hp
  exact ⟨H₁ p (left_ne_zero_of_mul hp), H₂ p (right_ne_zero_of_mul hp)⟩

theorem forall_fintype {J : Type*} [Fintype J] {P : J → (Fin 4 × Fin 3 → k) → Prop}
    (h : ∀ i, Generically (P i)) : Generically fun p ↦ ∀ i, P i p := by
  choose D hD H using h
  refine ⟨∏ i, D i, Finset.prod_ne_zero_iff.mpr fun i _ ↦ hD i, fun p hp i ↦ H i p ?_⟩
  rw [map_prod] at hp
  exact Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ i)

/-- The identity principle: a rational function with value zero at the points of a nonempty
principal open set is zero. -/
theorem eq_zero [Infinite k] {ω : InputField k} (h : Generically fun p ↦ HasValue p ω 0) :
    ω = 0 := by
  obtain ⟨D, hD, H⟩ := h
  obtain ⟨n, d, hdm, rfl⟩ :=
    IsFractionRing.div_surjective (A := MvPolynomial (Fin 4 × Fin 3) k) ω
  have hd : (ι d : InputField k) ≠ 0 :=
    algebraMap_inputField_ne_zero (nonZeroDivisors.ne_zero hdm)
  have hn : n * D = 0 := by
    apply MvPolynomial.funext
    intro p
    rw [map_mul, map_zero]
    by_cases hp : eval p D = 0
    · rw [hp, mul_zero]
    obtain ⟨n', d', hd', e', v'⟩ := H p hp
    have hpoly : n * d' = n' * d := by
      apply IsFractionRing.injective (MvPolynomial (Fin 4 × Fin 3) k) (InputField k)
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
theorem eq [Infinite k] {ω₁ ω₂ : InputField k}
    (h : Generically fun p ↦ ∃ c₁ c₂, HasValue p ω₁ c₁ ∧ HasValue p ω₂ c₂ ∧ c₁ = c₂) :
    ω₁ = ω₂ := by
  have hneg : ∀ {p : Fin 4 × Fin 3 → k} {ω : InputField k} {c : k}, HasValue p ω c →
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
theorem hasValue_ne_zero {ω : InputField k} (hω : ω ≠ 0) :
    Generically fun p ↦ ∃ c, HasValue p ω c ∧ c ≠ 0 := by
  obtain ⟨n, d, hdm, rfl⟩ :=
    IsFractionRing.div_surjective (A := MvPolynomial (Fin 4 × Fin 3) k) ω
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hdm
  have hd : (ι d : InputField k) ≠ 0 := algebraMap_inputField_ne_zero hd0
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

end Values

section Substitution

variable {k : Type*} [Field k]

/-- Substituting a label with regular coordinates into a polynomial gives a regular function,
whose value is the polynomial evaluated at the values of the coordinates. -/
theorem hasValue_aeval {p : Fin 4 × Fin 3 → k} {g : Fin 3 → InputField k} {γ : Fin 3 → k}
    (hg : ∀ l, HasValue p (g l) (γ l)) (P : MvPolynomial (Fin 3) k) :
    HasValue p (aeval g P) (eval γ P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h := HasValue.of_polynomial (p := p) (C a)
    rw [eval_C] at h
    rw [aeval_C, eval_C, IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 4 × Fin 3) k)]
    exact h
  | add P Q hP hQ =>
    rw [map_add, map_add]
    exact hP.add hQ
  | mul_X P l hP =>
    rw [map_mul, map_mul, aeval_X, eval_X]
    exact hP.mul (hg l)

/-- The rational family with numerators `A` and denominators `B`. -/
noncomputable def ratFamily (A B : Fin 5 → MvPolynomial (Fin 3) k) : Fin 5 → LabelField k :=
  fun i ↦ algebraMap (MvPolynomial (Fin 3) k) (LabelField k) (A i) /
    algebraMap (MvPolynomial (Fin 3) k) (LabelField k) (B i)

/-- Every family of five rational functions is given by numerators and nonzero
denominators. -/
theorem exists_ratFamily (f : Fin 5 → LabelField k) :
    ∃ A B : Fin 5 → MvPolynomial (Fin 3) k, (∀ i, B i ≠ 0) ∧ f = ratFamily A B := by
  have h := fun i ↦ IsFractionRing.div_surjective (A := MvPolynomial (Fin 3) k) (f i)
  choose A B hB hf using h
  exact ⟨A, B, fun i ↦ nonZeroDivisors.ne_zero (hB i), funext fun i ↦ (hf i).symm⟩

/-- The five entries `Aᵢ / Bᵢ` at a label with coordinates in `k`. -/
def entries (A B : Fin 5 → MvPolynomial (Fin 3) k) (g : Fin 3 → k) : Fin 5 → k :=
  fun i ↦ eval g (A i) / eval g (B i)

/-- At the points of a nonempty principal open set, the denominators do not vanish at the
values of a generic label, and the substituted entries have the pointwise values. -/
theorem generically_label {g : Fin 3 → InputField k} (hgi : AlgebraicIndependent k g)
    {γ : (Fin 4 × Fin 3 → k) → Fin 3 → k}
    (hg : Generically fun p ↦ ∀ l, HasValue p (g l) (γ p l))
    (A B : Fin 5 → MvPolynomial (Fin 3) k) (hB : ∀ i, B i ≠ 0) :
    Generically fun p ↦ (∀ i, eval (γ p) (B i) ≠ 0) ∧
      ∀ i, HasValue p (subst g hgi (ratFamily A B i)) (entries A B (γ p) i) := by
  have hne : ∀ i, Generically fun p ↦ ∃ c, HasValue p (aeval g (B i)) c ∧ c ≠ 0 := fun i ↦
    Generically.hasValue_ne_zero fun h0 ↦ hB i (hgi (h0.trans (map_zero _).symm))
  refine (hg.and (Generically.forall_fintype hne)).mono ?_
  rintro p ⟨hgp, hBp⟩
  have hBne : ∀ i, eval (γ p) (B i) ≠ 0 := by
    intro i
    obtain ⟨c, hc, hc0⟩ := hBp i
    rw [(hasValue_aeval hgp (B i)).unique hc]
    exact hc0
  refine ⟨hBne, fun i ↦ ?_⟩
  rw [ratFamily, map_div₀, subst_algebraMap, subst_algebraMap]
  exact (hasValue_aeval hgp (A i)).div (hasValue_aeval hgp (B i)) (hBne i)

/-- Membership of a sum of products of entries in the regular functions with given values. -/
local macro "value_tac" : tactic =>
  `(tactic| repeat' first
    | apply HasValue.add
    | apply HasValue.mul
    | apply_assumption)

/-- The fourteen shape-A equations between rational functions follow from the same equations
between their values at the points of a nonempty principal open set. -/
theorem corrA_of_generically [Infinite k] {x y z t u v w r : Fin 5 → InputField k}
    {x' y' z' t' u' v' w' r' : (Fin 4 × Fin 3 → k) → Fin 5 → k}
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

end Substitution

section Pointwise

variable {k : Type*} [Field k]

/-- The input `(x, y, z, t)` with the twelve coordinates `p`. -/
def inputOf (p : Fin 4 × Fin 3 → k) : Quadruple (Fin 3 → k) :=
  (fun i ↦ p (0, i), fun i ↦ p (1, i), fun i ↦ p (2, i), fun i ↦ p (3, i))

/-- The shape-A generator with entries `Aᵢ / Bᵢ`, at a label with coordinates in `k`. -/
def pointGenerator (A B : Fin 5 → MvPolynomial (Fin 3) k) (g : Fin 3 → k) :
    Matrix (Fin 3) (Fin 3) k :=
  shapeA (entries A B g)

theorem localEquation_pointGenerator_iff (A B : Fin 5 → MvPolynomial (Fin 3) k)
    (x y z t u v w r : Fin 3 → k) :
    LocalEquation (pointGenerator A B) x y z t u v w r ↔
      CorrA (entries A B x) (entries A B y) (entries A B z) (entries A B t)
        (entries A B u) (entries A B v) (entries A B w) (entries A B r) :=
  localEquation_shapeA_iff _ _ _ _ _ _ _ _

/-- No denominator vanishes at any input or output label: all eight blocks are defined. -/
def BlocksDefined (B : Fin 5 → MvPolynomial (Fin 3) k) (q : Quadruple (Fin 3 → k)) : Prop :=
  (∀ i, eval q.1 (B i) ≠ 0) ∧ (∀ i, eval q.2.1 (B i) ≠ 0) ∧ (∀ i, eval q.2.2.1 (B i) ≠ 0) ∧
  (∀ i, eval q.2.2.2 (B i) ≠ 0) ∧ (∀ i, eval (SelectedDSlaving.map q).2.1 (B i) ≠ 0) ∧
  (∀ i, eval (SelectedDSlaving.map q).2.2.1 (B i) ≠ 0) ∧
  (∀ i, eval (SelectedDSlaving.map q).2.2.2 (B i) ≠ 0)

/-- The local equation holds at the points of a nonempty principal open subset of `k¹²`
which lie in the original chart and at which all eight blocks are defined. -/
def RealizesOnOpen (A B : Fin 5 → MvPolynomial (Fin 3) k) : Prop :=
  ∃ D : MvPolynomial (Fin 4 × Fin 3) k, D ≠ 0 ∧ ∀ p, eval p D ≠ 0 →
    SelectedDSlaving.Regular (inputOf p) → BlocksDefined B (inputOf p) →
    LocalEquation (pointGenerator A B) (inputOf p).1 (inputOf p).2.1 (inputOf p).2.2.1
      (inputOf p).2.2.2 (SelectedDSlaving.map (inputOf p)).1
      (SelectedDSlaving.map (inputOf p)).2.1 (SelectedDSlaving.map (inputOf p)).2.2.1
      (SelectedDSlaving.map (inputOf p)).2.2.2

/-- In the original chart, the coordinates of all labels of the tautological input are
regular at `p`, and their values are the labels of the input `p`. -/
theorem hasValue_labels (p : Fin 4 × Fin 3 → k)
    (hreg : SelectedDSlaving.Regular (inputOf p)) :
    (∀ l, HasValue p ((genericInput k).1 l) ((inputOf p).1 l)) ∧
    (∀ l, HasValue p ((genericInput k).2.1 l) ((inputOf p).2.1 l)) ∧
    (∀ l, HasValue p ((genericInput k).2.2.1 l) ((inputOf p).2.2.1 l)) ∧
    (∀ l, HasValue p ((genericInput k).2.2.2 l) ((inputOf p).2.2.2 l)) ∧
    (∀ l, HasValue p ((SelectedDSlaving.map (genericInput k)).2.1 l)
      ((SelectedDSlaving.map (inputOf p)).2.1 l)) ∧
    (∀ l, HasValue p ((SelectedDSlaving.map (genericInput k)).2.2.1 l)
      ((SelectedDSlaving.map (inputOf p)).2.2.1 l)) ∧
    (∀ l, HasValue p ((SelectedDSlaving.map (genericInput k)).2.2.2 l)
      ((SelectedDSlaving.map (inputOf p)).2.2.2 l)) := by
  obtain ⟨h1, h2, h3⟩ := hreg
  have c := fun j ↦ HasValue.coordinate (p := p) j
  refine ⟨fun l ↦ c (0, l), fun l ↦ c (1, l), fun l ↦ c (2, l), fun l ↦ c (3, l), ?_, ?_, ?_⟩
  · exact forall_fin3 ((c (0, 0)).mul (c (2, 0))) (c (1, 1)) (c (1, 2))
  · exact forall_fin3 (((c (3, 0)).mul (c (0, 1))).div (c (1, 1)) h1)
      ((c (3, 1)).mul (c (1, 1))) (c (2, 2))
  · exact forall_fin3 (((c (3, 0)).mul (c (0, 2))).div (c (1, 2)) h2)
      (((c (3, 1)).mul (c (1, 2))).div (c (2, 2)) h3) (c (3, 2))

/-- **From points to rational functions.** Over an infinite field, if the local equation
holds at the points of a nonempty principal open subset of `k¹²` where it is defined, then it
holds as an identity of rational functions of the twelve input coordinates. -/
theorem realizesAt_of_realizesOnOpen [Infinite k] (A B : Fin 5 → MvPolynomial (Fin 3) k)
    (hB : ∀ i, B i ≠ 0) (h : RealizesOnOpen A B) :
    RealizesAt (ratFamily A B) (genericInput k) := by
  have hq := generic_genericInput k
  obtain ⟨D, hD, H⟩ := h
  have hreg : Generically fun p : Fin 4 × Fin 3 → k ↦
      SelectedDSlaving.Regular (inputOf p) := by
    refine ⟨X (1, 1) * X (1, 2) * X (2, 2),
      mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) (X_ne_zero _), fun p hp ↦ ?_⟩
    simp only [map_mul, eval_X] at hp
    exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hp),
      right_ne_zero_of_mul (left_ne_zero_of_mul hp), right_ne_zero_of_mul hp⟩
  have hlab := hreg.mono fun p hp ↦ hasValue_labels p hp
  have Lx := generically_label hq.labels.1 (hlab.mono fun p hp ↦ hp.1) A B hB
  have Ly := generically_label hq.labels.2.1 (hlab.mono fun p hp ↦ hp.2.1) A B hB
  have Lz := generically_label hq.labels.2.2.1 (hlab.mono fun p hp ↦ hp.2.2.1) A B hB
  have Lt := generically_label hq.labels.2.2.2.1 (hlab.mono fun p hp ↦ hp.2.2.2.1) A B hB
  have Lv := generically_label hq.labels.2.2.2.2.2.1
    (hlab.mono fun p hp ↦ hp.2.2.2.2.1) A B hB
  have Lw := generically_label hq.labels.2.2.2.2.2.2.1
    (hlab.mono fun p hp ↦ hp.2.2.2.2.2.1) A B hB
  have Lr := generically_label hq.labels.2.2.2.2.2.2.2
    (hlab.mono fun p hp ↦ hp.2.2.2.2.2.2) A B hB
  have hD' : Generically fun p : Fin 4 × Fin 3 → k ↦ eval p D ≠ 0 := ⟨D, hD, fun _ hp ↦ hp⟩
  rw [realizesAt_iff hq]
  refine corrA_of_generically
    (x' := fun p ↦ entries A B (inputOf p).1) (y' := fun p ↦ entries A B (inputOf p).2.1)
    (z' := fun p ↦ entries A B (inputOf p).2.2.1) (t' := fun p ↦ entries A B (inputOf p).2.2.2)
    (u' := fun p ↦ entries A B (SelectedDSlaving.map (inputOf p)).1)
    (v' := fun p ↦ entries A B (SelectedDSlaving.map (inputOf p)).2.1)
    (w' := fun p ↦ entries A B (SelectedDSlaving.map (inputOf p)).2.2.1)
    (r' := fun p ↦ entries A B (SelectedDSlaving.map (inputOf p)).2.2.2)
    (((((((((hD'.and hreg).and Lx).and Ly).and Lz).and Lt).and Lv).and Lw).and Lr).mono ?_)
  rintro p ⟨⟨⟨⟨⟨⟨⟨⟨hDp, hregp⟩, hBx, hx⟩, hBy, hy⟩, hBz, hz⟩, hBt, ht⟩, hBv, hv⟩, hBw, hw⟩,
    hBr, hr⟩
  exact ⟨hx, hy, hz, ht, hx, hv, hw, hr, (localEquation_pointGenerator_iff A B _ _ _ _ _ _ _ _).mp
    (H p hDp hregp ⟨hBx, hBy, hBz, hBt, hBv, hBw, hBr⟩)⟩

/-- **Pointwise obstruction.** Over an infinite field, a shape-A family of rational functions
satisfying the selected D local equation on a nonempty Zariski-open set of inputs has all
entries independent of the second label coordinate, or all independent of the first. -/
theorem coordFree_of_realizesOnOpen [Infinite k] (A B : Fin 5 → MvPolynomial (Fin 3) k)
    (hB : ∀ i, B i ≠ 0) (h : RealizesOnOpen A B) :
    (∀ i, ratFamily A B i ∈ CoordFree k 1) ∨ (∀ i, ratFamily A B i ∈ CoordFree k 0) :=
  coordFree_of_realizesAt (generic_genericInput k) (realizesAt_of_realizesOnOpen A B hB h)

/-- **Pointwise obstruction, birational form.** Such a family is not birational onto its
image: its entries do not generate `k(p₁, p₂, p₃)`. -/
theorem adjoin_ne_top_of_realizesOnOpen [Infinite k] (A B : Fin 5 → MvPolynomial (Fin 3) k)
    (hB : ∀ i, B i ≠ 0) (h : RealizesOnOpen A B) :
    IntermediateField.adjoin k (Set.range (ratFamily A B)) ≠ ⊤ :=
  adjoin_ne_top_of_realizesAt (generic_genericInput k) (realizesAt_of_realizesOnOpen A B hB h)

open Algebra in
/-- **Pointwise obstruction, transcendence degree.** The entries of such a family generate a
field of transcendence degree at most two. -/
theorem trdeg_le_two_of_realizesOnOpen [Infinite k] (A B : Fin 5 → MvPolynomial (Fin 3) k)
    (hB : ∀ i, B i ≠ 0) (h : RealizesOnOpen A B) :
    trdeg k (IntermediateField.adjoin k (Set.range (ratFamily A B))) ≤ 2 :=
  trdeg_le_two_of_realizesAt (generic_genericInput k) (realizesAt_of_realizesOnOpen A B hB h)

/-- The pointwise hypothesis is satisfiable: the polynomial family `(1, 0, p₁, 0, p₃)`
satisfies the local equation at every input of the original chart. -/
theorem realizesOnOpen_sharp :
    RealizesOnOpen (k := k) ![1, 0, X 0, 0, X 2] ![1, 1, 1, 1, 1] := by
  refine ⟨1, one_ne_zero, fun p _ hreg _ ↦ ?_⟩
  obtain ⟨-, h2, -⟩ := hreg
  rw [localEquation_pointGenerator_iff]
  simp [CorrA, entries, SelectedDSlaving.map]
  field_simp

end Pointwise

end IntegrableSystems.Simplex.SelectedDGenericShapeA
