module

public import IntegrableSystems.Simplex.RefactorizationPrinciple
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Tactic

/-!
# Generic statements and rational dependence along the two tetrahedron paths

This file makes "for generic input" exact and proves the one general fact used for
conjecture T-GL2-ALG: a tetrahedron discrepancy at one point where the eight local steps are
regular is a discrepancy at a generic point.

* `Generically P`: `P` holds at every point of `K^σ` outside the zero set of one nonzero
  polynomial. Over an infinite field a generic property holds somewhere
  (`Generically.exists_point`), so a property and its negation are not both generic
  (`Generically.not_of_not`).
* `NearAt p P`: `P` holds on a principal open set that contains `p`.
* `RationalAt p f`: the scalar function `f` agrees with a quotient of polynomials on a principal
  open set that contains `p`. It is closed under the field operations (`RationalAt.div` needs a
  nonzero value at `p`), and `rational_at` proves it for polynomial expressions.
* `RationalLocal σ K R D`: a notion `Rat` of rational dependence of a label on a point of `K^σ`
  that the local map `R` preserves on its domain `D`, for which `D` is open, and which separates
  distinct labels.
* `RationalLocal.nearAt_discrepancy`: if the labels of a state depend rationally on `x` near
  `p`, all eight local steps of the two tetrahedron paths at `p` lie in `D`, and the two paths
  differ at `p`, then the same holds near `p`, hence generically.

Nothing here depends on a particular matrix family. No symbolic expansion of composed maps
is used.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2Algebraic

open MvPolynomial
open IntegrableSystems.Simplex.RefactorizationPrinciple

section Helpers

variable {X : Type*}

/-- A supported update with a known local output. -/
theorem onTriple_eq (R : Triple X → Triple X) (i j k : Fin 6) (s : State X)
    (u v w : X) (h : R (s i, s j, s k) = (u, v, w)) :
    onTriple R i j k s = Function.update (Function.update (Function.update s i u) j v) k w := by
  simp [onTriple, readTriple, h]

/-- The eight local-domain obligations of the two paths, listed in path order. -/
theorem pathsDomain_iff (R : Triple X → Triple X) (D : Triple X → Prop) (x : State X) :
    PathsDomain R D x ↔
      (D (readTriple x 0 1 2) ∧ D (readTriple (step₁₂₃ R x) 0 3 4) ∧
        D (readTriple (step₁₂₄ R (step₁₂₃ R x)) 1 3 5) ∧
        D (readTriple (step₁₃₄ R (step₁₂₄ R (step₁₂₃ R x))) 2 4 5)) ∧
      (D (readTriple x 2 4 5) ∧ D (readTriple (step₂₃₄ R x) 1 3 5) ∧
        D (readTriple (step₁₃₄ R (step₂₃₄ R x)) 0 3 4) ∧
        D (readTriple (step₁₂₄ R (step₁₃₄ R (step₂₃₄ R x))) 0 1 2)) := by
  simp only [PathsDomain, Fin.forall_fin_succ, leftInputs, rightInputs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.forall_iff, and_true]
  tauto

end Helpers

section Generic

variable {σ K : Type*} [Field K]

/-- `P` holds outside the zero set of a nonzero polynomial. -/
def Generically (P : (σ → K) → Prop) : Prop :=
  ∃ D : MvPolynomial σ K, D ≠ 0 ∧ ∀ x, eval x D ≠ 0 → P x

/-- `P` holds on a principal open set that contains `p`. -/
def NearAt (p : σ → K) (P : (σ → K) → Prop) : Prop :=
  ∃ D : MvPolynomial σ K, eval p D ≠ 0 ∧ ∀ x, eval x D ≠ 0 → P x

namespace Generically

variable {P Q : (σ → K) → Prop}

theorem mono (h : Generically P) (hPQ : ∀ x, P x → Q x) : Generically Q :=
  let ⟨D, hD, H⟩ := h
  ⟨D, hD, fun x hx ↦ hPQ x (H x hx)⟩

theorem and (h₁ : Generically P) (h₂ : Generically Q) : Generically fun x ↦ P x ∧ Q x := by
  obtain ⟨D₁, hD₁, H₁⟩ := h₁
  obtain ⟨D₂, hD₂, H₂⟩ := h₂
  refine ⟨D₁ * D₂, mul_ne_zero hD₁ hD₂, fun x hx ↦ ?_⟩
  rw [map_mul] at hx
  exact ⟨H₁ x (left_ne_zero_of_mul hx), H₂ x (right_ne_zero_of_mul hx)⟩

/-- Over an infinite field a generic property holds at some point. -/
theorem exists_point [Infinite K] (h : Generically P) : ∃ x, P x := by
  obtain ⟨D, hD, H⟩ := h
  by_contra hne
  refine hD (MvPolynomial.funext fun x ↦ ?_)
  rw [map_zero]
  by_contra hx
  exact hne ⟨x, H x hx⟩

/-- Over an infinite field a property and its negation are not both generic. -/
theorem not_of_not [Infinite K] (h : Generically fun x ↦ ¬ P x) : ¬ Generically P := fun hP ↦
  let ⟨_, hx⟩ := (hP.and h).exists_point
  hx.2 hx.1

end Generically

namespace NearAt

variable {p : σ → K} {P Q : (σ → K) → Prop}

theorem generically (h : NearAt p P) : Generically P :=
  let ⟨D, hD, H⟩ := h
  ⟨D, fun h0 ↦ hD (by rw [h0, map_zero]), H⟩

theorem self (h : NearAt p P) : P p :=
  let ⟨_, hD, H⟩ := h
  H p hD

theorem mono (h : NearAt p P) (hPQ : ∀ x, P x → Q x) : NearAt p Q :=
  let ⟨D, hD, H⟩ := h
  ⟨D, hD, fun x hx ↦ hPQ x (H x hx)⟩

theorem and (h₁ : NearAt p P) (h₂ : NearAt p Q) : NearAt p fun x ↦ P x ∧ Q x := by
  obtain ⟨D₁, hD₁, H₁⟩ := h₁
  obtain ⟨D₂, hD₂, H₂⟩ := h₂
  refine ⟨D₁ * D₂, by rw [map_mul]; exact mul_ne_zero hD₁ hD₂, fun x hx ↦ ?_⟩
  rw [map_mul] at hx
  exact ⟨H₁ x (left_ne_zero_of_mul hx), H₂ x (right_ne_zero_of_mul hx)⟩

end NearAt

/-- `f` agrees with a quotient of polynomials on a principal open set that contains `p`. -/
def RationalAt (p : σ → K) (f : (σ → K) → K) : Prop :=
  ∃ N D : MvPolynomial σ K, eval p D ≠ 0 ∧ ∀ x, eval x D ≠ 0 → f x = eval x N / eval x D

namespace RationalAt

variable {p : σ → K} {f g : (σ → K) → K}

theorem const (p : σ → K) (c : K) : RationalAt p fun _ ↦ c :=
  ⟨C c, 1, by simp, fun x _ ↦ by simp⟩

theorem coord (p : σ → K) (i : σ) : RationalAt p fun x ↦ x i :=
  ⟨X i, 1, by simp, fun x _ ↦ by simp⟩

theorem add (hf : RationalAt p f) (hg : RationalAt p g) : RationalAt p fun x ↦ f x + g x := by
  obtain ⟨N₁, D₁, h₁, e₁⟩ := hf
  obtain ⟨N₂, D₂, h₂, e₂⟩ := hg
  refine ⟨N₁ * D₂ + N₂ * D₁, D₁ * D₂, by rw [map_mul]; exact mul_ne_zero h₁ h₂,
    fun x hx ↦ ?_⟩
  rw [map_mul] at hx
  have hx₁ := left_ne_zero_of_mul hx
  have hx₂ := right_ne_zero_of_mul hx
  change f x + g x = _
  rw [e₁ x hx₁, e₂ x hx₂]
  simp only [map_add, map_mul]
  field_simp

theorem neg (hf : RationalAt p f) : RationalAt p fun x ↦ -f x := by
  obtain ⟨N, D, h, e⟩ := hf
  refine ⟨-N, D, h, fun x hx ↦ ?_⟩
  change -f x = _
  rw [e x hx, map_neg, neg_div]

theorem sub (hf : RationalAt p f) (hg : RationalAt p g) : RationalAt p fun x ↦ f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : RationalAt p f) (hg : RationalAt p g) : RationalAt p fun x ↦ f x * g x := by
  obtain ⟨N₁, D₁, h₁, e₁⟩ := hf
  obtain ⟨N₂, D₂, h₂, e₂⟩ := hg
  refine ⟨N₁ * N₂, D₁ * D₂, by rw [map_mul]; exact mul_ne_zero h₁ h₂, fun x hx ↦ ?_⟩
  rw [map_mul] at hx
  have hx₁ := left_ne_zero_of_mul hx
  have hx₂ := right_ne_zero_of_mul hx
  change f x * g x = _
  rw [e₁ x hx₁, e₂ x hx₂]
  simp only [map_mul]
  field_simp

theorem pow (hf : RationalAt p f) (n : ℕ) : RationalAt p fun x ↦ f x ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using const p (1 : K)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

/-- A function that is rational at `p` and does not vanish at `p` does not vanish near `p`. -/
theorem nearAt_ne_zero (hf : RationalAt p f) (h0 : f p ≠ 0) : NearAt p fun x ↦ f x ≠ 0 := by
  obtain ⟨N, D, h, e⟩ := hf
  have hN : eval p N ≠ 0 := fun hN ↦ h0 (by rw [e p h, hN, zero_div])
  refine ⟨N * D, by rw [map_mul]; exact mul_ne_zero hN h, fun x hx ↦ ?_⟩
  rw [map_mul] at hx
  rw [e x (right_ne_zero_of_mul hx)]
  exact div_ne_zero (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hx)

/-- Two functions that are rational at `p` with different values at `p` differ near `p`. -/
theorem nearAt_ne (hf : RationalAt p f) (hg : RationalAt p g) (h : f p ≠ g p) :
    NearAt p fun x ↦ f x ≠ g x :=
  ((hf.sub hg).nearAt_ne_zero (sub_ne_zero.mpr h)).mono fun _ hx ↦ sub_ne_zero.mp hx

theorem div (hf : RationalAt p f) (hg : RationalAt p g) (h0 : g p ≠ 0) :
    RationalAt p fun x ↦ f x / g x := by
  obtain ⟨N₁, D₁, h₁, e₁⟩ := hf
  obtain ⟨N₂, D₂, h₂, e₂⟩ := hg
  have hN : eval p N₂ ≠ 0 := fun hN ↦ h0 (by rw [e₂ p h₂, hN, zero_div])
  refine ⟨N₁ * D₂ * D₂, D₁ * N₂ * D₂,
    by simp only [map_mul]; exact mul_ne_zero (mul_ne_zero h₁ hN) h₂, fun x hx ↦ ?_⟩
  simp only [map_mul] at hx
  have hx₁ := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have hx₂ := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have hx₃ := right_ne_zero_of_mul hx
  change f x / g x = _
  rw [e₁ x hx₁, e₂ x hx₃]
  simp only [map_mul]
  field_simp

end RationalAt

/-- Close a goal `RationalAt p (fun x ↦ e x)` for a polynomial expression `e` in functions
that are rational at `p`. -/
macro "rational_at" : tactic =>
  `(tactic| repeat (first
    | assumption
    | exact RationalAt.const _ _
    | apply RationalAt.add
    | apply RationalAt.sub
    | apply RationalAt.mul
    | apply RationalAt.neg
    | apply RationalAt.pow))

end Generic

section Paths

variable {σ K X : Type*} [Field K]

/-- A notion of rational dependence of a label on a point of `K^σ` that is compatible with a
local map `R` with domain `D`: `R` preserves it on `D`, membership in `D` is an open
condition, and distinct labels stay distinct nearby. -/
structure RationalLocal (σ K : Type*) {X : Type*} [Field K] (R : Triple X → Triple X)
    (D : Triple X → Prop) where
  /-- The label `f x` depends rationally on `x` near `p`. -/
  Rat : (σ → K) → ((σ → K) → X) → Prop
  /-- The three outputs of the local map depend rationally on `x` near `p`. -/
  map : ∀ {p : σ → K} {f₁ f₂ f₃ : (σ → K) → X}, Rat p f₁ → Rat p f₂ → Rat p f₃ →
    D (f₁ p, f₂ p, f₃ p) →
    Rat p (fun x ↦ (R (f₁ x, f₂ x, f₃ x)).1) ∧ Rat p (fun x ↦ (R (f₁ x, f₂ x, f₃ x)).2.1) ∧
      Rat p (fun x ↦ (R (f₁ x, f₂ x, f₃ x)).2.2)
  /-- The input stays in the domain near `p`. -/
  domain : ∀ {p : σ → K} {f₁ f₂ f₃ : (σ → K) → X}, Rat p f₁ → Rat p f₂ → Rat p f₃ →
    D (f₁ p, f₂ p, f₃ p) → NearAt p fun x ↦ D (f₁ x, f₂ x, f₃ x)
  /-- Labels that differ at `p` differ near `p`. -/
  separated : ∀ {p : σ → K} {f g : (σ → K) → X}, Rat p f → Rat p g → f p ≠ g p →
    NearAt p fun x ↦ f x ≠ g x

namespace RationalLocal

variable {R : Triple X → Triple X} {D : Triple X → Prop} (H : RationalLocal σ K R D)
  {p : σ → K} {S : (σ → K) → State X}

/-- Every label of the state `S x` depends rationally on `x` near `p`. -/
def RatState (H : RationalLocal σ K R D) (p : σ → K) (S : (σ → K) → State X) : Prop :=
  ∀ k, H.Rat p fun x ↦ S x k

/-- A supported local update preserves rational dependence when its input at `p` lies in the
domain. -/
theorem ratState_onTriple (hS : H.RatState p S) (i j k : Fin 6)
    (hdom : D (readTriple (S p) i j k)) :
    H.RatState p fun x ↦ onTriple R i j k (S x) := by
  obtain ⟨hu, hv, hw⟩ := H.map (hS i) (hS j) (hS k) hdom
  intro l
  by_cases hlk : l = k
  · subst hlk
    simpa [onTriple, readTriple] using hw
  · by_cases hlj : l = j
    · subst hlj
      simpa [onTriple, readTriple, Function.update_apply, hlk] using hv
    · by_cases hli : l = i
      · subst hli
        simpa [onTriple, readTriple, Function.update_apply, hlk, hlj] using hu
      · simpa [onTriple, readTriple, Function.update_apply, hlk, hlj, hli] using hS l

/-- The eight local steps of the two paths stay in the domain near `p`. -/
theorem nearAt_pathsDomain (hS : H.RatState p S) (hdom : PathsDomain R D (S p)) :
    NearAt p fun x ↦ PathsDomain R D (S x) := by
  obtain ⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩ := (pathsDomain_iff _ _ _).mp hdom
  have s1 := H.ratState_onTriple hS 0 1 2 a1
  have s2 := H.ratState_onTriple s1 0 3 4 a2
  have s3 := H.ratState_onTriple s2 1 3 5 a3
  have t1 := H.ratState_onTriple hS 2 4 5 b1
  have t2 := H.ratState_onTriple t1 1 3 5 b2
  have t3 := H.ratState_onTriple t2 0 3 4 b3
  have hn := ((H.domain (hS 0) (hS 1) (hS 2) a1).and ((H.domain (s1 0) (s1 3) (s1 4) a2).and
    ((H.domain (s2 1) (s2 3) (s2 5) a3).and (H.domain (s3 2) (s3 4) (s3 5) a4)))).and
    ((H.domain (hS 2) (hS 4) (hS 5) b1).and ((H.domain (t1 1) (t1 3) (t1 5) b2).and
      ((H.domain (t2 0) (t2 3) (t2 4) b3).and (H.domain (t3 0) (t3 1) (t3 2) b4))))
  exact hn.mono fun x hx ↦ (pathsDomain_iff _ _ _).mpr hx

/-- The left path depends rationally on `x` when its four local steps at `p` lie in the
domain. -/
theorem ratState_leftPath (hS : H.RatState p S) (hdom : PathsDomain R D (S p)) :
    H.RatState p fun x ↦ leftPath R (S x) :=
  H.ratState_onTriple (H.ratState_onTriple (H.ratState_onTriple
    (H.ratState_onTriple hS 0 1 2 (hdom 0).1) 0 3 4 (hdom 1).1) 1 3 5 (hdom 2).1) 2 4 5
    (hdom 3).1

/-- The right path depends rationally on `x` when its four local steps at `p` lie in the
domain. -/
theorem ratState_rightPath (hS : H.RatState p S) (hdom : PathsDomain R D (S p)) :
    H.RatState p fun x ↦ rightPath R (S x) :=
  H.ratState_onTriple (H.ratState_onTriple (H.ratState_onTriple
    (H.ratState_onTriple hS 2 4 5 (hdom 0).2) 1 3 5 (hdom 1).2) 0 3 4 (hdom 2).2) 0 1 2
    (hdom 3).2

/-- A tetrahedron discrepancy at one regular point is a discrepancy near that point: all
eight local steps stay in the domain and the two paths stay different. -/
theorem nearAt_discrepancy (hS : H.RatState p S) (hdom : PathsDomain R D (S p))
    (hne : leftPath R (S p) ≠ rightPath R (S p)) :
    NearAt p fun x ↦ PathsDomain R D (S x) ∧ leftPath R (S x) ≠ rightPath R (S x) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  refine ((H.nearAt_pathsDomain hS hdom).and (H.separated (H.ratState_leftPath hS hdom k)
    (H.ratState_rightPath hS hdom k) hk)).mono fun x hx ↦ ⟨hx.1, fun he ↦ hx.2 ?_⟩
  exact congrFun he k

end RationalLocal

end Paths

end IntegrableSystems.Simplex.TGL2Algebraic
