module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic

/-!
# Coefficientwise fixed points of order-raising formal maps

A map which improves agreement of coefficient prefixes by one degree has a
unique fixed point. The construction is coefficientwise and needs neither an
analytic topology nor an unproved multivariate inverse-function theorem.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.FormalSeriesFixedPoint

open PowerSeries

variable {ι R : Type*} [Semiring R]

/-- Equality of all coefficients of degree strictly below `n`, in every component. -/
def PrefixEq (n : ℕ) (u v : ι → PowerSeries R) : Prop :=
  ∀ i k, k < n → coeff k (u i) = coeff k (v i)

/-- One application gains one degree of coefficient agreement. -/
def RaisesPrefix (T : (ι → PowerSeries R) → ι → PowerSeries R) : Prop :=
  ∀ n u v, PrefixEq n u v → PrefixEq (n + 1) (T u) (T v)

/-- Any two starting points agree through degree `n-1` after `n` iterations. -/
theorem iterate_prefix (T : (ι → PowerSeries R) → ι → PowerSeries R)
    (hT : RaisesPrefix T) (n : ℕ) (u v : ι → PowerSeries R) :
    PrefixEq n (T^[n] u) (T^[n] v) := by
  induction n with
  | zero => exact fun _ k hk ↦ (Nat.not_lt_zero k hk).elim
  | succ n ih =>
      simpa only [Function.iterate_succ_apply'] using hT n _ _ ih

/-- The coefficient of degree `k` is read after `k+1` iterations from zero. -/
noncomputable def fixedPoint (T : (ι → PowerSeries R) → ι → PowerSeries R) :
    ι → PowerSeries R :=
  fun i ↦ PowerSeries.mk fun k ↦ coeff k (T^[k + 1] 0 i)

/-- The coefficientwise limit agrees with every sufficiently long iterate,
independently of the chosen starting point. -/
theorem fixedPoint_prefix (T : (ι → PowerSeries R) → ι → PowerSeries R)
    (hT : RaisesPrefix T) (n : ℕ) (u : ι → PowerSeries R) :
    PrefixEq n (fixedPoint T) (T^[n] u) := by
  intro i k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hk)
  simpa only [fixedPoint, coeff_mk, Nat.succ_eq_add_one, Function.iterate_add_apply] using
    iterate_prefix T hT (k + 1) 0 (T^[m] u) i k (Nat.lt_succ_self k)

/-- The coefficientwise limit is an actual fixed point, at every degree. -/
theorem fixedPoint_eq (T : (ι → PowerSeries R) → ι → PowerSeries R)
    (hT : RaisesPrefix T) : T (fixedPoint T) = fixedPoint T := by
  funext i
  apply PowerSeries.ext
  exact fun k ↦ by
    simpa only [fixedPoint, coeff_mk, Function.iterate_succ_apply'] using
      hT k (fixedPoint T) (T^[k] 0) (fixedPoint_prefix T hT k 0) i k (Nat.lt_succ_self k)

/-- Every fixed point is the coefficientwise limit. -/
theorem fixedPoint_unique (T : (ι → PowerSeries R) → ι → PowerSeries R)
    (hT : RaisesPrefix T) (u : ι → PowerSeries R) (hu : T u = u) : u = fixedPoint T := by
  funext i
  apply PowerSeries.ext
  exact fun k ↦ by
    simpa only [Function.iterate_fixed hu] using
      (fixedPoint_prefix T hT (k + 1) u i k (Nat.lt_succ_self k)).symm

/-- Formal contraction has exactly one fixed point, without completeness axioms. -/
theorem existsUnique_fixedPoint (T : (ι → PowerSeries R) → ι → PowerSeries R)
    (hT : RaisesPrefix T) : ∃! u, T u = u :=
  ⟨fixedPoint T, fixedPoint_eq T hT, fun u hu ↦ fixedPoint_unique T hT u hu⟩

/-- Equality of a scalar coefficient prefix. -/
def CoeffEq (n : ℕ) (f g : PowerSeries R) : Prop :=
  ∀ k, k < n → coeff k f = coeff k g

@[refl]
theorem CoeffEq.refl (n : ℕ) (f : PowerSeries R) : CoeffEq n f f := fun _ _ ↦ rfl

@[gcongr]
theorem CoeffEq.add {n : ℕ} {f g f' g' : PowerSeries R}
    (hf : CoeffEq n f f') (hg : CoeffEq n g g') : CoeffEq n (f + g) (f' + g') :=
  fun k hk ↦ by simp only [map_add, hf k hk, hg k hk]

@[gcongr]
theorem CoeffEq.mul {n : ℕ} {f g f' g' : PowerSeries R}
    (hf : CoeffEq n f f') (hg : CoeffEq n g g') : CoeffEq n (f * g) (f' * g') := by
  intro k hk
  simp only [coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hx' := Finset.mem_antidiagonal.mp hx
  rw [hf x.1 (by omega), hg x.2 (by omega)]

theorem CoeffEq.X_mul {n : ℕ} {f g : PowerSeries R}
    (h : CoeffEq n f g) : CoeffEq (n + 1) (PowerSeries.X * f) (PowerSeries.X * g) := by
  intro k hk
  cases k with
  | zero => simp
  | succ k => simpa only [coeff_succ_X_mul] using h k (by omega)

@[gcongr]
theorem CoeffEq.neg {R : Type*} [Ring R] {n : ℕ} {f g : PowerSeries R}
    (h : CoeffEq n f g) : CoeffEq n (-f) (-g) :=
  fun k hk ↦ by simp only [map_neg, h k hk]

@[gcongr]
theorem CoeffEq.sub {R : Type*} [Ring R] {n : ℕ} {f g f' g' : PowerSeries R}
    (hf : CoeffEq n f f') (hg : CoeffEq n g g') : CoeffEq n (f - g) (f' - g') :=
  fun k hk ↦ by simp only [map_sub, hf k hk, hg k hk]

/-- Polynomial operations preserve agreement to the same coefficient order. -/
def PreservesPrefix (P : (ι → PowerSeries R) → ι → PowerSeries R) : Prop :=
  ∀ n u v, PrefixEq n u v → PrefixEq n (P u) (P v)

/-- Multiplication by the series variable turns a causal map into a contraction. -/
theorem raisesPrefix_X_mul (q : ι → PowerSeries R)
    (P : (ι → PowerSeries R) → ι → PowerSeries R) (hP : PreservesPrefix P) :
    RaisesPrefix (fun u i ↦ q i + PowerSeries.X * P u i) :=
  fun n u v h i ↦ (CoeffEq.refl (n + 1) (q i)).add (CoeffEq.X_mul (hP n u v h i))

end IntegrableSystems.Simplex.TrackT.FormalSeriesFixedPoint
