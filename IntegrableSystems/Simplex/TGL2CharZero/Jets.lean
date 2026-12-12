module

public import IntegrableSystems.Simplex.TGL2CharZero.Field
public import IntegrableSystems.Simplex.TrackT.FormalNeighborhoodJets

/-!
# Finite-jet transport for the formal Lax map when six is invertible

A candidate output whose actual three-factor product agrees with the input
product modulo `t^(n+1)` has the same first `n` coefficients as the unique
full-series output. The certificate is therefore the literal matrix equation
modulo a power of `t`; it contains no division, although the transport uses
the inverse of six. The general prefix lemmas are imported from
`TrackT.FormalNeighborhoodJets`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TGL2CharZero

open Matrix PowerSeries
open IntegrableSystems.Simplex.TrackT.FormalSeriesFixedPoint
open IntegrableSystems.Simplex.RefactorizationPrinciple

variable {k : Type*} [Field k]

theorem step_input_preservesPrefix (p : Parameters k) :
    PreservesPrefix (fun q ↦ step q p) :=
  fun n u v h i ↦ CoeffEq.add (h i)
    ((CoeffEq.refl n X).mul (nonlinear_input_preservesPrefix p n u v h i))

/-- Any approximate local output agrees with the actual full output to the
same order, even when the input is replaced by a matching finite jet. -/
theorem localLift_prefix_of_approx {n : ℕ} (q q₀ p : Parameters k)
    (hq : PrefixEq n q q₀) (hp : PrefixEq n (step q₀ p) p) :
    PrefixEq n (localLift q) p :=
  fixedPoint_prefix_of_approx (step q) (step_raisesPrefix q) n p
    ((step_input_preservesPrefix p n q q₀ hq).trans hp)

/-- The full local map preserves every coefficient prefix of its input. -/
theorem localLift_preservesPrefix : PreservesPrefix (localLift (k := k)) := by
  intro n u v h
  apply localLift_prefix_of_approx u v (localLift v) h
  rw [localLift_fixed]
  exact fun _ _ _ ↦ rfl

/-- If the two actual products differ by a multiple of `t^(n+1)`, the candidate
differs from its image under the contraction by a multiple of `t^n`. -/
theorem sub_step_of_products [NeZero (6 : k)] {n : ℕ} (q p : Parameters k) (c : Matrix3 k)
    (h : forward p - backward q = (X : Series k) ^ (n + 1) • c) :
    p - step q p = (X : Series k) ^ n • inverseLinear c := by
  have hl : linear (p - step q p) = (X : Series k) ^ n • c := by
    rw [linear_sub]
    rw [products_sub_step] at h
    apply Matrix.ext
    intro i j
    have h' : X * (linear p i j - linear (step q p) i j) = X ^ (n + 1) * c i j :=
      congrFun (congrFun h i) j
    have he : X * (linear p i j - linear (step q p) i j) = X * (X ^ n * c i j) := by
      rw [h']; ring
    exact X_mul_cancel he
  rw [← inverseLinear_linear (p - step q p), hl, inverseLinear_smul]

/-- A product residual divisible by `t^(n+1)` certifies an approximate local output. -/
theorem prefix_of_products [NeZero (6 : k)] {n : ℕ} (q p : Parameters k) (c : Matrix3 k)
    (h : forward p - backward q = (X : Series k) ^ (n + 1) • c) :
    PrefixEq n (step q p) p := by
  intro i d hd
  have hs : p i - step q p i = X ^ n * inverseLinear c i :=
    congrFun (sub_step_of_products q p c h) i
  have hdvd : (X : Series k) ^ n ∣ p i - step q p i := ⟨inverseLinear c i, hs⟩
  exact (sub_eq_zero.mp (by simpa only [map_sub] using (X_pow_dvd_iff.mp hdvd d hd))).symm

/-- Agreement of all six labels of two states through degree `n-1`. -/
def StatePrefix (n : ℕ) (s t : State (BlockParameters k)) : Prop :=
  ∀ i, PrefixEq n (s i) (t i)

theorem read_prefix {n : ℕ} {s t : State (BlockParameters k)} (h : StatePrefix n s t)
    (i j l : Fin 6) :
    PrefixEq n (pack (readTriple s i j l)) (pack (readTriple t i j l)) := by
  intro a d hd
  fin_cases a <;> exact h _ _ _ hd

theorem unpack_prefix {n : ℕ} {u v : Parameters k} (h : PrefixEq n u v) :
    PrefixEq n (unpack u).1 (unpack v).1 ∧
    PrefixEq n (unpack u).2.1 (unpack v).2.1 ∧
    PrefixEq n (unpack u).2.2 (unpack v).2.2 := by
  constructor
  · intro a d hd; fin_cases a <;> exact h _ _ hd
  · constructor <;> intro a d hd <;> fin_cases a <;> exact h _ _ hd

/-- One actual face update of the full map agrees, to the same order, with the
update by a certified approximate output. -/
theorem onTriple_prefix_of_approx {n : ℕ} {s t : State (BlockParameters k)}
    (h : StatePrefix n s t) (i j l : Fin 6) (q p : Parameters k)
    (hi : pack (readTriple t i j l) = q) (hp : PrefixEq n (step q p) p) :
    StatePrefix n (onTriple map i j l s) (onTriple (fun _ ↦ unpack p) i j l t) := by
  have hr : PrefixEq n (pack (readTriple s i j l)) q := by
    rw [← hi]
    exact read_prefix h i j l
  obtain ⟨ha, hb, hc⟩ := unpack_prefix (localLift_prefix_of_approx _ q p hr hp)
  intro m
  by_cases hl : m = l
  · subst m
    simpa [onTriple, map] using hc
  · by_cases hj : m = j
    · subst m
      simpa [onTriple, map, hl] using hb
    · by_cases hi' : m = i
      · subst m
        simpa [onTriple, map, hl, hj] using ha
      · simpa [onTriple, map, hl, hj, hi'] using h m

end IntegrableSystems.Simplex.TGL2CharZero
