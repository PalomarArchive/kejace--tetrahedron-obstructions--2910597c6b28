module

public import IntegrableSystems.Simplex.SelectedDGenericShapeA
public import IntegrableSystems.Simplex.TrackT.CoordinatewiseFourSimplex
public import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# Translation by one has no birational rational shape-A generator

Question: `docs/conjectures/forigin-generic-strong-shape-a-handoff.md`. The map is the strongly
slaved four-simplex map `S(x, y, z, t) = (x + 1, y + 1, z + 1, t + 1)`, that is
`CoordinatewiseFourSimplex.map (· + 1)` (Bardakov et al., arXiv:2206.08906v1, Example 2.2(1) and
Theorem 4.7 with `k = 0`), and the equations are the fourteen shape-A equations
`LocalTetrahedron3x3.CorrA`.

Let `k` be a field and let `a, b, c, d, e` be rational functions of one label `T`, that is,
elements of `RatFunc k = k(T)`. Poles are allowed. The local equation
`L₁₂₃(x+1) L₁₄₅(y+1) L₂₄₆(z+1) L₃₅₆(t+1) = L₃₅₆(t) L₂₄₆(z) L₁₄₅(y) L₁₂₃(x)`
is imposed as an identity of rational functions of the four input coordinates. `RealizesAt f ξ`
is the matrix equation at an input `ξ = (x, y, z, t)` with coordinates in an extension field.
At an input with algebraically independent coordinates all eight labels are transcendental
(`realizesAt_iff_subst`), and the equation does not depend on the choice of such an input
(`realizesAt_iff_coord`): it is the identity in `k(x, y, z, t)`, stated at the tautological
input `coord k`.

Main results, with no invertibility or uniqueness assumption and with every identically-zero
branch included:

* `period_two_of_realizesAt`, `shapeA_period_two`: `L(T + 2) = L(T)` in `Mat₃(k(T))`, over every
  field `k`.
* `adjoin_ne_top_of_two_ne_zero`, `not_exists_birational_shapeA_of_two_ne_zero`: if `2 ≠ 0` in
  `k`, then `k(a, b, c, d, e) ≠ k(T)`. The translation `T ↦ T + 2` is an automorphism of `k(T)`
  (`shiftEquiv`) which fixes the five entries and moves `T` (`adjoin_ne_top_of_shift_fixed`).
* `period_one_of_two_eq_zero`, `adjoin_ne_top_of_realizesAt`, `not_exists_birational_shapeA`:
  if `2 = 0` in `k` the entries are fixed by `T ↦ T + 1`, so `k(a, b, c, d, e) ≠ k(T)` over
  every field. `period_one_of_realizesAt`: in fact `L(T + 1) = L(T)` over every field.
* `eq_C_of_shift_eq`, `eq_C_of_realizesAt`, `adjoin_eq_bot_of_realizesAt`: over a field of
  characteristic zero a rational function with a nonzero period is constant, so every entry is
  constant and `k(a, b, c, d, e) = k`.
* `realizesAt_frobenius`, `frobenius_ne_C`: in characteristic `p` the nonconstant family
  `(T ^ p - T, 0, 0, 0, 0)` satisfies the equation, so the previous result needs
  characteristic zero.
* Controls: `realizesAt_identity` (the constant identity-matrix family satisfies the equation),
  `negation_birational` (for `x ↦ -x` the family `(T, 0, 0, 0, 0)` is birational), and
  `translation_fourSimplex`, `translation_fullChart` (the existing full-chart results for the
  same map).

Proof of period two. An identity in `k(x, y, z, t)` holds at every input with algebraically
independent coordinates, in particular after permuting the coordinates and adding constants
(`corrA_shifted`); every label of such an input is transcendental, so no entry is evaluated at
a pole. Three of the fourteen equations are
`a(x+1) a(y+1) = a(x) a(y)`, `d(y+1) d(z+1) = d(y) d(z)`, `e(t+1) e(z+1) = e(t) e(z)`.
If `a ≠ 0`, the first one at the pairs `(ξ₁, ξ₀)`, `(ξ₁, ξ₂)`, `(ξ₀, ξ₂)` of three independent
labels gives `a(ξ₀+1)² a(ξ₁) a(ξ₂) = a(ξ₀)² a(ξ₁) a(ξ₂)`, so `a(T+1) = ± a(T)`
(`shift_one_eq_or_neg`) and `a(T+2) = a(T)`; likewise for `d` and `e`. Let `s ∈ k` with
`a(T+s) = a(T)`. Subtracting `c(y+1) = c(x) c(z) + a(x) c(y) d(z)` at `x = ξ₀` from the same
equation at `x = ξ₀ + s` gives `(c(ξ₀+s) - c(ξ₀)) c(ξ₂) = 0`, and subtracting
`b(x+1) b(z+1) + a(x+1) b(y+1) d(z+1) = b(y)` at `x = ξ₀ - 1` from the same equation at
`x = ξ₀ + s - 1` gives `(b(ξ₀+s) - b(ξ₀)) b(ξ₂+1) = 0`. So `b` and `c` have period `s`
(`shift_offDiagonal`); take `s = 2`.

Scope. This concerns literal shape A, the prescribed embeddings of `LocalTetrahedron3x3`, one
shared generator, and rational dependence on one label. The step from an identity on a nonempty
Zariski-open set of points of `k⁴` to the identity of rational functions used here is in
`CoordinatewiseGenericShapeAPointwise.lean`. Other matrix shapes, larger blocks, other
embeddings, non-shared and non-rational families are not covered, and F-ORIGIN is not settled.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.CoordinatewiseGenericShapeA

open IntegrableSystems.Simplex.TrackT
open LocalTetrahedron3x3

section Substitution

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- Two algebra maps out of `k(T)` which agree at `T` are equal. -/
theorem algHom_ext {φ ψ : RatFunc k →ₐ[k] Ω} (h : φ RatFunc.X = ψ RatFunc.X) : φ = ψ :=
  AlgHom.ext fun _ ↦ SelectedDGenericShapeA.eq_of_mem_adjoin φ ψ (S := {RatFunc.X})
    (by rintro _ rfl; exact h) (by rw [RatFunc.adjoin_X]; trivial)

/-- Substitution of a transcendental label into rational functions of one variable. -/
noncomputable def subst (g : Ω) (hg : Transcendental k g) : RatFunc k →ₐ[k] Ω :=
  IsFractionRing.liftAlgHom (g := Polynomial.aeval g) (transcendental_iff_injective.mp hg)

theorem subst_algebraMap (g : Ω) (hg : Transcendental k g) (p : Polynomial k) :
    subst g hg (algebraMap (Polynomial k) (RatFunc k) p) = Polynomial.aeval g p :=
  IsFractionRing.lift_algebraMap (K := RatFunc k)
    (g := (Polynomial.aeval g : Polynomial k →ₐ[k] Ω).toRingHom)
    (transcendental_iff_injective.mp hg) p

@[simp]
theorem subst_X (g : Ω) (hg : Transcendental k g) : subst g hg RatFunc.X = g := by
  rw [← RatFunc.algebraMap_X, subst_algebraMap, Polynomial.aeval_X]

theorem subst_injective (g : Ω) (hg : Transcendental k g) : Function.Injective (subst g hg) :=
  (subst g hg).toRingHom.injective

/-- Adding a constant to a transcendental element gives a transcendental element. -/
theorem transcendental_add_algebraMap {g : Ω} (hg : Transcendental k g) (c : k) :
    Transcendental k (g + algebraMap k Ω c) := by
  intro h
  apply hg
  have h' := h.sub (isAlgebraic_algebraMap (R := k) (A := Ω) c)
  rwa [add_sub_cancel_right] at h'

theorem transcendental_add_one {g : Ω} (hg : Transcendental k g) : Transcendental k (g + 1) := by
  have h := transcendental_add_algebraMap hg 1
  rwa [map_one] at h

theorem transcendental_neg {g : Ω} (hg : Transcendental k g) : Transcendental k (-g) := by
  intro h
  apply hg
  have h' := h.neg
  rwa [neg_neg] at h'

/-- The translation `T ↦ T + c` of rational functions. -/
noncomputable def shift (c : k) : RatFunc k →ₐ[k] RatFunc k :=
  subst (RatFunc.X + algebraMap k (RatFunc k) c)
    (transcendental_add_algebraMap RatFunc.transcendental_X c)

@[simp]
theorem shift_X (c : k) : shift c RatFunc.X = RatFunc.X + RatFunc.C c := by
  rw [shift, subst_X, RatFunc.algebraMap_eq_C]

/-- Substituting `g + c` is translating by `c` and then substituting `g`. -/
theorem subst_comp_shift (g : Ω) (hg : Transcendental k g) (c : k) :
    (subst g hg).comp (shift c) =
      subst (g + algebraMap k Ω c) (transcendental_add_algebraMap hg c) :=
  algHom_ext (by
    rw [AlgHom.comp_apply, shift_X, map_add, subst_X, subst_X, ← RatFunc.algebraMap_eq_C,
      AlgHom.commutes])

theorem shift_comp_shift (c d : k) : (shift c).comp (shift d) = shift (c + d) :=
  algHom_ext (by
    rw [AlgHom.comp_apply, shift_X, map_add, shift_X, shift_X, ← RatFunc.algebraMap_eq_C,
      AlgHom.commutes, map_add, add_assoc])

theorem shift_shift (c d : k) (f : RatFunc k) : shift c (shift d f) = shift (c + d) f :=
  DFunLike.congr_fun (shift_comp_shift c d) f

@[simp]
theorem shift_zero : shift (0 : k) = AlgHom.id k (RatFunc k) :=
  algHom_ext (by simp)

/-- Translation is an automorphism of `k(T)`; its inverse is translation by `-c`. -/
noncomputable def shiftEquiv (c : k) : RatFunc k ≃ₐ[k] RatFunc k :=
  AlgEquiv.ofAlgHom (shift c) (shift (-c))
    (by rw [shift_comp_shift, add_neg_cancel, shift_zero])
    (by rw [shift_comp_shift, neg_add_cancel, shift_zero])

@[simp]
theorem shiftEquiv_apply (c : k) (f : RatFunc k) : shiftEquiv c f = shift c f :=
  rfl

/-- Translation by a nonzero constant is not the identity: it moves `T`. -/
theorem shift_X_ne {c : k} (hc : c ≠ 0) : shift c RatFunc.X ≠ RatFunc.X := by
  rw [shift_X]
  intro h
  exact hc (RatFunc.C_injective (by rw [map_zero]; exact add_eq_left.mp h))

/-- **Function-field step.** If a nonzero translation fixes every member of a set of rational
functions, that set does not generate `k(T)`. -/
theorem adjoin_ne_top_of_shift_fixed {c : k} (hc : c ≠ 0) {S : Set (RatFunc k)}
    (h : ∀ s ∈ S, shift c s = s) : IntermediateField.adjoin k S ≠ ⊤ := by
  intro htop
  exact shift_X_ne hc (SelectedDGenericShapeA.eq_of_mem_adjoin (shift c) (AlgHom.id k _)
    (fun s hs ↦ h s hs) (f := RatFunc.X) (by rw [htop]; trivial))

end Substitution

section Constancy

variable {k : Type*} [Field k]

open Polynomial

/-- Translation of a polynomial is composition with `X + c`. -/
theorem shift_algebraMap (c : k) (P : k[X]) :
    shift c (algebraMap k[X] (RatFunc k) P) = algebraMap k[X] (RatFunc k) (P.comp (X + C c)) := by
  rw [shift, subst_algebraMap, comp_eq_aeval, ← Polynomial.aeval_algebraMap_apply, map_add,
    RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

/-- **Periodic rational functions are constant in characteristic zero.** A rational function
over a field of characteristic zero which is invariant under a nonzero translation is constant.
This is false in characteristic `p`, where `T ^ p - T` has period one. -/
theorem eq_C_of_shift_eq [CharZero k] {c : k} (hc : c ≠ 0) {f : RatFunc k}
    (h : shift c f = f) : ∃ a : k, f = RatFunc.C a := by
  obtain ⟨P, Q, hQm, rfl⟩ := IsFractionRing.div_surjective (A := k[X]) f
  have hQ : Q ≠ 0 := nonZeroDivisors.ne_zero hQm
  have hinj : Function.Injective (algebraMap k[X] (RatFunc k)) := RatFunc.algebraMap_injective k
  have hQι : algebraMap k[X] (RatFunc k) Q ≠ 0 := fun h0 ↦ hQ (hinj (h0.trans (map_zero _).symm))
  -- Invariance under every multiple of the period.
  have hn : ∀ n : ℕ, shift ((n : k) * c)
      (algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q) =
      algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : ((n + 1 : ℕ) : k) * c = c + (n : k) * c := by push_cast; ring
      rw [e, ← shift_shift, ih, h]
  -- The cross-multiplied polynomial identity.
  have hpoly : ∀ n : ℕ, P.comp (X + C ((n : k) * c)) * Q = P * Q.comp (X + C ((n : k) * c)) := by
    intro n
    have h1 := hn n
    rw [map_div₀, shift_algebraMap, shift_algebraMap] at h1
    have hQ' : algebraMap k[X] (RatFunc k) (Q.comp (X + C ((n : k) * c))) ≠ 0 := by
      rw [← shift_algebraMap]
      exact (_root_.map_ne_zero _).mpr hQι
    rw [div_eq_div_iff hQ' hQι] at h1
    exact hinj ((map_mul _ _ _).trans (h1.trans (map_mul _ _ _).symm))
  -- `P(T) Q(S) - P(S) Q(T)` vanishes at `S = T + n c` for every `n`, hence identically.
  have hW : (C P * Q.map C - P.map C * C Q : k[X][X]) = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := Set.range fun n : ℕ ↦ (X + C ((n : k) * c) : k[X])) ?_
      (Set.infinite_range_of_injective ?_)
    · rintro _ ⟨n, rfl⟩
      have h2 := hpoly n
      simp only [comp, ← eval_map] at h2
      change IsRoot _ _
      simp only [IsRoot.def, eval_sub, eval_mul, eval_C]
      rw [sub_eq_zero]
      linear_combination -h2
    · intro n m hnm
      have h3 : (n : k) * c = (m : k) * c := C_injective (add_left_cancel hnm)
      exact Nat.cast_injective (mul_right_cancel₀ hc h3)
  -- Compare coefficients in `S`.
  obtain ⟨n, hn0⟩ : ∃ n, Q.coeff n ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hQ (Polynomial.ext (by simpa using hcon))
  have hcoef : P * C (Q.coeff n) = C (P.coeff n) * Q := by
    have h4 := congrArg (fun V : k[X][X] ↦ V.coeff n) hW
    simp only [coeff_sub, coeff_C_mul, coeff_mul_C, coeff_map, coeff_zero] at h4
    exact sub_eq_zero.mp h4
  obtain ⟨a, hP⟩ : ∃ a : k, P = C a * Q := by
    refine ⟨P.coeff n / Q.coeff n, mul_right_cancel₀ (C_ne_zero.mpr hn0) ?_⟩
    rw [hcoef, mul_assoc, mul_comm Q, ← mul_assoc, ← C_mul, div_mul_cancel₀ _ hn0]
  refine ⟨a, ?_⟩
  rw [hP, map_mul, mul_div_assoc, div_self hQι, mul_one, RatFunc.algebraMap_C]

end Constancy

section Realization

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

open Classical in
/-- The value of a rational function at a label in an extension field. Every rational function
can be substituted exactly when the label is transcendental over `k`; the value is zero by
convention at an algebraic label. -/
noncomputable def ev (k : Type*) [Field k] {Ω : Type*} [Field Ω] [Algebra k Ω] (g : Ω)
    (f : RatFunc k) : Ω :=
  if hg : Transcendental k g then subst g hg f else 0

theorem ev_of_transcendental {g : Ω} (hg : Transcendental k g) (f : RatFunc k) :
    ev k g f = subst g hg f := by
  simp [ev, hg]

/-- Evaluation at `g + c` is translation by `c` followed by evaluation at `g`. -/
theorem ev_add {g : Ω} (hg : Transcendental k g) (c : k) (f : RatFunc k) :
    ev k (g + algebraMap k Ω c) f = subst g hg (shift c f) := by
  rw [ev_of_transcendental (transcendental_add_algebraMap hg c), ← subst_comp_shift g hg c]
  rfl

/-- Algebra maps of fields commute with evaluation, at every label. -/
theorem ev_map {Ω' : Type*} [Field Ω'] [Algebra k Ω'] (θ : Ω →ₐ[k] Ω') (g : Ω)
    (f : RatFunc k) : ev k (θ g) f = θ (ev k g f) := by
  have hiff : IsAlgebraic k (θ g) ↔ IsAlgebraic k g :=
    isAlgebraic_algHom_iff θ θ.toRingHom.injective
  by_cases hg : Transcendental k g
  · have hg' : Transcendental k (θ g) := fun h ↦ hg (hiff.mp h)
    rw [ev_of_transcendental hg, ev_of_transcendental hg']
    exact DFunLike.congr_fun
      (algHom_ext (φ := subst (θ g) hg') (ψ := θ.comp (subst g hg)) (by simp)) f
  · have hg' : ¬ Transcendental k (θ g) := fun h ↦ hg fun h' ↦ h (hiff.mpr h')
    simp [ev, hg, hg']

/-- The five entries of the shared family `f = (a, b, c, d, e)` at a label. -/
noncomputable def vals (f : Fin 5 → RatFunc k) (g : Ω) : Fin 5 → Ω :=
  fun i ↦ ev k g (f i)

theorem vals_of_transcendental {g : Ω} (hg : Transcendental k g) (f : Fin 5 → RatFunc k) :
    vals f g = fun i ↦ subst g hg (f i) :=
  funext fun i ↦ ev_of_transcendental hg (f i)

/-- The shared shape-A generator `L` with rational entries `f = (a, b, c, d, e)`, at a label. -/
noncomputable def generator (f : Fin 5 → RatFunc k) (g : Ω) : Matrix (Fin 3) (Fin 3) Ω :=
  shapeA (vals f g)

/-- The local tetrahedron equation
`L₁₂₃(x+1) L₁₄₅(y+1) L₂₄₆(z+1) L₃₅₆(t+1) = L₃₅₆(t) L₂₄₆(z) L₁₄₅(y) L₁₂₃(x)`
for the generator with entries `f`, at the input `ξ = (x, y, z, t)`. At an input with
algebraically independent coordinates this is the identity of rational functions in the four
input coordinates. -/
def RealizesAt (f : Fin 5 → RatFunc k) (ξ : Fin 4 → Ω) : Prop :=
  LocalEquation (generator f) (ξ 0) (ξ 1) (ξ 2) (ξ 3) (ξ 0 + 1) (ξ 1 + 1) (ξ 2 + 1) (ξ 3 + 1)

/-- The matrix equation is the fourteen scalar equations between the entries. -/
theorem realizesAt_iff (f : Fin 5 → RatFunc k) (ξ : Fin 4 → Ω) :
    RealizesAt f ξ ↔ CorrA (vals f (ξ 0)) (vals f (ξ 1)) (vals f (ξ 2)) (vals f (ξ 3))
      (vals f (ξ 0 + 1)) (vals f (ξ 1 + 1)) (vals f (ξ 2 + 1)) (vals f (ξ 3 + 1)) :=
  localEquation_shapeA_iff _ _ _ _ _ _ _ _

/-- The fourteen equations are preserved and reflected by injective ring maps. -/
theorem corrA_map_iff {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (hφ : Function.Injective φ) (x y z t u v w r : Fin 5 → R) :
    CorrA (fun i ↦ φ (x i)) (fun i ↦ φ (y i)) (fun i ↦ φ (z i)) (fun i ↦ φ (t i))
      (fun i ↦ φ (u i)) (fun i ↦ φ (v i)) (fun i ↦ φ (w i)) (fun i ↦ φ (r i)) ↔
      CorrA x y z t u v w r := by
  simp only [CorrA, ← map_mul, ← map_add, hφ.eq_iff]

/-- The local equation holds at an input if and only if it holds at its image under an algebra
map of fields. -/
theorem realizesAt_map_iff {Ω' : Type*} [Field Ω'] [Algebra k Ω'] (θ : Ω →ₐ[k] Ω')
    (f : Fin 5 → RatFunc k) (ξ : Fin 4 → Ω) :
    RealizesAt f (fun j ↦ θ (ξ j)) ↔ RealizesAt f ξ := by
  have e : ∀ g, vals f (θ g) = fun i ↦ (θ : Ω →+* Ω') (vals f g i) :=
    fun g ↦ funext fun i ↦ ev_map θ g (f i)
  have e1 : ∀ g, θ g + 1 = θ (g + 1) := fun g ↦ by rw [map_add, map_one]
  rw [realizesAt_iff, realizesAt_iff, ← corrA_map_iff (θ : Ω →+* Ω') θ.toRingHom.injective]
  simp only [e1, e]

/-- The field `k(x, y, z, t)` of rational functions in the four input coordinates. -/
abbrev InputField (k : Type*) [Field k] : Type _ := FractionRing (MvPolynomial (Fin 4) k)

/-- The tautological input `(x, y, z, t)`, whose coordinates are the four coordinate
functions. -/
noncomputable def coord (k : Type*) [Field k] (j : Fin 4) : InputField k :=
  algebraMap (MvPolynomial (Fin 4) k) (InputField k) (MvPolynomial.X j)

theorem algebraicIndependent_coord (k : Type*) [Field k] : AlgebraicIndependent k (coord k) :=
  (MvPolynomial.algebraicIndependent_X (Fin 4) k).map'
    (f := IsScalarTower.toAlgHom k (MvPolynomial (Fin 4) k) (InputField k))
    (IsFractionRing.injective _ _)

/-- Substitution of an algebraically independent input into rational functions of the four
input coordinates. -/
noncomputable def inputSubst (ξ : Fin 4 → Ω) (hξ : AlgebraicIndependent k ξ) :
    InputField k →ₐ[k] Ω :=
  IsFractionRing.liftAlgHom (g := MvPolynomial.aeval ξ) hξ

theorem inputSubst_coord (ξ : Fin 4 → Ω) (hξ : AlgebraicIndependent k ξ) (j : Fin 4) :
    inputSubst ξ hξ (coord k j) = ξ j :=
  (IsFractionRing.lift_algebraMap (K := InputField k)
    (g := (MvPolynomial.aeval ξ : MvPolynomial (Fin 4) k →ₐ[k] Ω).toRingHom) hξ
    (MvPolynomial.X j)).trans (MvPolynomial.aeval_X ξ j)

/-- **One generic input is as good as another.** The local equation at an input with
algebraically independent coordinates is the identity of rational functions in
`k(x, y, z, t)`. -/
theorem realizesAt_iff_coord {ξ : Fin 4 → Ω} (hξ : AlgebraicIndependent k ξ)
    (f : Fin 5 → RatFunc k) : RealizesAt f ξ ↔ RealizesAt f (coord k) := by
  have e : (fun j ↦ inputSubst ξ hξ (coord k j)) = ξ := funext (inputSubst_coord ξ hξ)
  rw [← realizesAt_map_iff (inputSubst ξ hξ) f (coord k), e]

end Realization

section Core

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- Adding constants to an algebraically independent family keeps it algebraically
independent. -/
theorem algebraicIndependent_add_algebraMap {ι : Type*} {ξ : ι → Ω}
    (hξ : AlgebraicIndependent k ξ) (c : ι → k) :
    AlgebraicIndependent k fun j ↦ ξ j + algebraMap k Ω (c j) := by
  let τ : (ι → k) → MvPolynomial ι k →ₐ[k] MvPolynomial ι k := fun c ↦
    MvPolynomial.aeval fun j ↦ MvPolynomial.X j + MvPolynomial.C (c j)
  have hτ : (τ (-c)).comp (τ c) = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [τ]
  have hinj : Function.Injective (τ c) :=
    Function.LeftInverse.injective (g := τ (-c)) fun p ↦ DFunLike.congr_fun hτ p
  have hcomp : MvPolynomial.aeval (fun j ↦ ξ j + algebraMap k Ω (c j)) =
      (MvPolynomial.aeval ξ).comp (τ c) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [τ]
  rw [algebraicIndependent_iff_injective_aeval, hcomp]
  exact (algebraicIndependent_iff_injective_aeval.mp hξ).comp hinj

variable {ξ : Fin 4 → Ω}

/-- The five entries, translated by `c`, at the `j`-th coordinate of a generic input:
`shifted hξ f j c i` is `fᵢ(ξⱼ + c)`. -/
noncomputable def shifted (hξ : AlgebraicIndependent k ξ) (f : Fin 5 → RatFunc k) (j : Fin 4)
    (c : k) : Fin 5 → Ω :=
  fun i ↦ subst (ξ j) (hξ.transcendental j) (shift c (f i))

theorem vals_add (hξ : AlgebraicIndependent k ξ) (f : Fin 5 → RatFunc k) (j : Fin 4) (c : k) :
    vals f (ξ j + algebraMap k Ω c) = shifted hξ f j c :=
  funext fun i ↦ ev_add (hξ.transcendental j) c (f i)

theorem vals_add_one (hξ : AlgebraicIndependent k ξ) (f : Fin 5 → RatFunc k) (j : Fin 4)
    (c : k) : vals f (ξ j + algebraMap k Ω c + 1) = shifted hξ f j (c + 1) := by
  rw [← vals_add, map_add, map_one, add_assoc]

theorem shifted_ne_zero (hξ : AlgebraicIndependent k ξ) {f : Fin 5 → RatFunc k} {i : Fin 5}
    (hf : f i ≠ 0) (j : Fin 4) (c : k) : shifted hξ f j c i ≠ 0 :=
  (map_ne_zero _).mpr ((map_ne_zero _).mpr hf)

theorem shifted_eq_iff (hξ : AlgebraicIndependent k ξ) (f : Fin 5 → RatFunc k) (j : Fin 4)
    (c : k) (i : Fin 5) : shifted hξ f j c i = shifted hξ f j 0 i ↔ shift c (f i) = f i := by
  simp only [shifted, shift_zero, AlgHom.id_apply]
  exact (subst_injective _ _).eq_iff

/-- **Substitution of generic inputs.** If the local equation holds at one generic input, the
fourteen equations hold at every input obtained from it by permuting its coordinates and adding
constants: `x = ξ_{π 0} + c₀`, `y = ξ_{π 1} + c₁`, `z = ξ_{π 2} + c₂`, `t = ξ_{π 3} + c₃`. Every
label of such an input is transcendental, so no entry is evaluated at a pole. -/
theorem corrA_shifted (hξ : AlgebraicIndependent k ξ) {f : Fin 5 → RatFunc k}
    (h : RealizesAt f ξ) (π : Fin 4 → Fin 4) (hπ : Function.Injective π) (c : Fin 4 → k) :
    CorrA (shifted hξ f (π 0) (c 0)) (shifted hξ f (π 1) (c 1)) (shifted hξ f (π 2) (c 2))
      (shifted hξ f (π 3) (c 3)) (shifted hξ f (π 0) (c 0 + 1)) (shifted hξ f (π 1) (c 1 + 1))
      (shifted hξ f (π 2) (c 2 + 1)) (shifted hξ f (π 3) (c 3 + 1)) := by
  have hq : AlgebraicIndependent k fun j ↦ ξ (π j) + algebraMap k Ω (c j) :=
    algebraicIndependent_add_algebraMap (hξ.comp π hπ) c
  have h' := (realizesAt_iff_coord hq f).mpr ((realizesAt_iff_coord hξ f).mp h)
  rw [realizesAt_iff] at h'
  simpa only [vals_add hξ, vals_add_one hξ] using h'

/-- `corrA_shifted` with the permutation and the constants written out. -/
theorem corrA_shifted' (hξ : AlgebraicIndependent k ξ) {f : Fin 5 → RatFunc k}
    (h : RealizesAt f ξ) (i₀ i₁ i₂ i₃ : Fin 4) (hπ : Function.Injective ![i₀, i₁, i₂, i₃])
    (c₀ c₁ c₂ c₃ : k) :
    CorrA (shifted hξ f i₀ c₀) (shifted hξ f i₁ c₁) (shifted hξ f i₂ c₂) (shifted hξ f i₃ c₃)
      (shifted hξ f i₀ (c₀ + 1)) (shifted hξ f i₁ (c₁ + 1)) (shifted hξ f i₂ (c₂ + 1))
      (shifted hξ f i₃ (c₃ + 1)) :=
  corrA_shifted hξ h ![i₀, i₁, i₂, i₃] hπ ![c₀, c₁, c₂, c₃]

/-- `corrA_shifted` for a permutation of the coordinates of the generic input. -/
theorem corrA_perm (hξ : AlgebraicIndependent k ξ) {f : Fin 5 → RatFunc k}
    (h : RealizesAt f ξ) (i₀ i₁ i₂ i₃ : Fin 4) (hπ : Function.Injective ![i₀, i₁, i₂, i₃]) :
    CorrA (shifted hξ f i₀ 0) (shifted hξ f i₁ 0) (shifted hξ f i₂ 0) (shifted hξ f i₃ 0)
      (shifted hξ f i₀ 1) (shifted hξ f i₁ 1) (shifted hξ f i₂ 1) (shifted hξ f i₃ 1) := by
  simpa only [zero_add] using corrA_shifted' hξ h i₀ i₁ i₂ i₃ hπ 0 0 0 0

/-- Three pairwise product relations between three nonzero pairs force equal squares. -/
theorem mul_self_eq_of_pair_products {E : Type*} [Field E] {p p' q q' s s' : E}
    (hpq : p' * q' = p * q) (hps : p' * s' = p * s) (hqs : q' * s' = q * s)
    (hp : p ≠ 0) (hs : s ≠ 0) : q' * q' = q * q := by
  apply mul_right_cancel₀ (mul_ne_zero hp hs)
  linear_combination (-(q' * q')) * hps + (q' * s') * hpq + (p * q) * hqs

/-- An entry whose translate by one preserves the pairwise products at three independent labels
is fixed by that translation up to sign. -/
theorem shift_one_eq_or_neg_of_pairs (hξ : AlgebraicIndependent k ξ) {f : Fin 5 → RatFunc k}
    (i : Fin 5)
    (h10 : shifted hξ f 1 1 i * shifted hξ f 0 1 i = shifted hξ f 1 0 i * shifted hξ f 0 0 i)
    (h12 : shifted hξ f 1 1 i * shifted hξ f 2 1 i = shifted hξ f 1 0 i * shifted hξ f 2 0 i)
    (h02 : shifted hξ f 0 1 i * shifted hξ f 2 1 i = shifted hξ f 0 0 i * shifted hξ f 2 0 i) :
    shift 1 (f i) = f i ∨ shift 1 (f i) = -f i := by
  by_cases hf : f i = 0
  · left
    rw [hf, map_zero]
  have hsq := mul_self_eq_of_pair_products h10 h12 h02 (shifted_ne_zero hξ hf 1 0)
    (shifted_ne_zero hξ hf 2 0)
  have key : shift 1 (f i) * shift 1 (f i) = f i * f i := by
    apply subst_injective (ξ 0) (hξ.transcendental 0)
    rw [map_mul, map_mul]
    simpa only [shifted, shift_zero, AlgHom.id_apply] using hsq
  exact mul_self_eq_mul_self_iff.mp key

/-- **The diagonal entries.** For a family satisfying the local equation at a generic input,
translation by one fixes each of `a`, `d`, `e` up to sign. -/
theorem shift_one_eq_or_neg (hξ : AlgebraicIndependent k ξ) {f : Fin 5 → RatFunc k}
    (h : RealizesAt f ξ) :
    (shift 1 (f 0) = f 0 ∨ shift 1 (f 0) = -f 0) ∧
    (shift 1 (f 3) = f 3 ∨ shift 1 (f 3) = -f 3) ∧
    (shift 1 (f 4) = f 4 ∨ shift 1 (f 4) = -f 4) := by
  refine ⟨?_, ?_, ?_⟩
  · -- `a(x+1) a(y+1) = a(x) a(y)`, at `(x, y) = (ξ₁, ξ₀), (ξ₁, ξ₂), (ξ₀, ξ₂)`.
    exact shift_one_eq_or_neg_of_pairs hξ 0
      (corrA_perm hξ h 1 0 2 3 (by decide)).1
      (corrA_perm hξ h 1 2 0 3 (by decide)).1
      (corrA_perm hξ h 0 2 1 3 (by decide)).1
  · -- `d(y+1) d(z+1) = d(y) d(z)`, at `(y, z) = (ξ₁, ξ₀), (ξ₁, ξ₂), (ξ₀, ξ₂)`.
    exact shift_one_eq_or_neg_of_pairs hξ 3
      (corrA_perm hξ h 2 1 0 3 (by decide)).2.2.2.2.2.2.2.2.2.2.1
      (corrA_perm hξ h 0 1 2 3 (by decide)).2.2.2.2.2.2.2.2.2.2.1
      (corrA_perm hξ h 1 0 2 3 (by decide)).2.2.2.2.2.2.2.2.2.2.1
  · -- `e(t+1) e(z+1) = e(t) e(z)`, at `(t, z) = (ξ₁, ξ₀), (ξ₁, ξ₂), (ξ₀, ξ₂)`.
    exact shift_one_eq_or_neg_of_pairs hξ 4
      (corrA_perm hξ h 2 3 0 1 (by decide)).2.2.2.2.2.2.2.2.2.2.2.2.2
      (corrA_perm hξ h 0 3 2 1 (by decide)).2.2.2.2.2.2.2.2.2.2.2.2.2
      (corrA_perm hξ h 1 3 2 0 (by decide)).2.2.2.2.2.2.2.2.2.2.2.2.2

/-- **The off-diagonal entries.** For a family satisfying the local equation at a generic
input, every translation fixing the upper-left entry `a` fixes `b` and `c`. -/
theorem shift_offDiagonal (hξ : AlgebraicIndependent k ξ) {f : Fin 5 → RatFunc k}
    (h : RealizesAt f ξ) {c : k} (ha : shift c (f 0) = f 0) :
    shift c (f 1) = f 1 ∧ shift c (f 2) = f 2 := by
  have ha' : shifted hξ f 0 c 0 = shifted hξ f 0 0 0 := (shifted_eq_iff hξ f 0 c 0).mpr ha
  constructor
  · -- `b(x+1) b(z+1) + a(x+1) b(y+1) d(z+1) = b(y)`, at `x = ξ₀ + c - 1` and at `x = ξ₀ - 1`.
    by_cases hb : f 1 = 0
    · rw [hb, map_zero]
    have h1 := (corrA_shifted' hξ h 0 1 2 3 (by decide) (c - 1) 0 0 0).2.2.1
    have h2 := (corrA_shifted' hξ h 0 1 2 3 (by decide) (-1) 0 0 0).2.2.1
    rw [sub_add_cancel] at h1
    rw [neg_add_cancel] at h2
    refine (shifted_eq_iff hξ f 0 c 1).mp (mul_right_cancel₀ (shifted_ne_zero hξ hb 2 (0 + 1)) ?_)
    linear_combination h1 - h2 -
      (shifted hξ f 1 (0 + 1) 1 * shifted hξ f 2 (0 + 1) 3) * ha'
  · -- `c(y+1) = c(x) c(z) + a(x) c(y) d(z)`, at `x = ξ₀ + c` and at `x = ξ₀`.
    by_cases hc : f 2 = 0
    · rw [hc, map_zero]
    have h1 := (corrA_shifted' hξ h 0 1 2 3 (by decide) c 0 0 0).2.2.2.2.2.2.2.2.1
    have h2 := (corrA_shifted' hξ h 0 1 2 3 (by decide) 0 0 0 0).2.2.2.2.2.2.2.2.1
    refine (shifted_eq_iff hξ f 0 c 2).mp (mul_right_cancel₀ (shifted_ne_zero hξ hc 2 0) ?_)
    linear_combination h2 - h1 - (shifted hξ f 1 0 2 * shifted hξ f 2 0 3) * ha'

/-- **Rational period two.** If five rational functions satisfy the shape-A local equation of
the translation map at a generic input, each of them is invariant under `T ↦ T + 2`. This holds
over every field; zero entries and singular generators are allowed. -/
theorem period_two_of_realizesAt (hξ : AlgebraicIndependent k ξ) {f : Fin 5 → RatFunc k}
    (h : RealizesAt f ξ) (i : Fin 5) : shift 2 (f i) = f i := by
  have two : ∀ {F : RatFunc k}, shift 1 F = F ∨ shift 1 F = -F → shift 2 F = F := by
    intro F hF
    rw [← one_add_one_eq_two, ← shift_shift]
    rcases hF with hF | hF
    · rw [hF, hF]
    · rw [hF, map_neg, hF, neg_neg]
  obtain ⟨h0, h3, h4⟩ := shift_one_eq_or_neg hξ h
  obtain ⟨h1, h2⟩ := shift_offDiagonal hξ h (two h0)
  exact SelectedDGenericShapeA.forall_fin5 (P := fun i ↦ shift 2 (f i) = f i)
    (two h0) h1 h2 (two h3) (two h4) i

/-- **Period one in characteristic two.** Over a field in which `2 = 0`, the entries are
invariant under `T ↦ T + 1`. -/
theorem period_one_of_two_eq_zero (h2 : (2 : k) = 0) (hξ : AlgebraicIndependent k ξ)
    {f : Fin 5 → RatFunc k} (h : RealizesAt f ξ) (i : Fin 5) : shift 1 (f i) = f i := by
  have h2' : (2 : RatFunc k) = 0 := by
    have h3 := congrArg (algebraMap k (RatFunc k)) h2
    rwa [map_ofNat, map_zero] at h3
  have one : ∀ {F : RatFunc k}, shift 1 F = F ∨ shift 1 F = -F → shift 1 F = F := by
    rintro F (hF | hF)
    · exact hF
    · rw [hF, neg_eq_iff_add_eq_zero, ← two_mul, h2', zero_mul]
  obtain ⟨h0, h3, h4⟩ := shift_one_eq_or_neg hξ h
  obtain ⟨h1, h2⟩ := shift_offDiagonal hξ h (one h0)
  exact SelectedDGenericShapeA.forall_fin5 (P := fun i ↦ shift 1 (f i) = f i)
    (one h0) h1 h2 (one h3) (one h4) i

end Core

section Obstruction

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {ξ : Fin 4 → Ω}

/-- **`L(T + 2) = L(T)` in `Mat₃(k(T))`.** The generator of a family satisfying the local
equation at a generic input is invariant under `T ↦ T + 2`, over every field. -/
theorem shapeA_period_two (hξ : AlgebraicIndependent k ξ) {f : Fin 5 → RatFunc k}
    (h : RealizesAt f ξ) : (shapeA f).map (shift 2) = shapeA f := by
  have hp := period_two_of_realizesAt hξ h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shapeA, hp]

/-- **Not birational, by the automorphism `T ↦ T + 2`.** Over a field in which `2 ≠ 0`, the
entries of a shape-A family satisfying the local equation of the translation map at a generic
input do not generate the field of rational functions of the label: `k(a, b, c, d, e) ≠ k(T)`.
The automorphism `T ↦ T + 2` fixes the five entries and moves `T`. -/
theorem adjoin_ne_top_of_two_ne_zero (h2 : (2 : k) ≠ 0) (hξ : AlgebraicIndependent k ξ)
    {f : Fin 5 → RatFunc k} (h : RealizesAt f ξ) :
    IntermediateField.adjoin k (Set.range f) ≠ ⊤ :=
  adjoin_ne_top_of_shift_fixed h2 (by
    rintro _ ⟨i, rfl⟩
    exact period_two_of_realizesAt hξ h i)

/-- **Not birational, over every field.** In characteristic two the automorphism `T ↦ T + 2` is
the identity, and `T ↦ T + 1` takes its place. -/
theorem adjoin_ne_top_of_realizesAt (hξ : AlgebraicIndependent k ξ) {f : Fin 5 → RatFunc k}
    (h : RealizesAt f ξ) : IntermediateField.adjoin k (Set.range f) ≠ ⊤ := by
  by_cases h2 : (2 : k) = 0
  · exact adjoin_ne_top_of_shift_fixed one_ne_zero (by
      rintro _ ⟨i, rfl⟩
      exact period_one_of_two_eq_zero h2 hξ h i)
  · exact adjoin_ne_top_of_two_ne_zero h2 hξ h

/-- **Constant in characteristic zero.** Over a field of characteristic zero, every entry of a
shape-A family satisfying the local equation of the translation map at a generic input is a
constant. The characteristic hypothesis cannot be dropped: see `realizesAt_frobenius`. -/
theorem eq_C_of_realizesAt [CharZero k] (hξ : AlgebraicIndependent k ξ)
    {f : Fin 5 → RatFunc k} (h : RealizesAt f ξ) (i : Fin 5) : ∃ a : k, f i = RatFunc.C a :=
  eq_C_of_shift_eq two_ne_zero (period_two_of_realizesAt hξ h i)

/-- In characteristic zero the entries generate only the constants: `k(a, b, c, d, e) = k`. In
particular the family is not generically finite onto its image. -/
theorem adjoin_eq_bot_of_realizesAt [CharZero k] (hξ : AlgebraicIndependent k ξ)
    {f : Fin 5 → RatFunc k} (h : RealizesAt f ξ) :
    IntermediateField.adjoin k (Set.range f) = ⊥ := by
  rw [IntermediateField.adjoin_eq_bot_iff]
  rintro _ ⟨i, rfl⟩
  obtain ⟨a, ha⟩ := eq_C_of_realizesAt hξ h i
  rw [ha]
  exact IntermediateField.mem_bot.mpr ⟨a, (RatFunc.algebraMap_eq_C (K := k)) ▸ rfl⟩

/-- **Period one, over every field.** The entries of a shape-A family satisfying the local
equation of the translation map at a generic input are invariant under `T ↦ T + 1`. In
characteristic zero they are constant; in characteristic two this is
`period_one_of_two_eq_zero`; in odd characteristic `p` the translation by one is the
`(p + 1) / 2`-th power of the translation by two. -/
theorem period_one_of_realizesAt (hξ : AlgebraicIndependent k ξ) {f : Fin 5 → RatFunc k}
    (h : RealizesAt f ξ) (i : Fin 5) : shift 1 (f i) = f i := by
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases Nat.eq_zero_or_pos p with rfl | hpos
  · have : CharZero k := CharP.charP_to_charZero k
    obtain ⟨a, ha⟩ := eq_C_of_realizesAt hξ h i
    rw [ha, ← RatFunc.algebraMap_eq_C, AlgHom.commutes]
  by_cases h2 : (2 : k) = 0
  · exact period_one_of_two_eq_zero h2 hξ h i
  have hn : ∀ n : ℕ, shift ((n : k) * 2) (f i) = f i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : ((n + 1 : ℕ) : k) * 2 = 2 + (n : k) * 2 := by push_cast; ring
      rw [e, ← shift_shift, ih, period_two_of_realizesAt hξ h i]
  have hodd : p % 2 = 1 := by
    by_contra hcon
    obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero (show p % 2 = 0 by omega)
    have h0 : ((2 * m : ℕ) : k) = 0 := CharP.cast_eq_zero k (2 * m)
    rw [Nat.cast_mul, Nat.cast_ofNat] at h0
    have hm : (m : k) = 0 := (mul_eq_zero.mp h0).resolve_left h2
    have hle := Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff k (2 * m) m).mp hm)
    omega
  have hone : (((p + 1) / 2 : ℕ) : k) * 2 = 1 := by
    have e : (p + 1) / 2 * 2 = p + 1 := by omega
    have h3 : (((p + 1) / 2 * 2 : ℕ) : k) = ((p + 1 : ℕ) : k) := by rw [e]
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, CharP.cast_eq_zero k p, zero_add,
      Nat.cast_one] at h3
    exact h3
  rw [← hone]
  exact hn _

/-- **Translation has no birational shape-A generator when `2 ≠ 0`.** Over a field `k` in which
`2 ≠ 0` there are no five rational functions `a, b, c, d, e` of one label `T` which satisfy the
shape-A local equation of `S(x, y, z, t) = (x + 1, y + 1, z + 1, t + 1)` as an identity of
rational functions in `k(x, y, z, t)`, and which generate the field `k(T)`. -/
theorem not_exists_birational_shapeA_of_two_ne_zero (k : Type*) [Field k] (h2 : (2 : k) ≠ 0) :
    ¬ ∃ f : Fin 5 → RatFunc k,
      RealizesAt f (coord k) ∧ IntermediateField.adjoin k (Set.range f) = ⊤ := by
  rintro ⟨f, h, htop⟩
  exact adjoin_ne_top_of_two_ne_zero h2 (algebraicIndependent_coord k) h htop

/-- **Translation has no birational shape-A generator, over any field.** -/
theorem not_exists_birational_shapeA (k : Type*) [Field k] :
    ¬ ∃ f : Fin 5 → RatFunc k,
      RealizesAt f (coord k) ∧ IntermediateField.adjoin k (Set.range f) = ⊤ := by
  rintro ⟨f, h, htop⟩
  exact adjoin_ne_top_of_realizesAt (algebraicIndependent_coord k) h htop

/-- **Every rational shape-A family for translation is constant, in characteristic zero.** -/
theorem forall_eq_C_of_realizesAt_coord (k : Type*) [Field k] [CharZero k]
    {f : Fin 5 → RatFunc k} (h : RealizesAt f (coord k)) : ∀ i, ∃ a : k, f i = RatFunc.C a :=
  eq_C_of_realizesAt (algebraicIndependent_coord k) h

end Obstruction

section Controls

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {ξ : Fin 4 → Ω}

/-- At a generic input every label is transcendental, so the local equation is the fourteen
equations between substituted entries; no evaluation uses the zero convention. -/
theorem realizesAt_iff_subst (hξ : AlgebraicIndependent k ξ) (f : Fin 5 → RatFunc k) :
    RealizesAt f ξ ↔
      CorrA (fun i ↦ subst (ξ 0) (hξ.transcendental 0) (f i))
        (fun i ↦ subst (ξ 1) (hξ.transcendental 1) (f i))
        (fun i ↦ subst (ξ 2) (hξ.transcendental 2) (f i))
        (fun i ↦ subst (ξ 3) (hξ.transcendental 3) (f i))
        (fun i ↦ subst (ξ 0 + 1) (transcendental_add_one (hξ.transcendental 0)) (f i))
        (fun i ↦ subst (ξ 1 + 1) (transcendental_add_one (hξ.transcendental 1)) (f i))
        (fun i ↦ subst (ξ 2 + 1) (transcendental_add_one (hξ.transcendental 2)) (f i))
        (fun i ↦ subst (ξ 3 + 1) (transcendental_add_one (hξ.transcendental 3)) (f i)) := by
  rw [realizesAt_iff, vals_of_transcendental (hξ.transcendental 0),
    vals_of_transcendental (hξ.transcendental 1), vals_of_transcendental (hξ.transcendental 2),
    vals_of_transcendental (hξ.transcendental 3),
    vals_of_transcendental (transcendental_add_one (hξ.transcendental 0)),
    vals_of_transcendental (transcendental_add_one (hξ.transcendental 1)),
    vals_of_transcendental (transcendental_add_one (hξ.transcendental 2)),
    vals_of_transcendental (transcendental_add_one (hξ.transcendental 3))]

/-- **Local-existence control.** The constant identity-matrix family `(1, 0, 0, 1, 1)`
satisfies the local equation at every generic input, so the hypotheses of the obstruction are
satisfiable. -/
theorem realizesAt_identity (hξ : AlgebraicIndependent k ξ) :
    RealizesAt (![1, 0, 0, 1, 1] : Fin 5 → RatFunc k) ξ := by
  rw [realizesAt_iff_subst hξ]
  simp [CorrA]

/-- **Positive-characteristic control.** In characteristic `p` the family
`(T ^ p - T, 0, 0, 0, 0)` satisfies the local equation at every generic input. -/
theorem realizesAt_frobenius (p : ℕ) [Fact p.Prime] [CharP k p]
    (hξ : AlgebraicIndependent k ξ) :
    RealizesAt (![RatFunc.X ^ p - RatFunc.X, 0, 0, 0, 0] : Fin 5 → RatFunc k) ξ := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  rw [realizesAt_iff_subst hξ]
  simp [CorrA, add_pow_char]

/-- The entry `T ^ p - T` is not constant, so `eq_C_of_realizesAt` fails in characteristic
`p`. -/
theorem frobenius_ne_C {p : ℕ} (hp : 1 < p) (a : k) :
    (RatFunc.X ^ p - RatFunc.X : RatFunc k) ≠ RatFunc.C a := by
  intro ha
  have hpoly : (Polynomial.X ^ p - Polynomial.X - Polynomial.C a : Polynomial k) = 0 := by
    apply RatFunc.algebraMap_injective k
    rw [map_sub, map_sub, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ha, sub_self,
      map_zero]
  have hcoeff := congrArg (fun P : Polynomial k ↦ P.coeff p) hpoly
  simp [Polynomial.coeff_X, Polynomial.coeff_C, hp.ne, (Nat.zero_lt_of_lt hp).ne'] at hcoeff

/-- **Involution control.** For the different coordinatewise map
`(x, y, z, t) ↦ (-x, -y, -z, -t)`, the singular family `(T, 0, 0, 0, 0)` satisfies the local
equation at every generic input and is birational: its entries generate `k(T)`. An argument
excluding every coordinatewise map would therefore be wrong. -/
theorem negation_birational (hξ : AlgebraicIndependent k ξ) :
    LocalEquation (generator (![RatFunc.X, 0, 0, 0, 0] : Fin 5 → RatFunc k))
      (ξ 0) (ξ 1) (ξ 2) (ξ 3) (-ξ 0) (-ξ 1) (-ξ 2) (-ξ 3) ∧
    IntermediateField.adjoin k (Set.range (![RatFunc.X, 0, 0, 0, 0] : Fin 5 → RatFunc k)) = ⊤ := by
  constructor
  · refine (localEquation_shapeA_iff (vals _ (ξ 0)) (vals _ (ξ 1)) (vals _ (ξ 2)) (vals _ (ξ 3))
      (vals _ (-ξ 0)) (vals _ (-ξ 1)) (vals _ (-ξ 2)) (vals _ (-ξ 3))).mpr ?_
    rw [vals_of_transcendental (hξ.transcendental 0),
      vals_of_transcendental (hξ.transcendental 1), vals_of_transcendental (hξ.transcendental 2),
      vals_of_transcendental (hξ.transcendental 3),
      vals_of_transcendental (transcendental_neg (hξ.transcendental 0)),
      vals_of_transcendental (transcendental_neg (hξ.transcendental 1)),
      vals_of_transcendental (transcendental_neg (hξ.transcendental 2)),
      vals_of_transcendental (transcendental_neg (hξ.transcendental 3))]
    simp [CorrA]
  · refine top_le_iff.mp ?_
    rw [← RatFunc.adjoin_X]
    exact IntermediateField.adjoin.mono k _ _ (by rintro _ rfl; exact ⟨0, rfl⟩)

/-- The map of this file is the coordinatewise four-simplex map of `x ↦ x + 1`. -/
theorem realizesAt_iff_map (f : Fin 5 → RatFunc k) (ξ : Fin 4 → Ω) :
    RealizesAt f ξ ↔ LocalEquation (generator f) (ξ 0) (ξ 1) (ξ 2) (ξ 3)
      (CoordinatewiseFourSimplex.map (· + 1) (ξ 0, ξ 1, ξ 2, ξ 3)).1
      (CoordinatewiseFourSimplex.map (· + 1) (ξ 0, ξ 1, ξ 2, ξ 3)).2.1
      (CoordinatewiseFourSimplex.map (· + 1) (ξ 0, ξ 1, ξ 2, ξ 3)).2.2.1
      (CoordinatewiseFourSimplex.map (· + 1) (ξ 0, ξ 1, ξ 2, ξ 3)).2.2.2 :=
  Iff.rfl

/-- **Translation control.** Translation by one satisfies the full four-simplex equation on
every carrier, by the existing full-chart proof. -/
theorem translation_fourSimplex {R : Type*} [Add R] [One R] (q : FourSimplex.State R) :
    FourSimplex.leftPath (CoordinatewiseFourSimplex.map (· + (1 : R))) q =
      FourSimplex.rightPath (CoordinatewiseFourSimplex.map (· + (1 : R))) q :=
  CoordinatewiseFourSimplex.fourSimplex _ q

/-- **Translation control.** Over a field in which `2 ≠ 0`, for instance `ℂ`, translation by one
is strongly slaved in the accepted one-coordinate convention, satisfies the full four-simplex
equation, and has no faithful shape-A generator defined on the full chart. This is the existing
`CoordinatewiseFourSimplex.strong_counterexample`; its map `shift 1` is `x ↦ x + 1`. -/
theorem translation_fullChart (K E : Type*) [Field K] [Field E] (h2 : (2 : K) ≠ 0) :
    (∀ x : K, CoordinatewiseFourSimplex.shift (1 : K) x = x + 1) ∧
    Slaving.StronglySlavedFourth
      (CoordinatewiseFourSimplex.vectorMap (CoordinatewiseFourSimplex.shift (1 : K))) Set.univ ∧
    (∀ q, FourSimplex.leftPath
        (CoordinatewiseFourSimplex.vectorMap (CoordinatewiseFourSimplex.shift (1 : K))) q =
      FourSimplex.rightPath
        (CoordinatewiseFourSimplex.vectorMap (CoordinatewiseFourSimplex.shift (1 : K))) q) ∧
    ¬ ∃ L : (Fin 1 → K) → Fin 5 → E,
      Function.Injective (fun x ↦ shapeA (L x)) ∧
      ∀ x y z t, LocalEquation (fun x ↦ shapeA (L x)) x y z t
        (CoordinatewiseFourSimplex.vectorEquiv (CoordinatewiseFourSimplex.shift 1) x)
        (CoordinatewiseFourSimplex.vectorEquiv (CoordinatewiseFourSimplex.shift 1) y)
        (CoordinatewiseFourSimplex.vectorEquiv (CoordinatewiseFourSimplex.shift 1) z)
        (CoordinatewiseFourSimplex.vectorEquiv (CoordinatewiseFourSimplex.shift 1) t) :=
  ⟨fun _ ↦ rfl, CoordinatewiseFourSimplex.strong_counterexample 1
    (by rwa [one_add_one_eq_two])⟩

end Controls

end IntegrableSystems.Simplex.CoordinatewiseGenericShapeA
