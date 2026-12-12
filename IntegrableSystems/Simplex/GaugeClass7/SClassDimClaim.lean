module

public import IntegrableSystems.Simplex.GaugeClass7.TriCounterexample

/-!
# S-CLASS-DIM for polynomial families: the statement, and the residual group of `X_g`

S-CLASS-DIM (`atlas/data/conjectures.json`): over an algebraically closed field of characteristic
zero, for a shared family `A` on an irreducible label variety with birational local map `R`
satisfying the tetrahedron equation generically, the six-factor product is generically injective
on `X⁶` modulo the subgroup of the gauge torus `Gauge6` that preserves `A(X)` and commutes with
`R`.

`SClassDimClaim K n` is this statement for polynomial families on `𝔸ⁿ` (an irreducible label
variety), in the form of `SRigidOnlyIf`, with two weakenings of the conclusion, so that a
refutation of `SClassDimClaim` refutes the registered statement:

* the residual set is `ImagePreserving A`: the gauge elements `h` such that, for generic labels
  `x ∈ (𝔸ⁿ)⁶`, every block of `act6 h (A(x))` lies in `A(𝔸ⁿ)`. It contains every element that
  maps `A(𝔸ⁿ)⁶` into itself, in particular the registered subgroup (preserving `A(X)` and
  commuting with `R`); the commuting condition is dropped;
* "generically injective modulo the residual set" is read in its weakest form: there is a
  nonzero polynomial `D` on `(𝔸ⁿ)⁶` such that any two label tuples `x, y` with `D x ≠ 0`,
  `D y ≠ 0` and equal six-factor products have block tuples related by a residual element.

`imagePreserving_poly_eq_one`: for the family `polyBlock g` (`g ≠ 0`, infinite field) the residual
set is trivial: slot `0` moves only by a right diagonal `diag(p₀, p₁)`, and
`[[a, 0], [c, d]] · diag(α, β)` stays on `X_g` for generic `(t, d)` only if `α = β = 1`
(`eq_one_of_generically_right`); the slot walk `0, 1, 2, 3, 4` then kills all eight coordinates.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass7.Tri

open MvPolynomial Matrix
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.GaugeClass IntegrableSystems.Simplex.GaugeClass3
open IntegrableSystems.Simplex.TGL2Algebraic (Generically evalBlock tripleOf stateOf pairEquiv
  pairEquiv_apply)

variable {K : Type*} [Field K] {n : ℕ}

/-- The six blocks of a polynomial family at the labels `x ∈ (𝔸ⁿ)⁶`. -/
noncomputable def polyLabels (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) K))
    (x : Fin 6 × Fin n → K) : Blocks K :=
  fun i ↦ evalBlock A (stateOf x i)

theorem canonicalProduct_polyLabels (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) K))
    (x : Fin 6 × Fin n → K) :
    canonicalProduct (factor (evalBlock A)) (stateOf x) = prod6 (polyLabels A x) := rfl

/-- The residual gauge set of a polynomial family: gauge elements that map the blocks of generic
labels back into the image `A(𝔸ⁿ)`, blockwise. It contains every gauge element mapping
`A(𝔸ⁿ)⁶` into itself. -/
def ImagePreserving (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) K)) (h : Gauge6 K) :
    Prop :=
  Generically fun x : Fin 6 × Fin n → K ↦
    ∀ i, ∃ z : Fin n → K, act6 h (polyLabels A x) i = evalBlock A z

variable (K) in
/-- S-CLASS-DIM ('only if') for polynomial families on affine `n`-space: a family with nonzero
determinant whose local map is birational (generically one output `R` for each input and one
input `R'` for each output) and satisfies the tetrahedron equation generically has a six-factor
product that is generically injective modulo the residual set `ImagePreserving A`: off the zero
set of some nonzero polynomial `D`, equal products force block tuples in one residual orbit.
A candidate statement; false for `n = 2` in characteristic zero. -/
def SClassDimClaim (n : ℕ) : Prop :=
  ∀ (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) K))
    (R R' : Triple (Fin n → K) → Triple (Fin n → K)),
    A.det ≠ 0 →
    (Generically fun x : Fin 3 × Fin n → K ↦
      ∀ q', LocalEquation (evalBlock A) (tripleOf x) q' ↔ q' = R (tripleOf x)) →
    (Generically fun x : Fin 3 × Fin n → K ↦
      ∀ q, LocalEquation (evalBlock A) q (tripleOf x) ↔ q = R' (tripleOf x)) →
    (Generically fun x : Fin 6 × Fin n → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x)) →
    ∃ D : MvPolynomial (Fin 6 × Fin n) K, D ≠ 0 ∧
      ∀ x y : Fin 6 × Fin n → K, eval x D ≠ 0 → eval y D ≠ 0 →
        canonicalProduct (factor (evalBlock A)) (stateOf x) =
          canonicalProduct (factor (evalBlock A)) (stateOf y) →
        ∃ h : Gauge6 K, ImagePreserving A h ∧ polyLabels A y = act6 h (polyLabels A x)

/-! ### The residual set of `X_g` is trivial -/

/-- Over an infinite field, a polynomial vanishing generically is zero. -/
theorem eq_zero_of_generically {σ : Type*} [Infinite K] {E : MvPolynomial σ K}
    (h : Generically fun x : σ → K ↦ eval x E = 0) : E = 0 := by
  obtain ⟨D, hD, H⟩ := h
  have hED : E * D = 0 := MvPolynomial.funext fun x ↦ by
    rw [map_mul, map_zero]
    by_cases hx : eval x D = 0
    · rw [hx, mul_zero]
    · rw [H x hx, zero_mul]
  rcases mul_eq_zero.mp hED with h0 | h0
  · exact h0
  · exact absurd h0 hD

variable (g : K)

/-- A right diagonal keeping the block of `(t, d)` on `X_g` satisfies
`β (α − 1) d + g α (β − 1) t d = 0`. -/
theorem right_relation {α β t d : K} {z : Fin 2 → K}
    (h : block g (t, d) * dg α β = evalBlock (polyBlock g) z) :
    β * (α - 1) * d + g * α * (β - 1) * (t * d) = 0 := by
  rw [evalBlock_polyBlock] at h
  have e00 := congrFun (congrFun h 0) 0
  have e10 := congrFun (congrFun h 1) 0
  have e11 := congrFun (congrFun h 1) 1
  simp [block, dg, Matrix.mul_apply, Fin.sum_univ_two] at e00 e10 e11
  -- e00 : (1 + g t − (1 + g) t d) α = 1 + g z₀ − (1 + g) z₀ z₁, e10 : t d α = z₀ z₁, e11 : d β = z₁
  rw [← e11] at e00 e10
  linear_combination d * β * e00 + (-g + (1 + g) * d * β) * e10

variable [Infinite K]

/-- If `block (x k) · diag(α, β)` lies on `X_g` for generic labels, then `α = β = 1`. -/
theorem eq_one_of_generically_right (hg : g ≠ 0) (k : Fin 6) {α β : K} (hβ : β ≠ 0)
    (h : Generically fun x : Fin 6 × Fin 2 → K ↦
      ∃ z : Fin 2 → K, block g (x (k, 0), x (k, 1)) * dg α β = evalBlock (polyBlock g) z) :
    α = 1 ∧ β = 1 := by
  set E : MvPolynomial (Fin 6 × Fin 2) K :=
    C (β * (α - 1)) * X (k, 1) + C (g * α * (β - 1)) * (X (k, 0) * X (k, 1)) with hE
  have hE0 : E = 0 := eq_zero_of_generically (h.mono fun x ⟨z, hz⟩ ↦ by
    have := right_relation g hz
    simp only [hE, map_add, map_mul, eval_C, eval_X]
    linear_combination this)
  have h1 := congrArg (eval (fun j : Fin 6 × Fin 2 ↦ if j = (k, 1) then (1 : K) else 0)) hE0
  have h2 := congrArg (eval (fun _ : Fin 6 × Fin 2 ↦ (1 : K))) hE0
  simp [hE] at h1 h2
  have hα : α = 1 := by
    rcases h1 with h1 | h1
    · exact absurd h1 hβ
    · exact sub_eq_zero.mp h1
  subst hα
  refine ⟨rfl, ?_⟩
  simp at h2
  rcases h2 with h2 | h2
  · exact absurd h2 hg
  · exact sub_eq_zero.mp h2

omit [Infinite K] in
theorem polyLabels_poly (x : Fin 6 × Fin 2 → K) (i : Fin 6) :
    polyLabels (polyBlock g) x i = block g (x (i, 0), x (i, 1)) := by
  simp [polyLabels, evalBlock_polyBlock, stateOf]

/-- **The residual set of `X_g` is trivial**: for `g ≠ 0` over an infinite field, the only gauge
element mapping generic blocks of `polyBlock g` back into its image is the identity. -/
theorem imagePreserving_poly_eq_one (hg : g ≠ 0) {h : Gauge6 K}
    (hh : ImagePreserving (polyBlock g) h) : h = 1 := by
  obtain ⟨p, q⟩ := h
  have slot := fun (i : Fin 6) ↦ hh.mono fun x hx ↦ hx i
  simp only [act6, polyLabels_poly] at slot
  -- slot 0
  have h0 := eq_one_of_generically_right g hg 0 (Units.ne_zero _) (by simpa using slot 0)
  have hp0 : p 0 = 1 := Units.ext h0.1
  have hp1 : p 1 = 1 := Units.ext h0.2
  -- slot 1
  have h1 := eq_one_of_generically_right g hg 1 (Units.ne_zero _)
    (by simpa [hp0, dg_one_one] using slot 1)
  have hq0 : q 0 = 1 := Units.ext h1.1
  have hp2 : p 2 = 1 := Units.ext h1.2
  -- slot 2
  have h2 := eq_one_of_generically_right g hg 2 (Units.ne_zero _)
    (by simpa [hp1, hp2, dg_one_one] using slot 2)
  have hq1 : q 1 = 1 := Units.ext h2.1
  have hq2 : q 2 = 1 := Units.ext h2.2
  -- slot 3
  have h3 := eq_one_of_generically_right g hg 3 (Units.ne_zero _)
    (by simpa [hq0, dg_one_one] using slot 3)
  have hp3 : p 3 = 1 := Units.ext h3.2
  -- slot 4
  have h4 := eq_one_of_generically_right g hg 4 (Units.ne_zero _)
    (by simpa [hq1, hp3, dg_one_one] using slot 4)
  have hq3 : q 3 = 1 := Units.ext h4.2
  refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_) <;> fin_cases r <;>
    simp [hp0, hp1, hp2, hp3, hq0, hq1, hq2, hq3]

end IntegrableSystems.Simplex.GaugeClass7.Tri
