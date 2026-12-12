module

public import IntegrableSystems.Simplex.GaugeClass7.SClassDimClaim

/-!
# S-CLASS-DIM is false: the six-factor product of `X_g` is not generically injective

For the family `polyBlock g = [[1 + g t − (1 + g) t d, 0], [t d, d]]` on `𝔸²` (image `X_g`), a
gauged block `diag(u₁, u₂) · block(t, d) · diag(1/a, 1/b)` is again a block exactly when
`u₁ A + (1 + g) u₂ t d = a + g t b` with `A = 1 + g t − (1 + g) t d` (`block_gauge`). In the
reciprocal coordinates `P_r = 1/p_r`, `Q_r = 1/q_r` of the gauge torus the six slot conditions are
therefore affine-linear:

    slot 0:  A₀ + e₀ = P₀ + G₀ P₁          slot 3:  Q₀ A₃ + e₃ = 1 + G₃ P₃
    slot 1:  P₀ A₁ + e₁ = Q₀ + G₁ P₂       slot 4:  Q₁ A₄ + P₃ e₄ = 1 + G₄ Q₃
    slot 2:  P₁ A₂ + P₂ e₂ = Q₁ + G₂ Q₂    slot 5:  Q₂ A₅ + Q₃ e₅ = 1 + G₅

(`Gᵢ = g tᵢ`, `eᵢ = (1 + g) tᵢ dᵢ`). Six equations on eight unknowns: for each label tuple the
gauge elements keeping all six blocks on `X_g` form (an open part of) an affine plane through the
identity, so the fibres of the six-factor product have dimension at least two, as the dimension
count `12 − 10` predicts. The explicit polynomial kernel vector `(vP₀, …, vP₃, vQ₀, vQ₁, 0, 0)`
gives the line `P = 1 + s vP`, `Q = 1 + s vQ` (`gaugeOf`, `act6_gaugeOf`): for every `s` with
nonzero reciprocals, `act6 (gaugeOf …) (A(x)) = A(yOf x s)` for explicit new labels `yOf x s`
rational in `(x, s)`, with `yOf x 0 = x`.

`exists_fibre_pair`: for every nonzero polynomial `D` on `(𝔸²)⁶` there are labels `x` and `y` with
`D x ≠ 0`, `D y ≠ 0`, equal six-factor products and different blocks. The proof works on
`(x, s)`-space: `D ∘ yOf` is rational near `(x₀, 0)` and equals `D x₀ ≠ 0` there
(`rationalAt_eval`), and `s · t₀ · d₀ · vP₀ ≠ 0` is a nonzero polynomial condition.

`sClassDim_counterexample`, `not_sClassDimClaim_two`: with `imagePreserving_poly_eq_one` (the
residual set is trivial) this refutes `SClassDimClaim K 2` over every field of characteristic zero.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass7.Tri

open MvPolynomial Matrix
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.GaugeClass IntegrableSystems.Simplex.GaugeClass3
open IntegrableSystems.Simplex.TGL2Algebraic (Generically NearAt RationalAt evalBlock tripleOf
  stateOf pairEquiv pairEquiv_apply)

variable {K : Type*} [Field K] (g : K)

/-- A gauged block is a block when the reciprocal slot condition holds. -/
theorem block_gauge {u₁ u₂ a b t d : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : u₁ * (1 + g * t - (1 + g) * t * d) + (1 + g) * u₂ * (t * d) = a + g * t * b) :
    dg u₁ u₂ * block g (t, d) * dg a⁻¹ b⁻¹ = block g (b / a * t, u₂ / b * d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block, dg, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp
    linear_combination h
  · field_simp
  · field_simp

/-! ### The kernel line of the slot conditions -/

section Line

variable (x : Fin 6 × Fin 2 → K) (s : K)

/-- `Aᵢ = 1 + g tᵢ − (1 + g) tᵢ dᵢ`. -/
def cA (i : Fin 6) : K := 1 + g * x (i, 0) - (1 + g) * x (i, 0) * x (i, 1)
/-- `Gᵢ = g tᵢ`. -/
def cG (i : Fin 6) : K := g * x (i, 0)
/-- `eᵢ = (1 + g) tᵢ dᵢ`. -/
def cE (i : Fin 6) : K := (1 + g) * x (i, 0) * x (i, 1)
/-- `W = A₁ G₀ e₂ − G₁ A₂`. -/
def cW : K := cA g x 1 * cG g x 0 * cE g x 2 - cG g x 1 * cA g x 2

/-- Kernel vector, coordinate `P₁`. -/
def vP1 : K := cE g x 4 * cA g x 3 * cG g x 1 - cG g x 3 * cA g x 4 * cE g x 2
/-- Kernel vector, coordinate `P₀`. -/
def vP0 : K := -(cG g x 0 * vP1 g x)
/-- Kernel vector, coordinate `P₂`. -/
def vP2 : K := cG g x 3 * cA g x 4 * cA g x 2 - cE g x 4 * cA g x 3 * cA g x 1 * cG g x 0
/-- Kernel vector, coordinate `P₃`. -/
def vP3 : K := cA g x 3 * cA g x 4 * cW g x
/-- Kernel vector, coordinate `Q₀`. -/
def vQ0 : K := cG g x 3 * cA g x 4 * cW g x
/-- Kernel vector, coordinate `Q₁`. -/
def vQ1 : K := -(cE g x 4 * cA g x 3 * cW g x)

/-- Reciprocal `P₀ = 1 + s vP₀`. -/
def rP0 : K := 1 + s * vP0 g x
/-- Reciprocal `P₁ = 1 + s vP₁`. -/
def rP1 : K := 1 + s * vP1 g x
/-- Reciprocal `P₂ = 1 + s vP₂`. -/
def rP2 : K := 1 + s * vP2 g x
/-- Reciprocal `P₃ = 1 + s vP₃`. -/
def rP3 : K := 1 + s * vP3 g x
/-- Reciprocal `Q₀ = 1 + s vQ₀`. -/
def rQ0 : K := 1 + s * vQ0 g x
/-- Reciprocal `Q₁ = 1 + s vQ₁`. -/
def rQ1 : K := 1 + s * vQ1 g x

theorem slot0_cond : 1 * (1 + g * x (0, 0) - (1 + g) * x (0, 0) * x (0, 1)) +
    (1 + g) * 1 * (x (0, 0) * x (0, 1)) = rP0 g x s + g * x (0, 0) * rP1 g x s := by
  simp only [rP0, rP1, vP0, vP1, cA, cG, cE]; ring

theorem slot1_cond : rP0 g x s * (1 + g * x (1, 0) - (1 + g) * x (1, 0) * x (1, 1)) +
    (1 + g) * 1 * (x (1, 0) * x (1, 1)) = rQ0 g x s + g * x (1, 0) * rP2 g x s := by
  simp only [rP0, rQ0, rP2, vP0, vP1, vP2, vQ0, cW, cA, cG, cE]; ring

theorem slot2_cond : rP1 g x s * (1 + g * x (2, 0) - (1 + g) * x (2, 0) * x (2, 1)) +
    (1 + g) * rP2 g x s * (x (2, 0) * x (2, 1)) = rQ1 g x s + g * x (2, 0) * 1 := by
  simp only [rP1, rP2, rQ1, vP1, vP2, vQ1, cW, cA, cG, cE]; ring

theorem slot3_cond : rQ0 g x s * (1 + g * x (3, 0) - (1 + g) * x (3, 0) * x (3, 1)) +
    (1 + g) * 1 * (x (3, 0) * x (3, 1)) = 1 + g * x (3, 0) * rP3 g x s := by
  simp only [rQ0, rP3, vQ0, vP3, cW, cA, cG, cE]; ring

theorem slot4_cond : rQ1 g x s * (1 + g * x (4, 0) - (1 + g) * x (4, 0) * x (4, 1)) +
    (1 + g) * rP3 g x s * (x (4, 0) * x (4, 1)) = 1 + g * x (4, 0) * 1 := by
  simp only [rQ1, rP3, vQ1, vP3, cW, cA, cG, cE]; ring

/-- The new labels: slot `i` of `act6 (gaugeOf …)` applied to `A(x)` is the block of
`yOf x s (i, ·)`. -/
def yOf : Fin 6 × Fin 2 → K := fun k ↦
  (![![rP1 g x s / rP0 g x s * x (0, 0), 1 / rP1 g x s * x (0, 1)],
     ![rP2 g x s / rQ0 g x s * x (1, 0), 1 / rP2 g x s * x (1, 1)],
     ![1 / rQ1 g x s * x (2, 0), rP2 g x s / 1 * x (2, 1)],
     ![rP3 g x s / 1 * x (3, 0), 1 / rP3 g x s * x (3, 1)],
     ![1 / 1 * x (4, 0), rP3 g x s / 1 * x (4, 1)],
     ![x (5, 0), x (5, 1)]] : Fin 6 → Fin 2 → K) k.1 k.2

theorem yOf_zero : yOf g x 0 = x := by
  funext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [yOf, rP0, rP1, rP2, rP3, rQ0, rQ1]

/-- The gauge element with reciprocal coordinates `(rP, rQ₀, rQ₁, 1, 1)`. -/
def gaugeOf (h0 : rP0 g x s ≠ 0) (h1 : rP1 g x s ≠ 0) (h2 : rP2 g x s ≠ 0)
    (h3 : rP3 g x s ≠ 0) (h4 : rQ0 g x s ≠ 0) (h5 : rQ1 g x s ≠ 0) : Gauge6 K :=
  (![(Units.mk0 _ h0)⁻¹, (Units.mk0 _ h1)⁻¹, (Units.mk0 _ h2)⁻¹, (Units.mk0 _ h3)⁻¹],
    ![(Units.mk0 _ h4)⁻¹, (Units.mk0 _ h5)⁻¹, 1, 1])

/-- The gauge element `gaugeOf` maps the blocks of `x` to the blocks of `yOf x s`. -/
theorem act6_gaugeOf (h0 : rP0 g x s ≠ 0) (h1 : rP1 g x s ≠ 0) (h2 : rP2 g x s ≠ 0)
    (h3 : rP3 g x s ≠ 0) (h4 : rQ0 g x s ≠ 0) (h5 : rQ1 g x s ≠ 0) :
    act6 (gaugeOf g x s h0 h1 h2 h3 h4 h5) (polyLabels (polyBlock g) x) =
      polyLabels (polyBlock g) (yOf g x s) := by
  funext i
  fin_cases i
  · have := block_gauge g h0 h1 (slot0_cond g x s)
    rw [dg_one_one, one_mul] at this
    simpa [act6, gaugeOf, yOf, polyLabels_poly] using this
  · have := block_gauge g h4 h2 (slot1_cond g x s)
    simpa [act6, gaugeOf, yOf, polyLabels_poly] using this
  · have := block_gauge g h5 one_ne_zero (slot2_cond g x s)
    simpa [act6, gaugeOf, yOf, polyLabels_poly] using this
  · have := block_gauge g one_ne_zero h3 (slot3_cond g x s)
    simpa [act6, gaugeOf, yOf, polyLabels_poly] using this
  · have := block_gauge g one_ne_zero one_ne_zero (slot4_cond g x s)
    simpa [act6, gaugeOf, yOf, polyLabels_poly] using this
  · simp [act6, gaugeOf, yOf, dg_one_one, polyLabels_poly]

/-- Equal six-factor products along the line. -/
theorem prod6_yOf (h0 : rP0 g x s ≠ 0) (h1 : rP1 g x s ≠ 0) (h2 : rP2 g x s ≠ 0)
    (h3 : rP3 g x s ≠ 0) (h4 : rQ0 g x s ≠ 0) (h5 : rQ1 g x s ≠ 0) :
    prod6 (polyLabels (polyBlock g) (yOf g x s)) = prod6 (polyLabels (polyBlock g) x) := by
  rw [← act6_gaugeOf g x s h0 h1 h2 h3 h4 h5, prod6_act6]

/-- Off `s t₀ d₀ vP₀ = 0` the new blocks differ from the old ones (entry `(1, 0)` of slot `0`). -/
theorem polyLabels_yOf_ne (h0 : rP0 g x s ≠ 0) (h1 : rP1 g x s ≠ 0)
    (hZ : s * x (0, 0) * x (0, 1) * vP0 g x ≠ 0) :
    polyLabels (polyBlock g) (yOf g x s) ≠ polyLabels (polyBlock g) x := by
  intro he
  have e := congrFun (congrFun (congrFun he 0) 1) 0
  simp only [polyLabels_poly, yOf, block] at e
  simp at e
  apply hZ
  have ht : x (0, 0) * x (0, 1) * (rP0 g x s - 1) = 0 := by
    field_simp at e
    linear_combination -e
  simp only [rP0] at ht
  linear_combination ht

end Line

/-! ### Genericity on `(x, s)`-space -/

/-- A polynomial in functions rational at `p` is rational at `p`. -/
theorem rationalAt_eval {σ τ : Type*} {p : σ → K} {Φ : (σ → K) → τ → K}
    (hΦ : ∀ j, RationalAt p fun w ↦ Φ w j) (D : MvPolynomial τ K) :
    RationalAt p fun w ↦ eval (Φ w) D := by
  induction D using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using RationalAt.const p a
  | add P Q hP hQ => simpa only [map_add] using hP.add hQ
  | mul_X P j hP => simpa only [map_mul, eval_X] using hP.mul (hΦ j)

theorem rationalAt_inv {σ : Type*} {p : σ → K} {f : (σ → K) → K} (hf : RationalAt p f)
    (h0 : f p ≠ 0) : RationalAt p fun w ↦ (f w)⁻¹ := by
  simpa only [one_div] using (RationalAt.const p (1 : K)).div hf h0

/-- Close `RationalAt p (fun w ↦ e w)` for a rational expression `e` in the coordinates. -/
macro "rat_tac" : tactic =>
  `(tactic| repeat (first
    | assumption
    | apply rationalAt_inv
    | exact RationalAt.coord _ _
    | exact RationalAt.const _ _
    | apply RationalAt.add
    | apply RationalAt.sub
    | apply RationalAt.mul
    | apply RationalAt.neg
    | apply RationalAt.div))

/-- The label part of a point of `(x, s)`-space. -/
def xw (w : Option (Fin 6 × Fin 2) → K) : Fin 6 × Fin 2 → K := fun k ↦ w (some k)

/-- **Generic non-injectivity.** For `g ≠ 0`, `1 + g ≠ 0` over an infinite field and every nonzero
polynomial `D` on `(𝔸²)⁶` there are labels `x` and a parameter `s` with nonzero reciprocals,
`D x ≠ 0`, `D (yOf x s) ≠ 0` and `s t₀ d₀ vP₀ ≠ 0`. -/
theorem exists_line_point [Infinite K] (hg : g ≠ 0) (hg1 : 1 + g ≠ 0)
    {D : MvPolynomial (Fin 6 × Fin 2) K} (hD : D ≠ 0) :
    ∃ (x : Fin 6 × Fin 2 → K) (s : K), rP0 g x s ≠ 0 ∧ rP1 g x s ≠ 0 ∧ rP2 g x s ≠ 0 ∧
      rP3 g x s ≠ 0 ∧ rQ0 g x s ≠ 0 ∧ rQ1 g x s ≠ 0 ∧ eval x D ≠ 0 ∧
      eval (yOf g x s) D ≠ 0 ∧ s * x (0, 0) * x (0, 1) * vP0 g x ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := Generically.exists_point (P := fun x ↦ eval x D ≠ 0) ⟨D, hD, fun _ h ↦ h⟩
  set p : Option (Fin 6 × Fin 2) → K := fun o ↦ Option.elim o 0 x₀ with hp
  have hxp : xw p = x₀ := rfl
  have hsp : p none = 0 := rfl
  -- rationality of the reciprocals near `p`
  have hR : ∀ f : (Fin 6 × Fin 2 → K) → K → K,
      (f = rP0 g ∨ f = rP1 g ∨ f = rP2 g ∨ f = rP3 g ∨ f = rQ0 g ∨ f = rQ1 g) →
      RationalAt p (fun w ↦ f (xw w) (w none)) ∧ f (xw p) (p none) = 1 := by
    intro f hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨?_, by simp [hsp, rP0, rP1, rP2, rP3, rQ0, rQ1]⟩ <;>
      simp only [rP0, rP1, rP2, rP3, rQ0, rQ1, vP0, vP1, vP2, vP3, vQ0, vQ1, cW, cA, cG, cE,
        xw] <;> rat_tac
  obtain ⟨r0, v0⟩ := hR _ (Or.inl rfl)
  obtain ⟨r1, v1⟩ := hR _ (Or.inr (Or.inl rfl))
  obtain ⟨r2, v2⟩ := hR _ (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨r3, v3⟩ := hR _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  obtain ⟨r4, v4⟩ := hR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  obtain ⟨r5, v5⟩ := hR _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  have hc : ∀ k, RationalAt p fun w ↦ xw w k := fun k ↦ RationalAt.coord p (some k)
  have hy : ∀ k, RationalAt p fun w ↦ yOf g (xw w) (w none) k := by
    rintro ⟨i, j⟩
    have c00 := hc (0, 0); have c01 := hc (0, 1); have c10 := hc (1, 0); have c11 := hc (1, 1)
    have c20 := hc (2, 0); have c21 := hc (2, 1); have c30 := hc (3, 0); have c31 := hc (3, 1)
    have c40 := hc (4, 0); have c41 := hc (4, 1); have c50 := hc (5, 0); have c51 := hc (5, 1)
    fin_cases i <;> fin_cases j <;> simp [yOf] <;> rat_tac <;> simp_all
  have N1 : NearAt p fun w ↦ eval (xw w) D ≠ 0 :=
    (rationalAt_eval hc D).nearAt_ne_zero (by rw [hxp]; exact hx₀)
  have N2 : NearAt p fun w ↦ eval (yOf g (xw w) (w none)) D ≠ 0 :=
    (rationalAt_eval hy D).nearAt_ne_zero (by rw [hxp, hsp, yOf_zero]; exact hx₀)
  have N := ((((((((r0.nearAt_ne_zero (by rw [v0]; exact one_ne_zero)).and
    (r1.nearAt_ne_zero (by rw [v1]; exact one_ne_zero))).and
    (r2.nearAt_ne_zero (by rw [v2]; exact one_ne_zero))).and
    (r3.nearAt_ne_zero (by rw [v3]; exact one_ne_zero))).and
    (r4.nearAt_ne_zero (by rw [v4]; exact one_ne_zero))).and
    (r5.nearAt_ne_zero (by rw [v5]; exact one_ne_zero))).and N1).and N2)
  -- the test point for `s t₀ d₀ vP₀`
  set q : Option (Fin 6 × Fin 2) → K :=
    fun o ↦ Option.elim o 1 fun k ↦ if k.1 = 4 then 0 else 1 with hq
  have hZ : RationalAt q fun w ↦ w none * xw w (0, 0) * xw w (0, 1) * vP0 g (xw w) := by
    simp only [vP0, vP1, cA, cG, cE, xw]
    rat_tac
  have hZq : q none * xw q (0, 0) * xw q (0, 1) * vP0 g (xw q) ≠ 0 := by
    simp [hq, xw, vP0, vP1, cA, cG, cE, hg, hg1]
  obtain ⟨w, hw, hwZ⟩ := (N.generically.and (hZ.nearAt_ne_zero hZq).generically).exists_point
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, e1⟩, e2⟩ := hw
  exact ⟨xw w, w none, h0, h1, h2, h3, h4, h5, e1, e2, hwZ⟩

theorem exists_fibre_pair [Infinite K] (hg : g ≠ 0) (hg1 : 1 + g ≠ 0)
    {D : MvPolynomial (Fin 6 × Fin 2) K} (hD : D ≠ 0) :
    ∃ x y : Fin 6 × Fin 2 → K, eval x D ≠ 0 ∧ eval y D ≠ 0 ∧
      canonicalProduct (factor (evalBlock (polyBlock g))) (stateOf x) =
        canonicalProduct (factor (evalBlock (polyBlock g))) (stateOf y) ∧
      polyLabels (polyBlock g) y ≠ polyLabels (polyBlock g) x := by
  obtain ⟨x, s, h0, h1, h2, h3, h4, h5, e1, e2, hZ⟩ := exists_line_point g hg hg1 hD
  refine ⟨x, yOf g x s, e1, e2, ?_, polyLabels_yOf_ne g x s h0 h1 hZ⟩
  rw [canonicalProduct_polyLabels, canonicalProduct_polyLabels,
    prod6_yOf g x s h0 h1 h2 h3 h4 h5]

/-! ### The counterexample -/

variable [CharZero K]

/-- **Counterexample to S-CLASS-DIM.** Over every field of characteristic zero and for `g ≠ 0`,
`1 + g ≠ 0`, the polynomial family `[[1 + g t − (1 + g) t d, 0], [t d, d]]` on `𝔸²` has nonzero
determinant, a birational local map `polyMap g` with inverse `polyInvMap g`, satisfies the
tetrahedron equation at a generic state, its residual gauge set is trivial, and its six-factor
product is not injective on any nonempty principal open subset of `(𝔸²)⁶`: for every nonzero `D`
there are two label tuples off `D = 0` with equal products and different blocks. -/
theorem sClassDim_counterexample (hg : g ≠ 0) (hg1 : 1 + g ≠ 0) :
    (polyBlock g).det ≠ 0 ∧
    (Generically fun x : Fin 3 × Fin 2 → K ↦
      ∀ q', LocalEquation (evalBlock (polyBlock g)) (tripleOf x) q' ↔
        q' = polyMap g (tripleOf x)) ∧
    (Generically fun x : Fin 3 × Fin 2 → K ↦
      ∀ q, LocalEquation (evalBlock (polyBlock g)) q (tripleOf x) ↔
        q = polyInvMap g (tripleOf x)) ∧
    (Generically fun x : Fin 6 × Fin 2 → K ↦
      leftPath (polyMap g) (stateOf x) = rightPath (polyMap g) (stateOf x)) ∧
    (∀ h : Gauge6 K, ImagePreserving (polyBlock g) h → h = 1) ∧
    ∀ D : MvPolynomial (Fin 6 × Fin 2) K, D ≠ 0 →
      ∃ x y : Fin 6 × Fin 2 → K, eval x D ≠ 0 ∧ eval y D ≠ 0 ∧
        canonicalProduct (factor (evalBlock (polyBlock g))) (stateOf x) =
          canonicalProduct (factor (evalBlock (polyBlock g))) (stateOf y) ∧
        polyLabels (polyBlock g) y ≠ polyLabels (polyBlock g) x :=
  ⟨polyBlock_det_ne_zero g, generically_poly_local_iff g hg hg1,
    generically_poly_inverse_local_iff g hg1,
    (generically_tetrahedron g hg hg1).mono fun _ hx ↦ hx.2,
    fun _ hh ↦ imagePreserving_poly_eq_one g hg hh, fun _ hD ↦ exists_fibre_pair g hg hg1 hD⟩

/-- **S-CLASS-DIM is false on the affine plane** in characteristic zero (`g = 1`). -/
theorem not_sClassDimClaim_two : ¬ SClassDimClaim K 2 := by
  intro hC
  have hg1 : (1 : K) + 1 ≠ 0 := by norm_num
  obtain ⟨hA, hloc, hinv, hT, hH, hN⟩ := sClassDim_counterexample (1 : K) one_ne_zero hg1
  obtain ⟨D, hD, hinj⟩ := hC _ _ _ hA hloc hinv hT
  obtain ⟨x, y, hx, hy, hxy, hne⟩ := hN D hD
  obtain ⟨h, hh, hyx⟩ := hinj x y hx hy hxy
  rw [hH h hh, act6_one] at hyx
  exact hne hyx

end IntegrableSystems.Simplex.GaugeClass7.Tri
