module

public import IntegrableSystems.Simplex.QuickOpen.TwoLeafGeneric

/-!
# The six-factor product of the two-leaf family is not injective

Notation of `TwoLeaf` and `TwoLeafRigid`. Assume `2 ≠ 0` and `3 ≠ 0` in `K`. The six slots are the
planes `(12, 13, 23, 14, 24, 34)`, numbered `0, …, 5`.

The six-factor product `GaugeClass.prod6` is constant on the orbits of the gauge torus
`GaugeClass.Gauge6` (`prod6_act6`). The element

    gPlus = (p, q),   p = (1, 1, 1/2, 2),   q = (4/3, 3/4, 1, 1)

changes `d` and `det` of the six blocks by the factors

    slot 0: (1, 1),  slot 1: (1/2, 2/3),  slot 2: (2, 3/2),  slot 3: (2, 3/2),  slot 4: (1/2, 2/3),
    slot 5: (1, 1).

So it maps every six-tuple of `X⁶` whose slots `1, 2, 3, 4` are on the leaves `d = (2, 1, 1, 2)` to
a six-tuple of `X⁶` whose slots `1, 2, 3, 4` are on the leaves `d = (1, 2, 2, 1)`, and its inverse
`gMinus` maps back.

**Result** (`prod6_partner`, `prod6_partner'`). For every state `s` of six labels with leaves
`(·, 2, 1, 1, 2, ·)`, the state `partner s` is different from `s`, has leaves `(·, 1, 2, 2, 1, ·)`
and has the same six-factor product. For every state with leaves `(·, 1, 2, 2, 1, ·)`, the state
`partner' s` is different from `s`, has leaves `(·, 2, 1, 1, 2, ·)` and has the same six-factor
product.

So on these `8` of the `64` components of `X⁶` every point shares its six-factor product with a
point of another component: the six-factor product is not injective on `X⁶`
(`prod6_not_injective`), and injectivity at the point is not generic on these components
(`not_generically_prod6_injective`). This does not contradict the tetrahedron equation, because
the two endpoints of the tetrahedron paths have the same leaf in each slot (`leaf_leftPath`,
`leaf_rightPath`).

**Injective on each component** (`eq_of_prod6_eq_of_leaves`,
`generically_prod6_injective_on_component`). Two states with the same leaf in each slot and the
same six-factor product are equal, if one of them is in `Omega6`. For every leaf pattern, `Omega6`
holds at generic coordinates (`generically_omega6`).

Scope: this file does not determine which pairs of different components of `X⁶` share six-factor
products, other than the pairs above.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.QuickOpen.TwoLeaf

open Matrix
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GaugeClass
open IntegrableSystems.Simplex.TGL2Algebraic (Generically)

variable {K : Type*} [Field K]

/-! ### The four middle slots -/

theorem blk_slot1 (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (x : Lab K) {α β γ δ : K} (hα : α = 1)
    (hβ : β = 1) (hγ : γ = jumpA K x.1) (hδ : δ = jumpB K x.1) :
    blk (rightJump x) = dg α β * blk x * dg γ δ := by
  subst hα hβ hγ hδ
  rw [dg_one_one, one_mul, blk_rightJump h2 h3]

theorem blk_slot4 (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (x : Lab K) {α β γ δ : K}
    (hα : α = jumpA K x.1) (hβ : β = jumpB K x.1) (hγ : γ = 1) (hδ : δ = 1) :
    blk (leftJump x) = dg α β * blk x * dg γ δ := by
  subst hα hβ hγ hδ
  rw [dg_one_one, mul_one, blk_leftJump h2 h3]

theorem blk_slot2 (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (x : Lab K) (hx : x.1 = false)
    {α β γ δ : K} (hα : α = 1) (hβ : β = 2) (hγ : γ = 3 / 4) (hδ : δ = 1) :
    blk (true, (x.2.1, x.2.2 * (3 / 2))) = dg α β * blk x * dg γ δ := by
  have h4 := four_ne_zero_of h2
  obtain ⟨ℓ, b, c⟩ := x
  subst hx hα hβ hγ hδ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blk, gblock, dg, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

theorem blk_slot3 (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (x : Lab K) (hx : x.1 = false)
    {α β γ δ : K} (hα : α = 3 / 4) (hβ : β = 1) (hγ : γ = 1) (hδ : δ = 2) :
    blk (true, (x.2.1 * (3 / 2), x.2.2)) = dg α β * blk x * dg γ δ := by
  have h4 := four_ne_zero_of h2
  obtain ⟨ℓ, b, c⟩ := x
  subst hx hα hβ hγ hδ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blk, gblock, dg, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

theorem blk_slot2' (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (x : Lab K) (hx : x.1 = true)
    {α β γ δ : K} (hα : α = 1) (hβ : β = 1 / 2) (hγ : γ = 4 / 3) (hδ : δ = 1) :
    blk (false, (x.2.1, x.2.2 * (2 / 3))) = dg α β * blk x * dg γ δ := by
  obtain ⟨ℓ, b, c⟩ := x
  subst hx hα hβ hγ hδ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blk, gblock, dg, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

theorem blk_slot3' (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (x : Lab K) (hx : x.1 = true)
    {α β γ δ : K} (hα : α = 4 / 3) (hβ : β = 1) (hγ : γ = 1) (hδ : δ = 1 / 2) :
    blk (false, (x.2.1 * (2 / 3), x.2.2)) = dg α β * blk x * dg γ δ := by
  obtain ⟨ℓ, b, c⟩ := x
  subst hx hα hβ hγ hδ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blk, gblock, dg, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-! ### The two gauge elements and the partner states -/

/-- The gauge element from the leaves `(·, 2, 1, 1, 2, ·)` to the leaves `(·, 1, 2, 2, 1, ·)`. -/
def gPlus (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : Gauge6 K :=
  (![1, 1, Units.mk0 (1 / 2) (div_ne_zero one_ne_zero h2), Units.mk0 2 h2],
    ![Units.mk0 (4 / 3) (div_ne_zero (four_ne_zero_of h2) h3),
      Units.mk0 (3 / 4) (div_ne_zero h3 (four_ne_zero_of h2)), 1, 1])

/-- The gauge element from the leaves `(·, 1, 2, 2, 1, ·)` to the leaves `(·, 2, 1, 1, 2, ·)`. -/
def gMinus (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : Gauge6 K :=
  (![1, 1, Units.mk0 2 h2, Units.mk0 (1 / 2) (div_ne_zero one_ne_zero h2)],
    ![Units.mk0 (3 / 4) (div_ne_zero h3 (four_ne_zero_of h2)),
      Units.mk0 (4 / 3) (div_ne_zero (four_ne_zero_of h2) h3), 1, 1])

/-- The image of a state with leaves `(·, 2, 1, 1, 2, ·)` under `gPlus`. -/
def partner (s : State (Lab K)) : State (Lab K) :=
  ![s 0, rightJump (s 1), (true, ((s 2).2.1, (s 2).2.2 * (3 / 2))),
    (true, ((s 3).2.1 * (3 / 2), (s 3).2.2)), leftJump (s 4), s 5]

/-- The image of a state with leaves `(·, 1, 2, 2, 1, ·)` under `gMinus`. -/
def partner' (s : State (Lab K)) : State (Lab K) :=
  ![s 0, rightJump (s 1), (false, ((s 2).2.1, (s 2).2.2 * (2 / 3))),
    (false, ((s 3).2.1 * (2 / 3), (s 3).2.2)), leftJump (s 4), s 5]

theorem labels_partner (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (s : State (Lab K))
    (h1 : (s 1).1 = true) (h2' : (s 2).1 = false) (h3' : (s 3).1 = false)
    (h4 : (s 4).1 = true) : labels blk (partner s) = act6 (gPlus h2 h3) (labels blk s) := by
  funext i
  fin_cases i
  · show blk (s 0) = blk (s 0) * dg ((gPlus h2 h3).1 0 : K) ((gPlus h2 h3).1 1 : K)
    simp [gPlus, dg_one_one]
  · show blk (rightJump (s 1)) = dg ((((gPlus h2 h3).1 0)⁻¹ : Kˣ) : K) 1 * blk (s 1) *
      dg ((gPlus h2 h3).2 0 : K) ((gPlus h2 h3).1 2 : K)
    refine blk_slot1 h2 h3 (s 1) ?_ rfl ?_ ?_ <;> simp [gPlus, h1]
  · show blk (true, ((s 2).2.1, (s 2).2.2 * (3 / 2))) =
      dg ((((gPlus h2 h3).1 1)⁻¹ : Kˣ) : K) ((((gPlus h2 h3).1 2)⁻¹ : Kˣ) : K) * blk (s 2) *
        dg ((gPlus h2 h3).2 1 : K) ((gPlus h2 h3).2 2 : K)
    refine blk_slot2 h2 h3 (s 2) h2' ?_ ?_ ?_ ?_ <;> simp [gPlus]
  · show blk (true, ((s 3).2.1 * (3 / 2), (s 3).2.2)) =
      dg ((((gPlus h2 h3).2 0)⁻¹ : Kˣ) : K) 1 * blk (s 3) * dg 1 ((gPlus h2 h3).1 3 : K)
    refine blk_slot3 h2 h3 (s 3) h3' ?_ rfl rfl ?_ <;> simp [gPlus]
  · show blk (leftJump (s 4)) =
      dg ((((gPlus h2 h3).2 1)⁻¹ : Kˣ) : K) ((((gPlus h2 h3).1 3)⁻¹ : Kˣ) : K) * blk (s 4) *
        dg 1 ((gPlus h2 h3).2 3 : K)
    refine blk_slot4 h2 h3 (s 4) ?_ ?_ rfl ?_ <;> simp [gPlus, h4]
  · show blk (s 5) = dg ((((gPlus h2 h3).2 2)⁻¹ : Kˣ) : K) ((((gPlus h2 h3).2 3)⁻¹ : Kˣ) : K) *
      blk (s 5)
    simp [gPlus, dg_one_one]

theorem labels_partner' (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (s : State (Lab K))
    (h1 : (s 1).1 = false) (h2' : (s 2).1 = true) (h3' : (s 3).1 = true)
    (h4 : (s 4).1 = false) : labels blk (partner' s) = act6 (gMinus h2 h3) (labels blk s) := by
  funext i
  fin_cases i
  · show blk (s 0) = blk (s 0) * dg ((gMinus h2 h3).1 0 : K) ((gMinus h2 h3).1 1 : K)
    simp [gMinus, dg_one_one]
  · show blk (rightJump (s 1)) = dg ((((gMinus h2 h3).1 0)⁻¹ : Kˣ) : K) 1 * blk (s 1) *
      dg ((gMinus h2 h3).2 0 : K) ((gMinus h2 h3).1 2 : K)
    refine blk_slot1 h2 h3 (s 1) ?_ rfl ?_ ?_ <;> simp [gMinus, h1]
  · show blk (false, ((s 2).2.1, (s 2).2.2 * (2 / 3))) =
      dg ((((gMinus h2 h3).1 1)⁻¹ : Kˣ) : K) ((((gMinus h2 h3).1 2)⁻¹ : Kˣ) : K) * blk (s 2) *
        dg ((gMinus h2 h3).2 1 : K) ((gMinus h2 h3).2 2 : K)
    refine blk_slot2' h2 h3 (s 2) h2' ?_ ?_ ?_ ?_ <;> simp [gMinus]
  · show blk (false, ((s 3).2.1 * (2 / 3), (s 3).2.2)) =
      dg ((((gMinus h2 h3).2 0)⁻¹ : Kˣ) : K) 1 * blk (s 3) * dg 1 ((gMinus h2 h3).1 3 : K)
    refine blk_slot3' h2 h3 (s 3) h3' ?_ rfl rfl ?_ <;> simp [gMinus]
  · show blk (leftJump (s 4)) =
      dg ((((gMinus h2 h3).2 1)⁻¹ : Kˣ) : K) ((((gMinus h2 h3).1 3)⁻¹ : Kˣ) : K) * blk (s 4) *
        dg 1 ((gMinus h2 h3).2 3 : K)
    refine blk_slot4 h2 h3 (s 4) ?_ ?_ rfl ?_ <;> simp [gMinus, h4]
  · show blk (s 5) = dg ((((gMinus h2 h3).2 2)⁻¹ : Kˣ) : K) ((((gMinus h2 h3).2 3)⁻¹ : Kˣ) : K) *
      blk (s 5)
    simp [gMinus, dg_one_one]

/-! ### The six-factor product is not injective -/

/-- **A second point with the same six-factor product.** Every state with leaves
`(·, 2, 1, 1, 2, ·)` has a different state, with leaves `(·, 1, 2, 2, 1, ·)`, with the same
six-factor product. -/
theorem prod6_partner (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (s : State (Lab K))
    (h1 : (s 1).1 = true) (h2' : (s 2).1 = false) (h3' : (s 3).1 = false)
    (h4 : (s 4).1 = true) :
    partner s ≠ s ∧
      ((partner s 1).1 = false ∧ (partner s 2).1 = true ∧ (partner s 3).1 = true ∧
        (partner s 4).1 = false) ∧
      prod6 (labels blk (partner s)) = prod6 (labels blk s) := by
  have hl1 : (partner s 1).1 = false := by
    show (!(s 1).1) = false
    rw [h1]
    rfl
  have hl4 : (partner s 4).1 = false := by
    show (!(s 4).1) = false
    rw [h4]
    rfl
  refine ⟨fun h ↦ ?_, ⟨hl1, rfl, rfl, hl4⟩, ?_⟩
  · rw [h, h1] at hl1
    exact Bool.noConfusion hl1
  · rw [labels_partner h2 h3 s h1 h2' h3' h4, prod6_act6]

/-- **A second point with the same six-factor product**, mirror case. Every state with leaves
`(·, 1, 2, 2, 1, ·)` has a different state, with leaves `(·, 2, 1, 1, 2, ·)`, with the same
six-factor product. -/
theorem prod6_partner' (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (s : State (Lab K))
    (h1 : (s 1).1 = false) (h2' : (s 2).1 = true) (h3' : (s 3).1 = true)
    (h4 : (s 4).1 = false) :
    partner' s ≠ s ∧
      ((partner' s 1).1 = true ∧ (partner' s 2).1 = false ∧ (partner' s 3).1 = false ∧
        (partner' s 4).1 = true) ∧
      prod6 (labels blk (partner' s)) = prod6 (labels blk s) := by
  have hl1 : (partner' s 1).1 = true := by
    show (!(s 1).1) = true
    rw [h1]
    rfl
  have hl4 : (partner' s 4).1 = true := by
    show (!(s 4).1) = true
    rw [h4]
    rfl
  refine ⟨fun h ↦ ?_, ⟨hl1, rfl, rfl, hl4⟩, ?_⟩
  · rw [h, h1] at hl1
    exact Bool.noConfusion hl1
  · rw [labels_partner' h2 h3 s h1 h2' h3' h4, prod6_act6]

/-- **The six-factor product of the two-leaf family is not injective.** -/
theorem prod6_not_injective (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    ¬ Function.Injective fun s : State (Lab K) ↦ prod6 (labels blk s) := by
  intro hinj
  let s : State (Lab K) := ![(false, (0, 0)), (true, (0, 0)), (false, (0, 0)), (false, (0, 0)),
    (true, (0, 0)), (false, (0, 0))]
  obtain ⟨hne, -, hp⟩ := prod6_partner h2 h3 s rfl rfl rfl rfl
  exact hne (hinj hp)

/-- On the components of `X⁶` with leaves `d = (·, 2, 1, 1, 2, ·)`, injectivity of the six-factor
product at the point is not generic: it fails at every point. -/
theorem not_generically_prod6_injective [Infinite K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (σ : Fin 6 → Bool) (h1 : σ 1 = true) (h2' : σ 2 = false) (h3' : σ 3 = false)
    (h4 : σ 4 = true) :
    ¬ Generically fun x : Fin 6 × Fin 2 → K ↦
      ∀ t : State (Lab K), prod6 (labels blk t) = prod6 (labels blk (labState σ x)) →
        t = labState σ x := fun h ↦ by
  obtain ⟨x, hx⟩ := h.exists_point
  obtain ⟨hne, -, hp⟩ := prod6_partner h2 h3 (labState σ x) h1 h2' h3' h4
  exact hne (hx _ hp)

/-! ### The six-factor product is injective on each component -/

/-- **Injective on each component.** Two states with the same leaf in each slot and the same
six-factor product are equal, if one of them is in `Omega6`. -/
theorem eq_of_prod6_eq_of_leaves (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {s t : State (Lab K)}
    (hΩ : Omega6 (labels blk s)) (hl : ∀ i, (t i).1 = (s i).1)
    (hp : prod6 (labels blk t) = prod6 (labels blk s)) : t = s := by
  obtain ⟨g, hg⟩ := exists_act6_of_prod6_eq hΩ (fun i ↦ blk_det_ne_zero h2 h3 _) hp
  have h1 : g = 1 :=
    eq_one_of_right_pairs (fun i α β h ↦ rightRigid_of_leaf h2 h3 (hl i) h) hg
  subst h1
  rw [act6_one] at hg
  funext i
  exact blk_injective (congrFun hg i)

/-- For every leaf pattern, the state with generic coordinates is in `Omega6`. -/
theorem generically_omega6 (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (σ : Fin 6 → Bool) :
    Generically fun x : Fin 6 × Fin 2 → K ↦ Omega6 (labels blk (labState σ x)) := by
  have key : ∀ m : Fin 6,
      Generically fun x : Fin 6 × Fin 2 → K ↦ blk (labState σ x m) 0 0 ≠ 0 := fun m ↦ by
    refine ⟨MvPolynomial.C (kap K (σ m)) +
      MvPolynomial.X (m, 0) * MvPolynomial.X (m, 1) * MvPolynomial.C (1 / del K (σ m)),
      fun h0 ↦ ?_, fun x hx ↦ ?_⟩
    · have he := congrArg (MvPolynomial.eval (0 : Fin 6 × Fin 2 → K)) h0
      simp at he
      exact kap_ne_zero h2 h3 _ he
    · have e : MvPolynomial.eval x (MvPolynomial.C (kap K (σ m)) +
          MvPolynomial.X (m, 0) * MvPolynomial.X (m, 1) * MvPolynomial.C (1 / del K (σ m))) =
          kap K (σ m) + x (m, 0) * x (m, 1) / del K (σ m) := by
        simp [div_eq_mul_inv]
      rw [e] at hx
      have hb : blk (labState σ x m) 0 0 = kap K (σ m) + x (m, 0) * x (m, 1) / del K (σ m) :=
        blk_zero_zero _
      show blk (labState σ x m) 0 0 ≠ 0
      rw [hb]
      exact hx
  exact ((key 1).and ((key 3).and (key 4))).mono fun x hx ↦ (omega6_labels_iff h2 h3 _).mpr hx

/-- **Generic injectivity on each component.** For every leaf pattern `σ` and generic coordinates
`x`, a state with leaves `σ` and the same six-factor product as `labState σ x` is equal to it. -/
theorem generically_prod6_injective_on_component (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (σ : Fin 6 → Bool) :
    Generically fun x : Fin 6 × Fin 2 → K ↦
      ∀ t : State (Lab K), (∀ i, (t i).1 = σ i) →
        prod6 (labels blk t) = prod6 (labels blk (labState σ x)) → t = labState σ x :=
  (generically_omega6 h2 h3 σ).mono fun _ hΩ _ hl hp ↦ eq_of_prod6_eq_of_leaves h2 h3 hΩ hl hp

end IntegrableSystems.Simplex.QuickOpen.TwoLeaf

#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.prod6_partner
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.prod6_partner'
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.prod6_not_injective
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.not_generically_prod6_injective
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.eq_of_prod6_eq_of_leaves
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.generically_prod6_injective_on_component
