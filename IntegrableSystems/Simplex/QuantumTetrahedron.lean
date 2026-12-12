module

public import IntegrableSystems.Simplex.RefactorizationPrinciple
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.LinearCombination

/-!
# Cocycle twists: from set-theoretic to linear tetrahedron solutions

Korepanov–Sharygin–Talalaev, *Cohomologies of n-simplex relations*, arXiv 1409.3127, §5.1,
Lemma l:V and Theorem 4(a): if `R` solves the set-theoretic tetrahedron equation and `φ` is a
multiplicative cocycle, then the operator `e_x ⊗ e_y ⊗ e_z ↦ φ(x,y,z) e_{x'} ⊗ e_{y'} ⊗ e_{z'}`,
`(x',y',z') = R(x,y,z)`, solves the quantum (linear) tetrahedron equation.

Here the six-fold tensor power is replaced by the free module `State X →₀ k` on the six-site
states, and the operator on a triangle by `twistStep R φ i j l`, which sends the basis vector of a
state `s` to `φ (s_i, s_j, s_l)` times the basis vector of the updated state.

* `IsTetraCocycle`: the source's cocycle condition (cocycle), with its two sides the products of
  `φ` over the actual inputs of the two paths (`leftInputs`, `rightInputs`).
* `twistStep_single`: the action on basis vectors.
* `twist_tetrahedron`: Theorem 4(a): for a set-theoretic solution (`leftPath R = rightPath R`) and a
  cocycle, the two composites of the four twisted operators agree. `untwisted_tetrahedron` is the
  source's Lemma l:V (`φ = 1`).

* `coboundary`, `isTetraCocycle_coboundary`: for `ψ : X → kˣ`, the coboundary
  `ψ(t₁)ψ(t₂)ψ(t₃)/(ψ(t₁')ψ(t₂')ψ(t₃'))` (eq. (coboundary)) is a tetrahedral cocycle of every
  set-theoretic tetrahedron map.
* `gaugeOp`, `twistStep_gauge`: Theorem 4(b) triangle by triangle: twisting by `φ'` and by
  `φ' · φ_ψ` are conjugate under the diagonal operator scaling a state by `∏ₘ ψ(sₘ)`.

Over every commutative ring and every set `X`; the source's finiteness of `X` and its field are not
needed. The tensor-product reading and nontrivial cocycles of particular maps are not formalised.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.QuantumTetrahedron

open RefactorizationPrinciple

variable {X k : Type*} [CommRing k]

/-- The tetrahedral cocycle condition of Korepanov–Sharygin–Talalaev, eq. (cocycle): on every state,
the product of `φ` over the four inputs of the left path equals the product over the four inputs of
the right path. -/
def IsTetraCocycle (R : Triple X → Triple X) (φ : Triple X → k) : Prop :=
  ∀ s : State X, ∏ n, φ (leftInputs R s n) = ∏ n, φ (rightInputs R s n)

/-- The twisted operator on the triangle at sites `i, j, l`: the basis vector of `s` goes to
`φ (s_i, s_j, s_l)` times the basis vector of `onTriple R i j l s`. -/
noncomputable def twistStep (R : Triple X → Triple X) (φ : Triple X → k) (i j l : Fin 6) :
    (State X →₀ k) →ₗ[k] (State X →₀ k) :=
  Finsupp.linearCombination k fun s ↦ φ (readTriple s i j l) • Finsupp.single (onTriple R i j l s) 1

theorem twistStep_single (R : Triple X → Triple X) (φ : Triple X → k) (i j l : Fin 6)
    (s : State X) (c : k) :
    twistStep R φ i j l (Finsupp.single s c) =
      Finsupp.single (onTriple R i j l s) (φ (readTriple s i j l) * c) := by
  simp [twistStep, Finsupp.linearCombination_single, Finsupp.smul_single, mul_comm]

/-- Korepanov–Sharygin–Talalaev, Theorem 4(a): if `R` is a set-theoretic tetrahedron map and `φ` a
tetrahedral cocycle for `R`, the twisted operators satisfy the linear tetrahedron equation. The left
composite applies the triangles `123, 124, 134, 234` in this order (`leftPath`), the right one in the
reverse order (`rightPath`). -/
theorem twist_tetrahedron (R : Triple X → Triple X) (hR : ∀ s, leftPath R s = rightPath R s)
    (φ : Triple X → k) (hφ : IsTetraCocycle R φ) :
    twistStep R φ 2 4 5 ∘ₗ twistStep R φ 1 3 5 ∘ₗ twistStep R φ 0 3 4 ∘ₗ twistStep R φ 0 1 2 =
      twistStep R φ 0 1 2 ∘ₗ twistStep R φ 0 3 4 ∘ₗ twistStep R φ 1 3 5 ∘ₗ twistStep R φ 2 4 5 := by
  refine Finsupp.lhom_ext fun s c ↦ ?_
  have h := hφ s
  simp only [Fin.prod_univ_four, leftInputs, rightInputs, Matrix.cons_val, step₁₂₃, step₁₂₄,
    step₁₃₄, step₂₃₄] at h
  have hp := hR s
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄] at hp
  simp only [LinearMap.comp_apply, twistStep_single, hp]
  congr 1
  linear_combination c * h

/-- Korepanov–Sharygin–Talalaev, Lemma l:V: a set-theoretic tetrahedron map gives a linear one by
permuting basis vectors (`φ = 1`). -/
theorem untwisted_tetrahedron (R : Triple X → Triple X) (hR : ∀ s, leftPath R s = rightPath R s) :
    twistStep R (fun _ ↦ (1 : k)) 2 4 5 ∘ₗ twistStep R (fun _ ↦ 1) 1 3 5 ∘ₗ
        twistStep R (fun _ ↦ 1) 0 3 4 ∘ₗ twistStep R (fun _ ↦ 1) 0 1 2 =
      twistStep R (fun _ ↦ 1) 0 1 2 ∘ₗ twistStep R (fun _ ↦ 1) 0 3 4 ∘ₗ
        twistStep R (fun _ ↦ 1) 1 3 5 ∘ₗ twistStep R (fun _ ↦ 1) 2 4 5 :=
  twist_tetrahedron R hR _ fun _ ↦ by simp

/-! ## Coboundaries and gauge equivalence (Theorem 4(b)) -/

/-- The weight `∏ₘ ψ(sₘ)` of a state, for `ψ : X → kˣ`. -/
def weight (ψ : X → kˣ) (s : State X) : k := ∏ m, (ψ (s m) : k)

/-- The inverse weight `∏ₘ ψ(sₘ)⁻¹`. -/
def weightInv (ψ : X → kˣ) (s : State X) : k := ∏ m, ((ψ (s m))⁻¹ : kˣ)

theorem weight_mul_weightInv (ψ : X → kˣ) (s : State X) : weight ψ s * weightInv ψ s = 1 := by
  simp only [weight, weightInv, ← Finset.prod_mul_distrib, Units.mul_inv, Finset.prod_const_one]

/-- The coboundary `φ_ψ(t) = ψ(t₁)ψ(t₂)ψ(t₃) / (ψ(t₁')ψ(t₂')ψ(t₃'))`, `t' = R t`
(Korepanov–Sharygin–Talalaev, eq. (coboundary)). -/
def coboundary (R : Triple X → Triple X) (ψ : X → kˣ) (t : Triple X) : k :=
  (ψ t.1 : k) * ψ t.2.1 * ψ t.2.2 * ((ψ (R t).1 * ψ (R t).2.1 * ψ (R t).2.2)⁻¹ : kˣ)

private theorem weight_update (ψ : X → kˣ) (s : State X) (i : Fin 6) (v : X) :
    weight ψ (Function.update s i v) * ψ (s i) = weight ψ s * ψ v := by
  have hf : (fun m ↦ (ψ (Function.update s i v m) : k)) =
      Function.update (fun m ↦ (ψ (s m) : k)) i (ψ v) := by
    funext m
    by_cases h : m = i
    · subst h; simp
    · simp [h]
  have h1 : weight ψ (Function.update s i v) =
      ψ v * ∏ m ∈ Finset.univ \ {i}, (ψ (s m) : k) := by
    rw [weight, hf, Finset.prod_update_of_mem (Finset.mem_univ i)]
  have h2 : weight ψ s = ψ (s i) * ∏ m ∈ Finset.univ \ {i}, (ψ (s m) : k) := by
    rw [weight, Finset.sdiff_singleton_eq_erase,
      Finset.mul_prod_erase Finset.univ (fun m ↦ (ψ (s m) : k)) (Finset.mem_univ i)]
  rw [h1, h2]
  ring

/-- One update telescopes: `φ_ψ(t) · W(updated state) = W(state)` on three distinct sites. -/
theorem coboundary_mul_weight (R : Triple X → Triple X) (ψ : X → kˣ) (s : State X)
    {i j l : Fin 6} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    coboundary R ψ (readTriple s i j l) * weight ψ (onTriple R i j l s) = weight ψ s := by
  have ho : onTriple R i j l s =
      Function.update (Function.update (Function.update s i (R (readTriple s i j l)).1) j
        (R (readTriple s i j l)).2.1) l (R (readTriple s i j l)).2.2 := rfl
  rw [ho]
  simp only [coboundary]
  generalize R (readTriple s i j l) = y
  simp only [readTriple]
  have e1 := weight_update ψ s i y.1
  have e2 := weight_update ψ (Function.update s i y.1) j y.2.1
  have e3 := weight_update ψ (Function.update (Function.update s i y.1) j y.2.1) l y.2.2
  rw [Function.update_of_ne hij.symm] at e2
  rw [Function.update_of_ne hjl.symm, Function.update_of_ne hil.symm] at e3
  have hB : ((ψ y.1 * ψ y.2.1 * ψ y.2.2 : kˣ) : k) * ((ψ y.1 * ψ y.2.1 * ψ y.2.2)⁻¹ : kˣ) = 1 :=
    Units.mul_inv _
  push_cast at hB
  linear_combination
    ((ψ y.1 * ψ y.2.1 * ψ y.2.2)⁻¹ : kˣ) * ((ψ (s j) : k) * ψ (s i) * e3 + ψ (s i) * ψ y.2.2 * e2 +
      ψ y.2.1 * ψ y.2.2 * e1) + weight ψ s * hB

/-- Coboundaries are tetrahedral cocycles (Korepanov–Sharygin–Talalaev, §4): for a set-theoretic
tetrahedron map `R` and every `ψ : X → kˣ`. -/
theorem isTetraCocycle_coboundary (R : Triple X → Triple X)
    (hR : ∀ s, leftPath R s = rightPath R s) (ψ : X → kˣ) :
    IsTetraCocycle R (coboundary R ψ) := by
  intro s
  have l1 := coboundary_mul_weight R ψ s (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide)
  have l2 := coboundary_mul_weight R ψ (step₁₂₃ R s) (i := 0) (j := 3) (l := 4) (by decide)
    (by decide) (by decide)
  have l3 := coboundary_mul_weight R ψ (step₁₂₄ R (step₁₂₃ R s)) (i := 1) (j := 3) (l := 5)
    (by decide) (by decide) (by decide)
  have l4 := coboundary_mul_weight R ψ (step₁₃₄ R (step₁₂₄ R (step₁₂₃ R s))) (i := 2) (j := 4)
    (l := 5) (by decide) (by decide) (by decide)
  have r1 := coboundary_mul_weight R ψ s (i := 2) (j := 4) (l := 5) (by decide) (by decide) (by decide)
  have r2 := coboundary_mul_weight R ψ (step₂₃₄ R s) (i := 1) (j := 3) (l := 5) (by decide)
    (by decide) (by decide)
  have r3 := coboundary_mul_weight R ψ (step₁₃₄ R (step₂₃₄ R s)) (i := 0) (j := 3) (l := 4)
    (by decide) (by decide) (by decide)
  have r4 := coboundary_mul_weight R ψ (step₁₂₄ R (step₁₃₄ R (step₂₃₄ R s))) (i := 0) (j := 1)
    (l := 2) (by decide) (by decide) (by decide)
  have hp := hR s
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄] at hp
  simp only [step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄] at l2 l3 l4 r2 r3 r4
  rw [hp] at l4
  have hw := weight_mul_weightInv ψ
    (onTriple R 0 1 2 (onTriple R 0 3 4 (onTriple R 1 3 5 (onTriple R 2 4 5 s))))
  simp only [Fin.prod_univ_four, leftInputs, rightInputs, Matrix.cons_val, step₁₂₃, step₁₂₄,
    step₁₃₄, step₂₃₄]
  set W := weight ψ (onTriple R 0 1 2 (onTriple R 0 3 4 (onTriple R 1 3 5 (onTriple R 2 4 5 s))))
  set Wi := weightInv ψ
    (onTriple R 0 1 2 (onTriple R 0 3 4 (onTriple R 1 3 5 (onTriple R 2 4 5 s))))
  set c1 := coboundary R ψ (readTriple s 0 1 2)
  set c2 := coboundary R ψ (readTriple (onTriple R 0 1 2 s) 0 3 4)
  set c3 := coboundary R ψ (readTriple (onTriple R 0 3 4 (onTriple R 0 1 2 s)) 1 3 5)
  set c4 := coboundary R ψ
    (readTriple (onTriple R 1 3 5 (onTriple R 0 3 4 (onTriple R 0 1 2 s))) 2 4 5)
  set d1 := coboundary R ψ (readTriple s 2 4 5)
  set d2 := coboundary R ψ (readTriple (onTriple R 2 4 5 s) 1 3 5)
  set d3 := coboundary R ψ (readTriple (onTriple R 1 3 5 (onTriple R 2 4 5 s)) 0 3 4)
  set d4 := coboundary R ψ
    (readTriple (onTriple R 0 3 4 (onTriple R 1 3 5 (onTriple R 2 4 5 s))) 0 1 2)
  linear_combination
    Wi * (c1 * c2 * c3 * l4 + c1 * c2 * l3 + c1 * l2 + l1 -
      (d1 * d2 * d3 * r4 + d1 * d2 * r3 + d1 * r2 + r1)) +
    -(c1 * c2 * c3 * c4 - d1 * d2 * d3 * d4) * hw

/-- The diagonal gauge operator: the basis vector of `s` is scaled by `W(s) = ∏ₘ ψ(sₘ)`. -/
noncomputable def gaugeOp (ψ : X → kˣ) : (State X →₀ k) →ₗ[k] (State X →₀ k) :=
  Finsupp.linearCombination k fun s ↦ weight ψ s • Finsupp.single s 1

theorem gaugeOp_single (ψ : X → kˣ) (s : State X) (c : k) :
    gaugeOp ψ (Finsupp.single s c) = Finsupp.single s (weight ψ s * c) := by
  simp [gaugeOp, Finsupp.linearCombination_single, Finsupp.smul_single, mul_comm]

/-- Korepanov–Sharygin–Talalaev, Theorem 4(b), on each triangle: twisting by `φ'` and by
`φ' · φ_ψ` are conjugate under the diagonal gauge `gaugeOp ψ` (distinct sites). Hence the two
twisted solutions of the linear tetrahedron equation are gauge equivalent. -/
theorem twistStep_gauge (R : Triple X → Triple X) (φ' : Triple X → k) (ψ : X → kˣ)
    {i j l : Fin 6} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    twistStep R φ' i j l ∘ₗ gaugeOp ψ =
      gaugeOp ψ ∘ₗ twistStep R (fun t ↦ φ' t * coboundary R ψ t) i j l := by
  refine Finsupp.lhom_ext fun s c ↦ ?_
  simp only [LinearMap.comp_apply, gaugeOp_single, twistStep_single]
  congr 1
  have h := coboundary_mul_weight R ψ s hij hil hjl
  linear_combination φ' (readTriple s i j l) * c * h.symm

end IntegrableSystems.Simplex.QuantumTetrahedron
