module

public import IntegrableSystems.Simplex.GaugeClass3.GenericRigid

/-!
# Projective rigidity, endpoint-slot scalars, and equivalence of `PGL₂`-TE and `GL₂`-TE

For homogeneous cones `X ⊂ GL₂(K)` (such as the hyperplane `a = β b + γ c`, the quadratic cone
`α a d + β b c + γ b d + δ c d = 0`, and every 3-fold in Class `B₄`: `F₁(ρ) a + F₂(ρ) b + F₃(ρ) c = 0`),
right and left multiplication by `diag(α, β)` cannot force `α = β = 1` (scalars preserve the cone),
but DO force `α = β` (**projective rigidity**).

This file proves three structural theorems over every field `K`:

1. **Endpoint-slot scalar agreement (`slot0_scalar_of_projRightRigidAt`,
   `slot5_scalar_of_projLeftRigidAt`):** if `labels A t = act6 g (labels A s)` and `A` is
   projectively right-rigid at `s 0` (resp. projectively left-rigid at `s 5`), then `g.1 0 = g.1 1`
   (resp. `g.2 2 = g.2 3`), so `A (t 0)` is a pure scalar multiple of `A (s 0)` (resp. `A (t 5)`
   is a pure scalar multiple of `A (s 5)`).

2. **No nontrivial pure-scalar six-factor gauge (`eq_one_of_all_slots_scalar`):** if `s : Blocks K`
   has all four entries of slots `1, 2, 3, 4` nonzero and `act6 g s` is a pure scalar multiple of
   `s` in each of slots `1, 2, 3, 4`, then `g = 1`! Consequently (`paths_eq_of_proj_paths_eq`),
   for any family off the coordinate hyperplanes, **projective `PGL₂`-TE is equivalent to actual
   `GL₂`-TE** — a cone cannot satisfy `PGL₂`-TE on all six slots without satisfying `GL₂`-TE!

3. **Class `B₄` cones are projectively rigid on both sides (`projRightRigidAt_classB4`,
   `projLeftRigidAt_classB4`):** every cone `F₁(bc/ad) a + F₂(bc/ad) b + F₃(bc/ad) c = 0` is
   projectively right- and left-rigid at every point with `a, b, c, d, F₂(ρ), F₃(ρ) ≠ 0`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold

open Matrix GroupTetrahedronMaps RefactorizationPrinciple TrackT.LaxEmbeddingBridge
open GaugeClass GaugeClass3

variable {K X : Type*} [Field K]

/-- Projective right rigidity at `x`: `A y = A x * diag(α, β)` forces `α = β`. -/
def ProjRightRigidAt (A : X → Matrix (Fin 2) (Fin 2) K) (x : X) : Prop :=
  ∀ (y : X) (α β : Kˣ), A y = A x * dg (α : K) (β : K) → α = β

/-- Projective left rigidity at `x`: `A y = diag(α, β) * A x` forces `α = β`. -/
def ProjLeftRigidAt (A : X → Matrix (Fin 2) (Fin 2) K) (x : X) : Prop :=
  ∀ (y : X) (α β : Kˣ), A y = dg (α : K) (β : K) * A x → α = β

theorem mul_dg_same (M : Matrix (Fin 2) (Fin 2) K) (l : K) : M * dg l l = l • M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dg, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem dg_same_mul (M : Matrix (Fin 2) (Fin 2) K) (l : K) : dg l l * M = l • M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dg, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Endpoint-slot scalar agreement from projective rigidity -/

theorem slot0_scalar_of_projRightRigidAt {A : X → Matrix (Fin 2) (Fin 2) K} {s t : State X}
    (hR : ProjRightRigidAt A (s 0)) {g : Gauge6 K} (hg : labels A t = act6 g (labels A s)) :
    g.1 0 = g.1 1 ∧ A (t 0) = (g.1 0 : K) • A (s 0) := by
  have h0 : A (t 0) = A (s 0) * dg (g.1 0 : K) (g.1 1 : K) := congrFun hg 0
  have heq : g.1 0 = g.1 1 := hR (t 0) (g.1 0) (g.1 1) h0
  refine ⟨heq, ?_⟩
  rw [h0, ← heq, mul_dg_same]

theorem slot5_scalar_of_projLeftRigidAt {A : X → Matrix (Fin 2) (Fin 2) K} {s t : State X}
    (hL : ProjLeftRigidAt A (s 5)) {g : Gauge6 K} (hg : labels A t = act6 g (labels A s)) :
    g.2 2 = g.2 3 ∧ A (t 5) = ((g.2 2)⁻¹ : Kˣ).val • A (s 5) := by
  have h5 : A (t 5) = dg (((g.2 2)⁻¹ : Kˣ) : K) (((g.2 3)⁻¹ : Kˣ) : K) * A (s 5) := congrFun hg 5
  have hinv : (g.2 2)⁻¹ = (g.2 3)⁻¹ := hL (t 5) (g.2 2)⁻¹ (g.2 3)⁻¹ h5
  have heq : g.2 2 = g.2 3 := inv_inj.mp hinv
  refine ⟨heq, ?_⟩
  rw [h5, ← heq, dg_same_mul]

/-! ### No nontrivial pure-scalar six-factor gauge -/

/-- If `dg a b * M * dg c d = l • M` and all four entries of `M` are nonzero, then `a = b` and
`c = d` (and `a * c = l`). -/
private theorem eq_of_dg_mul_dg_eq_smul {M : Matrix (Fin 2) (Fin 2) K}
    (h00 : M 0 0 ≠ 0) (h01 : M 0 1 ≠ 0) (h10 : M 1 0 ≠ 0) (h11 : M 1 1 ≠ 0)
    {a b c d l : K} (h : dg a b * M * dg c d = l • M) :
    a * c = l ∧ a * d = l ∧ b * c = l ∧ b * d = l := by
  have e00 : a * M 0 0 * c = l * M 0 0 := by
    simpa [dg, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] using
      congrFun (congrFun h 0) 0
  have e01 : a * M 0 1 * d = l * M 0 1 := by
    simpa [dg, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] using
      congrFun (congrFun h 0) 1
  have e10 : b * M 1 0 * c = l * M 1 0 := by
    simpa [dg, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] using
      congrFun (congrFun h 1) 0
  have e11 : b * M 1 1 * d = l * M 1 1 := by
    simpa [dg, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] using
      congrFun (congrFun h 1) 1
  refine ⟨mul_right_cancel₀ h00 (by linear_combination e00),
    mul_right_cancel₀ h01 (by linear_combination e01),
    mul_right_cancel₀ h10 (by linear_combination e10),
    mul_right_cancel₀ h11 (by linear_combination e11)⟩

/-- **No nontrivial pure-scalar six-factor gauge.**
If `s : Blocks K` has nonzero entries in slots `1, 2, 3, 4` and `act6 g s` differs from `s` by a
pure scalar in each of slots `1, 2, 3, 4`, then `g = 1`. -/
theorem eq_one_of_all_slots_scalar {s : Blocks K}
    (hnz : ∀ i : Fin 6, i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 →
      s i 0 0 ≠ 0 ∧ s i 0 1 ≠ 0 ∧ s i 1 0 ≠ 0 ∧ s i 1 1 ≠ 0)
    {g : Gauge6 K} (hsc : ∀ i : Fin 6, i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 →
      ∃ l : K, act6 g s i = l • s i) : g = 1 := by
  obtain ⟨p, q⟩ := g
  obtain ⟨l₁, h1⟩ := hsc 1 (Or.inl rfl)
  obtain ⟨l₂, h2⟩ := hsc 2 (Or.inr (Or.inl rfl))
  obtain ⟨l₃, h3⟩ := hsc 3 (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨l₄, h4⟩ := hsc 4 (Or.inr (Or.inr (Or.inr rfl)))
  have nz1 := hnz 1 (Or.inl rfl)
  have nz2 := hnz 2 (Or.inr (Or.inl rfl))
  have nz3 := hnz 3 (Or.inr (Or.inr (Or.inl rfl)))
  have nz4 := hnz 4 (Or.inr (Or.inr (Or.inr rfl)))
  -- Slot 1: diag(p0⁻¹, 1) s₁ diag(q0, p2) = l₁ s₁ => p0 = 1 and q0 = p2
  obtain ⟨s1_00, s1_01, s1_10, s1_11⟩ := eq_of_dg_mul_dg_eq_smul nz1.1 nz1.2.1 nz1.2.2.1 nz1.2.2.2 h1
  have hp0 : p 0 = 1 := by
    apply Units.ext
    have hq0ne : (q 0 : K) ≠ 0 := (q 0).ne_zero
    have hinv : ((p 0)⁻¹ : K) = 1 := by
      apply mul_right_cancel₀ hq0ne
      simpa [s1_10] using s1_00
    simpa using congrArg Inv.inv hinv
  have hq0_eq_p2 : q 0 = p 2 := Units.ext (by
    have hq0_l : (q 0 : K) = l₁ := by simpa using s1_10
    have hp2_l : (p 2 : K) = l₁ := by simpa using s1_11
    rw [hq0_l, hp2_l])
  -- Slot 3: diag(q0⁻¹, 1) s₃ diag(1, p3) = l₃ s₃ => q0 = 1 and p3 = 1
  obtain ⟨s3_00, s3_01, s3_10, s3_11⟩ := eq_of_dg_mul_dg_eq_smul nz3.1 nz3.2.1 nz3.2.2.1 nz3.2.2.2 h3
  have hl3 : l₃ = 1 := by simpa using s3_10.symm
  have hq0 : q 0 = 1 := Units.ext (by
    have hinv : ((q 0)⁻¹ : K) = 1 := by simpa [hl3] using s3_00
    simpa using congrArg Inv.inv hinv)
  have hp3 : p 3 = 1 := Units.ext (by simpa [hl3] using s3_11)
  have hp2 : p 2 = 1 := hq0_eq_p2.symm.trans hq0
  -- Slot 4: diag(q1⁻¹, p3⁻¹) s₄ diag(1, q3) = l₄ s₄ => q1 = 1 and q3 = 1
  obtain ⟨s4_00, s4_01, s4_10, s4_11⟩ := eq_of_dg_mul_dg_eq_smul nz4.1 nz4.2.1 nz4.2.2.1 nz4.2.2.2 h4
  have hl4 : l₄ = 1 := by simpa [hp3] using s4_10.symm
  have hq1 : q 1 = 1 := Units.ext (by
    have hinv : ((q 1)⁻¹ : K) = 1 := by simpa [hl4] using s4_00
    simpa using congrArg Inv.inv hinv)
  have hq3 : q 3 = 1 := Units.ext (by simpa [hp3, hl4] using s4_11)
  -- Slot 2: diag(p1⁻¹, p2⁻¹) s₂ diag(q1, q2) = l₂ s₂ => p1 = 1 and q2 = 1
  obtain ⟨s2_00, s2_01, s2_10, s2_11⟩ := eq_of_dg_mul_dg_eq_smul nz2.1 nz2.2.1 nz2.2.2.1 nz2.2.2.2 h2
  have hl2 : l₂ = 1 := by simpa [hp2, hq1] using s2_10.symm
  have hp1 : p 1 = 1 := Units.ext (by
    have hinv : ((p 1)⁻¹ : K) = 1 := by simpa [hq1, hl2] using s2_00
    simpa using congrArg Inv.inv hinv)
  have hq2 : q 2 = 1 := Units.ext (by simpa [hp2, hl2] using s2_11)
  have hp : p = 1 := funext fun r ↦ by fin_cases r <;> assumption
  have hq : q = 1 := funext fun r ↦ by fin_cases r <;> assumption
  rw [hp, hq]; rfl

/-- **Projective `PGL₂`-TE implies `GL₂`-TE** at any state whose left endpoint lies in `Omega6`
with nonzero entries in slots `1, 2, 3, 4` and whose right endpoint is invertible. -/
theorem paths_eq_of_proj_paths_eq (A : X → Matrix (Fin 2) (Fin 2) K)
    (R : Triple X → Triple X) (D : Triple X → Prop)
    (hD : ∀ q, D q → ∀ q', LocalEquation A q q' ↔ q' = R q)
    (s : State X) (hs : PathsDomain R D s)
    (hΩ : Omega6 (labels A (leftPath R s)))
    (hdet : ∀ i, (A (rightPath R s i)).det ≠ 0)
    (hnz : ∀ i : Fin 6, i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 →
      A (leftPath R s i) 0 0 ≠ 0 ∧ A (leftPath R s i) 0 1 ≠ 0 ∧
      A (leftPath R s i) 1 0 ≠ 0 ∧ A (leftPath R s i) 1 1 ≠ 0)
    (hproj : ∀ i : Fin 6, ∃ l : K, A (rightPath R s i) = l • A (leftPath R s i)) :
    leftPath R s = rightPath R s := by
  obtain ⟨g, hg⟩ := exists_endpoint_gauge A R D hD s hs hΩ hdet
  refine paths_eq_of_gauge_one A R D hD s hs hg ?_
  refine eq_one_of_all_slots_scalar hnz fun i _ ↦ ?_
  obtain ⟨l, hl⟩ := hproj i
  have hgi : A (rightPath R s i) = act6 g (labels A (leftPath R s)) i := congrFun hg i
  exact ⟨l, hgi.symm.trans hl⟩

/-! ### Class `B₄` cones are projectively rigid on both sides -/

/-- The cross-ratio `ρ(M) = (b * c) / (a * d)` of a `2 × 2` matrix. -/
def crossRatio (M : Matrix (Fin 2) (Fin 2) K) : K := (M 0 1 * M 1 0) / (M 0 0 * M 1 1)

theorem crossRatio_mul_dg (M : Matrix (Fin 2) (Fin 2) K) {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) :
    crossRatio (M * dg α β) = crossRatio M := by
  simp only [crossRatio, dg, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, add_zero, zero_add]
  field_simp

theorem crossRatio_dg_mul (M : Matrix (Fin 2) (Fin 2) K) {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) :
    crossRatio (dg α β * M) = crossRatio M := by
  simp only [crossRatio, dg, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    add_zero, zero_add, zero_mul]
  field_simp

/-- Every Class `B₄` cone `F₁(ρ) a + F₂(ρ) b + F₃(ρ) c = 0` is projectively right-rigid at every
label where `b ≠ 0` and `F₂(ρ) ≠ 0`. -/
theorem projRightRigidAt_classB4 (F₁ F₂ F₃ : K → K) (A : X → Matrix (Fin 2) (Fin 2) K)
    (hX : ∀ y, F₁ (crossRatio (A y)) * A y 0 0 + F₂ (crossRatio (A y)) * A y 0 1 +
      F₃ (crossRatio (A y)) * A y 1 0 = 0)
    (x : X) (hb : A x 0 1 ≠ 0) (hF2 : F₂ (crossRatio (A x)) ≠ 0) :
    ProjRightRigidAt A x := by
  intro y α β hy
  have hx := hX x
  have hy_eq := hX y
  rw [hy, crossRatio_mul_dg _ α.ne_zero β.ne_zero] at hy_eq
  have e00 : (A x * dg (α : K) (β : K)) 0 0 = A x 0 0 * α := by
    simp [dg, Matrix.mul_apply, Fin.sum_univ_two]
  have e01 : (A x * dg (α : K) (β : K)) 0 1 = A x 0 1 * β := by
    simp [dg, Matrix.mul_apply, Fin.sum_univ_two]
  have e10 : (A x * dg (α : K) (β : K)) 1 0 = A x 1 0 * α := by
    simp [dg, Matrix.mul_apply, Fin.sum_univ_two]
  rw [e00, e01, e10] at hy_eq
  have hdiff : ((β : K) - (α : K)) * (F₂ (crossRatio (A x)) * A x 0 1) = 0 := by
    linear_combination hy_eq - (α : K) * hx
  have hba : (β : K) - (α : K) = 0 := (mul_eq_zero.mp hdiff).resolve_right (mul_ne_zero hF2 hb)
  exact Units.ext (sub_eq_zero.mp hba).symm

/-- Every Class `B₄` cone `F₁(ρ) a + F₂(ρ) b + F₃(ρ) c = 0` is projectively left-rigid at every
label where `c ≠ 0` and `F₃(ρ) ≠ 0`. -/
theorem projLeftRigidAt_classB4 (F₁ F₂ F₃ : K → K) (A : X → Matrix (Fin 2) (Fin 2) K)
    (hX : ∀ y, F₁ (crossRatio (A y)) * A y 0 0 + F₂ (crossRatio (A y)) * A y 0 1 +
      F₃ (crossRatio (A y)) * A y 1 0 = 0)
    (x : X) (hc : A x 1 0 ≠ 0) (hF3 : F₃ (crossRatio (A x)) ≠ 0) :
    ProjLeftRigidAt A x := by
  intro y α β hy
  have hx := hX x
  have hy_eq := hX y
  rw [hy, crossRatio_dg_mul _ α.ne_zero β.ne_zero] at hy_eq
  have e00 : (dg (α : K) (β : K) * A x) 0 0 = α * A x 0 0 := by
    simp [dg, Matrix.mul_apply, Fin.sum_univ_two]
  have e01 : (dg (α : K) (β : K) * A x) 0 1 = α * A x 0 1 := by
    simp [dg, Matrix.mul_apply, Fin.sum_univ_two]
  have e10 : (dg (α : K) (β : K) * A x) 1 0 = β * A x 1 0 := by
    simp [dg, Matrix.mul_apply, Fin.sum_univ_two]
  rw [e00, e01, e10] at hy_eq
  have hdiff : ((β : K) - (α : K)) * (F₃ (crossRatio (A x)) * A x 1 0) = 0 := by
    linear_combination hy_eq - (α : K) * hx
  have hba : (β : K) - (α : K) = 0 := (mul_eq_zero.mp hdiff).resolve_right (mul_ne_zero hF3 hc)
  exact Units.ext (sub_eq_zero.mp hba).symm

end IntegrableSystems.Simplex.ThreeFold
