module

public import IntegrableSystems.Simplex.GaugeClass3.CurveDegree
public import IntegrableSystems.Simplex.GaugeClass3.GenericRigid

/-!
# Rigidity of curve families with a coordinate entry

Curve families `A(t) = [[a, b], [c, d]]` (`curveBlock a b c d`, entries in `K[X]`).

* *Symmetry* (`localEquation_swap`): `[[d, b], [c, a]]` (`swapB`) satisfies the local equation at
  the reversed triples `(z, y, x) ↦ (w, v, u)` exactly when `A` does at `(x, y, z) ↦ (u, v, w)`.
  It transports the degree bounds of `CurveDegree.lean` from `a` to `d`.
* *Wronskian rigidity* (`rigid_of_wr`): for affine entries let `wr p q = p₁ q₀ - p₀ q₁`. If
  `wr a c ≠ 0` or `wr b d ≠ 0`, the family is right rigid at every label with invertible block;
  if `wr a b ≠ 0` or `wr c d ≠ 0`, it is left rigid there. (Two labels with proportional columns
  or rows have equal parameters, since `p(s) q(t) - p(t) q(s) = wr p q · (s - t)`.)
* *Scalar families* (`false_of_scalar_lower`, `false_of_scalar_corner`): `c · M₀` with `M₀`
  constant and `c` a coordinate has no output at a generic input (entries `(0,0)`, `(1,0)`,
  resp. `(2,0)`, `(2,1)`, `(2,2)` contradict each other).
* *Core* (`core_lower`): over an algebraically closed field, if `c` is a coordinate, `deg b ≤ 1`,
  `det A ≠ 0`, `a, d` not both zero and the local equation has an output at a generic input, then
  `deg a ≤ 1`, `deg d ≤ 1` and not all four Wronskians vanish. Hence the family is right or left
  rigid at every label with invertible block.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass3

open Polynomial
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open scoped Matrix
open IntegrableSystems.Simplex.GaugeClass (dg)
open IntegrableSystems.Simplex.TGL2Algebraic (Generically)
open IntegrableSystems.Simplex.TGL2BirCurveGeneric.Classification (curveBlock)
open IntegrableSystems.Simplex.TGL2BirCurveClass (entry31 entry21 entry32)

variable {K : Type*} [Field K]

/-! ### The symmetry `a ↔ d` -/

section Swap

/-- Reverse a triple. -/
def revT {X : Type*} (q : Triple X) : Triple X := (q.2.2, q.2.1, q.1)

/-- `[[a, b], [c, d]] ↦ [[d, b], [c, a]]`. -/
def swapB (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K := !![M 1 1, M 0 1; M 1 0, M 0 0]

/-- The reversal permutation matrix. -/
def revM : Matrix (Fin 3) (Fin 3) K := !![0, 0, 1; 0, 1, 0; 1, 0, 0]

theorem revM_mul_revM_mul (M : Matrix (Fin 3) (Fin 3) K) : revM * (revM * M) = M := by
  rw [← Matrix.mul_assoc]
  have h : (revM : Matrix (Fin 3) (Fin 3) K) * revM = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [revM, Matrix.mul_apply, Fin.sum_univ_succ]
  rw [h, Matrix.one_mul]

theorem emb23_swapB (M : Matrix (Fin 2) (Fin 2) K) : emb23 (swapB M) = revM * (emb12 M)ᵀ * revM := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [emb12, emb23, swapB, revM]

theorem emb13_swapB (M : Matrix (Fin 2) (Fin 2) K) : emb13 (swapB M) = revM * (emb13 M)ᵀ * revM := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [emb13, swapB, revM]

theorem emb12_swapB (M : Matrix (Fin 2) (Fin 2) K) : emb12 (swapB M) = revM * (emb23 M)ᵀ * revM := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [emb12, emb23, swapB, revM]

private theorem conj3 (P Q S : Matrix (Fin 3) (Fin 3) K) :
    revM * Pᵀ * revM * (revM * Qᵀ * revM) * (revM * Sᵀ * revM) = revM * (S * Q * P)ᵀ * revM := by
  simp only [Matrix.transpose_mul, Matrix.mul_assoc, revM_mul_revM_mul]

private theorem conj_inj {P Q : Matrix (Fin 3) (Fin 3) K} (h : revM * Pᵀ * revM = revM * Qᵀ * revM) :
    P = Q := by
  have h1 := congrArg (fun M ↦ (revM * (M * revM))ᵀ) h
  simp only [Matrix.mul_assoc, revM_mul_revM_mul] at h1
  have h2 : ∀ M : Matrix (Fin 3) (Fin 3) K, M * revM * revM = M := fun M ↦ by
    rw [Matrix.mul_assoc]
    have h : (revM : Matrix (Fin 3) (Fin 3) K) * revM = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [revM, Matrix.mul_apply, Fin.sum_univ_succ]
    rw [h, Matrix.mul_one]
  simpa [Matrix.mul_assoc, ← Matrix.mul_assoc _ revM revM, h2] using h1

/-- **The symmetry `a ↔ d` of the local equation.** -/
theorem localEquation_swap {X : Type*} (A : X → Matrix (Fin 2) (Fin 2) K) (q q' : Triple X) :
    LocalEquation (fun x ↦ swapB (A x)) (revT q) (revT q') ↔ LocalEquation A q q' := by
  unfold LocalEquation
  simp only [revT, emb12_swapB, emb13_swapB, emb23_swapB, conj3]
  exact ⟨conj_inj, fun h ↦ by rw [h]⟩

theorem swapB_curveBlock (a b c d : K[X]) (t : K) :
    swapB (curveBlock a b c d t) = curveBlock d b c a t := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The local map of the swapped family. -/
def swapR {X : Type*} (R : Triple X → Triple X) (q : Triple X) : Triple X := revT (R (revT q))

/-- Generic outputs transfer to the swapped family. -/
theorem generically_swap {a b c d : K[X]} {R : Triple K → Triple K}
    (hE : Generically fun q : Fin 3 → K ↦
      LocalEquation (curveBlock a b c d) (q 0, q 1, q 2) (R (q 0, q 1, q 2))) :
    Generically fun q : Fin 3 → K ↦
      LocalEquation (curveBlock d b c a) (q 0, q 1, q 2) (swapR R (q 0, q 1, q 2)) := by
  have hf : Function.Injective (![2, 1, 0] : Fin 3 → Fin 3) := by decide
  refine (TGL2BirCurveGeneric.generically_comp_injective _ hf hE).mono fun q hq ↦ ?_
  have e := (localEquation_swap (curveBlock a b c d) (q 2, q 1, q 0) (R (q 2, q 1, q 0))).mpr hq
  have hfun : (fun t ↦ swapB (curveBlock a b c d t)) = curveBlock d b c a :=
    funext (swapB_curveBlock a b c d)
  rw [hfun] at e
  exact e

end Swap

/-! ### Wronskian rigidity -/

section Wronskian

/-- The Wronskian `p₁ q₀ - p₀ q₁` of two affine polynomials. -/
def wr (p q : K[X]) : K := p.coeff 1 * q.coeff 0 - p.coeff 0 * q.coeff 1

theorem wr_comm (p q : K[X]) : wr q p = -wr p q := by unfold wr; ring

theorem wr_C_mul (α : K) (p q : K[X]) : wr (C α * p) q = α * wr p q := by
  simp only [wr, coeff_C_mul]
  ring

theorem wr_C_mul_right (α : K) (p q : K[X]) : wr p (C α * q) = α * wr p q := by
  simp only [wr, coeff_C_mul]
  ring

theorem eq_of_wr {p q : K[X]} (hp : p.natDegree ≤ 1) (hq : q.natDegree ≤ 1) (hw : wr p q ≠ 0)
    {s t : K} (h : p.eval s * q.eval t = p.eval t * q.eval s) : s = t := by
  rw [eq_X_add_C_of_natDegree_le_one hp, eq_X_add_C_of_natDegree_le_one hq] at h
  simp only [eval_add, eval_mul, eval_C, eval_X] at h
  have h' : wr p q * (s - t) = 0 := by unfold wr; linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hw)

/-- An affine polynomial with vanishing Wronskian against a coordinate is a multiple of it. -/
theorem eq_C_mul_of_wr {p c : K[X]} {c₁ c₀ : K} (hc : c = C c₁ * X + C c₀) (hc₁ : c₁ ≠ 0)
    (hp : p.natDegree ≤ 1) (hw : wr p c = 0) : p = C (p.coeff 1 / c₁) * c := by
  have hc1 : c.coeff 1 = c₁ := by simp [hc]
  have hc0 : c.coeff 0 = c₀ := by simp [hc]
  unfold wr at hw
  rw [hc1, hc0] at hw
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hp]
  rw [hc, mul_add, ← mul_assoc, ← C_mul, ← C_mul, div_mul_cancel₀ _ hc₁]
  congr 2
  field_simp
  linear_combination -hw

private theorem dg_eq_one_of {M : Matrix (Fin 2) (Fin 2) K} (hM : M.det ≠ 0) {α β : Kˣ}
    (h : M * dg (α : K) (β : K) = M * 1) : α = 1 ∧ β = 1 := by
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM)
  have e := hu.mul_left_cancel h
  have e0 := congrFun (congrFun e 0) 0
  have e1 := congrFun (congrFun e 1) 1
  simp [dg] at e0 e1
  exact ⟨e0, e1⟩

variable {a b c d : K[X]}

theorem curve_right_entries {s t : K} {α β : K}
    (h : curveBlock a b c d s = curveBlock a b c d t * dg α β) :
    a.eval s = a.eval t * α ∧ b.eval s = b.eval t * β ∧ c.eval s = c.eval t * α ∧
      d.eval s = d.eval t * β := by
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e10 := congrFun (congrFun h 1) 0
  have e11 := congrFun (congrFun h 1) 1
  simp [curveBlock, dg, Matrix.mul_apply, Fin.sum_univ_succ] at e00 e01 e10 e11
  exact ⟨e00, e01, e10, e11⟩

theorem curve_left_entries {s t : K} {α β : K}
    (h : curveBlock a b c d s = dg α β * curveBlock a b c d t) :
    a.eval s = α * a.eval t ∧ b.eval s = α * b.eval t ∧ c.eval s = β * c.eval t ∧
      d.eval s = β * d.eval t := by
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e10 := congrFun (congrFun h 1) 0
  have e11 := congrFun (congrFun h 1) 1
  simp [curveBlock, dg, Matrix.mul_apply, Fin.sum_univ_succ] at e00 e01 e10 e11
  exact ⟨e00, e01, e10, e11⟩

/-- Proportional columns `(p, q)` at two labels force equal labels. -/
theorem rightRigidAt_of_cols (ha : a.natDegree ≤ 1) (hb : b.natDegree ≤ 1)
    (hc : c.natDegree ≤ 1) (hd : d.natDegree ≤ 1) (hw : wr a c ≠ 0 ∨ wr b d ≠ 0) (t : K)
    (hdet : (curveBlock a b c d t).det ≠ 0) : RightRigidAt (curveBlock a b c d) t := by
  intro s α β h
  obtain ⟨e0, e1, e2, e3⟩ := curve_right_entries h
  have hst : s = t := by
    rcases hw with hw | hw
    · exact eq_of_wr ha hc hw (by rw [e0, e2]; ring)
    · exact eq_of_wr hb hd hw (by rw [e1, e3]; ring)
  subst hst
  exact dg_eq_one_of hdet (by rw [← h, Matrix.mul_one])

/-- Proportional rows at two labels force equal labels. -/
theorem leftRigidAt_of_rows (ha : a.natDegree ≤ 1) (hb : b.natDegree ≤ 1)
    (hc : c.natDegree ≤ 1) (hd : d.natDegree ≤ 1) (hw : wr a b ≠ 0 ∨ wr c d ≠ 0) (t : K)
    (hdet : (curveBlock a b c d t).det ≠ 0) : LeftRigidAt (curveBlock a b c d) t := by
  intro s α β h
  obtain ⟨e0, e1, e2, e3⟩ := curve_left_entries h
  have hst : s = t := by
    rcases hw with hw | hw
    · exact eq_of_wr ha hb hw (by rw [e0, e1]; ring)
    · exact eq_of_wr hc hd hw (by rw [e2, e3]; ring)
  subst hst
  have hu : IsUnit (curveBlock a b c d s) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have e : dg (α : K) (β : K) = 1 := hu.mul_right_cancel (by rw [← h, Matrix.one_mul])
  have f0 := congrFun (congrFun e 0) 0
  have f1 := congrFun (congrFun e 1) 1
  simp [dg] at f0 f1
  exact ⟨f0, f1⟩

/-- All four Wronskians vanish. -/
def AllWr0 (a b c d : K[X]) : Prop := wr a c = 0 ∧ wr b d = 0 ∧ wr a b = 0 ∧ wr c d = 0

/-- **Wronskian rigidity.** A curve family with affine entries whose four Wronskians do not all
vanish is right rigid at every label with invertible block, or left rigid at every such label. -/
theorem rigid_of_wr (ha : a.natDegree ≤ 1) (hb : b.natDegree ≤ 1) (hc : c.natDegree ≤ 1)
    (hd : d.natDegree ≤ 1) (hW : ¬ AllWr0 a b c d) :
    (∀ t, (curveBlock a b c d t).det ≠ 0 → RightRigidAt (curveBlock a b c d) t) ∨
      (∀ t, (curveBlock a b c d t).det ≠ 0 → LeftRigidAt (curveBlock a b c d) t) := by
  by_cases h1 : wr a c ≠ 0 ∨ wr b d ≠ 0
  · exact Or.inl fun t ht ↦ rightRigidAt_of_cols ha hb hc hd h1 t ht
  · refine Or.inr fun t ht ↦ leftRigidAt_of_rows ha hb hc hd ?_ t ht
    by_contra h2
    push_neg at h1 h2
    exact hW ⟨h1.1, h1.2, h2.1, h2.2⟩

theorem allWr0_transpose (h : AllWr0 a c b d) : AllWr0 a b c d :=
  ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩

end Wronskian

/-! ### Scalar multiples of a coordinate have no generic output -/

section Scalar

theorem generically_eval3_ne_zero [Infinite K] {p : K[X]} (hp : p ≠ 0) (i : Fin 3) :
    Generically fun q : Fin 3 → K ↦ p.eval (q i) ≠ 0 := by
  refine ⟨aeval (MvPolynomial.X i) p, fun h0 ↦ hp ?_, fun q hq ↦ by
    rwa [eval_aeval, MvPolynomial.eval_X] at hq⟩
  refine eq_zero_of_infinite_isRoot p (Set.infinite_univ.mono fun t _ ↦ ?_)
  have e := congrArg (MvPolynomial.eval (fun _ ↦ t)) h0
  rwa [eval_aeval, MvPolynomial.eval_X, map_zero] at e

/-- A polynomial expression in the coordinate values that is `-1` at one point is generically
nonzero. -/
private theorem generically_ne_zero_of {F : (Fin 3 → K) → K} (G : MvPolynomial (Fin 3) K)
    (hG : ∀ q, MvPolynomial.eval q G = F q) (q₀ : Fin 3 → K) (h₀ : F q₀ = -1) :
    Generically fun q ↦ F q ≠ 0 :=
  ⟨G, fun h0 ↦ by
    have := hG q₀
    rw [h0, map_zero, h₀] at this
    exact one_ne_zero (neg_eq_zero.mp this.symm), fun q hq ↦ by rwa [hG] at hq⟩

variable {c : K[X]} {c₁ c₀ : K} (hc : c = C c₁ * X + C c₀) (hc₁ : c₁ ≠ 0)
include hc hc₁

theorem c_ne_zero : c ≠ 0 := by
  intro h0
  have := congrArg (eval ((1 - c₀) / c₁)) h0
  rw [eval_affine_inv hc hc₁, eval_zero] at this
  exact one_ne_zero this

theorem eval_c_root : c.eval (-c₀ / c₁) = 0 := by
  rw [eval_affine hc]
  field_simp
  ring

theorem eval_c_one : c.eval ((1 - c₀) / c₁) = 1 := eval_affine_inv hc hc₁ 1

variable [Infinite K]

/-- **`c · [[α, β], [1, δ]]` has no output at a generic input** (`α ≠ 0`). -/
theorem false_of_scalar_lower {α β δ : K} (hα : α ≠ 0) {R : Triple K → Triple K}
    (hE : Generically fun q : Fin 3 → K ↦
      LocalEquation (curveBlock (C α * c) (C β * c) c (C δ * c)) (q 0, q 1, q 2)
        (R (q 0, q 1, q 2))) : False := by
  have hG : Generically fun q : Fin 3 → K ↦
      c.eval (q 1) - β * c.eval (q 1) * c.eval (q 2) - c.eval (q 2) ≠ 0 :=
    generically_ne_zero_of
      (aeval (MvPolynomial.X 1) c - MvPolynomial.C β * aeval (MvPolynomial.X 1) c *
        aeval (MvPolynomial.X 2) c - aeval (MvPolynomial.X 2) c)
      (fun q ↦ by simp [eval_aeval]) ![0, -c₀ / c₁, (1 - c₀) / c₁]
      (by simp [eval_c_root hc hc₁, eval_c_one hc hc₁])
  obtain ⟨q, ⟨hq, hx⟩, hg⟩ :=
    ((hE.and (generically_eval3_ne_zero (c_ne_zero hc hc₁) 0)).and hG).exists_point
  have h00 := entry00 _ _ _ _ hq
  have h21 := entry21 _ _ _ _ hq
  simp only [eval_mul, eval_C] at h00 h21
  apply mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα) hx) hg
  linear_combination α * h21 - h00

/-- **`c · [[0, β], [1, δ]]` has no output at a generic input.** -/
theorem false_of_scalar_corner {β δ : K} {R : Triple K → Triple K}
    (hE : Generically fun q : Fin 3 → K ↦
      LocalEquation (curveBlock 0 (C β * c) c (C δ * c)) (q 0, q 1, q 2)
        (R (q 0, q 1, q 2))) (hδ : δ ≠ 0) : False := by
  have hG : Generically fun q : Fin 3 → K ↦
      c.eval (q 1) - β * c.eval (q 0) * c.eval (q 1) - c.eval (q 0) ≠ 0 :=
    generically_ne_zero_of
      (aeval (MvPolynomial.X 1) c - MvPolynomial.C β * aeval (MvPolynomial.X 0) c *
        aeval (MvPolynomial.X 1) c - aeval (MvPolynomial.X 0) c)
      (fun q ↦ by simp [eval_aeval]) ![(1 - c₀) / c₁, -c₀ / c₁, 0]
      (by simp [eval_c_root hc hc₁, eval_c_one hc hc₁])
  obtain ⟨q, ⟨hq, hz⟩, hg⟩ :=
    ((hE.and (generically_eval3_ne_zero (c_ne_zero hc hc₁) 2)).and hG).exists_point
  have h22 := entry22d _ _ _ _ hq
  have h32 := entry32 _ _ _ _ hq
  simp only [eval_mul, eval_C] at h22 h32
  apply mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hδ) hz) hg
  linear_combination δ * h32 - h22

end Scalar

/-! ### The core: a coordinate lower-left entry -/

section Core

variable [IsAlgClosed K] {a b c d : K[X]} {c₁ c₀ : K} (hc : c = C c₁ * X + C c₀) (hc₁ : c₁ ≠ 0)
include hc hc₁

/-- **Core.** A curve family whose lower-left entry is a coordinate, with `deg b ≤ 1`, invertible
generic blocks, diagonal not identically zero and an output at a generic input, has affine
diagonal entries and Wronskians that do not all vanish. -/
theorem core_lower (hb1 : b.natDegree ≤ 1) (hdet : a * d - b * c ≠ 0) (hz : ¬ (a = 0 ∧ d = 0))
    {R : Triple K → Triple K}
    (hE : Generically fun q : Fin 3 → K ↦
      LocalEquation (curveBlock a b c d) (q 0, q 1, q 2) (R (q 0, q 1, q 2))) :
    a.natDegree ≤ 1 ∧ d.natDegree ≤ 1 ∧ ¬ AllWr0 a b c d := by
  have hcdeg : c.natDegree ≤ 1 := by rw [hc]; exact natDegree_linear_le
  have hcc1 : c.coeff 1 = c₁ := by simp [hc]
  have hE' := generically_swap hE
  by_cases ha : a = 0
  · subst ha
    have hd : d ≠ 0 := fun h ↦ hz ⟨rfl, h⟩
    have hb : b ≠ 0 := by rintro rfl; simp at hdet
    have hdd := natDegree_lowerRight_le_one_of_zero hc hc₁ hb hd hE
    refine ⟨by simp, hdd, fun ⟨_, hbd, _, hcd⟩ ↦ ?_⟩
    have hdc := eq_C_mul_of_wr hc hc₁ hdd (by rw [wr_comm, hcd, neg_zero])
    have hδ : d.coeff 1 / c₁ ≠ 0 := by
      intro h0
      rw [h0, C_0, zero_mul] at hdc
      exact hd hdc
    have hbc := eq_C_mul_of_wr hc hc₁ hb1 (by
      rw [hdc, wr_C_mul_right] at hbd
      exact (mul_eq_zero.mp hbd).resolve_left hδ)
    rw [hbc, hdc] at hE
    exact false_of_scalar_corner hc hc₁ hE hδ
  by_cases hd : d = 0
  · subst hd
    have hb : b ≠ 0 := by rintro rfl; simp at hdet
    have had := natDegree_lowerRight_le_one_of_zero hc hc₁ hb ha hE'
    refine ⟨had, by simp, fun ⟨hac, _, hab, _⟩ ↦ ?_⟩
    have hac' := eq_C_mul_of_wr hc hc₁ had hac
    have hα : a.coeff 1 / c₁ ≠ 0 := by
      intro h0
      rw [h0, C_0, zero_mul] at hac'
      exact ha hac'
    have hbc := eq_C_mul_of_wr hc hc₁ hb1 (by
      rw [hac', wr_C_mul] at hab
      rw [wr_comm, (mul_eq_zero.mp hab).resolve_left hα, neg_zero])
    rw [hbc, hac'] at hE'
    exact false_of_scalar_corner hc hc₁ hE' hα
  have had := natDegree_upperLeft_le_one hc hc₁ ha hd hdet hE
  have hdd := natDegree_upperLeft_le_one hc hc₁ hd ha (by rwa [mul_comm d a]) hE'
  refine ⟨had, hdd, fun ⟨hac, _, hab, hcd⟩ ↦ ?_⟩
  have hac' := eq_C_mul_of_wr hc hc₁ had hac
  have hα : a.coeff 1 / c₁ ≠ 0 := by
    intro h0
    rw [h0, C_0, zero_mul] at hac'
    exact ha hac'
  have hdc := eq_C_mul_of_wr hc hc₁ hdd (by rw [wr_comm, hcd, neg_zero])
  have hbc := eq_C_mul_of_wr hc hc₁ hb1 (by
    rw [hac', wr_C_mul] at hab
    rw [wr_comm, (mul_eq_zero.mp hab).resolve_left hα, neg_zero])
  rw [hbc, hac', hdc] at hE
  exact false_of_scalar_lower hc hc₁ hα hE

end Core

end IntegrableSystems.Simplex.GaugeClass3
