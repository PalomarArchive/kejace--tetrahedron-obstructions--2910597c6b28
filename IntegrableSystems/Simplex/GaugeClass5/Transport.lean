module

public import IntegrableSystems.Simplex.GaugeClass4.LocalGauge

/-!
# Relation transport and the uniqueness constraints on relations

A *relation* of a shared family `A : X → M₂(K)` at a label `x` is a label `x₁` with
`A x₁ = D₁ · A x · D₂` for diagonal `D₁, D₂`; right relations have `D₁ = 1`, left relations
`D₂ = 1`. Non-rigidity (`GaugeClass3.RightRigidAt`, `LeftRigidAt`) is the existence of a
nontrivial right (left) relation.

This file proves, for every field and every shared family, the two pointwise mechanisms behind the
constant-stabilizer reduction of S-RIGID (`scripts/cas/gauge_class4/fb_sigma.py`):

* **Transport** (`rightInput_transport`, `leftInput_transport`, `rightOutput_transport`,
  `leftOutput_transport`). A right relation at the first input `x`, or a left relation at the last
  input `z`, is carried to relations at all three outputs of every local solution of the moved
  input; a right relation at the last output `w`, or a left relation at the first output `u`, is
  carried to all three inputs. For instance, if `(x, y, z) ↦ (u, v, w)` and `(x₁, y, z) ↦
  (u₁, v₁, w₁)` are local solutions with `A x₁ = A x · diag(α, β)`, then for some units
  `e₁, e₂, f`

      A u₁ = A u · diag(e₁, e₂),  A v₁ = diag(1/e₁, 1) · A v · diag(α, f),
      A w₁ = diag(1/e₂, 1/f) · A w · diag(β, 1),

  provided the outer blocks are invertible and the middle output block has nonzero diagonal.
  These are the conditions `C_I`–`C_IV` of `fb_sigma.py`.
* **Uniqueness kills forward and reverse relation triples** (`fwd_trivial_of_unique`,
  `rev_trivial_of_unique`). If an input has a unique output `(u, v, w)` (invertible `A u`, `A v`),
  then a triple of relations `A u₁ = A u · diag(e₁, e₂)`, `A v₁ = diag(1/e₁, 1) · A v · diag(1, f)`,
  `A w₁ = diag(1/e₂, 1/f) · A w` is trivial; dually for unique inputs. These are the conditions
  `Inj_L`, `Inj_R` and generalize `GaugeClass4.second_output`/`second_input` from torus orbits to
  every family.

The reverse three-factor gauge lemma (`exists_rgauge_of_rprod3_eq`) is obtained from
`GaugeClass.exists_gauge3_of_prod3_eq` by transposition.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass5

open Matrix GroupTetrahedronMaps TrackT.LaxEmbeddingBridge GaugeClass GaugeClass4

variable {K X : Type*} [Field K]

/-! ### Matrix helpers -/

theorem emb12_transpose (M : Matrix (Fin 2) (Fin 2) K) : (emb12 M)ᵀ = emb12 Mᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [emb12]

theorem emb13_transpose (M : Matrix (Fin 2) (Fin 2) K) : (emb13 M)ᵀ = emb13 Mᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [emb13]

theorem emb23_transpose (M : Matrix (Fin 2) (Fin 2) K) : (emb23 M)ᵀ = emb23 Mᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [emb23]

theorem dg_transpose (a b : K) : (dg a b)ᵀ = dg a b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dg]

theorem eq_one_of_mul_right_eq {M D : Matrix (Fin 2) (Fin 2) K} (hM : M.det ≠ 0)
    (h : M * D = M) : D = 1 := by
  have h' := congrArg (fun N ↦ M⁻¹ * N) h
  simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM),
    Matrix.one_mul] at h'
  exact h'

theorem eq_one_of_mul_left_eq {M D : Matrix (Fin 2) (Fin 2) K} (hM : M.det ≠ 0)
    (h : D * M = M) : D = 1 := by
  have h' := congrArg (fun N ↦ N * M⁻¹) h
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM),
    Matrix.mul_one] at h'
  exact h'

theorem dg_eq_one {a b : K} (h : dg a b = 1) : a = 1 ∧ b = 1 :=
  ⟨by simpa [dg] using congrFun (congrFun h 0) 0, by simpa [dg] using congrFun (congrFun h 1) 1⟩

/-! ### The reverse three-factor product -/

/-- The reverse three-factor product `C₂₃ B₁₃ A₁₂`, the input side of `LocalEquation`
(for the triple `(A, B, C) = (A x, A y, A z)`). -/
def rprod3 (T : Blocks3 K) : Matrix (Fin 3) (Fin 3) K :=
  emb23 T.2.2 * emb13 T.2.1 * emb12 T.1

theorem rprod3_transpose (T : Blocks3 K) : (rprod3 T)ᵀ = prod3 (T.1ᵀ, T.2.1ᵀ, T.2.2ᵀ) := by
  simp only [rprod3, prod3, Matrix.transpose_mul, emb12_transpose, emb13_transpose,
    emb23_transpose, Matrix.mul_assoc]

/-- Equal reverse three-factor products (outer blocks invertible, middle block of one triple with
nonzero diagonal) differ by the reverse torus `x ↦ diag(1/h, 1/f) x`, `y ↦ diag(1, 1/g) y
diag(h, 1)`, `z ↦ z diag(f, g)`. -/
theorem exists_rgauge_of_rprod3_eq {A B C A' B' C' : Matrix (Fin 2) (Fin 2) K}
    (hA : A.det ≠ 0) (hC : C.det ≠ 0) (hA' : A'.det ≠ 0) (hC' : C'.det ≠ 0)
    (hB : MidDiag (A, B, C)) (h : rprod3 (A', B', C') = rprod3 (A, B, C)) :
    ∃ f g k : Kˣ, A' = dg ((k⁻¹ : Kˣ) : K) ((f⁻¹ : Kˣ) : K) * A ∧
      B' = dg 1 ((g⁻¹ : Kˣ) : K) * B * dg (k : K) 1 ∧ C' = C * dg (f : K) g := by
  have ht := congrArg Matrix.transpose h
  rw [rprod3_transpose, rprod3_transpose] at ht
  have hB' : MidDiag (Aᵀ, Bᵀ, Cᵀ) := by
    obtain ⟨h0, h1⟩ := hB
    exact ⟨by simpa using h0, by simpa using h1⟩
  obtain ⟨⟨l, m, n⟩, hg⟩ := exists_gauge3_of_prod3_eq (by simpa using hA) (by simpa using hC)
    (by simpa using hA') (by simpa using hC') hB' ht
  simp only [gauge3, Prod.mk.injEq] at hg
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨m⁻¹, n⁻¹, l⁻¹, ?_, ?_, ?_⟩
  · have := congrArg Matrix.transpose h1
    simp only [Matrix.transpose_transpose, Matrix.transpose_mul, dg_transpose] at this
    simpa using this
  · have := congrArg Matrix.transpose h2
    simp only [Matrix.transpose_transpose, Matrix.transpose_mul, dg_transpose,
      Matrix.mul_assoc] at this
    simpa [Matrix.mul_assoc] using this
  · have := congrArg Matrix.transpose h3
    simp only [Matrix.transpose_transpose, Matrix.transpose_mul, dg_transpose] at this
    simpa using this

/-! ### Product identities moving a diagonal factor through a three-factor product -/

theorem prod3_mul_emb12_dg (U V W : Matrix (Fin 2) (Fin 2) K) (α β : K) :
    prod3 (U, V, W) * emb12 (dg α β) = prod3 (U, V * dg α 1, W * dg β 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [prod3, emb12, emb13, emb23, dg, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem emb23_dg_mul_prod3 (U V W : Matrix (Fin 2) (Fin 2) K) (γ δ : K) :
    emb23 (dg γ δ) * prod3 (U, V, W) = prod3 (dg 1 γ * U, dg 1 δ * V, W) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [prod3, emb12, emb13, emb23, dg, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem rprod3_mul_emb23_dg (P Q S : Matrix (Fin 2) (Fin 2) K) (α β : K) :
    rprod3 (P, Q, S) * emb23 (dg α β) = rprod3 (P * dg 1 α, Q * dg 1 β, S) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rprod3, emb12, emb13, emb23, dg, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem emb12_dg_mul_rprod3 (P Q S : Matrix (Fin 2) (Fin 2) K) (γ δ : K) :
    emb12 (dg γ δ) * rprod3 (P, Q, S) = rprod3 (P, dg γ 1 * Q, dg δ 1 * S) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rprod3, emb12, emb13, emb23, dg, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem det_mul_dg {M : Matrix (Fin 2) (Fin 2) K} (hM : M.det ≠ 0) {a b : K} (ha : a ≠ 0)
    (hb : b ≠ 0) : (M * dg a b).det ≠ 0 := by
  rw [Matrix.det_mul, det_dg]; exact mul_ne_zero hM (mul_ne_zero ha hb)

theorem det_dg_mul {M : Matrix (Fin 2) (Fin 2) K} (hM : M.det ≠ 0) {a b : K} (ha : a ≠ 0)
    (hb : b ≠ 0) : (dg a b * M).det ≠ 0 := by
  rw [Matrix.det_mul, det_dg]; exact mul_ne_zero (mul_ne_zero ha hb) hM

/-! ### Transport of relations through the local equation -/

variable (A : X → Matrix (Fin 2) (Fin 2) K)

/-- **Transport `C_I`.** A right relation `A x₁ = A x · diag(α, β)` at the first input moves every
output of `(x₁, y, z)` to the outputs `(u, v, w)` of `(x, y, z)` by relations
`R(e₁, e₂)`, `L(1/e₁, 1) R(α, f)`, `L(1/e₂, 1/f) R(β, 1)`. -/
theorem rightInput_transport {x y z x₁ u v w u₁ v₁ w₁ : X}
    (hq : LocalEquation A (x, y, z) (u, v, w)) (hq₁ : LocalEquation A (x₁, y, z) (u₁, v₁, w₁))
    {α β : K} (hx : A x₁ = A x * dg α β) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hu : (A u).det ≠ 0) (hw : (A w).det ≠ 0) (hu₁ : (A u₁).det ≠ 0) (hw₁ : (A w₁).det ≠ 0)
    (hv : A v 0 0 ≠ 0 ∧ A v 1 1 ≠ 0) :
    ∃ e₁ e₂ f : Kˣ, A u₁ = A u * dg (e₁ : K) e₂ ∧
      A v₁ = dg ((e₁⁻¹ : Kˣ) : K) 1* A v * dg α (f : K) ∧
      A w₁ = dg ((e₂⁻¹ : Kˣ) : K) ((f⁻¹ : Kˣ) : K) * A w * dg β 1 := by
  have hp : prod3 (A u₁, A v₁, A w₁) = prod3 (A u, A v * dg α 1, A w * dg β 1) := by
    rw [← prod3_mul_emb12_dg]
    simp only [prod3]
    unfold LocalEquation at hq hq₁
    simp only at hq hq₁
    rw [hq₁, hq, hx, emb12_mul]; simp only [Matrix.mul_assoc]
  have hmid : MidDiag (A u, A v * dg α 1, A w * dg β 1) := by
    refine ⟨?_, ?_⟩ <;> simp [mul_dg_apply, hv.1, hv.2, hα]
  obtain ⟨⟨e₁, e₂, f⟩, hg⟩ := exists_gauge3_of_prod3_eq hu (det_mul_dg hw hβ one_ne_zero) hu₁
    hw₁ hmid hp
  simp only [gauge3, Prod.mk.injEq] at hg
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨e₁, e₂, f, h1, ?_, ?_⟩
  · rw [h2, Matrix.mul_assoc, Matrix.mul_assoc, dg_mul_dg, ← Matrix.mul_assoc]; simp
  · rw [h3, Matrix.mul_assoc]

/-- **Transport `C_II`.** A left relation `A z₁ = diag(γ, δ) · A z` at the last input moves every
output of `(x, y, z₁)` to the outputs `(u, v, w)` of `(x, y, z)` by relations
`L(1, γ) R(e₁, e₂)`, `L(1/e₁, δ) R(1, f)`, `L(1/e₂, 1/f)`. -/
theorem leftInput_transport {x y z z₁ u v w u₁ v₁ w₁ : X}
    (hq : LocalEquation A (x, y, z) (u, v, w)) (hq₁ : LocalEquation A (x, y, z₁) (u₁, v₁, w₁))
    {γ δ : K} (hz : A z₁ = dg γ δ * A z) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (hu : (A u).det ≠ 0) (hw : (A w).det ≠ 0) (hu₁ : (A u₁).det ≠ 0) (hw₁ : (A w₁).det ≠ 0)
    (hv : A v 0 0 ≠ 0 ∧ A v 1 1 ≠ 0) :
    ∃ e₁ e₂ f : Kˣ, A u₁ = dg 1 γ * A u * dg (e₁ : K) e₂ ∧
      A v₁ = dg ((e₁⁻¹ : Kˣ) : K) δ* A v * dg 1 (f : K) ∧
      A w₁ = dg ((e₂⁻¹ : Kˣ) : K) ((f⁻¹ : Kˣ) : K) * A w := by
  have hp : prod3 (A u₁, A v₁, A w₁) = prod3 (dg 1 γ * A u, dg 1 δ * A v, A w) := by
    rw [← emb23_dg_mul_prod3]
    simp only [prod3]
    unfold LocalEquation at hq hq₁
    simp only at hq hq₁
    rw [hq₁, hq, hz, emb23_mul]; simp only [Matrix.mul_assoc]
  have hmid : MidDiag (dg 1 γ * A u, dg 1 δ * A v, A w) := by
    refine ⟨?_, ?_⟩ <;> simp [dg_mul_apply, hv.1, hv.2, hδ]
  obtain ⟨⟨e₁, e₂, f⟩, hg⟩ := exists_gauge3_of_prod3_eq (det_dg_mul hu one_ne_zero hγ) hw hu₁
    hw₁ hmid hp
  simp only [gauge3, Prod.mk.injEq] at hg
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨e₁, e₂, f, h1, ?_, h3⟩
  rw [h2, ← Matrix.mul_assoc, dg_mul_dg]; simp

/-- **Transport `C_III`.** A right relation `A w₁ = A w · diag(α, β)` at the last output moves
every input of `(u, v, w₁)` to the inputs `(x, y, z)` of `(u, v, w)` by relations
`L(1/k, 1/f) R(1, α)`, `L(1, 1/g) R(k, β)`, `R(f, g)`. -/
theorem rightOutput_transport {x y z x₁ y₁ z₁ u v w w₁ : X}
    (hq : LocalEquation A (x, y, z) (u, v, w)) (hq₁ : LocalEquation A (x₁, y₁, z₁) (u, v, w₁))
    {α β : K} (hw : A w₁ = A w * dg α β) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hx : (A x).det ≠ 0) (hz : (A z).det ≠ 0) (hx₁ : (A x₁).det ≠ 0) (hz₁ : (A z₁).det ≠ 0)
    (hy : A y 0 0 ≠ 0 ∧ A y 1 1 ≠ 0) :
    ∃ f g k : Kˣ, A x₁ = dg ((k⁻¹ : Kˣ) : K) ((f⁻¹ : Kˣ) : K) * A x * dg 1 α ∧
      A y₁ = dg 1 ((g⁻¹ : Kˣ) : K) * A y * dg (k : K) β ∧ A z₁ = A z * dg (f : K) g := by
  have hp : rprod3 (A x₁, A y₁, A z₁) = rprod3 (A x * dg 1 α, A y * dg 1 β, A z) := by
    rw [← rprod3_mul_emb23_dg]
    simp only [rprod3]
    unfold LocalEquation at hq hq₁
    simp only at hq hq₁
    rw [← hq₁, ← hq, hw, emb23_mul]; simp only [Matrix.mul_assoc]
  have hmid : MidDiag (A x * dg 1 α, A y * dg 1 β, A z) := by
    refine ⟨?_, ?_⟩ <;> simp [mul_dg_apply, hy.1, hy.2, hβ]
  obtain ⟨f, g, k, h1, h2, h3⟩ := exists_rgauge_of_rprod3_eq (det_mul_dg hx one_ne_zero hα) hz
    hx₁ hz₁ hmid hp
  refine ⟨f, g, k, ?_, ?_, h3⟩
  · rw [h1, Matrix.mul_assoc]
  · rw [h2, Matrix.mul_assoc, Matrix.mul_assoc, dg_mul_dg, ← Matrix.mul_assoc]; simp

/-- **Transport `C_IV`.** A left relation `A u₁ = diag(γ, δ) · A u` at the first output moves
every input of `(u₁, v, w)` to the inputs `(x, y, z)` of `(u, v, w)` by relations
`L(1/k, 1/f)`, `L(γ, 1/g) R(k, 1)`, `L(δ, 1) R(f, g)`. -/
theorem leftOutput_transport {x y z x₁ y₁ z₁ u u₁ v w : X}
    (hq : LocalEquation A (x, y, z) (u, v, w)) (hq₁ : LocalEquation A (x₁, y₁, z₁) (u₁, v, w))
    {γ δ : K} (hu : A u₁ = dg γ δ * A u) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (hx : (A x).det ≠ 0) (hz : (A z).det ≠ 0) (hx₁ : (A x₁).det ≠ 0) (hz₁ : (A z₁).det ≠ 0)
    (hy : A y 0 0 ≠ 0 ∧ A y 1 1 ≠ 0) :
    ∃ f g k : Kˣ, A x₁ = dg ((k⁻¹ : Kˣ) : K) ((f⁻¹ : Kˣ) : K) * A x ∧
      A y₁ = dg γ ((g⁻¹ : Kˣ) : K) * A y * dg (k : K) 1 ∧
      A z₁ = dg δ 1 * A z * dg (f : K) g := by
  have hp : rprod3 (A x₁, A y₁, A z₁) = rprod3 (A x, dg γ 1 * A y, dg δ 1 * A z) := by
    rw [← emb12_dg_mul_rprod3]
    simp only [rprod3]
    unfold LocalEquation at hq hq₁
    simp only at hq hq₁
    rw [← hq₁, ← hq, hu, emb12_mul]; simp only [Matrix.mul_assoc]
  have hmid : MidDiag (A x, dg γ 1 * A y, dg δ 1 * A z) := by
    refine ⟨?_, ?_⟩ <;> simp [dg_mul_apply, hy.1, hy.2, hγ]
  obtain ⟨f, g, k, h1, h2, h3⟩ := exists_rgauge_of_rprod3_eq hx (det_dg_mul hz hδ one_ne_zero)
    hx₁ hz₁ hmid hp
  refine ⟨f, g, k, h1, ?_, h3⟩
  rw [h2, ← Matrix.mul_assoc, dg_mul_dg]; simp

/-! ### Uniqueness kills forward and reverse relation triples (`Inj_L`, `Inj_R`) -/

/-- **`Inj_L`.** If `(u, v, w)` is the only output of `q`, with `A u`, `A v` invertible, then
every triple of relations `R(e₁, e₂)` at `u`, `L(1/e₁, 1) R(1, f)` at `v`, `L(1/e₂, 1/f)` at `w`
is trivial. -/
theorem fwd_trivial_of_unique {q : Triple X} {u v w : X}
    (huniq : ∀ q', LocalEquation A q q' ↔ q' = (u, v, w))
    (hu : (A u).det ≠ 0) (hv : (A v).det ≠ 0) {u₁ v₁ w₁ : X} {e₁ e₂ f : Kˣ}
    (h₁ : A u₁ = A u * dg (e₁ : K) e₂) (h₂ : A v₁ = dg ((e₁⁻¹ : Kˣ) : K) 1* A v * dg 1 (f : K))
    (h₃ : A w₁ = dg ((e₂⁻¹ : Kˣ) : K) ((f⁻¹ : Kˣ) : K) * A w) : e₁ = 1 ∧ e₂ = 1 ∧ f = 1 := by
  have hsol : LocalEquation A q (u₁, v₁, w₁) :=
    localEquation_fwdMove A ((huniq (u, v, w)).mpr rfl) e₁.ne_zero e₂.ne_zero f.ne_zero h₁
      (by simpa using h₂) (by simpa using h₃)
  have he := (huniq _).mp hsol
  simp only [Prod.mk.injEq] at he
  obtain ⟨eu, ev, -⟩ := he
  rw [eu] at h₁
  rw [ev] at h₂
  obtain ⟨a1, a2⟩ := dg_eq_one (eq_one_of_mul_right_eq hu h₁.symm)
  have e1 : e₁ = 1 := Units.val_eq_one.mp a1
  have e2 : e₂ = 1 := Units.val_eq_one.mp a2
  subst e1
  have h₂' : A v * dg 1 (f : K) = A v := by
    simpa [dg_one_one] using h₂.symm
  obtain ⟨-, a3⟩ := dg_eq_one (eq_one_of_mul_right_eq hv h₂')
  exact ⟨rfl, e2, Units.val_eq_one.mp a3⟩

/-- **`Inj_R`.** If `(x, y, z)` is the only input of `q'`, with `A y`, `A z` invertible, then
every triple of relations `L(1/k, 1/f)` at `x`, `L(1, 1/g) R(k, 1)` at `y`, `R(f, g)` at `z`
is trivial. -/
theorem rev_trivial_of_unique {q' : Triple X} {x y z : X}
    (huniq : ∀ q, LocalEquation A q q' ↔ q = (x, y, z))
    (hy : (A y).det ≠ 0) (hz : (A z).det ≠ 0) {x₁ y₁ z₁ : X} {f g k : Kˣ}
    (h₁ : A z₁ = A z * dg (f : K) g) (h₂ : A y₁ = dg 1 ((g⁻¹ : Kˣ) : K) * A y * dg (k : K) 1)
    (h₃ : A x₁ = dg ((k⁻¹ : Kˣ) : K) ((f⁻¹ : Kˣ) : K) * A x) : f = 1 ∧ g = 1 ∧ k = 1 := by
  have hsol : LocalEquation A (x₁, y₁, z₁) q' :=
    localEquation_revMove A ((huniq (x, y, z)).mpr rfl) f.ne_zero g.ne_zero k.ne_zero h₁
      (by simpa using h₂) (by simpa using h₃)
  have he := (huniq _).mp hsol
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, ey, ez⟩ := he
  rw [ez] at h₁
  rw [ey] at h₂
  obtain ⟨a1, a2⟩ := dg_eq_one (eq_one_of_mul_right_eq hz h₁.symm)
  have e1 : f = 1 := Units.val_eq_one.mp a1
  have e2 : g = 1 := Units.val_eq_one.mp a2
  subst e2
  have h₂' : A y * dg (k : K) 1 = A y := by
    simpa [dg_one_one] using h₂.symm
  obtain ⟨a3, -⟩ := dg_eq_one (eq_one_of_mul_right_eq hy h₂')
  exact ⟨e1, rfl, Units.val_eq_one.mp a3⟩

end IntegrableSystems.Simplex.GaugeClass5
