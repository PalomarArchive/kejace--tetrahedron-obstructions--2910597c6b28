module

public import IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3

/-!
# The local gauge lemma at N = 4: four-factor products of `3 × 3` blocks

The output side of the local tetrahedron equation with `3 × 3` blocks
(Chirkov–Konstantinou-Rizos, arXiv:2403.17070, eq. (5); `TrackT.LocalTetrahedron3x3`) is the
four-factor product

    prod4 (U, V, W, R) = U₁₂₃ V₁₄₅ W₂₄₆ R₃₅₆

in `6 × 6` matrices (zero-based coordinates `0, …, 5`; the blocks act on `{0,1,2}`, `{0,3,4}`,
`{1,3,5}`, `{2,4,5}`). Every coordinate meets exactly two blocks, so inserting a scalar `λ_c` and
its inverse between the two blocks through coordinate `c` gives a six-dimensional torus
`Torus6 K = Fin 6 → Kˣ` acting by `gauge4`:

    U ↦ U diag(λ₀, λ₁, λ₂),                V ↦ diag(1/λ₀, 1, 1) V diag(1, λ₃, λ₄),
    W ↦ diag(1/λ₁, 1/λ₃, 1) W diag(1, 1, λ₅),   R ↦ diag(1/λ₂, 1/λ₄, 1/λ₅) R.

Main results (blocks are arbitrary `3 × 3` matrices over a field):

* `prod4_gauge4`: the torus preserves the product.
* `exists_gauge4_of_prod4_eq` (**local gauge lemma**): on the open set `Omega4` — the second block
  `V` has `V₀₀ ≠ 0` and nonzero complementary minor `V₁₁V₂₂ - V₁₂V₂₁`, the third block `W` has
  `W₂₂ ≠ 0` and nonzero minor `W₀₀W₁₁ - W₀₁W₁₀` — two quadruples of invertible blocks with the
  same product lie in one torus orbit. The open conditions are imposed on one quadruple only.
* `gauge4_injective`: the torus acts freely on quadruples whose blocks `U, V, R` are invertible,
  so the element is unique (`existsUnique_gauge4_of_prod4_eq`).
* `prod4_eq_iff_gauge4`: on `Omega4`, equal products iff same orbit.
* `localEquation_outputs_gauge4`: two outputs of one input of the local tetrahedron equation of
  a family of invertible blocks are related by exactly one torus element, as soon as one output
  lies in `Omega4`.

This is the `N = 4` analogue of `GaugeClass.exists_gauge3_of_prod3_eq` (three `2 × 2` blocks,
three-torus). Numerically the generic fibre of `prod4` has dimension `6` for full and shape-A
blocks (`scripts/cas/gauge_four_simplex/gauge_dims.py`), consistent with this lemma. The
conditions of `Omega4` are sufficient, not shown to be sharp: the Jacobian of `prod4` still has
rank `30` (fibre dimension `6`) at sample points violating any one of them
(`scripts/cas/gauge_class3/ngauge_torus_dims.py`).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass3.NGauge

open Matrix IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3

variable {K : Type*} [Field K]

/-- The diagonal `3 × 3` block `diag(a, b, c)`. -/
def dg3 (a b c : K) : Matrix (Fin 3) (Fin 3) K := diagonal ![a, b, c]

/-- A quadruple of `3 × 3` blocks. -/
abbrev Blocks4 (K : Type*) :=
  Matrix (Fin 3) (Fin 3) K × Matrix (Fin 3) (Fin 3) K × Matrix (Fin 3) (Fin 3) K ×
    Matrix (Fin 3) (Fin 3) K

/-- The four-factor product `U₁₂₃ V₁₄₅ W₂₄₆ R₃₅₆`, the output side of the local tetrahedron
equation. -/
def prod4 (T : Blocks4 K) : Matrix (Fin 6) (Fin 6) K :=
  emb123 T.1 * emb145 T.2.1 * emb246 T.2.2.1 * emb356 T.2.2.2

/-- The six-dimensional gauge torus: one scalar per coordinate. -/
abbrev Torus6 (K : Type*) [Field K] := Fin 6 → Kˣ

/-- The torus action. -/
def gauge4 (t : Torus6 K) (T : Blocks4 K) : Blocks4 K :=
  (T.1 * dg3 (t 0 : K) (t 1) (t 2),
    dg3 (((t 0)⁻¹ : Kˣ) : K) 1 1 * T.2.1 * dg3 1 (t 3 : K) (t 4),
    dg3 (((t 1)⁻¹ : Kˣ) : K) (((t 3)⁻¹ : Kˣ) : K) 1 * T.2.2.1 * dg3 1 1 (t 5 : K),
    dg3 (((t 2)⁻¹ : Kˣ) : K) (((t 4)⁻¹ : Kˣ) : K) (((t 5)⁻¹ : Kˣ) : K) * T.2.2.2)

/-! ### Embedding lemmas -/

theorem emb123_mul (M N : Matrix (Fin 3) (Fin 3) K) : emb123 (M * N) = emb123 M * emb123 N := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb123, Matrix.mul_apply, Fin.sum_univ_succ]

theorem emb145_mul (M N : Matrix (Fin 3) (Fin 3) K) : emb145 (M * N) = emb145 M * emb145 N := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb145, Matrix.mul_apply, Fin.sum_univ_succ]

theorem emb246_mul (M N : Matrix (Fin 3) (Fin 3) K) : emb246 (M * N) = emb246 M * emb246 N := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb246, Matrix.mul_apply, Fin.sum_univ_succ]

theorem emb356_mul (M N : Matrix (Fin 3) (Fin 3) K) : emb356 (M * N) = emb356 M * emb356 N := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb356, Matrix.mul_apply, Fin.sum_univ_succ]

theorem emb123_one : emb123 (1 : Matrix (Fin 3) (Fin 3) K) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb123]

theorem emb145_one : emb145 (1 : Matrix (Fin 3) (Fin 3) K) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb145]

theorem emb246_one : emb246 (1 : Matrix (Fin 3) (Fin 3) K) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb246]

theorem emb356_one : emb356 (1 : Matrix (Fin 3) (Fin 3) K) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb356]

theorem emb123_mul_dg3 (M : Matrix (Fin 3) (Fin 3) K) (a b c : K) :
    emb123 (M * dg3 a b c) = emb123 M * diagonal ![a, b, c, 1, 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb123, dg3]

theorem emb145_sandwich (M : Matrix (Fin 3) (Fin 3) K) (a b c : K) :
    emb145 (dg3 a 1 1 * M * dg3 1 b c) =
      diagonal ![a, 1, 1, 1, 1, 1] * emb145 M * diagonal ![1, 1, 1, b, c, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb145, dg3]

theorem emb246_sandwich (M : Matrix (Fin 3) (Fin 3) K) (a b c : K) :
    emb246 (dg3 a b 1 * M * dg3 1 1 c) =
      diagonal ![1, a, 1, b, 1, 1] * emb246 M * diagonal ![1, 1, 1, 1, 1, c] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb246, dg3]

theorem emb356_dg3_mul (M : Matrix (Fin 3) (Fin 3) K) (a b c : K) :
    emb356 (dg3 a b c * M) = diagonal ![1, 1, a, 1, b, c] * emb356 M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb356, dg3]

theorem diagonal_comm_emb145 (M : Matrix (Fin 3) (Fin 3) K) (b c : K) :
    diagonal ![1, b, c, 1, 1, 1] * emb145 M = emb145 M * diagonal ![1, b, c, 1, 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb145]

theorem diagonal_comm_emb246 (M : Matrix (Fin 3) (Fin 3) K) (a c : K) :
    diagonal ![1, 1, a, 1, c, 1] * emb246 M = emb246 M * diagonal ![1, 1, a, 1, c, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb246]

/-- The torus preserves the four-factor product. -/
theorem prod4_gauge4 (t : Torus6 K) (T : Blocks4 K) : prod4 (gauge4 t T) = prod4 T := by
  obtain ⟨U, V, W, R⟩ := T
  have h0 := (t 0).ne_zero
  have h1 := (t 1).ne_zero
  have h2 := (t 2).ne_zero
  have h3 := (t 3).ne_zero
  have h4 := (t 4).ne_zero
  have h5 := (t 5).ne_zero
  simp only [prod4, gauge4]
  rw [emb123_mul_dg3, emb145_sandwich, emb246_sandwich, emb356_dg3_mul]
  have e1 : diagonal ![(t 0 : K), t 1, t 2, 1, 1, 1] *
      diagonal ![(((t 0)⁻¹ : Kˣ) : K), 1, 1, 1, 1, 1] = diagonal ![1, (t 1 : K), t 2, 1, 1, 1] := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp [h0]
  have e2 : diagonal ![1, (t 1 : K), t 2, 1, 1, 1] * diagonal ![1, 1, 1, (t 3 : K), t 4, 1] *
      diagonal ![1, (((t 1)⁻¹ : Kˣ) : K), 1, (((t 3)⁻¹ : Kˣ) : K), 1, 1] =
      diagonal ![1, 1, (t 2 : K), 1, t 4, 1] := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp [h1, h3]
  have e3 : diagonal ![1, 1, (t 2 : K), 1, t 4, 1] * diagonal ![1, 1, 1, 1, 1, (t 5 : K)] *
      diagonal ![1, 1, (((t 2)⁻¹ : Kˣ) : K), 1, (((t 4)⁻¹ : Kˣ) : K), (((t 5)⁻¹ : Kˣ) : K)] = 1 := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp [h2, h4, h5]
  calc emb123 U * diagonal ![(t 0 : K), t 1, t 2, 1, 1, 1] *
        (diagonal ![(((t 0)⁻¹ : Kˣ) : K), 1, 1, 1, 1, 1] * emb145 V *
          diagonal ![1, 1, 1, (t 3 : K), t 4, 1]) *
        (diagonal ![1, (((t 1)⁻¹ : Kˣ) : K), 1, (((t 3)⁻¹ : Kˣ) : K), 1, 1] * emb246 W *
          diagonal ![1, 1, 1, 1, 1, (t 5 : K)]) *
        (diagonal ![1, 1, (((t 2)⁻¹ : Kˣ) : K), 1, (((t 4)⁻¹ : Kˣ) : K), (((t 5)⁻¹ : Kˣ) : K)] *
          emb356 R)
      = emb123 U * (diagonal ![(t 0 : K), t 1, t 2, 1, 1, 1] *
          diagonal ![(((t 0)⁻¹ : Kˣ) : K), 1, 1, 1, 1, 1]) * emb145 V *
        diagonal ![1, 1, 1, (t 3 : K), t 4, 1] *
        diagonal ![1, (((t 1)⁻¹ : Kˣ) : K), 1, (((t 3)⁻¹ : Kˣ) : K), 1, 1] * emb246 W *
        diagonal ![1, 1, 1, 1, 1, (t 5 : K)] *
        diagonal ![1, 1, (((t 2)⁻¹ : Kˣ) : K), 1, (((t 4)⁻¹ : Kˣ) : K), (((t 5)⁻¹ : Kˣ) : K)] *
        emb356 R := by simp only [mul_assoc]
    _ = emb123 U * emb145 V * (diagonal ![1, (t 1 : K), t 2, 1, 1, 1] *
          diagonal ![1, 1, 1, (t 3 : K), t 4, 1] *
          diagonal ![1, (((t 1)⁻¹ : Kˣ) : K), 1, (((t 3)⁻¹ : Kˣ) : K), 1, 1]) * emb246 W *
        diagonal ![1, 1, 1, 1, 1, (t 5 : K)] *
        diagonal ![1, 1, (((t 2)⁻¹ : Kˣ) : K), 1, (((t 4)⁻¹ : Kˣ) : K), (((t 5)⁻¹ : Kˣ) : K)] *
        emb356 R := by
      rw [e1, mul_assoc (emb123 U), diagonal_comm_emb145]
      simp only [mul_assoc]
    _ = emb123 U * emb145 V * emb246 W * (diagonal ![1, 1, (t 2 : K), 1, t 4, 1] *
          diagonal ![1, 1, 1, 1, 1, (t 5 : K)] *
          diagonal ![1, 1, (((t 2)⁻¹ : Kˣ) : K), 1, (((t 4)⁻¹ : Kˣ) : K), (((t 5)⁻¹ : Kˣ) : K)]) *
        emb356 R := by
      rw [e2, mul_assoc (emb123 U * emb145 V), diagonal_comm_emb246]
      simp only [mul_assoc]
    _ = emb123 U * emb145 V * emb246 W * emb356 R := by rw [e3, mul_one]

/-! ### The gauge lemma -/

/-- The open set of the gauge lemma: `V₀₀ ≠ 0`, `V₁₁V₂₂ - V₁₂V₂₁ ≠ 0`, `W₂₂ ≠ 0` and
`W₀₀W₁₁ - W₀₁W₁₀ ≠ 0` for the middle blocks `V`, `W`. -/
def Omega4 (T : Blocks4 K) : Prop :=
  T.2.1 0 0 ≠ 0 ∧ T.2.1 1 1 * T.2.1 2 2 - T.2.1 1 2 * T.2.1 2 1 ≠ 0 ∧
    T.2.2.1 2 2 ≠ 0 ∧ T.2.2.1 0 0 * T.2.2.1 1 1 - T.2.2.1 0 1 * T.2.2.1 1 0 ≠ 0

theorem inv_apply_zero_zero (M : Matrix (Fin 3) (Fin 3) K) :
    M⁻¹ 0 0 = (M.det)⁻¹ * (M 1 1 * M 2 2 - M 1 2 * M 2 1) := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, Matrix.adjugate_fin_three]
  simp

theorem inv_apply_two_two (M : Matrix (Fin 3) (Fin 3) K) :
    M⁻¹ 2 2 = (M.det)⁻¹ * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, Matrix.adjugate_fin_three]
  simp

/-- A nonzero rank-one tensor determines its factors up to a scalar. -/
theorem outer_eq {a b a' b' : Fin 3 → K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ i j, a i * b j = a' i * b' j) :
    ∃ μ : K, μ ≠ 0 ∧ (∀ i, a' i = μ * a i) ∧ ∀ j, b j = μ * b' j := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hb
  have hi' : a i ≠ 0 := hi
  have hj' : b j ≠ 0 := hj
  have hij : a' i * b' j ≠ 0 := by rw [← h]; exact mul_ne_zero hi' hj'
  have hai : a' i ≠ 0 := left_ne_zero_of_mul hij
  refine ⟨a' i / a i, div_ne_zero hai hi', fun k ↦ ?_, fun k ↦ ?_⟩
  · have h1 := h k j
    have h2 := h i j
    rw [div_mul_eq_mul_div, eq_div_iff hi']
    have hbj : b' j ≠ 0 := right_ne_zero_of_mul hij
    apply mul_right_cancel₀ hbj
    linear_combination (-a i) * h1 + a k * h2
  · have h1 := h i k
    rw [div_mul_eq_mul_div, eq_div_iff hi']
    linear_combination h1

/-- Cancel the outer blocks: equal products give `X V W = V' W' Z` with `X = U'⁻¹U` and
`Z = R'R⁻¹`. -/
theorem core_eq {U V W R U' V' W' R' : Matrix (Fin 3) (Fin 3) K} (hU' : U'.det ≠ 0)
    (hR : R.det ≠ 0) (h : prod4 (U', V', W', R') = prod4 (U, V, W, R)) :
    emb123 (U'⁻¹ * U) * emb145 V * emb246 W = emb145 V' * emb246 W' * emb356 (R' * R⁻¹) := by
  have hU1 : U'⁻¹ * U' = 1 := Matrix.nonsing_inv_mul U' (isUnit_iff_ne_zero.mpr hU')
  have hR1 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hR)
  have e := congrArg (fun P ↦ emb123 U'⁻¹ * P * emb356 R⁻¹) h
  simp only [prod4] at e
  rw [emb123_mul, emb356_mul]
  calc emb123 U'⁻¹ * emb123 U * emb145 V * emb246 W
      = emb123 U'⁻¹ * (emb123 U * emb145 V * emb246 W * emb356 R) * emb356 R⁻¹ := by
        simp only [mul_assoc, ← emb356_mul, hR1, emb356_one, mul_one]
    _ = emb123 U'⁻¹ * (emb123 U' * emb145 V' * emb246 W' * emb356 R') * emb356 R⁻¹ := e.symm
    _ = emb145 V' * emb246 W' * (emb356 R' * emb356 R⁻¹) := by
        simp only [← mul_assoc, ← emb123_mul, hU1, emb123_one, one_mul]

/-- Conjugated form: `V'⁻¹ X V = W' Z W⁻¹`. -/
theorem core_conj {X Z V W V' W' : Matrix (Fin 3) (Fin 3) K} (hV' : V'.det ≠ 0)
    (hW : W.det ≠ 0)
    (h : emb123 X * emb145 V * emb246 W = emb145 V' * emb246 W' * emb356 Z) :
    emb145 V'⁻¹ * emb123 X * emb145 V = emb246 W' * emb356 Z * emb246 W⁻¹ := by
  have hV1 : V'⁻¹ * V' = 1 := Matrix.nonsing_inv_mul V' (isUnit_iff_ne_zero.mpr hV')
  have hW1 : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W (isUnit_iff_ne_zero.mpr hW)
  calc emb145 V'⁻¹ * emb123 X * emb145 V
      = emb145 V'⁻¹ * (emb123 X * emb145 V * emb246 W) * emb246 W⁻¹ := by
        simp only [mul_assoc, ← emb246_mul, hW1, emb246_one, mul_one]
    _ = emb145 V'⁻¹ * (emb145 V' * emb246 W' * emb356 Z) * emb246 W⁻¹ := by rw [h]
    _ = emb246 W' * emb356 Z * emb246 W⁻¹ := by
        simp only [← mul_assoc, ← emb145_mul, hV1, emb145_one, one_mul]

/-- Read off entry `(i, j)` of a matrix identity between products of embedded blocks and close
the stated polynomial identity. -/
local macro "entry " h:term:max i:term:max j:term:max : tactic => `(tactic| (
  have hh := congrFun (congrFun $h $i) $j
  simp [emb123, emb145, emb246, emb356, dg3, Matrix.mul_apply, Fin.sum_univ_succ, -mul_eq_zero,
    -zero_eq_mul] at hh
  first | linear_combination hh | linear_combination -hh))

/-- Read off entry `(i, j)` of a `3 × 3` matrix identity. -/
local macro "entry3 " h:term:max i:term:max j:term:max : tactic => `(tactic| (
  have hh := congrFun (congrFun $h $i) $j
  simp [Matrix.mul_apply, Fin.sum_univ_succ, -mul_eq_zero, -zero_eq_mul] at hh
  first | linear_combination hh | linear_combination -hh))

theorem dg3_inv {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (dg3 a b c)⁻¹ = dg3 a⁻¹ b⁻¹ c⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [dg3, dg3, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp [ha, hb, hc]

theorem det_dg3 (a b c : K) : (dg3 a b c).det = a * b * c := by
  simp [dg3, Fin.prod_univ_three]

/-- A `3 × 3` matrix with zero off-diagonal entries is `dg3` of its diagonal. -/
theorem eq_dg3 {M : Matrix (Fin 3) (Fin 3) K} (h01 : M 0 1 = 0) (h02 : M 0 2 = 0)
    (h10 : M 1 0 = 0) (h12 : M 1 2 = 0) (h20 : M 2 0 = 0) (h21 : M 2 1 = 0) :
    M = dg3 (M 0 0) (M 1 1) (M 2 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dg3, h01, h02, h10, h12, h20, h21]

/-- First step of the gauge lemma: the cancelled outer blocks `x = U'⁻¹U` and `z = R'R⁻¹` are
diagonal, with `x₂₂ = z₀₀`. -/
theorem diag_core {x y z zi V W V' W' : Matrix (Fin 3) (Fin 3) K} (hW : W.det ≠ 0)
    (hV' : V'.det ≠ 0) (hV00 : V 0 0 ≠ 0) (hVi : V⁻¹ 0 0 ≠ 0) (hW22 : W 2 2 ≠ 0)
    (hWi : W⁻¹ 2 2 ≠ 0)
    (E : emb123 x * emb145 V * emb246 W = emb145 V' * emb246 W' * emb356 z)
    (Ei : emb123 y * emb145 V' * emb246 W' = emb145 V * emb246 W * emb356 zi)
    (ET : emb145 V'⁻¹ * emb123 x * emb145 V = emb246 W' * emb356 z * emb246 W⁻¹)
    (ETi : emb145 V⁻¹ * emb123 y * emb145 V' = emb246 W * emb356 zi * emb246 W'⁻¹)
    (hyx : y * x = 1) (hzz : zi * z = 1) :
    x = dg3 (x 0 0) (x 1 1) (x 2 2) ∧ z = dg3 (z 0 0) (z 1 1) (z 2 2) ∧ x 2 2 = z 0 0 := by
  -- the first column and the first row of `x`
  have x10 : x 1 0 = 0 := by
    have e : x 1 0 * V 0 0 = 0 := by entry E 1 0
    exact (mul_eq_zero.mp e).resolve_right hV00
  have x20 : x 2 0 = 0 := by
    have e : x 2 0 * V 0 0 = 0 := by entry E 2 0
    exact (mul_eq_zero.mp e).resolve_right hV00
  have y01 : y 0 1 = 0 := by
    have e : V⁻¹ 0 0 * y 0 1 = 0 := by entry ETi 0 1
    exact (mul_eq_zero.mp e).resolve_left hVi
  have y02 : y 0 2 = 0 := by
    have e : V⁻¹ 0 0 * y 0 2 = 0 := by entry ETi 0 2
    exact (mul_eq_zero.mp e).resolve_left hVi
  have yx00 : y 0 0 * x 0 0 = 1 := by
    have e : y 0 0 * x 0 0 + y 0 1 * x 1 0 + y 0 2 * x 2 0 = 1 := by entry3 hyx 0 0
    rw [y01, y02] at e
    linear_combination e
  have y00 : y 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one yx00
  have x01 : x 0 1 = 0 := by
    have e : y 0 0 * x 0 1 + y 0 1 * x 1 1 + y 0 2 * x 2 1 = 0 := by entry3 hyx 0 1
    rw [y01, y02] at e
    exact (mul_eq_zero.mp (by linear_combination e)).resolve_left y00
  have x02 : x 0 2 = 0 := by
    have e : y 0 0 * x 0 2 + y 0 1 * x 1 2 + y 0 2 * x 2 2 = 0 := by entry3 hyx 0 2
    rw [y01, y02] at e
    exact (mul_eq_zero.mp (by linear_combination e)).resolve_left y00
  -- the last column and the last row of `z`
  have z02 : z 0 2 = 0 := by
    have e : z 0 2 * W⁻¹ 2 2 = 0 := by entry ET 2 5
    exact (mul_eq_zero.mp e).resolve_right hWi
  have z12 : z 1 2 = 0 := by
    have e : z 1 2 * W⁻¹ 2 2 = 0 := by entry ET 4 5
    exact (mul_eq_zero.mp e).resolve_right hWi
  have zi20 : zi 2 0 = 0 := by
    have e : W 2 2 * zi 2 0 = 0 := by entry Ei 5 2
    exact (mul_eq_zero.mp e).resolve_left hW22
  have zi21 : zi 2 1 = 0 := by
    have e : W 2 2 * zi 2 1 = 0 := by entry Ei 5 4
    exact (mul_eq_zero.mp e).resolve_left hW22
  have zz22 : zi 2 2 * z 2 2 = 1 := by
    have e : zi 2 0 * z 0 2 + zi 2 1 * z 1 2 + zi 2 2 * z 2 2 = 1 := by entry3 hzz 2 2
    rw [zi20, zi21] at e
    linear_combination e
  have zi22 : zi 2 2 ≠ 0 := left_ne_zero_of_mul_eq_one zz22
  have z20 : z 2 0 = 0 := by
    have e : zi 2 0 * z 0 0 + zi 2 1 * z 1 0 + zi 2 2 * z 2 0 = 0 := by entry3 hzz 2 0
    rw [zi20, zi21] at e
    exact (mul_eq_zero.mp (by linear_combination e)).resolve_left zi22
  have z21 : z 2 1 = 0 := by
    have e : zi 2 0 * z 0 1 + zi 2 1 * z 1 1 + zi 2 2 * z 2 1 = 0 := by entry3 hzz 2 1
    rw [zi20, zi21] at e
    exact (mul_eq_zero.mp (by linear_combination e)).resolve_left zi22
  -- the coordinate `2`, shared by the outer blocks
  have x12 : x 1 2 = 0 := by
    have e : x 1 2 = W' 0 2 * z 2 0 := by entry E 1 2
    rw [e, z20, mul_zero]
  have z10 : z 1 0 = 0 := by
    have e0 : x 0 2 = V' 0 2 * z 1 0 + V' 0 1 * W' 1 2 * z 2 0 := by entry E 0 2
    have e3 : 0 = V' 1 2 * z 1 0 + V' 1 1 * W' 1 2 * z 2 0 := by entry E 3 2
    have e4 : 0 = V' 2 2 * z 1 0 + V' 2 1 * W' 1 2 * z 2 0 := by entry E 4 2
    rw [x02, z20] at e0
    rw [z20] at e3 e4
    by_contra hz
    apply hV'
    have a0 : V' 0 2 = 0 := (mul_eq_zero.mp (by linear_combination -e0)).resolve_right hz
    have a1 : V' 1 2 = 0 := (mul_eq_zero.mp (by linear_combination -e3)).resolve_right hz
    have a2 : V' 2 2 = 0 := (mul_eq_zero.mp (by linear_combination -e4)).resolve_right hz
    refine Matrix.det_eq_zero_of_column_eq_zero 2 fun i ↦ ?_
    fin_cases i
    exacts [a0, a1, a2]
  have x21 : x 2 1 = 0 := by
    have e1 : x 2 1 * W 0 0 + x 2 0 * V 0 1 * W 1 0 = 0 := by entry E 2 1
    have e3 : x 2 1 * W 0 1 + x 2 0 * V 0 1 * W 1 1 = 0 := by entry E 2 3
    have e5 : x 2 1 * W 0 2 + x 2 0 * V 0 1 * W 1 2 = z 0 2 := by entry E 2 5
    rw [x20] at e1 e3 e5
    rw [z02] at e5
    by_contra hx
    apply hW
    have a0 : W 0 0 = 0 := (mul_eq_zero.mp (by linear_combination e1)).resolve_left hx
    have a1 : W 0 1 = 0 := (mul_eq_zero.mp (by linear_combination e3)).resolve_left hx
    have a2 : W 0 2 = 0 := (mul_eq_zero.mp (by linear_combination e5)).resolve_left hx
    refine Matrix.det_eq_zero_of_row_eq_zero 0 fun j ↦ ?_
    fin_cases j
    exacts [a0, a1, a2]
  have z01 : z 0 1 = 0 := by
    have e : x 2 0 * V 0 2 = z 0 1 := by entry E 2 4
    rw [← e, x20, zero_mul]
  have xz : x 2 2 = z 0 0 := by entry E 2 2
  exact ⟨eq_dg3 x01 x02 x10 x12 x20 x21, eq_dg3 z01 z02 z10 z12 z20 z21, xz⟩

/-- Second step of the gauge lemma: with diagonal outer factors, the two middle blocks are
determined up to the scalar on the shared coordinate `3`. -/
theorem middle_of_diag {x z V W V' W' : Matrix (Fin 3) (Fin 3) K} (hV : V.det ≠ 0)
    (hW : W.det ≠ 0) (x0 : x 0 0 ≠ 0) (z1 : z 1 1 ≠ 0) (z2 : z 2 2 ≠ 0)
    (E : emb123 (dg3 (x 0 0) (x 1 1) (x 2 2)) * emb145 V * emb246 W =
      emb145 V' * emb246 W' * emb356 (dg3 (z 0 0) (z 1 1) (z 2 2))) :
    ∃ μ : K, μ ≠ 0 ∧ V' = dg3 (x 0 0) 1 1 * V * dg3 1 μ (z 1 1)⁻¹ ∧
      W' = dg3 (x 1 1) μ⁻¹ 1 * W * dg3 1 1 (z 2 2)⁻¹ := by
  have v00 : V' 0 0 = x 0 0 * V 0 0 := by entry E 0 0
  have v10 : V' 1 0 = V 1 0 := by entry E 3 0
  have v20 : V' 2 0 = V 2 0 := by entry E 4 0
  have v02 : V' 0 2 = x 0 0 * V 0 2 / z 1 1 :=
    eq_div_of_mul_eq z1 (by entry E 0 4)
  have v12 : V' 1 2 = V 1 2 / z 1 1 := eq_div_of_mul_eq z1 (by entry E 3 4)
  have v22 : V' 2 2 = V 2 2 / z 1 1 := eq_div_of_mul_eq z1 (by entry E 4 4)
  have w00 : W' 0 0 = x 1 1 * W 0 0 := by entry E 1 1
  have w01 : W' 0 1 = x 1 1 * W 0 1 := by entry E 1 3
  have w02 : W' 0 2 = x 1 1 * W 0 2 / z 2 2 := eq_div_of_mul_eq z2 (by entry E 1 5)
  have w20 : W' 2 0 = W 2 0 := by entry E 5 1
  have w21 : W' 2 1 = W 2 1 := by entry E 5 3
  have w22 : W' 2 2 = W 2 2 / z 2 2 := eq_div_of_mul_eq z2 (by entry E 5 5)
  have ha : (![x 0 0 * V 0 1, V 1 1, V 2 1] : Fin 3 → K) ≠ 0 := by
    intro h0
    apply hV
    refine Matrix.det_eq_zero_of_column_eq_zero 1 fun i ↦ ?_
    have h0' := congrFun h0
    fin_cases i
    · exact (mul_eq_zero.mp (by simpa using h0' 0)).resolve_left x0
    · simpa using h0' 1
    · simpa using h0' 2
  have hb : (![W 1 0, W 1 1, W 1 2] : Fin 3 → K) ≠ 0 := by
    intro h0
    apply hW
    refine Matrix.det_eq_zero_of_row_eq_zero 1 fun j ↦ ?_
    have h0' := congrFun h0
    fin_cases j
    · simpa using h0' 0
    · simpa using h0' 1
    · simpa using h0' 2
  obtain ⟨μ, hμ, ha', hb'⟩ := outer_eq (a' := ![V' 0 1, V' 1 1, V' 2 1])
    (b' := ![W' 1 0, W' 1 1, W' 1 2 * z 2 2]) ha hb (by
      intro i j
      fin_cases i <;> fin_cases j <;> simp
      · entry E 0 1
      · entry E 0 3
      · entry E 0 5
      · entry E 3 1
      · entry E 3 3
      · entry E 3 5
      · entry E 4 1
      · entry E 4 3
      · entry E 4 5)
  have v01 : V' 0 1 = μ * (x 0 0 * V 0 1) := by simpa using ha' 0
  have v11 : V' 1 1 = μ * V 1 1 := by simpa using ha' 1
  have v21 : V' 2 1 = μ * V 2 1 := by simpa using ha' 2
  have w10 : W' 1 0 = W 1 0 / μ := by
    rw [eq_div_iff hμ]; linear_combination (by simpa using hb' 0 : W 1 0 = μ * W' 1 0).symm
  have w11 : W' 1 1 = W 1 1 / μ := by
    rw [eq_div_iff hμ]; linear_combination (by simpa using hb' 1 : W 1 1 = μ * W' 1 1).symm
  have w12 : W' 1 2 = W 1 2 / (μ * z 2 2) := by
    rw [eq_div_iff (mul_ne_zero hμ z2)]
    linear_combination (by simpa using hb' 2 : W 1 2 = μ * (W' 1 2 * z 2 2)).symm
  refine ⟨μ, hμ, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dg3, v00, v01, v02, v10, v11, v12, v20, v21, v22] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dg3, w00, w01, w02, w10, w11, w12, w20, w21, w22] <;> ring

/-- **The local gauge lemma at N = 4.** Two quadruples of invertible `3 × 3` blocks with the same
four-factor product, the first in `Omega4`, lie in one orbit of the six-torus. -/
theorem exists_gauge4_of_prod4_eq {U V W R U' V' W' R' : Matrix (Fin 3) (Fin 3) K}
    (hU : U.det ≠ 0) (hV : V.det ≠ 0) (hW : W.det ≠ 0) (hR : R.det ≠ 0)
    (hU' : U'.det ≠ 0) (hV' : V'.det ≠ 0) (hW' : W'.det ≠ 0) (hR' : R'.det ≠ 0)
    (hΩ : Omega4 (U, V, W, R)) (h : prod4 (U', V', W', R') = prod4 (U, V, W, R)) :
    ∃ t : Torus6 K, (U', V', W', R') = gauge4 t (U, V, W, R) := by
  obtain ⟨hV00, hVm, hW22, hWm⟩ := hΩ
  have hVi : V⁻¹ 0 0 ≠ 0 := by
    rw [inv_apply_zero_zero]; exact mul_ne_zero (inv_ne_zero hV) hVm
  have hWi : W⁻¹ 2 2 ≠ 0 := by
    rw [inv_apply_two_two]; exact mul_ne_zero (inv_ne_zero hW) hWm
  have uU := isUnit_iff_ne_zero.mpr hU
  have uU' := isUnit_iff_ne_zero.mpr hU'
  have uR := isUnit_iff_ne_zero.mpr hR
  have uR' := isUnit_iff_ne_zero.mpr hR'
  have E := core_eq hU' hR h
  have Ei := core_eq hU hR' h.symm
  have ET := core_conj hV' hW E
  have ETi := core_conj hV hW' Ei
  have hyx : (U⁻¹ * U') * (U'⁻¹ * U) = 1 := by
    rw [mul_assoc, ← mul_assoc U', Matrix.mul_nonsing_inv U' uU', one_mul,
      Matrix.nonsing_inv_mul U uU]
  have hzz : (R * R'⁻¹) * (R' * R⁻¹) = 1 := by
    rw [mul_assoc, ← mul_assoc R'⁻¹, Matrix.nonsing_inv_mul R' uR', one_mul,
      Matrix.mul_nonsing_inv R uR]
  have hUy : U * (U⁻¹ * U') = U' := by
    rw [← mul_assoc, Matrix.mul_nonsing_inv U uU, one_mul]
  have hzR : (R' * R⁻¹) * R = R' := by
    rw [mul_assoc, Matrix.nonsing_inv_mul R uR, mul_one]
  generalize U'⁻¹ * U = x at E ET hyx
  generalize U⁻¹ * U' = y at Ei ETi hyx hUy
  generalize R' * R⁻¹ = z at E ET hzz hzR
  generalize R * R'⁻¹ = zi at Ei ETi hzz
  obtain ⟨hxd, hzd, xz⟩ := diag_core hW hV' hV00 hVi hW22 hWi E Ei ET ETi hyx hzz
  have hxdet : x.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hyx
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  have hzdet : z.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hzz
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  rw [hxd, det_dg3] at hxdet
  rw [hzd, det_dg3] at hzdet
  have x0 : x 0 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hxdet)
  have x1 : x 1 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hxdet)
  have x2 : x 2 2 ≠ 0 := right_ne_zero_of_mul hxdet
  have z1 : z 1 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hzdet)
  have z2 : z 2 2 ≠ 0 := right_ne_zero_of_mul hzdet
  have hy : y = dg3 (x 0 0)⁻¹ (x 1 1)⁻¹ (x 2 2)⁻¹ := by
    rw [← dg3_inv x0 x1 x2, ← hxd]
    exact (Matrix.inv_eq_left_inv hyx).symm
  rw [hxd, hzd] at E
  obtain ⟨μ, hμ, hV'e, hW'e⟩ := middle_of_diag hV hW x0 z1 z2 E
  refine ⟨![Units.mk0 _ (inv_ne_zero x0), Units.mk0 _ (inv_ne_zero x1),
    Units.mk0 _ (inv_ne_zero x2), Units.mk0 μ hμ, Units.mk0 _ (inv_ne_zero z1),
    Units.mk0 _ (inv_ne_zero z2)], ?_⟩
  simp only [gauge4, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hUy, hy]
    simp
  · rw [hV'e]
    simp
  · rw [hW'e]
    simp
  · rw [← hzR]
    nth_rewrite 1 [hzd]
    rw [← xz]
    simp

/-! ### Freeness, uniqueness and consequences -/

private theorem cancel_left_mat {U A B : Matrix (Fin 3) (Fin 3) K} (hU : U.det ≠ 0)
    (h : U * A = U * B) : A = B := by
  have uU := isUnit_iff_ne_zero.mpr hU
  calc A = U⁻¹ * (U * A) := (Matrix.nonsing_inv_mul_cancel_left U A uU).symm
    _ = U⁻¹ * (U * B) := by rw [h]
    _ = B := Matrix.nonsing_inv_mul_cancel_left U B uU

private theorem cancel_right_mat {R A B : Matrix (Fin 3) (Fin 3) K} (hR : R.det ≠ 0)
    (h : A * R = B * R) : A = B := by
  have uR := isUnit_iff_ne_zero.mpr hR
  calc A = A * R * R⁻¹ := (Matrix.mul_nonsing_inv_cancel_right R A uR).symm
    _ = B * R * R⁻¹ := by rw [h]
    _ = B := Matrix.mul_nonsing_inv_cancel_right R B uR

/-- The torus acts freely on quadruples whose blocks `U`, `V`, `R` are invertible. -/
theorem gauge4_injective {T : Blocks4 K} (hU : T.1.det ≠ 0) (hV : T.2.1.det ≠ 0)
    (hR : T.2.2.2.det ≠ 0) {t t' : Torus6 K} (h : gauge4 t T = gauge4 t' T) : t = t' := by
  obtain ⟨U, V, W, R⟩ := T
  simp only [gauge4, Prod.mk.injEq] at h
  obtain ⟨h1, h2, -, h4⟩ := h
  have d1 := cancel_left_mat hU h1
  have d4 := cancel_right_mat hR h4
  have e0 : (t 0 : K) = t' 0 := by simpa [dg3] using congrFun (congrFun d1 0) 0
  have e1 : (t 1 : K) = t' 1 := by simpa [dg3] using congrFun (congrFun d1 1) 1
  have e2 : (t 2 : K) = t' 2 := by simpa [dg3] using congrFun (congrFun d1 2) 2
  have e4 : (t 4 : K) = t' 4 := by
    have := congrFun (congrFun d4 1) 1
    simp [dg3] at this
    exact this
  have e5 : (t 5 : K) = t' 5 := by
    have := congrFun (congrFun d4 2) 2
    simp [dg3] at this
    exact this
  have e3 : (t 3 : K) = t' 3 := by
    by_contra hne
    have hd : (t 3 : K) - t' 3 ≠ 0 := sub_ne_zero.mpr hne
    apply hV
    have c : ∀ i, V i 1 = 0 := by
      intro i
      have := congrFun (congrFun h2 i) 1
      fin_cases i <;> simp [dg3, Matrix.mul_apply, Fin.sum_univ_succ, e0] at this
      · rcases this with h | h
        · exact absurd h hne
        · exact h
      · rcases this with h | h
        · exact absurd h hne
        · exact h
      · rcases this with h | h
        · exact absurd h hne
        · exact h
    exact Matrix.det_eq_zero_of_column_eq_zero 1 c
  funext i
  fin_cases i
  exacts [Units.ext e0, Units.ext e1, Units.ext e2, Units.ext e3, Units.ext e4, Units.ext e5]

/-- On `Omega4`, equal four-factor products differ by exactly one torus element. -/
theorem existsUnique_gauge4_of_prod4_eq {U V W R U' V' W' R' : Matrix (Fin 3) (Fin 3) K}
    (hU : U.det ≠ 0) (hV : V.det ≠ 0) (hW : W.det ≠ 0) (hR : R.det ≠ 0)
    (hU' : U'.det ≠ 0) (hV' : V'.det ≠ 0) (hW' : W'.det ≠ 0) (hR' : R'.det ≠ 0)
    (hΩ : Omega4 (U, V, W, R)) (h : prod4 (U', V', W', R') = prod4 (U, V, W, R)) :
    ∃! t : Torus6 K, (U', V', W', R') = gauge4 t (U, V, W, R) := by
  obtain ⟨t, ht⟩ := exists_gauge4_of_prod4_eq hU hV hW hR hU' hV' hW' hR' hΩ h
  exact ⟨t, ht, fun t' ht' ↦ gauge4_injective (T := (U, V, W, R)) hU hV hR (ht'.symm.trans ht)⟩

/-- On `Omega4` (and with invertible blocks), equal products iff same torus orbit. -/
theorem prod4_eq_iff_gauge4 {U V W R U' V' W' R' : Matrix (Fin 3) (Fin 3) K}
    (hU : U.det ≠ 0) (hV : V.det ≠ 0) (hW : W.det ≠ 0) (hR : R.det ≠ 0)
    (hU' : U'.det ≠ 0) (hV' : V'.det ≠ 0) (hW' : W'.det ≠ 0) (hR' : R'.det ≠ 0)
    (hΩ : Omega4 (U, V, W, R)) :
    prod4 (U', V', W', R') = prod4 (U, V, W, R) ↔
      ∃ t : Torus6 K, (U', V', W', R') = gauge4 t (U, V, W, R) :=
  ⟨exists_gauge4_of_prod4_eq hU hV hW hR hU' hV' hW' hR' hΩ,
    fun ⟨t, ht⟩ ↦ by rw [ht, prod4_gauge4]⟩

/-- **Local outputs at N = 4.** For a family of invertible `3 × 3` blocks, two outputs of the
same input of the local tetrahedron equation are related by exactly one torus element, as soon as
the first output lies in `Omega4`. -/
theorem localEquation_outputs_gauge4 {X : Type*} (L : X → Matrix (Fin 3) (Fin 3) K)
    (hdet : ∀ a, (L a).det ≠ 0) {x y z t u v w r u' v' w' r' : X}
    (h₁ : LocalEquation L x y z t u v w r) (h₂ : LocalEquation L x y z t u' v' w' r')
    (hΩ : Omega4 (L u, L v, L w, L r)) :
    ∃! g : Torus6 K, (L u', L v', L w', L r') = gauge4 g (L u, L v, L w, L r) :=
  existsUnique_gauge4_of_prod4_eq (hdet _) (hdet _) (hdet _) (hdet _) (hdet _) (hdet _)
    (hdet _) (hdet _) hΩ (by simp only [prod4]; rw [h₁, h₂])

/-! ### Shape A -/

/-- For shape-A blocks (`TrackT.LocalTetrahedron3x3.shapeA`) the region `Omega4` reads
`v₀ ≠ 0, v₃v₄ ≠ 0, w₄ ≠ 0, w₀w₃ - w₁w₂ ≠ 0`. -/
theorem omega4_shapeA_iff (u v w r : Fin 5 → K) :
    Omega4 (shapeA u, shapeA v, shapeA w, shapeA r) ↔
      v 0 ≠ 0 ∧ v 3 * v 4 ≠ 0 ∧ w 4 ≠ 0 ∧ w 0 * w 3 - w 1 * w 2 ≠ 0 := by
  simp [Omega4, shapeA]

/-- The torus preserves shape A: every gauge image of a shape-A quadruple is shape A. -/
theorem gauge4_shapeA (g : Torus6 K) (u v w r : Fin 5 → K) :
    ∃ u' v' w' r' : Fin 5 → K,
      gauge4 g (shapeA u, shapeA v, shapeA w, shapeA r) =
        (shapeA u', shapeA v', shapeA w', shapeA r') := by
  refine ⟨![u 0 * g 0, u 1 * g 1, u 2 * g 0, u 3 * g 1, u 4 * g 2],
    ![(((g 0)⁻¹ : Kˣ) : K) * v 0, (((g 0)⁻¹ : Kˣ) : K) * v 1 * g 3, v 2, v 3 * g 3, v 4 * g 4],
    ![(((g 1)⁻¹ : Kˣ) : K) * w 0, (((g 1)⁻¹ : Kˣ) : K) * w 1, (((g 3)⁻¹ : Kˣ) : K) * w 2,
      (((g 3)⁻¹ : Kˣ) : K) * w 3, w 4 * g 5],
    ![(((g 2)⁻¹ : Kˣ) : K) * r 0, (((g 2)⁻¹ : Kˣ) : K) * r 1, (((g 4)⁻¹ : Kˣ) : K) * r 2,
      (((g 4)⁻¹ : Kˣ) : K) * r 3, (((g 5)⁻¹ : Kˣ) : K) * r 4], ?_⟩
  simp only [gauge4, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [shapeA, dg3, Matrix.mul_apply, Fin.sum_univ_succ]

end IntegrableSystems.Simplex.GaugeClass3.NGauge
