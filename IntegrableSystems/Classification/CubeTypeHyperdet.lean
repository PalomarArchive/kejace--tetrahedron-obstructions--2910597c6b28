module

public import IntegrableSystems.Classification.CubeTypeHRadVariants

/-!
# The Cayley hyperdeterminant as an admissible multivalued cube equation (queue Q6)

Blueprint chapter `chap:cube_type_hyperdet`. Slot order (project weight order):
`0 : x`, `1 : x₁`, `2 : x₂`, `3 : x₃`, `4 : x₁₂`, `5 : x₁₃`, `6 : x₂₃`, `7 : x₁₂₃`.

* `hyperdet`, `hyperdetEta`: Cayley's `2 × 2 × 2` hyperdeterminant and its `η`-form;
* `sergeev_square`, `hyperdetEta_gauge`: Sergeev's equation (arXiv:2303.17726, (2.4)–(2.5)) is the
  `η`-hyperdeterminant, a gauge of the hyperdeterminant (evaluation identities);
* `sevenPoly_hyperdet`, `degreeOf_hyperdet_seven`: the slot-7 quadratic;
* `faceTop`, `hyperdet_face_root`, `shifted_root_sq`, `sevenPoly_hyperdet_factor`: principal-minor
  roots of a face;
* `top4`, `hyperdet_upper_top`: a common top on the four upper faces of the 4-cube test;
* `admissibleBranch_hyperdet`: over an algebraically closed field, `hyperdet` passes the candidate
  variant `AdmissibleBranch` (witness `g = z₀z₁z₂z₃z₄`);
* `irreducible_hyperdet`: in characteristic zero, `hyperdet` is irreducible.

Scope: these statements concern the project's forward 4-cube test with the **candidate**
definitions of `CubeTypeHRadVariants` (not the project's chosen definition). The polynomial is not
multi-affine. Nothing here is a BHCC result, and no variant is classified.
-/

@[expose] public section

namespace IntegrableSystems.CubeType.Hyperdet

open MvPolynomial Function

/-! ## Project-local Mathlib supplement — Cayley hyperdeterminant (Q6) -/

section Defs

variable {R : Type*} [CommRing R]

/-- Cayley's hyperdeterminant in the cube slots, with `D₀ = X₀X₇`, `D₁ = X₁X₆`, `D₂ = X₂X₅`,
`D₃ = X₃X₄`: `∑ Dᵢ² - 2 ∑_{i<j} DᵢDⱼ + 4 (X₇X₁X₂X₃ + X₀X₄X₅X₆)`. A candidate multivalued cube
equation (degree two in `X₇`, not multi-affine); project-local: def:hd_poly. -/
noncomputable def hyperdet : MvPolynomial (Fin 8) R :=
  (X 0 * X 7) ^ 2 + (X 1 * X 6) ^ 2 + (X 2 * X 5) ^ 2 + (X 3 * X 4) ^ 2
    - 2 * ((X 0 * X 7) * (X 1 * X 6) + (X 0 * X 7) * (X 2 * X 5) + (X 0 * X 7) * (X 3 * X 4)
      + (X 1 * X 6) * (X 2 * X 5) + (X 1 * X 6) * (X 3 * X 4) + (X 2 * X 5) * (X 3 * X 4))
    + 4 * (X 7 * X 1 * X 2 * X 3 + X 0 * X 4 * X 5 * X 6)

/-- The `η`-hyperdeterminant: weights `e₀ = e₁e₂e₃, e₁, e₂, e₃` on `D₀, …, D₃` and `e₀` on the
cubic part. Sergeev's lattice equation; project-local: def:hd_poly. -/
noncomputable def hyperdetEta (e₁ e₂ e₃ : R) : MvPolynomial (Fin 8) R :=
  C ((e₁ * e₂ * e₃) ^ 2) * (X 0 * X 7) ^ 2 + C (e₁ ^ 2) * (X 1 * X 6) ^ 2
    + C (e₂ ^ 2) * (X 2 * X 5) ^ 2 + C (e₃ ^ 2) * (X 3 * X 4) ^ 2
    - 2 * (C (e₁ * e₂ * e₃ * e₁) * ((X 0 * X 7) * (X 1 * X 6))
      + C (e₁ * e₂ * e₃ * e₂) * ((X 0 * X 7) * (X 2 * X 5))
      + C (e₁ * e₂ * e₃ * e₃) * ((X 0 * X 7) * (X 3 * X 4))
      + C (e₁ * e₂) * ((X 1 * X 6) * (X 2 * X 5)) + C (e₁ * e₃) * ((X 1 * X 6) * (X 3 * X 4))
      + C (e₂ * e₃) * ((X 2 * X 5) * (X 3 * X 4)))
    + 4 * C (e₁ * e₂ * e₃) * (X 7 * X 1 * X 2 * X 3 + X 0 * X 4 * X 5 * X 6)

/-- Evaluation of `hyperdet`. -/
theorem eval_hyperdet (f : Fin 8 → R) :
    eval f (hyperdet : MvPolynomial (Fin 8) R) =
      (f 0 * f 7) ^ 2 + (f 1 * f 6) ^ 2 + (f 2 * f 5) ^ 2 + (f 3 * f 4) ^ 2
        - 2 * ((f 0 * f 7) * (f 1 * f 6) + (f 0 * f 7) * (f 2 * f 5) + (f 0 * f 7) * (f 3 * f 4)
          + (f 1 * f 6) * (f 2 * f 5) + (f 1 * f 6) * (f 3 * f 4) + (f 2 * f 5) * (f 3 * f 4))
        + 4 * (f 7 * f 1 * f 2 * f 3 + f 0 * f 4 * f 5 * f 6) := by
  simp [hyperdet]

/-- Evaluation of `hyperdetEta`. -/
theorem eval_hyperdetEta (e₁ e₂ e₃ : R) (f : Fin 8 → R) :
    eval f (hyperdetEta e₁ e₂ e₃) =
      (e₁ * e₂ * e₃) ^ 2 * (f 0 * f 7) ^ 2 + e₁ ^ 2 * (f 1 * f 6) ^ 2
        + e₂ ^ 2 * (f 2 * f 5) ^ 2 + e₃ ^ 2 * (f 3 * f 4) ^ 2
        - 2 * (e₁ * e₂ * e₃ * e₁ * ((f 0 * f 7) * (f 1 * f 6))
          + e₁ * e₂ * e₃ * e₂ * ((f 0 * f 7) * (f 2 * f 5))
          + e₁ * e₂ * e₃ * e₃ * ((f 0 * f 7) * (f 3 * f 4))
          + e₁ * e₂ * ((f 1 * f 6) * (f 2 * f 5)) + e₁ * e₃ * ((f 1 * f 6) * (f 3 * f 4))
          + e₂ * e₃ * ((f 2 * f 5) * (f 3 * f 4)))
        + 4 * (e₁ * e₂ * e₃) * (f 7 * f 1 * f 2 * f 3 + f 0 * f 4 * f 5 * f 6) := by
  simp [hyperdetEta]

/-- `hyperdetEta 1 1 1 = hyperdet`. Project-local: def:hd_poly. -/
theorem hyperdetEta_one : hyperdetEta (1 : R) 1 1 = hyperdet := by
  simp [hyperdetEta, hyperdet]

/-- Sergeev's equation (arXiv:2303.17726, (2.4) times `ϑ`, squared with (2.5)) is `x²` times the
`η`-hyperdeterminant, in every commutative ring. Evaluation identity; project-local:
lem:hd_sergeev (a). -/
theorem sergeev_square (e₁ e₂ e₃ x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃ y : R) :
    (e₁ * e₂ * e₃ * x ^ 2 * y - x * (e₁ * x₁ * x₂₃ + e₂ * x₂ * x₁₃ + e₃ * x₃ * x₁₂)
        + 2 * (x₁ * x₂ * x₃)) ^ 2
      - 4 * ((x₁ * x₂ - e₃ * x * x₁₂) * (x₁ * x₃ - e₂ * x * x₁₃) * (x₂ * x₃ - e₁ * x * x₂₃)) =
      x ^ 2 * eval ![x, x₁, x₂, x₃, x₁₂, x₁₃, x₂₃, y] (hyperdetEta e₁ e₂ e₃) := by
  rw [eval_hyperdetEta]
  simp only [Matrix.cons_val]
  ring

/-- The `η`-hyperdeterminant is the hyperdeterminant after the scaling `x₁₂ ↦ e₃x₁₂`,
`x₁₃ ↦ e₂x₁₃`, `x₂₃ ↦ e₁x₂₃`, `y ↦ e₁e₂e₃ y`. Evaluation identity; project-local:
lem:hd_sergeev (b). -/
theorem hyperdetEta_gauge (e₁ e₂ e₃ x x₁ x₂ x₃ x₁₂ x₁₃ x₂₃ y : R) :
    eval ![x, x₁, x₂, x₃, x₁₂, x₁₃, x₂₃, y] (hyperdetEta e₁ e₂ e₃) =
      eval ![x, x₁, x₂, x₃, e₃ * x₁₂, e₂ * x₁₃, e₁ * x₂₃, e₁ * e₂ * e₃ * y]
        (hyperdet : MvPolynomial (Fin 8) R) := by
  rw [eval_hyperdetEta, eval_hyperdet]
  simp only [Matrix.cons_val]
  ring

end Defs

section Field

variable {K : Type*} [Field K]

/-- The `T`-coefficient of the slot-7 quadratic of `hyperdet`. Project-local: lem:hd_seven. -/
def hdB1 (f : Fin 8 → K) : K :=
  -2 * f 0 * (f 1 * f 6 + f 2 * f 5 + f 3 * f 4) + 4 * (f 1 * f 2 * f 3)

/-- The constant coefficient of the slot-7 quadratic of `hyperdet`. Project-local: lem:hd_seven. -/
def hdB0 (f : Fin 8 → K) : K :=
  (f 1 * f 6) ^ 2 + (f 2 * f 5) ^ 2 + (f 3 * f 4) ^ 2
    - 2 * (f 1 * f 6 * (f 2 * f 5) + f 1 * f 6 * (f 3 * f 4) + f 2 * f 5 * (f 3 * f 4))
    + 4 * (f 0 * f 4 * f 5 * f 6)

/-- The slot-7 polynomial of `hyperdet` is the quadratic `f₀² T² + b₁ T + b₀`.
Project-local: lem:hd_seven. -/
theorem sevenPoly_hyperdet (f : Fin 8 → K) :
    sevenPoly hyperdet f =
      Polynomial.C (f 0 ^ 2) * Polynomial.X ^ 2 + Polynomial.C (hdB1 f) * Polynomial.X
        + Polynomial.C (hdB0 f) := by
  simp only [sevenPoly, hyperdet, hdB1, hdB0, map_mul, map_sub, map_add, map_pow, aeval_X,
    map_ofNat]
  simp only [Fin.isValue, Fin.reduceEq, ite_false, ite_true]
  simp only [Polynomial.C_neg, Polynomial.C_ofNat]
  ring

/-- The slot-7 value of `hyperdet` at a face datum, as the quadratic in `t`. -/
theorem eval_sevenPoly_hyperdet (f : Fin 8 → K) (t : K) :
    (sevenPoly hyperdet f).eval t = f 0 ^ 2 * t ^ 2 + hdB1 f * t + hdB0 f := by
  simp [sevenPoly_hyperdet]

/-- With `f₀ ≠ 0` the slot-7 polynomial of `hyperdet` has degree two. -/
theorem natDegree_sevenPoly_hyperdet {f : Fin 8 → K} (h : f 0 ≠ 0) :
    (sevenPoly hyperdet f).natDegree = 2 := by
  rw [sevenPoly_hyperdet]
  exact Polynomial.natDegree_quadratic (pow_ne_zero 2 h)

private theorem d7_add {p q : MvPolynomial (Fin 8) K} {n : ℕ} (hp : degreeOf 7 p ≤ n)
    (hq : degreeOf 7 q ≤ n) : degreeOf 7 (p + q) ≤ n :=
  (degreeOf_add_le _ _ _).trans (max_le hp hq)

private theorem d7_sub {p q : MvPolynomial (Fin 8) K} {n : ℕ} (hp : degreeOf 7 p ≤ n)
    (hq : degreeOf 7 q ≤ n) : degreeOf 7 (p - q) ≤ n :=
  (degreeOf_sub_le _ _ _).trans (max_le hp hq)

private theorem d7_mul {p q : MvPolynomial (Fin 8) K} {a b : ℕ} (hp : degreeOf 7 p ≤ a)
    (hq : degreeOf 7 q ≤ b) : degreeOf 7 (p * q) ≤ a + b :=
  (degreeOf_mul_le _ _ _).trans (Nat.add_le_add hp hq)

private theorem d7_mul0 {p q : MvPolynomial (Fin 8) K} (hp : degreeOf 7 p ≤ 0)
    (hq : degreeOf 7 q ≤ 0) : degreeOf 7 (p * q) ≤ 0 :=
  d7_mul hp hq

private theorem d7_X {j : Fin 8} (hj : j ≠ 7) : degreeOf 7 (X j : MvPolynomial (Fin 8) K) ≤ 0 := by
  rw [degreeOf_X, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hj)]

private theorem d7_X7 : degreeOf 7 (X 7 : MvPolynomial (Fin 8) K) ≤ 1 := by
  rw [degreeOf_X]; simp

private theorem d7_C (c : K) : degreeOf 7 (C c : MvPolynomial (Fin 8) K) ≤ 0 := by
  rw [degreeOf_C]

private theorem hyperdet_decomp : (hyperdet : MvPolynomial (Fin 8) K) =
    X 7 * X 7 * (X 0 * X 0)
      + X 7 * (C (-2) * X 0 * (X 1 * X 6 + X 2 * X 5 + X 3 * X 4) + C 4 * (X 1 * X 2 * X 3))
      + (X 1 * X 6 * (X 1 * X 6) + X 2 * X 5 * (X 2 * X 5) + X 3 * X 4 * (X 3 * X 4)
        - C 2 * (X 1 * X 6 * (X 2 * X 5) + X 1 * X 6 * (X 3 * X 4) + X 2 * X 5 * (X 3 * X 4))
        + C 4 * (X 0 * X 4 * X 5 * X 6)) := by
  simp only [hyperdet, map_neg, map_ofNat]
  ring

/-- `hyperdet` has degree two in `X₇`. Project-local: lem:hd_seven. -/
theorem degreeOf_hyperdet_seven : (hyperdet : MvPolynomial (Fin 8) K).degreeOf 7 = 2 := by
  refine le_antisymm ?_ ?_
  · rw [hyperdet_decomp]
    refine d7_add (d7_add ?_ ?_) ?_
    · exact d7_mul (d7_mul d7_X7 d7_X7) (d7_mul0 (d7_X (by decide)) (d7_X (by decide)))
    · refine (d7_mul d7_X7 (b := 0) ?_).trans (by omega)
      repeat (first | with_reducible apply d7_add | with_reducible apply d7_sub |
        with_reducible apply d7_mul0 | with_reducible exact d7_C _ |
        with_reducible exact d7_X (by decide))
    · refine le_trans ?_ (Nat.zero_le 2)
      repeat (first | with_reducible apply d7_add | with_reducible apply d7_sub |
        with_reducible apply d7_mul0 | with_reducible exact d7_C _ |
        with_reducible exact d7_X (by decide))
  · have := natDegree_sevenPoly_le (hyperdet : MvPolynomial (Fin 8) K) (fun _ ↦ 1)
    rwa [natDegree_sevenPoly_hyperdet one_ne_zero] at this

/-- The principal-minor top of a face: `det [[x₁,s₁₂,s₁₃],[s₁₂,x₂,s₂₃],[s₁₃,s₂₃,x₃]] / x²`.
Project-local: lem:hd_roots. -/
noncomputable def faceTop (x x₁ x₂ x₃ s₁₂ s₁₃ s₂₃ : K) : K :=
  (x₁ * x₂ * x₃ - x₁ * s₂₃ ^ 2 - x₂ * s₁₃ ^ 2 - x₃ * s₁₂ ^ 2 + 2 * s₁₂ * s₁₃ * s₂₃) / x ^ 2

/-- (I1) `hyperdet` vanishes at the face datum with pair values `xₐ_b = (xₐx_b - sₐ_b²)/x` and
top `faceTop`. Project-local: lem:hd_roots. -/
theorem hyperdet_face_root {x : K} (hx : x ≠ 0) (x₁ x₂ x₃ s₁₂ s₁₃ s₂₃ : K) :
    eval ![x, x₁, x₂, x₃, (x₁ * x₂ - s₁₂ ^ 2) / x, (x₁ * x₃ - s₁₃ ^ 2) / x,
      (x₂ * x₃ - s₂₃ ^ 2) / x, faceTop x x₁ x₂ x₃ s₁₂ s₁₃ s₂₃] hyperdet = 0 := by
  rw [eval_hyperdet]
  simp only [Matrix.cons_val, faceTop]
  field_simp
  ring

/-- (I1) in slot-7 form: `faceTop` is a root of the slot-7 polynomial of the face. -/
theorem eval_sevenPoly_faceTop {x : K} (hx : x ≠ 0) (x₁ x₂ x₃ s₁₂ s₁₃ s₂₃ : K) :
    (sevenPoly hyperdet (face x x₁ x₂ x₃ ((x₁ * x₂ - s₁₂ ^ 2) / x) ((x₁ * x₃ - s₁₃ ^ 2) / x)
      ((x₂ * x₃ - s₂₃ ^ 2) / x))).eval (faceTop x x₁ x₂ x₃ s₁₂ s₁₃ s₂₃) = 0 := by
  rw [eval_sevenPoly, evalP, ← hyperdet_face_root hx x₁ x₂ x₃ s₁₂ s₁₃ s₂₃]
  refine congrArg (fun g ↦ MvPolynomial.eval g (hyperdet : MvPolynomial (Fin 8) K))
    (funext fun i ↦ ?_)
  fin_cases i <;> simp [face]

/-- (I2) `x₁₃x₂₃ - x₃ · faceTop = ((x₃s₁₂ - s₁₃s₂₃)/x)²`: the pair values of an upper face again
have principal-minor form. Project-local: lem:hd_roots. -/
theorem shifted_root_sq {x : K} (hx : x ≠ 0) (x₁ x₂ x₃ s₁₂ s₁₃ s₂₃ : K) :
    (x₁ * x₃ - s₁₃ ^ 2) / x * ((x₂ * x₃ - s₂₃ ^ 2) / x) - x₃ * faceTop x x₁ x₂ x₃ s₁₂ s₁₃ s₂₃ =
      ((x₃ * s₁₂ - s₁₃ * s₂₃) / x) ^ 2 := by
  simp only [faceTop]
  field_simp
  ring

/-- The slot-7 polynomial of a principal-minor face factors as `x² (T - y₊)(T - y₋)`, with
`y₊, y₋` the face tops for `±s₁₂`. Project-local: lem:hd_roots. -/
theorem sevenPoly_hyperdet_factor {x : K} (hx : x ≠ 0) (x₁ x₂ x₃ s₁₂ s₁₃ s₂₃ : K) :
    sevenPoly hyperdet (face x x₁ x₂ x₃ ((x₁ * x₂ - s₁₂ ^ 2) / x) ((x₁ * x₃ - s₁₃ ^ 2) / x)
      ((x₂ * x₃ - s₂₃ ^ 2) / x)) =
      Polynomial.C (x ^ 2) * (Polynomial.X - Polynomial.C (faceTop x x₁ x₂ x₃ s₁₂ s₁₃ s₂₃)) *
        (Polynomial.X - Polynomial.C (faceTop x x₁ x₂ x₃ (-s₁₂) s₁₃ s₂₃)) := by
  rw [sevenPoly_hyperdet]
  set a := faceTop x x₁ x₂ x₃ s₁₂ s₁₃ s₂₃
  set b := faceTop x x₁ x₂ x₃ (-s₁₂) s₁₃ s₂₃
  have h1 : hdB1 (face x x₁ x₂ x₃ ((x₁ * x₂ - s₁₂ ^ 2) / x) ((x₁ * x₃ - s₁₃ ^ 2) / x)
      ((x₂ * x₃ - s₂₃ ^ 2) / x)) = -(x ^ 2 * (a + b)) := by
    simp only [hdB1, face, a, b, faceTop, Matrix.cons_val]
    field_simp
    ring
  have h0 : hdB0 (face x x₁ x₂ x₃ ((x₁ * x₂ - s₁₂ ^ 2) / x) ((x₁ * x₃ - s₁₃ ^ 2) / x)
      ((x₂ * x₃ - s₂₃ ^ 2) / x)) = x ^ 2 * (a * b) := by
    simp only [hdB0, face, a, b, faceTop, Matrix.cons_val]
    field_simp
    ring
  have hf0 : face x x₁ x₂ x₃ ((x₁ * x₂ - s₁₂ ^ 2) / x) ((x₁ * x₃ - s₁₃ ^ 2) / x)
      ((x₂ * x₃ - s₂₃ ^ 2) / x) 0 = x := rfl
  rw [h1, h0, hf0]
  simp only [map_neg, map_mul, map_add]
  ring

/-- The common top `det M / x³`, `M` the symmetric `4 × 4` matrix with diagonal `x₁, …, x₄` and
off-diagonal entries `sₐ_b`. Project-local: lem:hd_top. -/
noncomputable def top4 (x x₁ x₂ x₃ x₄ s₁₂ s₁₃ s₁₄ s₂₃ s₂₄ s₃₄ : K) : K :=
  (x₁ * x₂ * x₃ * x₄
    - (x₁ * x₂ * s₃₄ ^ 2 + x₁ * x₃ * s₂₄ ^ 2 + x₁ * x₄ * s₂₃ ^ 2 + x₂ * x₃ * s₁₄ ^ 2
      + x₂ * x₄ * s₁₃ ^ 2 + x₃ * x₄ * s₁₂ ^ 2)
    + 2 * (x₄ * (s₁₂ * s₁₃ * s₂₃) + x₃ * (s₁₂ * s₁₄ * s₂₄) + x₂ * (s₁₃ * s₁₄ * s₃₄)
      + x₁ * (s₂₃ * s₂₄ * s₃₄))
    + (s₁₂ ^ 2 * s₃₄ ^ 2 + s₁₃ ^ 2 * s₂₄ ^ 2 + s₁₄ ^ 2 * s₂₃ ^ 2)
    - 2 * (s₁₂ * s₂₃ * s₃₄ * s₁₄ + s₁₂ * s₂₄ * s₃₄ * s₁₃ + s₁₃ * s₂₃ * s₂₄ * s₁₄)) / x ^ 3

/-- The principal-minor initial datum: pair values `xₐ_b = (xₐx_b - sₐ_b²)/x`.
Project-local: lem:hd_top. -/
noncomputable def pmInitial (x x₁ x₂ x₃ x₄ s₁₂ s₁₃ s₁₄ s₂₃ s₂₄ s₃₄ : K) : Initial K :=
  ⟨x, x₁, x₂, x₃, x₄, (x₁ * x₂ - s₁₂ ^ 2) / x, (x₁ * x₃ - s₁₃ ^ 2) / x,
    (x₁ * x₄ - s₁₄ ^ 2) / x, (x₂ * x₃ - s₂₃ ^ 2) / x, (x₂ * x₄ - s₂₄ ^ 2) / x,
    (x₃ * x₄ - s₃₄ ^ 2) / x⟩

/-- The principal-minor branch: the four face tops of the lower faces `123, 124, 134, 234`.
Project-local: lem:hd_top. -/
noncomputable def pmBranch (x x₁ x₂ x₃ x₄ s₁₂ s₁₃ s₁₄ s₂₃ s₂₄ s₃₄ : K) : Fin 4 → K :=
  ![faceTop x x₁ x₂ x₃ s₁₂ s₁₃ s₂₃, faceTop x x₁ x₂ x₄ s₁₂ s₁₄ s₂₄,
    faceTop x x₁ x₃ x₄ s₁₃ s₁₄ s₃₄, faceTop x x₂ x₃ x₄ s₂₃ s₂₄ s₃₄]

/-- (I3) On the principal-minor datum with the principal-minor branch, `hyperdet` has the common
top `top4` on all four upper faces (forward 4-cube test, candidate variant only).
Project-local: lem:hd_top. -/
theorem hyperdet_upper_top {x : K} (hx : x ≠ 0) (x₁ x₂ x₃ x₄ s₁₂ s₁₃ s₁₄ s₂₃ s₂₄ s₃₄ : K)
    (i : Fin 4) :
    ((pmInitial x x₁ x₂ x₃ x₄ s₁₂ s₁₃ s₁₄ s₂₃ s₂₄ s₃₄).upperPolyR hyperdet
        (pmBranch x x₁ x₂ x₃ x₄ s₁₂ s₁₃ s₁₄ s₂₃ s₂₄ s₃₄) i).eval
      (top4 x x₁ x₂ x₃ x₄ s₁₂ s₁₃ s₁₄ s₂₃ s₂₄ s₃₄) = 0 := by
  rw [Initial.upperPolyR, eval_sevenPoly_hyperdet]
  fin_cases i
  · simp only [Initial.upperFaceAt, pmInitial, pmBranch, face, hdB1, hdB0, faceTop, top4,
      Matrix.cons_val, Fin.zero_eta]
    field_simp
    ring
  · simp only [Initial.upperFaceAt, pmInitial, pmBranch, face, hdB1, hdB0, faceTop, top4,
      Matrix.cons_val, Fin.mk_one]
    field_simp
    ring
  · simp only [Initial.upperFaceAt, pmInitial, pmBranch, face, hdB1, hdB0, faceTop, top4,
      Matrix.cons_val, Fin.reduceFinMk]
    field_simp
    ring
  · simp only [Initial.upperFaceAt, pmInitial, pmBranch, face, hdB1, hdB0, faceTop, top4,
      Matrix.cons_val, Fin.reduceFinMk]
    field_simp
    ring

/-! ### Admissibility over an algebraically closed field -/

/-- The principal-minor branch is a branch of `hyperdet` with common top `top4`. -/
private theorem pm_branch_shared {x : K} (hx : x ≠ 0) (x₁ x₂ x₃ x₄ s₁₂ s₁₃ s₁₄ s₂₃ s₂₄ s₃₄ : K) :
    (pmInitial x x₁ x₂ x₃ x₄ s₁₂ s₁₃ s₁₄ s₂₃ s₂₄ s₃₄).IsBranch hyperdet
        (pmBranch x x₁ x₂ x₃ x₄ s₁₂ s₁₃ s₁₄ s₂₃ s₂₄ s₃₄) ∧
      (pmInitial x x₁ x₂ x₃ x₄ s₁₂ s₁₃ s₁₄ s₂₃ s₂₄ s₃₄).SharedTopAt hyperdet
        (pmBranch x x₁ x₂ x₃ x₄ s₁₂ s₁₃ s₁₄ s₂₃ s₂₄ s₃₄) := by
  refine ⟨fun ℓ ↦ ?_, ⟨_, hyperdet_upper_top hx x₁ x₂ x₃ x₄ s₁₂ s₁₃ s₁₄ s₂₃ s₂₄ s₃₄⟩⟩
  fin_cases ℓ
  · exact eval_sevenPoly_faceTop hx x₁ x₂ x₃ s₁₂ s₁₃ s₂₃
  · exact eval_sevenPoly_faceTop hx x₁ x₂ x₄ s₁₂ s₁₄ s₂₄
  · exact eval_sevenPoly_faceTop hx x₁ x₃ x₄ s₁₃ s₁₄ s₃₄
  · exact eval_sevenPoly_faceTop hx x₂ x₃ x₄ s₂₃ s₂₄ s₃₄

/-- Every root of a principal-minor face is one of the two face tops `y₊, y₋`. -/
private theorem root_cases {x : K} (hx : x ≠ 0) (x₁ x₂ x₃ s₁₂ s₁₃ s₂₃ r : K)
    (hr : (sevenPoly hyperdet (face x x₁ x₂ x₃ ((x₁ * x₂ - s₁₂ ^ 2) / x)
      ((x₁ * x₃ - s₁₃ ^ 2) / x) ((x₂ * x₃ - s₂₃ ^ 2) / x))).eval r = 0) :
    r = faceTop x x₁ x₂ x₃ s₁₂ s₁₃ s₂₃ ∨ r = faceTop x x₁ x₂ x₃ (-s₁₂) s₁₃ s₂₃ := by
  rw [sevenPoly_hyperdet_factor hx] at hr
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
    mul_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, hx,
    false_or, sub_eq_zero] at hr
  exact hr

/-- The principal-minor datum is unchanged by a sign flip of one `sₐ_b`. -/
private theorem pmInitial_neg (x x₁ x₂ x₃ x₄ s₁₂ s₁₃ s₁₄ s₂₃ s₂₄ s₃₄ : K) :
    pmInitial x x₁ x₂ x₃ x₄ s₁₂ s₁₃ s₁₄ s₂₃ s₂₄ s₃₄ =
      pmInitial x x₁ x₂ x₃ x₄ (-s₁₂) s₁₃ s₁₄ s₂₃ s₂₄ s₃₄ ∧
    pmInitial x x₁ x₂ x₃ x₄ s₁₂ s₁₃ s₁₄ s₂₃ s₂₄ s₃₄ =
      pmInitial x x₁ x₂ x₃ x₄ s₁₂ (-s₁₃) s₁₄ s₂₃ s₂₄ s₃₄ ∧
    pmInitial x x₁ x₂ x₃ x₄ s₁₂ s₁₃ s₁₄ s₂₃ s₂₄ s₃₄ =
      pmInitial x x₁ x₂ x₃ x₄ s₁₂ s₁₃ s₁₄ (-s₂₃) s₂₄ s₃₄ := by
  simp [pmInitial]

/-- On a principal-minor datum every root of every lower face extends to a branch with a common
top. -/
private theorem pm_extend {x : K} (hx : x ≠ 0) (x₁ x₂ x₃ x₄ s₁₂ s₁₃ s₁₄ s₂₃ s₂₄ s₃₄ : K)
    (ℓ : Fin 4) (r : K)
    (hr : ((pmInitial x x₁ x₂ x₃ x₄ s₁₂ s₁₃ s₁₄ s₂₃ s₂₄ s₃₄).lowerPolyR hyperdet ℓ).eval r = 0) :
    ∃ y, (pmInitial x x₁ x₂ x₃ x₄ s₁₂ s₁₃ s₁₄ s₂₃ s₂₄ s₃₄).IsBranch hyperdet y ∧ y ℓ = r ∧
      (pmInitial x x₁ x₂ x₃ x₄ s₁₂ s₁₃ s₁₄ s₂₃ s₂₄ s₃₄).SharedTopAt hyperdet y := by
  obtain ⟨e12, e13, e23⟩ := pmInitial_neg x x₁ x₂ x₃ x₄ s₁₂ s₁₃ s₁₄ s₂₃ s₂₄ s₃₄
  fin_cases ℓ
  · rcases root_cases hx x₁ x₂ x₃ s₁₂ s₁₃ s₂₃ r hr with h | h
    · exact ⟨_, (pm_branch_shared hx ..).1, h.symm, (pm_branch_shared hx ..).2⟩
    · rw [e12]
      exact ⟨_, (pm_branch_shared hx ..).1, h.symm, (pm_branch_shared hx ..).2⟩
  · rcases root_cases hx x₁ x₂ x₄ s₁₂ s₁₄ s₂₄ r hr with h | h
    · exact ⟨_, (pm_branch_shared hx ..).1, h.symm, (pm_branch_shared hx ..).2⟩
    · rw [e12]
      exact ⟨_, (pm_branch_shared hx ..).1, h.symm, (pm_branch_shared hx ..).2⟩
  · rcases root_cases hx x₁ x₃ x₄ s₁₃ s₁₄ s₃₄ r hr with h | h
    · exact ⟨_, (pm_branch_shared hx ..).1, h.symm, (pm_branch_shared hx ..).2⟩
    · rw [e13]
      exact ⟨_, (pm_branch_shared hx ..).1, h.symm, (pm_branch_shared hx ..).2⟩
  · rcases root_cases hx x₂ x₃ x₄ s₂₃ s₂₄ s₃₄ r hr with h | h
    · exact ⟨_, (pm_branch_shared hx ..).1, h.symm, (pm_branch_shared hx ..).2⟩
    · rw [e23]
      exact ⟨_, (pm_branch_shared hx ..).1, h.symm, (pm_branch_shared hx ..).2⟩

/-- Over an algebraically closed field every initial datum with `x ≠ 0` is principal-minor. -/
private theorem exists_pm [IsAlgClosed K] (v : Initial K) (hx : v.x ≠ 0) :
    ∃ s₁₂ s₁₃ s₁₄ s₂₃ s₂₄ s₃₄ : K,
      v = pmInitial v.x v.x₁ v.x₂ v.x₃ v.x₄ s₁₂ s₁₃ s₁₄ s₂₃ s₂₄ s₃₄ := by
  have key : ∀ a b c : K, ∃ s : K, c = (a * b - s ^ 2) / v.x := fun a b c ↦ by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (a * b - v.x * c)
    refine ⟨s, ?_⟩
    rw [eq_div_iff hx]
    linear_combination -hs
  obtain ⟨s₁₂, h₁₂⟩ := key v.x₁ v.x₂ v.x₁₂
  obtain ⟨s₁₃, h₁₃⟩ := key v.x₁ v.x₃ v.x₁₃
  obtain ⟨s₁₄, h₁₄⟩ := key v.x₁ v.x₄ v.x₁₄
  obtain ⟨s₂₃, h₂₃⟩ := key v.x₂ v.x₃ v.x₂₃
  obtain ⟨s₂₄, h₂₄⟩ := key v.x₂ v.x₄ v.x₂₄
  obtain ⟨s₃₄, h₃₄⟩ := key v.x₃ v.x₄ v.x₃₄
  refine ⟨s₁₂, s₁₃, s₁₄, s₂₃, s₂₄, s₃₄, ?_⟩
  cases v
  simp only [pmInitial, Initial.mk.injEq] at *
  exact ⟨trivial, trivial, trivial, trivial, trivial, h₁₂, h₁₃, h₁₄, h₂₃, h₂₄, h₃₄⟩

/-- Over an algebraically closed field, `hyperdet` passes the admissible variant of the forward
4-cube test (candidate definition `AdmissibleBranch`, not the project's chosen definition), with
witness `g = z₀z₁z₂z₃z₄`. Not multi-affine; no BHCC claim. Project-local: thm:hd_admissible. -/
theorem admissibleBranch_hyperdet [IsAlgClosed K] :
    AdmissibleBranch (hyperdet : MvPolynomial (Fin 8) K) := by
  refine ⟨by rw [degreeOf_hyperdet_seven]; omega, X 0 * X 1 * X 2 * X 3 * X 4, ?_, fun z hz ↦ ?_⟩
  · simp only [ne_eq, mul_eq_zero, X_ne_zero, or_self, not_false_eq_true]
  · simp only [map_mul, eval_X, ne_eq, mul_eq_zero, not_or] at hz
    obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := hz
    refine ⟨fun ℓ ↦ ?_, fun y _ i ↦ ?_, fun ℓ r hr ↦ ?_⟩
    · rw [Initial.lowerPolyR, degreeOf_hyperdet_seven]
      fin_cases ℓ <;> exact natDegree_sevenPoly_hyperdet h0
    · rw [Initial.upperPolyR, degreeOf_hyperdet_seven]
      fin_cases i
      · exact natDegree_sevenPoly_hyperdet h1
      · exact natDegree_sevenPoly_hyperdet h2
      · exact natDegree_sevenPoly_hyperdet h3
      · exact natDegree_sevenPoly_hyperdet h4
    · obtain ⟨s₁₂, s₁₃, s₁₄, s₂₃, s₂₄, s₃₄, hv⟩ := exists_pm (initialOfCoords z) h0
      rw [hv] at hr ⊢
      exact pm_extend h0 _ _ _ _ _ _ _ _ _ _ ℓ r hr

/-! ### Irreducibility in characteristic zero -/

/-- `MvPolynomial (Fin 8) K` as polynomials in `X₇` over the other seven variables. -/
private noncomputable def E7 :
    MvPolynomial (Fin 8) K ≃ₐ[K] Polynomial (MvPolynomial {j : Fin 8 // j ≠ 7} K) :=
  (renameEquiv K (Equiv.optionSubtypeNe (7 : Fin 8)).symm).trans (optionEquivLeft K _)

private theorem E7_X7 : E7 (X 7 : MvPolynomial (Fin 8) K) = Polynomial.X := by
  simp [E7]

private theorem E7_X {j : Fin 8} (hj : j ≠ 7) :
    E7 (X j : MvPolynomial (Fin 8) K) = Polynomial.C (X ⟨j, hj⟩) := by
  simp [E7, Equiv.optionSubtypeNe_symm_of_ne hj]

/-- The other seven variables. -/
private noncomputable abbrev yv (j : Fin 8) (hj : j ≠ 7 := by decide) :
    MvPolynomial {j : Fin 8 // j ≠ 7} K :=
  X ⟨j, hj⟩

private noncomputable def B1 : MvPolynomial {j : Fin 8 // j ≠ 7} K :=
  -2 * yv 0 * (yv 1 * yv 6 + yv 2 * yv 5 + yv 3 * yv 4) + 4 * (yv 1 * yv 2 * yv 3)

private noncomputable def B0 : MvPolynomial {j : Fin 8 // j ≠ 7} K :=
  (yv 1 * yv 6) ^ 2 + (yv 2 * yv 5) ^ 2 + (yv 3 * yv 4) ^ 2
    - 2 * (yv 1 * yv 6 * (yv 2 * yv 5) + yv 1 * yv 6 * (yv 3 * yv 4) + yv 2 * yv 5 * (yv 3 * yv 4))
    + 4 * (yv 0 * yv 4 * yv 5 * yv 6)

private theorem E7_hyperdet :
    E7 (hyperdet : MvPolynomial (Fin 8) K) =
      Polynomial.C (yv 0 ^ 2) * Polynomial.X ^ 2 + Polynomial.C B1 * Polynomial.X
        + Polynomial.C B0 := by
  simp only [hyperdet, B1, B0, map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg, E7_X7,
    E7_X (show (0 : Fin 8) ≠ 7 by decide), E7_X (show (1 : Fin 8) ≠ 7 by decide),
    E7_X (show (2 : Fin 8) ≠ 7 by decide), E7_X (show (3 : Fin 8) ≠ 7 by decide),
    E7_X (show (4 : Fin 8) ≠ 7 by decide), E7_X (show (5 : Fin 8) ≠ 7 by decide),
    E7_X (show (6 : Fin 8) ≠ 7 by decide)]
  ring

/-- The coefficients of a quadratic. -/
private theorem quad_coeff {R : Type*} [CommRing R] (a b c : R) :
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).coeff 2
        = a ∧
      (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X
        + Polynomial.C c).coeff 1 = b ∧
      (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X
        + Polynomial.C c).coeff 0 = c := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C] <;> norm_num

/-- A common divisor of `y₀²` and `B₀` is a unit (`y₀` is prime and does not divide `B₀`). -/
private theorem isUnit_of_dvd_B0 {c : MvPolynomial {j : Fin 8 // j ≠ 7} K}
    (h2 : c ∣ yv 0 ^ 2) (h0 : c ∣ B0) : IsUnit c := by
  obtain ⟨i, hi, hc⟩ := (dvd_prime_pow (X_prime (R := K)) 2).mp h2
  rcases i with _ | i
  · rw [pow_zero] at hc
    exact associated_one_iff_isUnit.mp hc
  · exfalso
    have hy : (yv 0 : MvPolynomial {j : Fin 8 // j ≠ 7} K) ∣ B0 :=
      ((dvd_pow_self _ (Nat.succ_ne_zero i)).trans hc.symm.dvd).trans h0
    obtain ⟨r, hr⟩ := hy
    have := congrArg (MvPolynomial.eval
      (fun j : {j : Fin 8 // j ≠ 7} ↦ if j.1 = 1 ∨ j.1 = 6 then (1 : K) else 0)) hr
    simp [B0] at this

/-- If `E₇ hyperdet = f * g` with `g` of degree `0` in `X₇`, then `g` is a unit. -/
private theorem isUnit_of_natDegree_zero {f g : Polynomial (MvPolynomial {j : Fin 8 // j ≠ 7} K)}
    (h : E7 (hyperdet : MvPolynomial (Fin 8) K) = f * g) (hg : g.natDegree = 0) : IsUnit g := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero hg] at h ⊢
  obtain ⟨q2, -, q0⟩ := quad_coeff (yv 0 ^ 2 : MvPolynomial {j : Fin 8 // j ≠ 7} K) B1 B0
  refine Polynomial.isUnit_C.mpr (isUnit_of_dvd_B0 ⟨f.coeff 2, ?_⟩ ⟨f.coeff 0, ?_⟩)
  · have := congrArg (fun p ↦ p.coeff 2) h
    simp only [E7_hyperdet, Polynomial.coeff_mul_C, q2] at this
    rw [this, mul_comm]
  · have := congrArg (fun p ↦ p.coeff 0) h
    simp only [E7_hyperdet, Polynomial.coeff_mul_C, q0] at this
    rw [this, mul_comm]

/-- The slice `x = x₁₃ = x₂₃ = 1`, `x₁ = x₂ = x₃ = 0`, `x₁₂ = Y`. -/
private noncomputable def sliceHom :
    MvPolynomial {j : Fin 8 // j ≠ 7} K →+* Polynomial K :=
  eval₂Hom Polynomial.C fun j ↦
    if j.1 = 4 then Polynomial.X else if j.1 = 0 ∨ j.1 = 5 ∨ j.1 = 6 then 1 else 0

private theorem map_sliceHom_hyperdet :
    (E7 (hyperdet : MvPolynomial (Fin 8) K)).map sliceHom =
      Polynomial.X ^ 2 + Polynomial.C (Polynomial.C 4 * Polynomial.X) := by
  rw [E7_hyperdet]
  simp [sliceHom, B1, B0]
  exact (map_ofNat Polynomial.C 4).symm

/-- On the slice, `T² + 4Y` has no factorization into two factors of degree one. -/
private theorem not_linear_factors [CharZero K] {F G : Polynomial (Polynomial K)}
    (hF : F.natDegree ≤ 1) (hG : G.natDegree ≤ 1)
    (h : Polynomial.X ^ 2 + Polynomial.C (Polynomial.C 4 * Polynomial.X) = F * G) : False := by
  rw [Polynomial.eq_X_add_C_of_natDegree_le_one hF,
    Polynomial.eq_X_add_C_of_natDegree_le_one hG] at h
  set a := F.coeff 1
  set b := F.coeff 0
  set c := G.coeff 1
  set d := G.coeff 0
  have hexp : (Polynomial.C a * Polynomial.X + Polynomial.C b) *
      (Polynomial.C c * Polynomial.X + Polynomial.C d) =
      Polynomial.C (a * c) * Polynomial.X ^ 2 + Polynomial.C (a * d + b * c) * Polynomial.X
        + Polynomial.C (b * d) := by
    simp only [map_mul, map_add]
    ring
  have hlhs : (Polynomial.X ^ 2 + Polynomial.C (Polynomial.C 4 * Polynomial.X) :
      Polynomial (Polynomial K)) = Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C 0 *
        Polynomial.X + Polynomial.C (Polynomial.C 4 * Polynomial.X) := by
    simp
  rw [hexp, hlhs] at h
  obtain ⟨l2, l1, l0⟩ := quad_coeff (1 : Polynomial K) 0 (Polynomial.C 4 * Polynomial.X)
  obtain ⟨r2, r1, r0⟩ := quad_coeff (a * c) (a * d + b * c) (b * d)
  have e2 : 1 = a * c := by rw [← l2, ← r2, h]
  have e1 : 0 = a * d + b * c := by rw [← l1, ← r1, h]
  have e0 : Polynomial.C 4 * Polynomial.X = b * d := by rw [← l0, ← r0, h]
  have h4 : (Polynomial.C 4 : Polynomial K) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (by norm_num)
  have h4X : (Polynomial.C 4 * Polynomial.X : Polynomial K) ≠ 0 :=
    mul_ne_zero h4 Polynomial.X_ne_zero
  have ha : IsUnit a := IsUnit.of_mul_eq_one c e2.symm
  have hc : IsUnit c := IsUnit.of_mul_eq_one_right a e2.symm
  have hb : b ≠ 0 := by
    rintro hb
    rw [hb, zero_mul] at e0
    exact h4X e0
  have key : b ^ 2 * c = -(Polynomial.C 4 * Polynomial.X) * a := by
    linear_combination (-b) * e1 + a * e0
  have hdl : (b ^ 2 * c).natDegree = 2 * b.natDegree := by
    rw [Polynomial.natDegree_mul (pow_ne_zero 2 hb) hc.ne_zero, Polynomial.natDegree_pow,
      Polynomial.natDegree_eq_zero_of_isUnit hc]
    ring
  have hdr : (-(Polynomial.C 4 * Polynomial.X) * a).natDegree = 1 := by
    rw [Polynomial.natDegree_mul (neg_ne_zero.mpr h4X) ha.ne_zero, Polynomial.natDegree_neg,
      Polynomial.natDegree_C_mul_X _ (by norm_num), Polynomial.natDegree_eq_zero_of_isUnit ha]
  rw [key, hdr] at hdl
  omega

/-- In characteristic zero the hyperdeterminant is irreducible in `K[X₀, …, X₇]`.
Project-local: thm:hd_irreducible. -/
theorem irreducible_hyperdet [CharZero K] : Irreducible (hyperdet : MvPolynomial (Fin 8) K) := by
  have hy : (yv 0 ^ 2 : MvPolynomial {j : Fin 8 // j ≠ 7} K) ≠ 0 :=
    pow_ne_zero 2 (X_ne_zero _)
  have hdeg : (E7 (hyperdet : MvPolynomial (Fin 8) K)).natDegree = 2 := by
    rw [E7_hyperdet]
    exact Polynomial.natDegree_quadratic hy
  refine ⟨fun hu ↦ ?_, fun p q h ↦ ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit ((isUnit_map_iff E7 _).mpr hu)
    omega
  · have hpq : E7 (hyperdet : MvPolynomial (Fin 8) K) = E7 p * E7 q := by rw [h, map_mul]
    have hne : E7 (hyperdet : MvPolynomial (Fin 8) K) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg
      omega
    have hp0 : E7 p ≠ 0 := by rintro hp; rw [hp, zero_mul] at hpq; exact hne hpq
    have hq0 : E7 q ≠ 0 := by rintro hq; rw [hq, mul_zero] at hpq; exact hne hpq
    have hsum : (E7 p).natDegree + (E7 q).natDegree = 2 := by
      rw [← hdeg, hpq, Polynomial.natDegree_mul hp0 hq0]
    by_cases hq : (E7 q).natDegree = 0
    · exact Or.inr ((isUnit_map_iff E7 _).mp (isUnit_of_natDegree_zero hpq hq))
    by_cases hp : (E7 p).natDegree = 0
    · exact Or.inl ((isUnit_map_iff E7 _).mp
        (isUnit_of_natDegree_zero (hpq.trans (mul_comm _ _)) hp))
    exfalso
    have hmap := congrArg (Polynomial.map sliceHom) hpq
    rw [Polynomial.map_mul, map_sliceHom_hyperdet] at hmap
    exact not_linear_factors ((Polynomial.natDegree_map_le).trans (by omega))
      ((Polynomial.natDegree_map_le).trans (by omega)) hmap

end Field

end IntegrableSystems.CubeType.Hyperdet
