module

public import IntegrableSystems.Simplex.GaugeClass.ThreeFactor
public import IntegrableSystems.Simplex.TrackT.InvertibleLaxEmbedding

/-!
# Six-factor fibres of the local Yang–Baxter product are orbits of an eight-torus

The canonical product of six `2 × 2` blocks on the planes `(01, 02, 12, 03, 13, 23)` of four
coordinates is `prod6 s = canonicalProduct (factor id) s`, the product used by the
refactorization principle. Each coordinate `r` of `K⁴` meets exactly three planes. Inserting a
diagonal matrix `D` and its inverse between consecutive factors keeps every factor supported on
its plane exactly when `D` changes only the coordinates of the factor it follows; so on each
coordinate there are two free scalars, `p r` (after the first factor through `r`) and `q r`
(after the second). This gives the gauge torus `Gauge6 K = (Fin 4 → Kˣ) × (Fin 4 → Kˣ)`, of
dimension `8 = 24 - 16`, acting by `act6`:

    s₀ ↦ s₀ diag(p₀, p₁),             s₁ ↦ diag(1/p₀, 1) s₁ diag(q₀, p₂),
    s₂ ↦ diag(1/p₁, 1/p₂) s₂ diag(q₁, q₂),
    s₃ ↦ diag(1/q₀, 1) s₃ diag(1, p₃), s₄ ↦ diag(1/q₁, 1/p₃) s₄ diag(1, q₃),
    s₅ ↦ diag(1/q₂, 1/q₃) s₅.

Main results:

* `prod6_act6`: the gauge preserves the six-factor product (all blocks arbitrary).
* `exists_act6_of_prod6_eq`: on the open set `Omega6` (all six blocks invertible and the blocks
  `s₁, s₃, s₄` with nonzero diagonal entries), every six-tuple of invertible blocks with the same
  product is `act6 g s` for some `g`. This is the "routine exercise" of Kashaev–Korepanov–
  Sergeev (solv-int/9801015, §2.1): the product splits as `W · V`, with `W` the three-factor
  product of the face `012` and `V = P₀₃ P₁₃ P₂₃` the three factors through coordinate `3`;
  `W'⁻¹ W` is diagonal on `Omega6`, and then the three-factor uniqueness
  (`exists_gauge3_of_prod3_eq`) and the shared-coordinate uniqueness
  (`exists_gaugeV_of_V3_eq`, which needs no open condition) finish.
* `act6_injective`: the action is free on tuples of invertible blocks, so the gauge element
  is unique (`existsUnique_act6_of_prod6_eq`).
* `prod6_eq_iff_act6`: on `Omega6`, equal products iff same gauge orbit.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass

open Matrix GroupTetrahedronMaps RefactorizationPrinciple TrackT.LaxEmbeddingBridge
open TrackT.InvertibleLaxEmbedding

variable {K : Type*} [Field K]

/-- Six blocks, in the plane order `(01, 02, 12, 03, 13, 23)`. -/
abbrev Blocks (K : Type*) := Fin 6 → Matrix (Fin 2) (Fin 2) K

/-- The canonical six-factor product of six blocks. -/
def prod6 (s : Blocks K) : Matrix (Fin 4) (Fin 4) K :=
  canonicalProduct (factor (X := Matrix (Fin 2) (Fin 2) K) id) s

/-- The three factors on the face `012`. -/
def W3 (A B C : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 4) (Fin 4) K :=
  planeFactor 0 1 A * (planeFactor 0 2 B * planeFactor 1 2 C)

/-- The three factors through coordinate `3`. -/
def V3 (A B C : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 4) (Fin 4) K :=
  planeFactor 0 3 A * (planeFactor 1 3 B * planeFactor 2 3 C)

theorem prod6_def (s : Blocks K) :
    prod6 s = planeFactor 0 1 (s 0) * (planeFactor 0 2 (s 1) * (planeFactor 1 2 (s 2) *
      (planeFactor 0 3 (s 3) * (planeFactor 1 3 (s 4) * planeFactor 2 3 (s 5))))) := rfl

theorem prod6_eq (s : Blocks K) : prod6 s = W3 (s 0) (s 1) (s 2) * V3 (s 3) (s 4) (s 5) := by
  simp only [prod6_def, W3, V3, mul_assoc]

/-- The canonical product of a family is the six-factor product of its blocks. -/
theorem canonicalProduct_factor {X : Type*} (A : X → Matrix (Fin 2) (Fin 2) K)
    (t : State X) : canonicalProduct (factor A) t = prod6 (fun i ↦ A (t i)) := rfl

theorem isUnit_planeFactor (i : Fin 6) {M : Matrix (Fin 2) (Fin 2) K} (h : M.det ≠ 0) :
    IsUnit (factor (X := Matrix (Fin 2) (Fin 2) K) id i M) :=
  factor_isUnit_of_det id i M h

theorem isUnit_W3 {A B C : Matrix (Fin 2) (Fin 2) K} (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (hC : C.det ≠ 0) : IsUnit (W3 A B C) :=
  (isUnit_planeFactor 0 hA).mul ((isUnit_planeFactor 1 hB).mul (isUnit_planeFactor 2 hC))

theorem W3_row3 (A B C : Matrix (Fin 2) (Fin 2) K) (j : Fin 4) :
    W3 A B C 3 j = (1 : Matrix (Fin 4) (Fin 4) K) 3 j := by
  fin_cases j <;> simp [W3, planeFactor, Matrix.mul_apply, Fin.sum_univ_succ]
  rfl

theorem W3_col3 (A B C : Matrix (Fin 2) (Fin 2) K) (i : Fin 4) :
    W3 A B C i 3 = (1 : Matrix (Fin 4) (Fin 4) K) i 3 := by
  fin_cases i <;> simp [W3, planeFactor, Matrix.mul_apply, Fin.sum_univ_succ]
  rfl

theorem mul_apply_col3 {M N : Matrix (Fin 4) (Fin 4) K}
    (hN : ∀ k, N k 3 = (1 : Matrix (Fin 4) (Fin 4) K) k 3) (i : Fin 4) :
    (M * N) i 3 = M i 3 := by
  simp [Matrix.mul_apply, hN, Matrix.one_apply]

theorem mul_apply_row3 {M N : Matrix (Fin 4) (Fin 4) K}
    (hM : ∀ k, M 3 k = (1 : Matrix (Fin 4) (Fin 4) K) 3 k) (j : Fin 4) :
    (M * N) 3 j = N 3 j := by
  simp [Matrix.mul_apply, hM, Matrix.one_apply]

theorem inv_col3 {M : Matrix (Fin 4) (Fin 4) K}
    (hM : ∀ k, M k 3 = (1 : Matrix (Fin 4) (Fin 4) K) k 3) (hu : IsUnit M.det) (i : Fin 4) :
    M⁻¹ i 3 = (1 : Matrix (Fin 4) (Fin 4) K) i 3 := by
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul M hu) i) 3
  rwa [mul_apply_col3 hM] at h

theorem inv_row3 {M : Matrix (Fin 4) (Fin 4) K}
    (hM : ∀ k, M 3 k = (1 : Matrix (Fin 4) (Fin 4) K) 3 k) (hu : IsUnit M.det) (j : Fin 4) :
    M⁻¹ 3 j = (1 : Matrix (Fin 4) (Fin 4) K) 3 j := by
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv M hu) 3) j
  rwa [mul_apply_row3 hM] at h

theorem V3_eq (A B C : Matrix (Fin 2) (Fin 2) K) :
    V3 A B C =
      !![A 0 0, A 0 1 * B 1 0, A 0 1 * B 1 1 * C 1 0, A 0 1 * B 1 1 * C 1 1;
        0, B 0 0, B 0 1 * C 1 0, B 0 1 * C 1 1;
        0, 0, C 0 0, C 0 1;
        A 1 0, A 1 1 * B 1 0, A 1 1 * B 1 1 * C 1 0, A 1 1 * B 1 1 * C 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [V3, planeFactor, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem W3_mul_diagonal (A B C : Matrix (Fin 2) (Fin 2) K) (a b c : K) :
    W3 A B C * diagonal ![a, b, c, 1] = W3 A (B * dg a 1) (C * dg b c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [W3, planeFactor, Matrix.mul_apply, Fin.sum_univ_succ, dg] <;> ring

theorem diagonal_mul_V3 (A B C : Matrix (Fin 2) (Fin 2) K) (a b c : K) :
    diagonal ![a, b, c, 1] * V3 A B C = V3 (dg a 1 * A) (dg b 1 * B) (dg c 1 * C) := by
  rw [V3_eq, V3_eq]
  ext i j
  rw [Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j
  all_goals (try simp) <;> (try ring)

/-- The face `012` part of the six-factor product is the three-factor product of
`ThreeFactor.lean` on the first three coordinates. -/
theorem submatrix_W3 (A B C : Matrix (Fin 2) (Fin 2) K) :
    (W3 A B C).submatrix Fin.castSucc Fin.castSucc = prod3 (A, B, C) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [W3, prod3, planeFactor, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    ring

/-! ### The shared-coordinate product `P₀₃ P₁₃ P₂₃` -/

/-- The two-dimensional gauge of the three factors through coordinate `3`:
`A ↦ A diag(1, σ₁)`, `B ↦ diag(1, 1/σ₁) B diag(1, σ₂)`, `C ↦ diag(1, 1/σ₂) C`. -/
def gaugeV (σ : Kˣ × Kˣ) (T : Blocks3 K) : Blocks3 K :=
  (T.1 * dg 1 (σ.1 : K), dg 1 ((σ.1⁻¹ : Kˣ) : K) * T.2.1 * dg 1 (σ.2 : K),
    dg 1 ((σ.2⁻¹ : Kˣ) : K) * T.2.2)

theorem planeFactor03_mul (M N : Matrix (Fin 2) (Fin 2) K) :
    planeFactor 0 3 (M * N) = planeFactor 0 3 M * planeFactor 0 3 N :=
  (embedding (K := K) 3).map_mul M N

theorem planeFactor23_mul (M N : Matrix (Fin 2) (Fin 2) K) :
    planeFactor 2 3 (M * N) = planeFactor 2 3 M * planeFactor 2 3 N :=
  (embedding (K := K) 5).map_mul M N

private theorem pf03_mul_pf13 (X B : Matrix (Fin 2) (Fin 2) K) :
    planeFactor 0 3 X * planeFactor 1 3 B =
      !![X 0 0, X 0 1 * B 1 0, 0, X 0 1 * B 1 1; 0, B 0 0, 0, B 0 1; 0, 0, 1, 0;
        X 1 0, X 1 1 * B 1 0, 0, X 1 1 * B 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeFactor, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem pf13_mul_pf23 (B Z : Matrix (Fin 2) (Fin 2) K) :
    planeFactor 1 3 B * planeFactor 2 3 Z =
      !![1, 0, 0, 0; 0, B 0 0, B 0 1 * Z 1 0, B 0 1 * Z 1 1; 0, 0, Z 0 0, Z 0 1;
        0, B 1 0, B 1 1 * Z 1 0, B 1 1 * Z 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeFactor, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Uniqueness for the three factors through one coordinate: equal products of invertible
blocks differ by the two-dimensional gauge `gaugeV`. No open condition is needed. -/
theorem exists_gaugeV_of_V3_eq {A B C A' B' C' : Matrix (Fin 2) (Fin 2) K}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (hA' : A'.det ≠ 0) (hB' : B'.det ≠ 0) (hC' : C'.det ≠ 0)
    (h : V3 A' B' C' = V3 A B C) : ∃ σ : Kˣ × Kˣ, (A', B', C') = gaugeV σ (A, B, C) := by
  set X := A'⁻¹ * A with hXdef
  set Z := C' * C⁻¹ with hZdef
  have hX : A' * X = A :=
    Matrix.mul_nonsing_inv_cancel_left (A := A') A (isUnit_iff_ne_zero.mpr hA')
  have hZ : Z * C = C' :=
    Matrix.nonsing_inv_mul_cancel_right (A := C) C' (isUnit_iff_ne_zero.mpr hC)
  have hXdet : X.det ≠ 0 := by
    rw [hXdef, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero (inv_ne_zero hA') hA
  have hZdet : Z.det ≠ 0 := by
    rw [hZdef, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero hC' (inv_ne_zero hC)
  have hu : IsUnit (planeFactor 0 3 A') := isUnit_planeFactor 3 hA'
  have hv : IsUnit (planeFactor 2 3 C) := isUnit_planeFactor 5 hC
  have key : planeFactor 0 3 X * planeFactor 1 3 B = planeFactor 1 3 B' * planeFactor 2 3 Z := by
    apply hv.mul_right_cancel
    apply hu.mul_left_cancel
    have h' := h
    rw [V3, V3, ← hX, ← hZ, planeFactor03_mul, planeFactor23_mul] at h'
    simpa only [mul_assoc] using h'.symm
  rw [pf03_mul_pf13, pf13_mul_pf23] at key
  have e00 : X 0 0 = 1 := by simpa using congrFun (congrFun key 0) 0
  have e01 : X 0 1 * B 1 0 = 0 := by simpa using congrFun (congrFun key 0) 1
  have e03 : X 0 1 * B 1 1 = 0 := by simpa using congrFun (congrFun key 0) 3
  have e11 : B 0 0 = B' 0 0 := by simpa using congrFun (congrFun key 1) 1
  have e12 : (0 : K) = B' 0 1 * Z 1 0 := by simpa using congrFun (congrFun key 1) 2
  have e13 : B 0 1 = B' 0 1 * Z 1 1 := by simpa using congrFun (congrFun key 1) 3
  have e22 : (1 : K) = Z 0 0 := by simpa using congrFun (congrFun key 2) 2
  have e23 : (0 : K) = Z 0 1 := by simpa using congrFun (congrFun key 2) 3
  have e30 : X 1 0 = 0 := by simpa using congrFun (congrFun key 3) 0
  have e31 : X 1 1 * B 1 0 = B' 1 0 := by simpa using congrFun (congrFun key 3) 1
  have e32 : (0 : K) = B' 1 1 * Z 1 0 := by simpa using congrFun (congrFun key 3) 2
  have e33 : X 1 1 * B 1 1 = B' 1 1 * Z 1 1 := by simpa using congrFun (congrFun key 3) 3
  rw [Matrix.det_fin_two] at hB hB'
  have x01 : X 0 1 = 0 := by
    have : X 0 1 * (B 0 0 * B 1 1 - B 0 1 * B 1 0) = 0 := by
      linear_combination B 0 0 * e03 - B 0 1 * e01
    exact (mul_eq_zero.mp this).resolve_right hB
  have z10 : Z 1 0 = 0 := by
    have : Z 1 0 * (B' 0 0 * B' 1 1 - B' 0 1 * B' 1 0) = 0 := by
      linear_combination -(B' 0 0) * e32 + B' 1 0 * e12
    exact (mul_eq_zero.mp this).resolve_right hB'
  have x11 : X 1 1 ≠ 0 := by
    rw [Matrix.det_fin_two, e00, x01, e30] at hXdet
    simpa using hXdet
  have z11 : Z 1 1 ≠ 0 := by
    rw [Matrix.det_fin_two, ← e22, ← e23, z10] at hZdet
    simpa using hZdet
  refine ⟨(Units.mk0 (X 1 1)⁻¹ (inv_ne_zero x11), Units.mk0 (Z 1 1)⁻¹ (inv_ne_zero z11)), ?_⟩
  simp only [gaugeV, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    rw [← hX]
    fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, e00, e30, dg]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, x01, x11, dg]
  · ext i j
    rw [mul_dg_apply, dg_mul_apply]
    fin_cases i <;> fin_cases j
    · simp [e11]
    · simp only [Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]
      simp
      field_simp
      linear_combination -e13
    · simp [e31]
    · simp only [Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]
      simp
      field_simp
      linear_combination -e33
  · ext i j
    rw [← hZ]
    fin_cases i
    · simp [Matrix.mul_apply, Fin.sum_univ_two, ← e22, ← e23, dg]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, z10, dg]

/-! ### The eight-dimensional gauge torus -/

/-- The gauge torus of six-factor products: `p r` is the scalar on coordinate `r` after the
first factor through `r`, and `q r` after the second. Its dimension is `8 = 24 - 16`. -/
abbrev Gauge6 (K : Type*) [Field K] := (Fin 4 → Kˣ) × (Fin 4 → Kˣ)

/-- The action of `Gauge6 K` on six blocks. -/
def act6 (g : Gauge6 K) (s : Blocks K) : Blocks K :=
  ![s 0 * dg (g.1 0 : K) (g.1 1 : K),
    dg (((g.1 0)⁻¹ : Kˣ) : K) 1 * s 1 * dg (g.2 0 : K) (g.1 2 : K),
    dg (((g.1 1)⁻¹ : Kˣ) : K) (((g.1 2)⁻¹ : Kˣ) : K) * s 2 * dg (g.2 1 : K) (g.2 2 : K),
    dg (((g.2 0)⁻¹ : Kˣ) : K) 1 * s 3 * dg 1 (g.1 3 : K),
    dg (((g.2 1)⁻¹ : Kˣ) : K) (((g.1 3)⁻¹ : Kˣ) : K) * s 4 * dg 1 (g.2 3 : K),
    dg (((g.2 2)⁻¹ : Kˣ) : K) (((g.2 3)⁻¹ : Kˣ) : K) * s 5]

/-- Conjugating a block by diagonal scalars on its plane is conjugation of the plane factor by
diagonal `4 × 4` matrices, provided the two diagonals are inverse off the plane. -/
theorem planeFactor_conj (p q : Fin 4) (hpq : p ≠ q) (u v : Fin 4 → K)
    (huv : ∀ r, r ≠ p → r ≠ q → u r * v r = 1) (M : Matrix (Fin 2) (Fin 2) K) :
    planeFactor p q (dg (u p) (u q) * M * dg (v p) (v q)) =
      diagonal u * planeFactor p q M * diagonal v := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [planeFactor]
  by_cases hi : i = p
  · subst hi
    by_cases hj : j = i
    · subst hj
      simp
    · by_cases hj' : j = q
      · subst hj'
        simp [hj]
      · simp [hj, hj']
  · by_cases hi' : i = q
    · subst hi'
      by_cases hj : j = p
      · subst hj
        simp [hi]
      · by_cases hj' : j = i
        · subst hj'
          simp [hi]
        · simp [hi, hj, hj']
    · by_cases hij : i = j
      · subst hij
        simp [hi, hi', huv i hi hi']
      · simp [hi, hi', hij]

private theorem cancel_diag {D E : Fin 4 → K} (h : ∀ r, D r * E r = 1)
    (Y : Matrix (Fin 4) (Fin 4) K) : diagonal D * (diagonal E * Y) = Y := by
  rw [← mul_assoc, Matrix.diagonal_mul_diagonal]
  have : (fun r ↦ D r * E r) = fun _ ↦ (1 : K) := funext h
  rw [this, Matrix.diagonal_one, one_mul]

/-- The gauge preserves the six-factor product. Proof: each gauged factor is the plane factor
conjugated by consecutive diagonal matrices `Dₖ₋₁⁻¹, Dₖ`, and the product telescopes. -/
theorem prod6_act6 (g : Gauge6 K) (s : Blocks K) : prod6 (act6 g s) = prod6 s := by
  obtain ⟨p, q⟩ := g
  have hp : ∀ r, (p r : K) * ((p r)⁻¹ : Kˣ) = 1 := fun r ↦ by simp
  have hq : ∀ r, (q r : K) * ((q r)⁻¹ : Kˣ) = 1 := fun r ↦ by simp
  have hp' : ∀ r, (((p r)⁻¹ : Kˣ) : K) * (p r : K) = 1 := fun r ↦ by simp
  have hq' : ∀ r, (((q r)⁻¹ : Kˣ) : K) * (q r : K) = 1 := fun r ↦ by simp
  let D1 : Fin 4 → K := ![p 0, p 1, 1, 1]
  let E1 : Fin 4 → K := ![((p 0)⁻¹ : Kˣ), ((p 1)⁻¹ : Kˣ), 1, 1]
  let D2 : Fin 4 → K := ![q 0, p 1, p 2, 1]
  let E2 : Fin 4 → K := ![((q 0)⁻¹ : Kˣ), ((p 1)⁻¹ : Kˣ), ((p 2)⁻¹ : Kˣ), 1]
  let D3 : Fin 4 → K := ![q 0, q 1, q 2, 1]
  let E3 : Fin 4 → K := ![((q 0)⁻¹ : Kˣ), ((q 1)⁻¹ : Kˣ), ((q 2)⁻¹ : Kˣ), 1]
  let D4 : Fin 4 → K := ![1, q 1, q 2, p 3]
  let E4 : Fin 4 → K := ![1, ((q 1)⁻¹ : Kˣ), ((q 2)⁻¹ : Kˣ), ((p 3)⁻¹ : Kˣ)]
  let D5 : Fin 4 → K := ![1, 1, q 2, q 3]
  let E5 : Fin 4 → K := ![1, 1, ((q 2)⁻¹ : Kˣ), ((q 3)⁻¹ : Kˣ)]
  have c1 : ∀ r, D1 r * E1 r = 1 := by intro r; fin_cases r <;> simp [D1, E1]
  have c2 : ∀ r, D2 r * E2 r = 1 := by intro r; fin_cases r <;> simp [D2, E2]
  have c3 : ∀ r, D3 r * E3 r = 1 := by intro r; fin_cases r <;> simp [D3, E3]
  have c4 : ∀ r, D4 r * E4 r = 1 := by intro r; fin_cases r <;> simp [D4, E4]
  have c5 : ∀ r, D5 r * E5 r = 1 := by intro r; fin_cases r <;> simp [D5, E5]
  have f0 : planeFactor 0 1 (act6 (p, q) s 0) = planeFactor 0 1 (s 0) * diagonal D1 := by
    have h := planeFactor_conj 0 1 (by decide) (fun _ ↦ 1) D1
      (by intro r h1 h2; fin_cases r <;> simp_all [D1]) (s 0)
    simp only [dg_one_one, one_mul, Matrix.diagonal_one] at h
    simpa [act6, D1] using h
  have f1 : planeFactor 0 2 (act6 (p, q) s 1) =
      diagonal E1 * planeFactor 0 2 (s 1) * diagonal D2 := by
    have h := planeFactor_conj 0 2 (by decide) E1 D2
      (by intro r h1 h2; fin_cases r <;> simp_all [E1, D2]) (s 1)
    simpa [act6, E1, D2] using h
  have f2 : planeFactor 1 2 (act6 (p, q) s 2) =
      diagonal E2 * planeFactor 1 2 (s 2) * diagonal D3 := by
    have h := planeFactor_conj 1 2 (by decide) E2 D3
      (by intro r h1 h2; fin_cases r <;> simp_all [E2, D3]) (s 2)
    simpa [act6, E2, D3] using h
  have f3 : planeFactor 0 3 (act6 (p, q) s 3) =
      diagonal E3 * planeFactor 0 3 (s 3) * diagonal D4 := by
    have h := planeFactor_conj 0 3 (by decide) E3 D4
      (by intro r h1 h2; fin_cases r <;> simp_all [E3, D4]) (s 3)
    simpa [act6, E3, D4] using h
  have f4 : planeFactor 1 3 (act6 (p, q) s 4) =
      diagonal E4 * planeFactor 1 3 (s 4) * diagonal D5 := by
    have h := planeFactor_conj 1 3 (by decide) E4 D5
      (by intro r h1 h2; fin_cases r <;> simp_all [E4, D5]) (s 4)
    simpa [act6, E4, D5] using h
  have f5 : planeFactor 2 3 (act6 (p, q) s 5) = diagonal E5 * planeFactor 2 3 (s 5) := by
    have h := planeFactor_conj 2 3 (by decide) E5 (fun _ ↦ 1)
      (by intro r h1 h2; fin_cases r <;> simp_all [E5]) (s 5)
    simp only [dg_one_one, mul_one, Matrix.diagonal_one] at h
    simpa [act6, E5] using h
  rw [prod6_def, prod6_def, f0, f1, f2, f3, f4, f5]
  simp only [mul_assoc, cancel_diag c1, cancel_diag c2, cancel_diag c3, cancel_diag c4,
    cancel_diag c5]

/-! ### Free action -/

private theorem cancel_right_dg {M : Matrix (Fin 2) (Fin 2) K} {a b c d : K}
    (hM : M.det ≠ 0) (h : M * dg a b = M * dg c d) : a = c ∧ b = d := by
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hM)
  have e := hu.mul_left_cancel h
  exact ⟨by simpa [dg] using congrFun (congrFun e 0) 0, by simpa [dg] using congrFun (congrFun e 1) 1⟩

private theorem cancel_left_dg {M : Matrix (Fin 2) (Fin 2) K} {a b c d : K}
    (hM : M.det ≠ 0) (h : dg a b * M = dg c d * M) : a = c ∧ b = d := by
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hM)
  have e := hu.mul_right_cancel h
  exact ⟨by simpa [dg] using congrFun (congrFun e 0) 0, by simpa [dg] using congrFun (congrFun e 1) 1⟩

private theorem cancel_sandwich {M : Matrix (Fin 2) (Fin 2) K} {a b c d e f : K}
    (hM : M.det ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (h : dg a b * M * dg c d = dg a b * M * dg e f) :
    c = e ∧ d = f := by
  rw [mul_assoc, mul_assoc] at h
  have hab : (dg a b).det ≠ 0 := by rw [det_dg]; exact mul_ne_zero ha hb
  have hu : IsUnit (dg a b) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hab)
  exact cancel_right_dg hM (hu.mul_left_cancel h)

private theorem units_eq {a b : Kˣ} (h : (a : K) = b) : a = b := Units.ext h

/-- The gauge acts freely on six-tuples of invertible blocks. -/
theorem act6_injective {s : Blocks K} (hs : ∀ i, (s i).det ≠ 0) {g g' : Gauge6 K}
    (h : act6 g s = act6 g' s) : g = g' := by
  obtain ⟨p, q⟩ := g
  obtain ⟨p', q'⟩ := g'
  have h0 : s 0 * dg (p 0 : K) (p 1 : K) = s 0 * dg (p' 0 : K) (p' 1 : K) := congrFun h 0
  obtain ⟨a0, a1⟩ := cancel_right_dg (hs 0) h0
  have e0 := units_eq a0
  have e1 := units_eq a1
  have h1 : dg (((p 0)⁻¹ : Kˣ) : K) 1 * s 1 * dg (q 0 : K) (p 2 : K) =
      dg (((p' 0)⁻¹ : Kˣ) : K) 1 * s 1 * dg (q' 0 : K) (p' 2 : K) := congrFun h 1
  rw [← e0] at h1
  obtain ⟨b0, b2⟩ := cancel_sandwich (hs 1) (Units.ne_zero _) one_ne_zero h1
  have f0 := units_eq b0
  have e2 := units_eq b2
  have h2 : dg (((p 1)⁻¹ : Kˣ) : K) (((p 2)⁻¹ : Kˣ) : K) * s 2 * dg (q 1 : K) (q 2 : K) =
      dg (((p' 1)⁻¹ : Kˣ) : K) (((p' 2)⁻¹ : Kˣ) : K) * s 2 * dg (q' 1 : K) (q' 2 : K) :=
    congrFun h 2
  rw [← e1, ← e2] at h2
  obtain ⟨c1, c2⟩ := cancel_sandwich (hs 2) (Units.ne_zero _) (Units.ne_zero _) h2
  have f1 := units_eq c1
  have f2 := units_eq c2
  have h3 : dg (((q 0)⁻¹ : Kˣ) : K) 1 * s 3 * dg 1 (p 3 : K) =
      dg (((q' 0)⁻¹ : Kˣ) : K) 1 * s 3 * dg 1 (p' 3 : K) := congrFun h 3
  rw [← f0] at h3
  obtain ⟨-, d3⟩ := cancel_sandwich (hs 3) (Units.ne_zero _) one_ne_zero h3
  have e3 := units_eq d3
  have h4 : dg (((q 1)⁻¹ : Kˣ) : K) (((p 3)⁻¹ : Kˣ) : K) * s 4 * dg 1 (q 3 : K) =
      dg (((q' 1)⁻¹ : Kˣ) : K) (((p' 3)⁻¹ : Kˣ) : K) * s 4 * dg 1 (q' 3 : K) := congrFun h 4
  rw [← f1, ← e3] at h4
  obtain ⟨-, d4⟩ := cancel_sandwich (hs 4) (Units.ne_zero _) (Units.ne_zero _) h4
  have f3 := units_eq d4
  have hp : p = p' := by
    funext r
    fin_cases r
    exacts [e0, e1, e2, e3]
  have hq : q = q' := by
    funext r
    fin_cases r
    exacts [f0, f1, f2, f3]
  rw [hp, hq]

/-! ### Six-factor fibres -/

/-- The open set on which the six-factor product determines the blocks up to `Gauge6`: all six
blocks invertible, and the blocks on the planes `02`, `03`, `13` with nonzero diagonal entries.
The gauge multiplies each diagonal entry by a unit, so the set is gauge invariant (not stated as a
separate lemma). -/
structure Omega6 (s : Blocks K) : Prop where
  det_ne : ∀ i, (s i).det ≠ 0
  d1₀ : s 1 0 0 ≠ 0
  d1₁ : s 1 1 1 ≠ 0
  d3₀ : s 3 0 0 ≠ 0
  d3₁ : s 3 1 1 ≠ 0
  d4₀ : s 4 0 0 ≠ 0
  d4₁ : s 4 1 1 ≠ 0

/-- On `Omega6`, every six-tuple of invertible blocks with the same canonical product lies in
the `Gauge6` orbit (Kashaev–Korepanov–Sergeev's six-factor uniqueness, made explicit). -/
theorem exists_act6_of_prod6_eq {s s' : Blocks K} (hs : Omega6 s)
    (hs' : ∀ i, (s' i).det ≠ 0) (h : prod6 s' = prod6 s) : ∃ g : Gauge6 K, s' = act6 g s := by
  have hd := hs.det_ne
  rw [prod6_eq, prod6_eq] at h
  have hW'u : IsUnit (W3 (s' 0) (s' 1) (s' 2)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_W3 (hs' 0) (hs' 1) (hs' 2))
  have hWu : IsUnit (W3 (s 0) (s 1) (s 2)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_W3 (hd 0) (hd 1) (hd 2))
  set G := (W3 (s' 0) (s' 1) (s' 2))⁻¹ * W3 (s 0) (s 1) (s 2) with hGdef
  have hWG : W3 (s' 0) (s' 1) (s' 2) * G = W3 (s 0) (s 1) (s 2) :=
    Matrix.mul_nonsing_inv_cancel_left (A := W3 (s' 0) (s' 1) (s' 2)) _ hW'u
  have hVG : V3 (s' 3) (s' 4) (s' 5) = G * V3 (s 3) (s 4) (s 5) := by
    rw [hGdef, mul_assoc, ← h, ← mul_assoc, Matrix.nonsing_inv_mul _ hW'u, one_mul]
  have gc : ∀ i, G i 3 = (1 : Matrix (Fin 4) (Fin 4) K) i 3 := fun i ↦ by
    rw [hGdef, mul_apply_col3 (W3_col3 _ _ _)]
    exact inv_col3 (W3_col3 _ _ _) hW'u i
  have gr : ∀ j, G 3 j = (1 : Matrix (Fin 4) (Fin 4) K) 3 j := fun j ↦ by
    rw [hGdef, mul_apply_row3 (inv_row3 (W3_row3 _ _ _) hW'u)]
    exact W3_row3 _ _ _ j
  have E : ∀ i j, V3 (s' 3) (s' 4) (s' 5) i j = ∑ k, G i k * V3 (s 3) (s 4) (s 5) k j :=
    fun i j ↦ by rw [hVG, Matrix.mul_apply]
  have e10 : (0 : K) = G 1 0 * s 3 0 0 := by simpa [V3_eq, Fin.sum_univ_four, gc, gr] using E 1 0
  have e20 : (0 : K) = G 2 0 * s 3 0 0 := by simpa [V3_eq, Fin.sum_univ_four, gc, gr] using E 2 0
  have e21 : (0 : K) = G 2 0 * (s 3 0 1 * s 4 1 0) + G 2 1 * s 4 0 0 := by
    simpa [V3_eq, Fin.sum_univ_four, gc, gr] using E 2 1
  have r31 : s' 3 1 1 * s' 4 1 0 = s 3 1 1 * s 4 1 0 := by
    simpa [V3_eq, Fin.sum_univ_four, gc, gr] using E 3 1
  have r32 : s' 3 1 1 * s' 4 1 1 * s' 5 1 0 = s 3 1 1 * s 4 1 1 * s 5 1 0 := by
    simpa [V3_eq, Fin.sum_univ_four, gc, gr] using E 3 2
  have r33 : s' 3 1 1 * s' 4 1 1 * s' 5 1 1 = s 3 1 1 * s 4 1 1 * s 5 1 1 := by
    simpa [V3_eq, Fin.sum_univ_four, gc, gr] using E 3 3
  have e12 : s' 4 0 1 * s' 5 1 0 = G 1 0 * (s 3 0 1 * s 4 1 1 * s 5 1 0) +
      G 1 1 * (s 4 0 1 * s 5 1 0) + G 1 2 * s 5 0 0 := by
    simpa [V3_eq, Fin.sum_univ_four, gc, gr] using E 1 2
  have e13 : s' 4 0 1 * s' 5 1 1 = G 1 0 * (s 3 0 1 * s 4 1 1 * s 5 1 1) +
      G 1 1 * (s 4 0 1 * s 5 1 1) + G 1 2 * s 5 0 1 := by
    simpa [V3_eq, Fin.sum_univ_four, gc, gr] using E 1 3
  have e01 : s' 3 0 1 * s' 4 1 0 = G 0 0 * (s 3 0 1 * s 4 1 0) + G 0 1 * s 4 0 0 := by
    simpa [V3_eq, Fin.sum_univ_four, gc, gr] using E 0 1
  have e02 : s' 3 0 1 * s' 4 1 1 * s' 5 1 0 = G 0 0 * (s 3 0 1 * s 4 1 1 * s 5 1 0) +
      G 0 1 * (s 4 0 1 * s 5 1 0) + G 0 2 * s 5 0 0 := by
    simpa [V3_eq, Fin.sum_univ_four, gc, gr] using E 0 2
  have e03 : s' 3 0 1 * s' 4 1 1 * s' 5 1 1 = G 0 0 * (s 3 0 1 * s 4 1 1 * s 5 1 1) +
      G 0 1 * (s 4 0 1 * s 5 1 1) + G 0 2 * s 5 0 1 := by
    simpa [V3_eq, Fin.sum_univ_four, gc, gr] using E 0 3
  -- the lower triangle of `G`
  have g10 : G 1 0 = 0 := (mul_eq_zero.mp e10.symm).resolve_right hs.d3₀
  have g20 : G 2 0 = 0 := (mul_eq_zero.mp e20.symm).resolve_right hs.d3₀
  have g21 : G 2 1 = 0 := by
    rw [g20, zero_mul, zero_add] at e21
    exact (mul_eq_zero.mp e21.symm).resolve_right hs.d4₀
  have hdet4 : s 4 0 0 * s 4 1 1 - s 4 0 1 * s 4 1 0 ≠ 0 := by
    rw [← Matrix.det_fin_two]; exact hd 4
  have hdet5 : s 5 0 0 * s 5 1 1 - s 5 0 1 * s 5 1 0 ≠ 0 := by
    rw [← Matrix.det_fin_two]; exact hd 5
  have hx : s 3 1 1 * s 4 1 1 ≠ 0 := mul_ne_zero hs.d3₁ hs.d4₁
  -- the entry `(1, 2)`
  have g12 : G 1 2 = 0 := by
    have key : s 3 1 1 * s 4 1 1 * (G 1 2 * (s 5 0 0 * s 5 1 1 - s 5 0 1 * s 5 1 0)) = 0 := by
      linear_combination (-(s 3 1 1 * s 4 1 1 * s 5 1 1)) * e12 +
        (s 3 1 1 * s 4 1 1 * s 5 1 0) * e13 - (s' 4 0 1 * s' 5 1 0) * r33 +
        (s' 4 0 1 * s' 5 1 1) * r32
    exact (mul_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hx)).resolve_right hdet5
  -- the entries `(0, 1)` and `(0, 2)`
  have hx' : s' 3 1 1 ≠ 0 := by
    intro h0
    have a0 : s 3 1 1 * s 4 1 1 * s 5 1 0 = 0 := by rw [← r32, h0]; ring
    have a1 : s 3 1 1 * s 4 1 1 * s 5 1 1 = 0 := by rw [← r33, h0]; ring
    have z0 := (mul_eq_zero.mp a0).resolve_left hx
    have z1 := (mul_eq_zero.mp a1).resolve_left hx
    apply hdet5
    rw [z0, z1]
    ring
  have f1 : (s' 3 1 1 * G 0 0 * s 3 0 1 - s' 3 0 1 * s 3 1 1) * s 4 1 0 +
      (s' 3 1 1 * G 0 1) * s 4 0 0 = 0 := by
    linear_combination (-(s' 3 1 1)) * e01 + s' 3 0 1 * r31
  have f2 : (s' 3 1 1 * G 0 0 * s 3 0 1 - s' 3 0 1 * s 3 1 1) * (s 4 1 1 * s 5 1 0) +
      (s' 3 1 1 * G 0 1) * (s 4 0 1 * s 5 1 0) + (s' 3 1 1 * G 0 2) * s 5 0 0 = 0 := by
    linear_combination (-(s' 3 1 1)) * e02 + s' 3 0 1 * r32
  have f3 : (s' 3 1 1 * G 0 0 * s 3 0 1 - s' 3 0 1 * s 3 1 1) * (s 4 1 1 * s 5 1 1) +
      (s' 3 1 1 * G 0 1) * (s 4 0 1 * s 5 1 1) + (s' 3 1 1 * G 0 2) * s 5 0 1 = 0 := by
    linear_combination (-(s' 3 1 1)) * e03 + s' 3 0 1 * r33
  have hc : s' 3 1 1 * G 0 2 = 0 := by
    have : (s' 3 1 1 * G 0 2) * (s 5 0 0 * s 5 1 1 - s 5 0 1 * s 5 1 0) = 0 := by
      linear_combination s 5 1 1 * f2 - s 5 1 0 * f3
    exact (mul_eq_zero.mp this).resolve_right hdet5
  have hm : (s' 3 1 1 * G 0 0 * s 3 0 1 - s' 3 0 1 * s 3 1 1) * s 4 1 1 +
      (s' 3 1 1 * G 0 1) * s 4 0 1 = 0 := by
    have : ((s' 3 1 1 * G 0 0 * s 3 0 1 - s' 3 0 1 * s 3 1 1) * s 4 1 1 +
        (s' 3 1 1 * G 0 1) * s 4 0 1) * (s 5 0 0 * s 5 1 1 - s 5 0 1 * s 5 1 0) = 0 := by
      linear_combination s 5 0 0 * f3 - s 5 0 1 * f2
    exact (mul_eq_zero.mp this).resolve_right hdet5
  have hb : s' 3 1 1 * G 0 1 = 0 := by
    have : (s' 3 1 1 * G 0 1) * (s 4 0 0 * s 4 1 1 - s 4 0 1 * s 4 1 0) = 0 := by
      linear_combination s 4 1 1 * f1 - s 4 1 0 * hm
    exact (mul_eq_zero.mp this).resolve_right hdet4
  have g01 : G 0 1 = 0 := (mul_eq_zero.mp hb).resolve_left hx'
  have g02 : G 0 2 = 0 := (mul_eq_zero.mp hc).resolve_left hx'
  -- `G` is diagonal
  have hGd : G = diagonal ![G 0 0, G 1 1, G 2 2, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gc, gr, g01, g02, g10, g12, g20, g21]
  have hGdet : G.det ≠ 0 := by
    rw [hGdef, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero (inv_ne_zero (isUnit_iff_ne_zero.mp hW'u)) (isUnit_iff_ne_zero.mp hWu)
  have hprod : G 0 0 * G 1 1 * G 2 2 ≠ 0 := by
    have h' := hGdet
    rw [hGd, Matrix.det_diagonal, Fin.prod_univ_four] at h'
    simpa using h'
  have u0 : G 0 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hprod)
  have u1 : G 1 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hprod)
  have u2 : G 2 2 ≠ 0 := right_ne_zero_of_mul hprod
  -- the face `012`: three-factor uniqueness
  have hW : W3 (s 0) (s 1) (s 2) =
      W3 (s' 0) (s' 1 * dg (G 0 0) 1) (s' 2 * dg (G 1 1) (G 2 2)) := by
    rw [← W3_mul_diagonal, ← hGd, hWG]
  have h3 : prod3 (s' 0, s' 1 * dg (G 0 0) 1, s' 2 * dg (G 1 1) (G 2 2)) =
      prod3 (s 0, s 1, s 2) := by
    rw [← submatrix_W3, ← submatrix_W3, ← hW]
  have hC' : (s' 2 * dg (G 1 1) (G 2 2)).det ≠ 0 := by
    rw [Matrix.det_mul, det_dg]; exact mul_ne_zero (hs' 2) (mul_ne_zero u1 u2)
  obtain ⟨t, ht⟩ := exists_gauge3_of_prod3_eq (hd 0) (hd 2) (hs' 0) hC' ⟨hs.d1₀, hs.d1₁⟩ h3
  -- the three factors through coordinate `3`
  have hV : V3 (s' 3) (s' 4) (s' 5) =
      V3 (dg (G 0 0) 1 * s 3) (dg (G 1 1) 1 * s 4) (dg (G 2 2) 1 * s 5) := by
    rw [hVG, ← diagonal_mul_V3, ← hGd]
  have hdl : ∀ (a : K) (M : Matrix (Fin 2) (Fin 2) K), a ≠ 0 → M.det ≠ 0 →
      (dg a 1 * M).det ≠ 0 := fun a M ha hM ↦ by
    rw [Matrix.det_mul, det_dg]; exact mul_ne_zero (by simpa using ha) hM
  obtain ⟨σ, hσ⟩ := exists_gaugeV_of_V3_eq (hdl _ _ u0 (hd 3)) (hdl _ _ u1 (hd 4))
    (hdl _ _ u2 (hd 5)) (hs' 3) (hs' 4) (hs' 5) hV
  simp only [gauge3, Prod.mk.injEq] at ht
  simp only [gaugeV, Prod.mk.injEq] at hσ
  obtain ⟨ht0, ht1, ht2⟩ := ht
  obtain ⟨hσ3, hσ4, hσ5⟩ := hσ
  refine ⟨(![t.1, t.2.1, t.2.2, σ.1],
    ![(Units.mk0 _ u0)⁻¹, (Units.mk0 _ u1)⁻¹, (Units.mk0 _ u2)⁻¹, σ.2]), ?_⟩
  have s1 : s' 1 = act6 (![t.1, t.2.1, t.2.2, σ.1],
      ![(Units.mk0 _ u0)⁻¹, (Units.mk0 _ u1)⁻¹, (Units.mk0 _ u2)⁻¹, σ.2]) s 1 := by
    show s' 1 = dg ((t.1⁻¹ : Kˣ) : K) 1 * s 1 *
      dg (((Units.mk0 _ u0)⁻¹ : Kˣ) : K) (t.2.2 : K)
    ext i j
    have e := congrFun (congrFun ht1 i) j
    rw [mul_dg_apply, mul_dg_apply, dg_mul_apply] at e
    rw [mul_dg_apply, dg_mul_apply]
    fin_cases j
    · simp at e ⊢
      exact (eq_mul_inv_iff_mul_eq₀ u0).mpr e
    · simpa using e
  have s2 : s' 2 = act6 (![t.1, t.2.1, t.2.2, σ.1],
      ![(Units.mk0 _ u0)⁻¹, (Units.mk0 _ u1)⁻¹, (Units.mk0 _ u2)⁻¹, σ.2]) s 2 := by
    show s' 2 = dg ((t.2.1⁻¹ : Kˣ) : K) ((t.2.2⁻¹ : Kˣ) : K) * s 2 *
      dg (((Units.mk0 _ u1)⁻¹ : Kˣ) : K) (((Units.mk0 _ u2)⁻¹ : Kˣ) : K)
    ext i j
    have e := congrFun (congrFun ht2 i) j
    rw [mul_dg_apply, dg_mul_apply] at e
    rw [mul_dg_apply, dg_mul_apply]
    fin_cases j
    · simp at e ⊢
      exact (eq_mul_inv_iff_mul_eq₀ u1).mpr e
    · simp at e ⊢
      exact (eq_mul_inv_iff_mul_eq₀ u2).mpr e
  have s0 : s' 0 = act6 (![t.1, t.2.1, t.2.2, σ.1],
      ![(Units.mk0 _ u0)⁻¹, (Units.mk0 _ u1)⁻¹, (Units.mk0 _ u2)⁻¹, σ.2]) s 0 := ht0
  have s3 : s' 3 = act6 (![t.1, t.2.1, t.2.2, σ.1],
      ![(Units.mk0 _ u0)⁻¹, (Units.mk0 _ u1)⁻¹, (Units.mk0 _ u2)⁻¹, σ.2]) s 3 := by
    show s' 3 = dg ((((Units.mk0 _ u0)⁻¹)⁻¹ : Kˣ) : K) 1 * s 3 * dg 1 (σ.1 : K)
    rw [hσ3]
    simp
  have s4 : s' 4 = act6 (![t.1, t.2.1, t.2.2, σ.1],
      ![(Units.mk0 _ u0)⁻¹, (Units.mk0 _ u1)⁻¹, (Units.mk0 _ u2)⁻¹, σ.2]) s 4 := by
    show s' 4 = dg ((((Units.mk0 _ u1)⁻¹)⁻¹ : Kˣ) : K) ((σ.1⁻¹ : Kˣ) : K) * s 4 *
      dg 1 (σ.2 : K)
    rw [hσ4, ← mul_assoc, dg_mul_dg]
    simp
  have s5 : s' 5 = act6 (![t.1, t.2.1, t.2.2, σ.1],
      ![(Units.mk0 _ u0)⁻¹, (Units.mk0 _ u1)⁻¹, (Units.mk0 _ u2)⁻¹, σ.2]) s 5 := by
    show s' 5 = dg ((((Units.mk0 _ u2)⁻¹)⁻¹ : Kˣ) : K) ((σ.2⁻¹ : Kˣ) : K) * s 5
    rw [hσ5, ← mul_assoc, dg_mul_dg]
    simp
  funext k
  fin_cases k
  exacts [s0, s1, s2, s3, s4, s5]

/-- On `Omega6` the gauge element relating two six-tuples with the same product is unique. -/
theorem existsUnique_act6_of_prod6_eq {s s' : Blocks K} (hs : Omega6 s)
    (hs' : ∀ i, (s' i).det ≠ 0) (h : prod6 s' = prod6 s) : ∃! g : Gauge6 K, s' = act6 g s := by
  obtain ⟨g, hg⟩ := exists_act6_of_prod6_eq hs hs' h
  exact ⟨g, hg, fun g' hg' ↦ act6_injective hs.det_ne (hg'.symm.trans hg)⟩

/-- The gauge preserves invertibility of blocks. -/
theorem det_act6_ne_zero {s : Blocks K} (hs : ∀ i, (s i).det ≠ 0) (g : Gauge6 K) (i : Fin 6) :
    (act6 g s i).det ≠ 0 := by
  fin_cases i <;> simp [act6, Matrix.det_mul, det_dg, hs]

/-- Both directions: on `Omega6`, a six-tuple of invertible blocks has the same canonical product
iff it lies in the gauge orbit. -/
theorem prod6_eq_iff_act6 {s s' : Blocks K} (hs : Omega6 s) (hs' : ∀ i, (s' i).det ≠ 0) :
    prod6 s' = prod6 s ↔ ∃ g : Gauge6 K, s' = act6 g s :=
  ⟨exists_act6_of_prod6_eq hs hs', fun ⟨g, hg⟩ ↦ hg ▸ prod6_act6 g s⟩

end IntegrableSystems.Simplex.GaugeClass
