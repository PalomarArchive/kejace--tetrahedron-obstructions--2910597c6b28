module

public import IntegrableSystems.Simplex.SGaugeN4.ShapeAStructure
public import IntegrableSystems.Simplex.ThreeFold.ClassB4Arb
public import IntegrableSystems.Simplex.ThreeFold.ClassB1Arb

/-!
# Complete Inertness of Failing Birational `2 × 2` Bases Inside `ShapeA`

Using the exact block decomposition `shapeA_localEquation4_iff`, this file proves the general
`T_LR`-scaling obstruction and establishes that **every** failing birational `2 × 2` family forces
the `(2, 2)` scalar `e` in `ShapeA` to be **constant** (making the 4th slot strictly **inert**,
`B(r) = B(t)`), over **every infinite field `K`**:

1. **General `T_LR`-scaling obstruction (`shapeA_tlr_scaling_of_localEquation4`,
   `shapeA_crossRatio_conserved`, `shapeA_inert_of_const_e`):**
   every solution of `LocalEquation4` for a `ShapeA` family `L = (B, e)` with `e u ≠ 0, e v ≠ 0`
   satisfies `B r = diag(e u⁻¹, e v⁻¹) * B t * diag(e x, e y)` and `e w * e r = e z * e t`,
   conserving the cross-ratio `ρ = bc / (ad)` identically. When `e` is constant (and nonzero),
   `B r = B t`.
2. **All arbitrary-degree Class `B₄` cones (`classB4_tlr_forces_eq`,
   `shapeA_classB4_forces_const_e`):**
   for **arbitrary** nonzero `F₁, F₂, F₃ ∈ RatFunc K` over any infinite field `K`, any `ShapeA`
   lift of `OnB4` admitting outputs for generic `T ∈ OnB4` forces `e X = e Y` (and `e U = e V`).
3. **All arbitrary-degree Class `B₁` three-folds (`classB1_tlr_forces_eq`,
   `shapeA_classB1_forces_const_e`):**
   for **arbitrary** nonzero `F₀, F₁, F₂, F₃ ∈ RatFunc K` over any infinite field `K`, any `ShapeA`
   lift of `OnB1` admitting outputs for generic `T ∈ OnB1` forces `e U = e X = e Y = e V`.
4. **All 8 birational hyperplane surface polytopes from `thm:polytopes` and their transposes:**
   - `d0` (`d = 0`): `T`, `-T`, `D₂`, `D₃` (`d0_T_tlr_forces_eq`, `d0_negT_tlr_forces_eq`,
     `d0_D2_tlr_forces_eq`, `d0_D3_tlr_forces_eq`);
   - `b0` (`b = 0`): `B₁` (covering `bQ`, Borel counterexample, and `X_g`), `B₂`, `B₃`, `B₄`
     (`b0_B1_tlr_forces_eq`, `b0_B2_tlr_forces_eq`, `b0_B3_tlr_forces_eq`, `b0_B4_tlr_forces_eq`);
   - `c0` (`c = 0`) and `a0` (`a = 0`) transpose and `J`-conjugation mirrors
     (`tlrScale_transpose`, `tlrScale_conjJ`);
   - Unified birational-base inertness bridge (`shapeA_birational_base_forces_const_e`).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.OP6HigherN.ShapeABaseInertness

open Matrix MvPolynomial
open IntegrableSystems.Simplex
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge (LocalEquation)
open IntegrableSystems.Simplex.GaugeFourSimplex (LocalEquation4)
open IntegrableSystems.Simplex.SGaugeN4.Obstruction (IsShapeA topLeft)
open IntegrableSystems.Simplex.SGaugeN4.ShapeAStructure (shapeA_localEquation4_iff)
open IntegrableSystems.Simplex.ThreeFold (crossRatio)
open IntegrableSystems.Simplex.ThreeFold.ClassB4Arb (OnB4 evalB4 B4Domain localMapB4
  local_classB4_iff)
open IntegrableSystems.Simplex.ThreeFold.ClassB1Arb (OnB1 evalB1 B1Domain localMapB1
  local_classB1_iff)

/-! ### Part 1: General `T_LR`-scaling obstruction and polynomial helpers -/

section TLRScaling

variable {K X : Type*} [Field K]

/-- Two-sided diagonal torus action `diag(eu⁻¹, ev⁻¹) * M * diag(ex, ey)` appearing on slot 4 of
every `ShapeA` local tetrahedron equation. -/
def tlrScale (ex ey eu ev : K) (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![(ex / eu) * M 0 0, (ey / eu) * M 0 1;
     (ex / ev) * M 1 0, (ey / ev) * M 1 1]

theorem tlrScale_eq_mul (ex ey eu ev : K) (M : Matrix (Fin 2) (Fin 2) K) :
    tlrScale ex ey eu ev M =
      !![eu⁻¹, 0; 0, ev⁻¹] * M * !![ex, 0; 0, ey] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [tlrScale, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      div_eq_mul_inv]; ring)

theorem tlrScale_transpose (ex ey eu ev : K) (M : Matrix (Fin 2) (Fin 2) K) :
    (tlrScale ex ey eu ev M)ᵀ = tlrScale eu⁻¹ ev⁻¹ ex⁻¹ ey⁻¹ Mᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tlrScale, div_eq_mul_inv, mul_comm]

/-- `2 × 2` anti-diagonal reversal `J M J = [[d, c], [b, a]]`. -/
def conjJ2 (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![M 1 1, M 1 0; M 0 1, M 0 0]

theorem tlrScale_conjJ2 (ex ey eu ev : K) (M : Matrix (Fin 2) (Fin 2) K) :
    conjJ2 (tlrScale ex ey eu ev M) = tlrScale ey ex ev eu (conjJ2 M) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tlrScale, conjJ2]

theorem tlrScale_det (ex ey eu ev : K) (M : Matrix (Fin 2) (Fin 2) K) :
    (tlrScale ex ey eu ev M).det = (ex * ey) / (eu * ev) * M.det := by
  simp only [Matrix.det_fin_two, tlrScale, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

theorem tlrScale_crossRatio {ex ey eu ev : K} (hex : ex ≠ 0) (hey : ey ≠ 0)
    (heu : eu ≠ 0) (hev : ev ≠ 0) {M : Matrix (Fin 2) (Fin 2) K}
    (ha : M 0 0 ≠ 0) (hd : M 1 1 ≠ 0) :
    crossRatio (tlrScale ex ey eu ev M) = crossRatio M := by
  simp only [crossRatio, tlrScale, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  field_simp [hex, hey, heu, hev, ha, hd]

theorem tlrScale_id {c : K} (hc : c ≠ 0) (M : Matrix (Fin 2) (Fin 2) K) :
    tlrScale c c c c M = M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tlrScale, div_self hc]

/-- **General `T_LR`-scaling theorem for `ShapeA`:**
every solution of `LocalEquation4` for a `ShapeA` family `L` with `L u 2 2 ≠ 0, L v 2 2 ≠ 0`
satisfies `topLeft (L r) = tlrScale (e x) (e y) (e u) (e v) (topLeft (L t))` and
`e w * e r = e z * e t`. -/
theorem shapeA_tlr_scaling_of_localEquation4 (L : X → Matrix (Fin 3) (Fin 3) K)
    (hA : ∀ p, IsShapeA (L p)) {q q' : Quadruple X}
    (h : LocalEquation4 L q q') (heu : L q'.1 2 2 ≠ 0) (hev : L q'.2.1 2 2 ≠ 0) :
    LocalEquation (fun p ↦ topLeft (L p)) (q.1, q.2.1, q.2.2.1) (q'.1, q'.2.1, q'.2.2.1) ∧
    topLeft (L q'.2.2.2) =
      tlrScale (L q.1 2 2) (L q.2.1 2 2) (L q'.1 2 2) (L q'.2.1 2 2) (topLeft (L q.2.2.2)) ∧
    L q'.2.2.1 2 2 * L q'.2.2.2 2 2 = L q.2.2.1 2 2 * L q.2.2.2 2 2 := by
  rw [shapeA_localEquation4_iff _ hA] at h
  obtain ⟨h3, h00, h01, h10, h11, h55⟩ := h
  refine ⟨h3, ?_, h55⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [topLeft, tlrScale, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
      Matrix.empty_val', Matrix.cons_val_fin_one]
  · change L q'.2.2.2 0 0 = L q.1 2 2 / L q'.1 2 2 * L q.2.2.2 0 0
    field_simp [heu]; linear_combination h00
  · change L q'.2.2.2 0 1 = L q.2.1 2 2 / L q'.1 2 2 * L q.2.2.2 0 1
    field_simp [heu]; linear_combination h01
  · change L q'.2.2.2 1 0 = L q.1 2 2 / L q'.2.1 2 2 * L q.2.2.2 1 0
    field_simp [hev]; linear_combination h10
  · change L q'.2.2.2 1 1 = L q.2.1 2 2 / L q'.2.1 2 2 * L q.2.2.2 1 1
    field_simp [hev]; linear_combination h11

/-- If `e` is constant (and nonzero), the 4th block is strictly inert: `topLeft (L r) = topLeft (L t)`. -/
theorem shapeA_inert_of_const_e (L : X → Matrix (Fin 3) (Fin 3) K)
    (hA : ∀ p, IsShapeA (L p)) {c : K} (hc : c ≠ 0) (hconst : ∀ p, L p 2 2 = c)
    {q q' : Quadruple X} (h : LocalEquation4 L q q') :
    topLeft (L q'.2.2.2) = topLeft (L q.2.2.2) := by
  obtain ⟨-, htlr, -⟩ := shapeA_tlr_scaling_of_localEquation4 L hA h
    (by rw [hconst]; exact hc) (by rw [hconst]; exact hc)
  rw [htlr, hconst, hconst, hconst, hconst, tlrScale_id hc]

/-- Build a `ShapeA` `3 × 3` block from a `2 × 2` block `M` and a scalar `e`. -/
def mkShapeA (M : Matrix (Fin 2) (Fin 2) K) (e : K) : Matrix (Fin 3) (Fin 3) K :=
  !![M 0 0, M 0 1, 0; M 1 0, M 1 1, 0; 0, 0, e]

theorem mkShapeA_isShapeA (M : Matrix (Fin 2) (Fin 2) K) (e : K) :
    IsShapeA (mkShapeA M e) := by
  simp [IsShapeA, mkShapeA]

@[simp] theorem topLeft_mkShapeA (M : Matrix (Fin 2) (Fin 2) K) (e : K) :
    topLeft (mkShapeA M e) = M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [topLeft, mkShapeA]

@[simp] theorem mkShapeA_22 (M : Matrix (Fin 2) (Fin 2) K) (e : K) :
    mkShapeA M e 2 2 = e := rfl

end TLRScaling

/-! ### Elementary 2-variable polynomial vanishing helpers over infinite fields -/

section PolyVanishing

variable {K : Type*} [Field K] [Infinite K]

/-- Over an infinite field, if `P : MvPolynomial (Fin 2) K` vanishes whenever a nonzero guard
`D : MvPolynomial (Fin 2) K` is nonzero, then `P = 0`. -/
theorem mvPoly2_eq_zero_of_guard {P D : MvPolynomial (Fin 2) K} (hD : D ≠ 0)
    (h : ∀ u v : K, eval ![u, v] D ≠ 0 → eval ![u, v] P = 0) : P = 0 := by
  have hprod : D * P = 0 := by
    refine MvPolynomial.funext fun x ↦ ?_
    have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
    rw [map_mul, map_zero, hx]
    by_cases hDx : eval ![x 0, x 1] D = 0
    · rw [hDx, zero_mul]
    · rw [h (x 0) (x 1) hDx, mul_zero]
  exact (mul_eq_zero.mp hprod).resolve_left hD

/-- Extracting coefficients from `a * u + b * v = 0` on a nonempty Zariski-open subset of `K²`. -/
theorem linear2_coeffs_zero {a b : K} {D : MvPolynomial (Fin 2) K} (hD : D ≠ 0)
    (h : ∀ u v : K, eval ![u, v] D ≠ 0 → a * u + b * v = 0) : a = 0 ∧ b = 0 := by
  let P : MvPolynomial (Fin 2) K := C a * X 0 + C b * X 1
  have hP0 : P = 0 := mvPoly2_eq_zero_of_guard hD fun u v huv ↦ by
    simpa [P] using h u v huv
  constructor
  · have := congrArg (eval ![(1 : K), 0]) hP0; simpa [P] using this
  · have := congrArg (eval ![(0 : K), 1]) hP0; simpa [P] using this

/-- Extracting coefficients from `a * u + b * v + c * u * v = 0` on a nonempty Zariski-open
subset of `K²`. -/
theorem bilinear2_coeffs_zero {a b c : K} {D : MvPolynomial (Fin 2) K} (hD : D ≠ 0)
    (h : ∀ u v : K, eval ![u, v] D ≠ 0 → a * u + b * v + c * u * v = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  let P : MvPolynomial (Fin 2) K := C a * X 0 + C b * X 1 + C c * X 0 * X 1
  have hP0 : P = 0 := mvPoly2_eq_zero_of_guard hD fun u v huv ↦ by
    simpa [P, mul_assoc] using h u v huv
  have ha : a = 0 := by have := congrArg (eval ![(1 : K), 0]) hP0; simpa [P] using this
  have hb : b = 0 := by have := congrArg (eval ![(0 : K), 1]) hP0; simpa [P] using this
  have hc : c = 0 := by
    have := congrArg (eval ![(1 : K), 1]) hP0; simpa [P, ha, hb] using this
  exact ⟨ha, hb, hc⟩

/-- Extracting coefficients from `a * u * v + b * u ^ 2 = 0` on a nonempty Zariski-open
subset of `K²`. -/
theorem quad2_coeffs_zero {a b : K} {D : MvPolynomial (Fin 2) K} (hD : D ≠ 0)
    (h : ∀ u v : K, eval ![u, v] D ≠ 0 → a * u * v + b * u * u = 0) : a = 0 ∧ b = 0 := by
  let P : MvPolynomial (Fin 2) K := C a * X 0 * X 1 + C b * X 0 * X 0
  have hP0 : P = 0 := mvPoly2_eq_zero_of_guard hD fun u v huv ↦ by
    simpa [P, mul_assoc] using h u v huv
  have hb : b = 0 := by have := congrArg (eval ![(1 : K), 0]) hP0; simpa [P] using this
  have ha : a = 0 := by have := congrArg (eval ![(1 : K), 1]) hP0; simpa [P, hb] using this
  exact ⟨ha, hb⟩

/-- Extracting coefficients from `a + b * u + c * v + d * u * v = 0` on a nonempty Zariski-open
subset of `K²`. -/
theorem affineBilinear2_coeffs_zero {a b c d : K} {D : MvPolynomial (Fin 2) K} (hD : D ≠ 0)
    (h : ∀ u v : K, eval ![u, v] D ≠ 0 → a + b * u + c * v + d * u * v = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  let P : MvPolynomial (Fin 2) K := C a + C b * X 0 + C c * X 1 + C d * X 0 * X 1
  have hP0 : P = 0 := mvPoly2_eq_zero_of_guard hD fun u v huv ↦ by
    simpa [P, mul_assoc] using h u v huv
  have ha : a = 0 := by have := congrArg (eval ![(0 : K), 0]) hP0; simpa [P] using this
  have hb : b = 0 := by have := congrArg (eval ![(1 : K), 0]) hP0; simpa [P, ha] using this
  have hc : c = 0 := by have := congrArg (eval ![(0 : K), 1]) hP0; simpa [P, ha] using this
  have hd : d = 0 := by have := congrArg (eval ![(1 : K), 1]) hP0; simpa [P, ha, hb, hc] using this
  exact ⟨ha, hb, hc, hd⟩

/-- Over an infinite field `K`, given finitely many nonzero rational functions `F : Fin m → RatFunc K`,
there exists `ρ₀ : K` with `ρ₀ ≠ 0`, `ρ₀ ≠ 1`, and for all `i`, `(F i).denom.eval ρ₀ ≠ 0` and
`RatFunc.eval (RingHom.id K) ρ₀ (F i) ≠ 0`. -/
theorem exists_valid_rho {m : ℕ} (F : Fin m → RatFunc K) (hF : ∀ i, F i ≠ 0) :
    ∃ ρ₀ : K, ρ₀ ≠ 0 ∧ ρ₀ ≠ 1 ∧
      (∀ i, (F i).denom.eval ρ₀ ≠ 0) ∧
      (∀ i, RatFunc.eval (RingHom.id K) ρ₀ (F i) ≠ 0) := by
  classical
  have hnum_ne : ∀ i, (F i).num ≠ 0 := fun i ↦ RatFunc.num_ne_zero (hF i)
  have hden_ne : ∀ i, (F i).denom ≠ 0 := fun i ↦ RatFunc.denom_ne_zero (F i)
  let Bad : Finset K :=
    ({0, 1} : Finset K) ∪
      Finset.univ.biUnion fun i ↦ ((F i).num.roots.toFinset ∪ (F i).denom.roots.toFinset)
  obtain ⟨ρ₀, hρ₀⟩ := Infinite.exists_notMem_finset Bad
  have h0 : ρ₀ ≠ 0 := fun h ↦ hρ₀ (by simp [Bad, h])
  have h1 : ρ₀ ≠ 1 := fun h ↦ hρ₀ (by simp [Bad, h])
  have hden : ∀ i, (F i).denom.eval ρ₀ ≠ 0 := fun i h ↦
    hρ₀ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hden_ne i)).mpr h))⟩))
  have hnum : ∀ i, (F i).num.eval ρ₀ ≠ 0 := fun i h ↦
    hρ₀ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hnum_ne i)).mpr h))⟩))
  refine ⟨ρ₀, h0, h1, hden, fun i ↦ ?_⟩
  rw [RatFunc.eval]
  simpa [Polynomial.eval₂_id] using div_ne_zero (hnum i) (hden i)

end PolyVanishing

/-! ### Part 2: Complete Inertness of ALL Arbitrary-Degree Class `B₄` Cones -/

section ClassB4Inertness

variable {K : Type*} [Field K] [Infinite K]

/-- Explicit `OnB4` parametrization at fixed `ρ₀` by free `(b, c)`. -/
def b4Param (f₁ f₂ f₃ ρ₀ b c : K) : Matrix (Fin 2) (Fin 2) K :=
  let a := -(f₂ * b + f₃ * c) / f₁
  !![a, b; c, b * c / (ρ₀ * a)]

/-- **Pure `T_LR` rigidity of arbitrary-degree Class `B₄` cones:**
over any infinite field `K` and any nonzero `F₁, F₂, F₃ ∈ RatFunc K`, if `tlrScale ex ey eu ev`
preserves `OnB4` on a Zariski-open subset of a single cross-ratio slice `ρ₀` (with `ex, ey, eu, ev ≠ 0`),
then **`ex = ey` AND `eu = ev`**! -/
theorem classB4_tlr_forces_eq (F₁ F₂ F₃ : RatFunc K)
    (hF₁ : F₁ ≠ 0) (hF₂ : F₂ ≠ 0) (hF₃ : F₃ ≠ 0)
    {ex ey eu ev : K} (hex : ex ≠ 0) (hey : ey ≠ 0) (heu : eu ≠ 0) (hev : ev ≠ 0)
    (hpres : ∀ T : Matrix (Fin 2) (Fin 2) K,
      OnB4 (RingHom.id K) F₁ F₂ F₃ T →
      OnB4 (RingHom.id K) F₁ F₂ F₃ (tlrScale ex ey eu ev T)) :
    ex = ey ∧ eu = ev := by
  obtain ⟨ρ₀, hρ0, hρ1, hden, heval⟩ :=
    exists_valid_rho ![F₁, F₂, F₃] (fun i ↦ by fin_cases i <;> assumption)
  set f₁ := RatFunc.eval (RingHom.id K) ρ₀ F₁
  set f₂ := RatFunc.eval (RingHom.id K) ρ₀ F₂
  set f₃ := RatFunc.eval (RingHom.id K) ρ₀ F₃
  have hf₁ : f₁ ≠ 0 := heval 0
  have hf₂ : f₂ ≠ 0 := heval 1
  have hf₃ : f₃ ≠ 0 := heval 2
  have hden1 : F₁.denom.eval₂ (RingHom.id K) ρ₀ ≠ 0 := by simpa [Polynomial.eval₂_id] using hden 0
  have hden2 : F₂.denom.eval₂ (RingHom.id K) ρ₀ ≠ 0 := by simpa [Polynomial.eval₂_id] using hden 1
  have hden3 : F₃.denom.eval₂ (RingHom.id K) ρ₀ ≠ 0 := by simpa [Polynomial.eval₂_id] using hden 2
  -- Guard polynomial D(b, c) = b * c * (f₂ * b + f₃ * c) ≠ 0
  let D : MvPolynomial (Fin 2) K := X 0 * X 1 * (C f₂ * X 0 + C f₃ * X 1)
  have hD : D ≠ 0 := by
    intro h0
    have := congrArg (eval ![f₃, f₂]) h0
    simp only [D, map_mul, map_add, eval_X, eval_C, map_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
    -- At (b, c) = (f₃, f₂), f₂ * f₃ + f₃ * f₂ = 2 * f₂ * f₃ might vanish in char 2!
    -- Instead evaluate at (b, c) = (1, 0) for the third factor!
    have hlin : (C f₂ * X 0 + C f₃ * X 1 : MvPolynomial (Fin 2) K) ≠ 0 := by
      intro hl
      have he := congrArg (eval ![(1 : K), 0]) hl
      simp at he
      exact hf₂ he
    exact mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) hlin h0
  have hlin_van : ∀ b c : K, eval ![b, c] D ≠ 0 →
      (f₂ * (ey - ex)) * b + (f₃ * ex * (eu / ev - 1)) * c = 0 := by
    intro b c hbc
    simp only [D, map_mul, map_add, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_ne_zero_iff] at hbc
    obtain ⟨⟨hb, hc⟩, hlin⟩ := hbc
    let a : K := -(f₂ * b + f₃ * c) / f₁
    have ha : a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hlin) hf₁
    let d : K := b * c / (ρ₀ * a)
    have hd : d ≠ 0 := div_ne_zero (mul_ne_zero hb hc) (mul_ne_zero hρ0 ha)
    let T : Matrix (Fin 2) (Fin 2) K := !![a, b; c, d]
    have hcr : crossRatio T = ρ₀ := by
      simp only [crossRatio, T, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
        Matrix.empty_val', Matrix.cons_val_fin_one, d]
      field_simp [hρ0, ha, hb, hc]
    have hdetT : T.det ≠ 0 := by
      simp only [T, Matrix.det_fin_two_of, d]
      have : a * (b * c / (ρ₀ * a)) - b * c = b * c * (1 - ρ₀) / ρ₀ := by
        field_simp [hρ0, ha]
      rw [this]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hb hc) (sub_ne_zero.mpr hρ1.symm)) hρ0
    have hT_on : OnB4 (RingHom.id K) F₁ F₂ F₃ T := by
      refine ⟨hdetT, ha, hd, by rw [hcr]; exact hden1, by rw [hcr]; exact hden2,
        by rw [hcr]; exact hden3, ?_⟩
      simp only [evalB4, hcr, T, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      show f₁ * a + f₂ * b + f₃ * c = 0
      simp only [a]; field_simp [hf₁]; ring
    have hR_on := hpres T hT_on
    have hcrR : crossRatio (tlrScale ex ey eu ev T) = ρ₀ := by
      rw [tlrScale_crossRatio hex hey heu hev ha hd, hcr]
    have hReq := hR_on.2.2.2.2.2.2
    rw [evalB4, evalB4, evalB4, hcrR] at hReq
    simp only [tlrScale, T, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
      Matrix.empty_val', Matrix.cons_val_fin_one] at hReq
    have hTeq : f₁ * a + f₂ * b + f₃ * c = 0 := by simp only [a]; field_simp [hf₁]; ring
    have hReq' : f₁ * (ex / eu * a) + f₂ * (ey / eu * b) + f₃ * (ex / ev * c) = 0 := hReq
    have hscaled : eu * (f₁ * (ex / eu * a) + f₂ * (ey / eu * b) + f₃ * (ex / ev * c)) -
        ex * (f₁ * a + f₂ * b + f₃ * c) = 0 := by
      rw [hReq', hTeq]; ring
    field_simp [heu, hev] at hscaled ⊢
    linear_combination hscaled
  obtain ⟨hc1, hc2⟩ := linear2_coeffs_zero hD hlin_van
  have hxy : ex = ey := (sub_eq_zero.mp ((mul_eq_zero.mp hc1).resolve_left hf₂)).symm
  have huv : eu = ev := by
    have h1 : eu / ev - 1 = 0 := (mul_eq_zero.mp hc2).resolve_left (mul_ne_zero hf₃ hex)
    exact (div_eq_one_iff_eq hev).mp (sub_eq_zero.mp h1)
  exact ⟨hxy, huv⟩

/-- **Inertness of ALL arbitrary-degree Class `B₄` cones inside `ShapeA`:**
over any infinite field `K` and any nonzero `F₁, F₂, F₃ ∈ RatFunc K`, for ANY `ShapeA` extension
`M ↦ mkShapeA M (e M)` of `OnB4`, if `(X, Y, Z) ∈ B4Domain` (with `e X ≠ 0, e Y ≠ 0`) admits an
output `(U, V, W, R)` on `OnB4` (with `e U ≠ 0, e V ≠ 0`) for every `T ∈ OnB4`, then
**`e X = e Y`** (and `e U = e V`)! Hence `e` must be constant on `OnB4` and the 4th slot is
strictly inert (`R = T`). -/
theorem shapeA_classB4_forces_const_e (F₁ F₂ F₃ : RatFunc K)
    (hF₁ : F₁ ≠ 0) (hF₂ : F₂ ≠ 0) (hF₃ : F₃ ≠ 0)
    (e : Matrix (Fin 2) (Fin 2) K → K)
    {X Y Z : Matrix (Fin 2) (Fin 2) K}
    (hDom : B4Domain (RingHom.id K) F₁ F₂ F₃ (X, Y, Z))
    (heX : e X ≠ 0) (heY : e Y ≠ 0)
    (heU : e (localMapB4 (RingHom.id K) F₁ F₂ F₃ (X, Y, Z)).1 ≠ 0)
    (heV : e (localMapB4 (RingHom.id K) F₁ F₂ F₃ (X, Y, Z)).2.1 ≠ 0)
    (hout : ∀ T : Matrix (Fin 2) (Fin 2) K, OnB4 (RingHom.id K) F₁ F₂ F₃ T →
      ∃ q' : Quadruple (Matrix (Fin 2) (Fin 2) K),
        OnB4 (RingHom.id K) F₁ F₂ F₃ q'.1 ∧ OnB4 (RingHom.id K) F₁ F₂ F₃ q'.2.1 ∧
        OnB4 (RingHom.id K) F₁ F₂ F₃ q'.2.2.1 ∧ OnB4 (RingHom.id K) F₁ F₂ F₃ q'.2.2.2 ∧
        LocalEquation4 (fun M ↦ mkShapeA M (e M)) (X, Y, Z, T) q') :
    e X = e Y ∧ e (localMapB4 (RingHom.id K) F₁ F₂ F₃ (X, Y, Z)).1 =
      e (localMapB4 (RingHom.id K) F₁ F₂ F₃ (X, Y, Z)).2.1 := by
  let U₀ := (localMapB4 (RingHom.id K) F₁ F₂ F₃ (X, Y, Z)).1
  let V₀ := (localMapB4 (RingHom.id K) F₁ F₂ F₃ (X, Y, Z)).2.1
  refine classB4_tlr_forces_eq F₁ F₂ F₃ hF₁ hF₂ hF₃ heX heY heU heV fun T hT ↦ ?_
  obtain ⟨q', hU, hV, hW, hR, hloc⟩ := hout T hT
  have hA : ∀ M, IsShapeA (mkShapeA M (e M)) := fun M ↦ mkShapeA_isShapeA M (e M)
  have h3_raw := (shapeA_localEquation4_iff _ hA _ _).mp hloc
  have h3 : LocalEquation id (X, Y, Z) (q'.1, q'.2.1, q'.2.2.1) := by
    simpa only [LocalEquation, topLeft_mkShapeA, id_eq] using h3_raw.1
  have huniq := (local_classB4_iff (RingHom.id K) F₁ F₂ F₃ hDom hU hV hW).mp h3
  have hq1 : q'.1 = U₀ := congrArg Prod.fst huniq
  have hq2 : q'.2.1 = V₀ := congrArg (fun t ↦ t.2.1) huniq
  obtain ⟨-, htlr, -⟩ := shapeA_tlr_scaling_of_localEquation4 _ hA hloc
    (by simpa [hq1] using heU) (by simpa [hq2] using heV)
  simp only [topLeft_mkShapeA, mkShapeA_22, hq1, hq2] at htlr
  rwa [← htlr]

end ClassB4Inertness

/-! ### Part 3: Complete Inertness of ALL Arbitrary-Degree Class `B₁` Three-Folds -/

section ClassB1Inertness

variable {K : Type*} [Field K] [Infinite K]

/-- **Pure `T_LR` rigidity of arbitrary-degree Class `B₁` three-folds:**
over any infinite field `K` and any nonzero `F₀, F₁, F₂, F₃ ∈ RatFunc K`, if `tlrScale ex ey eu ev`
preserves `OnB1` (with `ex, ey, eu, ev ≠ 0`), then **`eu = ex = ey = ev`**! -/
theorem classB1_tlr_forces_eq (F₀ F₁ F₂ F₃ : RatFunc K)
    (hF₀ : F₀ ≠ 0) (hF₁ : F₁ ≠ 0) (hF₂ : F₂ ≠ 0) (hF₃ : F₃ ≠ 0)
    {ex ey eu ev : K} (hex : ex ≠ 0) (hey : ey ≠ 0) (heu : eu ≠ 0) (hev : ev ≠ 0)
    (hpres : ∀ T : Matrix (Fin 2) (Fin 2) K,
      OnB1 (RingHom.id K) F₀ F₁ F₂ F₃ T →
      OnB1 (RingHom.id K) F₀ F₁ F₂ F₃ (tlrScale ex ey eu ev T)) :
    ex = ey ∧ eu = ex ∧ ev = ex := by
  obtain ⟨ρ₀, hρ0, hρ1, hden, heval⟩ :=
    exists_valid_rho ![F₀, F₁, F₂, F₃] (fun i ↦ by fin_cases i <;> assumption)
  set f₀ := RatFunc.eval (RingHom.id K) ρ₀ F₀
  set f₁ := RatFunc.eval (RingHom.id K) ρ₀ F₁
  set f₂ := RatFunc.eval (RingHom.id K) ρ₀ F₂
  set f₃ := RatFunc.eval (RingHom.id K) ρ₀ F₃
  have hf₀ : f₀ ≠ 0 := heval 0
  have hf₁ : f₁ ≠ 0 := heval 1
  have hf₂ : f₂ ≠ 0 := heval 2
  have hf₃ : f₃ ≠ 0 := heval 3
  have hden0 : F₀.denom.eval₂ (RingHom.id K) ρ₀ ≠ 0 := by simpa [Polynomial.eval₂_id] using hden 0
  have hden1 : F₁.denom.eval₂ (RingHom.id K) ρ₀ ≠ 0 := by simpa [Polynomial.eval₂_id] using hden 1
  have hden2 : F₂.denom.eval₂ (RingHom.id K) ρ₀ ≠ 0 := by simpa [Polynomial.eval₂_id] using hden 2
  have hden3 : F₃.denom.eval₂ (RingHom.id K) ρ₀ ≠ 0 := by simpa [Polynomial.eval₂_id] using hden 3
  -- Guard D(c, d) = c * d * (f₀ * d + f₁ * c + f₂ * c * d) ≠ 0
  let D : MvPolynomial (Fin 2) K := X 0 * X 1 * (C f₀ * X 1 + C f₁ * X 0 + C f₂ * X 0 * X 1)
  have hD : D ≠ 0 := by
    have hfac : (C f₀ * X 1 + C f₁ * X 0 + C f₂ * X 0 * X 1 : MvPolynomial (Fin 2) K) ≠ 0 := by
      intro h0
      have := congrArg (eval ![(1 : K), 0]) h0
      simp at this
      exact hf₁ this
    exact mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) hfac
  have hbilin : ∀ c d : K, eval ![c, d] D ≠ 0 →
      (f₁ * ex * (eu - ey)) * c + (f₀ * ey * (eu - ex)) * d +
        (f₂ * ex * ey * (eu / ev - 1)) * c * d = 0 := by
    intro c d hcd
    simp only [D, map_mul, map_add, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_ne_zero_iff] at hcd
    obtain ⟨⟨hc, hd⟩, hlin⟩ := hcd
    let a : K := -(f₀ * d + f₁ * c + f₂ * c * d) / (f₃ * d)
    have ha : a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hlin) (mul_ne_zero hf₃ hd)
    let b : K := ρ₀ * a * d / c
    let T : Matrix (Fin 2) (Fin 2) K := !![a, b; c, d]
    have hcr : crossRatio T = ρ₀ := by
      simp only [crossRatio, T, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
        Matrix.empty_val', Matrix.cons_val_fin_one, b]
      field_simp [ha, hc, hd]
    have hdetT : T.det ≠ 0 := by
      simp only [T, Matrix.det_fin_two_of, b]
      have : a * d - ρ₀ * a * d / c * c = a * d * (1 - ρ₀) := by field_simp [hc]
      rw [this]
      exact mul_ne_zero (mul_ne_zero ha hd) (sub_ne_zero.mpr hρ1.symm)
    have hTeq : f₀ * d + f₁ * c + f₂ * c * d + f₃ * a * d = 0 := by
      simp only [a]; field_simp [hf₃, hd]; ring
    have hT_on : OnB1 (RingHom.id K) F₀ F₁ F₂ F₃ T :=
      ⟨hdetT, ha, hd, by rw [hcr]; exact hden0, by rw [hcr]; exact hden1,
        by rw [hcr]; exact hden2, by rw [hcr]; exact hden3, by
          simpa [evalB1, hcr, T] using hTeq⟩
    have hR_on := hpres T hT_on
    have hcrR : crossRatio (tlrScale ex ey eu ev T) = ρ₀ := by
      rw [tlrScale_crossRatio hex hey heu hev ha hd, hcr]
    have hReq := hR_on.2.2.2.2.2.2.2
    rw [evalB1, evalB1, evalB1, evalB1, hcrR] at hReq
    simp only [tlrScale, T, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
      Matrix.empty_val', Matrix.cons_val_fin_one] at hReq
    have hReq' : f₀ * (ey / ev * d) + f₁ * (ex / ev * c) +
        f₂ * (ex / ev * c) * (ey / ev * d) + f₃ * (ex / eu * a) * (ey / ev * d) = 0 := hReq
    have hcomb : eu * ev * (f₀ * (ey / ev * d) + f₁ * (ex / ev * c) +
        f₂ * (ex / ev * c) * (ey / ev * d) + f₃ * (ex / eu * a) * (ey / ev * d)) -
        ex * ey * (f₀ * d + f₁ * c + f₂ * c * d + f₃ * a * d) = 0 := by
      rw [hReq', hTeq]; ring
    field_simp [heu, hev] at hcomb ⊢
    linear_combination hcomb
  obtain ⟨hc1, hc2, hc3⟩ := bilinear2_coeffs_zero hD hbilin
  have huey : eu = ey := sub_eq_zero.mp ((mul_eq_zero.mp hc1).resolve_left (mul_ne_zero hf₁ hex))
  have huex : eu = ex := sub_eq_zero.mp ((mul_eq_zero.mp hc2).resolve_left (mul_ne_zero hf₀ hey))
  have huev : eu = ev := by
    have h1 : eu / ev - 1 = 0 :=
      (mul_eq_zero.mp hc3).resolve_left (mul_ne_zero (mul_ne_zero hf₂ hex) hey)
    exact (div_eq_one_iff_eq hev).mp (sub_eq_zero.mp h1)
  exact ⟨huex.symm.trans huey, huex, huev.symm.trans huex⟩

/-- **Inertness of ALL arbitrary-degree Class `B₁` three-folds inside `ShapeA`:**
over any infinite field `K` and any nonzero `F₀, F₁, F₂, F₃ ∈ RatFunc K`, for ANY `ShapeA`
extension `M ↦ mkShapeA M (e M)` of `OnB1`, if `(X, Y, Z) ∈ B1Domain` admits an output on `OnB1`
for every `T ∈ OnB1`, then **`e X = e Y = e U = e V`** (so `e` is constant and the 4th slot is
strictly inert, `R = T`)! -/
theorem shapeA_classB1_forces_const_e (F₀ F₁ F₂ F₃ : RatFunc K)
    (hF₀ : F₀ ≠ 0) (hF₁ : F₁ ≠ 0) (hF₂ : F₂ ≠ 0) (hF₃ : F₃ ≠ 0)
    (e : Matrix (Fin 2) (Fin 2) K → K)
    {X Y Z : Matrix (Fin 2) (Fin 2) K}
    (hDom : B1Domain (RingHom.id K) F₀ F₁ F₂ F₃ (X, Y, Z))
    (heX : e X ≠ 0) (heY : e Y ≠ 0)
    (heU : e (localMapB1 (RingHom.id K) F₀ F₁ F₂ F₃ (X, Y, Z)).1 ≠ 0)
    (heV : e (localMapB1 (RingHom.id K) F₀ F₁ F₂ F₃ (X, Y, Z)).2.1 ≠ 0)
    (hout : ∀ T : Matrix (Fin 2) (Fin 2) K, OnB1 (RingHom.id K) F₀ F₁ F₂ F₃ T →
      ∃ q' : Quadruple (Matrix (Fin 2) (Fin 2) K),
        OnB1 (RingHom.id K) F₀ F₁ F₂ F₃ q'.1 ∧ OnB1 (RingHom.id K) F₀ F₁ F₂ F₃ q'.2.1 ∧
        OnB1 (RingHom.id K) F₀ F₁ F₂ F₃ q'.2.2.1 ∧ OnB1 (RingHom.id K) F₀ F₁ F₂ F₃ q'.2.2.2 ∧
        LocalEquation4 (fun M ↦ mkShapeA M (e M)) (X, Y, Z, T) q') :
    e X = e Y ∧
    e (localMapB1 (RingHom.id K) F₀ F₁ F₂ F₃ (X, Y, Z)).1 = e X ∧
    e (localMapB1 (RingHom.id K) F₀ F₁ F₂ F₃ (X, Y, Z)).2.1 = e X := by
  let U₀ := (localMapB1 (RingHom.id K) F₀ F₁ F₂ F₃ (X, Y, Z)).1
  let V₀ := (localMapB1 (RingHom.id K) F₀ F₁ F₂ F₃ (X, Y, Z)).2.1
  refine classB1_tlr_forces_eq F₀ F₁ F₂ F₃ hF₀ hF₁ hF₂ hF₃ heX heY heU heV fun T hT ↦ ?_
  obtain ⟨q', hU, hV, hW, hR, hloc⟩ := hout T hT
  have hA : ∀ M, IsShapeA (mkShapeA M (e M)) := fun M ↦ mkShapeA_isShapeA M (e M)
  have h3_raw := (shapeA_localEquation4_iff _ hA _ _).mp hloc
  have h3 : LocalEquation id (X, Y, Z) (q'.1, q'.2.1, q'.2.2.1) := by
    simpa only [LocalEquation, topLeft_mkShapeA, id_eq] using h3_raw.1
  have huniq := (local_classB1_iff (RingHom.id K) F₀ F₁ F₂ F₃ hDom hU hV hW).mp h3
  have hq1 : q'.1 = U₀ := congrArg Prod.fst huniq
  have hq2 : q'.2.1 = V₀ := congrArg (fun t ↦ t.2.1) huniq
  obtain ⟨-, htlr, -⟩ := shapeA_tlr_scaling_of_localEquation4 _ hA hloc
    (by simpa [hq1] using heU) (by simpa [hq2] using heV)
  simp only [topLeft_mkShapeA, mkShapeA_22, hq1, hq2] at htlr
  rwa [← htlr]

end ClassB1Inertness

/-! ### Part 4: Complete Inertness of ALL 8 Birational Hyperplane Surface Polytopes (`thm:polytopes`) -/

section HyperplanePolytopes

variable {K : Type*} [Field K] [Infinite K]

/-- Surface predicate in `d0 = {d = 0}` with invertible blocks (`b * c ≠ 0`) and defining equation `P`. -/
def OnD0 (P : K → K → K → Prop) (M : Matrix (Fin 2) (Fin 2) K) : Prop :=
  M 1 1 = 0 ∧ M 0 0 ≠ 0 ∧ M 0 1 ≠ 0 ∧ M 1 0 ≠ 0 ∧ P (M 0 0) (M 0 1) (M 1 0)

/-- Surface predicate in `b0 = {b = 0}` with invertible blocks (`a * d ≠ 0`) and defining equation `P`. -/
def OnB0 (P : K → K → K → Prop) (M : Matrix (Fin 2) (Fin 2) K) : Prop :=
  M 0 1 = 0 ∧ M 0 0 ≠ 0 ∧ M 1 0 ≠ 0 ∧ M 1 1 ≠ 0 ∧ P (M 0 0) (M 1 0) (M 1 1)

/-- 1. **Polytope `T` in `d0`** (`c₁ a + c₂ b + c₃ c = 0`, covering `dT` and the Borel translate):
`T_LR`-invariance forces `ex = ey ∧ eu = ev`. -/
theorem d0_T_tlr_forces_eq {c₁ c₂ c₃ : K} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    {ex ey eu ev : K} (hex : ex ≠ 0) (heu : eu ≠ 0) (hev : ev ≠ 0)
    (hpres : ∀ M, OnD0 (fun a b c ↦ c₁ * a + c₂ * b + c₃ * c = 0) M →
      OnD0 (fun a b c ↦ c₁ * a + c₂ * b + c₃ * c = 0) (tlrScale ex ey eu ev M)) :
    ex = ey ∧ eu = ev := by
  let D : MvPolynomial (Fin 2) K := X 0 * X 1 * (C c₂ * X 0 + C c₃ * X 1)
  have hD : D ≠ 0 := by
    have hlin : (C c₂ * X 0 + C c₃ * X 1 : MvPolynomial (Fin 2) K) ≠ 0 := by
      intro h0; have := congrArg (eval ![(1 : K), 0]) h0; simp at this; exact hc₂ this
    exact mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) hlin
  have hlin_van : ∀ b c : K, eval ![b, c] D ≠ 0 →
      (c₂ * (ey - ex)) * b + (c₃ * ex * (eu / ev - 1)) * c = 0 := by
    intro b c hbc
    simp only [D, map_mul, map_add, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_ne_zero_iff] at hbc
    obtain ⟨⟨hb, hc⟩, hlin⟩ := hbc
    let a := -(c₂ * b + c₃ * c) / c₁
    have ha : a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hlin) hc₁
    have hTeq : c₁ * a + c₂ * b + c₃ * c = 0 := by simp only [a]; field_simp [hc₁]; ring
    have hR := (hpres !![a, b; c, 0] ⟨rfl, ha, hb, hc, hTeq⟩).2.2.2.2
    simp only [tlrScale, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.empty_val',
      Matrix.cons_val_fin_one] at hR
    have hcomb : eu * (c₁ * (ex / eu * a) + c₂ * (ey / eu * b) + c₃ * (ex / ev * c)) -
        ex * (c₁ * a + c₂ * b + c₃ * c) = 0 := by rw [hR, hTeq]; ring
    field_simp [heu, hev] at hcomb ⊢
    linear_combination hcomb
  obtain ⟨h1, h2⟩ := linear2_coeffs_zero hD hlin_van
  refine ⟨(sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hc₂)).symm, ?_⟩
  have := (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hc₃ hex)
  exact (div_eq_one_iff_eq hev).mp (sub_eq_zero.mp this)

/-- 2. **Polytope `-T` in `d0`** (`c₁ b c + c₂ a c + c₃ a b = 0`, covering `dmT`):
`T_LR`-invariance forces `ex = ey ∧ eu = ev`. -/
theorem d0_negT_tlr_forces_eq {c₁ c₂ c₃ : K} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    {ex ey eu ev : K} (hex : ex ≠ 0) (hey : ey ≠ 0) (heu : eu ≠ 0) (hev : ev ≠ 0)
    (hpres : ∀ M, OnD0 (fun a b c ↦ c₁ * b * c + c₂ * a * c + c₃ * a * b = 0) M →
      OnD0 (fun a b c ↦ c₁ * b * c + c₂ * a * c + c₃ * a * b = 0) (tlrScale ex ey eu ev M)) :
    ex = ey ∧ eu = ev := by
  let D : MvPolynomial (Fin 2) K := X 0 * X 1 * (C c₂ * X 1 + C c₃ * X 0)
  have hD : D ≠ 0 := by
    have hlin : (C c₂ * X 1 + C c₃ * X 0 : MvPolynomial (Fin 2) K) ≠ 0 := by
      intro h0; have := congrArg (eval ![(1 : K), 0]) h0; simp at this; exact hc₃ this
    exact mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) hlin
  have hlin_van : ∀ b c : K, eval ![b, c] D ≠ 0 →
      (c₃ * ey * (ev - eu)) * b + (c₂ * eu * (ex - ey)) * c = 0 := by
    intro b c hbc
    simp only [D, map_mul, map_add, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_ne_zero_iff] at hbc
    obtain ⟨⟨hb, hc⟩, hlin⟩ := hbc
    let a := -(c₁ * b * c) / (c₂ * c + c₃ * b)
    have ha : a ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hc₁ hb) hc)) hlin
    have hTeq : c₁ * b * c + c₂ * a * c + c₃ * a * b = 0 := by
      calc c₁ * b * c + c₂ * a * c + c₃ * a * b
          = c₁ * b * c + a * (c₂ * c + c₃ * b) := by ring
        _ = c₁ * b * c + -(c₁ * b * c) := by simp only [a]; rw [div_mul_cancel₀ _ hlin]
        _ = 0 := by ring
    have hR := (hpres !![a, b; c, 0] ⟨rfl, ha, hb, hc, hTeq⟩).2.2.2.2
    simp only [tlrScale, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.empty_val',
      Matrix.cons_val_fin_one] at hR
    have hcomb : eu * ev * (c₁ * (ey / eu * b) * (ex / ev * c) +
        c₂ * (ex / eu * a) * (ex / ev * c) + c₃ * (ex / eu * a) * (ey / eu * b)) -
        ex * ey * (c₁ * b * c + c₂ * a * c + c₃ * a * b) = 0 := by
      rw [hR, hTeq]; ring
    have hfac : (a * ex / eu) * ((c₃ * ey * (ev - eu)) * b + (c₂ * eu * (ex - ey)) * c) = 0 := by
      field_simp [heu, hev] at hcomb ⊢
      linear_combination hcomb
    exact (mul_eq_zero.mp hfac).resolve_left (div_ne_zero (mul_ne_zero ha hex) heu)
  obtain ⟨h1, h2⟩ := linear2_coeffs_zero hD hlin_van
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (mul_ne_zero hc₂ heu)),
    (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero hc₃ hey))).symm⟩

/-- 3. **Polytope `D₂` in `d0`** (`c₁ c + c₂ b c + c₃ a + c₄ a c = 0`, covering `dQ`):
`T_LR`-invariance forces `ex = ey = eu = ev`. -/
theorem d0_D2_tlr_forces_eq {c₁ c₂ c₃ c₄ : K}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) (hc₄ : c₄ ≠ 0)
    {ex ey eu ev : K} (hex : ex ≠ 0) (heu : eu ≠ 0) (hev : ev ≠ 0)
    (hpres : ∀ M, OnD0 (fun a b c ↦ c₁ * c + c₂ * b * c + c₃ * a + c₄ * a * c = 0) M →
      OnD0 (fun a b c ↦ c₁ * c + c₂ * b * c + c₃ * a + c₄ * a * c = 0) (tlrScale ex ey eu ev M)) :
    ex = ey ∧ eu = ex ∧ ev = ex := by
  let D : MvPolynomial (Fin 2) K :=
    X 0 * X 1 * (C c₁ + C c₂ * X 0) * (C c₃ + C c₄ * X 1)
  have hD : D ≠ 0 := by
    have h1 : (C c₁ + C c₂ * X 0 : MvPolynomial (Fin 2) K) ≠ 0 := by
      intro h0; have := congrArg (eval ![(0 : K), 0]) h0; simp at this; exact hc₁ this
    have h2 : (C c₃ + C c₄ * X 1 : MvPolynomial (Fin 2) K) ≠ 0 := by
      intro h0; have := congrArg (eval ![(0 : K), 0]) h0; simp at this; exact hc₃ this
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) h1) h2
  set s00 := ex / eu; set s01 := ey / eu; set s10 := ex / ev
  have haff : ∀ b c : K, eval ![b, c] D ≠ 0 →
      (c₃ * c₁ * (s10 - s00)) + (c₃ * c₂ * (s01 * s10 - s00)) * b +
        (c₄ * c₁ * s10 * (1 - s00)) * c + (c₄ * c₂ * s10 * (s01 - s00)) * b * c = 0 := by
    intro b c hbc
    simp only [D, map_mul, map_add, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_ne_zero_iff] at hbc
    obtain ⟨⟨⟨hb, hc⟩, hnum⟩, hden⟩ := hbc
    let a := -(c₁ * c + c₂ * b * c) / (c₃ + c₄ * c)
    have ha : a ≠ 0 := by
      have hn : c₁ * c + c₂ * b * c ≠ 0 := by
        rw [show c₁ * c + c₂ * b * c = (c₁ + c₂ * b) * c by ring]
        exact mul_ne_zero hnum hc
      exact div_ne_zero (neg_ne_zero.mpr hn) hden
    have hTeq : c₁ * c + c₂ * b * c + c₃ * a + c₄ * a * c = 0 := by
      calc c₁ * c + c₂ * b * c + c₃ * a + c₄ * a * c
          = c₁ * c + c₂ * b * c + a * (c₃ + c₄ * c) := by ring
        _ = c₁ * c + c₂ * b * c + -(c₁ * c + c₂ * b * c) := by simp only [a]; rw [div_mul_cancel₀ _ hden]
        _ = 0 := by ring
    have hR := (hpres !![a, b; c, 0] ⟨rfl, ha, hb, hc, hTeq⟩).2.2.2.2
    simp only [tlrScale, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.empty_val',
      Matrix.cons_val_fin_one] at hR
    have hR' : c₁ * (s10 * c) + c₂ * (s01 * b) * (s10 * c) +
        c₃ * (s00 * a) + c₄ * (s00 * a) * (s10 * c) = 0 := hR
    have hcomb : (c₃ + c₄ * c) * (c₁ * (s10 * c) + c₂ * (s01 * b) * (s10 * c) +
        c₃ * (s00 * a) + c₄ * (s00 * a) * (s10 * c)) -
        (c₃ * s00 + c₄ * s00 * s10 * c) * (c₁ * c + c₂ * b * c + c₃ * a + c₄ * a * c) = 0 := by
      rw [hR', hTeq]; ring
    have hfac : c * ((c₃ * c₁ * (s10 - s00)) + (c₃ * c₂ * (s01 * s10 - s00)) * b +
        (c₄ * c₁ * s10 * (1 - s00)) * c + (c₄ * c₂ * s10 * (s01 - s00)) * b * c) = 0 := by
      linear_combination hcomb
    exact (mul_eq_zero.mp hfac).resolve_left hc
  obtain ⟨k0, -, k2, k3⟩ := affineBilinear2_coeffs_zero hD haff
  have hs10_ne : s10 ≠ 0 := div_ne_zero hex hev
  have hs00 : s00 = 1 :=
    (sub_eq_zero.mp ((mul_eq_zero.mp k2).resolve_left (mul_ne_zero (mul_ne_zero hc₄ hc₁) hs10_ne))).symm
  have hs10 : s10 = s00 := sub_eq_zero.mp ((mul_eq_zero.mp k0).resolve_left (mul_ne_zero hc₃ hc₁))
  have hs01 : s01 = s00 :=
    sub_eq_zero.mp ((mul_eq_zero.mp k3).resolve_left (mul_ne_zero (mul_ne_zero hc₄ hc₂) hs10_ne))
  have huex : eu = ex := ((div_eq_one_iff_eq heu).mp hs00).symm
  have hvex : ev = ex := ((div_eq_one_iff_eq hev).mp (hs10.trans hs00)).symm
  have heyex : ey = ex := (div_eq_one_iff_eq heu).mp (hs01.trans hs00) |>.trans huex
  exact ⟨heyex.symm, huex, hvex⟩

/-- 4. **Polytope `D₃` in `d0`** (`c₁ b + c₂ b c + c₃ a + c₄ a b = 0`, transpose of `D₂`):
`T_LR`-invariance forces `ex = ey = eu = ev` (immediate corollary of `d0_D2_tlr_forces_eq` via transpose!). -/
theorem d0_D3_tlr_forces_eq {c₁ c₂ c₃ c₄ : K}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) (hc₄ : c₄ ≠ 0)
    {ex ey eu ev : K} (hex : ex ≠ 0) (hey : ey ≠ 0) (heu : eu ≠ 0) (_hev : ev ≠ 0)
    (hpres : ∀ M, OnD0 (fun a b c ↦ c₁ * b + c₂ * b * c + c₃ * a + c₄ * a * b = 0) M →
      OnD0 (fun a b c ↦ c₁ * b + c₂ * b * c + c₃ * a + c₄ * a * b = 0) (tlrScale ex ey eu ev M)) :
    ex = ey ∧ eu = ex ∧ ev = ex := by
  have hT : ∀ M, OnD0 (fun a b c ↦ c₁ * c + c₂ * b * c + c₃ * a + c₄ * a * c = 0) M →
      OnD0 (fun a b c ↦ c₁ * c + c₂ * b * c + c₃ * a + c₄ * a * c = 0)
        (tlrScale eu⁻¹ ev⁻¹ ex⁻¹ ey⁻¹ M) := by
    intro M ⟨h11, h00, h01, h10, heq⟩
    have hMt : OnD0 (fun a b c ↦ c₁ * b + c₂ * b * c + c₃ * a + c₄ * a * b = 0) Mᵀ :=
      ⟨h11, h00, h10, h01, by simpa [mul_comm, mul_left_comm, mul_assoc] using heq⟩
    have hR := hpres Mᵀ hMt
    have htr : tlrScale eu⁻¹ ev⁻¹ ex⁻¹ ey⁻¹ M = (tlrScale ex ey eu ev Mᵀ)ᵀ := by
      rw [tlrScale_transpose, Matrix.transpose_transpose]
    rw [htr]
    exact ⟨hR.1, hR.2.1, hR.2.2.2.1, hR.2.2.1, by simpa [mul_comm, mul_left_comm, mul_assoc] using hR.2.2.2.2⟩
  obtain ⟨huv, hxu, hyu⟩ := d0_D2_tlr_forces_eq hc₁ hc₂ hc₃ hc₄
    (inv_ne_zero heu) (inv_ne_zero hex) (inv_ne_zero hey) hT
  have heu_ev : eu = ev := inv_injective huv
  have hex_eu : ex = eu := inv_injective hxu
  have hey_eu : ey = eu := inv_injective hyu
  exact ⟨hex_eu.trans hey_eu.symm, hex_eu.symm, heu_ev.symm.trans hex_eu.symm⟩

/-- 5. **Polytope `B₁` in `b0`** (`c₁ d + c₂ c + c₃ c d + c₄ a d = 0`, covering `bQ`, the Borel
counterexample, and `X_g`): `T_LR`-invariance forces `ex = ey = eu = ev`. -/
theorem b0_B1_tlr_forces_eq {c₁ c₂ c₃ c₄ : K}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) (hc₄ : c₄ ≠ 0)
    {ex ey eu ev : K} (_hex : ex ≠ 0) (hey : ey ≠ 0) (heu : eu ≠ 0) (hev : ev ≠ 0)
    (hpres : ∀ M, OnB0 (fun a c d ↦ c₁ * d + c₂ * c + c₃ * c * d + c₄ * a * d = 0) M →
      OnB0 (fun a c d ↦ c₁ * d + c₂ * c + c₃ * c * d + c₄ * a * d = 0) (tlrScale ex ey eu ev M)) :
    ex = ey ∧ eu = ex ∧ ev = ex := by
  let D : MvPolynomial (Fin 2) K := X 0 * X 1 * (C c₁ * X 1 + C c₂ * X 0 + C c₃ * X 0 * X 1)
  have hD : D ≠ 0 := by
    have hfac : (C c₁ * X 1 + C c₂ * X 0 + C c₃ * X 0 * X 1 : MvPolynomial (Fin 2) K) ≠ 0 := by
      intro h0; have := congrArg (eval ![(1 : K), 0]) h0; simp at this; exact hc₂ this
    exact mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) hfac
  set s00 := ex / eu; set s10 := ex / ev; set s11 := ey / ev
  have hbilin : ∀ c d : K, eval ![c, d] D ≠ 0 →
      (c₂ * (s10 - s00 * s11)) * c + (c₁ * s11 * (1 - s00)) * d +
        (c₃ * s11 * (s10 - s00)) * c * d = 0 := by
    intro c d hcd
    simp only [D, map_mul, map_add, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_ne_zero_iff] at hcd
    obtain ⟨⟨hc, hd⟩, hlin⟩ := hcd
    let a := -(c₁ * d + c₂ * c + c₃ * c * d) / (c₄ * d)
    have ha : a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hlin) (mul_ne_zero hc₄ hd)
    have hTeq : c₁ * d + c₂ * c + c₃ * c * d + c₄ * a * d = 0 := by
      simp only [a]; field_simp [hc₄, hd]; ring
    have hR := (hpres !![a, 0; c, d] ⟨rfl, ha, hc, hd, hTeq⟩).2.2.2.2
    simp only [tlrScale, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.empty_val',
      Matrix.cons_val_fin_one] at hR
    have hR' : c₁ * (s11 * d) + c₂ * (s10 * c) + c₃ * (s10 * c) * (s11 * d) +
        c₄ * (s00 * a) * (s11 * d) = 0 := hR
    have hcomb : (c₁ * (s11 * d) + c₂ * (s10 * c) + c₃ * (s10 * c) * (s11 * d) +
        c₄ * (s00 * a) * (s11 * d)) - s00 * s11 * (c₁ * d + c₂ * c + c₃ * c * d + c₄ * a * d) = 0 := by
      rw [hR', hTeq]; ring
    linear_combination hcomb
  obtain ⟨k1, k2, k3⟩ := bilinear2_coeffs_zero hD hbilin
  have hs11_ne : s11 ≠ 0 := div_ne_zero hey hev
  have hs00 : s00 = 1 :=
    (sub_eq_zero.mp ((mul_eq_zero.mp k2).resolve_left (mul_ne_zero hc₁ hs11_ne))).symm
  have hs10 : s10 = s00 := sub_eq_zero.mp ((mul_eq_zero.mp k3).resolve_left (mul_ne_zero hc₃ hs11_ne))
  have hs11 : s11 = 1 := by
    have h1 := (mul_eq_zero.mp k1).resolve_left hc₂
    rw [hs10, hs00, one_mul] at h1
    exact (sub_eq_zero.mp h1).symm
  have huex : eu = ex := ((div_eq_one_iff_eq heu).mp hs00).symm
  have hvex : ev = ex := ((div_eq_one_iff_eq hev).mp (hs10.trans hs00)).symm
  have heyex : ey = ex := (div_eq_one_iff_eq hev).mp hs11 |>.trans hvex
  exact ⟨heyex.symm, huex, hvex⟩

/-- 6. **Polytope `B₂` in `b0`** (`c₁ c + c₂ a + c₃ a d + c₄ a c = 0`, image of `B₁`):
`T_LR`-invariance forces `ex = ey = eu = ev`. -/
theorem b0_B2_tlr_forces_eq {c₁ c₂ c₃ c₄ : K}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) (hc₄ : c₄ ≠ 0)
    {ex ey eu ev : K} (hex : ex ≠ 0) (heu : eu ≠ 0) (hev : ev ≠ 0)
    (hpres : ∀ M, OnB0 (fun a c d ↦ c₁ * c + c₂ * a + c₃ * a * d + c₄ * a * c = 0) M →
      OnB0 (fun a c d ↦ c₁ * c + c₂ * a + c₃ * a * d + c₄ * a * c = 0) (tlrScale ex ey eu ev M)) :
    ex = ey ∧ eu = ex ∧ ev = ex := by
  let D : MvPolynomial (Fin 2) K := X 0 * X 1 * (C c₁ * X 1 + C c₂ * X 0 + C c₄ * X 0 * X 1)
  have hD : D ≠ 0 := by
    have hfac : (C c₁ * X 1 + C c₂ * X 0 + C c₄ * X 0 * X 1 : MvPolynomial (Fin 2) K) ≠ 0 := by
      intro h0; have := congrArg (eval ![(1 : K), 0]) h0; simp at this; exact hc₂ this
    exact mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) hfac
  set s00 := ex / eu; set s10 := ex / ev; set s11 := ey / ev
  have hbilin : ∀ a c : K, eval ![a, c] D ≠ 0 →
      (c₂ * s00 * (1 - s11)) * a + (c₁ * (s10 - s00 * s11)) * c +
        (c₄ * s00 * (s10 - s11)) * a * c = 0 := by
    intro a c hac
    simp only [D, map_mul, map_add, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_ne_zero_iff] at hac
    obtain ⟨⟨ha, hc⟩, hlin⟩ := hac
    let d := -(c₁ * c + c₂ * a + c₄ * a * c) / (c₃ * a)
    have hd : d ≠ 0 := div_ne_zero (neg_ne_zero.mpr hlin) (mul_ne_zero hc₃ ha)
    have hTeq : c₁ * c + c₂ * a + c₃ * a * d + c₄ * a * c = 0 := by
      simp only [d]; field_simp [hc₃, ha]; ring
    have hR := (hpres !![a, 0; c, d] ⟨rfl, ha, hc, hd, hTeq⟩).2.2.2.2
    simp only [tlrScale, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.empty_val',
      Matrix.cons_val_fin_one] at hR
    have hR' : c₁ * (s10 * c) + c₂ * (s00 * a) + c₃ * (s00 * a) * (s11 * d) +
        c₄ * (s00 * a) * (s10 * c) = 0 := hR
    have hcomb : (c₁ * (s10 * c) + c₂ * (s00 * a) + c₃ * (s00 * a) * (s11 * d) +
        c₄ * (s00 * a) * (s10 * c)) - s00 * s11 * (c₁ * c + c₂ * a + c₃ * a * d + c₄ * a * c) = 0 := by
      rw [hR', hTeq]; ring
    linear_combination hcomb
  obtain ⟨k1, k2, k3⟩ := bilinear2_coeffs_zero hD hbilin
  have hs00_ne : s00 ≠ 0 := div_ne_zero hex heu
  have hs11 : s11 = 1 :=
    (sub_eq_zero.mp ((mul_eq_zero.mp k1).resolve_left (mul_ne_zero hc₂ hs00_ne))).symm
  have hs10 : s10 = s11 := sub_eq_zero.mp ((mul_eq_zero.mp k3).resolve_left (mul_ne_zero hc₄ hs00_ne))
  have hs00 : s00 = 1 := by
    have h1 := (mul_eq_zero.mp k2).resolve_left hc₁
    rw [hs10, hs11, mul_one] at h1
    exact (sub_eq_zero.mp h1).symm
  have huex : eu = ex := ((div_eq_one_iff_eq heu).mp hs00).symm
  have hvex : ev = ex := ((div_eq_one_iff_eq hev).mp (hs10.trans hs11)).symm
  have heyex : ey = ex := (div_eq_one_iff_eq hev).mp hs11 |>.trans hvex
  exact ⟨heyex.symm, huex, hvex⟩

/-- 7. **Polytope `B₃` in `b0`** (`c₁ c d + c₂ c² + c₃ a d = 0`, covering `bS`):
`T_LR`-invariance forces `ex = ey ∧ eu = ev`. -/
theorem b0_B3_tlr_forces_eq {c₁ c₂ c₃ : K} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    {ex ey eu ev : K} (hex : ex ≠ 0) (hey : ey ≠ 0) (heu : eu ≠ 0) (hev : ev ≠ 0)
    (hpres : ∀ M, OnB0 (fun a c d ↦ c₁ * c * d + c₂ * c * c + c₃ * a * d = 0) M →
      OnB0 (fun a c d ↦ c₁ * c * d + c₂ * c * c + c₃ * a * d = 0) (tlrScale ex ey eu ev M)) :
    ex = ey ∧ eu = ev := by
  let D : MvPolynomial (Fin 2) K := X 0 * X 1 * (C c₁ * X 1 + C c₂ * X 0)
  have hD : D ≠ 0 := by
    have hfac : (C c₁ * X 1 + C c₂ * X 0 : MvPolynomial (Fin 2) K) ≠ 0 := by
      intro h0; have := congrArg (eval ![(1 : K), 0]) h0; simp at this; exact hc₂ this
    exact mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) hfac
  set s00 := ex / eu; set s10 := ex / ev; set s11 := ey / ev
  have hquad : ∀ c d : K, eval ![c, d] D ≠ 0 →
      (c₁ * s11 * (s10 - s00)) * c * d + (c₂ * (s10 * s10 - s00 * s11)) * c * c = 0 := by
    intro c d hcd
    simp only [D, map_mul, map_add, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_ne_zero_iff] at hcd
    obtain ⟨⟨hc, hd⟩, hlin⟩ := hcd
    let a := -(c₁ * c * d + c₂ * c * c) / (c₃ * d)
    have ha : a ≠ 0 := by
      have hn : c₁ * c * d + c₂ * c * c ≠ 0 := by
        rw [show c₁ * c * d + c₂ * c * c = c * (c₁ * d + c₂ * c) by ring]
        exact mul_ne_zero hc hlin
      exact div_ne_zero (neg_ne_zero.mpr hn) (mul_ne_zero hc₃ hd)
    have hTeq : c₁ * c * d + c₂ * c * c + c₃ * a * d = 0 := by
      simp only [a]; field_simp [hc₃, hd]; ring
    have hR := (hpres !![a, 0; c, d] ⟨rfl, ha, hc, hd, hTeq⟩).2.2.2.2
    simp only [tlrScale, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.empty_val',
      Matrix.cons_val_fin_one] at hR
    have hR' : c₁ * (s10 * c) * (s11 * d) + c₂ * (s10 * c) * (s10 * c) +
        c₃ * (s00 * a) * (s11 * d) = 0 := hR
    have hcomb : (c₁ * (s10 * c) * (s11 * d) + c₂ * (s10 * c) * (s10 * c) +
        c₃ * (s00 * a) * (s11 * d)) - s00 * s11 * (c₁ * c * d + c₂ * c * c + c₃ * a * d) = 0 := by
      rw [hR', hTeq]; ring
    linear_combination hcomb
  obtain ⟨k1, k2⟩ := quad2_coeffs_zero hD hquad
  have hs11_ne : s11 ≠ 0 := div_ne_zero hey hev
  have hs10_ne : s10 ≠ 0 := div_ne_zero hex hev
  have hs10_00 : s10 = s00 := sub_eq_zero.mp ((mul_eq_zero.mp k1).resolve_left (mul_ne_zero hc₁ hs11_ne))
  have hs10_11 : s10 = s11 := by
    have h1 := sub_eq_zero.mp ((mul_eq_zero.mp k2).resolve_left hc₂)
    rw [← hs10_00] at h1
    exact mul_left_cancel₀ hs10_ne h1
  have hxy : ex = ey := by
    have := congrArg (· * ev) hs10_11
    simpa [s10, s11, div_mul_cancel₀ _ hev] using this
  have huv : eu = ev := by
    have h1 : ex / ev = ex / eu := hs10_00
    have h2 : ex * eu = ex * ev := by
      have := congrArg (· * (eu * ev)) h1
      field_simp [heu, hev] at this
      rw [this]
    exact mul_left_cancel₀ hex h2
  exact ⟨hxy, huv⟩

/-- 8. **Polytope `B₄` in `b0`** (`c₁ c² + c₂ a d + c₃ a c = 0`, covering `bR`):
`T_LR`-invariance forces `ex = ey ∧ eu = ev`. -/
theorem b0_B4_tlr_forces_eq {c₁ c₂ c₃ : K} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    {ex ey eu ev : K} (hex : ex ≠ 0) (hey : ey ≠ 0) (heu : eu ≠ 0) (hev : ev ≠ 0)
    (hpres : ∀ M, OnB0 (fun a c d ↦ c₁ * c * c + c₂ * a * d + c₃ * a * c = 0) M →
      OnB0 (fun a c d ↦ c₁ * c * c + c₂ * a * d + c₃ * a * c = 0) (tlrScale ex ey eu ev M)) :
    ex = ey ∧ eu = ev := by
  let D : MvPolynomial (Fin 2) K := X 0 * X 1 * (C c₁ * X 1 + C c₃ * X 0)
  have hD : D ≠ 0 := by
    have hfac : (C c₁ * X 1 + C c₃ * X 0 : MvPolynomial (Fin 2) K) ≠ 0 := by
      intro h0; have := congrArg (eval ![(1 : K), 0]) h0; simp at this; exact hc₃ this
    exact mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) hfac
  set s00 := ex / eu; set s10 := ex / ev; set s11 := ey / ev
  have hquad : ∀ c a : K, eval ![a, c] D ≠ 0 →
      (c₃ * s00 * (s10 - s11)) * c * a + (c₁ * (s10 * s10 - s00 * s11)) * c * c = 0 := by
    intro c a hac
    simp only [D, map_mul, map_add, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_ne_zero_iff] at hac
    obtain ⟨⟨ha, hc⟩, hlin⟩ := hac
    let d := -(c₁ * c * c + c₃ * a * c) / (c₂ * a)
    have hd : d ≠ 0 := by
      have hn : c₁ * c * c + c₃ * a * c ≠ 0 := by
        rw [show c₁ * c * c + c₃ * a * c = c * (c₁ * c + c₃ * a) by ring]
        exact mul_ne_zero hc hlin
      exact div_ne_zero (neg_ne_zero.mpr hn) (mul_ne_zero hc₂ ha)
    have hTeq : c₁ * c * c + c₂ * a * d + c₃ * a * c = 0 := by
      simp only [d]; field_simp [hc₂, ha]; ring
    have hR := (hpres !![a, 0; c, d] ⟨rfl, ha, hc, hd, hTeq⟩).2.2.2.2
    simp only [tlrScale, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.empty_val',
      Matrix.cons_val_fin_one] at hR
    have hR' : c₁ * (s10 * c) * (s10 * c) + c₂ * (s00 * a) * (s11 * d) +
        c₃ * (s00 * a) * (s10 * c) = 0 := hR
    have hcomb : (c₁ * (s10 * c) * (s10 * c) + c₂ * (s00 * a) * (s11 * d) +
        c₃ * (s00 * a) * (s10 * c)) - s00 * s11 * (c₁ * c * c + c₂ * a * d + c₃ * a * c) = 0 := by
      rw [hR', hTeq]; ring
    linear_combination hcomb
  -- Swap coordinates so (c, a) matches quad2_coeffs_zero
  let D' : MvPolynomial (Fin 2) K := X 0 * X 1 * (C c₁ * X 0 + C c₃ * X 1)
  have hD' : D' ≠ 0 := by
    have hfac : (C c₁ * X 0 + C c₃ * X 1 : MvPolynomial (Fin 2) K) ≠ 0 := by
      intro h0; have := congrArg (eval ![(1 : K), 0]) h0; simp at this; exact hc₁ this
    exact mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) hfac
  have hquad' : ∀ c a : K, eval ![c, a] D' ≠ 0 →
      (c₃ * s00 * (s10 - s11)) * c * a + (c₁ * (s10 * s10 - s00 * s11)) * c * c = 0 := by
    intro c a hca
    refine hquad c a ?_
    simp only [D', D, map_mul, map_add, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_ne_zero_iff] at hca ⊢
    exact ⟨⟨hca.1.2, hca.1.1⟩, hca.2⟩
  obtain ⟨k1, k2⟩ := quad2_coeffs_zero hD' hquad'
  have hs00_ne : s00 ≠ 0 := div_ne_zero hex heu
  have hs11_ne : s11 ≠ 0 := div_ne_zero hey hev
  have hs10_11 : s10 = s11 := sub_eq_zero.mp ((mul_eq_zero.mp k1).resolve_left (mul_ne_zero hc₃ hs00_ne))
  have hs10_00 : s10 = s00 := by
    have h1 := sub_eq_zero.mp ((mul_eq_zero.mp k2).resolve_left hc₁)
    rw [hs10_11] at h1
    exact hs10_11.trans (mul_right_cancel₀ hs11_ne h1)
  have hxy : ex = ey := by
    have := congrArg (· * ev) hs10_11
    simpa [s10, s11, div_mul_cancel₀ _ hev] using this
  have huv : eu = ev := by
    have h1 : ex / ev = ex / eu := hs10_00
    have h2 : ex * eu = ex * ev := by
      have := congrArg (· * (eu * ev)) h1
      field_simp [heu, hev] at this
      rw [this]
    exact mul_left_cancel₀ hex h2
  exact ⟨hxy, huv⟩

omit [Infinite K] in
/-- **Transpose mirror (`c0` from `b0`):** if a `b0` surface `S` is `T_LR`-rigid (`ex = ey ∧ eu = ev`),
then its transpose surface `Sᵀ = {M : Mᵀ ∈ S}` in `c0 = {c = 0}` is ALSO `T_LR`-rigid (`ex = ey ∧ eu = ev`)!
For `T, -T, B₃, B₄`, `conjJ2` swaps `(ex ↔ ey, eu ↔ ev)`, preserving `ex = ey ∧ eu = ev` directly on
`a0 = {a = 0}` and `c0 = {c = 0}`! -/
theorem conjJ2_tlr_rigid {S : Matrix (Fin 2) (Fin 2) K → Prop}
    (hS : ∀ ex ey eu ev, ex ≠ 0 → ey ≠ 0 → eu ≠ 0 → ev ≠ 0 →
      (∀ M, S M → S (tlrScale ex ey eu ev M)) → ex = ey ∧ eu = ev)
    {ex ey eu ev : K} (hex : ex ≠ 0) (hey : ey ≠ 0) (heu : eu ≠ 0) (hev : ev ≠ 0)
    (hpres : ∀ M, S (conjJ2 M) → S (conjJ2 (tlrScale ex ey eu ev M))) :
    ex = ey ∧ eu = ev := by
  have h1 : ∀ M, S M → S (tlrScale ey ex ev eu M) := by
    intro M hM
    have hJ : conjJ2 (conjJ2 M) = M := by ext i j; fin_cases i <;> fin_cases j <;> simp [conjJ2]
    have := hpres (conjJ2 M) (by rwa [hJ])
    rwa [tlrScale_conjJ2, hJ] at this
  obtain ⟨hxy, huv⟩ := hS ey ex ev eu hey hex hev heu h1
  exact ⟨hxy.symm, huv.symm⟩

omit [Infinite K] in
/-- **Unified birational-base inertness bridge:**
for ANY `T_LR`-rigid `2 × 2` surface/three-fold `S` (covering arbitrary-degree Class `B₄`,
arbitrary-degree Class `B₁`, all 8 birational hyperplane polytopes `T, -T, D₂, D₃, B₁, B₂, B₃, B₄`,
and all their `conjJ2` / `transpose` images `a0, c0`), if `(X, Y, Z)` has a unique `LocalEquation`
solution `(U₀, V₀, W₀)` on `S` (with `e X, e Y, e U₀, e V₀ ≠ 0`) and admits a `LocalEquation4`
output on `S` for every `T ∈ S`, then **`e X = e Y`** (and `e U₀ = e V₀`), forcing `e` constant
and the 4th slot strictly inert! -/
theorem shapeA_birational_base_forces_const_e
    (S : Matrix (Fin 2) (Fin 2) K → Prop)
    (hRigid : ∀ ex ey eu ev, ex ≠ 0 → ey ≠ 0 → eu ≠ 0 → ev ≠ 0 →
      (∀ M, S M → S (tlrScale ex ey eu ev M)) → ex = ey ∧ eu = ev)
    (e : Matrix (Fin 2) (Fin 2) K → K)
    {X Y Z U₀ V₀ W₀ : Matrix (Fin 2) (Fin 2) K}
    (huniq3 : ∀ U V W, S U → S V → S W →
      LocalEquation id (X, Y, Z) (U, V, W) → U = U₀ ∧ V = V₀ ∧ W = W₀)
    (heX : e X ≠ 0) (heY : e Y ≠ 0) (heU : e U₀ ≠ 0) (heV : e V₀ ≠ 0)
    (hout : ∀ T, S T → ∃ q' : Quadruple (Matrix (Fin 2) (Fin 2) K),
      S q'.1 ∧ S q'.2.1 ∧ S q'.2.2.1 ∧ S q'.2.2.2 ∧
      LocalEquation4 (fun M ↦ mkShapeA M (e M)) (X, Y, Z, T) q') :
    e X = e Y ∧ e U₀ = e V₀ := by
  refine hRigid (e X) (e Y) (e U₀) (e V₀) heX heY heU heV fun T hT ↦ ?_
  obtain ⟨q', hU, hV, hW, hR, hloc⟩ := hout T hT
  have hA : ∀ M, IsShapeA (mkShapeA M (e M)) := fun M ↦ mkShapeA_isShapeA M (e M)
  have h3 : LocalEquation id (X, Y, Z) (q'.1, q'.2.1, q'.2.2.1) := by
    simpa only [LocalEquation, topLeft_mkShapeA, id_eq] using
      ((shapeA_localEquation4_iff _ hA _ _).mp hloc).1
  obtain ⟨hq1, hq2, -⟩ := huniq3 q'.1 q'.2.1 q'.2.2.1 hU hV hW h3
  obtain ⟨-, htlr, -⟩ := shapeA_tlr_scaling_of_localEquation4 _ hA hloc
    (by simpa [hq1] using heU) (by simpa [hq2] using heV)
  simp only [topLeft_mkShapeA, mkShapeA_22, hq1, hq2] at htlr
  rwa [← htlr]

end HyperplanePolytopes

end IntegrableSystems.Simplex.OP6HigherN.ShapeABaseInertness
