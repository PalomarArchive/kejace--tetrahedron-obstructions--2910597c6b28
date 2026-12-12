module

public import IntegrableSystems.Simplex.ThreeFold.ProjectiveRigid
public import IntegrableSystems.Simplex.ThreeFold.NonRigid
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Tactic

/-!
# Universal `3 × 3` base factorization and `RatFunc` leading-order valuation (`HasOrdVal`)

Two foundational tools for eliminating arbitrary-degree birational 3-folds in `GL₂(K)`:

1. **Universal minor-based base factorization (`baseU`, `baseV`, `baseW`, `base_mul_eq`,
   `eq_scaleTriple_of_fwd_eq`):** Every `3 × 3` matrix `M` over a field `K` with
   `M 0 0 ≠ 0`, `M 2 2 ≠ 0`, `baseE M ≠ 0`, `baseK M ≠ 0` factors as
   `emb12 (baseU M) * emb13 (baseV M) * emb23 (baseW M) = M`, and EVERY solution `(u, v, w)`
   to `emb12 u * emb13 v * emb23 w = M` is uniquely obtained from `(baseU M, baseV M, baseW M)`
   by `T_F`-scaling `(e₁, e₂, f) ∈ (Kˣ)³`, leaving the three cross-ratios `ρ(u), ρ(v), ρ(w)`
   completely determined by `M` alone.

2. **Exact leading-order Laurent valuation on `RatFunc L` (`HasVal0`, `HasOrdVal`):**
   `HasOrdVal f k c` asserts that `c ≠ 0` and `f / X^k` is regular at `0` with value `c`.
   We prove full closure under `+`, `-`, `*`, `/`, `zpow`, uniqueness of `(k, c)`,
   existence for every nonzero `F : RatFunc K` (`ratFunc_exists_hasOrdVal`), and exact
   substitution into arbitrary nonzero rational functions (`hasOrdVal_eval_ratFunc`).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold

open Matrix Polynomial GroupTetrahedronMaps TrackT.LaxEmbeddingBridge GaugeClass

section BaseFactorization

variable {K : Type*} [Field K]

/-- The minor `N = m₁₂ m₃₃ - m₁₃ m₃₂`. -/
def baseN (M : Matrix (Fin 3) (Fin 3) K) : K := M 0 1 * M 2 2 - M 0 2 * M 2 1

/-- The minor `Δ = m₂₂ m₃₃ - m₂₃ m₃₂`. -/
def baseΔ (M : Matrix (Fin 3) (Fin 3) K) : K := M 1 1 * M 2 2 - M 1 2 * M 2 1

/-- The minor `E = m₁₁ Δ - m₂₁ N`. -/
def baseE (M : Matrix (Fin 3) (Fin 3) K) : K := M 0 0 * baseΔ M - M 1 0 * baseN M

/-- The minor `K = m₁₁ m₂₂ - m₁₂ m₂₁`. -/
def baseK (M : Matrix (Fin 3) (Fin 3) K) : K := M 0 0 * M 1 1 - M 0 1 * M 1 0

/-- The minor `T = m₁₁ m₂₃ - m₁₃ m₂₁`. -/
def baseT (M : Matrix (Fin 3) (Fin 3) K) : K := M 0 0 * M 1 2 - M 0 2 * M 1 0

/-- The minor `P = m₁₂ m₂₃ - m₁₃ m₂₂`. -/
def baseP (M : Matrix (Fin 3) (Fin 3) K) : K := M 0 1 * M 1 2 - M 0 2 * M 1 1

/-- Base first block `u₀ = [[m₁₁, K N / E], [m₂₁, K Δ / E]]`. -/
def baseU (M : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 2) (Fin 2) K :=
  !![M 0 0, baseK M * baseN M / baseE M; M 1 0, baseK M * baseΔ M / baseE M]

/-- Base middle block `v₀ = [[1, -P / E], [m₃₁, 1]]`. -/
def baseV (M : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 2) (Fin 2) K :=
  !![1, -baseP M / baseE M; M 2 0, 1]

/-- Base third block `w₀ = [[1, T / K], [m₃₂, m₃₃]]`. -/
def baseW (M : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 2) (Fin 2) K :=
  !![1, baseT M / baseK M; M 2 1, M 2 2]

/-- The `T_F`-scaling action on a triple of `2 × 2` blocks. -/
def scaleTriple (e₁ e₂ f : K) (u v w : Matrix (Fin 2) (Fin 2) K) :
    Triple (Matrix (Fin 2) (Fin 2) K) :=
  (u * dg e₁ e₂, dg e₁⁻¹ 1 * v * dg 1 f, dg e₂⁻¹ f⁻¹ * w)

theorem base_mul_eq (M : Matrix (Fin 3) (Fin 3) K) (hE : baseE M ≠ 0) (hK : baseK M ≠ 0) :
    emb12 (baseU M) * emb13 (baseV M) * emb23 (baseW M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [emb12, emb13, emb23, baseU, baseV, baseW, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hE, hK] <;>
    simp only [baseN, baseΔ, baseE, baseK, baseT, baseP] <;>
    ring

theorem fwd_scaleTriple {e₁ e₂ f : K} (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) (hf : f ≠ 0)
    (u v w : Matrix (Fin 2) (Fin 2) K) :
    emb12 (scaleTriple e₁ e₂ f u v w).1 * emb13 (scaleTriple e₁ e₂ f u v w).2.1 *
      emb23 (scaleTriple e₁ e₂ f u v w).2.2 =
      emb12 u * emb13 v * emb23 w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scaleTriple, dg, emb12, emb13, emb23, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_two] <;>
    field_simp [he₁, he₂, hf]

theorem crossRatio_scaleTriple {e₁ e₂ f : K} (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) (hf : f ≠ 0)
    (u v w : Matrix (Fin 2) (Fin 2) K) :
    crossRatio (scaleTriple e₁ e₂ f u v w).1 = crossRatio u ∧
    crossRatio (scaleTriple e₁ e₂ f u v w).2.1 = crossRatio v ∧
    crossRatio (scaleTriple e₁ e₂ f u v w).2.2 = crossRatio w := by
  refine ⟨crossRatio_mul_dg u he₁ he₂, ?_, crossRatio_dg_mul w (inv_ne_zero he₂) (inv_ne_zero hf)⟩
  change crossRatio (dg e₁⁻¹ 1 * v * dg 1 f) = crossRatio v
  rw [crossRatio_mul_dg _ one_ne_zero hf, crossRatio_dg_mul _ (inv_ne_zero he₁) one_ne_zero]

theorem det_baseU (M : Matrix (Fin 3) (Fin 3) K) (hE : baseE M ≠ 0) :
    (baseU M).det = baseK M := by
  simp [baseU, Matrix.det_fin_two]
  field_simp [hE]
  simp only [baseE]
  ring

theorem det_baseV (M : Matrix (Fin 3) (Fin 3) K) (hE : baseE M ≠ 0) :
    (baseV M).det = M.det / baseE M := by
  simp [baseV, Matrix.det_fin_two, Matrix.det_fin_three]
  field_simp [hE]
  simp only [baseE, baseΔ, baseN, baseP]
  ring

theorem det_baseW (M : Matrix (Fin 3) (Fin 3) K) (hK : baseK M ≠ 0) :
    (baseW M).det = baseE M / baseK M := by
  simp [baseW, Matrix.det_fin_two]
  field_simp [hK]
  simp only [baseE, baseΔ, baseN, baseK, baseT]
  ring

theorem det_scaleTriple (e₁ e₂ f : K)
    (u v w : Matrix (Fin 2) (Fin 2) K) :
    (scaleTriple e₁ e₂ f u v w).1.det = e₁ * e₂ * u.det ∧
    (scaleTriple e₁ e₂ f u v w).2.1.det = e₁⁻¹ * f * v.det ∧
    (scaleTriple e₁ e₂ f u v w).2.2.det = e₂⁻¹ * f⁻¹ * w.det := by
  refine ⟨?_, ?_, ?_⟩
  · simp [scaleTriple, Matrix.det_mul, det_dg]; ring
  · simp [scaleTriple, Matrix.det_mul, det_dg]; ring
  · simp [scaleTriple, Matrix.det_mul, det_dg]

/-- **Exact uniqueness of `T_F`-scaling:** Every solution `(u, v, w)` to
`emb12 u * emb13 v * emb23 w = M` over a base-regular matrix `M` is uniquely of the form
`scaleTriple e₁ e₂ f (baseU M) (baseV M) (baseW M)` with `e₁, e₂, f ≠ 0`. -/
theorem eq_scaleTriple_of_fwd_eq {M : Matrix (Fin 3) (Fin 3) K}
    (h00 : M 0 0 ≠ 0) (h22 : M 2 2 ≠ 0) (hE : baseE M ≠ 0) (hK : baseK M ≠ 0)
    {u v w : Matrix (Fin 2) (Fin 2) K}
    (hM : emb12 u * emb13 v * emb23 w = M) :
    ∃ e₁ e₂ f : K, e₁ ≠ 0 ∧ e₂ ≠ 0 ∧ f ≠ 0 ∧
      (u, v, w) = scaleTriple e₁ e₂ f (baseU M) (baseV M) (baseW M) := by
  have e00 : M 0 0 = u 0 0 * v 0 0 := by
    simpa [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_three] using
      (congrFun (congrFun hM 0) 0).symm
  have e01 : M 0 1 = u 0 1 * w 0 0 + u 0 0 * v 0 1 * w 1 0 := by
    simpa [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_three] using
      (congrFun (congrFun hM 0) 1).symm
  have e02 : M 0 2 = u 0 1 * w 0 1 + u 0 0 * v 0 1 * w 1 1 := by
    simpa [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_three] using
      (congrFun (congrFun hM 0) 2).symm
  have e10 : M 1 0 = u 1 0 * v 0 0 := by
    simpa [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_three] using
      (congrFun (congrFun hM 1) 0).symm
  have e11 : M 1 1 = u 1 1 * w 0 0 + u 1 0 * v 0 1 * w 1 0 := by
    simpa [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_three] using
      (congrFun (congrFun hM 1) 1).symm
  have e12 : M 1 2 = u 1 1 * w 0 1 + u 1 0 * v 0 1 * w 1 1 := by
    simpa [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_three] using
      (congrFun (congrFun hM 1) 2).symm
  have e20 : M 2 0 = v 1 0 := by
    simpa [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_three] using
      (congrFun (congrFun hM 2) 0).symm
  have e21 : M 2 1 = v 1 1 * w 1 0 := by
    simpa [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_three] using
      (congrFun (congrFun hM 2) 1).symm
  have e22 : M 2 2 = v 1 1 * w 1 1 := by
    simpa [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_three] using
      (congrFun (congrFun hM 2) 2).symm
  have hv00 : v 0 0 ≠ 0 := fun h ↦ h00 (by rw [e00, h, mul_zero])
  have hu00 : u 0 0 ≠ 0 := fun h ↦ h00 (by rw [e00, h, zero_mul])
  have hv11 : v 1 1 ≠ 0 := fun h ↦ h22 (by rw [e22, h, zero_mul])
  have hK_eq : baseK M = (u 0 0 * u 1 1 - u 0 1 * u 1 0) * v 0 0 * w 0 0 := by
    simp only [baseK, e00, e01, e10, e11]; ring
  have hT_eq : baseT M = (u 0 0 * u 1 1 - u 0 1 * u 1 0) * v 0 0 * w 0 1 := by
    simp only [baseT, e00, e02, e10, e12]; ring
  have hN_eq : baseN M = u 0 1 * v 1 1 * (w 0 0 * w 1 1 - w 0 1 * w 1 0) := by
    simp only [baseN, e01, e02, e21, e22]; ring
  have hΔ_eq : baseΔ M = u 1 1 * v 1 1 * (w 0 0 * w 1 1 - w 0 1 * w 1 0) := by
    simp only [baseΔ, e11, e12, e21, e22]; ring
  have hE_eq : baseE M =
      (u 0 0 * u 1 1 - u 0 1 * u 1 0) * v 0 0 * v 1 1 * (w 0 0 * w 1 1 - w 0 1 * w 1 0) := by
    simp only [baseE, e00, e10, hN_eq, hΔ_eq]; ring
  have hP_eq : baseP M = -(v 0 1 * (u 0 0 * u 1 1 - u 0 1 * u 1 0) * (w 0 0 * w 1 1 - w 0 1 * w 1 0)) := by
    simp only [baseP, e01, e02, e11, e12]; ring
  have hw00 : w 0 0 ≠ 0 := fun h ↦ hK (by rw [hK_eq, h, mul_zero])
  refine ⟨(v 0 0)⁻¹, (w 0 0)⁻¹, v 1 1, inv_ne_zero hv00, inv_ne_zero hw00, hv11, ?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [scaleTriple, baseU, dg]
    · rw [e00]; field_simp [hv00]
    · field_simp [hw00, hE]; rw [hK_eq, hN_eq, hE_eq]; ring
    · rw [e10]; field_simp [hv00]
    · field_simp [hw00, hE]; rw [hK_eq, hΔ_eq, hE_eq]; ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [scaleTriple, baseV, dg]
    · field_simp [hE]; rw [hP_eq, hE_eq]; ring
    · rw [e20]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [scaleTriple, baseW, dg]
    · field_simp [hK]; rw [hT_eq, hK_eq]; ring
    · rw [e21]; field_simp [hv11]
    · rw [e22]; field_simp [hv11]

end BaseFactorization

section RatFuncVal

universe u
variable {K L : Type u} [Field K] [Field L]

/-- Shorthand for the canonical inclusion `Polynomial L →+* RatFunc L`. -/
noncomputable abbrev rfPoly (p : Polynomial L) : RatFunc L :=
  algebraMap (Polynomial L) (RatFunc L) p

theorem rfPoly_C (c : L) : rfPoly (Polynomial.C c) = RatFunc.C c := by
  simp [rfPoly, RatFunc.algebraMap_C]

theorem rfPoly_X : rfPoly (Polynomial.X : Polynomial L) = RatFunc.X := by
  simp [rfPoly, RatFunc.algebraMap_X]

theorem rfPoly_ne_zero {p : Polynomial L} (hp : p ≠ 0) : rfPoly p ≠ 0 :=
  RatFunc.algebraMap_ne_zero hp

/-- `HasVal0 f c` means `f ∈ RatFunc L` is regular at `X = 0` with value `c ∈ L`. -/
def HasVal0 (f : RatFunc L) (c : L) : Prop :=
  ∃ p q : Polynomial L, q.eval 0 ≠ 0 ∧ f = rfPoly p / rfPoly q ∧ p.eval 0 = c * q.eval 0

theorem hasVal0_C (c : L) : HasVal0 (RatFunc.C c) c :=
  ⟨Polynomial.C c, 1, by simp, by simp, by simp⟩

theorem hasVal0_zero : HasVal0 (0 : RatFunc L) 0 := by
  simpa using hasVal0_C (0 : L)

theorem hasVal0_one : HasVal0 (1 : RatFunc L) 1 := by
  simpa using hasVal0_C (1 : L)

theorem hasVal0_X : HasVal0 (RatFunc.X : RatFunc L) 0 :=
  ⟨Polynomial.X, 1, by simp, by simp, by simp⟩

theorem hasVal0_X_pow {n : ℕ} (hn : 0 < n) : HasVal0 ((RatFunc.X : RatFunc L) ^ n) 0 := by
  refine ⟨Polynomial.X ^ n, 1, by simp, by simp [rfPoly, RatFunc.algebraMap_X], ?_⟩
  simp [zero_pow (Nat.ne_of_gt hn)]

theorem hasVal0_unique {f : RatFunc L} {a b : L} (ha : HasVal0 f a) (hb : HasVal0 f b) :
    a = b := by
  obtain ⟨p₁, q₁, hq₁, hf₁, he₁⟩ := ha
  obtain ⟨p₂, q₂, hq₂, hf₂, he₂⟩ := hb
  have hq₁_ne : q₁ ≠ 0 := fun h ↦ hq₁ (by simp [h])
  have hq₂_ne : q₂ ≠ 0 := fun h ↦ hq₂ (by simp [h])
  have heq : rfPoly (p₁ * q₂) = rfPoly (p₂ * q₁) := by
    have h1 : rfPoly p₁ / rfPoly q₁ = rfPoly p₂ / rfPoly q₂ := hf₁.symm.trans hf₂
    rw [div_eq_div_iff (rfPoly_ne_zero hq₁_ne) (rfPoly_ne_zero hq₂_ne)] at h1
    simpa [rfPoly, map_mul] using h1
  have hpq : p₁ * q₂ = p₂ * q₁ := IsFractionRing.injective (Polynomial L) (RatFunc L) heq
  have hev := congrArg (Polynomial.eval 0) hpq
  simp only [Polynomial.eval_mul, he₁, he₂] at hev
  exact mul_right_cancel₀ (mul_ne_zero hq₁ hq₂) (by linear_combination hev)

theorem hasVal0_ne_zero {f : RatFunc L} {c : L} (hf : HasVal0 f c) (hc : c ≠ 0) : f ≠ 0 := by
  intro h0
  exact hc (hasVal0_unique hf (h0 ▸ hasVal0_zero))

theorem hasVal0_ne_of_ne {f g : RatFunc L} {a b : L}
    (hf : HasVal0 f a) (hg : HasVal0 g b) (hab : a ≠ b) : f ≠ g := by
  intro hfg
  exact hab (hasVal0_unique hf (hfg ▸ hg))

theorem hasVal0_neg {f : RatFunc L} {a : L} (hf : HasVal0 f a) : HasVal0 (-f) (-a) := by
  obtain ⟨p, q, hq, rfl, he⟩ := hf
  exact ⟨-p, q, hq, by simp [rfPoly, neg_div], by simp [he]⟩

theorem hasVal0_add {f g : RatFunc L} {a b : L} (hf : HasVal0 f a) (hg : HasVal0 g b) :
    HasVal0 (f + g) (a + b) := by
  obtain ⟨p₁, q₁, hq₁, rfl, he₁⟩ := hf
  obtain ⟨p₂, q₂, hq₂, rfl, he₂⟩ := hg
  have hq₁_ne : q₁ ≠ 0 := fun h ↦ hq₁ (by simp [h])
  have hq₂_ne : q₂ ≠ 0 := fun h ↦ hq₂ (by simp [h])
  refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by simp [hq₁, hq₂], ?_, ?_⟩
  · rw [div_add_div _ _ (rfPoly_ne_zero hq₁_ne) (rfPoly_ne_zero hq₂_ne)]
    simp only [rfPoly, map_add, map_mul]
    ring
  · simp [he₁, he₂]; ring

theorem hasVal0_sub {f g : RatFunc L} {a b : L} (hf : HasVal0 f a) (hg : HasVal0 g b) :
    HasVal0 (f - g) (a - b) := by
  simpa [sub_eq_add_neg] using hasVal0_add hf (hasVal0_neg hg)

theorem hasVal0_mul {f g : RatFunc L} {a b : L} (hf : HasVal0 f a) (hg : HasVal0 g b) :
    HasVal0 (f * g) (a * b) := by
  obtain ⟨p₁, q₁, hq₁, rfl, he₁⟩ := hf
  obtain ⟨p₂, q₂, hq₂, rfl, he₂⟩ := hg
  refine ⟨p₁ * p₂, q₁ * q₂, by simp [hq₁, hq₂], ?_, ?_⟩
  · rw [div_mul_div_comm]; simp only [rfPoly, map_mul]
  · simp [he₁, he₂]; ring

theorem hasVal0_inv {f : RatFunc L} {a : L} (hf : HasVal0 f a) (ha : a ≠ 0) :
    HasVal0 f⁻¹ a⁻¹ := by
  obtain ⟨p, q, hq, rfl, he⟩ := hf
  have hp0 : p.eval 0 ≠ 0 := by rw [he]; exact mul_ne_zero ha hq
  refine ⟨q, p, hp0, by rw [inv_div], ?_⟩
  field_simp [ha]
  linear_combination -he

theorem hasVal0_div {f g : RatFunc L} {a b : L} (hf : HasVal0 f a) (hg : HasVal0 g b) (hb : b ≠ 0) :
    HasVal0 (f / g) (a / b) := by
  simpa [div_eq_mul_inv] using hasVal0_mul hf (hasVal0_inv hg hb)

theorem hasVal0_pow {f : RatFunc L} {a : L} (hf : HasVal0 f a) (n : ℕ) :
    HasVal0 (f ^ n) (a ^ n) := by
  induction n with
  | zero => simpa using hasVal0_one
  | succ n ih => simpa [pow_succ] using hasVal0_mul ih hf

theorem hasVal0_zpow {f : RatFunc L} {a : L} (hf : HasVal0 f a) (ha : a ≠ 0) (v : ℤ) :
    HasVal0 (f ^ v) (a ^ v) := by
  cases v with
  | ofNat n => simpa using hasVal0_pow hf n
  | negSucc n =>
    simp only [zpow_negSucc]
    exact hasVal0_inv (hasVal0_pow hf (n + 1)) (pow_ne_zero _ ha)

/-- `HasOrdVal f k c` means `c ≠ 0` and `f = X^k * (c + O(X))` in `RatFunc L`. -/
def HasOrdVal (f : RatFunc L) (k : ℤ) (c : L) : Prop :=
  c ≠ 0 ∧ HasVal0 (f / (RatFunc.X : RatFunc L) ^ k) c

theorem hasOrdVal_C {c : L} (hc : c ≠ 0) : HasOrdVal (RatFunc.C c) 0 c :=
  ⟨hc, by simpa using hasVal0_C c⟩

theorem hasOrdVal_one : HasOrdVal (1 : RatFunc L) 0 1 := by
  simpa using hasOrdVal_C (one_ne_zero : (1 : L) ≠ 0)

theorem hasOrdVal_X : HasOrdVal (RatFunc.X : RatFunc L) 1 1 :=
  ⟨one_ne_zero, by
    rw [zpow_one, div_self (RatFunc.X_ne_zero (K := L))]
    exact hasVal0_one⟩

theorem hasOrdVal_X_zpow (k : ℤ) : HasOrdVal ((RatFunc.X : RatFunc L) ^ k) k 1 :=
  ⟨one_ne_zero, by
    rw [div_self (zpow_ne_zero k (RatFunc.X_ne_zero (K := L)))]
    exact hasVal0_one⟩

theorem hasOrdVal_X_zpow_mul_C (k : ℤ) {c : L} (hc : c ≠ 0) :
    HasOrdVal ((RatFunc.X : RatFunc L) ^ k * RatFunc.C c) k c :=
  ⟨hc, by
    rw [mul_div_cancel_left₀ _ (zpow_ne_zero k (RatFunc.X_ne_zero (K := L)))]
    exact hasVal0_C c⟩

theorem hasOrdVal_ne_zero {f : RatFunc L} {k : ℤ} {c : L} (h : HasOrdVal f k c) : f ≠ 0 := by
  intro hf0
  have h2 := h.2
  rw [hf0, zero_div] at h2
  exact h.1 (hasVal0_unique h2 hasVal0_zero)

theorem hasOrdVal_neg {f : RatFunc L} {k : ℤ} {c : L} (h : HasOrdVal f k c) :
    HasOrdVal (-f) k (-c) :=
  ⟨neg_ne_zero.mpr h.1, by simpa [neg_div] using hasVal0_neg h.2⟩

theorem hasOrdVal_mul {f g : RatFunc L} {k₁ k₂ : ℤ} {c₁ c₂ : L}
    (hf : HasOrdVal f k₁ c₁) (hg : HasOrdVal g k₂ c₂) :
    HasOrdVal (f * g) (k₁ + k₂) (c₁ * c₂) := by
  refine ⟨mul_ne_zero hf.1 hg.1, ?_⟩
  have hEq : (f * g) / (RatFunc.X : RatFunc L) ^ (k₁ + k₂) =
      (f / RatFunc.X ^ k₁) * (g / RatFunc.X ^ k₂) := by
    rw [zpow_add₀ (RatFunc.X_ne_zero (K := L)), div_mul_div_comm]
  rw [hEq]
  exact hasVal0_mul hf.2 hg.2

theorem hasOrdVal_inv {f : RatFunc L} {k : ℤ} {c : L} (hf : HasOrdVal f k c) :
    HasOrdVal f⁻¹ (-k) c⁻¹ := by
  refine ⟨inv_ne_zero hf.1, ?_⟩
  have hEq : f⁻¹ / (RatFunc.X : RatFunc L) ^ (-k) = (f / RatFunc.X ^ k)⁻¹ := by
    rw [zpow_neg, inv_div, div_inv_eq_mul, inv_mul_eq_div]
  rw [hEq]
  exact hasVal0_inv hf.2 hf.1

theorem hasOrdVal_div {f g : RatFunc L} {k₁ k₂ : ℤ} {c₁ c₂ : L}
    (hf : HasOrdVal f k₁ c₁) (hg : HasOrdVal g k₂ c₂) :
    HasOrdVal (f / g) (k₁ - k₂) (c₁ / c₂) := by
  simpa [div_eq_mul_inv, sub_eq_add_neg] using hasOrdVal_mul hf (hasOrdVal_inv hg)

theorem hasOrdVal_zpow {f : RatFunc L} {k : ℤ} {c : L} (hf : HasOrdVal f k c) (v : ℤ) :
    HasOrdVal (f ^ v) (k * v) (c ^ v) := by
  refine ⟨zpow_ne_zero v hf.1, ?_⟩
  have hEq : f ^ v / (RatFunc.X : RatFunc L) ^ (k * v) = (f / RatFunc.X ^ k) ^ v := by
    rw [div_zpow, zpow_mul]
  rw [hEq]
  exact hasVal0_zpow hf.2 hf.1 v

theorem hasOrdVal_add_eq {f g : RatFunc L} {k : ℤ} {c₁ c₂ : L}
    (hf : HasOrdVal f k c₁) (hg : HasOrdVal g k c₂) (hne : c₁ + c₂ ≠ 0) :
    HasOrdVal (f + g) k (c₁ + c₂) := by
  refine ⟨hne, ?_⟩
  rw [add_div]
  exact hasVal0_add hf.2 hg.2

theorem hasOrdVal_sub_eq {f g : RatFunc L} {k : ℤ} {c₁ c₂ : L}
    (hf : HasOrdVal f k c₁) (hg : HasOrdVal g k c₂) (hne : c₁ - c₂ ≠ 0) :
    HasOrdVal (f - g) k (c₁ - c₂) := by
  simpa [sub_eq_add_neg] using hasOrdVal_add_eq hf (hasOrdVal_neg hg) (by simpa [sub_eq_add_neg] using hne)

theorem hasOrdVal_add_lt {f g : RatFunc L} {k₁ k₂ : ℤ} {c₁ c₂ : L}
    (hf : HasOrdVal f k₁ c₁) (hg : HasOrdVal g k₂ c₂) (hlt : k₁ < k₂) :
    HasOrdVal (f + g) k₁ c₁ := by
  refine ⟨hf.1, ?_⟩
  set d : ℕ := (k₂ - k₁).toNat
  have hd_pos : 0 < d := by omega
  have hk₂ : k₂ = k₁ + (d : ℤ) := by omega
  have hXne : (RatFunc.X : RatFunc L) ≠ 0 := RatFunc.X_ne_zero
  have hEq : (f + g) / (RatFunc.X : RatFunc L) ^ k₁ =
      f / RatFunc.X ^ k₁ + (g / RatFunc.X ^ k₂) * RatFunc.X ^ d := by
    rw [add_div]
    congr 1
    rw [hk₂, zpow_add₀ hXne, zpow_natCast]
    have h1 : (RatFunc.X : RatFunc L) ^ k₁ ≠ 0 := zpow_ne_zero k₁ hXne
    have h2 : (RatFunc.X : RatFunc L) ^ d ≠ 0 := pow_ne_zero d hXne
    field_simp [h1, h2]
  rw [hEq]
  simpa using hasVal0_add hf.2 (hasVal0_mul hg.2 (hasVal0_X_pow hd_pos))

theorem hasOrdVal_add_gt {f g : RatFunc L} {k₁ k₂ : ℤ} {c₁ c₂ : L}
    (hf : HasOrdVal f k₁ c₁) (hg : HasOrdVal g k₂ c₂) (hgt : k₂ < k₁) :
    HasOrdVal (f + g) k₂ c₂ := by
  rw [add_comm]
  exact hasOrdVal_add_lt hg hf hgt

theorem hasOrdVal_sub_lt {f g : RatFunc L} {k₁ k₂ : ℤ} {c₁ c₂ : L}
    (hf : HasOrdVal f k₁ c₁) (hg : HasOrdVal g k₂ c₂) (hlt : k₁ < k₂) :
    HasOrdVal (f - g) k₁ c₁ := by
  rw [sub_eq_add_neg]
  exact hasOrdVal_add_lt hf (hasOrdVal_neg hg) hlt

theorem hasOrdVal_sub_gt {f g : RatFunc L} {k₁ k₂ : ℤ} {c₁ c₂ : L}
    (hf : HasOrdVal f k₁ c₁) (hg : HasOrdVal g k₂ c₂) (hgt : k₂ < k₁) :
    HasOrdVal (f - g) k₂ (-c₂) := by
  rw [sub_eq_add_neg]
  exact hasOrdVal_add_gt hf (hasOrdVal_neg hg) hgt

theorem hasOrdVal_unique {f : RatFunc L} {k₁ k₂ : ℤ} {c₁ c₂ : L}
    (h₁ : HasOrdVal f k₁ c₁) (h₂ : HasOrdVal f k₂ c₂) : k₁ = k₂ ∧ c₁ = c₂ := by
  have hXne : (RatFunc.X : RatFunc L) ≠ 0 := RatFunc.X_ne_zero
  by_cases hlt : k₁ < k₂
  · exfalso
    set d : ℕ := (k₂ - k₁).toNat
    have hd_pos : 0 < d := by omega
    have hk₂ : k₂ = k₁ + (d : ℤ) := by omega
    have hEq : f / (RatFunc.X : RatFunc L) ^ k₁ = (f / RatFunc.X ^ k₂) * RatFunc.X ^ d := by
      rw [hk₂, zpow_add₀ hXne, zpow_natCast]
      have ha : (RatFunc.X : RatFunc L) ^ k₁ ≠ 0 := zpow_ne_zero k₁ hXne
      have hb : (RatFunc.X : RatFunc L) ^ d ≠ 0 := pow_ne_zero d hXne
      field_simp [ha, hb]
    have h0 : HasVal0 (f / (RatFunc.X : RatFunc L) ^ k₁) 0 := by
      rw [hEq]
      simpa using hasVal0_mul h₂.2 (hasVal0_X_pow hd_pos)
    exact h₁.1 (hasVal0_unique h₁.2 h0)
  · by_cases hgt : k₂ < k₁
    · exfalso
      set d : ℕ := (k₁ - k₂).toNat
      have hd_pos : 0 < d := by omega
      have hk₁ : k₁ = k₂ + (d : ℤ) := by omega
      have hEq : f / (RatFunc.X : RatFunc L) ^ k₂ = (f / RatFunc.X ^ k₁) * RatFunc.X ^ d := by
        rw [hk₁, zpow_add₀ hXne, zpow_natCast]
        have ha : (RatFunc.X : RatFunc L) ^ k₂ ≠ 0 := zpow_ne_zero k₂ hXne
        have hb : (RatFunc.X : RatFunc L) ^ d ≠ 0 := pow_ne_zero d hXne
        field_simp [ha, hb]
      have h0 : HasVal0 (f / (RatFunc.X : RatFunc L) ^ k₂) 0 := by
        rw [hEq]
        simpa using hasVal0_mul h₁.2 (hasVal0_X_pow hd_pos)
      exact h₂.1 (hasVal0_unique h₂.2 h0)
    · have hk : k₁ = k₂ := by omega
      subst hk
      exact ⟨rfl, hasVal0_unique h₁.2 h₂.2⟩

theorem hasOrdVal_ne_of_ord_ne {f g : RatFunc L} {k₁ k₂ : ℤ} {c₁ c₂ : L}
    (hf : HasOrdVal f k₁ c₁) (hg : HasOrdVal g k₂ c₂) (hne : k₁ ≠ k₂) : f ≠ g := by
  intro hfg
  exact hne (hasOrdVal_unique hf (hfg ▸ hg)).1

theorem hasOrdVal_ne_of_val_ne {f g : RatFunc L} {k : ℤ} {c₁ c₂ : L}
    (hf : HasOrdVal f k c₁) (hg : HasOrdVal g k c₂) (hne : c₁ ≠ c₂) : f ≠ g := by
  intro hfg
  exact hne (hasOrdVal_unique hf (hfg ▸ hg)).2

/-! ### Laurent decomposition at `0` for every nonzero `F : RatFunc K` and substitution -/

theorem poly_factor_X_pow {p : Polynomial K} (hp : p ≠ 0) :
    ∃ (n : ℕ) (r : Polynomial K), r.eval 0 ≠ 0 ∧ p = Polynomial.X ^ n * r := by
  let n := p.natTrailingDegree
  have hdvd : Polynomial.X ^ n ∣ p := Polynomial.X_pow_dvd_iff.mpr fun d hd ↦
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  obtain ⟨r, hr⟩ := hdvd
  refine ⟨n, r, ?_, hr⟩
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  have hn_nz : p.coeff n ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp
  have hc : p.coeff n = r.coeff 0 := by
    rw [hr]
    simpa using Polynomial.coeff_X_pow_mul r n 0
  rwa [← hc]

/-- Every nonzero rational function `F : RatFunc K` has an exact Laurent leading term `c * X^v`
at `0` with `v : ℤ` and `c : K` nonzero. -/
theorem ratFunc_exists_hasOrdVal {F : RatFunc K} (hF : F ≠ 0) :
    ∃ (v : ℤ) (c : K), HasOrdVal F v c := by
  have hnum : F.num ≠ 0 := fun h ↦ hF (by rw [← RatFunc.num_div_denom F, h, map_zero, zero_div])
  have hden : F.denom ≠ 0 := RatFunc.denom_ne_zero F
  obtain ⟨m, r₁, hr₁, hnum_eq⟩ := poly_factor_X_pow hnum
  obtain ⟨n, r₂, hr₂, hden_eq⟩ := poly_factor_X_pow hden
  refine ⟨(m : ℤ) - (n : ℤ), r₁.eval 0 / r₂.eval 0, div_ne_zero hr₁ hr₂, ?_⟩
  refine ⟨r₁, r₂, hr₂, ?_, by field_simp [hr₂]⟩
  have hF_eq : F = rfPoly F.num / rfPoly F.denom := (RatFunc.num_div_denom F).symm
  rw [hF_eq, hnum_eq, hden_eq]
  simp only [rfPoly, map_mul, map_pow, RatFunc.algebraMap_X]
  have hXne : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  rw [zpow_sub₀ hXne, zpow_natCast, zpow_natCast]
  have hXm : (RatFunc.X : RatFunc K) ^ m ≠ 0 := pow_ne_zero m hXne
  have hXn : (RatFunc.X : RatFunc K) ^ n ≠ 0 := pow_ne_zero n hXne
  have hr₂_ne : rfPoly r₂ ≠ 0 := rfPoly_ne_zero (fun h ↦ hr₂ (by simp [h]))
  field_simp [hXm, hXn, hr₂_ne]

/-- Evaluating a polynomial `p : Polynomial K` at `r : RatFunc L` with positive valuation `m > 0`
gives `HasVal0 (p.eval₂ (RatFunc.C.comp ι) r) (ι (p.eval 0))`. -/
theorem hasVal0_eval₂_poly (ι : K →+* L) (p : Polynomial K) {r : RatFunc L}
    {m : ℤ} {a : L} (hm : 0 < m) (hr : HasOrdVal r m a) :
    HasVal0 (p.eval₂ (RatFunc.C.comp ι) r) (ι (p.eval 0)) := by
  have hr0 : HasVal0 r 0 := by
    set d : ℕ := m.toNat
    have hd : 0 < d := by omega
    have hmd : m = (d : ℤ) := by omega
    have hEq : r = (r / (RatFunc.X : RatFunc L) ^ m) * RatFunc.X ^ d := by
      rw [hmd, zpow_natCast, div_mul_cancel₀ _ (pow_ne_zero d (RatFunc.X_ne_zero (K := L)))]
    rw [hEq]
    simpa using hasVal0_mul hr.2 (hasVal0_X_pow hd)
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [Polynomial.eval₂_add, Polynomial.eval_add, map_add]
    exact hasVal0_add ih₁ ih₂
  | monomial n c =>
    simp only [Polynomial.eval₂_monomial, Polynomial.eval_monomial, RingHom.comp_apply]
    cases n with
    | zero => simpa using hasVal0_C (ι c)
    | succ n =>
      simpa [zero_pow (Nat.succ_ne_zero n)] using
        hasVal0_mul (hasVal0_C (ι c)) (hasVal0_pow hr0 (n + 1))

/-- **Substitution of positive-valuation `r : RatFunc L` into ANY nonzero `F : RatFunc K`:**
If `HasOrdVal F v c` and `HasOrdVal r m a` with `m > 0`, then:
1. `(F.denom).eval₂ (RatFunc.C.comp ι) r ≠ 0` (no pole at `r`), and
2. `HasOrdVal (RatFunc.eval (RatFunc.C.comp ι) r F) (v * m) (ι c * a ^ v)`. -/
theorem hasOrdVal_eval_ratFunc (ι : K →+* L) {F : RatFunc K} {v : ℤ} {c : K}
    (hF : HasOrdVal F v c) {r : RatFunc L} {m : ℤ} {a : L}
    (hm : 0 < m) (hr : HasOrdVal r m a) :
    (F.denom).eval₂ (RatFunc.C.comp ι) r ≠ 0 ∧
    HasOrdVal (RatFunc.eval (RatFunc.C.comp ι) r F) (v * m) (ι c * a ^ v) := by
  have hF_ne : F ≠ 0 := hasOrdVal_ne_zero hF
  have hnum : F.num ≠ 0 := fun h ↦ hF_ne (by rw [← RatFunc.num_div_denom F, h, map_zero, zero_div])
  have hden : F.denom ≠ 0 := RatFunc.denom_ne_zero F
  obtain ⟨m₁, r₁, hr₁, hnum_eq⟩ := poly_factor_X_pow hnum
  obtain ⟨m₂, r₂, hr₂, hden_eq⟩ := poly_factor_X_pow hden
  have hF_ord : HasOrdVal F ((m₁ : ℤ) - (m₂ : ℤ)) (r₁.eval 0 / r₂.eval 0) := by
    refine ⟨div_ne_zero hr₁ hr₂, r₁, r₂, hr₂, ?_, by field_simp [hr₂]⟩
    have hF_eq : F = rfPoly F.num / rfPoly F.denom := (RatFunc.num_div_denom F).symm
    rw [hF_eq, hnum_eq, hden_eq]
    simp only [rfPoly, map_mul, map_pow, RatFunc.algebraMap_X]
    have hXne : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
    rw [zpow_sub₀ hXne, zpow_natCast, zpow_natCast]
    have hXm₁ : (RatFunc.X : RatFunc K) ^ m₁ ≠ 0 := pow_ne_zero m₁ hXne
    have hXm₂ : (RatFunc.X : RatFunc K) ^ m₂ ≠ 0 := pow_ne_zero m₂ hXne
    have hr₂_ne : rfPoly r₂ ≠ 0 := rfPoly_ne_zero (fun h ↦ hr₂ (by simp [h]))
    field_simp [hXm₁, hXm₂, hr₂_ne]
  obtain ⟨hv_eq, hc_eq⟩ := hasOrdVal_unique hF hF_ord
  have hr₁_val : HasOrdVal (r₁.eval₂ (RatFunc.C.comp ι) r) 0 (ι (r₁.eval 0)) :=
    ⟨(map_ne_zero_iff ι ι.injective).mpr hr₁, by simpa using hasVal0_eval₂_poly ι r₁ hm hr⟩
  have hr₂_val : HasOrdVal (r₂.eval₂ (RatFunc.C.comp ι) r) 0 (ι (r₂.eval 0)) :=
    ⟨(map_ne_zero_iff ι ι.injective).mpr hr₂, by simpa using hasVal0_eval₂_poly ι r₂ hm hr⟩
  have hnum_eval : HasOrdVal (F.num.eval₂ (RatFunc.C.comp ι) r) (m * (m₁ : ℤ))
      (a ^ (m₁ : ℤ) * ι (r₁.eval 0)) := by
    rw [hnum_eq, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    simpa [zpow_natCast] using hasOrdVal_mul (hasOrdVal_zpow hr (m₁ : ℤ)) hr₁_val
  have hden_eval : HasOrdVal (F.denom.eval₂ (RatFunc.C.comp ι) r) (m * (m₂ : ℤ))
      (a ^ (m₂ : ℤ) * ι (r₂.eval 0)) := by
    rw [hden_eq, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    simpa [zpow_natCast] using hasOrdVal_mul (hasOrdVal_zpow hr (m₂ : ℤ)) hr₂_val
  refine ⟨hasOrdVal_ne_zero hden_eval, ?_⟩
  rw [RatFunc.eval]
  have hdiv := hasOrdVal_div hnum_eval hden_eval
  have hexp : m * (m₁ : ℤ) - m * (m₂ : ℤ) = v * m := by rw [hv_eq]; ring
  have hcoeff : a ^ (m₁ : ℤ) * ι (r₁.eval 0) / (a ^ (m₂ : ℤ) * ι (r₂.eval 0)) = ι c * a ^ v := by
    rw [hc_eq, hv_eq, map_div₀, zpow_sub₀ hr.1]
    have ha₂ : a ^ (m₂ : ℤ) ≠ 0 := zpow_ne_zero _ hr.1
    have hr₂' : ι (r₂.eval 0) ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hr₂
    field_simp [ha₂, hr₂']
  rwa [hexp, hcoeff] at hdiv

end RatFuncVal

end IntegrableSystems.Simplex.ThreeFold
