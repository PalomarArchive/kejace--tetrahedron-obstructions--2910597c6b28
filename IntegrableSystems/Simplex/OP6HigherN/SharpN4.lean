module

public import IntegrableSystems.Simplex.OP6HigherN.PeelOmega
public import IntegrableSystems.Simplex.YBSubquotient.FourSimplexInstance

/-!
# Sharpness of the global gauge locus at `N = 4`: codimension-2 threshold and cross-block obstruction

For `N = 3`, `Omega3Peel` recovers `GaugeClass.Omega6` (6 codimension-1 diagonal conditions),
and `GaugeClass2/Sharp.lean` proves that those codimension-1 conditions are necessary.

This file proves that **at `N = 4`, the geometry of the sharp global gauge locus changes
fundamentally** — establishing the strict chain `OmegaN ⊊ OmegaNPeel ⊊ Omega4Sharp` and proving
that `Omega4Sharp` is **not** a product of single-block conditions:

1. **Exact codimension-2 threshold on edge `(0, 2)` (`fibreIsOrbit4_of_codim2`,
   `fibreIsOrbit4_iff_edge02Codim2`):**
   - Unlike `N = 3`, NO single diagonal condition `s (0, 2) t₀₁₂ t₀₁₂ ≠ 0` or
     `(s (0, 2))⁻¹ t₀₁₂ t₀₁₂ ≠ 0` is necessary for `FibreIsOrbitN 4 s`!
   - When `s (0, 3)` has nonzero diagonal and inverse-diagonal entries at `t₀₂₃` and `t₀₃₄` and
     the tail `edgesFrom 4 1` satisfies `OmegaNPeel`'s `bc`-conditions, `FibreIsOrbitN 4 s` holds
     **if and only if** `s (0, 2)` satisfies the four **codimension-2** conditions `Edge02Codim2`:
     * `¬ (s e02 t012 t012 = 0 ∧ s e02 t012 t024 = 0)`
     * `¬ (s e02 t012 t012 = 0 ∧ s e02 t012 t023 = 0)`
     * `¬ ((s e02)⁻¹ t012 t012 = 0 ∧ (s e02)⁻¹ t024 t012 = 0)`
     * `¬ ((s e02)⁻¹ t012 t012 = 0 ∧ (s e02)⁻¹ t023 t012 = 0)`
   - Necessity of all four codimension-2 conditions holds **unconditionally for every `GoodN`
     tuple** (all 9 other blocks completely arbitrary!), via explicit 3-factor unipotent moves on
     the faces `{(0,1), (0,2), (0,3)}` and `{(0,1), (0,2), (0,4)}`
     (`not_fibreIsOrbit4_of_e02_row0_col1`, `_row0_col2`, `_col1_row0`, `_col2_row0`).
2. **Strict non-sharpness of `OmegaNPeel` at `N = 4` (`exists_fibreIsOrbit4_not_omegaNPeel`):**
   - Over EVERY field `K`, placing `B = [[0, 1, 1], [1, 1, 1], [1, 1, 0]]` on `(0, 2)` and `1`
     on the other 9 edges gives a tuple `s₀` with `FibreIsOrbitN 4 s₀` and `¬ OmegaNPeel s₀`
     (since `s₀ (0, 2) t₀₁₂ t₀₁₂ = 0`).
3. **Cross-block non-factorizability of `Omega4Sharp` (`not_fibreIsOrbit4_cross_block_02_03`):**
   - Over every field `K` with `(2 : K) ≠ 0`, placing `B = [[0, 1, 1], [1, 1, 1], [1, 1, 0]]` on
     `(0, 2)`, `C = [[1, 1, 1], [1, 0, 1], [1, 1, 0]]` on `(0, 3)`, and `1` on the other 8 edges
     gives a `GoodN` tuple satisfying `Edge02Codim2` (no single block has any codimension-2
     degeneracy: only `B₀₀ = 0` and `C₂₂ = 0`), yet admitting an explicit non-torus invertible
     4-factor deformation with the exact same 10-factor canonical product (`¬ FibreIsOrbitN 4 s`).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.OP6HigherN

open Matrix IntegrableSystems.Simplex.NSimplex IntegrableSystems.Simplex.GaugeClass3.NGauge
open IntegrableSystems.Simplex.GaugeClass4.NGlobal
open IntegrableSystems.Simplex.YBSubquotient.FourSimplexInstance (blockEmbed4 supported_blockEmbed4
  blockEmbed4_mul blockEmbed4_one triPos triOfEdge triPos_triOfEdge triOfEdge_triPos
  triPos_isSome_iff)

variable {K : Type*} [Field K]

/-- The fibre of the canonical `N`-simplex product through `s`, on supported invertible tuples
(`GoodN`), is a single orbit of the triangle torus `TGauge N K`. -/
def FibreIsOrbitN (N : ℕ) (s : Edge N → Matrix (Tri N) (Tri N) K) : Prop :=
  ∀ s' : Edge N → Matrix (Tri N) (Tri N) K, GoodN s' →
    tupleProduct blockProj s' = tupleProduct blockProj s → ∃ g : TGauge N K, s' = tact g s

theorem fibreIsOrbitN_of_omegaNPeel {N : ℕ} {s : Edge N → Matrix (Tri N) (Tri N) K}
    (hs : OmegaNPeel s) : FibreIsOrbitN N s :=
  fun _ hs' hp ↦ gaugeLemmaOn_torus_peel s _ hs hs' hp

/-! ### Explicit edges and triangles of `K₅` (`N = 4`) -/

def e01 : Edge 4 := ⟨(0, 1), by decide⟩
def e02 : Edge 4 := ⟨(0, 2), by decide⟩
def e03 : Edge 4 := ⟨(0, 3), by decide⟩
def e04 : Edge 4 := ⟨(0, 4), by decide⟩

def t012 : Tri 4 := ⟨(0, 1, 2), by decide, by decide⟩
def t013 : Tri 4 := ⟨(0, 1, 3), by decide, by decide⟩
def t014 : Tri 4 := ⟨(0, 1, 4), by decide, by decide⟩
def t023 : Tri 4 := ⟨(0, 2, 3), by decide, by decide⟩
def t024 : Tri 4 := ⟨(0, 2, 4), by decide, by decide⟩
def t034 : Tri 4 := ⟨(0, 3, 4), by decide, by decide⟩

/-- The four exact codimension-2 nondegeneracy conditions on edge `(0, 2)` at `N = 4`. -/
def Edge02Codim2 (s : Edge 4 → Matrix (Tri 4) (Tri 4) K) : Prop :=
  ¬ (s e02 t012 t012 = 0 ∧ s e02 t012 t024 = 0) ∧
  ¬ (s e02 t012 t012 = 0 ∧ s e02 t012 t023 = 0) ∧
  ¬ ((s e02)⁻¹ t012 t012 = 0 ∧ (s e02)⁻¹ t024 t012 = 0) ∧
  ¬ ((s e02)⁻¹ t012 t012 = 0 ∧ (s e02)⁻¹ t023 t012 = 0)

/-- The sufficient background conditions on `s (0, 3)` and the tail `edgesFrom 4 1` under which
`FibreIsOrbitN 4 s ↔ Edge02Codim2 s`. -/
structure Star0Background (s : Edge 4 → Matrix (Tri 4) (Tri 4) K) : Prop where
  good : GoodN s
  e03_023 : s e03 t023 t023 ≠ 0
  e03_023_inv : (s e03)⁻¹ t023 t023 ≠ 0
  e03_034 : s e03 t034 t034 ≠ 0
  e03_034_inv : (s e03)⁻¹ t034 t034 ≠ 0
  tail_ac : ∀ t : Tri 4, 1 ≤ t.1.1.val → t.1.2.2.val < 4 → s t.ac t t ≠ 0 ∧ (s t.ac)⁻¹ t t ≠ 0
  tail_bc : ∀ t : Tri 4, ¬ (t.1.2.1.val + 1 = 4 ∧ t.1.2.2.val = 4) →
    s t.bc t t ≠ 0 ∧ (s t.bc)⁻¹ t t ≠ 0

/-! ### Helper lemmas for elementary transvections and `e01` torus cancellation -/

/-- The elementary transvection `1 + c · E_{p, q}` on `Tri 4` (for `p ≠ q`). -/
def transv (p q : Tri 4) (c : K) : Matrix (Tri 4) (Tri 4) K :=
  Matrix.of fun i j ↦ (1 : Matrix (Tri 4) (Tri 4) K) i j + if i = p ∧ j = q then c else 0

theorem transv_mul_neg {p q : Tri 4} (hpq : p ≠ q) (c : K) :
    transv p q c * transv p q (-c) = 1 := by
  ext i j
  simp only [transv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  have hsum : ∑ k : Tri 4,
      ((if i = k then (1 : K) else 0) + if i = p ∧ k = q then c else 0) *
      ((if k = j then (1 : K) else 0) + if k = p ∧ j = q then -c else 0) =
      (if i = j then (1 : K) else 0) := by
    simp only [add_mul, mul_add, Finset.sum_add_distrib]
    have s1 : ∑ k : Tri 4, (if i = k then (1 : K) else 0) * (if k = j then 1 else 0) =
        if i = j then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    have s2 : ∑ k : Tri 4, (if i = k then (1 : K) else 0) * (if k = p ∧ j = q then -c else 0) =
        if i = p ∧ j = q then -c else 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    have s3 : ∑ k : Tri 4, (if i = p ∧ k = q then c else 0) * (if k = j then (1 : K) else 0) =
        if i = p ∧ j = q then c else 0 := by
      rw [Finset.sum_eq_single q]
      · by_cases hj : q = j
        · subst hj; simp
        · simp [hj, Ne.symm hj]
      · intro k _ hk; simp [hk]
      · simp
    have s4 : ∑ k : Tri 4,
        (if i = p ∧ k = q then c else 0) * (if k = p ∧ j = q then -c else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = q
      · subst hk; simp [hpq.symm]
      · simp [hk]
    rw [s1, s2, s3, s4]
    split_ifs <;> ring
  exact hsum

theorem transv_det_ne_zero {p q : Tri 4} (hpq : p ≠ q) (c : K) :
    (transv p q c).det ≠ 0 := by
  intro h
  have h1 := congrArg Matrix.det (transv_mul_neg hpq c)
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

theorem transv_supported {e : Edge 4} {p q : Tri 4} (hp : Contains e p) (hq : Contains e q)
    (c : K) : Supported e (transv p q c) := by
  intro i j hij
  simp only [transv, Matrix.of_apply]
  have hnot : ¬ (i = p ∧ j = q) := fun ⟨hi, hj⟩ ↦ hij ⟨hi ▸ hp, hj ▸ hq⟩
  simp [hnot]

/-- On `e01 = (0, 1)`, `lmul g e01 = 1` for every torus element `g`, because `(0, 1)` is always
the first edge `t.ab` of every triangle containing it. -/
theorem lmul_e01 (g : TGauge 4 K) : lmul g e01 = 1 := by
  funext t
  have h1 : e01 ≠ t.ac := by revert t; decide
  have h2 : e01 ≠ t.bc := by revert t; decide
  simp [lmul, h1, h2]

/-- If `s' e01 = s e01 * N` where `N` has a nonzero off-diagonal entry and `s e01` is invertible,
then `s'` does NOT lie in the triangle-torus orbit of `s`. -/
theorem not_in_torus_orbit_of_e01_mul {s s' : Edge 4 → Matrix (Tri 4) (Tri 4) K}
    (hs0 : (s e01).det ≠ 0) {N : Matrix (Tri 4) (Tri 4) K}
    (h0 : s' e01 = s e01 * N) {p q : Tri 4} (hpq : p ≠ q) (hN : N p q ≠ 0) :
    ¬ ∃ g : TGauge 4 K, s' = tact g s := by
  rintro ⟨g, hg⟩
  have h1 : s e01 * N = s e01 * dgU (rmul g e01) := by
    have := congrFun hg e01
    rw [h0, tact, lmul_e01, dgU_one, one_mul] at this
    exact this
  have hNdg : N = dgU (rmul g e01) :=
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hs0)).mul_left_cancel h1
  have h0' := congrFun (congrFun hNdg p) q
  simp [dgU, hpq] at h0'
  exact hN h0'

/-! ### Necessity of all four codimension-2 conditions on `(0, 2)` (every `GoodN` tuple) -/

private theorem contains_e01_iff : ∀ t : Tri 4, Contains e01 t ↔ t = t012 ∨ t = t013 ∨ t = t014 := by
  decide

private theorem contains_e02_iff : ∀ t : Tri 4, Contains e02 t ↔ t = t012 ∨ t = t023 ∨ t = t024 := by
  decide

private theorem contains_e03_iff : ∀ t : Tri 4, Contains e03 t ↔ t = t013 ∨ t = t023 ∨ t = t034 := by
  decide

private theorem contains_e04_iff : ∀ t : Tri 4, Contains e04 t ↔ t = t014 ∨ t = t024 ∨ t = t034 := by
  decide

private theorem allEdges_four_eq :
    allEdges 4 = e01 :: e02 :: e03 :: e04 :: edgesFrom 4 1 := by
  decide

private theorem transv_left_mul {p q : Tri 4} (c : K) (M : Matrix (Tri 4) (Tri 4) K) (i j : Tri 4) :
    (transv p q c * M) i j = M i j + if i = p then c * M q j else 0 := by
  simp only [transv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, add_mul,
    Finset.sum_add_distrib]
  have s1 : ∑ k : Tri 4, (if i = k then (1 : K) else 0) * M k j = M i j := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  have s2 : ∑ k : Tri 4, (if i = p ∧ k = q then c else 0) * M k j =
      if i = p then c * M q j else 0 := by
    rw [Finset.sum_eq_single q]
    · by_cases hi : i = p <;> simp [hi]
    · intro k _ hk; simp [hk]
    · simp
  rw [s1, s2]

private theorem transv_right_mul {p q : Tri 4} (c : K) (M : Matrix (Tri 4) (Tri 4) K) (i j : Tri 4) :
    (M * transv p q c) i j = M i j + if j = q then M i p * c else 0 := by
  simp only [transv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, mul_add,
    Finset.sum_add_distrib]
  have s1 : ∑ k : Tri 4, M i k * (if k = j then (1 : K) else 0) = M i j := by
    rw [Finset.sum_eq_single j] <;> simp +contextual
  have s2 : ∑ k : Tri 4, M i k * (if k = p ∧ j = q then c else 0) =
      if j = q then M i p * c else 0 := by
    rw [Finset.sum_eq_single p]
    · by_cases hj : j = q <;> simp [hj]
    · intro k _ hk; simp [hk]
    · simp
  rw [s1, s2]

/-- Passing `transv t013 t012 (-1)` through `B` (supported on `e02`) when `B t012 t012 = 0` and
`B t012 t024 = 0`. -/
private theorem move_e02_row0_col1 {B : Matrix (Tri 4) (Tri 4) K} (hB : Supported e02 B)
    (h00 : B t012 t012 = 0) (h02 : B t012 t024 = 0) :
    transv t013 t012 (-1) * B * transv t013 t023 (B t012 t023) = B := by
  ext i j
  rw [transv_right_mul, transv_left_mul, transv_left_mul]
  have h13_ne : ¬ Contains e02 t013 := by decide
  have hB13 : ∀ k, B t013 k = (1 : Matrix (Tri 4) (Tri 4) K) t013 k :=
    fun k ↦ hB t013 k fun h ↦ h13_ne h.1
  have hrow0 : ∀ k, k ≠ t023 → B t012 k = 0 := by
    intro k hk
    by_cases hck : Contains e02 k
    · rcases (contains_e02_iff k).1 hck with rfl | rfl | rfl
      · exact h00
      · exact absurd rfl hk
      · exact h02
    · rw [hB t012 k fun h ↦ hck h.2, Matrix.one_apply_ne]
      intro heq; subst heq; exact hck (by decide)
  by_cases hi : i = t013
  · subst hi
    by_cases hj : j = t023
    · subst hj
      simp [hB13, hrow0 t013 (by decide)]
    · simp [hj, hrow0 j hj]
  · by_cases hj : j = t023
    · subst hj
      have hB_i13 : B i t013 = 0 := by
        rw [hB i t013 fun h ↦ h13_ne h.2, Matrix.one_apply_ne hi]
      simp [hi, hB_i13]
    · simp [hi, hj]

/-- Passing `transv t014 t012 (-1)` through `B` (supported on `e02`) when `B t012 t012 = 0` and
`B t012 t023 = 0`. -/
private theorem move_e02_row0_col2 {B : Matrix (Tri 4) (Tri 4) K} (hB : Supported e02 B)
    (h00 : B t012 t012 = 0) (h01 : B t012 t023 = 0) :
    transv t014 t012 (-1) * B * transv t014 t024 (B t012 t024) = B := by
  ext i j
  rw [transv_right_mul, transv_left_mul, transv_left_mul]
  have h14_ne : ¬ Contains e02 t014 := by decide
  have hB14 : ∀ k, B t014 k = (1 : Matrix (Tri 4) (Tri 4) K) t014 k :=
    fun k ↦ hB t014 k fun h ↦ h14_ne h.1
  have hrow0 : ∀ k, k ≠ t024 → B t012 k = 0 := by
    intro k hk
    by_cases hck : Contains e02 k
    · rcases (contains_e02_iff k).1 hck with rfl | rfl | rfl
      · exact h00
      · exact h01
      · exact absurd rfl hk
    · rw [hB t012 k fun h ↦ hck h.2, Matrix.one_apply_ne]
      intro heq; subst heq; exact hck (by decide)
  by_cases hi : i = t014
  · subst hi
    by_cases hj : j = t024
    · subst hj
      simp [hB14, hrow0 t014 (by decide)]
    · simp [hj, hrow0 j hj]
  · by_cases hj : j = t024
    · subst hj
      have hB_i14 : B i t014 = 0 := by
        rw [hB i t014 fun h ↦ h14_ne h.2, Matrix.one_apply_ne hi]
      simp [hi, hB_i14]
    · simp [hi, hj]

/-- Passing `transv t012 t013 (B t012 t023)` through `B` (supported on `e02`) when column `t023`
of `B` is supported solely on row `t012` (equivalently `(B⁻¹) t012 t012 = (B⁻¹) t024 t012 = 0`). -/
private theorem move_e02_col1_row0 {B : Matrix (Tri 4) (Tri 4) K} (hB : Supported e02 B)
    (h11 : B t023 t023 = 0) (h21 : B t024 t023 = 0) :
    transv t012 t013 (B t012 t023) * B * transv t023 t013 (-1) = B := by
  ext i j
  rw [transv_right_mul, transv_left_mul, transv_left_mul]
  have h13_ne : ¬ Contains e02 t013 := by decide
  have hB13 : ∀ k, B t013 k = (1 : Matrix (Tri 4) (Tri 4) K) t013 k :=
    fun k ↦ hB t013 k fun h ↦ h13_ne h.1
  have hcol1 : ∀ k, k ≠ t012 → B k t023 = 0 := by
    intro k hk
    by_cases hck : Contains e02 k
    · rcases (contains_e02_iff k).1 hck with rfl | rfl | rfl
      · exact absurd rfl hk
      · exact h11
      · exact h21
    · rw [hB k t023 fun h ↦ hck h.1, Matrix.one_apply_ne]
      intro heq; subst heq; exact hck (by decide)
  by_cases hj : j = t013
  · subst hj
    by_cases hi : i = t012
    · subst hi
      have hne1 : t013 ≠ t023 := by decide
      simp [hB13, Matrix.one_apply_eq, Matrix.one_apply_ne hne1]
    · simp [hi, hcol1 i hi]
  · by_cases hi : i = t012
    · subst hi
      have hB13j : B t013 j = 0 := by
        rw [hB13 j, Matrix.one_apply_ne (Ne.symm hj)]
      simp [hj, hB13j]
    · simp [hi, hj]

/-- Passing `transv t012 t014 (B t012 t024)` through `B` (supported on `e02`) when column `t024`
of `B` is supported solely on row `t012` (equivalently `(B⁻¹) t012 t012 = (B⁻¹) t023 t012 = 0`). -/
private theorem move_e02_col2_row0 {B : Matrix (Tri 4) (Tri 4) K} (hB : Supported e02 B)
    (h12 : B t023 t024 = 0) (h22 : B t024 t024 = 0) :
    transv t012 t014 (B t012 t024) * B * transv t024 t014 (-1) = B := by
  ext i j
  rw [transv_right_mul, transv_left_mul, transv_left_mul]
  have h14_ne : ¬ Contains e02 t014 := by decide
  have hB14 : ∀ k, B t014 k = (1 : Matrix (Tri 4) (Tri 4) K) t014 k :=
    fun k ↦ hB t014 k fun h ↦ h14_ne h.1
  have hcol2 : ∀ k, k ≠ t012 → B k t024 = 0 := by
    intro k hk
    by_cases hck : Contains e02 k
    · rcases (contains_e02_iff k).1 hck with rfl | rfl | rfl
      · exact absurd rfl hk
      · exact h12
      · exact h22
    · rw [hB k t024 fun h ↦ hck h.1, Matrix.one_apply_ne]
      intro heq; subst heq; exact hck (by decide)
  by_cases hj : j = t014
  · subst hj
    by_cases hi : i = t012
    · subst hi
      have hne1 : t014 ≠ t024 := by decide
      simp [hB14, Matrix.one_apply_eq, Matrix.one_apply_ne hne1]
    · simp [hi, hcol2 i hi]
  · by_cases hi : i = t012
    · subst hi
      have hB14j : B t014 j = 0 := by
        rw [hB14 j, Matrix.one_apply_ne (Ne.symm hj)]
      simp [hj, hB14j]
    · simp [hi, hj]

private theorem col1_of_inv_zero {B : Matrix (Tri 4) (Tri 4) K} (hB : Supported e02 B)
    (hd : B.det ≠ 0) (h00 : B⁻¹ t012 t012 = 0) (h20 : B⁻¹ t024 t012 = 0) :
    B t023 t023 = 0 ∧ B t024 t023 = 0 ∧ B t012 t023 ≠ 0 := by
  have hBB : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hd)
  have hBi : Supported e02 B⁻¹ := supported_iff.2 ((supported_iff.1 hB).inv hd)
  have hcol : ∀ i, (B * B⁻¹) i t012 = B i t023 * B⁻¹ t023 t012 := by
    intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single t023]
    · intro k _ hk
      by_cases hck : Contains e02 k
      · rcases (contains_e02_iff k).1 hck with rfl | rfl | rfl
        · rw [h00, mul_zero]
        · exact absurd rfl hk
        · rw [h20, mul_zero]
      · have hkne : k ≠ t012 := fun h ↦ hck (h ▸ (by decide : Contains e02 t012))
        rw [hBi k t012 fun h ↦ hck h.1, Matrix.one_apply_ne hkne, mul_zero]
    · simp
  have h12 : B t012 t023 * B⁻¹ t023 t012 = 1 := by rw [← hcol, hBB, Matrix.one_apply_eq]
  have hbi_ne : B⁻¹ t023 t012 ≠ 0 := right_ne_zero_of_mul_eq_one h12
  have hb_ne : B t012 t023 ≠ 0 := left_ne_zero_of_mul_eq_one h12
  have h23 : B t023 t023 * B⁻¹ t023 t012 = 0 := by
    rw [← hcol, hBB, Matrix.one_apply_ne (by decide)]
  have h24 : B t024 t023 * B⁻¹ t023 t012 = 0 := by
    rw [← hcol, hBB, Matrix.one_apply_ne (by decide)]
  exact ⟨(mul_eq_zero.1 h23).resolve_right hbi_ne, (mul_eq_zero.1 h24).resolve_right hbi_ne, hb_ne⟩

private theorem col2_of_inv_zero {B : Matrix (Tri 4) (Tri 4) K} (hB : Supported e02 B)
    (hd : B.det ≠ 0) (h00 : B⁻¹ t012 t012 = 0) (h10 : B⁻¹ t023 t012 = 0) :
    B t023 t024 = 0 ∧ B t024 t024 = 0 ∧ B t012 t024 ≠ 0 := by
  have hBB : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hd)
  have hBi : Supported e02 B⁻¹ := supported_iff.2 ((supported_iff.1 hB).inv hd)
  have hcol : ∀ i, (B * B⁻¹) i t012 = B i t024 * B⁻¹ t024 t012 := by
    intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single t024]
    · intro k _ hk
      by_cases hck : Contains e02 k
      · rcases (contains_e02_iff k).1 hck with rfl | rfl | rfl
        · rw [h00, mul_zero]
        · rw [h10, mul_zero]
        · exact absurd rfl hk
      · have hkne : k ≠ t012 := fun h ↦ hck (h ▸ (by decide : Contains e02 t012))
        rw [hBi k t012 fun h ↦ hck h.1, Matrix.one_apply_ne hkne, mul_zero]
    · simp
  have h12 : B t012 t024 * B⁻¹ t024 t012 = 1 := by rw [← hcol, hBB, Matrix.one_apply_eq]
  have hbi_ne : B⁻¹ t024 t012 ≠ 0 := right_ne_zero_of_mul_eq_one h12
  have hb_ne : B t012 t024 ≠ 0 := left_ne_zero_of_mul_eq_one h12
  have h23 : B t023 t024 * B⁻¹ t024 t012 = 0 := by
    rw [← hcol, hBB, Matrix.one_apply_ne (by decide)]
  have h24 : B t024 t024 * B⁻¹ t024 t012 = 0 := by
    rw [← hcol, hBB, Matrix.one_apply_ne (by decide)]
  exact ⟨(mul_eq_zero.1 h23).resolve_right hbi_ne, (mul_eq_zero.1 h24).resolve_right hbi_ne, hb_ne⟩

private theorem lprod_edgesFrom1_congr {s s' : Edge 4 → Matrix (Tri 4) (Tri 4) K}
    (h : ∀ e ∈ edgesFrom 4 1, s' e = s e) :
    lprod (edgesFrom 4 1) s' = lprod (edgesFrom 4 1) s := by
  unfold lprod
  congr 1
  exact List.map_congr_left h

private theorem e01_not_mem_tail : e01 ∉ edgesFrom 4 1 := by decide
private theorem e03_not_mem_tail : e03 ∉ edgesFrom 4 1 := by decide
private theorem e04_not_mem_tail : e04 ∉ edgesFrom 4 1 := by decide

/-- **Necessity of codimension-2 condition 1 on `(0, 2)` (every `GoodN` tuple):**
if `s e02 t012 t012 = 0` and `s e02 t012 t024 = 0`, then `¬ FibreIsOrbitN 4 s`. -/
theorem not_fibreIsOrbit4_of_e02_row0_col1 {s : Edge 4 → Matrix (Tri 4) (Tri 4) K}
    (hs : GoodN s) (h00 : s e02 t012 t012 = 0) (h02 : s e02 t012 t024 = 0) :
    ¬ FibreIsOrbitN 4 s := by
  intro hF
  let L := transv t013 t012 (-1 : K)
  let R := transv t013 t023 (s e02 t012 t023)
  let s' : Edge 4 → Matrix (Tri 4) (Tri 4) K := fun e ↦
    if e = e01 then s e01 * L else if e = e03 then R * s e03 else s e
  have hs' : GoodN s' := by
    intro e
    dsimp only [s']
    split_ifs with h1 h3
    · subst h1
      exact ⟨supported_iff.2 ((supported_iff.1 (hs e01).1).mul
        (supported_iff.1 (transv_supported (by decide) (by decide) _))),
        by rw [det_mul]; exact mul_ne_zero (hs e01).2 (transv_det_ne_zero (by decide) _)⟩
    · subst h3
      exact ⟨supported_iff.2 ((supported_iff.1 (transv_supported (by decide) (by decide) _)).mul
        (supported_iff.1 (hs e03).1)),
        by rw [det_mul]; exact mul_ne_zero (transv_det_ne_zero (by decide) _) (hs e03).2⟩
    · exact hs e
  have hp : tupleProduct blockProj s' = tupleProduct blockProj s := by
    rw [tupleProduct_eq_lprod fun e ↦ (hs' e).1, tupleProduct_eq_lprod fun e ↦ (hs e).1,
      allEdges_four_eq]
    simp only [lprod_cons]
    have htail : lprod (edgesFrom 4 1) s' = lprod (edgesFrom 4 1) s :=
      lprod_edgesFrom1_congr fun e he ↦ by
        have h1 : e ≠ e01 := fun h ↦ e01_not_mem_tail (h ▸ he)
        have h3 : e ≠ e03 := fun h ↦ e03_not_mem_tail (h ▸ he)
        simp [s', h1, h3]
    rw [htail]
    have hs'1 : s' e01 = s e01 * L := by simp [s']
    have hs'2 : s' e02 = s e02 := by simp [s', show e02 ≠ e01 by decide, show e02 ≠ e03 by decide]
    have hs'3 : s' e03 = R * s e03 := by simp [s', show e03 ≠ e01 by decide]
    have hs'4 : s' e04 = s e04 := by simp [s', show e04 ≠ e01 by decide, show e04 ≠ e03 by decide]
    rw [hs'1, hs'2, hs'3, hs'4]
    have hm := move_e02_row0_col1 (hs e02).1 h00 h02
    calc s e01 * L * (s e02 * (R * s e03 * (s e04 * lprod (edgesFrom 4 1) s)))
        = s e01 * ((L * s e02 * R) * (s e03 * (s e04 * lprod (edgesFrom 4 1) s))) := by
          simp only [mul_assoc]
      _ = s e01 * (s e02 * (s e03 * (s e04 * lprod (edgesFrom 4 1) s))) := by rw [hm]
  exact not_in_torus_orbit_of_e01_mul (N := L) (hs e01).2 (by simp [s'])
    (p := t013) (q := t012) (by decide) (by simp [L, transv, Matrix.one_apply_ne (by decide : t013 ≠ t012)])
    (hF s' hs' hp)

/-- **Necessity of codimension-2 condition 2 on `(0, 2)` (every `GoodN` tuple):**
if `s e02 t012 t012 = 0` and `s e02 t012 t023 = 0`, then `¬ FibreIsOrbitN 4 s`. -/
theorem not_fibreIsOrbit4_of_e02_row0_col2 {s : Edge 4 → Matrix (Tri 4) (Tri 4) K}
    (hs : GoodN s) (h00 : s e02 t012 t012 = 0) (h01 : s e02 t012 t023 = 0) :
    ¬ FibreIsOrbitN 4 s := by
  intro hF
  let L := transv t014 t012 (-1 : K)
  let R := transv t014 t024 (s e02 t012 t024)
  let s' : Edge 4 → Matrix (Tri 4) (Tri 4) K := fun e ↦
    if e = e01 then s e01 * L else if e = e04 then R * s e04 else s e
  have hs' : GoodN s' := by
    intro e
    dsimp only [s']
    split_ifs with h1 h4
    · subst h1
      exact ⟨supported_iff.2 ((supported_iff.1 (hs e01).1).mul
        (supported_iff.1 (transv_supported (by decide) (by decide) _))),
        by rw [det_mul]; exact mul_ne_zero (hs e01).2 (transv_det_ne_zero (by decide) _)⟩
    · subst h4
      exact ⟨supported_iff.2 ((supported_iff.1 (transv_supported (by decide) (by decide) _)).mul
        (supported_iff.1 (hs e04).1)),
        by rw [det_mul]; exact mul_ne_zero (transv_det_ne_zero (by decide) _) (hs e04).2⟩
    · exact hs e
  have hcomm : R * s e03 = s e03 * R := by
    refine SuppOn.commute (S := fun c ↦ c = t014 ∨ c = t024) (T := Contains e03) ?_
      (supported_iff.1 (hs e03).1) ?_
    · intro c hc
      have h14 : c ≠ t014 := fun h ↦ hc (Or.inl h)
      have h24 : c ≠ t024 := fun h ↦ hc (Or.inr h)
      refine ⟨fun j ↦ by simp [R, transv, h14], fun i ↦ by simp [R, transv, h24]⟩
    · intro c hc hce
      rcases hc with rfl | rfl <;> revert hce <;> decide
  have hp : tupleProduct blockProj s' = tupleProduct blockProj s := by
    rw [tupleProduct_eq_lprod fun e ↦ (hs' e).1, tupleProduct_eq_lprod fun e ↦ (hs e).1,
      allEdges_four_eq]
    simp only [lprod_cons]
    have htail : lprod (edgesFrom 4 1) s' = lprod (edgesFrom 4 1) s :=
      lprod_edgesFrom1_congr fun e he ↦ by
        have h1 : e ≠ e01 := fun h ↦ e01_not_mem_tail (h ▸ he)
        have h4 : e ≠ e04 := fun h ↦ e04_not_mem_tail (h ▸ he)
        simp [s', h1, h4]
    rw [htail]
    have hs'1 : s' e01 = s e01 * L := by simp [s']
    have hs'2 : s' e02 = s e02 := by simp [s', show e02 ≠ e01 by decide, show e02 ≠ e04 by decide]
    have hs'3 : s' e03 = s e03 := by simp [s', show e03 ≠ e01 by decide, show e03 ≠ e04 by decide]
    have hs'4 : s' e04 = R * s e04 := by simp [s', show e04 ≠ e01 by decide]
    rw [hs'1, hs'2, hs'3, hs'4]
    have hm := move_e02_row0_col2 (hs e02).1 h00 h01
    calc s e01 * L * (s e02 * (s e03 * (R * s e04 * lprod (edgesFrom 4 1) s)))
        = s e01 * (L * s e02 * (s e03 * R) * (s e04 * lprod (edgesFrom 4 1) s)) := by
          simp only [mul_assoc]
      _ = s e01 * (L * s e02 * (R * s e03) * (s e04 * lprod (edgesFrom 4 1) s)) := by rw [← hcomm]
      _ = s e01 * ((L * s e02 * R) * (s e03 * (s e04 * lprod (edgesFrom 4 1) s))) := by
          simp only [mul_assoc]
      _ = s e01 * (s e02 * (s e03 * (s e04 * lprod (edgesFrom 4 1) s))) := by rw [hm]
  exact not_in_torus_orbit_of_e01_mul (N := L) (hs e01).2 (by simp [s'])
    (p := t014) (q := t012) (by decide) (by simp [L, transv, Matrix.one_apply_ne (by decide : t014 ≠ t012)])
    (hF s' hs' hp)

/-- **Necessity of codimension-2 condition 3 on `(0, 2)` (every `GoodN` tuple):**
if `(s e02)⁻¹ t012 t012 = 0` and `(s e02)⁻¹ t024 t012 = 0`, then `¬ FibreIsOrbitN 4 s`. -/
theorem not_fibreIsOrbit4_of_e02_col1_row0 {s : Edge 4 → Matrix (Tri 4) (Tri 4) K}
    (hs : GoodN s) (h00 : (s e02)⁻¹ t012 t012 = 0) (h20 : (s e02)⁻¹ t024 t012 = 0) :
    ¬ FibreIsOrbitN 4 s := by
  intro hF
  obtain ⟨h11, h21, hb_ne⟩ := col1_of_inv_zero (hs e02).1 (hs e02).2 h00 h20
  let L := transv t012 t013 (s e02 t012 t023)
  let R := transv t023 t013 (-1 : K)
  let s' : Edge 4 → Matrix (Tri 4) (Tri 4) K := fun e ↦
    if e = e01 then s e01 * L else if e = e03 then R * s e03 else s e
  have hs' : GoodN s' := by
    intro e
    dsimp only [s']
    split_ifs with h1 h3
    · subst h1
      exact ⟨supported_iff.2 ((supported_iff.1 (hs e01).1).mul
        (supported_iff.1 (transv_supported (by decide) (by decide) _))),
        by rw [det_mul]; exact mul_ne_zero (hs e01).2 (transv_det_ne_zero (by decide) _)⟩
    · subst h3
      exact ⟨supported_iff.2 ((supported_iff.1 (transv_supported (by decide) (by decide) _)).mul
        (supported_iff.1 (hs e03).1)),
        by rw [det_mul]; exact mul_ne_zero (transv_det_ne_zero (by decide) _) (hs e03).2⟩
    · exact hs e
  have hp : tupleProduct blockProj s' = tupleProduct blockProj s := by
    rw [tupleProduct_eq_lprod fun e ↦ (hs' e).1, tupleProduct_eq_lprod fun e ↦ (hs e).1,
      allEdges_four_eq]
    simp only [lprod_cons]
    have htail : lprod (edgesFrom 4 1) s' = lprod (edgesFrom 4 1) s :=
      lprod_edgesFrom1_congr fun e he ↦ by
        have h1 : e ≠ e01 := fun h ↦ e01_not_mem_tail (h ▸ he)
        have h3 : e ≠ e03 := fun h ↦ e03_not_mem_tail (h ▸ he)
        simp [s', h1, h3]
    rw [htail]
    have hs'1 : s' e01 = s e01 * L := by simp [s']
    have hs'2 : s' e02 = s e02 := by simp [s', show e02 ≠ e01 by decide, show e02 ≠ e03 by decide]
    have hs'3 : s' e03 = R * s e03 := by simp [s', show e03 ≠ e01 by decide]
    have hs'4 : s' e04 = s e04 := by simp [s', show e04 ≠ e01 by decide, show e04 ≠ e03 by decide]
    rw [hs'1, hs'2, hs'3, hs'4]
    have hm := move_e02_col1_row0 (hs e02).1 h11 h21
    calc s e01 * L * (s e02 * (R * s e03 * (s e04 * lprod (edgesFrom 4 1) s)))
        = s e01 * ((L * s e02 * R) * (s e03 * (s e04 * lprod (edgesFrom 4 1) s))) := by
          simp only [mul_assoc]
      _ = s e01 * (s e02 * (s e03 * (s e04 * lprod (edgesFrom 4 1) s))) := by rw [hm]
  exact not_in_torus_orbit_of_e01_mul (N := L) (hs e01).2 (by simp [s'])
    (p := t012) (q := t013) (by decide)
    (by simp [L, transv, Matrix.one_apply_ne (by decide : t012 ≠ t013), hb_ne])
    (hF s' hs' hp)

/-- **Necessity of codimension-2 condition 4 on `(0, 2)` (every `GoodN` tuple):**
if `(s e02)⁻¹ t012 t012 = 0` and `(s e02)⁻¹ t023 t012 = 0`, then `¬ FibreIsOrbitN 4 s`. -/
theorem not_fibreIsOrbit4_of_e02_col2_row0 {s : Edge 4 → Matrix (Tri 4) (Tri 4) K}
    (hs : GoodN s) (h00 : (s e02)⁻¹ t012 t012 = 0) (h10 : (s e02)⁻¹ t023 t012 = 0) :
    ¬ FibreIsOrbitN 4 s := by
  intro hF
  obtain ⟨h12, h22, hb_ne⟩ := col2_of_inv_zero (hs e02).1 (hs e02).2 h00 h10
  let L := transv t012 t014 (s e02 t012 t024)
  let R := transv t024 t014 (-1 : K)
  let s' : Edge 4 → Matrix (Tri 4) (Tri 4) K := fun e ↦
    if e = e01 then s e01 * L else if e = e04 then R * s e04 else s e
  have hs' : GoodN s' := by
    intro e
    dsimp only [s']
    split_ifs with h1 h4
    · subst h1
      exact ⟨supported_iff.2 ((supported_iff.1 (hs e01).1).mul
        (supported_iff.1 (transv_supported (by decide) (by decide) _))),
        by rw [det_mul]; exact mul_ne_zero (hs e01).2 (transv_det_ne_zero (by decide) _)⟩
    · subst h4
      exact ⟨supported_iff.2 ((supported_iff.1 (transv_supported (by decide) (by decide) _)).mul
        (supported_iff.1 (hs e04).1)),
        by rw [det_mul]; exact mul_ne_zero (transv_det_ne_zero (by decide) _) (hs e04).2⟩
    · exact hs e
  have hcomm : R * s e03 = s e03 * R := by
    refine SuppOn.commute (S := fun c ↦ c = t024 ∨ c = t014) (T := Contains e03) ?_
      (supported_iff.1 (hs e03).1) ?_
    · intro c hc
      have h24 : c ≠ t024 := fun h ↦ hc (Or.inl h)
      have h14 : c ≠ t014 := fun h ↦ hc (Or.inr h)
      refine ⟨fun j ↦ by simp [R, transv, h24], fun i ↦ by simp [R, transv, h14]⟩
    · intro c hc hce
      rcases hc with rfl | rfl <;> revert hce <;> decide
  have hp : tupleProduct blockProj s' = tupleProduct blockProj s := by
    rw [tupleProduct_eq_lprod fun e ↦ (hs' e).1, tupleProduct_eq_lprod fun e ↦ (hs e).1,
      allEdges_four_eq]
    simp only [lprod_cons]
    have htail : lprod (edgesFrom 4 1) s' = lprod (edgesFrom 4 1) s :=
      lprod_edgesFrom1_congr fun e he ↦ by
        have h1 : e ≠ e01 := fun h ↦ e01_not_mem_tail (h ▸ he)
        have h4 : e ≠ e04 := fun h ↦ e04_not_mem_tail (h ▸ he)
        simp [s', h1, h4]
    rw [htail]
    have hs'1 : s' e01 = s e01 * L := by simp [s']
    have hs'2 : s' e02 = s e02 := by simp [s', show e02 ≠ e01 by decide, show e02 ≠ e04 by decide]
    have hs'3 : s' e03 = s e03 := by simp [s', show e03 ≠ e01 by decide, show e03 ≠ e04 by decide]
    have hs'4 : s' e04 = R * s e04 := by simp [s', show e04 ≠ e01 by decide]
    rw [hs'1, hs'2, hs'3, hs'4]
    have hm := move_e02_col2_row0 (hs e02).1 h12 h22
    calc s e01 * L * (s e02 * (s e03 * (R * s e04 * lprod (edgesFrom 4 1) s)))
        = s e01 * (L * s e02 * (s e03 * R) * (s e04 * lprod (edgesFrom 4 1) s)) := by
          simp only [mul_assoc]
      _ = s e01 * (L * s e02 * (R * s e03) * (s e04 * lprod (edgesFrom 4 1) s)) := by rw [← hcomm]
      _ = s e01 * ((L * s e02 * R) * (s e03 * (s e04 * lprod (edgesFrom 4 1) s))) := by
          simp only [mul_assoc]
      _ = s e01 * (s e02 * (s e03 * (s e04 * lprod (edgesFrom 4 1) s))) := by rw [hm]
  exact not_in_torus_orbit_of_e01_mul (N := L) (hs e01).2 (by simp [s'])
    (p := t012) (q := t014) (by decide)
    (by simp [L, transv, Matrix.one_apply_ne (by decide : t012 ≠ t014), hb_ne])
    (hF s' hs' hp)

/-! ### Sufficiency of `Edge02Codim2` under `Star0Background` -/

private theorem star0_eq_list : starFrom 4 0 1 = [e01, e02, e03, e04] := by decide

/-- Core block-diagonal diagonality lemma on `star0 = [e01, e02, e03, e04]`:
under `Edge02Codim2 s` and `s e03 t034 t034 ≠ 0 ∧ (s e03)⁻¹ t034 t034 ≠ 0`,
`X := (s' e01)⁻¹ * s e01` is automatically diagonal even when `s e02 t012 t012 = 0`! -/
theorem diag_star0_e01_of_codim2 {s s' : Edge 4 → Matrix (Tri 4) (Tri 4) K}
    (hs : GoodOn Contains [e01, e02, e03, e04] s)
    (hs' : GoodOn Contains [e01, e02, e03, e04] s')
    (hcodim : Edge02Codim2 s)
    (hc34 : s e03 t034 t034 ≠ 0) (hc34i : (s e03)⁻¹ t034 t034 ≠ 0)
    (hp : lprod [e01, e02, e03, e04] s' = lprod [e01, e02, e03, e04] s) :
    let X := (s' e01)⁻¹ * s e01
    ∀ x y, x ≠ y → X x y = 0 := by
  intro X
  have hs1 := hs e01 (by simp); have hs2 := hs e02 (by simp)
  have hs3 := hs e03 (by simp); have hs4 := hs e04 (by simp)
  have hs'1 := hs' e01 (by simp); have hs'2 := hs' e02 (by simp)
  have hs'3 := hs' e03 (by simp); have hs'4 := hs' e04 (by simp)
  have hXsupp : SuppOn (Contains e01) X := (hs'1.1.inv hs'1.2).mul hs1.1
  have hXd : X.det ≠ 0 := by
    rw [show X = (s' e01)⁻¹ * s e01 from rfl, det_mul]
    exact mul_ne_zero (isUnit_iff_ne_zero.mp (Matrix.isUnit_nonsing_inv_det _
      (isUnit_iff_ne_zero.mpr hs'1.2))) hs1.2
  have hXinv : SuppOn (Contains e01) X⁻¹ := hXsupp.inv hXd
  set Y := s' e04 * (s e04)⁻¹ with hYdef
  have hYsupp : SuppOn (Contains e04) Y := hs'4.1.mul (hs4.1.inv hs4.2)
  have hYd : Y.det ≠ 0 := by
    rw [hYdef, det_mul]
    exact mul_ne_zero hs'4.2 (isUnit_iff_ne_zero.mp (Matrix.isUnit_nonsing_inv_det _
      (isUnit_iff_ne_zero.mpr hs4.2)))
  have hYinv : SuppOn (Contains e04) Y⁻¹ := hYsupp.inv hYd
  -- M := (s' e02)⁻¹ * X * s e02 = s' e03 * Y * (s e03)⁻¹
  set M := (s' e02)⁻¹ * X * s e02 with hMdef
  have hMeq : M = s' e03 * Y * (s e03)⁻¹ := by
    simp only [lprod_cons, lprod_nil, mul_one] at hp
    have hu1' := isUnit_iff_ne_zero.mpr hs'1.2
    have hu2' := isUnit_iff_ne_zero.mpr hs'2.2
    have hu3 := isUnit_iff_ne_zero.mpr hs3.2
    have hu4 := isUnit_iff_ne_zero.mpr hs4.2
    have h1 : X * (s e02 * (s e03 * s e04)) = s' e02 * (s' e03 * s' e04) := by
      calc (s' e01)⁻¹ * s e01 * (s e02 * (s e03 * s e04))
          = (s' e01)⁻¹ * (s e01 * (s e02 * (s e03 * s e04))) := by simp only [mul_assoc]
        _ = (s' e01)⁻¹ * (s' e01 * (s' e02 * (s' e03 * s' e04))) := by rw [hp]
        _ = s' e02 * (s' e03 * s' e04) := by
          rw [← mul_assoc, Matrix.nonsing_inv_mul _ hu1', one_mul]
    have h2 : M * s e03 = s' e03 * Y := by
      calc (s' e02)⁻¹ * X * s e02 * s e03
          = (s' e02)⁻¹ * (X * (s e02 * (s e03 * s e04))) * (s e04)⁻¹ := by
            simp only [mul_assoc, Matrix.mul_nonsing_inv _ hu4, mul_one]
        _ = (s' e02)⁻¹ * (s' e02 * (s' e03 * s' e04)) * (s e04)⁻¹ := by rw [h1]
        _ = s' e03 * Y := by
            rw [← mul_assoc (s' e02)⁻¹, Matrix.nonsing_inv_mul _ hu2', one_mul, hYdef]
            simp only [mul_assoc]
    calc M = M * (s e03 * (s e03)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hu3, mul_one]
      _ = M * s e03 * (s e03)⁻¹ := by rw [← mul_assoc]
      _ = s' e03 * Y * (s e03)⁻¹ := by rw [h2]
  have hMinv : M⁻¹ = (s e02)⁻¹ * X⁻¹ * s' e02 := by
    rw [hMdef, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs'2.2), mul_assoc]
  have hMinv2 : M⁻¹ = s e03 * Y⁻¹ * (s' e03)⁻¹ := by
    rw [hMeq, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs3.2), mul_assoc]
  -- Support of M: does NOT touch t034 (from LHS) and does NOT touch t012 (from RHS)
  have hM_no34 : (∀ j, M t034 j = (1 : Matrix (Tri 4) (Tri 4) K) t034 j) ∧
      (∀ i, M i t034 = (1 : Matrix (Tri 4) (Tri 4) K) i t034) := by
    have hL : SuppOn (fun c ↦ Contains e02 c ∨ Contains e01 c) M :=
      (((hs'2.1.inv hs'2.2).mono fun _ ↦ Or.inl).mul (hXsupp.mono fun _ ↦ Or.inr)).mul
        (hs2.1.mono fun _ ↦ Or.inl)
    exact hL t034 (by decide)
  have hM_no12 : (∀ j, M t012 j = (1 : Matrix (Tri 4) (Tri 4) K) t012 j) ∧
      (∀ i, M i t012 = (1 : Matrix (Tri 4) (Tri 4) K) i t012) := by
    have hR : SuppOn (fun c ↦ Contains e03 c ∨ Contains e04 c) M := by
      rw [hMeq]
      exact ((hs'3.1.mono fun _ ↦ Or.inl).mul (hYsupp.mono fun _ ↦ Or.inr)).mul
        ((hs3.1.inv hs3.2).mono fun _ ↦ Or.inl)
    exact hR t012 (by decide)
  have hMi_no34 : (∀ j, M⁻¹ t034 j = (1 : Matrix (Tri 4) (Tri 4) K) t034 j) ∧
      (∀ i, M⁻¹ i t034 = (1 : Matrix (Tri 4) (Tri 4) K) i t034) := by
    have hL : SuppOn (fun c ↦ Contains e02 c ∨ Contains e01 c) M⁻¹ := by
      rw [hMinv]
      exact (((hs2.1.inv hs2.2).mono fun _ ↦ Or.inl).mul (hXinv.mono fun _ ↦ Or.inr)).mul
        (hs'2.1.mono fun _ ↦ Or.inl)
    exact hL t034 (by decide)
  have hMi_no12 : (∀ j, M⁻¹ t012 j = (1 : Matrix (Tri 4) (Tri 4) K) t012 j) ∧
      (∀ i, M⁻¹ i t012 = (1 : Matrix (Tri 4) (Tri 4) K) i t012) := by
    have hR : SuppOn (fun c ↦ Contains e03 c ∨ Contains e04 c) M⁻¹ := by
      rw [hMinv2]
      exact ((hs3.1.mono fun _ ↦ Or.inl).mul (hYinv.mono fun _ ↦ Or.inr)).mul
        ((hs'3.1.inv hs'3.2).mono fun _ ↦ Or.inl)
    exact hR t012 (by decide)
  -- Step 1: Y splits off coordinate t034!
  have hY_col34 : ∀ i, i ≠ t034 → Y i t034 = 0 := by
    intro i hi
    by_cases hci : Contains e04 i
    · have hi3 : ¬ Contains e03 i := by
        rcases (contains_e04_iff i).1 hci with rfl | rfl | rfl
        · decide
        · decide
        · exact absurd rfl hi
      have he : M i t034 = Y i t034 * (s e03)⁻¹ t034 t034 := by
        rw [hMeq, mul_assoc, hs'3.1.mul_apply_left hi3, Matrix.mul_apply,
          Finset.sum_eq_single t034]
        · intro k _ hk
          by_cases hck : Contains e04 k
          · have hk3 : ¬ Contains e03 k := by
              rcases (contains_e04_iff k).1 hck with rfl | rfl | rfl
              · decide
              · decide
              · exact absurd rfl hk
            rw [((hs3.1.inv hs3.2) k hk3).1 t034, Matrix.one_apply_ne hk, mul_zero]
          · rw [(hYsupp k hck).2 i, Matrix.one_apply_ne fun h ↦ hck (by subst h; exact hci), zero_mul]
        · simp
      rw [hM_no34.2 i, Matrix.one_apply_ne hi] at he
      exact (mul_eq_zero.1 he.symm).resolve_right hc34i
    · rw [(hYsupp i hci).1 t034, Matrix.one_apply_ne hi]
  have hYi_row34 : ∀ j, j ≠ t034 → Y⁻¹ t034 j = 0 := by
    intro j hj
    by_cases hcj : Contains e04 j
    · have hj3 : ¬ Contains e03 j := by
        rcases (contains_e04_iff j).1 hcj with rfl | rfl | rfl
        · decide
        · decide
        · exact absurd rfl hj
      have he : M⁻¹ t034 j = s e03 t034 t034 * Y⁻¹ t034 j := by
        rw [hMinv2, (hs'3.1.inv hs'3.2).mul_apply_right hj3, Matrix.mul_apply,
          Finset.sum_eq_single t034]
        · intro k _ hk
          by_cases hck : Contains e04 k
          · have hk3 : ¬ Contains e03 k := by
              rcases (contains_e04_iff k).1 hck with rfl | rfl | rfl
              · decide
              · decide
              · exact absurd rfl hk
            rw [(hs3.1 k hk3).2 t034, Matrix.one_apply_ne (Ne.symm hk), zero_mul]
          · rw [(hYinv k hck).1 j, Matrix.one_apply_ne fun h ↦ hck (by subst h; exact hcj), mul_zero]
        · simp
      rw [hMi_no34.1 j, Matrix.one_apply_ne (Ne.symm hj)] at he
      exact (mul_eq_zero.1 he.symm).resolve_left hc34
    · rw [(hYinv j hcj).2 t034, Matrix.one_apply_ne (Ne.symm hj)]
  have hY_row34 : ∀ j, j ≠ t034 → Y t034 j = 0 := by
    have hYY : Y⁻¹ * Y = 1 := Matrix.nonsing_inv_mul Y (isUnit_iff_ne_zero.mpr hYd)
    have key : ∀ j, (Y⁻¹ * Y) t034 j = Y⁻¹ t034 t034 * Y t034 j := by
      intro j
      rw [Matrix.mul_apply, Finset.sum_eq_single t034]
      · intro k _ hk; rw [hYi_row34 k hk, zero_mul]
      · simp
    have h34 : Y⁻¹ t034 t034 * Y t034 t034 = 1 := by rw [← key, hYY, Matrix.one_apply_eq]
    intro j hj
    have := key j
    rw [hYY, Matrix.one_apply_ne (Ne.symm hj)] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (left_ne_zero_of_mul_eq_one h34)
  have hYi_col34 : ∀ i, i ≠ t034 → Y⁻¹ i t034 = 0 := by
    have hYY' : Y⁻¹ * Y = 1 := Matrix.nonsing_inv_mul Y (isUnit_iff_ne_zero.mpr hYd)
    have h34 : Y t034 t034 ≠ 0 := by
      have k0 : (Y⁻¹ * Y) t034 t034 = Y⁻¹ t034 t034 * Y t034 t034 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single t034]
        · intro k _ hk; rw [hYi_row34 k hk, zero_mul]
        · simp
      rw [hYY', Matrix.one_apply_eq] at k0
      exact right_ne_zero_of_mul_eq_one k0.symm
    intro i hi
    have k1 : (Y⁻¹ * Y) i t034 = Y⁻¹ i t034 * Y t034 t034 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single t034]
      · intro k _ hk; rw [hY_col34 k hk, mul_zero]
      · simp
    rw [hYY', Matrix.one_apply_ne hi] at k1
    exact (mul_eq_zero.1 k1.symm).resolve_right h34
  -- Step 2: M and M⁻¹ are block-diagonal between {t013, t023} and {t014, t024}!
  have hM_cross1 : ∀ i j, (i = t013 ∨ i = t023) → (j = t014 ∨ j = t024) → M i j = 0 := by
    intro i j hi hj
    have hj3 : ¬ Contains e03 j := by rcases hj with rfl | rfl <;> decide
    have hi4 : ¬ Contains e04 i := by rcases hi with rfl | rfl <;> decide
    rw [hMeq, (hs3.1.inv hs3.2).mul_apply_right hj3, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = t034
    · subst hk; rw [hY_row34 j (by rcases hj with rfl | rfl <;> decide), mul_zero]
    · by_cases hck : Contains e04 k
      · have hk3 : ¬ Contains e03 k := by
          rcases (contains_e04_iff k).1 hck with rfl | rfl | rfl
          · decide
          · decide
          · exact absurd rfl hk
        have hik : i ≠ k := fun h ↦ hi4 (h ▸ hck)
        rw [(hs'3.1 k hk3).2 i, Matrix.one_apply_ne hik, zero_mul]
      · have hkj : k ≠ j := fun h ↦ hck (h ▸ (by rcases hj with rfl | rfl <;> decide))
        rw [(hYsupp k hck).1 j, Matrix.one_apply_ne hkj, mul_zero]
  have hM_cross2 : ∀ i j, (i = t014 ∨ i = t024) → (j = t013 ∨ j = t023) → M i j = 0 := by
    intro i j hi hj
    have hi3 : ¬ Contains e03 i := by rcases hi with rfl | rfl <;> decide
    have hj4 : ¬ Contains e04 j := by rcases hj with rfl | rfl <;> decide
    rw [hMeq, mul_assoc, hs'3.1.mul_apply_left hi3, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = t034
    · subst hk; rw [hY_col34 i (by rcases hi with rfl | rfl <;> decide), zero_mul]
    · by_cases hck : Contains e04 k
      · have hk3 : ¬ Contains e03 k := by
          rcases (contains_e04_iff k).1 hck with rfl | rfl | rfl
          · decide
          · decide
          · exact absurd rfl hk
        have hkj : k ≠ j := fun h ↦ hj4 (h ▸ hck)
        rw [((hs3.1.inv hs3.2) k hk3).1 j, Matrix.one_apply_ne hkj, mul_zero]
      · have hik : i ≠ k := fun h ↦ hck (h ▸ (by rcases hi with rfl | rfl <;> decide))
        rw [(hYsupp k hck).2 i, Matrix.one_apply_ne hik, zero_mul]
  have hMi_cross2 : ∀ i j, (i = t014 ∨ i = t024) → (j = t013 ∨ j = t023) → M⁻¹ i j = 0 := by
    intro i j hi hj
    have hi3 : ¬ Contains e03 i := by rcases hi with rfl | rfl <;> decide
    have hj4 : ¬ Contains e04 j := by rcases hj with rfl | rfl <;> decide
    rw [hMinv2, mul_assoc, hs3.1.mul_apply_left hi3, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = t034
    · subst hk; rw [hYi_col34 i (by rcases hi with rfl | rfl <;> decide), zero_mul]
    · by_cases hck : Contains e04 k
      · have hk3 : ¬ Contains e03 k := by
          rcases (contains_e04_iff k).1 hck with rfl | rfl | rfl
          · decide
          · decide
          · exact absurd rfl hk
        have hkj : k ≠ j := fun h ↦ hj4 (h ▸ hck)
        rw [((hs'3.1.inv hs'3.2) k hk3).1 j, Matrix.one_apply_ne hkj, mul_zero]
      · have hik : i ≠ k := fun h ↦ hck (h ▸ (by rcases hi with rfl | rfl <;> decide))
        rw [(hYinv k hck).2 i, Matrix.one_apply_ne hik, zero_mul]
  have hMi_cross1 : ∀ i j, (i = t013 ∨ i = t023) → (j = t014 ∨ j = t024) → M⁻¹ i j = 0 := by
    intro i j hi hj
    have hj3 : ¬ Contains e03 j := by rcases hj with rfl | rfl <;> decide
    have hi4 : ¬ Contains e04 i := by rcases hi with rfl | rfl <;> decide
    rw [hMinv2, (hs'3.1.inv hs'3.2).mul_apply_right hj3, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = t034
    · subst hk; rw [hYi_row34 j (by rcases hj with rfl | rfl <;> decide), mul_zero]
    · by_cases hck : Contains e04 k
      · have hk3 : ¬ Contains e03 k := by
          rcases (contains_e04_iff k).1 hck with rfl | rfl | rfl
          · decide
          · decide
          · exact absurd rfl hk
        have hik : i ≠ k := fun h ↦ hi4 (h ▸ hck)
        rw [(hs3.1 k hk3).2 i, Matrix.one_apply_ne hik, zero_mul]
      · have hkj : k ≠ j := fun h ↦ hck (h ▸ (by rcases hj with rfl | rfl <;> decide))
        rw [(hYinv k hck).1 j, Matrix.one_apply_ne hkj, mul_zero]
  -- Step 3: Read off the off-diagonal entries of X and X⁻¹ from M = (s' e02)⁻¹ * X * s e02!
  have hM_row1314 : ∀ i j, (i = t013 ∨ i = t014) → (j = t012 ∨ j = t023 ∨ j = t024) →
      M i j = X i t012 * s e02 t012 j := by
    intro i j hi _
    have hi2 : ¬ Contains e02 i := by rcases hi with rfl | rfl <;> decide
    rw [hMdef, mul_assoc, (hs'2.1.inv hs'2.2).mul_apply_left hi2, Matrix.mul_apply,
      Finset.sum_eq_single t012]
    · intro k _ hk
      by_cases hck : Contains e01 k
      · have hk2 : ¬ Contains e02 k := by
          rcases (contains_e01_iff k).1 hck with rfl | rfl | rfl
          · exact absurd rfl hk
          · decide
          · decide
        have hkj : k ≠ j := by
          rcases (contains_e01_iff k).1 hck with rfl | rfl | rfl
          · exact absurd rfl hk
          · rcases ‹j = t012 ∨ j = t023 ∨ j = t024› with rfl | rfl | rfl <;> decide
          · rcases ‹j = t012 ∨ j = t023 ∨ j = t024› with rfl | rfl | rfl <;> decide
        rw [(hs2.1 k hk2).1 j, Matrix.one_apply_ne hkj, mul_zero]
      · have hik : i ≠ k := fun h ↦ hck (h ▸ (by rcases hi with rfl | rfl <;> decide))
        rw [(hXsupp k hck).2 i, Matrix.one_apply_ne hik, zero_mul]
    · simp
  have hM_13_14 : X t013 t014 = 0 := by
    have h1 := hM_cross1 t013 t014 (Or.inl rfl) (Or.inl rfl)
    rw [hMdef, mul_assoc, (hs'2.1.inv hs'2.2).mul_apply_left (by decide),
      hs2.1.mul_apply_right (by decide)] at h1
    exact h1
  have hM_14_13 : X t014 t013 = 0 := by
    have h1 := hM_cross2 t014 t013 (Or.inl rfl) (Or.inl rfl)
    rw [hMdef, mul_assoc, (hs'2.1.inv hs'2.2).mul_apply_left (by decide),
      hs2.1.mul_apply_right (by decide)] at h1
    exact h1
  have hX_13_12 : X t013 t012 = 0 := by
    have e1 : X t013 t012 * s e02 t012 t012 = 0 := by
      rw [← hM_row1314 t013 t012 (Or.inl rfl) (Or.inl rfl), hM_no12.2 t013,
        Matrix.one_apply_ne (by decide)]
    have e2 : X t013 t012 * s e02 t012 t024 = 0 := by
      rw [← hM_row1314 t013 t024 (Or.inl rfl) (Or.inr (Or.inr rfl)),
        hM_cross1 t013 t024 (Or.inl rfl) (Or.inr rfl)]
    by_contra hne
    exact hcodim.1 ⟨(mul_eq_zero.1 e1).resolve_left hne, (mul_eq_zero.1 e2).resolve_left hne⟩
  have hX_14_12 : X t014 t012 = 0 := by
    have e1 : X t014 t012 * s e02 t012 t012 = 0 := by
      rw [← hM_row1314 t014 t012 (Or.inr rfl) (Or.inl rfl), hM_no12.2 t014,
        Matrix.one_apply_ne (by decide)]
    have e2 : X t014 t012 * s e02 t012 t023 = 0 := by
      rw [← hM_row1314 t014 t023 (Or.inr rfl) (Or.inr (Or.inl rfl)),
        hM_cross2 t014 t023 (Or.inl rfl) (Or.inr rfl)]
    by_contra hne
    exact hcodim.2.1 ⟨(mul_eq_zero.1 e1).resolve_left hne, (mul_eq_zero.1 e2).resolve_left hne⟩
  -- Mirror on M⁻¹ = (s e02)⁻¹ * X⁻¹ * s' e02 for X⁻¹ t012 t013 and X⁻¹ t012 t014!
  have hMi_col1314 : ∀ i j, (i = t012 ∨ i = t023 ∨ i = t024) → (j = t013 ∨ j = t014) →
      M⁻¹ i j = (s e02)⁻¹ i t012 * X⁻¹ t012 j := by
    intro i j hi hj
    have hj2 : ¬ Contains e02 j := by rcases hj with rfl | rfl <;> decide
    rw [hMinv, hs'2.1.mul_apply_right hj2, Matrix.mul_apply, Finset.sum_eq_single t012]
    · intro k _ hk
      by_cases hck : Contains e01 k
      · have hk2 : ¬ Contains e02 k := by
          rcases (contains_e01_iff k).1 hck with rfl | rfl | rfl
          · exact absurd rfl hk
          · decide
          · decide
        have hik : i ≠ k := by
          rcases (contains_e01_iff k).1 hck with rfl | rfl | rfl
          · exact absurd rfl hk
          · rcases hi with rfl | rfl | rfl <;> decide
          · rcases hi with rfl | rfl | rfl <;> decide
        rw [((hs2.1.inv hs2.2) k hk2).2 i, Matrix.one_apply_ne hik, zero_mul]
      · have hkj : k ≠ j := fun h ↦ hck (h ▸ (by rcases hj with rfl | rfl <;> decide))
        rw [(hXinv k hck).1 j, Matrix.one_apply_ne hkj, mul_zero]
    · simp
  have hXi_12_13 : X⁻¹ t012 t013 = 0 := by
    have e1 : (s e02)⁻¹ t012 t012 * X⁻¹ t012 t013 = 0 := by
      rw [← hMi_col1314 t012 t013 (Or.inl rfl) (Or.inl rfl), hMi_no12.1 t013,
        Matrix.one_apply_ne (by decide)]
    have e2 : (s e02)⁻¹ t024 t012 * X⁻¹ t012 t013 = 0 := by
      rw [← hMi_col1314 t024 t013 (Or.inr (Or.inr rfl)) (Or.inl rfl),
        hMi_cross2 t024 t013 (Or.inr rfl) (Or.inl rfl)]
    by_contra hne
    exact hcodim.2.2.1 ⟨(mul_eq_zero.1 e1).resolve_right hne, (mul_eq_zero.1 e2).resolve_right hne⟩
  have hXi_12_14 : X⁻¹ t012 t014 = 0 := by
    have e1 : (s e02)⁻¹ t012 t012 * X⁻¹ t012 t014 = 0 := by
      rw [← hMi_col1314 t012 t014 (Or.inl rfl) (Or.inr rfl), hMi_no12.1 t014,
        Matrix.one_apply_ne (by decide)]
    have e2 : (s e02)⁻¹ t023 t012 * X⁻¹ t012 t014 = 0 := by
      rw [← hMi_col1314 t023 t014 (Or.inr (Or.inl rfl)) (Or.inr rfl),
        hMi_cross1 t023 t014 (Or.inr rfl) (Or.inl rfl)]
    by_contra hne
    exact hcodim.2.2.2 ⟨(mul_eq_zero.1 e1).resolve_right hne, (mul_eq_zero.1 e2).resolve_right hne⟩
  -- From X⁻¹ * X = 1 at row t012, deduce X t012 t013 = 0 and X t012 t014 = 0!
  have hX_row12 : ∀ j, j ≠ t012 → X t012 j = 0 := by
    have hXX : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X (isUnit_iff_ne_zero.mpr hXd)
    have key : ∀ j, (X⁻¹ * X) t012 j = X⁻¹ t012 t012 * X t012 j := by
      intro j
      rw [Matrix.mul_apply, Finset.sum_eq_single t012]
      · intro k _ hk
        by_cases hck : Contains e01 k
        · rcases (contains_e01_iff k).1 hck with rfl | rfl | rfl
          · exact absurd rfl hk
          · rw [hXi_12_13, zero_mul]
          · rw [hXi_12_14, zero_mul]
        · rw [(hXinv k hck).2 t012, Matrix.one_apply_ne (Ne.symm hk), zero_mul]
      · simp
    have h12 : X⁻¹ t012 t012 * X t012 t012 = 1 := by rw [← key, hXX, Matrix.one_apply_eq]
    intro j hj
    have := key j
    rw [hXX, Matrix.one_apply_ne (Ne.symm hj)] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (left_ne_zero_of_mul_eq_one h12)
  -- Conclude X is diagonal!
  intro x y hxy
  by_cases hx : Contains e01 x
  · by_cases hy : Contains e01 y
    · rcases (contains_e01_iff x).1 hx with rfl | rfl | rfl <;>
        rcases (contains_e01_iff y).1 hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact hX_row12 t013 (by decide)
      · exact hX_row12 t014 (by decide)
      · exact hX_13_12
      · exact absurd rfl hxy
      · exact hM_13_14
      · exact hX_14_12
      · exact hM_14_13
      · exact absurd rfl hxy
    · rw [(hXsupp y hy).2 x, Matrix.one_apply_ne hxy]
  · rw [(hXsupp x hx).1 y, Matrix.one_apply_ne hxy]

/-- **Sufficiency of `Edge02Codim2` on the full 10-factor product at `N = 4`:**
under `Star0Background s` and `Edge02Codim2 s`, the entire 10-factor fibre through `s` is a
single `TGauge 4 K` orbit — even when `s e02 t012 t012 = 0` or `(s e02)⁻¹ t012 t012 = 0`! -/
theorem fibreIsOrbit4_of_codim2 {s : Edge 4 → Matrix (Tri 4) (Tri 4) K}
    (hbg : Star0Background s) (hcodim : Edge02Codim2 s) : FibreIsOrbitN 4 s := by
  -- Define the combined region `Ω_c` for `chainLemma_append_tight`
  let Ωc : (Edge 4 → Matrix (Tri 4) (Tri 4) K) → Prop :=
    fun a ↦ Star0Background a ∧ Edge02Codim2 a
  have hsub := allEdges_pairwise (N := 4)
  -- Step 1: Chain lemma on `[e03, e04]` (only needs no conditions: intersection is subsingleton!)
  have hCL_34 : ChainLemma Contains [e03, e04] Ωc := by
    have hsplit : [e03, e04] = [e03] ++ [e04] := rfl
    rw [hsplit]
    refine chainLemma_append_tight
      (chainLemma_of_subsingleton _ (by decide) fun _ he _ hf ↦ by simp_all)
      (chainLemma_of_subsingleton _ (by decide) fun _ he _ hf ↦ by simp_all)
      (fun a ha ↦ ha.1.good.goodOn _) (by decide)
      (by simp) (fun f hf c c' hc hc' hfc hfc' ↦ by
        simp only [List.mem_singleton] at hf; subst hf
        rcases hc with ⟨e, he, hec⟩; rcases hc' with ⟨e', he', hec'⟩
        simp only [List.mem_singleton] at he he'; subst he; subst he'
        revert c c' hec hec' hfc hfc'; decide)
      (fun _ _ p f q hq _ _ _ ⟨g, hg, _⟩ ↦ by
        cases p with
        | nil => cases hq; simp at hg
        | cons _ p' => cases p' <;> simp at hq)
  -- Step 2: Chain lemma on `[e02, e03, e04]` (uses `s e03 t023 t023 ≠ 0` and inv!)
  have hCL_234 : ChainLemma Contains [e02, e03, e04] Ωc := by
    have hsplit : [e02, e03, e04] = [e02] ++ [e03, e04] := rfl
    rw [hsplit]
    refine chainLemma_append_tight
      (chainLemma_of_subsingleton _ (by decide) fun _ he _ hf ↦ by simp_all)
      hCL_34 (fun a ha ↦ ha.1.good.goodOn _) (by decide)
      (by
        simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil, and_true]
        refine ⟨fun c ⟨e, he, hec⟩ ⟨h1, h2⟩ ↦ ?_, fun _ h ↦ absurd h (by simp)⟩
        simp only [List.mem_singleton] at he; subst he
        have : ∀ t : Tri 4, Contains e02 t → Contains e03 t → Contains e04 t → False := by decide
        exact this c hec h1 h2)
      (fun f hf c c' ⟨e, he, hec⟩ ⟨e', he', hec'⟩ hfc hfc' ↦ by
        simp only [List.mem_singleton] at he he'; subst he; subst he'
        simp only [List.mem_cons] at hf
        rcases hf with rfl | rfl | h
        · have : ∀ t t' : Tri 4, Contains e02 t → Contains e02 t' → Contains e03 t → Contains e03 t' → t = t' := by decide
          exact this c c' hec hec' hfc hfc'
        · have : ∀ t t' : Tri 4, Contains e02 t → Contains e02 t' → Contains e04 t → Contains e04 t' → t = t' := by decide
          exact this c c' hec hec' hfc hfc'
        · cases h)
      (fun a ha p f q hq c ⟨e, he, hec⟩ hfc ⟨g, hg, _⟩ ↦ by
        simp only [List.mem_singleton] at he; subst he
        cases p with
        | nil =>
          cases hq
          have hc : c = t023 := by
            have : ∀ t : Tri 4, Contains e02 t → Contains e03 t → t = t023 := by decide
            exact this c hec hfc
          subst hc; exact ⟨ha.1.e03_023, ha.1.e03_023_inv⟩
        | cons _ p' =>
          cases p' with
          | nil => cases hq; simp at hg
          | cons _ _ => simp at hq)
  -- Step 3: Chain lemma on `starFrom 4 0 1 = [e01, e02, e03, e04]` via `diag_star0_e01_of_codim2`!
  have hCL_star0 : ChainLemma Contains (starFrom 4 0 1) Ωc := by
    rw [star0_eq_list]
    intro a b ha hb hp
    have hdiag := diag_star0_e01_of_codim2 (ha.1.good.goodOn _) hb ha.2 ha.1.e03_034 ha.1.e03_034_inv hp
    set X := (b e01)⁻¹ * a e01 with hXdef
    have hbu : IsUnit (b e01).det := isUnit_iff_ne_zero.mpr (hb e01 (by simp)).2
    have hXd : X.det ≠ 0 := by
      rw [hXdef, det_mul]
      exact mul_ne_zero (isUnit_iff_ne_zero.mp (Matrix.isUnit_nonsing_inv_det _ hbu))
        (ha.1.good e01).2
    have hXsupp : SuppOn (Contains e01) X :=
      ((hb e01 (by simp)).1.inv (hb e01 (by simp)).2).mul (supported_iff.1 (ha.1.good e01).1)
    have hXdiag : X = diagonal fun c ↦ X c c := by
      ext x y
      by_cases hxy : x = y
      · subst hxy; simp
      · rw [hdiag x y hxy, diagonal_apply_ne _ hxy]
    have hdd : ∀ c, X c c ≠ 0 := by
      have := hXd; rw [hXdiag, det_diagonal] at this
      exact fun c ↦ Finset.prod_ne_zero_iff.mp this c (Finset.mem_univ c)
    set δ : Tri 4 → Kˣ := fun c ↦ Units.mk0 (X c c) (hdd c) with hδ
    have hXδ : X = dg δ := by rw [hXdiag]; rfl
    have hδ1 : ∀ c, ¬ Contains e01 c → δ c = 1 := fun c hc ↦ Units.ext (by
      simp [hδ, (hXsupp c hc).1 c])
    -- Also X is supported on Touched [e02, e03, e04] (since X = lprod [e02,e03,e04] b * (lprod [e02,e03,e04] a)⁻¹)
    have hX234_eq : X * lprod [e02, e03, e04] a = lprod [e02, e03, e04] b := by
      have hp' : b e01 * lprod [e02, e03, e04] b = a e01 * lprod [e02, e03, e04] a := hp
      rw [hXdef, mul_assoc, ← hp', ← mul_assoc, Matrix.nonsing_inv_mul _ hbu, one_mul]
    have ha234 : GoodOn Contains [e02, e03, e04] a := ha.1.good.goodOn _
    have hb234 : GoodOn Contains [e02, e03, e04] b := hb.of_cons
    have hPa_d := det_lprod_ne_zero (a := a) fun e he ↦ (ha234 e he).2
    have hXsuppT : SuppOn (Touched Contains [e02, e03, e04]) X := by
      have hXeq2 : X = lprod [e02, e03, e04] b * (lprod [e02, e03, e04] a)⁻¹ := by
        rw [← hX234_eq, mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hPa_d), mul_one]
      rw [hXeq2]
      exact (suppOn_lprod fun e he ↦ (hb234 e he).1).mul
        ((suppOn_lprod fun e he ↦ (ha234 e he).1).inv hPa_d)
    have hδT : ∀ c, ¬ Touched Contains [e02, e03, e04] c → δ c = 1 := fun c hc ↦ Units.ext (by
      simp [hδ, (hXsuppT c hc).1 c])
    obtain ⟨b', hb'c⟩ := absorbL b (by decide : ([e02, e03, e04] : List (Edge 4)).Nodup) δ⁻¹
      fun c hc ↦ by simp [hδT c hc]
    have hb'prod : lprod [e02, e03, e04] b' = lprod [e02, e03, e04] a := by
      have := chain_prod hb'c
      rw [dg_one, mul_one] at this
      rw [← this, ← hX234_eq, hXδ, ← mul_assoc, dg_inv_mul, one_mul]
    have cT := chain_trans (hCL_234 a b' ha (good_of_chain hb234 hb'c) hb'prod) hb'c
    simp only [one_mul, mul_one] at cT
    refine ⟨δ⁻¹, fun c hc ↦ by simp [hδ1 c hc], ?_, cT⟩
    rw [dg_one, one_mul]
    calc b e01 = b e01 * (dg δ * dg δ⁻¹) := by rw [dg_mul_inv, mul_one]
      _ = b e01 * X * dg δ⁻¹ := by rw [hXδ, ← mul_assoc]
      _ = a e01 * dg δ⁻¹ := by rw [hXdef, ← mul_assoc, Matrix.mul_nonsing_inv _ hbu, one_mul]
  -- Step 4: Chain lemma on `edgesFrom 4 1` (using `tail_ac` and `tail_bc` from `Star0Background`!)
  have hCL_tail : ChainLemma Contains (edgesFrom 4 1) Ωc := by
    intro a b ha hb hp
    -- Build an `OmegaNPeel` tuple agreeing with `a` on `edgesFrom 4 1` (and `1` on `starFrom 4 0 1`)!
    let a1 : Edge 4 → Matrix (Tri 4) (Tri 4) K := fun e ↦ if 1 ≤ e.lo then a e else 1
    have ha1_peel : OmegaNPeel a1 := by
      refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · dsimp only [a1]; split_ifs
        · exact (ha.1.good e).1
        · intro _ _ _; rfl
      · dsimp only [a1]; split_ifs
        · exact (ha.1.good e).2
        · simp
      · dsimp only [a1]; split_ifs with hlo
        · exact (ha.1.tail_ac t hlo ht).1
        · simp
      · dsimp only [a1]; split_ifs with hlo
        · exact (ha.1.tail_ac t hlo ht).2
        · simp
      · dsimp only [a1]; split_ifs with hlo
        · exact (ha.1.tail_bc t ht).1
        · simp
      · dsimp only [a1]; split_ifs with hlo
        · exact (ha.1.tail_bc t ht).2
        · simp
    have hcongr : ∀ e ∈ edgesFrom 4 1, a e = a1 e := fun e he ↦ by
      rw [mem_edgesFrom] at he; simp [a1, he]
    have hp1 : lprod (edgesFrom 4 1) b = lprod (edgesFrom 4 1) a1 := by
      rw [hp]; exact (lprod_edgesFrom1_congr fun e he ↦ (hcongr e he).symm).symm
    exact chain_congr (fun e he ↦ (hcongr e he).symm) (fun _ _ ↦ rfl)
      (chainLemma_edgesFrom_peel 4 1 (by omega) a1 b ha1_peel hb hp1)
  -- Step 5: Peel `starFrom 4 0 1` from `edgesFrom 4 1` via `chainLemma_append_tight`!
  have hCL_all : ChainLemma Contains (allEdges 4) Ωc := by
    rw [← edgesFrom_zero, edgesFrom_split]
    refine chainLemma_append_tight hCL_star0 hCL_tail (fun a ha ↦ ha.1.good.goodOn _) ?_ ?_ ?_ ?_
    · rw [← edgesFrom_split]; exact allEdges_nodup.filter _
    · refine (hsub.filter _).imp_of_mem fun {f g} hf hg hfg c ⟨e, he, hec⟩ ⟨hfc, hgc⟩ ↦ ?_
      rw [mem_edgesFrom] at hf hg; rw [mem_starFrom] at he
      have h₁ := tri_of_star hec he.1 hfc hf
      have h₂ := tri_of_star hec he.1 hgc hg
      unfold LexLt at hfg; omega
    · intro f hf c c' ⟨e, he, hec⟩ ⟨e', he', hec'⟩ hfc hfc'
      rw [mem_edgesFrom] at hf; rw [mem_starFrom] at he he'
      have h₁ := tri_of_star hec he.1 hfc hf
      have h₂ := tri_of_star hec' he'.1 hfc' hf
      exact tri_ext (by omega) (by omega) (by omega)
    · intro a ha p f q hsplit c ⟨e, he, hec⟩ hfc ⟨g, hg, _, _, _⟩
      have hf : f ∈ edgesFrom 4 1 := by rw [hsplit]; simp
      have hlt : LexLt f g := by
        have hpw : (edgesFrom 4 1).Pairwise LexLt := hsub.filter _
        rw [hsplit] at hpw
        exact (List.pairwise_cons.1 (List.pairwise_append.1 hpw).2.1).1 g hg
      rw [mem_edgesFrom] at hf; rw [mem_starFrom] at he
      have h₁ := tri_of_star hec he.1 hfc hf
      have hgl := g.lo_lt_hi; have hgh := g.hi_le
      unfold LexLt at hlt
      have hnotlast : ¬ (c.1.2.1.val + 1 = 4 ∧ c.1.2.2.val = 4) := by omega
      obtain rfl : f = c.bc := Edge.ext_iff'.2 ⟨show f.lo = c.1.2.1.val by omega,
        show f.hi = c.1.2.2.val by omega⟩
      exact ha.1.tail_bc c hnotlast
  intro s' hs' hp
  rw [tupleProduct_eq_lprod fun e ↦ (hs' e).1, tupleProduct_eq_lprod fun e ↦ (hbg.good e).1] at hp
  exact exists_tact_of_chain hbg.good hs' (hCL_all s s' ⟨hbg, hcodim⟩ (hs'.goodOn _) hp)

/-- **Exact codimension-2 sharpness on edge `(0, 2)` at `N = 4`:**
under `Star0Background s`, the 10-factor canonical-product fibre through `s` is a single
`TGauge 4 K` orbit **if and only if** `Edge02Codim2 s` holds. -/
theorem fibreIsOrbit4_iff_edge02Codim2 {s : Edge 4 → Matrix (Tri 4) (Tri 4) K}
    (hbg : Star0Background s) : FibreIsOrbitN 4 s ↔ Edge02Codim2 s := by
  refine ⟨fun hF ↦ ⟨?_, ?_, ?_, ?_⟩, fibreIsOrbit4_of_codim2 hbg⟩
  · rintro ⟨h1, h2⟩; exact not_fibreIsOrbit4_of_e02_row0_col1 hbg.good h1 h2 hF
  · rintro ⟨h1, h2⟩; exact not_fibreIsOrbit4_of_e02_row0_col2 hbg.good h1 h2 hF
  · rintro ⟨h1, h2⟩; exact not_fibreIsOrbit4_of_e02_col1_row0 hbg.good h1 h2 hF
  · rintro ⟨h1, h2⟩; exact not_fibreIsOrbit4_of_e02_col2_row0 hbg.good h1 h2 hF

/-! ### Strict separation `Omega4Peel ⊊ Omega4Sharp` (over every field `K`) -/

/-- The `3 × 3` matrix `[[0, 1, 1], [1, 1, 1], [1, 1, 0]]`, with `det = 1`, `B₀₀ = 0`, and
inverse `[[-1, 1, 0], [1, -1, 1], [0, 1, -1]]`. -/
def matB0 : Matrix (Fin 3) (Fin 3) K := !![0, 1, 1; 1, 1, 1; 1, 1, 0]

def matB0Inv : Matrix (Fin 3) (Fin 3) K := !![-1, 1, 0; 1, -1, 1; 0, 1, -1]

theorem matB0_mul_inv : (matB0 : Matrix (Fin 3) (Fin 3) K) * matB0Inv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matB0, matB0Inv, Matrix.mul_apply, Fin.sum_univ_three]

theorem matB0_inv_mul : (matB0Inv : Matrix (Fin 3) (Fin 3) K) * matB0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matB0, matB0Inv, Matrix.mul_apply, Fin.sum_univ_three]

theorem blockEmbed4_det_ne_zero {e : Edge 4} {M N : Matrix (Fin 3) (Fin 3) K} (h : M * N = 1) :
    (blockEmbed4 e M).det ≠ 0 := by
  intro hd
  have h1 := congrArg Matrix.det (show blockEmbed4 e M * blockEmbed4 e N = 1 by
    rw [← blockEmbed4_mul, h, blockEmbed4_one])
  rw [Matrix.det_mul, hd, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

theorem blockEmbed4_inv_eq {e : Edge 4} {M N : Matrix (Fin 3) (Fin 3) K} (h : N * M = 1) :
    (blockEmbed4 e M)⁻¹ = blockEmbed4 e N :=
  Matrix.inv_eq_left_inv (by rw [← blockEmbed4_mul, h, blockEmbed4_one])

/-- **Strict non-sharpness of `OmegaNPeel` at `N = 4` (every field `K`):**
putting `matB0 = [[0, 1, 1], [1, 1, 1], [1, 1, 0]]` on `(0, 2)` and `1` on the other 9 edges
yields a tuple whose 10-factor fibre IS a single `TGauge 4 K` orbit (`FibreIsOrbitN 4 s`),
even though `s (0, 2) t012 t012 = 0` violates `OmegaNPeel` (and `OmegaN`). -/
theorem exists_fibreIsOrbit4_not_omegaNPeel :
    ∃ s : Edge 4 → Matrix (Tri 4) (Tri 4) K, FibreIsOrbitN 4 s ∧ ¬ OmegaNPeel s := by
  let s : Edge 4 → Matrix (Tri 4) (Tri 4) K := fun e ↦ if e = e02 then blockEmbed4 e02 matB0 else 1
  have hbg : Star0Background s := by
    refine ⟨fun e ↦ ?_, ?_, ?_, ?_, ?_, fun t h1 _ ↦ ?_, fun t _ ↦ ?_⟩
    · dsimp only [s]; split_ifs with h
      · subst h; exact ⟨supported_blockEmbed4 _ _, blockEmbed4_det_ne_zero matB0_mul_inv⟩
      · exact ⟨fun _ _ _ ↦ rfl, by simp⟩
    · simp [s, show e03 ≠ e02 by decide]
    · simp [s, show e03 ≠ e02 by decide]
    · simp [s, show e03 ≠ e02 by decide]
    · simp [s, show e03 ≠ e02 by decide]
    · have hne : t.ac ≠ e02 := by
        intro h; have := (Edge.ext_iff'.1 h).1; simp [Tri.ac, Edge.lo, e02] at this; omega
      simp [s, hne]
    · have hne : t.bc ≠ e02 := by revert t; decide
      simp [s, hne]
  have hcodim : Edge02Codim2 s := by
    have hinv : (s e02)⁻¹ = blockEmbed4 e02 matB0Inv := by
      simp only [s, ↓reduceIte]; exact blockEmbed4_inv_eq matB0_inv_mul
    have ht12 : triPos e02 t012 = some 0 := by decide
    have ht23 : triPos e02 t023 = some 1 := by decide
    have ht24 : triPos e02 t024 = some 2 := by decide
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨_, h2⟩; simp [s, blockEmbed4, ht12, ht24, matB0] at h2
    · rintro ⟨_, h2⟩; simp [s, blockEmbed4, ht12, ht23, matB0] at h2
    · rintro ⟨h1, _⟩; simp [hinv, blockEmbed4, ht12, matB0Inv] at h1
    · rintro ⟨h1, _⟩; simp [hinv, blockEmbed4, ht12, matB0Inv] at h1
  refine ⟨s, fibreIsOrbit4_of_codim2 hbg hcodim, fun hΩ ↦ ?_⟩
  have h00 : s t012.ac t012 t012 ≠ 0 := hΩ.ac_ne t012 (by decide)
  have hac : t012.ac = e02 := by decide
  have ht12 : triPos e02 t012 = some 0 := by decide
  rw [hac] at h00
  simp [s, blockEmbed4, ht12, matB0] at h00

/-! ### Cross-block non-factorizability of `Omega4Sharp` -/

/-- `C = [[1, 1, 1], [1, 0, 1], [1, 1, 0]]`, with `det = 1`, `C₂₂ = 0`, and
inverse `[[-1, 1, 1], [1, -1, 0], [1, 0, -1]]`. -/
def matC0 : Matrix (Fin 3) (Fin 3) K := !![1, 1, 1; 1, 0, 1; 1, 1, 0]

def matC0Inv : Matrix (Fin 3) (Fin 3) K := !![-1, 1, 1; 1, -1, 0; 1, 0, -1]

theorem matC0_mul_inv : (matC0 : Matrix (Fin 3) (Fin 3) K) * matC0Inv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matC0, matC0Inv, Matrix.mul_apply, Fin.sum_univ_three]

/-- The explicit non-torus 4-factor deformation `(A', B', C', D')` of `(1, matB0, matC0, 1)`:
all four blocks have determinant `1` and integer entries in `{-2, -1, 0, 1, 2}`. -/
def defA' : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; 2, 1, 0; 0, 0, 1]
def defA'Inv : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; -2, 1, 0; 0, 0, 1]
def defB' : Matrix (Fin 3) (Fin 3) K := !![0, 1, -1; 1, 1, -1; 1, 1, -2]
def defB'Inv : Matrix (Fin 3) (Fin 3) K := !![-1, 1, 0; 1, 1, -1; 0, 1, -1]
def defC' : Matrix (Fin 3) (Fin 3) K := !![-1, 1, -1; 1, 0, 1; 1, 1, 0]
def defC'Inv : Matrix (Fin 3) (Fin 3) K := !![-1, -1, 1; 1, 1, 0; 1, 2, -1]
def defD' : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; 0, 1, 0; 0, 2, 1]
def defD'Inv : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; 0, 1, 0; 0, -2, 1]

private theorem defA'_mul_inv : (defA' : Matrix (Fin 3) (Fin 3) K) * defA'Inv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [defA', defA'Inv, Matrix.mul_apply, Fin.sum_univ_three]

private theorem defB'_mul_inv : (defB' : Matrix (Fin 3) (Fin 3) K) * defB'Inv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [defB', defB'Inv, Matrix.mul_apply, Fin.sum_univ_three]; try ring)

private theorem defC'_mul_inv : (defC' : Matrix (Fin 3) (Fin 3) K) * defC'Inv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [defC', defC'Inv, Matrix.mul_apply, Fin.sum_univ_three]; try ring)

private theorem defD'_mul_inv : (defD' : Matrix (Fin 3) (Fin 3) K) * defD'Inv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [defD', defD'Inv, Matrix.mul_apply, Fin.sum_univ_three]

private theorem cross_block_6x6_AB :
    IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.emb123 (defA' (K := K)) *
      IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.emb145 defB' =
      !![0, 0, 0, 1, -1, 0;
         0, 1, 0, 2, -2, 0;
         0, 0, 1, 0, 0, 0;
         1, 0, 0, 1, -1, 0;
         1, 0, 0, 1, -2, 0;
         0, 0, 0, 0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.emb123,
      IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.emb145, defA', defB',
      Matrix.mul_apply, Fin.sum_univ_six]; try ring)

private theorem cross_block_6x6_CD :
    IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.emb246 (defC' (K := K)) *
      IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.emb356 defD' =
      !![1, 0, 0, 0, 0, 0;
         0, -1, 0, 1, -2, -1;
         0, 0, 1, 0, 0, 0;
         0, 1, 0, 0, 2, 1;
         0, 0, 0, 0, 1, 0;
         0, 1, 0, 1, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.emb246,
      IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.emb356, defC', defD',
      Matrix.mul_apply, Fin.sum_univ_six]; try ring)

private theorem cross_block_6x6_eq :
    IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.emb123 (defA' (K := K)) *
    (IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.emb145 defB' *
    (IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.emb246 defC' *
    IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.emb356 defD')) =
    IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.emb145 matB0 *
    IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.emb246 matC0 := by
  rw [← mul_assoc, cross_block_6x6_AB, cross_block_6x6_CD]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.emb145,
      IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.emb246, matB0, matC0,
      Matrix.mul_apply, Fin.sum_univ_six]; try ring)

/-- Exact 4-factor matrix identity on `Matrix (Tri 4) (Tri 4) K`:
`blockEmbed4 e01 defA' * blockEmbed4 e02 defB' * blockEmbed4 e03 defC' * blockEmbed4 e04 defD'
  = blockEmbed4 e02 matB0 * blockEmbed4 e03 matC0`. -/
private theorem cross_block_star0_eq :
    blockEmbed4 e01 (defA' (K := K)) * (blockEmbed4 e02 defB' *
      (blockEmbed4 e03 defC' * blockEmbed4 e04 defD')) =
    blockEmbed4 e02 matB0 * blockEmbed4 e03 matC0 := by
  let idx : Fin 6 → Tri 4 := ![t012, t013, t014, t023, t024, t034]
  have h6 := cross_block_6x6_eq (K := K)
  -- Lift the 6×6 identity to 10×10 via `star0` support!
  have has0 : ∀ (e : Edge 4) (M : Matrix (Fin 3) (Fin 3) K),
      (e = e01 ∨ e = e02 ∨ e = e03 ∨ e = e04) →
      SuppOn (fun t : Tri 4 ↦ t.1.1.val = 0) (blockEmbed4 e M) := by
    intro e M he
    refine (supported_iff.1 (supported_blockEmbed4 e M)).mono fun t ht ↦ ?_
    rcases he with rfl | rfl | rfl | rfl <;> (revert t ht; decide)
  have hS_inj : Function.Injective idx := by
    intro a b h; revert a b h; decide
  have hS_iff : ∀ t : Tri 4, t.1.1.val = 0 ↔ t ∈ Finset.univ.image idx := by
    intro t; simp only [Finset.mem_image, Finset.mem_univ, true_and]; revert t; decide
  have hsub_mul : ∀ {P Q : Matrix (Tri 4) (Tri 4) K},
      SuppOn (fun t : Tri 4 ↦ t.1.1.val = 0) P →
      (P * Q).submatrix idx idx = P.submatrix idx idx * Q.submatrix idx idx := by
    intro P Q hP
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idx)),
      Finset.sum_image (fun _ _ _ _ h ↦ hS_inj h)]
    intro k _ hk
    have hk0 : ¬ (k.1.1.val = 0) := fun h ↦ hk ((hS_iff k).1 h)
    have hne : idx a ≠ k := fun h ↦ hk (h ▸ Finset.mem_image_of_mem idx (Finset.mem_univ a))
    rw [(hP k hk0).2 (idx a), Matrix.one_apply_ne hne, zero_mul]
  have h01 : (blockEmbed4 e01 (defA' (K := K))).submatrix idx idx =
      IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.emb123 defA' := by
    ext a b
    have htp : ∀ k : Fin 6, triPos e01 (idx k) = ![some 0, some 1, some 2, none, none, none] k := by
      decide
    simp only [Matrix.submatrix_apply, blockEmbed4, Matrix.of_apply, htp]
    fin_cases a <;> fin_cases b <;>
      simp [IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.emb123, hS_inj.eq_iff]
  have h02 : ∀ M : Matrix (Fin 3) (Fin 3) K, (blockEmbed4 e02 M).submatrix idx idx =
      IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.emb145 M := by
    intro M; ext a b
    have htp : ∀ k : Fin 6, triPos e02 (idx k) = ![some 0, none, none, some 1, some 2, none] k := by
      decide
    simp only [Matrix.submatrix_apply, blockEmbed4, Matrix.of_apply, htp]
    fin_cases a <;> fin_cases b <;>
      simp [IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.emb145, hS_inj.eq_iff]
  have h03 : ∀ M : Matrix (Fin 3) (Fin 3) K, (blockEmbed4 e03 M).submatrix idx idx =
      IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.emb246 M := by
    intro M; ext a b
    have htp : ∀ k : Fin 6, triPos e03 (idx k) = ![none, some 0, none, some 1, none, some 2] k := by
      decide
    simp only [Matrix.submatrix_apply, blockEmbed4, Matrix.of_apply, htp]
    fin_cases a <;> fin_cases b <;>
      simp [IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.emb246, hS_inj.eq_iff]
  have h04 : (blockEmbed4 e04 (defD' (K := K))).submatrix idx idx =
      IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.emb356 defD' := by
    ext a b
    have htp : ∀ k : Fin 6, triPos e04 (idx k) = ![none, none, some 0, none, some 1, some 2] k := by
      decide
    simp only [Matrix.submatrix_apply, blockEmbed4, Matrix.of_apply, htp]
    fin_cases a <;> fin_cases b <;>
      simp [IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3.emb356, hS_inj.eq_iff]
  have hLsupp : SuppOn (fun t : Tri 4 ↦ t.1.1.val = 0)
      (blockEmbed4 e01 (defA' (K := K)) * (blockEmbed4 e02 defB' *
        (blockEmbed4 e03 defC' * blockEmbed4 e04 defD'))) :=
    (has0 e01 _ (Or.inl rfl)).mul ((has0 e02 _ (Or.inr (Or.inl rfl))).mul
      ((has0 e03 _ (Or.inr (Or.inr (Or.inl rfl)))).mul (has0 e04 _ (Or.inr (Or.inr (Or.inr rfl))))))
  have hRsupp : SuppOn (fun t : Tri 4 ↦ t.1.1.val = 0)
      (blockEmbed4 e02 (matB0 (K := K)) * blockEmbed4 e03 matC0) :=
    (has0 e02 _ (Or.inr (Or.inl rfl))).mul (has0 e03 _ (Or.inr (Or.inr (Or.inl rfl))))
  have hsub_eq :
      (blockEmbed4 e01 (defA' (K := K)) * (blockEmbed4 e02 defB' *
        (blockEmbed4 e03 defC' * blockEmbed4 e04 defD'))).submatrix idx idx =
      (blockEmbed4 e02 (matB0 (K := K)) * blockEmbed4 e03 matC0).submatrix idx idx := by
    rw [hsub_mul (has0 e01 _ (Or.inl rfl)),
      hsub_mul (has0 e02 _ (Or.inr (Or.inl rfl))),
      hsub_mul (has0 e03 _ (Or.inr (Or.inr (Or.inl rfl)))),
      hsub_mul (has0 e02 _ (Or.inr (Or.inl rfl))),
      h01, h02, h02, h03, h03, h04, h6]
  ext i j
  by_cases hi : i.1.1.val = 0
  · by_cases hj : j.1.1.val = 0
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 ((hS_iff i).1 hi)
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 ((hS_iff j).1 hj)
      exact congrFun (congrFun hsub_eq a) b
    · rw [(hLsupp j hj).2 i, (hRsupp j hj).2 i]
  · rw [(hLsupp i hi).1 j, (hRsupp i hi).1 j]

/-- **Cross-block non-factorizability of `Omega4Sharp`:**
over every field `K` with `(2 : K) ≠ 0`, there exists a `GoodN` tuple `s` at `N = 4` such that:
- `s` satisfies `Edge02Codim2 s` (and every block has no codimension-2 degeneracy: only
  `s e02 t012 t012 = 0` and `s e03 t034 t034 = 0`, all other 8 blocks are `1`);
- yet `¬ FibreIsOrbitN 4 s`, because an explicit 4-factor invertible deformation `(defA', defB',
  defC', defD')` on `star0` preserves the 10-factor canonical product outside the `TGauge 4 K`
  orbit! Hence the sharp locus `Omega4Sharp` is **not** a product of single-block conditions. -/
theorem not_fibreIsOrbit4_cross_block_02_03 (h2 : (2 : K) ≠ 0) :
    ∃ s : Edge 4 → Matrix (Tri 4) (Tri 4) K,
      GoodN s ∧ Edge02Codim2 s ∧ ¬ FibreIsOrbitN 4 s := by
  let s : Edge 4 → Matrix (Tri 4) (Tri 4) K := fun e ↦
    if e = e02 then blockEmbed4 e02 matB0
    else if e = e03 then blockEmbed4 e03 matC0
    else 1
  have hs : GoodN s := by
    intro e; dsimp only [s]; split_ifs with h2' h3'
    · subst h2'; exact ⟨supported_blockEmbed4 _ _, blockEmbed4_det_ne_zero matB0_mul_inv⟩
    · subst h3'; exact ⟨supported_blockEmbed4 _ _, blockEmbed4_det_ne_zero matC0_mul_inv⟩
    · exact ⟨fun _ _ _ ↦ rfl, by simp⟩
  have hcodim : Edge02Codim2 s := by
    have hinv : (s e02)⁻¹ = blockEmbed4 e02 matB0Inv := by
      simp only [s, ↓reduceIte]; exact blockEmbed4_inv_eq matB0_inv_mul
    have ht12 : triPos e02 t012 = some 0 := by decide
    have ht23 : triPos e02 t023 = some 1 := by decide
    have ht24 : triPos e02 t024 = some 2 := by decide
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨_, h⟩; simp [s, blockEmbed4, ht12, ht24, matB0] at h
    · rintro ⟨_, h⟩; simp [s, blockEmbed4, ht12, ht23, matB0] at h
    · rintro ⟨h, _⟩; simp [hinv, blockEmbed4, ht12, matB0Inv] at h
    · rintro ⟨h, _⟩; simp [hinv, blockEmbed4, ht12, matB0Inv] at h
  refine ⟨s, hs, hcodim, fun hF ↦ ?_⟩
  let s' : Edge 4 → Matrix (Tri 4) (Tri 4) K := fun e ↦
    if e = e01 then blockEmbed4 e01 defA'
    else if e = e02 then blockEmbed4 e02 defB'
    else if e = e03 then blockEmbed4 e03 defC'
    else if e = e04 then blockEmbed4 e04 defD'
    else 1
  have hs' : GoodN s' := by
    intro e; dsimp only [s']; split_ifs with h1 h2' h3' h4'
    · subst h1; exact ⟨supported_blockEmbed4 _ _, blockEmbed4_det_ne_zero defA'_mul_inv⟩
    · subst h2'; exact ⟨supported_blockEmbed4 _ _, blockEmbed4_det_ne_zero defB'_mul_inv⟩
    · subst h3'; exact ⟨supported_blockEmbed4 _ _, blockEmbed4_det_ne_zero defC'_mul_inv⟩
    · subst h4'; exact ⟨supported_blockEmbed4 _ _, blockEmbed4_det_ne_zero defD'_mul_inv⟩
    · exact ⟨fun _ _ _ ↦ rfl, by simp⟩
  have hp : tupleProduct blockProj s' = tupleProduct blockProj s := by
    rw [tupleProduct_eq_lprod fun e ↦ (hs' e).1, tupleProduct_eq_lprod fun e ↦ (hs e).1,
      allEdges_four_eq]
    simp only [lprod_cons]
    have htail : lprod (edgesFrom 4 1) s' = lprod (edgesFrom 4 1) s :=
      lprod_edgesFrom1_congr fun e he ↦ by
        have h1 : e ≠ e01 := fun h ↦ e01_not_mem_tail (h ▸ he)
        have h2' : e ≠ e02 := fun h ↦ (by decide : e02 ∉ edgesFrom 4 1) (h ▸ he)
        have h3' : e ≠ e03 := fun h ↦ e03_not_mem_tail (h ▸ he)
        have h4' : e ≠ e04 := fun h ↦ e04_not_mem_tail (h ▸ he)
        simp [s', s, h1, h2', h3', h4']
    rw [htail]
    have hs1 : s e01 = 1 := by simp [s, show e01 ≠ e02 by decide, show e01 ≠ e03 by decide]
    have hs2 : s e02 = blockEmbed4 e02 matB0 := by simp [s]
    have hs3 : s e03 = blockEmbed4 e03 matC0 := by simp [s, show e03 ≠ e02 by decide]
    have hs4 : s e04 = 1 := by simp [s, show e04 ≠ e02 by decide, show e04 ≠ e03 by decide]
    have hs'1 : s' e01 = blockEmbed4 e01 defA' := by simp [s']
    have hs'2 : s' e02 = blockEmbed4 e02 defB' := by simp [s', show e02 ≠ e01 by decide]
    have hs'3 : s' e03 = blockEmbed4 e03 defC' := by
      simp [s', show e03 ≠ e01 by decide, show e03 ≠ e02 by decide]
    have hs'4 : s' e04 = blockEmbed4 e04 defD' := by
      simp [s', show e04 ≠ e01 by decide, show e04 ≠ e02 by decide, show e04 ≠ e03 by decide]
    rw [hs1, hs2, hs3, hs4, hs'1, hs'2, hs'3, hs'4, one_mul, one_mul]
    calc blockEmbed4 e01 (defA' (K := K)) * (blockEmbed4 e02 defB' *
            (blockEmbed4 e03 defC' * (blockEmbed4 e04 defD' * lprod (edgesFrom 4 1) s)))
        = (blockEmbed4 e01 defA' * (blockEmbed4 e02 defB' *
            (blockEmbed4 e03 defC' * blockEmbed4 e04 defD'))) * lprod (edgesFrom 4 1) s := by
          simp only [mul_assoc]
      _ = (blockEmbed4 e02 matB0 * blockEmbed4 e03 matC0) * lprod (edgesFrom 4 1) s := by
          rw [cross_block_star0_eq]
      _ = blockEmbed4 e02 matB0 * (blockEmbed4 e03 matC0 * lprod (edgesFrom 4 1) s) := by
          simp only [mul_assoc]
  have hs0 : s e01 = 1 := by simp [s, show e01 ≠ e02 by decide, show e01 ≠ e03 by decide]
  have h1 : s' e01 = s e01 * blockEmbed4 e01 defA' := by simp [s', hs0]
  have ht13 : triPos e01 t013 = some 1 := by decide
  have ht12 : triPos e01 t012 = some 0 := by decide
  exact not_in_torus_orbit_of_e01_mul (hs e01).2 h1 (p := t013) (q := t012) (by decide)
    (by simp [blockEmbed4, ht13, ht12, defA', h2]) (hF s' hs' hp)

end IntegrableSystems.Simplex.OP6HigherN
