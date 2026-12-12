module

public import IntegrableSystems.Simplex.GaugeClass2.Sharp

/-!
# Slot-`3` sharpness of `Omega6`

`GaugeClass2.Sharp` shows that the slot-`1` and slot-`4` diagonal conditions of `Omega6` are
necessary for `FibreIsOrbit` on every invertible six-tuple, but proves the slot-`3` conditions
necessary only when `s₁ = s₂ = 1`. This file removes that restriction:

* `not_fibreIsOrbit_of_slot3_a_general`: for every invertible six-tuple `s` over any field,
  `s₃₀₀ = 0 → ¬ FibreIsOrbit s`.
* `not_fibreIsOrbit_of_slot3_d_general`: likewise `s₃₁₁ = 0 → ¬ FibreIsOrbit s`.
* `omega6_iff_fibreIsOrbit_of_det`: on all invertible six-tuples, `Omega6 s ↔ FibreIsOrbit s`.

## The deformation for `s₃₀₀ = 0`

Write `W = P₀₁(s₀) P₀₂(s₁) P₁₂(s₂)` and `V = P₀₃(s₃) P₁₃(s₄) P₂₃(s₅)`, so `prod6 s = W V`.
For `R = 1 + a E₁₀ + b E₂₀ + c E₂₁` we produce a six-tuple `s'` with
`W' = W R` and `V' = R⁻¹ V` (`W3_defA`, `V3_defA`), hence the same product:

* On the `V` side, `s₃₀₀ = 0` lets `R⁻¹` pass through `P₀₃(s₃)` and `P₁₃(s₄)` into `P₂₃`,
  provided `c (a κ - s₄₀₀) = b κ` with `κ = s₃₀₁ s₄₁₀`.
* On the `W` side, `P₁₂(s₂) R` moves `E₁₀, E₂₀` to the left as `1 + α E₁₀ + β E₂₀`, the `E₂₀`
  part is absorbed into `s₁`, and the `E₁₀` part passes through `P₀₂(s₁ L(β))` into
  `P₀₁ · P₁₂`, which needs `α = 0` or `(s₁ L(β))₀₀ ≠ 0` (encoded by a scalar `q` with
  `q · (s₁ L(β))₀₀ = α`).

If `s'` were `act6 g s`, then `W' = W · diag(q₀, q₁, q₂, 1)` (`W3_act6`), so `R` would be
diagonal; this fails as soon as `(a, b) ≠ 0` (`not_mem_orbit_defA`). A parameter choice with
`(a, b) ≠ 0` satisfying both side conditions exists whenever `s₁₀₀ ≠ 0` and `s₄₀₀ ≠ 0`
(`exists_params`, a four-step case split that also works over `𝔽₂`); the remaining cases are
the slot-`1` and slot-`4` theorems of `GaugeClass2.Sharp`.

## The case `s₃₁₁ = 0`

The anti-automorphism `τ(M)ᵢⱼ = M_{3-j, 3-i}` of `4 × 4` matrices maps the canonical product of
`s` to the canonical product of `sig s = (s̃₅, s̃₄, s̃₂, s̃₃, s̃₁, s̃₀)`, where `s̃ = flip2 s` swaps
the diagonal entries (`prod6_sig`), and maps gauge orbits to gauge orbits (`sig_act6`). So
`FibreIsOrbit s → FibreIsOrbit (sig s)`, and `(sig s)₃₀₀ = s₃₁₁` reduces this case to the first.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass3

open Matrix GroupTetrahedronMaps RefactorizationPrinciple TrackT.LaxEmbeddingBridge
open TrackT.InvertibleLaxEmbedding GaugeClass GaugeClass2

variable {K : Type*} [Field K]

/-! ### Elementary matrices -/

/-- `[[1, 0], [t, 1]]`. -/
def lw (t : K) : Matrix (Fin 2) (Fin 2) K := !![1, 0; t, 1]

theorem det_lw (t : K) : (lw t).det = 1 := by
  simp [lw, Matrix.det_fin_two]

@[simp] theorem lw_00 (t : K) : lw t 0 0 = 1 := rfl
@[simp] theorem lw_01 (t : K) : lw t 0 1 = 0 := rfl
@[simp] theorem lw_10 (t : K) : lw t 1 0 = t := rfl
@[simp] theorem lw_11 (t : K) : lw t 1 1 = 1 := rfl
@[simp] theorem upp_00 (t : K) : upp t 0 0 = 1 := rfl
@[simp] theorem upp_01 (t : K) : upp t 0 1 = t := rfl
@[simp] theorem upp_10 (t : K) : upp t 1 0 = 0 := rfl
@[simp] theorem upp_11 (t : K) : upp t 1 1 = 1 := rfl

/-- The lower unipotent `4 × 4` matrix `1 + a E₁₀ + b E₂₀ + c E₂₁`. -/
def lowR (a b c : K) : Matrix (Fin 4) (Fin 4) K :=
  !![1, 0, 0, 0; a, 1, 0, 0; b, c, 1, 0; 0, 0, 0, 1]

/-- The inverse of `lowR a b c`. -/
def lowRinv (a b c : K) : Matrix (Fin 4) (Fin 4) K :=
  !![1, 0, 0, 0; -a, 1, 0, 0; c * a - b, -c, 1, 0; 0, 0, 0, 1]

theorem lowR_mul_lowRinv (a b c : K) : lowR a b c * lowRinv a b c = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowR, lowRinv, Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals ring

/-! ### The deformation for `s₃₀₀ = 0` -/

/-- The deformed six-tuple for slot `3`, case `s₃₀₀ = 0`, with parameters `a, b, c` of
`R = 1 + a E₁₀ + b E₂₀ + c E₂₁` and the auxiliary scalar `q`. -/
def defA (s : Blocks K) (a b c q : K) : Blocks K :=
  ![s 0 * lw q,
    s 1 * lw (s 2 1 0 * a + s 2 1 1 * b),
    upp (-(q * s 1 0 1)) * s 2 * lw c,
    s 3,
    upp (-(a * s 3 0 1)) * s 4,
    upp (-(c * (s 4 0 1 - a * s 3 0 1 * s 4 1 1)) - b * s 3 0 1 * s 4 1 1) * s 5]

theorem det_defA {s : Blocks K} (hs : ∀ i, (s i).det ≠ 0) (a b c q : K) (i : Fin 6) :
    (defA s a b c q i).det ≠ 0 := by
  fin_cases i <;>
    simp [defA, Matrix.det_mul, det_lw, det_upp, hs 0, hs 1, hs 2, hs 3, hs 4, hs 5]

/-- The face-`012` part of the deformed tuple is `W R`. -/
theorem W3_defA (s : Blocks K) (a b c q : K)
    (hq : q * (s 1 0 0 + s 1 0 1 * (s 2 1 0 * a + s 2 1 1 * b)) = s 2 0 0 * a + s 2 0 1 * b) :
    W3 (defA s a b c q 0) (defA s a b c q 1) (defA s a b c q 2) =
      W3 (s 0) (s 1) (s 2) * lowR a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [defA, W3, planeFactor, lowR, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    first
      | ring1
      | linear_combination (s 0 0 1) * hq
      | linear_combination (s 0 1 1) * hq

/-- The part through coordinate `3` of the deformed tuple is `R⁻¹ V`. -/
theorem V3_defA {s : Blocks K} (h : s 3 0 0 = 0) {a b c q : K}
    (hc : c * (a * (s 3 0 1 * s 4 1 0) - s 4 0 0) = b * (s 3 0 1 * s 4 1 0)) :
    V3 (defA s a b c q 3) (defA s a b c q 4) (defA s a b c q 5) =
      lowRinv a b c * V3 (s 3) (s 4) (s 5) := by
  rw [V3_eq, V3_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [defA, lowRinv, Matrix.mul_apply, Fin.sum_univ_succ, h] <;>
    first
      | ring1
      | linear_combination hc
      | linear_combination -hc

theorem prod6_defA {s : Blocks K} (h : s 3 0 0 = 0) {a b c q : K}
    (hc : c * (a * (s 3 0 1 * s 4 1 0) - s 4 0 0) = b * (s 3 0 1 * s 4 1 0))
    (hq : q * (s 1 0 0 + s 1 0 1 * (s 2 1 0 * a + s 2 1 1 * b)) = s 2 0 0 * a + s 2 0 1 * b) :
    prod6 (defA s a b c q) = prod6 s := by
  rw [prod6_eq, prod6_eq, W3_defA s a b c q hq, V3_defA h hc, mul_assoc, ← mul_assoc (lowR a b c),
    lowR_mul_lowRinv, one_mul]

/-! ### The face-`012` part of a gauge transform -/

private theorem cancel_diag' {D E : Fin 4 → K} (h : ∀ r, D r * E r = 1)
    (Y : Matrix (Fin 4) (Fin 4) K) : diagonal D * (diagonal E * Y) = Y := by
  rw [← mul_assoc, Matrix.diagonal_mul_diagonal]
  have : (fun r ↦ D r * E r) = fun _ ↦ (1 : K) := funext h
  rw [this, Matrix.diagonal_one, one_mul]

/-- The gauge multiplies the face-`012` part of the product on the right by
`diag(q₀, q₁, q₂, 1)`. -/
theorem W3_act6 (g : Gauge6 K) (s : Blocks K) :
    W3 (act6 g s 0) (act6 g s 1) (act6 g s 2) =
      W3 (s 0) (s 1) (s 2) * diagonal ![(g.2 0 : K), g.2 1, g.2 2, 1] := by
  obtain ⟨p, q⟩ := g
  let D1 : Fin 4 → K := ![p 0, p 1, 1, 1]
  let E1 : Fin 4 → K := ![((p 0)⁻¹ : Kˣ), ((p 1)⁻¹ : Kˣ), 1, 1]
  let D2 : Fin 4 → K := ![q 0, p 1, p 2, 1]
  let E2 : Fin 4 → K := ![((q 0)⁻¹ : Kˣ), ((p 1)⁻¹ : Kˣ), ((p 2)⁻¹ : Kˣ), 1]
  let D3 : Fin 4 → K := ![q 0, q 1, q 2, 1]
  have c1 : ∀ r, D1 r * E1 r = 1 := by intro r; fin_cases r <;> simp [D1, E1]
  have c2 : ∀ r, D2 r * E2 r = 1 := by intro r; fin_cases r <;> simp [D2, E2]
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
  rw [W3, W3, f0, f1, f2]
  simp only [mul_assoc, cancel_diag' c1, cancel_diag' c2]
  rfl

/-- The deformed tuple is not in the gauge orbit as soon as `(a, b) ≠ 0`. -/
theorem not_mem_orbit_defA {s : Blocks K} (hs : ∀ i, (s i).det ≠ 0) {a b c q : K}
    (hab : a ≠ 0 ∨ b ≠ 0)
    (hq : q * (s 1 0 0 + s 1 0 1 * (s 2 1 0 * a + s 2 1 1 * b)) = s 2 0 0 * a + s 2 0 1 * b) :
    ¬ ∃ g : Gauge6 K, defA s a b c q = act6 g s := by
  rintro ⟨g, hg⟩
  have e : W3 (s 0) (s 1) (s 2) * lowR a b c =
      W3 (s 0) (s 1) (s 2) * diagonal ![(g.2 0 : K), g.2 1, g.2 2, 1] := by
    rw [← W3_defA s a b c q hq, hg, W3_act6]
  have e' := (isUnit_W3 (hs 0) (hs 1) (hs 2)).mul_left_cancel e
  have ea : a = 0 := by simpa [lowR] using congrFun (congrFun e' 1) 0
  have eb : b = 0 := by simpa [lowR] using congrFun (congrFun e' 2) 0
  rcases hab with h | h
  exacts [h ea, h eb]

/-! ### Choice of the parameters -/

private theorem exists_q {D α : K} (h : α = 0 ∨ D ≠ 0) : ∃ q : K, q * D = α := by
  rcases h with h | h
  · exact ⟨0, by simp [h]⟩
  · exact ⟨α / D, div_mul_cancel₀ α h⟩

/-- Parameters for the deformation exist when `Y₀₀ ≠ 0`, `Z` is invertible and `m ≠ 0`
(here `Y = s₁`, `Z = s₂`, `κ = s₃₀₁ s₄₁₀`, `m = s₄₀₀`). The case split is needed over `𝔽₂`. -/
theorem exists_params {Y Z : Matrix (Fin 2) (Fin 2) K} (κ m : K) (hY : Y 0 0 ≠ 0)
    (hZ : Z.det ≠ 0) (hm : m ≠ 0) :
    ∃ a b c q : K, (a ≠ 0 ∨ b ≠ 0) ∧ c * (a * κ - m) = b * κ ∧
      q * (Y 0 0 + Y 0 1 * (Z 1 0 * a + Z 1 1 * b)) = Z 0 0 * a + Z 0 1 * b := by
  rw [Matrix.det_fin_two] at hZ
  -- Step 1: `(a, b) = (0, 1)`.
  by_cases h1 : Z 0 1 = 0 ∨ Y 0 0 + Y 0 1 * (Z 1 0 * 0 + Z 1 1 * 1) ≠ 0
  · obtain ⟨q, hq⟩ := exists_q (D := Y 0 0 + Y 0 1 * (Z 1 0 * 0 + Z 1 1 * 1))
      (α := Z 0 0 * 0 + Z 0 1 * 1) (by simpa using h1)
    refine ⟨0, 1, -κ / m, q, Or.inr one_ne_zero, ?_, hq⟩
    field_simp
    ring
  push Not at h1
  obtain ⟨hZ01, hD01⟩ := h1
  simp only [mul_zero, zero_add, mul_one] at hD01
  -- Step 2: `(a, b) = (Z₀₁, -Z₀₀)`, so `α = 0`.
  by_cases h2 : Z 0 1 * κ - m ≠ 0 ∨ Z 0 0 * κ = 0
  · obtain ⟨c, hc⟩ : ∃ c : K, c * (Z 0 1 * κ - m) = -Z 0 0 * κ := by
      rcases h2 with h2 | h2
      · exact ⟨-Z 0 0 * κ / (Z 0 1 * κ - m), div_mul_cancel₀ _ h2⟩
      · exact ⟨0, by rw [neg_mul, h2]; simp⟩
    exact ⟨Z 0 1, -Z 0 0, c, 0, Or.inl hZ01, hc, by ring⟩
  push Not at h2
  obtain ⟨h2a, h2b⟩ := h2
  have hZ00 : Z 0 0 ≠ 0 := fun h ↦ h2b (by rw [h, zero_mul])
  -- Step 3: `(a, b) = (1, 0)`.
  by_cases h3 : Y 0 0 + Y 0 1 * (Z 1 0 * 1 + Z 1 1 * 0) ≠ 0
  · obtain ⟨q, hq⟩ := exists_q (α := Z 0 0 * 1 + Z 0 1 * 0) (Or.inr h3)
    exact ⟨1, 0, 0, q, Or.inl one_ne_zero, by ring, hq⟩
  push Not at h3
  simp only [mul_one, mul_zero, add_zero] at h3
  -- Step 4: now `Z₁₀ = Z₁₁`, `Z₀₀ ≠ Z₀₁`; take `(a, b) = (0, t)` with `t ∉ {0, 1}`.
  have hY01 : Y 0 1 ≠ 0 := by
    intro h
    rw [h, zero_mul, add_zero] at h3
    exact hY h3
  have hZ1 : Z 1 0 = Z 1 1 := by
    have : Y 0 1 * (Z 1 0 - Z 1 1) = 0 := by linear_combination h3 - hD01
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hY01)
  have hne : Z 0 0 ≠ Z 0 1 := by
    intro h
    apply hZ
    rw [h, hZ1]
    ring
  obtain ⟨t, ht0, ht1⟩ : ∃ t : K, t ≠ 0 ∧ t ≠ 1 := by
    by_cases h : Z 0 0 = 1
    · exact ⟨Z 0 1, hZ01, fun h' ↦ hne (h.trans h'.symm)⟩
    · exact ⟨Z 0 0, hZ00, h⟩
  have hD : Y 0 0 + Y 0 1 * (Z 1 0 * 0 + Z 1 1 * t) ≠ 0 := by
    have : Y 0 0 + Y 0 1 * (Z 1 0 * 0 + Z 1 1 * t) = Y 0 0 * (1 - t) := by
      linear_combination t * hD01
    rw [this]
    exact mul_ne_zero hY (sub_ne_zero.mpr (Ne.symm ht1))
  obtain ⟨q, hq⟩ := exists_q (α := Z 0 0 * 0 + Z 0 1 * t) (Or.inr hD)
  refine ⟨0, t, -(t * κ) / m, q, Or.inr ht0, ?_, hq⟩
  field_simp
  ring

/-! ### Slot `3`, case `s₃₀₀ = 0` -/

/-- For every invertible six-tuple over any field, `s₃₀₀ = 0` forces the fibre of the canonical
product through `s` to be strictly larger than the gauge orbit. -/
theorem not_fibreIsOrbit_of_slot3_a_general {s : Blocks K} (hs : ∀ i, (s i).det ≠ 0)
    (h : s 3 0 0 = 0) : ¬ FibreIsOrbit s := by
  by_cases h1 : s 1 0 0 = 0
  · exact not_fibreIsOrbit_of_slot1_a hs h1
  by_cases h4 : s 4 0 0 = 0
  · exact not_fibreIsOrbit_of_slot4_a hs h4
  obtain ⟨a, b, c, q, hab, hc, hq⟩ :=
    exists_params (Y := s 1) (Z := s 2) (s 3 0 1 * s 4 1 0) (s 4 0 0) h1 (hs 2) h4
  intro hF
  exact not_mem_orbit_defA hs hab hq (hF _ (det_defA hs a b c q) (prod6_defA h hc hq))

/-! ### The reversal symmetry -/

/-- `J Mᵀ J` for the `2 × 2` antidiagonal `J`: swaps the diagonal entries. -/
def flip2 (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![M 1 1, M 0 1; M 1 0, M 0 0]

omit [Field K] in
@[simp] theorem flip2_00 (M : Matrix (Fin 2) (Fin 2) K) : flip2 M 0 0 = M 1 1 := rfl
omit [Field K] in
@[simp] theorem flip2_01 (M : Matrix (Fin 2) (Fin 2) K) : flip2 M 0 1 = M 0 1 := rfl
omit [Field K] in
@[simp] theorem flip2_10 (M : Matrix (Fin 2) (Fin 2) K) : flip2 M 1 0 = M 1 0 := rfl
omit [Field K] in
@[simp] theorem flip2_11 (M : Matrix (Fin 2) (Fin 2) K) : flip2 M 1 1 = M 0 0 := rfl

theorem det_flip2 (M : Matrix (Fin 2) (Fin 2) K) : (flip2 M).det = M.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [flip2_00, flip2_01, flip2_10, flip2_11]
  ring

omit [Field K] in
theorem flip2_flip2 (M : Matrix (Fin 2) (Fin 2) K) : flip2 (flip2 M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The anti-automorphism `τ(M)ᵢⱼ = M_{3-j, 3-i}` of `4 × 4` matrices. -/
def rev4 (M : Matrix (Fin 4) (Fin 4) K) : Matrix (Fin 4) (Fin 4) K :=
  fun i j ↦ M (Fin.rev j) (Fin.rev i)

omit [Field K] in
theorem rev4_rev4 (M : Matrix (Fin 4) (Fin 4) K) : rev4 (rev4 M) = M := by
  ext i j
  simp [rev4]

theorem rev4_mul (M N : Matrix (Fin 4) (Fin 4) K) : rev4 (M * N) = rev4 N * rev4 M := by
  ext i j
  simp only [rev4, Matrix.mul_apply]
  exact Fintype.sum_equiv Fin.revPerm _ _ (fun k ↦ by simp [mul_comm])

theorem rev4_pf01 (M : Matrix (Fin 2) (Fin 2) K) :
    rev4 (planeFactor 0 1 M) = planeFactor 2 3 (flip2 M) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem rev4_pf02 (M : Matrix (Fin 2) (Fin 2) K) :
    rev4 (planeFactor 0 2 M) = planeFactor 1 3 (flip2 M) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem rev4_pf12 (M : Matrix (Fin 2) (Fin 2) K) :
    rev4 (planeFactor 1 2 M) = planeFactor 1 2 (flip2 M) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem rev4_pf03 (M : Matrix (Fin 2) (Fin 2) K) :
    rev4 (planeFactor 0 3 M) = planeFactor 0 3 (flip2 M) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem rev4_pf13 (M : Matrix (Fin 2) (Fin 2) K) :
    rev4 (planeFactor 1 3 M) = planeFactor 0 2 (flip2 M) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem rev4_pf23 (M : Matrix (Fin 2) (Fin 2) K) :
    rev4 (planeFactor 2 3 M) = planeFactor 0 1 (flip2 M) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem pf03_mul_pf12 (M N : Matrix (Fin 2) (Fin 2) K) :
    planeFactor 0 3 M * planeFactor 1 2 N = planeFactor 1 2 N * planeFactor 0 3 M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeFactor, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The six-tuple whose canonical product is `τ` of the canonical product of `s`. -/
def sig (s : Blocks K) : Blocks K :=
  ![flip2 (s 5), flip2 (s 4), flip2 (s 2), flip2 (s 3), flip2 (s 1), flip2 (s 0)]

omit [Field K] in
theorem sig_sig (s : Blocks K) : sig (sig s) = s := by
  funext i
  fin_cases i <;> simp [sig, flip2_flip2]

theorem det_sig {s : Blocks K} (hs : ∀ i, (s i).det ≠ 0) (i : Fin 6) : (sig s i).det ≠ 0 := by
  fin_cases i <;> simp [sig, det_flip2, hs 0, hs 1, hs 2, hs 3, hs 4, hs 5]

theorem prod6_sig (s : Blocks K) : prod6 (sig s) = rev4 (prod6 s) := by
  rw [prod6_def, prod6_def]
  simp only [rev4_mul, rev4_pf01, rev4_pf02, rev4_pf12, rev4_pf03, rev4_pf13, rev4_pf23, sig,
    Matrix.cons_val, mul_assoc]
  rw [← mul_assoc (planeFactor 0 3 _) (planeFactor 1 2 _), pf03_mul_pf12, mul_assoc]

/-- The gauge element corresponding to `g` under the reversal symmetry. -/
def gsig (g : Gauge6 K) : Gauge6 K :=
  (![(g.2 3)⁻¹, (g.2 2)⁻¹, (g.2 1)⁻¹, (g.2 0)⁻¹], ![(g.1 3)⁻¹, (g.1 2)⁻¹, (g.1 1)⁻¹, (g.1 0)⁻¹])

theorem sig_act6 (g : Gauge6 K) (s : Blocks K) : sig (act6 g s) = act6 (gsig g) (sig s) := by
  funext i
  ext k l
  fin_cases i <;> fin_cases k <;> fin_cases l <;>
    simp [sig, act6, gsig] <;> ring

/-- Gauge-orbit fibres are preserved by the reversal symmetry. -/
theorem fibreIsOrbit_sig {s : Blocks K} (hF : FibreIsOrbit s) : FibreIsOrbit (sig s) := by
  intro t ht hp
  have hp' : prod6 (sig t) = prod6 s := by
    rw [prod6_sig, hp, prod6_sig, rev4_rev4]
  obtain ⟨g, hg⟩ := hF (sig t) (det_sig ht) hp'
  exact ⟨gsig g, by rw [← sig_sig t, hg, sig_act6]⟩

/-! ### Slot `3`, case `s₃₁₁ = 0`, and the characterization -/

/-- For every invertible six-tuple over any field, `s₃₁₁ = 0` forces the fibre of the canonical
product through `s` to be strictly larger than the gauge orbit. -/
theorem not_fibreIsOrbit_of_slot3_d_general {s : Blocks K} (hs : ∀ i, (s i).det ≠ 0)
    (h : s 3 1 1 = 0) : ¬ FibreIsOrbit s := fun hF ↦
  not_fibreIsOrbit_of_slot3_a_general (s := sig s) (det_sig hs) (by simpa [sig] using h)
    (fibreIsOrbit_sig hF)

/-- On all invertible six-tuples over any field, `Omega6` is exactly the set where the fibre of
the canonical product is one gauge orbit. -/
theorem omega6_iff_fibreIsOrbit_of_det {s : Blocks K} (hs : ∀ i, (s i).det ≠ 0) :
    Omega6 s ↔ FibreIsOrbit s :=
  ⟨fibreIsOrbit_of_omega6, fun hF ↦
    (omega6_iff_fibreIsOrbit hs (fun h ↦ not_fibreIsOrbit_of_slot3_a_general hs h hF)
      (fun h ↦ not_fibreIsOrbit_of_slot3_d_general hs h hF)).mpr hF⟩

end IntegrableSystems.Simplex.GaugeClass3
