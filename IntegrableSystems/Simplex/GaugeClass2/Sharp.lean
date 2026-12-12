module

public import IntegrableSystems.Simplex.GaugeClass2.OmegaProduct

/-!
# Sharpness of `Omega6`

`FibreIsOrbit s` says that every six-tuple of invertible blocks with the same canonical product
as `s` lies in the `Gauge6` orbit of `s`. `GaugeClass.exists_act6_of_prod6_eq` gives
`Omega6 s → FibreIsOrbit s`. This file shows that none of the six diagonal conditions of
`Omega6` can be dropped.

* Slots `1` and `4` (planes `02` and `13`), every field and every invertible tuple:
  if `s₁₀₀ = 0`, `s₁₁₁ = 0`, `s₄₀₀ = 0` or `s₄₁₁ = 0`, the fibre contains a tuple outside the orbit
  (`not_fibreIsOrbit_of_slot1_a`, `_slot1_d`, `_slot4_a`, `_slot4_d`). The deformation is a
  three-factor move on the face `012` (resp. `123`), where the vanishing diagonal entry of the
  middle block lets a unipotent factor pass through it:
  `P₀₁(L) P₀₂(B) = P₀₂(B) P₁₂(Z)` when `B₀₀ = 0`, with `L = [[1,0],[1,1]]`, `Z = [[1,B₀₁],[0,1]]`.
* Slot `3` (plane `03`): the same move on the face `013` passes a unipotent factor through `s₃`,
  but the face `013` is not a consecutive subword. For tuples with `s₁ = s₂ = 1` the factor can be
  absorbed into `s₀`, so `s₃₀₀ = 0` or `s₃₁₁ = 0` again give a fibre point outside the orbit
  (`not_fibreIsOrbit_of_slot3_a`, `_slot3_d`). So no condition of `Omega6` is redundant.
* `omega6_iff_fibreIsOrbit`: on invertible tuples whose slot-`3` diagonal is nonzero,
  `Omega6 s ↔ FibreIsOrbit s`. In this region `Omega6` is exactly the set where fibres are orbits.

Whether `FibreIsOrbit s` forces `s₃₀₀ ≠ 0` and `s₃₁₁ ≠ 0` for every invertible `s` is not settled
here: for general `s₁, s₂` the factor `P₀₁(L)` must be moved through `P₀₂(s₁) P₁₂(s₂)`, which needs
a refactorization of `P₀₂ P₁₂ P₀₁` into canonical order. Evidence (Singular,
`scripts/cas/gauge_class2/omega_sharp.sing`, one rational point per condition): the fibre through
a point violating one slot-`3` condition has dimension `10`, against `9` for slots `1, 4` and `8`
in `Omega6`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass2

open Matrix GroupTetrahedronMaps RefactorizationPrinciple TrackT.LaxEmbeddingBridge
open TrackT.InvertibleLaxEmbedding GaugeClass

variable {K : Type*} [Field K]

/-- The fibre of the product through `s`, on invertible tuples, is one gauge orbit. -/
def FibreIsOrbit (s : Blocks K) : Prop :=
  ∀ s' : Blocks K, (∀ i, (s' i).det ≠ 0) → prod6 s' = prod6 s → ∃ g : Gauge6 K, s' = act6 g s

theorem fibreIsOrbit_of_omega6 {s : Blocks K} (hs : Omega6 s) : FibreIsOrbit s :=
  fun _ hs' h ↦ exists_act6_of_prod6_eq hs hs' h

/-! ### Plane factors are multiplicative -/

theorem pf01_mul (M N : Matrix (Fin 2) (Fin 2) K) :
    planeFactor 0 1 (M * N) = planeFactor 0 1 M * planeFactor 0 1 N :=
  (embedding (K := K) 0).map_mul M N

theorem pf12_mul (M N : Matrix (Fin 2) (Fin 2) K) :
    planeFactor 1 2 (M * N) = planeFactor 1 2 M * planeFactor 1 2 N :=
  (embedding (K := K) 2).map_mul M N

theorem pf13_mul (M N : Matrix (Fin 2) (Fin 2) K) :
    planeFactor 1 3 (M * N) = planeFactor 1 3 M * planeFactor 1 3 N :=
  (embedding (K := K) 4).map_mul M N

theorem pf23_mul (M N : Matrix (Fin 2) (Fin 2) K) :
    planeFactor 2 3 (M * N) = planeFactor 2 3 M * planeFactor 2 3 N :=
  (embedding (K := K) 5).map_mul M N

theorem pf02_one : planeFactor 0 2 (1 : Matrix (Fin 2) (Fin 2) K) = 1 :=
  (embedding (K := K) 1).map_one

theorem pf12_one : planeFactor 1 2 (1 : Matrix (Fin 2) (Fin 2) K) = 1 :=
  (embedding (K := K) 2).map_one

/-! ### Three-factor moves through a block with a vanishing diagonal entry -/

/-- `[[1, 0], [-1, 1]]`. -/
def lowM : Matrix (Fin 2) (Fin 2) K := !![1, 0; -1, 1]

/-- `[[1, 0], [1, 1]]`. -/
def lowP : Matrix (Fin 2) (Fin 2) K := !![1, 0; 1, 1]

/-- `[[1, x], [0, 1]]`. -/
def upp (x : K) : Matrix (Fin 2) (Fin 2) K := !![1, x; 0, 1]

theorem det_lowM : (lowM : Matrix (Fin 2) (Fin 2) K).det = 1 := by
  simp [lowM, Matrix.det_fin_two]

theorem det_lowP : (lowP : Matrix (Fin 2) (Fin 2) K).det = 1 := by
  simp [lowP, Matrix.det_fin_two]

theorem det_upp (x : K) : (upp x).det = 1 := by
  simp [upp, Matrix.det_fin_two]

private theorem tail {M : Type*} [Monoid M] {a b c : M} (h : a * (b * c) = b) (Y : M) :
    a * (b * (c * Y)) = b * Y := by
  rw [← mul_assoc b, ← mul_assoc, h]

private theorem tail4 {M : Type*} [Monoid M] {a b c d : M} (h : a * (b * (c * d)) = b * c)
    (Y : M) : a * (b * (c * (d * Y))) = b * (c * Y) := by
  have := congrArg (· * Y) h
  simpa only [mul_assoc] using this

theorem move02_a {B : Matrix (Fin 2) (Fin 2) K} (hB : B 0 0 = 0) :
    planeFactor 0 1 lowM * (planeFactor 0 2 B * planeFactor 1 2 (upp (B 0 1))) =
      planeFactor 0 2 B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeFactor, lowM, upp, Matrix.mul_apply, Fin.sum_univ_succ, hB]

theorem move02_d {B : Matrix (Fin 2) (Fin 2) K} (hB : B 1 1 = 0) :
    planeFactor 0 1 (upp (-B 0 1)) * (planeFactor 0 2 B * planeFactor 1 2 lowP) =
      planeFactor 0 2 B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeFactor, lowP, upp, Matrix.mul_apply, Fin.sum_univ_succ, hB]

theorem move13_a {B : Matrix (Fin 2) (Fin 2) K} (hB : B 0 0 = 0) (C : Matrix (Fin 2) (Fin 2) K) :
    planeFactor 1 2 lowM * (planeFactor 0 3 C * (planeFactor 1 3 B * planeFactor 2 3 (upp (B 0 1)))) =
      planeFactor 0 3 C * planeFactor 1 3 B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeFactor, lowM, upp, Matrix.mul_apply, Fin.sum_univ_succ, hB]

theorem move13_d {B : Matrix (Fin 2) (Fin 2) K} (hB : B 1 1 = 0) (C : Matrix (Fin 2) (Fin 2) K) :
    planeFactor 1 2 (upp (-B 0 1)) * (planeFactor 0 3 C * (planeFactor 1 3 B * planeFactor 2 3 lowP)) =
      planeFactor 0 3 C * planeFactor 1 3 B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeFactor, lowP, upp, Matrix.mul_apply, Fin.sum_univ_succ, hB]

theorem move03_a {B : Matrix (Fin 2) (Fin 2) K} (hB : B 0 0 = 0) :
    planeFactor 0 1 lowM * (planeFactor 0 3 B * planeFactor 1 3 (upp (B 0 1))) =
      planeFactor 0 3 B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeFactor, lowM, upp, Matrix.mul_apply, Fin.sum_univ_succ, hB]

theorem move03_d {B : Matrix (Fin 2) (Fin 2) K} (hB : B 1 1 = 0) :
    planeFactor 0 1 (upp (-B 0 1)) * (planeFactor 0 3 B * planeFactor 1 3 lowP) =
      planeFactor 0 3 B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeFactor, lowP, upp, Matrix.mul_apply, Fin.sum_univ_succ, hB]

/-! ### Cancellation against the gauge -/

private theorem eq_dg_of_mul_left {M N : Matrix (Fin 2) (Fin 2) K} (hM : M.det ≠ 0) {a b : K}
    (h : M * N = M * dg a b) : N = dg a b :=
  ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hM)).mul_left_cancel h

private theorem eq_dg_of_mul_right {M N : Matrix (Fin 2) (Fin 2) K} (hM : M.det ≠ 0) {a b : K}
    (h : N * M = dg a b * M) : N = dg a b :=
  ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hM)).mul_right_cancel h

private theorem b_ne_zero_of_a {B : Matrix (Fin 2) (Fin 2) K} (hd : B.det ≠ 0) (hB : B 0 0 = 0) :
    B 0 1 ≠ 0 := by
  intro h
  apply hd
  rw [Matrix.det_fin_two, hB, h]
  ring

private theorem b_ne_zero_of_d {B : Matrix (Fin 2) (Fin 2) K} (hd : B.det ≠ 0) (hB : B 1 1 = 0) :
    B 0 1 ≠ 0 := by
  intro h
  apply hd
  rw [Matrix.det_fin_two, hB, h]
  ring

private theorem not_slot0 {s : Blocks K} (hs : ∀ i, (s i).det ≠ 0) {N : Matrix (Fin 2) (Fin 2) K}
    (hN : ∀ a b : K, N ≠ dg a b) {s' : Blocks K} (h0 : s' 0 = s 0 * N) :
    ¬ ∃ g : Gauge6 K, s' = act6 g s := by
  rintro ⟨g, hg⟩
  have e : s 0 * N = s 0 * dg (g.1 0 : K) (g.1 1 : K) := by
    rw [← h0, hg]
    rfl
  exact hN _ _ (eq_dg_of_mul_left (hs 0) e)

private theorem not_slot5 {s : Blocks K} (hs : ∀ i, (s i).det ≠ 0) {N : Matrix (Fin 2) (Fin 2) K}
    (hN : ∀ a b : K, N ≠ dg a b) {s' : Blocks K} (h5 : s' 5 = N * s 5) :
    ¬ ∃ g : Gauge6 K, s' = act6 g s := by
  rintro ⟨g, hg⟩
  have e : N * s 5 = dg (((g.2 2)⁻¹ : Kˣ) : K) (((g.2 3)⁻¹ : Kˣ) : K) * s 5 := by
    rw [← h5, hg]
    rfl
  exact hN _ _ (eq_dg_of_mul_right (hs 5) e)

private theorem lowM_ne_dg (a b : K) : (lowM : Matrix (Fin 2) (Fin 2) K) ≠ dg a b := by
  intro h
  have := congrFun (congrFun h 1) 0
  simp [lowM, dg] at this

private theorem lowP_ne_dg (a b : K) : (lowP : Matrix (Fin 2) (Fin 2) K) ≠ dg a b := by
  intro h
  have := congrFun (congrFun h 1) 0
  simp [lowP, dg] at this

private theorem upp_ne_dg {x : K} (hx : x ≠ 0) (a b : K) : upp x ≠ dg a b := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [upp, dg] at this
  exact hx this

private theorem det_mul_ne {M N : Matrix (Fin 2) (Fin 2) K} (hM : M.det ≠ 0) (hN : N.det = 1) :
    (M * N).det ≠ 0 := by
  rw [Matrix.det_mul, hN, mul_one]; exact hM

private theorem det_mul_ne' {M N : Matrix (Fin 2) (Fin 2) K} (hM : M.det = 1) (hN : N.det ≠ 0) :
    (M * N).det ≠ 0 := by
  rw [Matrix.det_mul, hM, one_mul]; exact hN

/-! ### Slots `1` and `4` -/

theorem not_fibreIsOrbit_of_slot1_a {s : Blocks K} (hs : ∀ i, (s i).det ≠ 0) (h : s 1 0 0 = 0) :
    ¬ FibreIsOrbit s := by
  intro hF
  let s' : Blocks K := ![s 0 * lowM, s 1, upp (s 1 0 1) * s 2, s 3, s 4, s 5]
  have hs' : ∀ i, (s' i).det ≠ 0 := by
    intro i
    fin_cases i
    exacts [det_mul_ne (hs 0) det_lowM, hs 1, det_mul_ne' (det_upp _) (hs 2), hs 3, hs 4, hs 5]
  have hp : prod6 s' = prod6 s := by
    simp only [prod6_def, s', Matrix.cons_val, pf01_mul, pf12_mul, mul_assoc]
    rw [tail (move02_a h)]
  exact not_slot0 hs lowM_ne_dg rfl (hF s' hs' hp)

theorem not_fibreIsOrbit_of_slot1_d {s : Blocks K} (hs : ∀ i, (s i).det ≠ 0) (h : s 1 1 1 = 0) :
    ¬ FibreIsOrbit s := by
  intro hF
  let s' : Blocks K := ![s 0 * upp (-s 1 0 1), s 1, lowP * s 2, s 3, s 4, s 5]
  have hs' : ∀ i, (s' i).det ≠ 0 := by
    intro i
    fin_cases i
    exacts [det_mul_ne (hs 0) (det_upp _), hs 1, det_mul_ne' det_lowP (hs 2), hs 3, hs 4, hs 5]
  have hp : prod6 s' = prod6 s := by
    simp only [prod6_def, s', Matrix.cons_val, pf01_mul, pf12_mul, mul_assoc]
    rw [tail (move02_d h)]
  exact not_slot0 hs (upp_ne_dg (neg_ne_zero.mpr (b_ne_zero_of_d (hs 1) h))) rfl
    (hF s' hs' hp)

theorem not_fibreIsOrbit_of_slot4_a {s : Blocks K} (hs : ∀ i, (s i).det ≠ 0) (h : s 4 0 0 = 0) :
    ¬ FibreIsOrbit s := by
  intro hF
  let s' : Blocks K := ![s 0, s 1, s 2 * lowM, s 3, s 4, upp (s 4 0 1) * s 5]
  have hs' : ∀ i, (s' i).det ≠ 0 := by
    intro i
    fin_cases i
    exacts [hs 0, hs 1, det_mul_ne (hs 2) det_lowM, hs 3, hs 4, det_mul_ne' (det_upp _) (hs 5)]
  have hp : prod6 s' = prod6 s := by
    simp only [prod6_def, s', Matrix.cons_val, pf12_mul, pf23_mul, mul_assoc]
    rw [tail4 (move13_a h (s 3))]
  exact not_slot5 hs (upp_ne_dg (b_ne_zero_of_a (hs 4) h)) rfl (hF s' hs' hp)

theorem not_fibreIsOrbit_of_slot4_d {s : Blocks K} (hs : ∀ i, (s i).det ≠ 0) (h : s 4 1 1 = 0) :
    ¬ FibreIsOrbit s := by
  intro hF
  let s' : Blocks K := ![s 0, s 1, s 2 * upp (-s 4 0 1), s 3, s 4, lowP * s 5]
  have hs' : ∀ i, (s' i).det ≠ 0 := by
    intro i
    fin_cases i
    exacts [hs 0, hs 1, det_mul_ne (hs 2) (det_upp _), hs 3, hs 4, det_mul_ne' det_lowP (hs 5)]
  have hp : prod6 s' = prod6 s := by
    simp only [prod6_def, s', Matrix.cons_val, pf12_mul, pf23_mul, mul_assoc]
    rw [tail4 (move13_d h (s 3))]
  exact not_slot5 hs lowP_ne_dg rfl (hF s' hs' hp)

/-! ### Slot `3` -/

/-- If `s₁ = s₂ = 1` and `s₃₀₀ = 0`, the fibre is larger than the orbit. -/
theorem not_fibreIsOrbit_of_slot3_a {s : Blocks K} (hs : ∀ i, (s i).det ≠ 0) (h1 : s 1 = 1)
    (h2 : s 2 = 1) (h : s 3 0 0 = 0) : ¬ FibreIsOrbit s := by
  intro hF
  let s' : Blocks K := ![s 0 * lowM, s 1, s 2, s 3, upp (s 3 0 1) * s 4, s 5]
  have hs' : ∀ i, (s' i).det ≠ 0 := by
    intro i
    fin_cases i
    exacts [det_mul_ne (hs 0) det_lowM, hs 1, hs 2, hs 3, det_mul_ne' (det_upp _) (hs 4), hs 5]
  have hp : prod6 s' = prod6 s := by
    simp only [prod6_def, s', Matrix.cons_val, pf01_mul, pf13_mul, h1, h2, pf02_one, pf12_one,
      one_mul, mul_assoc]
    rw [tail (move03_a h)]
  exact not_slot0 hs lowM_ne_dg rfl (hF s' hs' hp)

/-- If `s₁ = s₂ = 1` and `s₃₁₁ = 0`, the fibre is larger than the orbit. -/
theorem not_fibreIsOrbit_of_slot3_d {s : Blocks K} (hs : ∀ i, (s i).det ≠ 0) (h1 : s 1 = 1)
    (h2 : s 2 = 1) (h : s 3 1 1 = 0) : ¬ FibreIsOrbit s := by
  intro hF
  let s' : Blocks K := ![s 0 * upp (-s 3 0 1), s 1, s 2, s 3, lowP * s 4, s 5]
  have hs' : ∀ i, (s' i).det ≠ 0 := by
    intro i
    fin_cases i
    exacts [det_mul_ne (hs 0) (det_upp _), hs 1, hs 2, hs 3, det_mul_ne' det_lowP (hs 4), hs 5]
  have hp : prod6 s' = prod6 s := by
    simp only [prod6_def, s', Matrix.cons_val, pf01_mul, pf13_mul, h1, h2, pf02_one, pf12_one,
      one_mul, mul_assoc]
    rw [tail (move03_d h)]
  exact not_slot0 hs (upp_ne_dg (neg_ne_zero.mpr (b_ne_zero_of_d (hs 3) h))) rfl
    (hF s' hs' hp)

/-! ### Sharpness away from the slot-`3` conditions -/

/-- For invertible tuples with nonzero slot-`3` diagonal, `Omega6` is exactly the set where the
fibre of the product is one gauge orbit. -/
theorem omega6_iff_fibreIsOrbit {s : Blocks K} (hs : ∀ i, (s i).det ≠ 0) (h30 : s 3 0 0 ≠ 0)
    (h31 : s 3 1 1 ≠ 0) : Omega6 s ↔ FibreIsOrbit s := by
  refine ⟨fibreIsOrbit_of_omega6, fun hF ↦ ⟨hs, ?_, ?_, h30, h31, ?_, ?_⟩⟩
  · exact fun h ↦ not_fibreIsOrbit_of_slot1_a hs h hF
  · exact fun h ↦ not_fibreIsOrbit_of_slot1_d hs h hF
  · exact fun h ↦ not_fibreIsOrbit_of_slot4_a hs h hF
  · exact fun h ↦ not_fibreIsOrbit_of_slot4_d hs h hF

end IntegrableSystems.Simplex.GaugeClass2
