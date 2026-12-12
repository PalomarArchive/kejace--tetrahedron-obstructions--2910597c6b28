module

public import IntegrableSystems.Simplex.GaugeClass.Tetrahedron
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Kernel-checked upgrades for the Tetrahedron paper

Formalizes the pure-algebra results from `docs/paper/tetrahedron-refactorization.tex` and
`docs/paper/tetrahedron-bazhanov-sergeev.tex` that were previously marked `[P]` in the
5 December 2026 merge audit:

1. **Sharp diagonal criterion (`prop:sharp-diagonal`, `cor:sharp-diagonal`)** and the explicit
   antidiagonal gauge witness (`sharp_diagonal_criterion`, `eq_one_of_act6_diag_sharp`,
   `omega6_antidiagBlocks`, `act6_antidiagGauge_diag`, `act6_antidiagGauge_ne_self`,
   `paths_eq_of_diag_eq_sharp`, `tetrahedron_of_diagonal_invariant_sharp`).
2. **Braid form and six-factor reduced-word factorization (`lem:braid`, Section `sec:braid`)**
   over any commutative ring (`braid_form_forward`, `braid_form_reverse`,
   `localEquation_rightMul_J_iff`, `braid_form_sixFactor`, `prod6_rightMul_J`).
3. **Bazhanov–Sergeev endpoint sign group (`prop:bs-signs`) and branch tetrahedron equation
   (`prop:bs-branch`)** with slot-dependent parameters (`act6_mem_bsSurface_iff`,
   `act6_bsSignGauge_bsBlock`, `bsSignGauge_eq_one_iff_k_slots`, `bsSignSubgroupEquiv`,
   `bs_local_unique_on_pos`, `bs_tetrahedron_branch`, `bs_tetrahedron_branch_complex`).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TetrahedronPaperUpgrades

open Matrix GroupTetrahedronMaps RefactorizationPrinciple TrackT.LaxEmbeddingBridge
open GaugeClass

/-! ## 1. Sharp diagonal criterion and antidiagonal witness (`prop:sharp-diagonal`) -/

section SharpDiagonal

variable {K X : Type*} [Field K]

/-- The `2 × 2` antidiagonal permutation matrix `J = [[0, 1], [1, 0]]`. -/
def antidiagJ (R : Type*) [Semiring R] : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; 1, 0]

private theorem eq_one_of_mul_eq_self {a x : K} (hx : x ≠ 0) (h : x * a = x) : a = 1 :=
  mul_left_cancel₀ hx (h.trans (mul_one x).symm)

private theorem eq_one_of_inv_mul_eq_self {u : Kˣ} {x : K} (hx : x ≠ 0)
    (h : ((u⁻¹ : Kˣ) : K) * x = x) : u = 1 := by
  have hinv : ((u⁻¹ : Kˣ) : K) = 1 := mul_right_cancel₀ hx (h.trans (one_mul x).symm)
  exact inv_eq_one.mp (Units.ext hinv)

/-- **Proposition `prop:sharp-diagonal` (Sharp diagonal criterion).**
If `s ∈ Omega6` and `g ∈ Gauge6 K` fixes all twelve diagonal entries of `s`, then
`λ₀ = λ₂ = λ₃ = μ₀ = μ₁ = μ₃ = 1`. Moreover `λ₁ = 1` whenever `s₀₁₁ ≠ 0 ∨ s₂₀₀ ≠ 0`,
and `μ₂ = 1` whenever `s₂₁₁ ≠ 0 ∨ s₅₀₀ ≠ 0`. -/
theorem sharp_diagonal_criterion {s : Blocks K} (hs : Omega6 s) {g : Gauge6 K}
    (h0 : ∀ i, act6 g s i 0 0 = s i 0 0) (h1 : ∀ i, act6 g s i 1 1 = s i 1 1) :
    (g.1 0 = 1 ∧ g.1 2 = 1 ∧ g.1 3 = 1 ∧ g.2 0 = 1 ∧ g.2 1 = 1 ∧ g.2 3 = 1) ∧
      ((s 0 1 1 ≠ 0 ∨ s 2 0 0 ≠ 0) → g.1 1 = 1) ∧
      ((s 2 1 1 ≠ 0 ∨ s 5 0 0 ≠ 0) → g.2 2 = 1) := by
  obtain ⟨p, q⟩ := g
  have hq0 : q 0 = 1 := by
    have e : (((q 0)⁻¹ : Kˣ) : K) * s 3 0 0 = s 3 0 0 := by simpa [act6] using h0 3
    exact eq_one_of_inv_mul_eq_self hs.d3₀ e
  have hp3 : p 3 = 1 := by
    have e : s 3 1 1 * (p 3 : K) = s 3 1 1 := by simpa [act6] using h1 3
    exact Units.ext (eq_one_of_mul_eq_self hs.d3₁ e)
  have hq1 : q 1 = 1 := by
    have e : (((q 1)⁻¹ : Kˣ) : K) * s 4 0 0 = s 4 0 0 := by simpa [act6] using h0 4
    exact eq_one_of_inv_mul_eq_self hs.d4₀ e
  have hq3 : q 3 = 1 := by
    have e : s 4 1 1 * (q 3 : K) = s 4 1 1 := by simpa [act6, hp3] using h1 4
    exact Units.ext (eq_one_of_mul_eq_self hs.d4₁ e)
  have hp2 : p 2 = 1 := by
    have e : s 1 1 1 * (p 2 : K) = s 1 1 1 := by simpa [act6] using h1 1
    exact Units.ext (eq_one_of_mul_eq_self hs.d1₁ e)
  have hp0 : p 0 = 1 := by
    have e : (((p 0)⁻¹ : Kˣ) : K) * s 1 0 0 = s 1 0 0 := by simpa [act6, hq0] using h0 1
    exact eq_one_of_inv_mul_eq_self hs.d1₀ e
  refine ⟨⟨hp0, hp2, hp3, hq0, hq1, hq3⟩, ?_, ?_⟩
  · rintro (hd0 | ha2)
    · have e : s 0 1 1 * (p 1 : K) = s 0 1 1 := by simpa [act6] using h1 0
      exact Units.ext (eq_one_of_mul_eq_self hd0 e)
    · have e : (((p 1)⁻¹ : Kˣ) : K) * s 2 0 0 = s 2 0 0 := by simpa [act6, hq1] using h0 2
      exact eq_one_of_inv_mul_eq_self ha2 e
  · rintro (hd2 | ha5)
    · have e : s 2 1 1 * (q 2 : K) = s 2 1 1 := by simpa [act6, hp2] using h1 2
      exact Units.ext (eq_one_of_mul_eq_self hd2 e)
    · have e : (((q 2)⁻¹ : Kˣ) : K) * s 5 0 0 = s 5 0 0 := by simpa [act6] using h0 5
      exact eq_one_of_inv_mul_eq_self ha5 e

/-- Under both sharp nonvanishing alternatives, a diagonal-preserving gauge element on `Omega6`
is trivial. -/
theorem eq_one_of_act6_diag_sharp {s : Blocks K} (hs : Omega6 s) {g : Gauge6 K}
    (h0 : ∀ i, act6 g s i 0 0 = s i 0 0) (h1 : ∀ i, act6 g s i 1 1 = s i 1 1)
    (hl1 : s 0 1 1 ≠ 0 ∨ s 2 0 0 ≠ 0) (hm2 : s 2 1 1 ≠ 0 ∨ s 5 0 0 ≠ 0) :
    g = 1 := by
  obtain ⟨⟨hp0, hp2, hp3, hq0, hq1, hq3⟩, h1', h2'⟩ := sharp_diagonal_criterion hs h0 h1
  have hp1 := h1' hl1
  have hq2 := h2' hm2
  obtain ⟨p, q⟩ := g
  have hp : p = 1 := by funext r; fin_cases r <;> assumption
  have hq : q = 1 := by funext r; fin_cases r <;> assumption
  rw [hp, hq]
  rfl

/-- The explicit antidiagonal six-tuple `(J, I, J, I, I, J)` showing sharpness of
`sharp_diagonal_criterion`. -/
def antidiagBlocks (K : Type*) [Field K] : Blocks K :=
  ![antidiagJ K, 1, antidiagJ K, 1, 1, antidiagJ K]

/-- The two-parameter residual gauge element `(1, α, 1, 1; 1, 1, β, 1)`. -/
def antidiagGauge (α β : Kˣ) : Gauge6 K :=
  (![1, α, 1, 1], ![1, 1, β, 1])

/-- The antidiagonal witness `(J, I, J, I, I, J)` lies in `Omega6`. -/
theorem omega6_antidiagBlocks : Omega6 (antidiagBlocks K) where
  det_ne i := by
    fin_cases i <;> simp [antidiagBlocks, antidiagJ, Matrix.det_fin_two]
  d1₀ := by simp [antidiagBlocks]
  d1₁ := by simp [antidiagBlocks]
  d3₀ := by simp [antidiagBlocks]
  d3₁ := by simp [antidiagBlocks]
  d4₀ := by simp [antidiagBlocks]
  d4₁ := by simp [antidiagBlocks]

/-- Every element `(1, α, 1, 1; 1, 1, β, 1)` fixes all twelve diagonal entries of the
antidiagonal witness. -/
theorem act6_antidiagGauge_diag (α β : Kˣ) (i : Fin 6) :
    act6 (antidiagGauge α β) (antidiagBlocks K) i 0 0 = antidiagBlocks K i 0 0 ∧
      act6 (antidiagGauge α β) (antidiagBlocks K) i 1 1 = antidiagBlocks K i 1 1 := by
  fin_cases i <;>
    simp [act6, antidiagGauge, antidiagBlocks, antidiagJ, dg]

/-- Whenever `α ≠ 1` or `β ≠ 1`, the residual gauge element `(1, α, 1, 1; 1, 1, β, 1)` moves
the antidiagonal witness. -/
theorem act6_antidiagGauge_ne_self {α β : Kˣ} (h : α ≠ 1 ∨ β ≠ 1) :
    act6 (antidiagGauge α β) (antidiagBlocks K) ≠ antidiagBlocks K := by
  intro heq
  have h1 : antidiagGauge α β = 1 :=
    act6_injective (omega6_antidiagBlocks (K := K)).det_ne (heq.trans (act6_one _).symm)
  rcases h with hα | hβ
  · exact hα (by simpa [antidiagGauge] using congrFun (congrArg Prod.fst h1) 1)
  · exact hβ (by simpa [antidiagGauge] using congrFun (congrArg Prod.snd h1) 2)

/-- **Corollary `cor:sharp-diagonal` (Pointwise sharp diagonal preservation).**
Under the local-iff hypotheses, if the two endpoints of `s` have the same diagonal entries
slot by slot, the left endpoint lies in `Omega6`, and the two sharp alternatives hold, then
the endpoints agree. -/
theorem paths_eq_of_diag_eq_sharp (A : X → Matrix (Fin 2) (Fin 2) K)
    (hdet : ∀ x, (A x).det ≠ 0) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation A q q' ↔ q' = R q) (s : State X)
    (hΩ : Omega6 (labels A (leftPath R s)))
    (hdiag0 : ∀ i, A (rightPath R s i) 0 0 = A (leftPath R s i) 0 0)
    (hdiag1 : ∀ i, A (rightPath R s i) 1 1 = A (leftPath R s i) 1 1)
    (hl1 : A (leftPath R s 0) 1 1 ≠ 0 ∨ A (leftPath R s 2) 0 0 ≠ 0)
    (hm2 : A (leftPath R s 2) 1 1 ≠ 0 ∨ A (leftPath R s 5) 0 0 ≠ 0) :
    leftPath R s = rightPath R s := by
  obtain ⟨g, hg, -⟩ := endpoints_gauge A R (fun _ ↦ True) (fun q _ ↦ (h q (R q)).mpr rfl) s
    (fun _ ↦ ⟨trivial, trivial⟩) hΩ (fun _ ↦ hdet _)
  refine (leftPath_eq_rightPath_iff A R h hdet s g hg).mpr
    (eq_one_of_act6_diag_sharp hΩ ?_ ?_ hl1 hm2)
  · intro i
    rw [← congrFun hg i]
    exact hdiag0 i
  · intro i
    rw [← congrFun hg i]
    exact hdiag1 i

/-- **Corollary `cor:sharp-diagonal` (Global sharp diagonal preservation).**
If `R` preserves diagonal pairs slot by slot and every left endpoint lies in `Omega6` and
satisfies both sharp nonvanishing alternatives, then `R` is a tetrahedron map. -/
theorem tetrahedron_of_diagonal_invariant_sharp (A : X → Matrix (Fin 2) (Fin 2) K)
    (hdet : ∀ x, (A x).det ≠ 0) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation A q q' ↔ q' = R q)
    (hΩ : ∀ s, Omega6 (labels A (leftPath R s)))
    (hl1 : ∀ s, A (leftPath R s 0) 1 1 ≠ 0 ∨ A (leftPath R s 2) 0 0 ≠ 0)
    (hm2 : ∀ s, A (leftPath R s 2) 1 1 ≠ 0 ∨ A (leftPath R s 5) 0 0 ≠ 0)
    (hdiag : ∀ q, (A (R q).1 0 0, A (R q).1 1 1) = (A q.1 0 0, A q.1 1 1) ∧
      (A (R q).2.1 0 0, A (R q).2.1 1 1) = (A q.2.1 0 0, A q.2.1 1 1) ∧
      (A (R q).2.2 0 0, A (R q).2.2 1 1) = (A q.2.2 0 0, A q.2.2 1 1)) :
    IsTetrahedronMap R := by
  intro s
  have hlr (i : Fin 6) : (A (rightPath R s i) 0 0, A (rightPath R s i) 1 1) =
      (A (leftPath R s i) 0 0, A (leftPath R s i) 1 1) :=
    (TGL2Finite.rightPath_invariant (fun x ↦ (A x 0 0, A x 1 1)) R hdiag s i).trans
      (TGL2Finite.leftPath_invariant (fun x ↦ (A x 0 0, A x 1 1)) R hdiag s i).symm
  exact paths_eq_of_diag_eq_sharp A hdet R h s (hΩ s)
    (fun i ↦ congrArg Prod.fst (hlr i)) (fun i ↦ congrArg Prod.snd (hlr i)) (hl1 s) (hm2 s)

end SharpDiagonal

/-! ## 2. Braid form and six-factor reduced-word factorization (`lem:braid`) -/

section BraidForm

variable {R : Type*} [CommRing R]

/-- The longest permutation matrix `w₀` in `GL₃(R)`, reversing `(0, 1, 2)`. -/
def longestPerm3 (R : Type*) [Semiring R] : Matrix (Fin 3) (Fin 3) R :=
  !![0, 0, 1; 0, 1, 0; 1, 0, 0]

/-- The longest permutation matrix `w₀` in `GL₄(R)`, reversing `(0, 1, 2, 3)`. -/
def longestPerm4 (R : Type*) [Semiring R] : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]

theorem longestPerm3_mul_self : longestPerm3 R * longestPerm3 R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [longestPerm3, Matrix.mul_apply, Fin.sum_univ_three]

theorem longestPerm4_mul_self : longestPerm4 R * longestPerm4 R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [longestPerm4, Matrix.mul_apply, Fin.sum_univ_four]

/-- **Lemma `lem:braid` (Forward three-factor braid form).**
Over any commutative ring, `A₁₂(M₁ J) A₁₃(M₂ J) A₂₃(M₃ J) = A₁₂(M₁) A₂₃(M₂) A₁₂(M₃) w₀`. -/
theorem braid_form_forward (M₁ M₂ M₃ : Matrix (Fin 2) (Fin 2) R) :
    emb12 (M₁ * antidiagJ R) * emb13 (M₂ * antidiagJ R) * emb23 (M₃ * antidiagJ R) =
      emb12 M₁ * emb23 M₂ * emb12 M₃ * longestPerm3 R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [emb12, emb13, emb23, antidiagJ, longestPerm3, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_three]

/-- **Lemma `lem:braid` (Reverse three-factor braid form).**
Over any commutative ring, `A₂₃(M₃ J) A₁₃(M₂ J) A₁₂(M₁ J) = A₂₃(M₃) A₁₂(M₂) A₂₃(M₁) w₀`. -/
theorem braid_form_reverse (M₁ M₂ M₃ : Matrix (Fin 2) (Fin 2) R) :
    emb23 (M₃ * antidiagJ R) * emb13 (M₂ * antidiagJ R) * emb12 (M₁ * antidiagJ R) =
      emb23 M₃ * emb12 M₂ * emb23 M₁ * longestPerm3 R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [emb12, emb13, emb23, antidiagJ, longestPerm3, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_three]

/-- **Lemma `lem:braid` (Braid form of the local equation).**
The local equation for `A = B J` is equivalent to the `GL₃` braid relation
`A₁₂(B(u)) A₂₃(B(v)) A₁₂(B(w)) = A₂₃(B(z)) A₁₂(B(y)) A₂₃(B(x))`. -/
theorem localEquation_rightMul_J_iff {X : Type*} (B : X → Matrix (Fin 2) (Fin 2) R)
    (q q' : Triple X) :
    LocalEquation (fun x ↦ B x * antidiagJ R) q q' ↔
      emb12 (B q'.1) * emb23 (B q'.2.1) * emb12 (B q'.2.2) =
        emb23 (B q.2.2) * emb12 (B q.2.1) * emb23 (B q.1) := by
  rw [LocalEquation, braid_form_forward, braid_form_reverse]
  constructor
  · intro h
    have h' := congrArg (· * longestPerm3 R) h
    simpa [mul_assoc, longestPerm3_mul_self] using h'
  · intro h
    rw [h]

private def swap4 (p q : Fin 4) (R : Type*) [Ring R] : Matrix (Fin 4) (Fin 4) R :=
  planeFactor p q (antidiagJ R)

private theorem planeFactor_mul_antidiagJ (p q : Fin 4) (hpq : p ≠ q)
    (M : Matrix (Fin 2) (Fin 2) R) :
    planeFactor p q (M * antidiagJ R) = planeFactor p q M * swap4 p q R := by
  ext i j
  simp only [swap4, Matrix.mul_apply]
  rw [Fin.sum_univ_four]
  fin_cases p <;> fin_cases q <;> try exact absurd rfl hpq
  all_goals
    fin_cases i <;> fin_cases j <;>
      simp [planeFactor, antidiagJ, Matrix.mul_apply, Fin.sum_univ_two]

private theorem swap4_conj_01_02 (M : Matrix (Fin 2) (Fin 2) R) :
    swap4 0 1 R * planeFactor 0 2 M = planeFactor 1 2 M * swap4 0 1 R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swap4, planeFactor, antidiagJ, Matrix.mul_apply, Fin.sum_univ_four]

private theorem swap4_conj_02_12 (M : Matrix (Fin 2) (Fin 2) R) :
    swap4 0 2 R * planeFactor 1 2 M = planeFactor 1 0 M * swap4 0 2 R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swap4, planeFactor, antidiagJ, Matrix.mul_apply, Fin.sum_univ_four]

private theorem swap4_conj_01_10 (M : Matrix (Fin 2) (Fin 2) R) :
    swap4 0 1 R * planeFactor 1 0 M = planeFactor 0 1 M * swap4 0 1 R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swap4, planeFactor, antidiagJ, Matrix.mul_apply, Fin.sum_univ_four]

private theorem swap4_01_02_12_eq :
    swap4 0 1 R * swap4 0 2 R * swap4 1 2 R = swap4 0 2 R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swap4, planeFactor, antidiagJ, Matrix.mul_apply, Fin.sum_univ_four]

private theorem swap4_conj_02_03 (M : Matrix (Fin 2) (Fin 2) R) :
    swap4 0 2 R * planeFactor 0 3 M = planeFactor 2 3 M * swap4 0 2 R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swap4, planeFactor, antidiagJ, Matrix.mul_apply, Fin.sum_univ_four]

private theorem swap4_conj_03_13 (M : Matrix (Fin 2) (Fin 2) R) :
    swap4 0 3 R * planeFactor 1 3 M = planeFactor 1 0 M * swap4 0 3 R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swap4, planeFactor, antidiagJ, Matrix.mul_apply, Fin.sum_univ_four]

private theorem swap4_conj_02_10 (M : Matrix (Fin 2) (Fin 2) R) :
    swap4 0 2 R * planeFactor 1 0 M = planeFactor 1 2 M * swap4 0 2 R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swap4, planeFactor, antidiagJ, Matrix.mul_apply, Fin.sum_univ_four]

private theorem swap4_conj_13_23 (M : Matrix (Fin 2) (Fin 2) R) :
    swap4 1 3 R * planeFactor 2 3 M = planeFactor 2 1 M * swap4 1 3 R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swap4, planeFactor, antidiagJ, Matrix.mul_apply, Fin.sum_univ_four]

private theorem swap4_conj_03_21 (M : Matrix (Fin 2) (Fin 2) R) :
    swap4 0 3 R * planeFactor 2 1 M = planeFactor 2 1 M * swap4 0 3 R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swap4, planeFactor, antidiagJ, Matrix.mul_apply, Fin.sum_univ_four]

private theorem swap4_conj_02_21 (M : Matrix (Fin 2) (Fin 2) R) :
    swap4 0 2 R * planeFactor 2 1 M = planeFactor 0 1 M * swap4 0 2 R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swap4, planeFactor, antidiagJ, Matrix.mul_apply, Fin.sum_univ_four]

private theorem swap4_prod_eq_longestPerm4 :
    swap4 0 2 R * swap4 0 3 R * swap4 1 3 R * swap4 2 3 R = longestPerm4 R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swap4, planeFactor, antidiagJ, longestPerm4, Matrix.mul_apply, Fin.sum_univ_four]

/-- **Section `sec:braid` (Six-factor reduced-word factorization `121321`).**
Over any commutative ring, right-translating all six blocks by `J` turns the canonical
six-factor product into the `GL₄` reduced-word product
`A₁₂(M₀) A₂₃(M₁) A₁₂(M₂) A₃₄(M₃) A₂₃(M₄) A₁₂(M₅) w₀`. -/
theorem braid_form_sixFactor (s : Fin 6 → Matrix (Fin 2) (Fin 2) R) :
    planeFactor 0 1 (s 0 * antidiagJ R) *
      (planeFactor 0 2 (s 1 * antidiagJ R) *
        (planeFactor 1 2 (s 2 * antidiagJ R) *
          (planeFactor 0 3 (s 3 * antidiagJ R) *
            (planeFactor 1 3 (s 4 * antidiagJ R) *
              planeFactor 2 3 (s 5 * antidiagJ R))))) =
      planeFactor 0 1 (s 0) * planeFactor 1 2 (s 1) * planeFactor 0 1 (s 2) *
        planeFactor 2 3 (s 3) * planeFactor 1 2 (s 4) * planeFactor 0 1 (s 5) *
        longestPerm4 R := by
  rw [planeFactor_mul_antidiagJ 0 1 (by decide),
    planeFactor_mul_antidiagJ 0 2 (by decide),
    planeFactor_mul_antidiagJ 1 2 (by decide),
    planeFactor_mul_antidiagJ 0 3 (by decide),
    planeFactor_mul_antidiagJ 1 3 (by decide),
    planeFactor_mul_antidiagJ 2 3 (by decide)]
  set A0 := planeFactor 0 1 (s 0)
  set A1 := planeFactor 1 2 (s 1)
  set A2 := planeFactor 0 1 (s 2)
  set A3 := planeFactor 2 3 (s 3)
  set A4 := planeFactor 1 2 (s 4)
  set A5 := planeFactor 0 1 (s 5)
  calc
    A0 * swap4 0 1 R *
        (planeFactor 0 2 (s 1) * swap4 0 2 R *
          (planeFactor 1 2 (s 2) * swap4 1 2 R *
            (planeFactor 0 3 (s 3) * swap4 0 3 R *
              (planeFactor 1 3 (s 4) * swap4 1 3 R *
                (planeFactor 2 3 (s 5) * swap4 2 3 R)))))
      = A0 * (swap4 0 1 R * planeFactor 0 2 (s 1)) * swap4 0 2 R *
          planeFactor 1 2 (s 2) * swap4 1 2 R *
          planeFactor 0 3 (s 3) * swap4 0 3 R *
          planeFactor 1 3 (s 4) * swap4 1 3 R *
          planeFactor 2 3 (s 5) * swap4 2 3 R := by simp only [mul_assoc]
    _ = A0 * A1 * (swap4 0 1 R * (swap4 0 2 R * planeFactor 1 2 (s 2))) * swap4 1 2 R *
          planeFactor 0 3 (s 3) * swap4 0 3 R *
          planeFactor 1 3 (s 4) * swap4 1 3 R *
          planeFactor 2 3 (s 5) * swap4 2 3 R := by
        rw [swap4_conj_01_02]; simp only [A1, mul_assoc]
    _ = A0 * A1 * ((swap4 0 1 R * planeFactor 1 0 (s 2)) * swap4 0 2 R * swap4 1 2 R) *
          planeFactor 0 3 (s 3) * swap4 0 3 R *
          planeFactor 1 3 (s 4) * swap4 1 3 R *
          planeFactor 2 3 (s 5) * swap4 2 3 R := by
        rw [swap4_conj_02_12]; simp only [mul_assoc]
    _ = A0 * A1 * A2 * (swap4 0 1 R * swap4 0 2 R * swap4 1 2 R) *
          planeFactor 0 3 (s 3) * swap4 0 3 R *
          planeFactor 1 3 (s 4) * swap4 1 3 R *
          planeFactor 2 3 (s 5) * swap4 2 3 R := by
        rw [swap4_conj_01_10]; simp only [A2, mul_assoc]
    _ = A0 * A1 * A2 * (swap4 0 2 R * planeFactor 0 3 (s 3)) * swap4 0 3 R *
          planeFactor 1 3 (s 4) * swap4 1 3 R *
          planeFactor 2 3 (s 5) * swap4 2 3 R := by
        rw [swap4_01_02_12_eq]; simp only [mul_assoc]
    _ = A0 * A1 * A2 * A3 * (swap4 0 2 R * (swap4 0 3 R * planeFactor 1 3 (s 4))) *
          swap4 1 3 R * planeFactor 2 3 (s 5) * swap4 2 3 R := by
        rw [swap4_conj_02_03]; simp only [A3, mul_assoc]
    _ = A0 * A1 * A2 * A3 * ((swap4 0 2 R * planeFactor 1 0 (s 4)) * swap4 0 3 R) *
          swap4 1 3 R * planeFactor 2 3 (s 5) * swap4 2 3 R := by
        rw [swap4_conj_03_13]; simp only [mul_assoc]
    _ = A0 * A1 * A2 * A3 * A4 *
          (swap4 0 2 R * (swap4 0 3 R * (swap4 1 3 R * planeFactor 2 3 (s 5)))) *
          swap4 2 3 R := by
        rw [swap4_conj_02_10]; simp only [A4, mul_assoc]
    _ = A0 * A1 * A2 * A3 * A4 *
          (swap4 0 2 R * (swap4 0 3 R * planeFactor 2 1 (s 5)) * swap4 1 3 R) *
          swap4 2 3 R := by
        rw [swap4_conj_13_23]; simp only [mul_assoc]
    _ = A0 * A1 * A2 * A3 * A4 *
          ((swap4 0 2 R * planeFactor 2 1 (s 5)) * swap4 0 3 R * swap4 1 3 R) *
          swap4 2 3 R := by
        rw [swap4_conj_03_21]; simp only [mul_assoc]
    _ = A0 * A1 * A2 * A3 * A4 * A5 *
          (swap4 0 2 R * swap4 0 3 R * swap4 1 3 R * swap4 2 3 R) := by
        rw [swap4_conj_02_21]; simp only [A5, mul_assoc]
    _ = A0 * A1 * A2 * A3 * A4 * A5 * longestPerm4 R := by
        rw [swap4_prod_eq_longestPerm4]

/-- The six-factor braid identity stated directly in terms of `GaugeClass.prod6`. -/
theorem prod6_rightMul_J {K : Type*} [Field K] (s : Blocks K) :
    prod6 (fun i ↦ s i * antidiagJ K) =
      planeFactor 0 1 (s 0) * planeFactor 1 2 (s 1) * planeFactor 0 1 (s 2) *
        planeFactor 2 3 (s 3) * planeFactor 1 2 (s 4) * planeFactor 0 1 (s 5) *
        longestPerm4 K :=
  braid_form_sixFactor s

end BraidForm

/-! ## 3. Bazhanov–Sergeev endpoint sign group and branch theorem (`prop:bs-signs`, `prop:bs-branch`) -/

section BazhanovSergeev

variable {K : Type*} [Field K]

/-- The Bazhanov–Sergeev surface `S_{ℓ, m} = {m a = ℓ d, det M = ℓ m}`. -/
def BSSurface (ℓ m : K) (M : Matrix (Fin 2) (Fin 2) K) : Prop :=
  m * M 0 0 = ℓ * M 1 1 ∧ M.det = ℓ * m

/-- A Bazhanov–Sergeev label `(x, y, k)` on the quadric `k² = 1 - x y`. -/
@[ext]
structure BSLabel (K : Type*) [Field K] where
  x : K
  y : K
  k : K
  hk : k ^ 2 = 1 - x * y

/-- The Bazhanov–Sergeev matrix block `M_{ℓ, m}(x, y, k) = [[ℓ k, y], [-ℓ m x, m k]]`. -/
def bsBlock (ℓ m : K) (p : BSLabel K) : Matrix (Fin 2) (Fin 2) K :=
  !![ℓ * p.k, p.y; -(ℓ * m * p.x), m * p.k]

/-- Every Bazhanov–Sergeev block lies on the surface `S_{ℓ, m}`. -/
theorem bsBlock_mem_surface (ℓ m : K) (p : BSLabel K) : BSSurface ℓ m (bsBlock ℓ m p) := by
  refine ⟨?_, ?_⟩
  · simp [bsBlock]; ring
  · simp only [bsBlock, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination ℓ * m * p.hk

/-- The label-to-block map `M_{ℓ, m}` is injective for nonzero `ℓ, m`. -/
theorem bsBlock_injective {ℓ m : K} (hℓ : ℓ ≠ 0) (hm : m ≠ 0) :
    Function.Injective (bsBlock ℓ m) := by
  intro p q h
  have h00 : ℓ * p.k = ℓ * q.k := by simpa [bsBlock] using congrFun (congrFun h 0) 0
  have h01 : p.y = q.y := by simpa [bsBlock] using congrFun (congrFun h 0) 1
  have h10 : -(ℓ * m * p.x) = -(ℓ * m * q.x) := by
    simpa [bsBlock] using congrFun (congrFun h 1) 0
  have hk : p.k = q.k := mul_left_cancel₀ hℓ h00
  have hx : p.x = q.x := mul_left_cancel₀ (mul_ne_zero hℓ hm) (neg_inj.mp h10)
  exact BSLabel.ext hx h01 hk

/-- The explicit `(ℤ/2)³` gauge element
`(ε₀, ε₀, ε₀ ε₃, ε₃; ε₃, ε₄, ε₃ ε₄, ε₃ ε₄)` of Proposition `prop:bs-signs`. -/
def bsSignGauge (ε₀ ε₃ ε₄ : Kˣ) : Gauge6 K :=
  (![ε₀, ε₀, ε₀ * ε₃, ε₃], ![ε₃, ε₄, ε₃ * ε₄, ε₃ * ε₄])

/-- The diagonal sign action `(ε₀, ε₀ ε₃, ε₀ ε₄, ε₃, ε₄, ε₃ ε₄)` on `k₀, …, k₅`. -/
def bsDiagSigns (ε₀ ε₃ ε₄ : Kˣ) : Fin 6 → K :=
  ![(ε₀ : K), (ε₀ : K) * ε₃, (ε₀ : K) * ε₄, (ε₃ : K), (ε₄ : K), (ε₃ : K) * ε₄]

/-- The off-diagonal sign action `(ε₀, ε₃, ε₀ ε₃ ε₄, 1, ε₃, ε₃ ε₄)` on `(xᵢ, yᵢ)`. -/
def bsOffDiagSigns (ε₀ ε₃ ε₄ : Kˣ) : Fin 6 → K :=
  ![(ε₀ : K), (ε₃ : K), (ε₀ : K) * ε₃ * ε₄, 1, (ε₃ : K), (ε₃ : K) * ε₄]

private theorem bs_diag_and_det_eq {ℓ m : K} (hℓ : ℓ ≠ 0) (hm : m ≠ 0)
    {M : Matrix (Fin 2) (Fin 2) K} (hM : BSSurface ℓ m M) (ha : M 0 0 ≠ 0)
    {α β : K} :
    (m * (α * M 0 0) = ℓ * (β * M 1 1) ∧ α * β * M.det = ℓ * m) ↔ α = β ∧ α ^ 2 = 1 := by
  have hma : m * M 0 0 ≠ 0 := mul_ne_zero hm ha
  have hℓm : ℓ * m ≠ 0 := mul_ne_zero hℓ hm
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : α * (m * M 0 0) = β * (m * M 0 0) := by
      calc α * (m * M 0 0) = m * (α * M 0 0) := by ring
        _ = ℓ * (β * M 1 1) := h1
        _ = β * (ℓ * M 1 1) := by ring
        _ = β * (m * M 0 0) := by rw [hM.1]
    have hab : α = β := mul_right_cancel₀ hma h1'
    have h2' : (α * β) * (ℓ * m) = 1 * (ℓ * m) := by
      rw [one_mul]
      rw [hM.2] at h2
      exact h2
    have hmul : α * β = 1 := mul_right_cancel₀ hℓm h2'
    refine ⟨hab, ?_⟩
    rw [sq, ← hab] at *
    exact hmul
  · rintro ⟨rfl, hsq⟩
    refine ⟨?_, ?_⟩
    · calc m * (α * M 0 0) = α * (m * M 0 0) := by ring
        _ = α * (ℓ * M 1 1) := by rw [hM.1]
        _ = ℓ * (α * M 1 1) := by ring
    · rw [hM.2]
      calc α * α * (ℓ * m) = α ^ 2 * (ℓ * m) := by ring
        _ = ℓ * m := by rw [hsq, one_mul]

private theorem bs_surface_sandwich_iff {ℓ m : K} (hℓ : ℓ ≠ 0) (hm : m ≠ 0)
    {M : Matrix (Fin 2) (Fin 2) K} (hM : BSSurface ℓ m M) (ha : M 0 0 ≠ 0)
    {a b c d : K} :
    BSSurface ℓ m (dg a b * M * dg c d) ↔ a * c = b * d ∧ (a * c) ^ 2 = 1 := by
  have h00 : (dg a b * M * dg c d) 0 0 = (a * c) * M 0 0 := by simp; ring
  have h11 : (dg a b * M * dg c d) 1 1 = (b * d) * M 1 1 := by simp; ring
  have hdet : (dg a b * M * dg c d).det = (a * c) * (b * d) * M.det := by
    simp [Matrix.det_mul, det_dg]; ring
  rw [BSSurface, h00, h11, hdet]
  exact bs_diag_and_det_eq hℓ hm hM ha

private theorem inv_eq_self_of_sq_eq_one {u : Kˣ} (h : u ^ 2 = 1) : u⁻¹ = u := by
  apply inv_eq_of_mul_eq_one_right
  simpa [sq] using h

private theorem val_inv_eq_self_of_sq_eq_one {u : Kˣ} (h : u ^ 2 = 1) :
    ((u⁻¹ : Kˣ) : K) = (u : K) :=
  congrArg Units.val (inv_eq_self_of_sq_eq_one h)

private theorem val_sq_of_sq_eq_one {u : Kˣ} (h : u ^ 2 = 1) : (u : K) ^ 2 = 1 := by
  simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h

/-- **Proposition `prop:bs-signs` (Endpoint sign group characterization).**
For six blocks in `∏ S_{ℓᵢ, mᵢ}` with nonzero diagonal entries (`aᵢ ≠ 0`), an element
`g ∈ Gauge6 K` preserves `∏ S_{ℓᵢ, mᵢ}` if and only if it has the form
`bsSignGauge ε₀ ε₃ ε₄ = (ε₀, ε₀, ε₀ ε₃, ε₃; ε₃, ε₄, ε₃ ε₄, ε₃ ε₄)` with
`ε₀² = ε₃² = ε₄² = 1`. -/
theorem act6_mem_bsSurface_iff {ℓ m : Fin 6 → K} (hℓ : ∀ i, ℓ i ≠ 0) (hm : ∀ i, m i ≠ 0)
    {s : Blocks K} (hs : ∀ i, BSSurface (ℓ i) (m i) (s i)) (ha : ∀ i, s i 0 0 ≠ 0)
    (g : Gauge6 K) :
    (∀ i, BSSurface (ℓ i) (m i) (act6 g s i)) ↔
      ∃ ε₀ ε₃ ε₄ : Kˣ, ε₀ ^ 2 = 1 ∧ ε₃ ^ 2 = 1 ∧ ε₄ ^ 2 = 1 ∧ g = bsSignGauge ε₀ ε₃ ε₄ := by
  obtain ⟨p, q⟩ := g
  have hslot (i : Fin 6) :
      BSSurface (ℓ i) (m i) (act6 (p, q) s i) ↔
        match i with
        | 0 => (p 0 : K) = (p 1 : K) ∧ (p 0 : K) ^ 2 = 1
        | 1 => (((p 0)⁻¹ : Kˣ) : K) * (q 0 : K) = (p 2 : K) ∧
            ((((p 0)⁻¹ : Kˣ) : K) * (q 0 : K)) ^ 2 = 1
        | 2 => (((p 1)⁻¹ : Kˣ) : K) * (q 1 : K) = (((p 2)⁻¹ : Kˣ) : K) * (q 2 : K) ∧
            ((((p 1)⁻¹ : Kˣ) : K) * (q 1 : K)) ^ 2 = 1
        | 3 => (((q 0)⁻¹ : Kˣ) : K) = (p 3 : K) ∧ ((((q 0)⁻¹ : Kˣ) : K)) ^ 2 = 1
        | 4 => (((q 1)⁻¹ : Kˣ) : K) = (((p 3)⁻¹ : Kˣ) : K) * (q 3 : K) ∧
            ((((q 1)⁻¹ : Kˣ) : K)) ^ 2 = 1
        | 5 => (((q 2)⁻¹ : Kˣ) : K) = (((q 3)⁻¹ : Kˣ) : K) ∧
            ((((q 2)⁻¹ : Kˣ) : K)) ^ 2 = 1 := by
    fin_cases i
    · have h0 := bs_surface_sandwich_iff (hℓ 0) (hm 0) (hs 0) (ha 0)
        (a := 1) (b := 1) (c := (p 0 : K)) (d := (p 1 : K))
      simpa [act6, dg_one_one] using h0
    · have h1 := bs_surface_sandwich_iff (hℓ 1) (hm 1) (hs 1) (ha 1)
        (a := (((p 0)⁻¹ : Kˣ) : K)) (b := 1) (c := (q 0 : K)) (d := (p 2 : K))
      simpa [act6] using h1
    · have h2 := bs_surface_sandwich_iff (hℓ 2) (hm 2) (hs 2) (ha 2)
        (a := (((p 1)⁻¹ : Kˣ) : K)) (b := (((p 2)⁻¹ : Kˣ) : K)) (c := (q 1 : K)) (d := (q 2 : K))
      simpa [act6] using h2
    · have h3 := bs_surface_sandwich_iff (hℓ 3) (hm 3) (hs 3) (ha 3)
        (a := (((q 0)⁻¹ : Kˣ) : K)) (b := 1) (c := 1) (d := (p 3 : K))
      simpa [act6] using h3
    · have h4 := bs_surface_sandwich_iff (hℓ 4) (hm 4) (hs 4) (ha 4)
        (a := (((q 1)⁻¹ : Kˣ) : K)) (b := (((p 3)⁻¹ : Kˣ) : K)) (c := 1) (d := (q 3 : K))
      simpa [act6] using h4
    · have h5 := bs_surface_sandwich_iff (hℓ 5) (hm 5) (hs 5) (ha 5)
        (a := (((q 2)⁻¹ : Kˣ) : K)) (b := (((q 3)⁻¹ : Kˣ) : K)) (c := 1) (d := 1)
      simpa [act6, dg_one_one] using h5
  constructor
  · intro hall
    have c0 := (hslot 0).mp (hall 0)
    have c1 := (hslot 1).mp (hall 1)
    have c3 := (hslot 3).mp (hall 3)
    have c4 := (hslot 4).mp (hall 4)
    have c5 := (hslot 5).mp (hall 5)
    have hp0_sq : p 0 ^ 2 = 1 := Units.ext (by simpa [Units.val_pow_eq_pow_val] using c0.2)
    have hp1 : p 1 = p 0 := (Units.ext c0.1).symm
    have hq0_inv_sq : (q 0)⁻¹ ^ 2 = 1 :=
      Units.ext (by simpa [Units.val_pow_eq_pow_val] using c3.2)
    have hq0_sq : q 0 ^ 2 = 1 := by
      have : ((q 0)⁻¹ ^ 2)⁻¹ = 1 := by rw [hq0_inv_sq, inv_one]
      simpa [inv_pow] using this
    have hp3 : p 3 = q 0 := by
      have : p 3 = (q 0)⁻¹ := (Units.ext c3.1).symm
      rw [this, inv_eq_self_of_sq_eq_one hq0_sq]
    have hp2 : p 2 = p 0 * q 0 := by
      have : p 2 = (p 0)⁻¹ * q 0 := (Units.ext c1.1).symm
      rw [this, inv_eq_self_of_sq_eq_one hp0_sq]
    have hq1_inv_sq : (q 1)⁻¹ ^ 2 = 1 :=
      Units.ext (by simpa [Units.val_pow_eq_pow_val] using c4.2)
    have hq1_sq : q 1 ^ 2 = 1 := by
      have : ((q 1)⁻¹ ^ 2)⁻¹ = 1 := by rw [hq1_inv_sq, inv_one]
      simpa [inv_pow] using this
    have hq3 : q 3 = q 0 * q 1 := by
      have h4u : (q 1)⁻¹ = (p 3)⁻¹ * q 3 := Units.ext c4.1
      rw [inv_eq_self_of_sq_eq_one hq1_sq, hp3, inv_eq_self_of_sq_eq_one hq0_sq] at h4u
      calc q 3 = q 0 * (q 0 * q 3) := by
            rw [← mul_assoc, ← sq, hq0_sq, one_mul]
        _ = q 0 * q 1 := by rw [← h4u]
    have hq2 : q 2 = q 0 * q 1 := by
      have h5u : (q 2)⁻¹ = (q 3)⁻¹ := Units.ext c5.1
      rw [inv_inj.mp h5u, hq3]
    refine ⟨p 0, q 0, q 1, hp0_sq, hq0_sq, hq1_sq, ?_⟩
    apply Prod.ext
    · funext r; fin_cases r <;> simp [bsSignGauge, hp1, hp2, hp3]
    · funext r; fin_cases r <;> simp [bsSignGauge, hq2, hq3]
  · rintro ⟨ε₀, ε₃, ε₄, h0sq, h3sq, h4sq, heq⟩
    have hp := congrArg Prod.fst heq
    have hq := congrArg Prod.snd heq
    subst hp; subst hq
    have v0 := val_sq_of_sq_eq_one h0sq
    have v3 := val_sq_of_sq_eq_one h3sq
    have v4 := val_sq_of_sq_eq_one h4sq
    have i0 := val_inv_eq_self_of_sq_eq_one h0sq
    have i3 := val_inv_eq_self_of_sq_eq_one h3sq
    have i4 := val_inv_eq_self_of_sq_eq_one h4sq
    intro i
    rw [hslot i]
    fin_cases i <;>
      constructor <;>
      simp [bsSignGauge, i0, i3, i4, -sq_eq_one_iff] <;>
      (try ring_nf; repeat (first | rw [v0] | rw [v3] | rw [v4])) <;> ring

/-- **Proposition `prop:bs-signs` (Explicit sign action on `(xᵢ, yᵢ, kᵢ)`).**
The element `bsSignGauge ε₀ ε₃ ε₄` scales each `kᵢ` by `bsDiagSigns ε₀ ε₃ ε₄ i` and each
`(xᵢ, yᵢ)` by `bsOffDiagSigns ε₀ ε₃ ε₄ i`. -/
theorem act6_bsSignGauge_bsBlock {ℓ m : Fin 6 → K} {ε₀ ε₃ ε₄ : Kˣ}
    (h0sq : ε₀ ^ 2 = 1) (h3sq : ε₃ ^ 2 = 1) (h4sq : ε₄ ^ 2 = 1)
    (p : Fin 6 → BSLabel K) (i : Fin 6) :
    act6 (bsSignGauge ε₀ ε₃ ε₄) (fun j ↦ bsBlock (ℓ j) (m j) (p j)) i =
      !![ℓ i * (bsDiagSigns ε₀ ε₃ ε₄ i * (p i).k), bsOffDiagSigns ε₀ ε₃ ε₄ i * (p i).y;
        -(ℓ i * m i * (bsOffDiagSigns ε₀ ε₃ ε₄ i * (p i).x)),
        m i * (bsDiagSigns ε₀ ε₃ ε₄ i * (p i).k)] := by
  have v0 := val_sq_of_sq_eq_one h0sq
  have v3 := val_sq_of_sq_eq_one h3sq
  have v4 := val_sq_of_sq_eq_one h4sq
  have i0 := val_inv_eq_self_of_sq_eq_one h0sq
  have i3 := val_inv_eq_self_of_sq_eq_one h3sq
  have i4 := val_inv_eq_self_of_sq_eq_one h4sq
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    (simp [act6, bsSignGauge, bsBlock, bsDiagSigns, bsOffDiagSigns, dg, i0, i3, i4,
      -mul_eq_mul_right_iff, -mul_eq_mul_left_iff];
     first
     | rfl
     | (try ring_nf; repeat (first | rw [v0] | rw [v3] | rw [v4]); ring))

/-- **Proposition `prop:bs-signs` (Triviality from slots `0, 3, 4`).**
An element of the Bazhanov–Sergeev endpoint sign group is trivial if and only if its action
fixes the `k`-coordinates in slots `0, 3, 4` (assuming `k₀, k₃, k₄ ≠ 0`). -/
theorem bsSignGauge_eq_one_iff_k_slots {ε₀ ε₃ ε₄ : Kˣ}
    (p : Fin 6 → BSLabel K) (hk0 : (p 0).k ≠ 0) (hk3 : (p 3).k ≠ 0) (hk4 : (p 4).k ≠ 0) :
    bsSignGauge ε₀ ε₃ ε₄ = 1 ↔
      bsDiagSigns ε₀ ε₃ ε₄ 0 * (p 0).k = (p 0).k ∧
        bsDiagSigns ε₀ ε₃ ε₄ 3 * (p 3).k = (p 3).k ∧
        bsDiagSigns ε₀ ε₃ ε₄ 4 * (p 4).k = (p 4).k := by
  constructor
  · intro h
    have h0 : ε₀ = 1 := by simpa [bsSignGauge] using congrFun (congrArg Prod.fst h) 0
    have h3 : ε₃ = 1 := by simpa [bsSignGauge] using congrFun (congrArg Prod.snd h) 0
    have h4 : ε₄ = 1 := by simpa [bsSignGauge] using congrFun (congrArg Prod.snd h) 1
    simp [bsDiagSigns, h0, h3, h4]
  · rintro ⟨e0, e3, e4⟩
    have h0 : ε₀ = 1 := Units.ext (mul_right_cancel₀ hk0 (by simpa [bsDiagSigns] using e0))
    have h3 : ε₃ = 1 := Units.ext (mul_right_cancel₀ hk3 (by simpa [bsDiagSigns] using e3))
    have h4 : ε₄ = 1 := Units.ext (mul_right_cancel₀ hk4 (by simpa [bsDiagSigns] using e4))
    subst h0; subst h3; subst h4
    apply Prod.ext <;> (funext r; fin_cases r <;> simp [bsSignGauge])

/-- The Bazhanov–Sergeev endpoint sign subgroup `Γ ≤ Gauge6 K`. -/
def bsSignSubgroup (K : Type*) [Field K] : Subgroup (Gauge6 K) where
  carrier := {g | ∃ ε₀ ε₃ ε₄ : Kˣ, ε₀ ^ 2 = 1 ∧ ε₃ ^ 2 = 1 ∧ ε₄ ^ 2 = 1 ∧
    g = bsSignGauge ε₀ ε₃ ε₄}
  mul_mem' := by
    rintro _ _ ⟨a0, a3, a4, ha0, ha3, ha4, rfl⟩ ⟨b0, b3, b4, hb0, hb3, hb4, rfl⟩
    refine ⟨a0 * b0, a3 * b3, a4 * b4, by rw [mul_pow, ha0, hb0, one_mul],
      by rw [mul_pow, ha3, hb3, one_mul], by rw [mul_pow, ha4, hb4, one_mul], ?_⟩
    apply Prod.ext <;> (funext r; fin_cases r <;> simp [bsSignGauge, mul_assoc, mul_left_comm])
  one_mem' := by
    refine ⟨1, 1, 1, one_pow 2, one_pow 2, one_pow 2, ?_⟩
    apply Prod.ext <;> (funext r; fin_cases r <;> simp [bsSignGauge])
  inv_mem' := by
    rintro _ ⟨a0, a3, a4, ha0, ha3, ha4, rfl⟩
    refine ⟨a0, a3, a4, ha0, ha3, ha4, ?_⟩
    have i0 := inv_eq_self_of_sq_eq_one ha0
    have i3 := inv_eq_self_of_sq_eq_one ha3
    have i4 := inv_eq_self_of_sq_eq_one ha4
    have i03 := inv_eq_self_of_sq_eq_one (by rw [mul_pow, ha0, ha3, one_mul] : (a0 * a3) ^ 2 = 1)
    have i34 := inv_eq_self_of_sq_eq_one (by rw [mul_pow, ha3, ha4, one_mul] : (a3 * a4) ^ 2 = 1)
    apply Prod.ext <;>
      (funext r; fin_cases r <;> simp [bsSignGauge, i0, i3, i4, i03, i34])

private def zmod2ToSign (z : ZMod 2) : Kˣ :=
  match z with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -1

private theorem zmod2ToSign_sq (z : ZMod 2) : (zmod2ToSign (K := K) z) ^ 2 = 1 := by
  fin_cases z <;> simp [zmod2ToSign]

private theorem zmod2ToSign_add : ∀ a b : ZMod 2,
    zmod2ToSign (K := K) (a + b) = zmod2ToSign a * zmod2ToSign b
  | ⟨0, _⟩, ⟨0, _⟩ => by show (1 : Kˣ) = 1 * 1; simp
  | ⟨0, _⟩, ⟨1, _⟩ => by show (-1 : Kˣ) = 1 * (-1); simp
  | ⟨1, _⟩, ⟨0, _⟩ => by show (-1 : Kˣ) = (-1) * 1; simp
  | ⟨1, _⟩, ⟨1, _⟩ => by show (1 : Kˣ) = (-1) * (-1); simp

private theorem neg_one_ne_one_of_two_ne_zero (h2 : (2 : K) ≠ 0) : (-1 : Kˣ) ≠ 1 := by
  intro h
  have hv : (-1 : K) = 1 := congrArg Units.val h
  apply h2
  linear_combination -hv

private theorem eq_one_or_neg_one_of_sq_eq_one {u : Kˣ} (h : u ^ 2 = 1) : u = 1 ∨ u = -1 := by
  have hv : (u : K) ^ 2 = 1 := val_sq_of_sq_eq_one h
  rcases sq_eq_one_iff.mp hv with h1 | h1
  · exact Or.inl (Units.ext h1)
  · exact Or.inr (Units.ext h1)

private def bsSignHom (K : Type*) [Field K] :
    Multiplicative (Fin 3 → ZMod 2) →* bsSignSubgroup K where
  toFun v :=
    ⟨bsSignGauge (zmod2ToSign (Multiplicative.toAdd v 0))
      (zmod2ToSign (Multiplicative.toAdd v 1))
      (zmod2ToSign (Multiplicative.toAdd v 2)),
    ⟨_, _, _, zmod2ToSign_sq _, zmod2ToSign_sq _, zmod2ToSign_sq _, rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    apply Prod.ext <;> (funext r; fin_cases r <;> simp [bsSignGauge, zmod2ToSign])
  map_mul' v w := by
    apply Subtype.ext
    apply Prod.ext <;>
      (funext r; fin_cases r <;>
        simp [bsSignGauge, zmod2ToSign_add, mul_assoc, mul_left_comm])

/-- **Proposition `prop:bs-signs` (`Γ ≅ (ℤ/2)³`).**
Whenever `2 ≠ 0` in `K`, the Bazhanov–Sergeev endpoint sign subgroup is isomorphic to
`(ℤ/2)³` (written multiplicatively as `Multiplicative (Fin 3 → ZMod 2)`). -/
noncomputable def bsSignSubgroupEquiv (h2 : (2 : K) ≠ 0) :
    Multiplicative (Fin 3 → ZMod 2) ≃* bsSignSubgroup K :=
  MulEquiv.ofBijective (bsSignHom K) ⟨by
    intro v w h
    have hv := congrArg Subtype.val h
    have h0 : zmod2ToSign (K := K) (Multiplicative.toAdd v 0) =
        zmod2ToSign (Multiplicative.toAdd w 0) := by
      simpa [bsSignHom, bsSignGauge] using congrFun (congrArg Prod.fst hv) 0
    have h1 : zmod2ToSign (K := K) (Multiplicative.toAdd v 1) =
        zmod2ToSign (Multiplicative.toAdd w 1) := by
      simpa [bsSignHom, bsSignGauge] using congrFun (congrArg Prod.snd hv) 0
    have h2' : zmod2ToSign (K := K) (Multiplicative.toAdd v 2) =
        zmod2ToSign (Multiplicative.toAdd w 2) := by
      simpa [bsSignHom, bsSignGauge] using congrFun (congrArg Prod.snd hv) 1
    have hinj : Function.Injective (zmod2ToSign (K := K)) := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd hab.symm (neg_one_ne_one_of_two_ne_zero h2)
      · exact absurd hab (neg_one_ne_one_of_two_ne_zero h2)
      · rfl
    apply Multiplicative.toAdd.injective
    funext j
    fin_cases j
    · exact hinj h0
    · exact hinj h1
    · exact hinj h2',
   by
    rintro ⟨g, ε₀, ε₃, ε₄, h0sq, h3sq, h4sq, rfl⟩
    obtain ⟨z0, hz0⟩ : ∃ z : ZMod 2, zmod2ToSign (K := K) z = ε₀ := by
      rcases eq_one_or_neg_one_of_sq_eq_one h0sq with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    obtain ⟨z3, hz3⟩ : ∃ z : ZMod 2, zmod2ToSign (K := K) z = ε₃ := by
      rcases eq_one_or_neg_one_of_sq_eq_one h3sq with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    obtain ⟨z4, hz4⟩ : ∃ z : ZMod 2, zmod2ToSign (K := K) z = ε₄ := by
      rcases eq_one_or_neg_one_of_sq_eq_one h4sq with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    refine ⟨Multiplicative.ofAdd ![z0, z3, z4], Subtype.ext ?_⟩
    simp [bsSignHom, hz0, hz3, hz4]⟩

/-! ### Local uniqueness on a positive branch domain -/

/-- **Bazhanov–Sergeev local uniqueness on `X⁺`.**
Let `Pos : K → Prop` separate signs (`∀ k, Pos k → k ≠ 0 ∧ ¬ Pos (-k)`). For any nonzero
slot parameters `(ℓ₁, m₁), (ℓ₂, m₂), (ℓ₃, m₃)`, any two outputs in `(X⁺)³` with the same
three-factor product coincide. -/
theorem bs_local_unique_on_pos (Pos : K → Prop)
    (hpos : ∀ k, Pos k → k ≠ 0 ∧ ¬ Pos (-k))
    {ℓ₁ m₁ ℓ₂ m₂ ℓ₃ m₃ : K}
    (hℓ₁ : ℓ₁ ≠ 0) (hm₁ : m₁ ≠ 0) (hℓ₂ : ℓ₂ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hℓ₃ : ℓ₃ ≠ 0) (hm₃ : m₃ ≠ 0)
    {q₁ q₂ : Triple (BSLabel K)}
    (hq₁ : Pos q₁.1.k ∧ Pos q₁.2.1.k ∧ Pos q₁.2.2.k)
    (hq₂ : Pos q₂.1.k ∧ Pos q₂.2.1.k ∧ Pos q₂.2.2.k)
    (hprod : prod3 (bsBlock ℓ₁ m₁ q₂.1, bsBlock ℓ₂ m₂ q₂.2.1, bsBlock ℓ₃ m₃ q₂.2.2) =
      prod3 (bsBlock ℓ₁ m₁ q₁.1, bsBlock ℓ₂ m₂ q₁.2.1, bsBlock ℓ₃ m₃ q₁.2.2)) :
    q₂ = q₁ := by
  have hdet1 : (bsBlock ℓ₁ m₁ q₁.1).det ≠ 0 := by
    rw [(bsBlock_mem_surface ℓ₁ m₁ q₁.1).2]; exact mul_ne_zero hℓ₁ hm₁
  have hdet3 : (bsBlock ℓ₃ m₃ q₁.2.2).det ≠ 0 := by
    rw [(bsBlock_mem_surface ℓ₃ m₃ q₁.2.2).2]; exact mul_ne_zero hℓ₃ hm₃
  have hdet1' : (bsBlock ℓ₁ m₁ q₂.1).det ≠ 0 := by
    rw [(bsBlock_mem_surface ℓ₁ m₁ q₂.1).2]; exact mul_ne_zero hℓ₁ hm₁
  have hdet3' : (bsBlock ℓ₃ m₃ q₂.2.2).det ≠ 0 := by
    rw [(bsBlock_mem_surface ℓ₃ m₃ q₂.2.2).2]; exact mul_ne_zero hℓ₃ hm₃
  have hmid : MidDiag (bsBlock ℓ₁ m₁ q₁.1, bsBlock ℓ₂ m₂ q₁.2.1, bsBlock ℓ₃ m₃ q₁.2.2) :=
    ⟨by simpa [bsBlock] using mul_ne_zero hℓ₂ (hpos _ hq₁.2.1).1,
     by simpa [bsBlock] using mul_ne_zero hm₂ (hpos _ hq₁.2.1).1⟩
  obtain ⟨⟨l0, m0, n0⟩, hgauge⟩ :=
    exists_gauge3_of_prod3_eq hdet1 hdet3 hdet1' hdet3' hmid hprod
  simp only [gauge3, Prod.mk.injEq] at hgauge
  obtain ⟨h1, h2, h3⟩ := hgauge
  have h1s : BSSurface ℓ₁ m₁ (dg 1 1 * bsBlock ℓ₁ m₁ q₁.1 * dg (l0 : K) (m0 : K)) := by
    rw [dg_one_one, one_mul, ← h1]; exact bsBlock_mem_surface ℓ₁ m₁ q₂.1
  have h1a : (bsBlock ℓ₁ m₁ q₁.1) 0 0 ≠ 0 := by
    simpa [bsBlock] using mul_ne_zero hℓ₁ (hpos _ hq₁.1).1
  have ⟨hlm, hlsq⟩ := (bs_surface_sandwich_iff hℓ₁ hm₁ (bsBlock_mem_surface ℓ₁ m₁ q₁.1) h1a).mp h1s
  simp only [one_mul] at hlm hlsq
  have hl1 : l0 = 1 := by
    have hsq : l0 ^ 2 = 1 := Units.ext (by simpa [Units.val_pow_eq_pow_val] using hlsq)
    rcases eq_one_or_neg_one_of_sq_eq_one hsq with h | h
    · exact h
    · exfalso
      have he00 : ℓ₁ * q₂.1.k = ℓ₁ * q₁.1.k * (l0 : K) := by
        simpa [bsBlock] using congrFun (congrFun h1 0) 0
      rw [h] at he00
      simp only [Units.val_neg, Units.val_one] at he00
      have hk : q₂.1.k = -q₁.1.k := mul_left_cancel₀ hℓ₁ (by linear_combination he00)
      exact (hpos _ hq₁.1).2 (hk ▸ hq₂.1)
  have hm1' : m0 = 1 := Units.ext (by simpa [hl1] using hlm.symm)
  have h2s : BSSurface ℓ₂ m₂
      (dg (((l0⁻¹ : Kˣ) : K)) 1 * bsBlock ℓ₂ m₂ q₁.2.1 * dg 1 (n0 : K)) := by
    rw [← h2]; exact bsBlock_mem_surface ℓ₂ m₂ q₂.2.1
  have h2a : (bsBlock ℓ₂ m₂ q₁.2.1) 0 0 ≠ 0 := by
    simpa [bsBlock] using mul_ne_zero hℓ₂ (hpos _ hq₁.2.1).1
  obtain ⟨hn, -⟩ := (bs_surface_sandwich_iff hℓ₂ hm₂ (bsBlock_mem_surface ℓ₂ m₂ q₁.2.1) h2a).mp h2s
  have hn1 : n0 = 1 := Units.ext (by simpa [hl1] using hn.symm)
  subst hl1; subst hm1'; subst hn1
  simp only [inv_one, Units.val_one, dg_one_one, mul_one, one_mul] at h1 h2 h3
  exact Prod.ext (bsBlock_injective hℓ₁ hm₁ h1)
    (Prod.ext (bsBlock_injective hℓ₂ hm₂ h2) (bsBlock_injective hℓ₃ hm₃ h3))

/-! ### Slot-dependent four-step paths and Proposition `prop:bs-branch` -/

section SlotDependentPaths

variable {X M : Type*} [Monoid M]

/-- Left four-flip path with face-dependent maps `(R₀, R₁, R₂, R₃)`. -/
def leftPath4 (R₀ R₁ R₂ R₃ : Triple X → Triple X) (x : State X) : State X :=
  step₂₃₄ R₃ (step₁₃₄ R₂ (step₁₂₄ R₁ (step₁₂₃ R₀ x)))

/-- Right four-flip path with face-dependent maps `(R₀, R₁, R₂, R₃)`. -/
def rightPath4 (R₀ R₁ R₂ R₃ : Triple X → Triple X) (x : State X) : State X :=
  step₁₂₃ R₀ (step₁₂₄ R₁ (step₁₃₄ R₂ (step₂₃₄ R₃ x)))

/-- The four actual inputs along `leftPath4`. -/
def leftInputs4 (R₀ R₁ R₂ : Triple X → Triple X) (x : State X) : Fin 4 → Triple X :=
  ![readTriple x 0 1 2,
    readTriple (step₁₂₃ R₀ x) 0 3 4,
    readTriple (step₁₂₄ R₁ (step₁₂₃ R₀ x)) 1 3 5,
    readTriple (step₁₃₄ R₂ (step₁₂₄ R₁ (step₁₂₃ R₀ x))) 2 4 5]

/-- The four actual inputs along `rightPath4`. -/
def rightInputs4 (R₁ R₂ R₃ : Triple X → Triple X) (x : State X) : Fin 4 → Triple X :=
  ![readTriple x 2 4 5,
    readTriple (step₂₃₄ R₃ x) 1 3 5,
    readTriple (step₁₃₄ R₂ (step₂₃₄ R₃ x)) 0 3 4,
    readTriple (step₁₂₄ R₁ (step₁₃₄ R₂ (step₂₃₄ R₃ x))) 0 1 2]

/-- All eight face calls along both paths lie in their respective face domains. -/
def PathsDomain4 (R₀ R₁ R₂ R₃ : Triple X → Triple X)
    (D₀ D₁ D₂ D₃ : Triple X → Prop) (x : State X) : Prop :=
  D₀ (leftInputs4 R₀ R₁ R₂ x 0) ∧ D₁ (leftInputs4 R₀ R₁ R₂ x 1) ∧
  D₂ (leftInputs4 R₀ R₁ R₂ x 2) ∧ D₃ (leftInputs4 R₀ R₁ R₂ x 3) ∧
  D₃ (rightInputs4 R₁ R₂ R₃ x 0) ∧ D₂ (rightInputs4 R₁ R₂ R₃ x 1) ∧
  D₁ (rightInputs4 R₁ R₂ R₃ x 2) ∧ D₀ (rightInputs4 R₁ R₂ R₃ x 3)

private theorem left4_step1 {L : Fin 6 → X → M} {R₀ : Triple X → Triple X} (x : State X)
    (ht : LocalRefactorization L R₀ 0 1 2 (readTriple x 0 1 2)) :
    reverseProduct L x = word L (step₁₂₃ R₀ x) 5 4 3 0 1 2 := by
  have he := congrArg (fun z ↦ L 5 (x 5) * (L 4 (x 4) * (L 3 (x 3) * z))) ht
  simpa [LocalRefactorization, reverseProduct, word, step₁₂₃, onTriple, readTriple,
    mul_assoc] using he

private theorem left4_step2 {L : Fin 6 → X → M} {R₁ : Triple X → Triple X} (x : State X)
    (ht : LocalRefactorization L R₁ 0 3 4 (readTriple x 0 3 4)) :
    word L x 5 4 3 0 1 2 = word L (step₁₂₄ R₁ x) 5 0 3 4 1 2 := by
  have he := congrArg (fun z ↦ L 5 (x 5) * (z * (L 1 (x 1) * L 2 (x 2)))) ht
  simpa [LocalRefactorization, word, step₁₂₄, onTriple, readTriple, mul_assoc] using he

private theorem left4_step3 {L : Fin 6 → X → M} {R₂ : Triple X → Triple X} (x : State X)
    (hc : DisjointCommute L) (ht : LocalRefactorization L R₂ 1 3 5 (readTriple x 1 3 5)) :
    word L x 5 0 3 4 1 2 = word L (step₁₃₄ R₂ x) 0 1 3 5 4 2 := by
  have he := congrArg (fun z ↦ L 0 (x 0) * (z * (L 4 (x 4) * L 2 (x 2)))) ht
  simpa [LocalRefactorization, word, step₁₃₄, onTriple, readTriple, mul_assoc,
    (hc.plane12_34 (x 0) (x 5)).symm.left_comm,
    (hc.plane13_24 (x 1) (x 4)).symm.left_comm] using he

private theorem left4_step4 {L : Fin 6 → X → M} {R₃ : Triple X → Triple X} (x : State X)
    (hc : DisjointCommute L) (ht : LocalRefactorization L R₃ 2 4 5 (readTriple x 2 4 5)) :
    word L x 0 1 3 5 4 2 = canonicalProduct L (step₂₃₄ R₃ x) := by
  have he := congrArg (fun z ↦ L 0 (x 0) * (L 1 (x 1) * (L 3 (x 3) * z))) ht
  simpa [LocalRefactorization, word, canonicalProduct, step₂₃₄, onTriple, readTriple,
    mul_assoc, (hc.plane23_14 (R₃ (x 2, x 4, x 5)).1 (x 3)).symm.left_comm] using he

private theorem right4_step1 {L : Fin 6 → X → M} {R₃ : Triple X → Triple X} (x : State X)
    (hc : DisjointCommute L) (ht : LocalRefactorization L R₃ 2 4 5 (readTriple x 2 4 5)) :
    reverseProduct L x = word L (step₂₃₄ R₃ x) 2 4 5 3 1 0 := by
  have he := congrArg (fun z ↦ z * (L 3 (x 3) * (L 1 (x 1) * L 0 (x 0)))) ht
  simpa [LocalRefactorization, reverseProduct, word, step₂₃₄, onTriple, readTriple,
    mul_assoc, (hc.plane23_14 (x 2) (x 3)).symm.left_comm] using he

private theorem right4_step2 {L : Fin 6 → X → M} {R₂ : Triple X → Triple X} (x : State X)
    (ht : LocalRefactorization L R₂ 1 3 5 (readTriple x 1 3 5)) :
    word L x 2 4 5 3 1 0 = word L (step₁₃₄ R₂ x) 2 4 1 3 5 0 := by
  have he := congrArg (fun z ↦ L 2 (x 2) * (L 4 (x 4) * (z * L 0 (x 0)))) ht
  simpa [LocalRefactorization, word, step₁₃₄, onTriple, readTriple, mul_assoc] using he

private theorem right4_step3 {L : Fin 6 → X → M} {R₁ : Triple X → Triple X} (x : State X)
    (hc : DisjointCommute L) (ht : LocalRefactorization L R₁ 0 3 4 (readTriple x 0 3 4)) :
    word L x 2 4 1 3 5 0 = word L (step₁₂₄ R₁ x) 2 1 0 3 4 5 := by
  have he := congrArg (fun z ↦ L 2 (x 2) * (L 1 (x 1) * (z * L 5 (x 5)))) ht
  simpa [LocalRefactorization, word, step₁₂₄, onTriple, readTriple, mul_assoc,
    (hc.plane12_34 (x 0) (x 5)).symm.eq,
    (hc.plane13_24 (x 1) (x 4)).symm.left_comm] using he

private theorem right4_step4 {L : Fin 6 → X → M} {R₀ : Triple X → Triple X} (x : State X)
    (ht : LocalRefactorization L R₀ 0 1 2 (readTriple x 0 1 2)) :
    word L x 2 1 0 3 4 5 = canonicalProduct L (step₁₂₃ R₀ x) := by
  have he := congrArg (fun z ↦ z * (L 3 (x 3) * (L 4 (x 4) * L 5 (x 5)))) ht
  simpa [LocalRefactorization, canonicalProduct, word, step₁₂₃, onTriple, readTriple,
    mul_assoc] using he

/-- Slot-dependent local refactorization preserves the six-factor canonical product along
both tetrahedron paths. -/
theorem canonicalProduct_paths4 {L : Fin 6 → X → M} (hc : DisjointCommute L)
    (R₀ R₁ R₂ R₃ : Triple X → Triple X) (D₀ D₁ D₂ D₃ : Triple X → Prop)
    (h0 : ∀ q, D₀ q → LocalRefactorization L R₀ 0 1 2 q)
    (h1 : ∀ q, D₁ q → LocalRefactorization L R₁ 0 3 4 q)
    (h2 : ∀ q, D₂ q → LocalRefactorization L R₂ 1 3 5 q)
    (h3 : ∀ q, D₃ q → LocalRefactorization L R₃ 2 4 5 q)
    (x : State X) (hx : PathsDomain4 R₀ R₁ R₂ R₃ D₀ D₁ D₂ D₃ x) :
    canonicalProduct L (leftPath4 R₀ R₁ R₂ R₃ x) =
      canonicalProduct L (rightPath4 R₀ R₁ R₂ R₃ x) := by
  obtain ⟨dl0, dl1, dl2, dl3, dr0, dr1, dr2, dr3⟩ := hx
  have hl := (left4_step1 x (h0 _ dl0)).trans
    ((left4_step2 _ (h1 _ dl1)).trans
      ((left4_step3 _ hc (h2 _ dl2)).trans (left4_step4 _ hc (h3 _ dl3))))
  have hr := (right4_step1 x hc (h3 _ dr0)).trans
    ((right4_step2 _ (h2 _ dr1)).trans
      ((right4_step3 _ hc (h1 _ dr2)).trans (right4_step4 _ (h0 _ dr3))))
  exact hl.symm.trans hr

/-- Every coordinate of `leftPath4` is an output coordinate of one of the four calls along the
left path. -/
theorem leftPath4_outputs_mem {P : X → Prop} (R₀ R₁ R₂ R₃ : Triple X → Triple X)
    (D₀ D₁ D₂ D₃ : Triple X → Prop)
    (hP1 : ∀ q, D₁ q → P (R₁ q).1 ∧ P (R₁ q).2.1 ∧ P (R₁ q).2.2)
    (hP2 : ∀ q, D₂ q → P (R₂ q).1 ∧ P (R₂ q).2.1 ∧ P (R₂ q).2.2)
    (hP3 : ∀ q, D₃ q → P (R₃ q).1 ∧ P (R₃ q).2.1 ∧ P (R₃ q).2.2)
    (x : State X) (hx : PathsDomain4 R₀ R₁ R₂ R₃ D₀ D₁ D₂ D₃ x) (i : Fin 6) :
    P (leftPath4 R₀ R₁ R₂ R₃ x i) := by
  obtain ⟨-, dl1, dl2, dl3, -, -, -, -⟩ := hx
  fin_cases i
  · simpa [leftPath4, step₂₃₄, step₁₃₄, step₁₂₄, onTriple, leftInputs4] using (hP1 _ dl1).1
  · simpa [leftPath4, step₂₃₄, step₁₃₄, onTriple, leftInputs4] using (hP2 _ dl2).1
  · simpa [leftPath4, step₂₃₄, onTriple, leftInputs4] using (hP3 _ dl3).1
  · simpa [leftPath4, step₂₃₄, step₁₃₄, onTriple, leftInputs4] using (hP2 _ dl2).2.1
  · simpa [leftPath4, step₂₃₄, onTriple, leftInputs4] using (hP3 _ dl3).2.1
  · simpa [leftPath4, step₂₃₄, onTriple, leftInputs4] using (hP3 _ dl3).2.2

/-- Every coordinate of `rightPath4` is an output coordinate of one of the four calls along the
right path. -/
theorem rightPath4_outputs_mem {P : X → Prop} (R₀ R₁ R₂ R₃ : Triple X → Triple X)
    (D₀ D₁ D₂ D₃ : Triple X → Prop)
    (hP0 : ∀ q, D₀ q → P (R₀ q).1 ∧ P (R₀ q).2.1 ∧ P (R₀ q).2.2)
    (hP1 : ∀ q, D₁ q → P (R₁ q).1 ∧ P (R₁ q).2.1 ∧ P (R₁ q).2.2)
    (hP2 : ∀ q, D₂ q → P (R₂ q).1 ∧ P (R₂ q).2.1 ∧ P (R₂ q).2.2)
    (x : State X) (hx : PathsDomain4 R₀ R₁ R₂ R₃ D₀ D₁ D₂ D₃ x) (i : Fin 6) :
    P (rightPath4 R₀ R₁ R₂ R₃ x i) := by
  obtain ⟨-, -, -, -, -, dr1, dr2, dr3⟩ := hx
  fin_cases i
  · simpa [rightPath4, step₁₂₃, onTriple, rightInputs4] using (hP0 _ dr3).1
  · simpa [rightPath4, step₁₂₃, onTriple, rightInputs4] using (hP0 _ dr3).2.1
  · simpa [rightPath4, step₁₂₃, onTriple, rightInputs4] using (hP0 _ dr3).2.2
  · simpa [rightPath4, step₁₂₃, step₁₂₄, onTriple, rightInputs4] using (hP1 _ dr2).2.1
  · simpa [rightPath4, step₁₂₃, step₁₂₄, onTriple, rightInputs4] using (hP1 _ dr2).2.2
  · simpa [rightPath4, step₁₂₃, step₁₂₄, step₁₃₄, onTriple, rightInputs4] using (hP2 _ dr1).2.2

end SlotDependentPaths

private def bsBlockTagged (ℓ m : Fin 6 → K) (p : Fin 6 × BSLabel K) :
    Matrix (Fin 2) (Fin 2) K :=
  bsBlock (ℓ p.1) (m p.1) p.2

/-- The slot-dependent six-factor embedding of Bazhanov–Sergeev blocks. -/
def bsFactor (ℓ m : Fin 6 → K) : Fin 6 → BSLabel K → Matrix (Fin 4) (Fin 4) K :=
  fun i p ↦ factor (bsBlockTagged ℓ m) i (i, p)

theorem bsFactor_disjointCommute (ℓ m : Fin 6 → K) : DisjointCommute (bsFactor ℓ m) :=
  ⟨fun a f ↦ (disjointCommute (bsBlockTagged ℓ m)).plane12_34 (0, a) (5, f),
   fun b e ↦ (disjointCommute (bsBlockTagged ℓ m)).plane13_24 (1, b) (4, e),
   fun c d ↦ (disjointCommute (bsBlockTagged ℓ m)).plane23_14 (2, c) (3, d)⟩

theorem canonicalProduct_bsFactor (ℓ m : Fin 6 → K) (x : State (BSLabel K)) :
    canonicalProduct (bsFactor ℓ m) x = prod6 (fun i ↦ bsBlock (ℓ i) (m i) (x i)) := rfl

/-- Slot-dependent local Yang–Baxter equation for three Bazhanov–Sergeev parameter pairs. -/
def BSLocalEq (ℓ₁ m₁ ℓ₂ m₂ ℓ₃ m₃ : K) (q q' : Triple (BSLabel K)) : Prop :=
  emb12 (bsBlock ℓ₁ m₁ q'.1) * emb13 (bsBlock ℓ₂ m₂ q'.2.1) * emb23 (bsBlock ℓ₃ m₃ q'.2.2) =
    emb23 (bsBlock ℓ₃ m₃ q.2.2) * emb13 (bsBlock ℓ₂ m₂ q.2.1) * emb12 (bsBlock ℓ₁ m₁ q.1)

private theorem bsLocalRefactorization_of_bsLocalEq (ℓ m : Fin 6 → K)
    (R₀ R₁ R₂ R₃ : Triple (BSLabel K) → Triple (BSLabel K))
    (q : Triple (BSLabel K)) :
    (BSLocalEq (ℓ 0) (m 0) (ℓ 1) (m 1) (ℓ 2) (m 2) q (R₀ q) →
      LocalRefactorization (bsFactor ℓ m) R₀ 0 1 2 q) ∧
    (BSLocalEq (ℓ 0) (m 0) (ℓ 3) (m 3) (ℓ 4) (m 4) q (R₁ q) →
      LocalRefactorization (bsFactor ℓ m) R₁ 0 3 4 q) ∧
    (BSLocalEq (ℓ 1) (m 1) (ℓ 3) (m 3) (ℓ 5) (m 5) q (R₂ q) →
      LocalRefactorization (bsFactor ℓ m) R₂ 1 3 5 q) ∧
    (BSLocalEq (ℓ 2) (m 2) (ℓ 4) (m 4) (ℓ 5) (m 5) q (R₃ q) →
      LocalRefactorization (bsFactor ℓ m) R₃ 2 4 5 q) :=
  ⟨fun h ↦ (localRelation_iff (bsBlockTagged ℓ m) 0
      ((0, q.1), (1, q.2.1), (2, q.2.2)) ((0, (R₀ q).1), (1, (R₀ q).2.1), (2, (R₀ q).2.2))).mpr h,
   fun h ↦ (localRelation_iff (bsBlockTagged ℓ m) 1
      ((0, q.1), (3, q.2.1), (4, q.2.2)) ((0, (R₁ q).1), (3, (R₁ q).2.1), (4, (R₁ q).2.2))).mpr h,
   fun h ↦ (localRelation_iff (bsBlockTagged ℓ m) 2
      ((1, q.1), (3, q.2.1), (5, q.2.2)) ((1, (R₂ q).1), (3, (R₂ q).2.1), (5, (R₂ q).2.2))).mpr h,
   fun h ↦ (localRelation_iff (bsBlockTagged ℓ m) 3
      ((2, q.1), (4, q.2.1), (5, q.2.2)) ((2, (R₃ q).1), (4, (R₃ q).2.1), (5, (R₃ q).2.2))).mpr h⟩

/-- **Proposition `prop:bs-branch` (Tetrahedron equation on the positive branch domain).**
For any field `K` with a sign-separating predicate `Pos` (`∀ k, Pos k → k ≠ 0 ∧ ¬ Pos (-k)`),
nonzero slot-dependent parameters `(ℓᵢ, mᵢ)`, and four face maps solving the slot-dependent
local equations on domains `D₀, D₁, D₂, D₃` with outputs in `(X⁺)³`, if all eight calls of
the two paths lie in their respective domains then the two endpoints coincide. -/
theorem bs_tetrahedron_branch (Pos : K → Prop)
    (hpos : ∀ k, Pos k → k ≠ 0 ∧ ¬ Pos (-k))
    (ℓ m : Fin 6 → K) (hℓ : ∀ i, ℓ i ≠ 0) (hm : ∀ i, m i ≠ 0)
    (R₀ R₁ R₂ R₃ : Triple (BSLabel K) → Triple (BSLabel K))
    (D₀ D₁ D₂ D₃ : Triple (BSLabel K) → Prop)
    (h0 : ∀ q, D₀ q → BSLocalEq (ℓ 0) (m 0) (ℓ 1) (m 1) (ℓ 2) (m 2) q (R₀ q))
    (h1 : ∀ q, D₁ q → BSLocalEq (ℓ 0) (m 0) (ℓ 3) (m 3) (ℓ 4) (m 4) q (R₁ q))
    (h2 : ∀ q, D₂ q → BSLocalEq (ℓ 1) (m 1) (ℓ 3) (m 3) (ℓ 5) (m 5) q (R₂ q))
    (h3 : ∀ q, D₃ q → BSLocalEq (ℓ 2) (m 2) (ℓ 4) (m 4) (ℓ 5) (m 5) q (R₃ q))
    (hP0 : ∀ q, D₀ q → Pos (R₀ q).1.k ∧ Pos (R₀ q).2.1.k ∧ Pos (R₀ q).2.2.k)
    (hP1 : ∀ q, D₁ q → Pos (R₁ q).1.k ∧ Pos (R₁ q).2.1.k ∧ Pos (R₁ q).2.2.k)
    (hP2 : ∀ q, D₂ q → Pos (R₂ q).1.k ∧ Pos (R₂ q).2.1.k ∧ Pos (R₂ q).2.2.k)
    (hP3 : ∀ q, D₃ q → Pos (R₃ q).1.k ∧ Pos (R₃ q).2.1.k ∧ Pos (R₃ q).2.2.k)
    (x : State (BSLabel K)) (hx : PathsDomain4 R₀ R₁ R₂ R₃ D₀ D₁ D₂ D₃ x) :
    leftPath4 R₀ R₁ R₂ R₃ x = rightPath4 R₀ R₁ R₂ R₃ x := by
  set pL := leftPath4 R₀ R₁ R₂ R₃ x
  set pR := rightPath4 R₀ R₁ R₂ R₃ x
  have hPL : ∀ i, Pos (pL i).k :=
    leftPath4_outputs_mem (P := fun p : BSLabel K ↦ Pos p.k) R₀ R₁ R₂ R₃ D₀ D₁ D₂ D₃
      hP1 hP2 hP3 x hx
  have hPR : ∀ i, Pos (pR i).k :=
    rightPath4_outputs_mem (P := fun p : BSLabel K ↦ Pos p.k) R₀ R₁ R₂ R₃ D₀ D₁ D₂ D₃
      hP0 hP1 hP2 x hx
  have hp : prod6 (fun i ↦ bsBlock (ℓ i) (m i) (pR i)) =
      prod6 (fun i ↦ bsBlock (ℓ i) (m i) (pL i)) := by
    rw [← canonicalProduct_bsFactor, ← canonicalProduct_bsFactor]
    exact (canonicalProduct_paths4 (bsFactor_disjointCommute ℓ m) R₀ R₁ R₂ R₃ D₀ D₁ D₂ D₃
      (fun q hq ↦ (bsLocalRefactorization_of_bsLocalEq ℓ m R₀ R₁ R₂ R₃ q).1 (h0 q hq))
      (fun q hq ↦ (bsLocalRefactorization_of_bsLocalEq ℓ m R₀ R₁ R₂ R₃ q).2.1 (h1 q hq))
      (fun q hq ↦ (bsLocalRefactorization_of_bsLocalEq ℓ m R₀ R₁ R₂ R₃ q).2.2.1 (h2 q hq))
      (fun q hq ↦ (bsLocalRefactorization_of_bsLocalEq ℓ m R₀ R₁ R₂ R₃ q).2.2.2 (h3 q hq))
      x hx).symm
  have hdetL : ∀ i, (bsBlock (ℓ i) (m i) (pL i)).det ≠ 0 := fun i ↦ by
    rw [(bsBlock_mem_surface (ℓ i) (m i) (pL i)).2]; exact mul_ne_zero (hℓ i) (hm i)
  have hdetR : ∀ i, (bsBlock (ℓ i) (m i) (pR i)).det ≠ 0 := fun i ↦ by
    rw [(bsBlock_mem_surface (ℓ i) (m i) (pR i)).2]; exact mul_ne_zero (hℓ i) (hm i)
  have hΩ : Omega6 (fun i ↦ bsBlock (ℓ i) (m i) (pL i)) :=
    ⟨hdetL,
     by simpa [bsBlock] using mul_ne_zero (hℓ 1) (hpos _ (hPL 1)).1,
     by simpa [bsBlock] using mul_ne_zero (hm 1) (hpos _ (hPL 1)).1,
     by simpa [bsBlock] using mul_ne_zero (hℓ 3) (hpos _ (hPL 3)).1,
     by simpa [bsBlock] using mul_ne_zero (hm 3) (hpos _ (hPL 3)).1,
     by simpa [bsBlock] using mul_ne_zero (hℓ 4) (hpos _ (hPL 4)).1,
     by simpa [bsBlock] using mul_ne_zero (hm 4) (hpos _ (hPL 4)).1⟩
  obtain ⟨g, hg⟩ := exists_act6_of_prod6_eq hΩ hdetR hp
  have haL : ∀ i, (bsBlock (ℓ i) (m i) (pL i)) 0 0 ≠ 0 := fun i ↦ by
    simpa [bsBlock] using mul_ne_zero (hℓ i) (hpos _ (hPL i)).1
  have hmem : ∀ i, BSSurface (ℓ i) (m i) (act6 g (fun j ↦ bsBlock (ℓ j) (m j) (pL j)) i) := by
    intro i
    rw [← congrFun hg i]
    exact bsBlock_mem_surface (ℓ i) (m i) (pR i)
  obtain ⟨ε₀, ε₃, ε₄, h0sq, h3sq, h4sq, rfl⟩ :=
    (act6_mem_bsSurface_iff hℓ hm (fun i ↦ bsBlock_mem_surface (ℓ i) (m i) (pL i)) haL g).mp hmem
  have hsign_eq_one : ∀ (u : Kˣ) (i : Fin 6), u ^ 2 = 1 →
      bsDiagSigns ε₀ ε₃ ε₄ i = (u : K) → u = 1 := by
    intro u i husq hu
    rcases eq_one_or_neg_one_of_sq_eq_one husq with rfl | rfl
    · rfl
    · exfalso
      have he := congrFun (congrFun ((congrFun hg i).trans
        (act6_bsSignGauge_bsBlock h0sq h3sq h4sq pL i)) 0) 0
      simp only [bsBlock, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, hu, Units.val_neg, Units.val_one] at he
      have hk : (pR i).k = -(pL i).k := mul_left_cancel₀ (hℓ i) (by linear_combination he)
      exact (hpos _ (hPL i)).2 (hk ▸ hPR i)
  have e0 : ε₀ = 1 := hsign_eq_one ε₀ 0 h0sq rfl
  have e3 : ε₃ = 1 := hsign_eq_one ε₃ 3 h3sq rfl
  have e4 : ε₄ = 1 := hsign_eq_one ε₄ 4 h4sq rfl
  have hg1 : bsSignGauge ε₀ ε₃ ε₄ = 1 := by
    subst e0; subst e3; subst e4
    apply Prod.ext <;> (funext r; fin_cases r <;> simp [bsSignGauge])
  rw [hg1, act6_one] at hg
  funext i
  exact bsBlock_injective (hℓ i) (hm i) (congrFun hg i).symm

/-- **Proposition `prop:bs-branch` over `ℂ` (`Re k > 0`).**
Exact specialization of `bs_tetrahedron_branch` to `X⁺ = {(x, y, k) ∈ X : Re k > 0}` over `ℂ`. -/
theorem bs_tetrahedron_branch_complex
    (ℓ m : Fin 6 → ℂ) (hℓ : ∀ i, ℓ i ≠ 0) (hm : ∀ i, m i ≠ 0)
    (R₀ R₁ R₂ R₃ : Triple (BSLabel ℂ) → Triple (BSLabel ℂ))
    (D₀ D₁ D₂ D₃ : Triple (BSLabel ℂ) → Prop)
    (h0 : ∀ q, D₀ q → BSLocalEq (ℓ 0) (m 0) (ℓ 1) (m 1) (ℓ 2) (m 2) q (R₀ q))
    (h1 : ∀ q, D₁ q → BSLocalEq (ℓ 0) (m 0) (ℓ 3) (m 3) (ℓ 4) (m 4) q (R₁ q))
    (h2 : ∀ q, D₂ q → BSLocalEq (ℓ 1) (m 1) (ℓ 3) (m 3) (ℓ 5) (m 5) q (R₂ q))
    (h3 : ∀ q, D₃ q → BSLocalEq (ℓ 2) (m 2) (ℓ 4) (m 4) (ℓ 5) (m 5) q (R₃ q))
    (hP0 : ∀ q, D₀ q → 0 < (R₀ q).1.k.re ∧ 0 < (R₀ q).2.1.k.re ∧ 0 < (R₀ q).2.2.k.re)
    (hP1 : ∀ q, D₁ q → 0 < (R₁ q).1.k.re ∧ 0 < (R₁ q).2.1.k.re ∧ 0 < (R₁ q).2.2.k.re)
    (hP2 : ∀ q, D₂ q → 0 < (R₂ q).1.k.re ∧ 0 < (R₂ q).2.1.k.re ∧ 0 < (R₂ q).2.2.k.re)
    (hP3 : ∀ q, D₃ q → 0 < (R₃ q).1.k.re ∧ 0 < (R₃ q).2.1.k.re ∧ 0 < (R₃ q).2.2.k.re)
    (x : State (BSLabel ℂ)) (hx : PathsDomain4 R₀ R₁ R₂ R₃ D₀ D₁ D₂ D₃ x) :
    leftPath4 R₀ R₁ R₂ R₃ x = rightPath4 R₀ R₁ R₂ R₃ x :=
  bs_tetrahedron_branch (fun k : ℂ ↦ 0 < k.re)
    (fun k hk ↦ ⟨by intro h0; rw [h0, Complex.zero_re] at hk; exact lt_irrefl 0 hk,
      by simp only [Complex.neg_re]; linarith⟩)
    ℓ m hℓ hm R₀ R₁ R₂ R₃ D₀ D₁ D₂ D₃ h0 h1 h2 h3 hP0 hP1 hP2 hP3 x hx

end BazhanovSergeev

end IntegrableSystems.Simplex.TetrahedronPaperUpgrades
