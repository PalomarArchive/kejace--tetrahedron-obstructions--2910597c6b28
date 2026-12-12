module

public import IntegrableSystems.Simplex.TGL2BirCurveClass.RealCube
public import IntegrableSystems.Simplex.TGL2BirCurveClass.BirationalForm
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Non-closed fields of characteristic zero: `ℝ` vs `ℚ` vs `ℂ`

This file establishes the contrast between `ℝ`, `ℚ`, and `ℂ` for birational polynomial curves
(Open Problem 3, Goal 2):

1. **Strictly monotone real curves (`[[1, 0], [t³ + t, 1]]` over `ℝ`).**
   * `cubeAddId_bijective`: `t ↦ t³ + t` is strictly increasing and surjective on `ℝ`, hence a
     bijection with an inverse `invCubeAddId : ℝ → ℝ`.
   * `realCubeAddId_local_iff`, `realCubeAddId_inverse_local_iff`: over `ℝ`, the polynomial curve
     `A(t) = [[1, 0], [t³ + t, 1]]` has a unique real output and a unique real input at **every**
     triple of `ℝ³`, and its local map satisfies the tetrahedron equation at **every** state
     (`realCubeAddId_isTetrahedronMap`).
   * `realCubeAddId_middle_not_rational`: the real local map is not rational in the middle input.
   * `complexCubeAddId_not_generically_unique`: over `ℂ`, the exact same polynomial family is
     **not** generically unique (since `deg (X³ + X) = 3 > 1`, by
     `TGL2BirCurveClass.natDegree_lowerLeft_le_one_of_generic`), and even at `(0, 0, 0)` it has
     three distinct complex outputs `(0, 0, 0)`, `(0, I, 0)`, `(0, -I, 0)` (`complexCubeAddId_three_outputs`).

2. **Failure of generic solvability over `ℚ` (`[[1, 0], [t³, 1]]` over `ℚ`).**
   * `ratCube_not_generically_solvable`: unlike over `ℝ` (where `[[1, 0], [t³, 1]]` has a unique
     output everywhere, `RealCube.lean`), over `ℚ` the polynomial family `[[1, 0], [t³, 1]]` does
     **not** even have a generic rational output: outside any proper hypersurface `D(x, y, z) = 0`
     there is a rational triple `(x, y, z)` for which `v³ = y³ + x³ z³` has no rational solution
     (take `y = m x z` with `m ≥ 1`, reducing to `(v / (x z))³ = m³ + 1`, which lies strictly
     between `m³` and `(m + 1)³` and has no rational cube root).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.OP3CharP

open Polynomial Matrix
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic (Generically evalBlock tripleOf)
open IntegrableSystems.Simplex.TGL2BirCurveGeneric.Classification (curveBlock eq_of_comp
  exists_polynomial_of_aeval aeval_eq_of_infinite)
open IntegrableSystems.Simplex.TGL2BirCurveClass (UniqueAt)

/-! ### Part 1: Strictly monotone polynomial curve `[[1, 0], [c(t), 1]]` -/

section LowerPolyCurve

variable {K : Type*} [Field K]

/-- The lower-triangular curve block `[[1, 0], [f t, 1]]` for an arbitrary function `f : K → K`. -/
def lowerFnBlock (f : K → K) (t : K) : Matrix (Fin 2) (Fin 2) K := !![1, 0; f t, 1]

theorem curveBlock_lowerFn (c : K[X]) : curveBlock (1 : K[X]) 0 c 1 = lowerFnBlock c.eval := by
  funext t
  ext i j
  fin_cases i <;> fin_cases j <;> simp [curveBlock, lowerFnBlock]

/-- The local equation of `[[1, 0], [f t, 1]]`. -/
theorem localEquation_lowerFn_iff (f : K → K) (x y z u v w : K) :
    LocalEquation (lowerFnBlock f) (x, y, z) (u, v, w) ↔
      f u = f x ∧ f v = f y + f x * f z ∧ f w = f z := by
  constructor
  · intro h
    have e1 := congrFun (congrFun h 1) 0
    have e2 := congrFun (congrFun h 2) 0
    have e3 := congrFun (congrFun h 2) 1
    simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ, lowerFnBlock] at e1 e2 e3
    exact ⟨by linear_combination e1, by linear_combination e2, by linear_combination e3⟩
  · rintro ⟨h1, h2, h3⟩
    unfold LocalEquation
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ, lowerFnBlock] <;>
      first | linear_combination h1 | linear_combination h2 | linear_combination h3

/-- The local map associated to a bijection `f` with inverse `finv`. -/
def lowerFnMap (f finv : K → K) (q : Triple K) : Triple K :=
  (q.1, finv (f q.2.1 + f q.1 * f q.2.2), q.2.2)

/-- The inverse local map associated to `f, finv`. -/
def lowerFnInvMap (f finv : K → K) (q : Triple K) : Triple K :=
  (q.1, finv (f q.2.1 - f q.1 * f q.2.2), q.2.2)

theorem lowerFn_local_iff {f finv : K → K} (hsec : ∀ s, f (finv s) = s)
    (hinj : Function.Injective f) (q q' : Triple K) :
    LocalEquation (lowerFnBlock f) q q' ↔ q' = lowerFnMap f finv q := by
  obtain ⟨x, y, z⟩ := q
  obtain ⟨u, v, w⟩ := q'
  rw [localEquation_lowerFn_iff]
  simp only [lowerFnMap, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨hinj h1, hinj (by rw [hsec]; exact h2), hinj h3⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, hsec _, rfl⟩

theorem lowerFn_inverse_local_iff {f finv : K → K} (hsec : ∀ s, f (finv s) = s)
    (hinj : Function.Injective f) (q q' : Triple K) :
    LocalEquation (lowerFnBlock f) q q' ↔ q = lowerFnInvMap f finv q' := by
  obtain ⟨x, y, z⟩ := q
  obtain ⟨u, v, w⟩ := q'
  rw [localEquation_lowerFn_iff]
  simp only [lowerFnInvMap, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hx : x = u := hinj h1.symm
    have hz : z = w := hinj h3.symm
    subst hx hz
    exact ⟨rfl, hinj (by rw [hsec]; linear_combination -h2), rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨rfl, ?_, rfl⟩
    rw [hsec]
    ring

theorem lowerFn_isTetrahedronMap {f finv : K → K} (hsec : ∀ s, f (finv s) = s)
    (hinj : Function.Injective f) : IsTetrahedronMap (lowerFnMap f finv) :=
  TGL2BirCurve.tetrahedron_of_lower_parameter_curve (X := K) (fun _ ↦ 1) (fun _ ↦ 0)
    (fun _ ↦ 1) f (fun _ ↦ by simp) (Or.inl fun _ ↦ one_ne_zero) (lowerFnMap f finv)
    (lowerFn_local_iff hsec hinj)

end LowerPolyCurve

/-! ### Part 2: `c(t) = t³ + t` over `ℝ` vs `ℂ` -/

section RealCubeAddId

/-- `f(t) = t³ + t` on `ℝ`. -/
def cubeAddId (t : ℝ) : ℝ := t ^ 3 + t

theorem cubeAddId_strictMono : StrictMono cubeAddId := by
  intro a b hab
  have hcube : a ^ 3 < b ^ 3 := (Odd.strictMono_pow (by decide : Odd 3)) hab
  unfold cubeAddId
  linarith

theorem cubeAddId_injective : Function.Injective cubeAddId :=
  cubeAddId_strictMono.injective

theorem cubeAddId_surjective : Function.Surjective cubeAddId := by
  intro y
  have hcont : Continuous cubeAddId := by
    unfold cubeAddId
    fun_prop
  -- Explicit bounds `a ≤ b` with `cubeAddId a ≤ y ≤ cubeAddId b`!
  set M : ℝ := |y| + 1
  have hM0 : 0 ≤ M := by positivity
  have hle : cubeAddId (-M) ≤ y := by
    have h1 : (-M) ^ 3 ≤ 0 := by
      have : 0 ≤ M ^ 3 := pow_nonneg hM0 3
      rw [neg_pow]; norm_num; linarith
    have h2 : -M ≤ y := by linarith [neg_abs_le y]
    unfold cubeAddId
    linarith
  have hge : y ≤ cubeAddId M := by
    have h1 : 0 ≤ M ^ 3 := pow_nonneg hM0 3
    have h2 : y ≤ M := by linarith [le_abs_self y]
    unfold cubeAddId
    linarith
  have hab : -M ≤ M := by linarith
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨hle, hge⟩
  exact ⟨x, hx⟩

/-- The real inverse of `t ↦ t³ + t`. -/
noncomputable def invCubeAddId (s : ℝ) : ℝ :=
  Classical.choose (cubeAddId_surjective s)

theorem cubeAddId_invCubeAddId (s : ℝ) : cubeAddId (invCubeAddId s) = s :=
  Classical.choose_spec (cubeAddId_surjective s)

/-- The real local map of `[[1, 0], [t³ + t, 1]]`. -/
noncomputable def realCubeAddIdMap : Triple ℝ → Triple ℝ :=
  lowerFnMap cubeAddId invCubeAddId

/-- The real inverse local map of `[[1, 0], [t³ + t, 1]]`. -/
noncomputable def realCubeAddIdInvMap : Triple ℝ → Triple ℝ :=
  lowerFnInvMap cubeAddId invCubeAddId

theorem curveBlock_cubeAddId :
    curveBlock (1 : ℝ[X]) 0 (X ^ 3 + X) 1 = lowerFnBlock cubeAddId := by
  rw [curveBlock_lowerFn]
  funext t
  simp [lowerFnBlock, cubeAddId]

/-- **Every real input has a unique real output for `[[1, 0], [t³ + t, 1]]`.** -/
theorem realCubeAddId_local_iff (q q' : Triple ℝ) :
    LocalEquation (curveBlock (1 : ℝ[X]) 0 (X ^ 3 + X) 1) q q' ↔ q' = realCubeAddIdMap q := by
  rw [curveBlock_cubeAddId]
  exact lowerFn_local_iff cubeAddId_invCubeAddId cubeAddId_injective q q'

/-- **Every real output has a unique real input for `[[1, 0], [t³ + t, 1]]`.** -/
theorem realCubeAddId_inverse_local_iff (q q' : Triple ℝ) :
    LocalEquation (curveBlock (1 : ℝ[X]) 0 (X ^ 3 + X) 1) q q' ↔ q = realCubeAddIdInvMap q' := by
  rw [curveBlock_cubeAddId]
  exact lowerFn_inverse_local_iff cubeAddId_invCubeAddId cubeAddId_injective q q'

/-- **`[[1, 0], [t³ + t, 1]]` satisfies the tetrahedron equation at every real state.** -/
theorem realCubeAddId_isTetrahedronMap : IsTetrahedronMap realCubeAddIdMap :=
  lowerFn_isTetrahedronMap cubeAddId_invCubeAddId cubeAddId_injective

/-- **The real local map of `[[1, 0], [t³ + t, 1]]` is not rational in the middle input.** -/
theorem realCubeAddId_middle_not_rational (x z : ℝ) (hx : x ≠ 0) (hz : z ≠ 0) :
    ¬ ∃ N D : ℝ[X], D ≠ 0 ∧
      {y | D.eval y ≠ 0 ∧ (realCubeAddIdMap (x, y, z)).2.1 * D.eval y = N.eval y}.Infinite := by
  rintro ⟨N, D, hD, hS⟩
  set β : ℝ := cubeAddId x * cubeAddId z
  have hcx : cubeAddId x ≠ 0 := fun h0 ↦ hx (cubeAddId_injective (h0.trans (by simp [cubeAddId])))
  have hcz : cubeAddId z ≠ 0 := fun h0 ↦ hz (cubeAddId_injective (h0.trans (by simp [cubeAddId])))
  have hβ : β ≠ 0 := mul_ne_zero hcx hcz
  set c : ℝ[X] := X ^ 3 + X
  have hcdeg : c.natDegree = 3 := by
    have hlt : (X : ℝ[X]).natDegree < (X ^ 3 : ℝ[X]).natDegree := by simp
    rw [natDegree_add_eq_left_of_natDegree_lt hlt]
    simp
  have hV := aeval_eq_of_infinite (c := c) (N := N) (D := D)
    (P := Polynomial.C 1 * c + Polynomial.C β) hD (hS.mono fun y hy ↦ by
      obtain ⟨hy0, hv⟩ := hy
      refine ⟨hy0, ?_⟩
      rw [← hv, mul_div_cancel_right₀ _ hy0]
      simp only [realCubeAddIdMap, lowerFnMap, c, eval_add, eval_pow, eval_X, eval_mul, eval_C,
        one_mul]
      have hsec := cubeAddId_invCubeAddId (cubeAddId y + cubeAddId x * cubeAddId z)
      simpa [cubeAddId, β] using hsec)
  obtain ⟨W, -, hW⟩ := exists_polynomial_of_aeval (by omega) hV
  have key := eq_of_comp (by omega) one_ne_zero hW
  rw [sub_self, mul_zero] at key
  exact hβ key

/-- **Over `ℂ`, `[[1, 0], [t³ + t, 1]]` is NOT generically unique** (contrast with `ℝ`!). -/
theorem complexCubeAddId_not_generically_unique (R : Triple ℂ → Triple ℂ) :
    ¬ Generically fun q : Fin 3 → ℂ ↦
      UniqueAt (curveBlock (1 : ℂ[X]) 0 (X ^ 3 + X) 1) R (q 0, q 1, q 2) := by
  intro h
  have hdeg := TGL2BirCurveClass.natDegree_lowerLeft_le_one_of_generic (1 : ℂ[X]) 0 (X ^ 3 + X) 1
    (by simp) R h
  have h3 : (X ^ 3 + X : ℂ[X]).natDegree = 3 := by
    have hlt : (X : ℂ[X]).natDegree < (X ^ 3 : ℂ[X]).natDegree := by simp
    rw [natDegree_add_eq_left_of_natDegree_lt hlt]
    simp
  omega

/-- Over `ℂ`, `(0, 0, 0)` has three distinct outputs `(0, 0, 0)`, `(0, I, 0)`, `(0, -I, 0)`. -/
theorem complexCubeAddId_three_outputs :
    LocalEquation (curveBlock (1 : ℂ[X]) 0 (X ^ 3 + X) 1) (0, 0, 0) (0, 0, 0) ∧
    LocalEquation (curveBlock (1 : ℂ[X]) 0 (X ^ 3 + X) 1) (0, 0, 0) (0, Complex.I, 0) ∧
    LocalEquation (curveBlock (1 : ℂ[X]) 0 (X ^ 3 + X) 1) (0, 0, 0) (0, -Complex.I, 0) := by
  rw [curveBlock_lowerFn, localEquation_lowerFn_iff, localEquation_lowerFn_iff,
    localEquation_lowerFn_iff]
  refine ⟨by simp, ?_, ?_⟩
  · simp [pow_succ, Complex.I_mul_I]
  · simp [pow_succ, Complex.I_mul_I]

end RealCubeAddId

/-! ### Part 3: Over `ℚ`, `[[1, 0], [t³, 1]]` fails generic solvability -/

section RatCube

/-- No rational number has cube `m³ + 1` for `m ≥ 1`. -/
theorem rat_cube_ne_succ_cube {m : ℕ} (hm : 1 ≤ m) (r : ℚ) : r ^ 3 ≠ (m : ℚ) ^ 3 + 1 := by
  intro h
  have hden : r.den = 1 := by
    have hnum : (r.num : ℚ) = r * (r.den : ℚ) := by
      rw [← Rat.mul_den_eq_num]
    have hq : (r.num : ℚ) ^ 3 = ((m : ℚ) ^ 3 + 1) * (r.den : ℚ) ^ 3 := by
      rw [hnum, mul_pow, h]
    have hz : r.num ^ 3 = ((m : ℤ) ^ 3 + 1) * (r.den : ℤ) ^ 3 := by
      exact_mod_cast hq
    have hdvd : (r.den : ℤ) ^ 3 ∣ r.num ^ 3 := ⟨(m : ℤ) ^ 3 + 1, by linarith⟩
    have hdvd_nat : r.den ^ 3 ∣ r.num.natAbs ^ 3 := by
      have h1 : ((r.den ^ 3 : ℕ) : ℤ) ∣ ((r.num.natAbs ^ 3 : ℕ) : ℤ) := by
        simpa [Int.natAbs_pow, ← Int.natCast_dvd] using Int.dvd_natAbs.mpr hdvd
      exact_mod_cast h1
    have hcop : Nat.Coprime (r.num.natAbs ^ 3) (r.den ^ 3) := (r.reduced.pow 3 3)
    have h1 : r.den ^ 3 = 1 := Nat.eq_one_of_dvd_coprimes hcop hdvd_nat dvd_rfl
    have hpos : 0 < r.den := r.den_pos
    by_contra hne
    have h2 : 2 ≤ r.den := by omega
    have h8 : 8 ≤ r.den ^ 3 := by
      calc (8 : ℕ) = 2 ^ 3 := by norm_num
        _ ≤ r.den ^ 3 := Nat.pow_le_pow_left h2 3
    omega
  have hr : r = (r.num : ℚ) := by
    rw [← Rat.num_div_den r, hden]
    simp
  rw [hr] at h
  have hz : r.num ^ 3 = (m : ℤ) ^ 3 + 1 := by exact_mod_cast h
  have hlo : (m : ℤ) < r.num := by
    by_contra hle
    push Not at hle
    have hnn : (0 : ℤ) ≤ ((m : ℤ) - r.num) * ((2 * r.num + m) ^ 2 + 3 * (m : ℤ) ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hle) (by positivity)
    have hid : ((m : ℤ) - r.num) * ((2 * r.num + m) ^ 2 + 3 * (m : ℤ) ^ 2) =
        4 * ((m : ℤ) ^ 3 - r.num ^ 3) := by ring
    linarith
  have hhi : r.num < (m : ℤ) + 1 := by
    by_contra hge
    push Not at hge
    have hnn : (0 : ℤ) ≤ (r.num - ((m : ℤ) + 1)) *
        ((2 * r.num + ((m : ℤ) + 1)) ^ 2 + 3 * ((m : ℤ) + 1) ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hge) (by positivity)
    have hid : (r.num - ((m : ℤ) + 1)) *
        ((2 * r.num + ((m : ℤ) + 1)) ^ 2 + 3 * ((m : ℤ) + 1) ^ 2) =
        4 * (r.num ^ 3 - ((m : ℤ) + 1) ^ 3) := by ring
    have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have hcube : (m : ℤ) ^ 3 + 1 < ((m : ℤ) + 1) ^ 3 := by nlinarith
    linarith
  omega

/-- **Over `ℚ`, `[[1, 0], [t³, 1]]` does NOT have a generic rational output** (contrast with `ℝ`,
where it has a unique output everywhere, `RealCube.lean`). -/
theorem ratCube_not_generically_solvable :
    ¬ Generically fun q : Fin 3 → ℚ ↦
      ∃ q' : Triple ℚ, LocalEquation (curveBlock (1 : ℚ[X]) 0 (X ^ 3) 1) (q 0, q 1, q 2) q' := by
  intro h
  obtain ⟨pt, hfin, hx0, hz0⟩ :=
    ((TGL2BirCurveClass.generically_slice_mid
        (Pr := fun q : Triple ℚ ↦
          ∃ q' : Triple ℚ, LocalEquation (curveBlock (1 : ℚ[X]) 0 (X ^ 3) 1) q q') h).and
      ((TGL2BirCurveClass.generically_eval_ne_zero (X_ne_zero : (X : ℚ[X]) ≠ 0) 0).and
        (TGL2BirCurveClass.generically_eval_ne_zero (X_ne_zero : (X : ℚ[X]) ≠ 0) 1))).exists_point
  simp only [eval_X] at hx0 hz0
  set a : ℚ := pt 0 * pt 1
  have ha : a ≠ 0 := mul_ne_zero hx0 hz0
  -- The set `{m : ℕ | 1 ≤ m}` maps injectively into `ℚ` via `m ↦ m * a`, so some `m ≥ 1` avoids `hfin`!
  have hinf : (Set.range fun m : ℕ ↦ ((m + 1 : ℕ) : ℚ) * a).Infinite := by
    refine Set.infinite_range_of_injective fun m₁ m₂ hm ↦ ?_
    have h1 := mul_right_cancel₀ ha hm
    exact Nat.succ.inj (by exact_mod_cast h1)
  obtain ⟨_, ⟨m, rfl⟩, hmem⟩ := (hinf.sdiff hfin).nonempty
  have hsol : ∃ q', LocalEquation (curveBlock (1 : ℚ[X]) 0 (X ^ 3) 1)
      (pt 0, ((m + 1 : ℕ) : ℚ) * a, pt 1) q' := not_not.mp hmem
  obtain ⟨⟨u, v, w⟩, hloc⟩ := hsol
  rw [TGL2BirCurveClass.curveBlock_cube, TGL2BirCurveClass.localEquation_cube_iff] at hloc
  have hv3 : (v / a) ^ 3 = ((m + 1 : ℕ) : ℚ) ^ 3 + 1 := by
    rw [div_pow, hloc.2.1]
    have ha3 : a ^ 3 = pt 0 ^ 3 * pt 1 ^ 3 := by simp [a, mul_pow]
    rw [mul_pow, ← ha3]
    field_simp [pow_ne_zero 3 ha]
  exact rat_cube_ne_succ_cube (Nat.succ_pos m) (v / a) hv3

end RatCube

end IntegrableSystems.Simplex.OP3CharP
