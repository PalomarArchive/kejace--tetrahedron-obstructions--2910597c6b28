module

public import IntegrableSystems.Simplex.TGL2BirCurve.Curves
public import IntegrableSystems.Simplex.TGL2BirCurveGeneric.ClassificationLocal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The real family `[[1, 0], [t³, 1]]` is a tetrahedron family

Over `ℝ` the family `A(t) = [[1, 0], [t³, 1]]` has lower-left entry `c = t³`, which is not a
coordinate of the curve in the algebraic sense (`deg c = 3`). Its local equation reads

    u³ = x³,   v³ = y³ + x³ z³,   w³ = z³                        (`localEquation_cube_iff`)

so for every input there is exactly one real output
`cubeMap ∛ (x, y, z) = (x, ∛(y³ + x³ z³), z)`, and for every output exactly one real input
(`cube_local_iff`, `cube_inverse_local_iff`). This file shows:

* `cube_isTetrahedronMap`: over every field on which `t ↦ t³` is injective and has a section
  `∛`, the local map satisfies the tetrahedron equation at every state. The proof is
  `TGL2BirCurve.tetrahedron_of_lower_parameter_curve` with the parameter `c(t) = t³`: the
  recovery theorems only need the block to be a function of `c` on the carrier, and `t ↦ t³`
  is injective on `ℝ`.
* `cubeMap_conj`: the cube map `t ↦ t³` conjugates the local map to `(X, Y, Z) ↦ (X, Y + X Z, Z)`,
  the local map of the coordinate family `[[1, 0], [s, 1]]`.
* `realCube_*`: the instances over `ℝ`, with the real cube root `realCbrt`.
* `realCube_middle_not_rational`: for `x z ≠ 0` the middle output `∛(y³ + x³ z³)` agrees with
  no rational function of `y` on an infinite set of `y`.

What the example shows. It is not a counterexample to T-GL2-BIR: it satisfies the hypotheses
of `TGL2Birational.BirationalClaim ℝ 1` in the strong pointwise form (exactly one output for
every input, exactly one input for every output) and also its conclusion, everywhere. It shows
that over a field that is not algebraically closed generic uniqueness does not make the local
map rational, and that the degree bound `deg c ≤ 1` of `Degree.lean` fails over `ℝ`; the bound,
and the classification built on it, needs an algebraically closed field. The tetrahedron
property itself survives because star recovery uses injectivity of `c` on the carrier, not its
degree.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2BirCurveClass

open Polynomial
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2BirCurveGeneric.Classification

section Field

variable {K : Type*} [Field K]

/-- The block `[[1, 0], [t³, 1]]`. -/
def cubeBlock (t : K) : Matrix (Fin 2) (Fin 2) K := !![1, 0; t ^ 3, 1]

theorem curveBlock_cube : curveBlock (1 : K[X]) 0 (X ^ 3) 1 = cubeBlock := by
  funext t
  ext i j
  fin_cases i <;> fin_cases j <;> simp [curveBlock, cubeBlock]

/-- **The local equation of `[[1, 0], [t³, 1]]`.** -/
theorem localEquation_cube_iff (x y z u v w : K) :
    LocalEquation cubeBlock (x, y, z) (u, v, w) ↔
      u ^ 3 = x ^ 3 ∧ v ^ 3 = y ^ 3 + x ^ 3 * z ^ 3 ∧ w ^ 3 = z ^ 3 := by
  constructor
  · intro h
    have e1 := congrFun (congrFun h 1) 0
    have e2 := congrFun (congrFun h 2) 0
    have e3 := congrFun (congrFun h 2) 1
    simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ, cubeBlock] at e1 e2 e3
    exact ⟨by linear_combination e1, by linear_combination e2, by linear_combination e3⟩
  · rintro ⟨h1, h2, h3⟩
    unfold LocalEquation
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ, cubeBlock] <;>
      first
        | linear_combination h1
        | linear_combination h2
        | linear_combination h3

variable (cbrt : K → K)

/-- The local map `(x, y, z) ↦ (x, ∛(y³ + x³ z³), z)`. -/
def cubeMap (q : Triple K) : Triple K := (q.1, cbrt (q.2.1 ^ 3 + q.1 ^ 3 * q.2.2 ^ 3), q.2.2)

/-- The inverse local map `(u, v, w) ↦ (u, ∛(v³ - u³ w³), w)`. -/
def cubeInvMap (q : Triple K) : Triple K := (q.1, cbrt (q.2.1 ^ 3 - q.1 ^ 3 * q.2.2 ^ 3), q.2.2)

variable {cbrt} (hcb : ∀ s, cbrt s ^ 3 = s) (hinj : Function.Injective fun t : K ↦ t ^ 3)
include hcb hinj

/-- Exactly one output for every input. -/
theorem cube_local_iff (q q' : Triple K) : LocalEquation cubeBlock q q' ↔ q' = cubeMap cbrt q := by
  obtain ⟨x, y, z⟩ := q
  obtain ⟨u, v, w⟩ := q'
  rw [localEquation_cube_iff]
  simp only [cubeMap, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨hinj h1, hinj (by simp only [hcb]; exact h2), hinj h3⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, hcb _, rfl⟩

/-- Exactly one input for every output. -/
theorem cube_inverse_local_iff (q q' : Triple K) :
    LocalEquation cubeBlock q q' ↔ q = cubeInvMap cbrt q' := by
  obtain ⟨x, y, z⟩ := q
  obtain ⟨u, v, w⟩ := q'
  rw [localEquation_cube_iff]
  simp only [cubeInvMap, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hx : x = u := hinj h1.symm
    have hz : z = w := hinj h3.symm
    subst hx hz
    exact ⟨rfl, hinj (by simp only [hcb]; linear_combination -h2), rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨rfl, ?_, rfl⟩
    rw [hcb]
    ring

/-- **The cube family is a tetrahedron family**, at every state, over every field on which the
cube map is injective with a section. -/
theorem cube_isTetrahedronMap : IsTetrahedronMap (cubeMap cbrt) := by
  refine TGL2BirCurve.tetrahedron_of_lower_parameter_curve (X := K) (fun _ ↦ 1) (fun _ ↦ 0)
    (fun _ ↦ 1) (fun t ↦ t ^ 3) (fun _ ↦ by simp) (Or.inl fun _ ↦ one_ne_zero) (cubeMap cbrt)
    fun q q' ↦ ?_
  exact cube_local_iff hcb hinj q q'

omit hinj in
/-- The cube map conjugates the local map to the local map `(X, Y, Z) ↦ (X, Y + X Z, Z)` of the
coordinate family `[[1, 0], [s, 1]]`. -/
theorem cubeMap_conj (q : Triple K) :
    ((cubeMap cbrt q).1 ^ 3, (cubeMap cbrt q).2.1 ^ 3, (cubeMap cbrt q).2.2 ^ 3) =
      (q.1 ^ 3, q.2.1 ^ 3 + q.1 ^ 3 * q.2.2 ^ 3, q.2.2 ^ 3) := by
  simp [cubeMap, hcb]

end Field

section Real

/-- The real cube root. -/
noncomputable def realCbrt (s : ℝ) : ℝ :=
  if 0 ≤ s then s ^ (((3 : ℕ) : ℝ)⁻¹) else -((-s) ^ (((3 : ℕ) : ℝ)⁻¹))

theorem realCbrt_pow (s : ℝ) : realCbrt s ^ 3 = s := by
  unfold realCbrt
  split_ifs with hs
  · exact Real.rpow_inv_natCast_pow hs (by norm_num)
  · have h := Real.rpow_inv_natCast_pow (x := -s) (n := 3) (by linarith) (by norm_num)
    rw [neg_pow, h]
    ring

theorem cube_injective_real : Function.Injective fun t : ℝ ↦ t ^ 3 :=
  (Odd.strictMono_pow (by decide : Odd 3)).injective

/-- The real local map `(x, y, z) ↦ (x, ∛(y³ + x³ z³), z)`. -/
noncomputable def realCubeMap : Triple ℝ → Triple ℝ := cubeMap realCbrt

/-- Exactly one real output for every real input of the family `[[1, 0], [t³, 1]]`. -/
theorem realCube_local_iff (q q' : Triple ℝ) :
    LocalEquation (curveBlock (1 : ℝ[X]) 0 (X ^ 3) 1) q q' ↔ q' = realCubeMap q := by
  rw [curveBlock_cube]
  exact cube_local_iff realCbrt_pow cube_injective_real q q'

/-- Exactly one real input for every real output. -/
theorem realCube_inverse_local_iff (q q' : Triple ℝ) :
    LocalEquation (curveBlock (1 : ℝ[X]) 0 (X ^ 3) 1) q q' ↔ q = cubeInvMap realCbrt q' := by
  rw [curveBlock_cube]
  exact cube_inverse_local_iff realCbrt_pow cube_injective_real q q'

/-- **The real family `[[1, 0], [t³, 1]]` satisfies the tetrahedron equation at every state.** -/
theorem realCube_isTetrahedronMap : IsTetrahedronMap realCubeMap :=
  cube_isTetrahedronMap realCbrt_pow cube_injective_real

/-- **The real local map is not rational in the middle input.** For `x z ≠ 0` there are no
polynomials `N, D` with `D ≠ 0` such that `∛(y³ + x³ z³) D(y) = N(y)` for infinitely many `y`. -/
theorem realCube_middle_not_rational (x z : ℝ) (hxz : x * z ≠ 0) :
    ¬ ∃ N D : ℝ[X], D ≠ 0 ∧
      {y | D.eval y ≠ 0 ∧ (realCubeMap (x, y, z)).2.1 * D.eval y = N.eval y}.Infinite := by
  rintro ⟨N, D, hD, hS⟩
  set β : ℝ := x ^ 3 * z ^ 3
  have hβ : β ≠ 0 := by
    have : (x * z) ^ 3 ≠ 0 := pow_ne_zero 3 hxz
    simpa [β, mul_pow] using this
  have hV := aeval_eq_of_infinite (c := X ^ 3) (N := N) (D := D)
    (P := Polynomial.C 1 * X ^ 3 + Polynomial.C β) hD (hS.mono fun y hy ↦ by
      obtain ⟨hy0, hv⟩ := hy
      refine ⟨hy0, ?_⟩
      rw [← hv, mul_div_cancel_right₀ _ hy0]
      simp [realCubeMap, cubeMap, realCbrt_pow, β])
  obtain ⟨W, -, hW⟩ := exists_polynomial_of_aeval (by simp) hV
  have key := eq_of_comp (by simp) one_ne_zero hW
  rw [sub_self, mul_zero] at key
  exact hβ key

end Real

end IntegrableSystems.Simplex.TGL2BirCurveClass
