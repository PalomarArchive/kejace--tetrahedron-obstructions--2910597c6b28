module

public import IntegrableSystems.Simplex.SGaugeN4.ShapeAStructure
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Arbitrary-degree polynomial no-go theorems in `ShapeA` at `N = 4`

`SGaugeN4/ShapeAStructure.lean` ruled out `d`-independent and affine-linear `e(c, d)` in the
`CoupledOneSided` ansatz `[[1, 0, 0], [c, d, 0], [0, 0, e(c, d)]]`, and exhibited a single
2-output witness for `[[1, b, 0], [c, d, 0], [0, 0, d - b c + 1]]`.

This file closes **both** classes for **EVERY polynomial `e` of ARBITRARY DEGREE** over any
algebraically closed field `K` of characteristic zero:

1. **Wronskian multiple-roots theorem (`exists_two_roots_sub_smul`):**
   for any coprime univariate polynomials `U, V ∈ K[X]` with `max U.natDegree V.natDegree ≥ 2`
   over an algebraically closed field of characteristic zero, for all but finitely many `λ ∈ K`,
   `U - C λ * V` has **at least two distinct roots `r₁ ≠ r₂`** avoiding any given finite set `S`
   (and automatically satisfying `V.eval rᵢ ≠ 0`).
2. **Arbitrary-degree `CoupledOneSided` no-go (`a1LowerTri_poly_not_birational`):**
   for **EVERY** polynomial `e : MvPolynomial (Fin 2) K` of arbitrary degree over an algebraically
   closed field `K` of characteristic zero, the family
   `A(c, d) = [[1, 0, 0], [c, d, 0], [0, 0, e(c, d)]]` is **never** two-sided birational.
   - If `e` is independent of `d`, `ShapeAStructure.a1LowerTri_indep_d_not_surjective` /
     `a1LowerTri_const_e_scaling` refutes birationality.
   - If `e` depends on `d` (`e.degreeOf 1 ≥ 1`), clearing denominators in the 1-variable
     output equation `e(P/r, Q/r) · e(A/e(v_c, r), B/e(v_c, r)) = e(z) · e(t)` gives a rational
     function `U(r) / V(r)` of degree `≥ 2` (by pole counting at `0` and at a nonzero root of
     `e(v_c, ·)`), and varying along the 1-parameter homothety curve
     `(y, z_d, t_d) ↦ (y / s, s z_d, t_d · e(y) / e(y / s))` varies `λ = e(z) e(t)` non-constantly
     while holding `(P, Q, A, B, v_c)` fixed, producing a generic point with two distinct outputs.
3. **Arbitrary-degree full-`a = 1` no-go (`a1Full_e_eq_det_poly`,
   `a1Full_poly_not_generically_unique`):**
   for **EVERY** polynomial `e : MvPolynomial (Fin 3) K` of arbitrary degree over an algebraically
   closed field `K` of characteristic zero, the family
   `A(b, c, d) = [[1, b, 0], [c, d, 0], [0, 0, e(b, c, d)]]` does **not** have generically unique
   outputs (and hence is never two-sided birational):
   - Generic output existence forces `e(u) = e(x)` on `B = [[1, b], [c, d]]`, which forces
     `e(b, c, d) = f(d - b c)` for a univariate polynomial `f : Polynomial K` (`a1Full_e_eq_det_poly`).
   - Constant `f` fails uniqueness by the 1-parameter local scaling of `(v, w)`;
   - Non-constant `f` fails uniqueness via `exists_two_roots_sub_smul` applied to the reduced
     determinant equation `f(det(y) det(z) / λ) · f(f(det(y)) det(t) / f(λ)) = f(det(z)) f(det(t))`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.OP6HigherN.ShapeAArbitraryDeg

open Matrix MvPolynomial
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge (LocalEquation)
open IntegrableSystems.Simplex.GroupTetrahedronMaps (emb12 emb13 emb23)
open IntegrableSystems.Simplex.GaugeFourSimplex (LocalEquation4 evalBlock3 quadOf)
open IntegrableSystems.Simplex.TGL2Algebraic (Generically)
open IntegrableSystems.Simplex.SGaugeN4.Obstruction (IsShapeA topLeft eq_zero_of_generically_eval_eq_zero)
open IntegrableSystems.Simplex.SGaugeN4.ShapeAStructure (shapeA_localEquation4_iff
  a1LowerTriBlock a1LowerTri_localEquation4_iff a1LowerTri_const_e_scaling
  a1LowerTri_indep_d_not_surjective a1Full2 a1Full_det_conserved)

/-! ### Part 1: Wronskian multiple-roots theorem in `Polynomial K` -/

section Wronskian

variable {K : Type*} [Field K]

/-- If `U, V ∈ K[X]` are coprime over a field of characteristic zero and
`max U.natDegree V.natDegree ≥ 2`, their Wronskian `U' V - U V'` is nonzero. -/
theorem wronskian_ne_zero [CharZero K] {U V : Polynomial K} (hcop : IsCoprime U V)
    (hdeg : 2 ≤ max U.natDegree V.natDegree) :
    Polynomial.derivative U * V - U * Polynomial.derivative V ≠ 0 := by
  intro hW
  have hUV : Polynomial.derivative U * V = U * Polynomial.derivative V := sub_eq_zero.mp hW
  have hV_ne : V ≠ 0 := by
    intro hV0
    subst hV0
    have hunit : IsUnit U := isCoprime_zero_right.mp hcop
    have hU0 : U.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    simp [hU0] at hdeg
  have hdvd : V ∣ Polynomial.derivative V := by
    have h1 : V ∣ U * Polynomial.derivative V := ⟨Polynomial.derivative U, by rw [← hUV, mul_comm]⟩
    exact hcop.symm.dvd_of_dvd_mul_left h1
  have hV'0 : Polynomial.derivative V = 0 := by
    by_contra hne
    have hle : V.natDegree ≤ (Polynomial.derivative V).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hne
    have hlt : (Polynomial.derivative V).natDegree < V.natDegree := by
      have hpos : V.natDegree ≠ 0 := by
        intro h0
        have := Polynomial.eq_C_of_natDegree_eq_zero h0
        rw [this, Polynomial.derivative_C] at hne
        exact hne rfl
      exact Nat.lt_of_le_of_lt (Polynomial.natDegree_derivative_le V) (Nat.pred_lt hpos)
    omega
  have hVdeg : V.natDegree = 0 := Polynomial.derivative_eq_zero.mp hV'0
  rw [hV'0, mul_zero] at hUV
  have hU'0 : Polynomial.derivative U = 0 := (mul_eq_zero.mp hUV).resolve_right hV_ne
  have hUdeg : U.natDegree = 0 := Polynomial.derivative_eq_zero.mp hU'0
  omega

/-- **Wronskian multiple-roots theorem:** for any coprime `U, V ∈ K[X]` with
`max U.natDegree V.natDegree ≥ 2` over an algebraically closed field of characteristic zero,
for all but finitely many `lam : K`, `U - C lam * V` has at least two distinct roots avoiding
any given finite set `S` (and automatically satisfying `V.eval r ≠ 0`). -/
theorem exists_two_roots_sub_smul [IsAlgClosed K] [CharZero K] {U V : Polynomial K}
    (hcop : IsCoprime U V) (hdeg : 2 ≤ max U.natDegree V.natDegree) (S : Finset K) :
    ∃ Bad : Finset K, ∀ lam : K, lam ∉ Bad →
      ∃ r₁ r₂ : K, r₁ ≠ r₂ ∧ r₁ ∉ S ∧ r₂ ∉ S ∧
        (U - Polynomial.C lam * V).eval r₁ = 0 ∧
        (U - Polynomial.C lam * V).eval r₂ = 0 ∧
        V.eval r₁ ≠ 0 ∧ V.eval r₂ ≠ 0 := by
  classical
  let W : Polynomial K := Polynomial.derivative U * V - U * Polynomial.derivative V
  have hW : W ≠ 0 := wronskian_ne_zero hcop hdeg
  let ratio : K → K := fun r ↦ U.eval r / V.eval r
  let Bad : Finset K :=
    ({0, U.leadingCoeff / V.leadingCoeff} : Finset K) ∪ S.image ratio ∪ W.roots.toFinset.image ratio
  refine ⟨Bad, fun lam hlam ↦ ?_⟩
  have hlam0 : lam ≠ 0 := fun h ↦ hlam (by simp [Bad, h])
  have hlam_lc : lam ≠ U.leadingCoeff / V.leadingCoeff := fun h ↦ hlam (by simp [Bad, h])
  have hV_ne : V ≠ 0 := by
    intro h0; subst h0
    have hu : U.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit (isCoprime_zero_right.mp hcop)
    simp [hu] at hdeg
  let P : Polynomial K := U - Polynomial.C lam * V
  have hP_deg : 2 ≤ P.natDegree := by
    by_cases hlt : U.natDegree < V.natDegree
    · have h1 : (Polynomial.C lam * V).natDegree = V.natDegree :=
        Polynomial.natDegree_C_mul hlam0
      have h2 : U.natDegree < (Polynomial.C lam * V).natDegree := by rwa [h1]
      have h3 : P.natDegree = V.natDegree := by
        rw [show P = -(Polynomial.C lam * V - U) by ring, Polynomial.natDegree_neg,
          Polynomial.natDegree_sub_eq_left_of_natDegree_lt h2, h1]
      omega
    · by_cases hgt : V.natDegree < U.natDegree
      · have h1 : (Polynomial.C lam * V).natDegree = V.natDegree :=
          Polynomial.natDegree_C_mul hlam0
        have h2 : (Polynomial.C lam * V).natDegree < U.natDegree := by rwa [h1]
        have h3 : P.natDegree = U.natDegree :=
          Polynomial.natDegree_sub_eq_left_of_natDegree_lt h2
        omega
      · have heq : U.natDegree = V.natDegree := by omega
        have hc : P.coeff U.natDegree ≠ 0 := by
          simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_natDegree,
            heq]
          intro h0
          apply hlam_lc
          have hVl : V.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hV_ne
          have hUl : U.coeff V.natDegree = U.leadingCoeff := by rw [← heq]; rfl
          rw [hUl] at h0
          exact eq_div_of_mul_eq hVl (by linear_combination -h0)
        have hle : U.natDegree ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero hc
        omega
  have hP_ne : P ≠ 0 := fun h0 ↦ by simp [h0] at hP_deg
  have hP_deg_ne0 : P.degree ≠ 0 := by
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  -- Helper: any root of P has V.eval r ≠ 0 and r ∉ S
  have hroot_good : ∀ r : K, P.eval r = 0 → V.eval r ≠ 0 ∧ r ∉ S := by
    intro r hr
    have hUr : U.eval r = lam * V.eval r := by
      simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hr
      exact sub_eq_zero.mp hr
    have hVr : V.eval r ≠ 0 := by
      intro hV0
      have hU0 : U.eval r = 0 := by rw [hUr, hV0, mul_zero]
      obtain ⟨a, b, hab⟩ := hcop
      have := congrArg (Polynomial.eval r) hab
      simp [hU0, hV0] at this
    refine ⟨hVr, fun hrS ↦ hlam ?_⟩
    have hlam_eq : lam = ratio r := by
      simp only [ratio]; exact eq_div_of_mul_eq hVr hUr.symm
    rw [hlam_eq]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem ratio hrS))
  obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_root P hP_deg_ne0
  obtain ⟨hVr₁, hr₁S⟩ := hroot_good r₁ hr₁
  have hP'_ne : (Polynomial.derivative P).eval r₁ ≠ 0 := by
    intro h0
    have hUr : U.eval r₁ = lam * V.eval r₁ := by
      have hr₁' : P.eval r₁ = 0 := Polynomial.IsRoot.def.mp hr₁
      simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hr₁'
      exact sub_eq_zero.mp hr₁'
    have hU'r : (Polynomial.derivative U).eval r₁ = lam * (Polynomial.derivative V).eval r₁ := by
      simp only [P, map_sub, Polynomial.derivative_C_mul, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_C] at h0
      exact sub_eq_zero.mp h0
    have hWr₁ : W.eval r₁ = 0 := by
      simp only [W, Polynomial.eval_sub, Polynomial.eval_mul, hUr, hU'r]
      ring
    have hr₁W : r₁ ∈ W.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hW]; exact hWr₁
    have hlam_eq : lam = ratio r₁ := by
      simp only [ratio]; exact eq_div_of_mul_eq hVr₁ hUr.symm
    exact hlam (hlam_eq ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem ratio hr₁W))
  obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr hr₁
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hP_ne (by rw [hPQ, h0, mul_zero])
  have hQ_deg : 1 ≤ Q.natDegree := by
    have hnd := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r₁) hQ_ne
    rw [← hPQ, Polynomial.natDegree_X_sub_C] at hnd
    omega
  have hQ_deg_ne0 : Q.degree ≠ 0 := by
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨r₂, hr₂⟩ := IsAlgClosed.exists_root Q hQ_deg_ne0
  have hPr₂ : P.eval r₂ = 0 := by rw [hPQ, Polynomial.eval_mul, hr₂, mul_zero]
  obtain ⟨hVr₂, hr₂S⟩ := hroot_good r₂ hPr₂
  have hne : r₁ ≠ r₂ := by
    rintro rfl
    have hP' : (Polynomial.derivative P).eval r₁ = Q.eval r₁ := by
      rw [hPQ, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul]
      simp
    exact hP'_ne (hP'.trans hr₂)
  exact ⟨r₁, r₂, hne, hr₁S, hr₂S, hr₁, hPr₂, hVr₁, hVr₂⟩

/-- Convenience wrapper for non-coprime `U, V ∈ K[X]`: reduces by `G = gcd U V`!
Works whenever `U, V` have either a double pole at `0` (`X^2 ∣ V` and `U.eval 0 ≠ 0`) or two
distinct poles (`U.eval 0 ≠ 0, V.eval 0 = 0` and `∃ r₀ ≠ 0, U.eval r₀ ≠ 0 ∧ V.eval r₀ = 0`). -/
theorem exists_two_roots_sub_smul_general [IsAlgClosed K] [CharZero K] {U V : Polynomial K}
    (hV : V ≠ 0)
    (hpoles : ((Polynomial.X ^ 2 ∣ V) ∧ U.eval 0 ≠ 0) ∨
      (U.eval 0 ≠ 0 ∧ V.eval 0 = 0 ∧ ∃ r₀ : K, r₀ ≠ 0 ∧ U.eval r₀ ≠ 0 ∧ V.eval r₀ = 0))
    (S : Finset K) :
    ∃ Bad : Finset K, ∀ lam : K, lam ∉ Bad →
      ∃ r₁ r₂ : K, r₁ ≠ r₂ ∧ r₁ ∉ S ∧ r₂ ∉ S ∧
        (U - Polynomial.C lam * V).eval r₁ = 0 ∧
        (U - Polynomial.C lam * V).eval r₂ = 0 ∧
        V.eval r₁ ≠ 0 ∧ V.eval r₂ ≠ 0 := by
  classical
  let G := EuclideanDomain.gcd U V
  have hGU : G ∣ U := EuclideanDomain.gcd_dvd_left U V
  have hGV : G ∣ V := EuclideanDomain.gcd_dvd_right U V
  have hG_ne : G ≠ 0 := fun h0 ↦ hV (zero_dvd_iff.mp (h0 ▸ hGV))
  obtain ⟨U₁, hU₁⟩ := hGU
  obtain ⟨V₁, hV₁⟩ := hGV
  have hV₁_ne : V₁ ≠ 0 := fun h0 ↦ hV (by rw [hV₁, h0, mul_zero])
  have hcop : IsCoprime U₁ V₁ := by
    have hbez : G = U * EuclideanDomain.gcdA U V + V * EuclideanDomain.gcdB U V :=
      EuclideanDomain.gcd_eq_gcd_ab U V
    refine ⟨EuclideanDomain.gcdA U V, EuclideanDomain.gcdB U V, ?_⟩
    have h1 : G * (EuclideanDomain.gcdA U V * U₁ + EuclideanDomain.gcdB U V * V₁) = G * 1 := by
      calc G * (EuclideanDomain.gcdA U V * U₁ + EuclideanDomain.gcdB U V * V₁)
          = (G * U₁) * EuclideanDomain.gcdA U V + (G * V₁) * EuclideanDomain.gcdB U V := by ring
        _ = U * EuclideanDomain.gcdA U V + V * EuclideanDomain.gcdB U V := by rw [← hU₁, ← hV₁]
        _ = G := hbez.symm
        _ = G * 1 := (mul_one G).symm
    exact mul_left_cancel₀ hG_ne h1
  have hdeg : 2 ≤ max U₁.natDegree V₁.natDegree := by
    refine le_trans ?_ (le_max_right U₁.natDegree V₁.natDegree)
    rcases hpoles with ⟨hX2, hU0⟩ | ⟨hU0, hV0, r₀, hr₀, hUr₀, hVr₀⟩
    · have hG0 : G.eval 0 ≠ 0 := fun h0 ↦ hU0 (by rw [hU₁, Polynomial.eval_mul, h0, zero_mul])
      have hcopXG : IsCoprime (Polynomial.X : Polynomial K) G := by
        have hX_sub : (Polynomial.X : Polynomial K) = Polynomial.X - Polynomial.C 0 := by simp
        rw [hX_sub]
        exact (Polynomial.irreducible_X_sub_C (0 : K)).coprime_iff_not_dvd.mpr fun hdvd ↦
          hG0 (Polynomial.dvd_iff_isRoot.mp hdvd)
      have hX2_V1 : Polynomial.X ^ 2 ∣ V₁ :=
        (hcopXG.pow_left).dvd_of_dvd_mul_left (hV₁ ▸ hX2)
      have hle := Polynomial.natDegree_le_of_dvd hX2_V1 hV₁_ne
      simpa using hle
    · have hG0 : G.eval 0 ≠ 0 := fun h0 ↦ hU0 (by rw [hU₁, Polynomial.eval_mul, h0, zero_mul])
      have hGr0 : G.eval r₀ ≠ 0 := fun h0 ↦ hUr₀ (by rw [hU₁, Polynomial.eval_mul, h0, zero_mul])
      have hV1_0 : V₁.eval 0 = 0 := by
        rw [hV₁, Polynomial.eval_mul] at hV0; exact (mul_eq_zero.mp hV0).resolve_left hG0
      have hV1_r0 : V₁.eval r₀ = 0 := by
        rw [hV₁, Polynomial.eval_mul] at hVr₀; exact (mul_eq_zero.mp hVr₀).resolve_left hGr0
      have h0_mem : (0 : K) ∈ V₁.roots := (Polynomial.mem_roots hV₁_ne).mpr hV1_0
      have hr0_mem : r₀ ∈ V₁.roots := (Polynomial.mem_roots hV₁_ne).mpr hV1_r0
      have hcard : 2 ≤ V₁.roots.toFinset.card := by
        have hsub : ({0, r₀} : Finset K) ⊆ V₁.roots.toFinset := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Multiset.mem_toFinset]; rcases hx with rfl | rfl <;> assumption
        calc 2 = ({0, r₀} : Finset K).card := (Finset.card_pair hr₀.symm).symm
          _ ≤ V₁.roots.toFinset.card := Finset.card_le_card hsub
      exact hcard.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' V₁))
  obtain ⟨Bad, hBad⟩ := exists_two_roots_sub_smul hcop hdeg (S ∪ G.roots.toFinset)
  refine ⟨Bad, fun lam hlam ↦ ?_⟩
  obtain ⟨r₁, r₂, hne, hr₁, hr₂, hP1, hP2, hV1, hV2⟩ := hBad lam hlam
  have hGr1 : G.eval r₁ ≠ 0 := fun h0 ↦ hr₁ (Finset.mem_union_right _
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG_ne).mpr h0)))
  have hGr2 : G.eval r₂ ≠ 0 := fun h0 ↦ hr₂ (Finset.mem_union_right _
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG_ne).mpr h0)))
  refine ⟨r₁, r₂, hne, fun h ↦ hr₁ (Finset.mem_union_left _ h),
    fun h ↦ hr₂ (Finset.mem_union_left _ h), ?_, ?_, ?_, ?_⟩
  · rw [hU₁, hV₁, show G * U₁ - Polynomial.C lam * (G * V₁) = G * (U₁ - Polynomial.C lam * V₁) by ring,
      Polynomial.eval_mul, hP1, mul_zero]
  · rw [hU₁, hV₁, show G * U₁ - Polynomial.C lam * (G * V₁) = G * (U₁ - Polynomial.C lam * V₁) by ring,
      Polynomial.eval_mul, hP2, mul_zero]
  · rw [hV₁, Polynomial.eval_mul]; exact mul_ne_zero hGr1 hV1
  · rw [hV₁, Polynomial.eval_mul]; exact mul_ne_zero hGr2 hV2

end Wronskian

/-! ### Part 2: Arbitrary-degree polynomial no-go for `[[1, 0, 0], [c, d, 0], [0, 0, e(c, d)]]` -/

section A1LowerTriPoly

variable {K : Type*} [Field K]

/-- Evaluate `e : MvPolynomial (Fin 2) K` at `(c, d) : K × K`. -/
noncomputable def eval2 (e : MvPolynomial (Fin 2) K) (p : K × K) : K :=
  eval ![p.1, p.2] e

/-- Univariate slice `r ↦ e(c₀, r)` of `e : MvPolynomial (Fin 2) K`. -/
noncomputable def sliceD (e : MvPolynomial (Fin 2) K) (c₀ : K) : Polynomial K :=
  aeval ![Polynomial.C c₀, Polynomial.X] e

theorem eval_sliceD (e : MvPolynomial (Fin 2) K) (c₀ r : K) :
    (sliceD e c₀).eval r = eval2 e (c₀, r) := by
  unfold sliceD eval2
  induction e using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval_mul, hp, aeval_X, eval_X]
    fin_cases i <;> simp

/-- Homogenized univariate polynomial `N(t) = t^D * e(p / t, q / t)` for `D ≥ e.totalDegree`. -/
noncomputable def homogRat (e : MvPolynomial (Fin 2) K) (D : ℕ) (p q : K) : Polynomial K :=
  ∑ s ∈ e.support,
    Polynomial.C (e.coeff s * p ^ (s 0) * q ^ (s 1)) * Polynomial.X ^ (D - (s 0 + s 1))

theorem eval_homogRat {e : MvPolynomial (Fin 2) K} {D : ℕ} (hD : e.totalDegree ≤ D)
    (p q r : K) (hr : r ≠ 0) :
    (homogRat e D p q).eval r = r ^ D * eval2 e (p / r, q / r) := by
  unfold homogRat eval2
  rw [Polynomial.eval_finsetSum, eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hle : s 0 + s 1 ≤ D := by
    have h1 : (s.sum fun _ n ↦ n) ≤ e.totalDegree :=
      Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ n ↦ n) hs
    have hsum : (s.sum fun _ n ↦ n) = s 0 + s 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    omega
  have hprod : (∏ i : Fin 2, (![p / r, q / r] i) ^ s i) = (p / r) ^ s 0 * (q / r) ^ s 1 := by
    rw [Fin.prod_univ_two]; simp
  rw [hprod]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, div_pow]
  have hpow : r ^ D = r ^ (D - (s 0 + s 1)) * (r ^ s 0 * r ^ s 1) := by
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel hle]
  rw [hpow]
  have h0 : r ^ s 0 ≠ 0 := pow_ne_zero _ hr
  have h1 : r ^ s 1 ≠ 0 := pow_ne_zero _ hr
  field_simp [h0, h1]

/-- The top homogeneous part `e_D(p, q)` as a polynomial in `MvPolynomial (Fin 2) K`. -/
noncomputable def topHomog (e : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  ∑ s ∈ e.support.filter (fun s ↦ s 0 + s 1 = e.totalDegree), monomial s (e.coeff s)

theorem topHomog_ne_zero {e : MvPolynomial (Fin 2) K} (he : e ≠ 0) : topHomog e ≠ 0 := by
  have hne : e.support.Nonempty := MvPolynomial.support_nonempty.mpr he
  obtain ⟨s₀, hs₀, hmax⟩ := Finset.exists_max_image e.support (fun s ↦ s.sum fun _ n ↦ n) hne
  have hdeg : e.totalDegree = s₀ 0 + s₀ 1 := by
    have hsum : ∀ s : Fin 2 →₀ ℕ, (s.sum fun _ n ↦ n) = s 0 + s 1 := fun s ↦ by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    rw [totalDegree]
    apply le_antisymm
    · exact Finset.sup_le fun s hs ↦ by rw [← hsum s₀]; exact hmax s hs
    · rw [← hsum s₀]; exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ n ↦ n) hs₀
  intro h0
  have hc : (topHomog e).coeff s₀ = 0 := by rw [h0]; rfl
  rw [topHomog, coeff_sum] at hc
  rw [Finset.sum_eq_single s₀] at hc
  · rw [coeff_monomial, ite_eq_left rfl] at hc
    exact (mem_support_iff.mp hs₀) hc
  · intro s _ hsne; rw [coeff_monomial, ite_eq_right hsne]
  · intro hnot
    exact absurd (Finset.mem_filter.mpr ⟨hs₀, hdeg.symm⟩) hnot

theorem eval_homogRat_zero (e : MvPolynomial (Fin 2) K) (p q : K) :
    (homogRat e e.totalDegree p q).eval 0 = eval2 (topHomog e) (p, q) := by
  unfold homogRat topHomog eval2
  rw [Polynomial.eval_finsetSum, map_sum]
  rw [← Finset.sum_filter_add_sum_filter_not e.support (fun s ↦ s 0 + s 1 = e.totalDegree)]
  have h2 : ∑ s ∈ e.support.filter (fun s ↦ ¬ s 0 + s 1 = e.totalDegree),
      (Polynomial.C (e.coeff s * p ^ s 0 * q ^ s 1) *
        Polynomial.X ^ (e.totalDegree - (s 0 + s 1))).eval 0 = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hs
    have hle : s 0 + s 1 ≤ e.totalDegree := by
      have h1 : (s.sum fun _ n ↦ n) ≤ e.totalDegree :=
        Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ n ↦ n) hmem
      have hsum : (s.sum fun _ n ↦ n) = s 0 + s 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
      omega
    have hpos : e.totalDegree - (s 0 + s 1) ≠ 0 := by omega
    simp [zero_pow hpos]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have heq : s 0 + s 1 = e.totalDegree := (Finset.mem_filter.mp hs).2
  rw [heq, Nat.sub_self, pow_zero, mul_one, Polynomial.eval_C, eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_two]
  simp [mul_assoc]

/-- Polynomial substitution along the 1-parameter homothety curve `t ↦ (p / t, q / t)` preserves
nonvanishing of `D : MvPolynomial σ K` when nonzero at `t = 1`. More generally, any multivariate
polynomial evaluated along rational functions `r_i(t) = N_i(t) / Q(t)` has a cleared-denominator
univariate polynomial that is nonzero whenever `eval (pt 1) D ≠ 0` and `Q(1) ≠ 0`. -/
theorem eval_mvPoly_div_finite_zeros [Infinite K] {σ : Type*} [Fintype σ]
    (D : MvPolynomial σ K) (N : σ → Polynomial K) (Q : Polynomial K)
    (t₀ : K) (hQ₀ : Q.eval t₀ ≠ 0)
    (hD₀ : eval (fun i ↦ (N i).eval t₀ / Q.eval t₀) D ≠ 0) :
    ∃ Bad : Finset K, ∀ t : K, t ∉ Bad → Q.eval t ≠ 0 ∧
      eval (fun i ↦ (N i).eval t / Q.eval t) D ≠ 0 := by
  classical
  -- Build cleared-denominator polynomial P(t) := ∑ s ∈ D.support, C(D.coeff s) * (∏ i, N_i^{s i}) * Q^{deg - ∑ s i}
  let deg := D.totalDegree
  let P : Polynomial K :=
    ∑ s ∈ D.support,
      Polynomial.C (D.coeff s) * (∏ i : σ, (N i) ^ (s i)) *
        Q ^ (deg - s.sum fun _ n ↦ n)
  have hPeval : ∀ t : K, Q.eval t ≠ 0 →
      P.eval t = (Q.eval t) ^ deg * eval (fun i ↦ (N i).eval t / Q.eval t) D := by
    intro t hQt
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_pow, eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hle : (s.sum fun _ n ↦ n) ≤ deg :=
      Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ n ↦ n) hs
    have hpow : (Q.eval t) ^ deg =
        (Q.eval t) ^ (deg - s.sum fun _ n ↦ n) * (Q.eval t) ^ (s.sum fun _ n ↦ n) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have hprod_div : (∏ i : σ, ((N i).eval t / Q.eval t) ^ s i) =
        (∏ i : σ, ((N i).eval t) ^ s i) / (Q.eval t) ^ (s.sum fun _ n ↦ n) := by
      simp only [div_pow, Finset.prod_div_distrib]
      congr 1
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), ← Finset.prod_pow_eq_pow_sum]
    rw [hpow, hprod_div]
    have hqpow : (Q.eval t) ^ (s.sum fun _ n ↦ n) ≠ 0 := pow_ne_zero _ hQt
    field_simp [hqpow]
  have hP_ne : P ≠ 0 := by
    intro h0
    have := hPeval t₀ hQ₀
    rw [h0, Polynomial.eval_zero] at this
    exact mul_ne_zero (pow_ne_zero _ hQ₀) hD₀ this.symm
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hQ₀ (by rw [h0, Polynomial.eval_zero])
  refine ⟨Q.roots.toFinset ∪ P.roots.toFinset, fun t ht ↦ ?_⟩
  have hQt : Q.eval t ≠ 0 := fun h0 ↦ ht (Finset.mem_union_left _
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr h0)))
  have hPt : P.eval t ≠ 0 := fun h0 ↦ ht (Finset.mem_union_right _
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr h0)))
  refine ⟨hQt, fun h0 ↦ hPt ?_⟩
  rw [hPeval t hQt, h0, mul_zero]

/-- A rational function `Num(t) / Den(t)` with `Num.natDegree > Den.natDegree` (and `Den ≠ 0`)
takes each value in a finite set `Bad` at only finitely many `t : K`. -/
theorem finite_preimage_of_deg_gt {Num Den : Polynomial K} (hDen : Den ≠ 0)
    (hgt : Den.natDegree < Num.natDegree) (Bad : Finset K) :
    ∃ Avoid : Finset K, ∀ t : K, t ∉ Avoid →
      Den.eval t ≠ 0 ∧ Num.eval t / Den.eval t ∉ Bad := by
  classical
  let Avoid : Finset K := Den.roots.toFinset ∪ Bad.biUnion fun b ↦ (Num - Polynomial.C b * Den).roots.toFinset
  refine ⟨Avoid, fun t ht ↦ ?_⟩
  have hDt : Den.eval t ≠ 0 := fun h0 ↦ ht (Finset.mem_union_left _
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hDen).mpr h0)))
  refine ⟨hDt, fun hmem ↦ ?_⟩
  set b := Num.eval t / Den.eval t
  have hPb_ne : Num - Polynomial.C b * Den ≠ 0 := by
    intro h0
    have hdeg_le : (Polynomial.C b * Den).natDegree ≤ Den.natDegree :=
      Polynomial.natDegree_C_mul_le b Den
    have hnd : (Num - Polynomial.C b * Den).natDegree = Num.natDegree :=
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt (lt_of_le_of_lt hdeg_le hgt)
    rw [h0, Polynomial.natDegree_zero] at hnd
    omega
  have hrt : (Num - Polynomial.C b * Den).eval t = 0 := by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, b]
    rw [div_mul_cancel₀ _ hDt, sub_self]
  exact ht (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, hmem,
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPb_ne).mpr hrt)⟩))

/-- The `d`-leading coefficient polynomial of `e : MvPolynomial (Fin 2) K` as a univariate
polynomial in `c` (variable `0`): `sliceD e c` has `natDegree = k` whenever this polynomial
does not vanish at `c`. -/
noncomputable def dCoeffPoly (e : MvPolynomial (Fin 2) K) (j : ℕ) : Polynomial K :=
  ∑ s ∈ e.support.filter (fun s ↦ s 1 = j), Polynomial.C (e.coeff s) * Polynomial.X ^ (s 0)

theorem coeff_sliceD (e : MvPolynomial (Fin 2) K) (c₀ : K) (j : ℕ) :
    (sliceD e c₀).coeff j = (dCoeffPoly e j).eval c₀ := by
  have has : sliceD e c₀ =
      ∑ s ∈ e.support, Polynomial.C (e.coeff s * c₀ ^ s 0) * Polynomial.X ^ s 1 := by
    conv_lhs => rw [e.as_sum]
    unfold sliceD
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Algebra.algebraMap_eq_smul_one, Polynomial.smul_eq_C_mul, mul_one, map_mul, map_pow]
    ring
  rw [has, Polynomial.finsetSum_coeff]
  unfold dCoeffPoly
  rw [Polynomial.eval_finsetSum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  by_cases h : s 1 = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem dCoeffPoly_eq_zero_of_gt (e : MvPolynomial (Fin 2) K) {j : ℕ} (hj : e.degreeOf 1 < j) :
    dCoeffPoly e j = 0 := by
  unfold dCoeffPoly
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  obtain ⟨hmem, hs1⟩ := Finset.mem_filter.mp hs
  have hle : s 1 ≤ e.degreeOf 1 := by
    rw [degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s 1) hmem
  omega

theorem dCoeffPoly_degreeOf_ne_zero {e : MvPolynomial (Fin 2) K} (he : e ≠ 0) :
    dCoeffPoly e (e.degreeOf 1) ≠ 0 := by
  have hne : e.support.Nonempty := MvPolynomial.support_nonempty.mpr he
  obtain ⟨s₀, hs₀, hmax⟩ := Finset.exists_max_image e.support (fun s ↦ s 1) hne
  have hdeg : e.degreeOf 1 = s₀ 1 := by
    apply le_antisymm
    · rw [degreeOf_eq_sup]
      exact Finset.sup_le fun s hs ↦ hmax s hs
    · rw [degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s 1) hs₀
  intro h0
  have hc := congrArg (fun p : Polynomial K ↦ p.coeff (s₀ 0)) h0
  simp only [dCoeffPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single s₀] at hc
  · simp at hc
    exact (mem_support_iff.mp hs₀) hc
  · intro s hs hsne
    obtain ⟨_, hs1⟩ := Finset.mem_filter.mp hs
    have h0ne : s₀ 0 ≠ s 0 := by
      intro h0eq
      apply hsne
      ext i; fin_cases i
      · exact h0eq.symm
      · exact hs1.trans hdeg
    simp [h0ne]
  · intro hnot
    exact absurd (Finset.mem_filter.mpr ⟨hs₀, hdeg.symm⟩) hnot

theorem natDegree_sliceD_eq {e : MvPolynomial (Fin 2) K} {c₀ : K}
    (hc : (dCoeffPoly e (e.degreeOf 1)).eval c₀ ≠ 0) :
    (sliceD e c₀).natDegree = e.degreeOf 1 := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [coeff_sliceD, dCoeffPoly_eq_zero_of_gt e hj, Polynomial.eval_zero]
  · exact Polynomial.le_natDegree_of_ne_zero (by rwa [coeff_sliceD])

/-- Lowest homogeneous degree `m` of a nonzero `e : MvPolynomial (Fin 2) K`. -/
noncomputable def minDeg2 (e : MvPolynomial (Fin 2) K) : ℕ :=
  if h : e.support.Nonempty then (e.support.image fun s ↦ s 0 + s 1).min' (h.image _) else 0

/-- Lowest homogeneous part of `e : MvPolynomial (Fin 2) K`. -/
noncomputable def botHomog (e : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  ∑ s ∈ e.support.filter (fun s ↦ s 0 + s 1 = minDeg2 e), monomial s (e.coeff s)

theorem minDeg2_le {e : MvPolynomial (Fin 2) K} {s : Fin 2 →₀ ℕ} (hs : s ∈ e.support) :
    minDeg2 e ≤ s 0 + s 1 := by
  have hne : e.support.Nonempty := ⟨s, hs⟩
  unfold minDeg2; rw [dite_eq_left hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hs)

theorem minDeg2_le_totalDegree {e : MvPolynomial (Fin 2) K} (he : e ≠ 0) :
    minDeg2 e ≤ e.totalDegree := by
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr he
  have h1 := minDeg2_le hs
  have h2 : (s.sum fun _ n ↦ n) ≤ e.totalDegree :=
    Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ n ↦ n) hs
  have h3 : (s.sum fun _ n ↦ n) = s 0 + s 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  omega

theorem botHomog_ne_zero {e : MvPolynomial (Fin 2) K} (he : e ≠ 0) : botHomog e ≠ 0 := by
  have hne : e.support.Nonempty := MvPolynomial.support_nonempty.mpr he
  have hmem := Finset.min'_mem (e.support.image fun s ↦ s 0 + s 1) (hne.image _)
  obtain ⟨s₀, hs₀, hs₀eq⟩ := Finset.mem_image.mp hmem
  have hmin : minDeg2 e = s₀ 0 + s₀ 1 := by unfold minDeg2; rw [dite_eq_left hne]; exact hs₀eq.symm
  intro h0
  have hc : (botHomog e).coeff s₀ = 0 := by rw [h0]; rfl
  rw [botHomog, coeff_sum] at hc
  rw [Finset.sum_eq_single s₀] at hc
  · rw [coeff_monomial, ite_eq_left rfl] at hc
    exact (mem_support_iff.mp hs₀) hc
  · intro s _ hsne; rw [coeff_monomial, ite_eq_right hsne]
  · intro hnot
    exact absurd (Finset.mem_filter.mpr ⟨hs₀, hmin.symm⟩) hnot

theorem coeff_homogRat_top (e : MvPolynomial (Fin 2) K) (p q : K) :
    (homogRat e e.totalDegree p q).coeff (e.totalDegree - minDeg2 e) =
      eval2 (botHomog e) (p, q) := by
  unfold homogRat botHomog eval2
  rw [Polynomial.finsetSum_coeff, map_sum]
  rw [← Finset.sum_filter_add_sum_filter_not e.support (fun s ↦ s 0 + s 1 = minDeg2 e)]
  have h2 : ∑ s ∈ e.support.filter (fun s ↦ ¬ s 0 + s 1 = minDeg2 e),
      (Polynomial.C (e.coeff s * p ^ s 0 * q ^ s 1) *
        Polynomial.X ^ (e.totalDegree - (s 0 + s 1))).coeff (e.totalDegree - minDeg2 e) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hs
    have hm := minDeg2_le hmem
    have hle : s 0 + s 1 ≤ e.totalDegree := by
      have h1 : (s.sum fun _ n ↦ n) ≤ e.totalDegree :=
        Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ n ↦ n) hmem
      have h3 : (s.sum fun _ n ↦ n) = s 0 + s 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
      omega
    have hneq : e.totalDegree - minDeg2 e ≠ e.totalDegree - (s 0 + s 1) := by omega
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hneq]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have heq : s 0 + s 1 = minDeg2 e := (Finset.mem_filter.mp hs).2
  rw [heq, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_two]
  simp [mul_assoc]

theorem natDegree_homogRat_eq {e : MvPolynomial (Fin 2) K} {p q : K}
    (hb : eval2 (botHomog e) (p, q) ≠ 0) :
    (homogRat e e.totalDegree p q).natDegree = e.totalDegree - minDeg2 e := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    unfold homogRat
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hm := minDeg2_le hs
    have hneq : j ≠ e.totalDegree - (s 0 + s 1) := by omega
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hneq]
  · exact Polynomial.le_natDegree_of_ne_zero (by rwa [coeff_homogRat_top])

/-- Helper: general evaluation of `MvPolynomial.aeval` composed with `MvPolynomial.eval`. -/
private theorem eval_aeval_eq {σ τ : Type*} (f : σ → MvPolynomial τ K) (x : τ → K)
    (p : MvPolynomial σ K) :
    eval x (aeval f p) = eval (fun i ↦ eval x (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, eval_X, hp]

/-- Helper: general evaluation of `Polynomial.aeval` composed with `MvPolynomial.eval`. -/
private theorem eval_poly_aeval {σ : Type*} (q : MvPolynomial σ K) (x : σ → K)
    (p : Polynomial K) :
    eval x (Polynomial.aeval q p) = p.eval (eval x q) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp only [map_add, Polynomial.eval_add, h₁, h₂]
  | monomial n a => simp [Polynomial.aeval_monomial]

/-- Helper: in an infinite field, any nonzero `P ∈ K[α]` has a nonvanishing point. -/
theorem exists_eval_ne_zero [Infinite K] {σ : Type*} {P : MvPolynomial σ K} (hP : P ≠ 0) :
    ∃ x : σ → K, eval x P ≠ 0 := by
  by_contra hno; push Not at hno
  exact hP (MvPolynomial.funext fun x ↦ by rw [hno x, map_zero])

/-- Partial evaluation of `P : MvPolynomial (α ⊕ β) K` at `a : α → K`. -/
noncomputable def partialEval {α β : Type*} (a : α → K) (P : MvPolynomial (α ⊕ β) K) :
    MvPolynomial β K :=
  aeval (Sum.elim (fun i ↦ C (a i)) X) P

theorem eval_partialEval {α β : Type*} (a : α → K) (b : β → K) (P : MvPolynomial (α ⊕ β) K) :
    eval b (partialEval a P) = eval (Sum.elim a b) P := by
  unfold partialEval
  rw [eval_aeval_eq]
  exact congrArg (fun f ↦ eval f P) (by funext i; cases i <;> simp)

/-- Splitting lemma: given nonzero `P : MvPolynomial (α ⊕ β) K` and nonzero `Q : MvPolynomial α K`
over an infinite field `K`, there exists `a : α → K` with `eval a Q ≠ 0` and `partialEval a P ≠ 0`. -/
theorem exists_split_eval_ne_zero [Infinite K] {α β : Type*}
    {P : MvPolynomial (α ⊕ β) K} {Q : MvPolynomial α K} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ a : α → K, eval a Q ≠ 0 ∧ partialEval a P ≠ 0 := by
  have hQ' : rename (Sum.inl : α → α ⊕ β) Q ≠ 0 := fun h0 ↦
    hQ (rename_injective (Sum.inl : α → α ⊕ β) Sum.inl_injective (by rw [h0, map_zero]))
  obtain ⟨x, hx⟩ := exists_eval_ne_zero (mul_ne_zero hQ' hP)
  rw [map_mul, eval_rename] at hx
  refine ⟨x ∘ Sum.inl, left_ne_zero_of_mul hx, fun h0 ↦ right_ne_zero_of_mul hx ?_⟩
  have he := congrArg (eval (x ∘ Sum.inr)) h0
  rw [eval_partialEval, map_zero] at he
  have hsum : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
    funext i; cases i <;> rfl
  rwa [hsum] at he

/-- Auxiliary: degree of `lam(t) = e(zc, t*zd) * e(tc, td * e(y) / e(y/t))` along the 1-parameter
homothety curve has `Den.natDegree < Num.natDegree`! -/
private theorem homothety_lam_deg_gt {e : MvPolynomial (Fin 2) K}
    (hk : 1 ≤ e.degreeOf 1)
    {yc yd zc zd tc td : K}
    (hzd : zd ≠ 0) (htd : td ≠ 0) (hey : eval2 e (yc, yd) ≠ 0)
    (hbot : eval2 (botHomog e) (yc, yd) ≠ 0)
    (hdk_z : (dCoeffPoly e (e.degreeOf 1)).eval zc ≠ 0)
    (hdk_t : (dCoeffPoly e (e.degreeOf 1)).eval tc ≠ 0)
    (hm0 : minDeg2 e = 0 → eval2 e (tc, td * eval2 e (yc, yd) / eval2 e (0, 0)) ≠ 0) :
    let D := e.totalDegree
    let k := e.degreeOf 1
    let Qy : Polynomial K := homogRat e D yc yd
    let Ptd : Polynomial K := Polynomial.C (td * eval2 e (yc, yd)) * Polynomial.X ^ D
    let Nz : Polynomial K := (sliceD e zc).comp (Polynomial.C zd * Polynomial.X)
    let Ntd : Polynomial K :=
      ∑ j ∈ Finset.range (k + 1),
        Polynomial.C ((sliceD e tc).coeff j) * Ptd ^ j * Qy ^ (k - j)
    let Num : Polynomial K := Nz * Ntd
    let Den : Polynomial K := Qy ^ k
    Den ≠ 0 ∧ Den.natDegree < Num.natDegree ∧
      (∀ t : K, t ≠ 0 → Qy.eval t ≠ 0 →
        Num.eval t / Den.eval t =
          eval2 e (zc, t * zd) * eval2 e (tc, td * eval2 e (yc, yd) / eval2 e (yc / t, yd / t))) := by
  intro D k Qy Ptd Nz Ntd Num Den
  have he_ne : e ≠ 0 := by intro h0; simp [h0] at hk
  have hD_ge_k : k ≤ D := by
    have h1 := dCoeffPoly_degreeOf_ne_zero he_ne
    obtain ⟨s, hs⟩ : ∃ s ∈ e.support, s 1 = k := by
      by_contra hno; push Not at hno
      apply h1; unfold dCoeffPoly
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      exact absurd (Finset.mem_filter.mp hs).2 (hno s (Finset.mem_filter.mp hs).1)
    have hle : (s.sum fun _ n ↦ n) ≤ D :=
      Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ n ↦ n) hs.1
    have hsum : (s.sum fun _ n ↦ n) = s 0 + s 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    omega
  have hQy_deg : Qy.natDegree = D - minDeg2 e := natDegree_homogRat_eq hbot
  have hQy_ne : Qy ≠ 0 := by
    intro h0
    have := coeff_homogRat_top e yc yd
    rw [show homogRat e e.totalDegree yc yd = Qy from rfl, h0, Polynomial.coeff_zero] at this
    exact hbot this.symm
  have hDen_ne : Den ≠ 0 := pow_ne_zero k hQy_ne
  have hDen_deg : Den.natDegree = k * (D - minDeg2 e) := by
    rw [Polynomial.natDegree_pow, hQy_deg]
  have hPtd_ne : Ptd ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr (mul_ne_zero htd hey)) (pow_ne_zero D Polynomial.X_ne_zero)
  have hPtd_deg : Ptd.natDegree = D := Polynomial.natDegree_C_mul_X_pow D _ (mul_ne_zero htd hey)
  have hNz_deg : Nz.natDegree = k := by
    rw [Polynomial.natDegree_comp, natDegree_sliceD_eq hdk_z,
      Polynomial.natDegree_C_mul_X _ hzd, mul_one]
  have hNz_ne : Nz ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hNz_deg; omega
  -- Show Ntd.natDegree = k * D
  have hNtd_deg : Ntd.natDegree = k * D := by
    have hterm_le : ∀ j ∈ Finset.range (k + 1),
        (Polynomial.C ((sliceD e tc).coeff j) * Ptd ^ j * Qy ^ (k - j)).natDegree ≤ k * D := by
      intro j hj
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      calc (Polynomial.C ((sliceD e tc).coeff j) * Ptd ^ j * Qy ^ (k - j)).natDegree
          ≤ (Polynomial.C ((sliceD e tc).coeff j) * Ptd ^ j).natDegree + (Qy ^ (k - j)).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ (Ptd ^ j).natDegree + (Qy ^ (k - j)).natDegree := by
            gcongr; exact Polynomial.natDegree_C_mul_le _ _
        _ = j * D + (k - j) * (D - minDeg2 e) := by
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow, hPtd_deg, hQy_deg]
        _ ≤ j * D + (k - j) * D := by gcongr; exact Nat.sub_le D (minDeg2 e)
        _ = k * D := by
            have : j + (k - j) = k := Nat.add_sub_of_le hjle
            rw [← add_mul, this]
    apply le_antisymm
    · exact Polynomial.natDegree_sum_le_of_forall_le _ _ hterm_le
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.finsetSum_coeff]
      by_cases hm : minDeg2 e = 0
      · -- m = 0: every term contributes coeff_j * (td*ey)^j * (e(0,0))^(k-j)!
        have he00 : eval2 (botHomog e) (yc, yd) = eval2 e (0, 0) := by
          have hbot0 : botHomog e = C (eval2 e (0, 0)) := by
            unfold botHomog
            have h0 : (0 : Fin 2 →₀ ℕ) ∈ e.support := by
              by_contra hnot
              apply hbot; unfold botHomog eval2; rw [map_sum]
              refine Finset.sum_eq_zero fun s hs ↦ ?_
              have hs0 := (Finset.mem_filter.mp hs).2
              rw [hm] at hs0
              have hs_eq : s = 0 := by
                ext i; fin_cases i <;> simp <;> omega
              exact absurd (hs_eq ▸ (Finset.mem_filter.mp hs).1) hnot
            rw [Finset.sum_eq_single 0]
            · simp only [monomial_zero', eval2, eval_eq']
              congr 1
              rw [Finset.sum_eq_single 0]
              · simp
              · intro s _ hs0
                have hzero : (∏ i : Fin 2, (![(0 : K), 0] i) ^ s i) = 0 := by
                  rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
                    Matrix.cons_val_fin_one]
                  by_cases h0s : s 0 = 0
                  · have h1s : s 1 ≠ 0 := fun h1 ↦ hs0 (by ext i; fin_cases i <;> simp [h0s, h1])
                    rw [zero_pow h1s, mul_zero]
                  · rw [zero_pow h0s, zero_mul]
                rw [hzero, mul_zero]
              · intro hnot; exact absurd h0 hnot
            · intro s hs hs0
              have hs0' := (Finset.mem_filter.mp hs).2
              rw [hm] at hs0'
              exact absurd (by ext i; fin_cases i <;> simp <;> omega : s = 0) hs0
            · intro hnot
              exact absurd (Finset.mem_filter.mpr ⟨h0, by simp [hm]⟩) hnot
          rw [hbot0]; simp [eval2]
        have hQy_lc : Qy.coeff D = eval2 e (0, 0) := by
          have := coeff_homogRat_top e yc yd
          rwa [hm, Nat.sub_zero, he00] at this
        have hQy_degD : Qy.natDegree = D := by rw [hQy_deg, hm, Nat.sub_zero]
        have hsum_eq :
            ∑ j ∈ Finset.range (k + 1),
              (Polynomial.C ((sliceD e tc).coeff j) * Ptd ^ j * Qy ^ (k - j)).coeff (k * D) =
            (eval2 e (0, 0)) ^ k * eval2 e (tc, td * eval2 e (yc, yd) / eval2 e (0, 0)) := by
          conv_rhs =>
            rw [← eval_sliceD e tc (td * eval2 e (yc, yd) / eval2 e (0, 0)),
              Polynomial.eval_eq_sum_range' (n := k + 1) (by rw [natDegree_sliceD_eq hdk_t]; omega),
              Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hPtd_pow : Ptd ^ j = Polynomial.C ((td * eval2 e (yc, yd)) ^ j) * Polynomial.X ^ (j * D) := by
            simp only [Ptd, mul_pow, ← map_pow, ← pow_mul, mul_comm j D]
          rw [hPtd_pow, show Polynomial.C ((sliceD e tc).coeff j) *
              (Polynomial.C ((td * eval2 e (yc, yd)) ^ j) * Polynomial.X ^ (j * D)) * Qy ^ (k - j) =
              Polynomial.C ((sliceD e tc).coeff j * (td * eval2 e (yc, yd)) ^ j) *
                (Polynomial.X ^ (j * D) * Qy ^ (k - j)) by rw [map_mul]; ring]
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
          have hle_jD : j * D ≤ k * D := Nat.mul_le_mul_right D hjle
          rw [ite_eq_left hle_jD, show k * D - j * D = (k - j) * D by rw [Nat.sub_mul]]
          have hQpow_coeff : (Qy ^ (k - j)).coeff ((k - j) * D) = (eval2 e (0, 0)) ^ (k - j) := by
            have h1 : (Qy ^ (k - j)).natDegree = (k - j) * D := by
              rw [Polynomial.natDegree_pow, hQy_degD]
            rw [← h1, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_pow,
              Polynomial.leadingCoeff, hQy_degD, hQy_lc]
          rw [hQpow_coeff]
          have he00_ne : eval2 e (0, 0) ≠ 0 := by rwa [← he00]
          have hsplit : (eval2 e (0, 0)) ^ k = (eval2 e (0, 0)) ^ j * (eval2 e (0, 0)) ^ (k - j) := by
            rw [← pow_add, Nat.add_sub_of_le hjle]
          rw [hsplit, div_pow]
          have hj_ne : (eval2 e (0, 0)) ^ j ≠ 0 := pow_ne_zero j he00_ne
          field_simp [hj_ne]
        rw [hsum_eq]
        have he00_ne : eval2 e (0, 0) ≠ 0 := by rwa [← he00]
        exact mul_ne_zero (pow_ne_zero k he00_ne) (hm0 hm)
      · -- m ≥ 1: ONLY j = k reaches degree k * D!
        rw [Finset.sum_eq_single k]
        · simp only [Nat.sub_self, pow_zero, mul_one]
          have hPtd_pow : Ptd ^ k = Polynomial.C ((td * eval2 e (yc, yd)) ^ k) * Polynomial.X ^ (k * D) := by
            simp only [Ptd, mul_pow, ← map_pow, ← pow_mul, mul_comm k D]
          rw [hPtd_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_left rfl, mul_one, coeff_sliceD]
          exact mul_ne_zero hdk_t (pow_ne_zero k (mul_ne_zero htd hey))
        · intro j hj hjk
          have hjlt : j < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjk
          have hlt : (Polynomial.C ((sliceD e tc).coeff j) * Ptd ^ j * Qy ^ (k - j)).natDegree < k * D := by
            have hm_pos : 1 ≤ minDeg2 e := Nat.one_le_iff_ne_zero.mpr hm
            have hm_le_D : minDeg2 e ≤ D := minDeg2_le_totalDegree he_ne
            have hkj_pos : 1 ≤ k - j := by omega
            calc (Polynomial.C ((sliceD e tc).coeff j) * Ptd ^ j * Qy ^ (k - j)).natDegree
                ≤ (Polynomial.C ((sliceD e tc).coeff j) * Ptd ^ j).natDegree + (Qy ^ (k - j)).natDegree :=
                  Polynomial.natDegree_mul_le
              _ ≤ (Ptd ^ j).natDegree + (Qy ^ (k - j)).natDegree := by
                  gcongr; exact Polynomial.natDegree_C_mul_le _ _
              _ = j * D + (k - j) * (D - minDeg2 e) := by
                  rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow, hPtd_deg, hQy_deg]
              _ < j * D + (k - j) * D := by
                  have hsub : D - minDeg2 e < D := by omega
                  have := Nat.mul_lt_mul_of_pos_left hsub (by omega : 0 < k - j)
                  omega
              _ = k * D := by
                  have : j + (k - j) = k := Nat.add_sub_of_le (le_of_lt hjlt)
                  rw [← add_mul, this]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hnot
  have hNtd_ne : Ntd ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hNtd_deg
    have : 1 ≤ k * D := Nat.mul_pos (by omega) (by omega)
    omega
  have hNum_deg : Num.natDegree = k + k * D := by
    rw [Polynomial.natDegree_mul hNz_ne hNtd_ne, hNz_deg, hNtd_deg]
  refine ⟨hDen_ne, ?_, fun t ht hQyt ↦ ?_⟩
  · have : k * (D - minDeg2 e) ≤ k * D := Nat.mul_le_mul_left k (Nat.sub_le D (minDeg2 e))
    omega
  · -- Evaluate Num(t) / Den(t)
    have hQy_eval : Qy.eval t = t ^ D * eval2 e (yc / t, yd / t) :=
      eval_homogRat le_rfl yc yd t ht
    have hNz_eval : Nz.eval t = eval2 e (zc, t * zd) := by
      simp only [Nz, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, eval_sliceD, mul_comm zd t]
    have hPtd_eval : Ptd.eval t = td * eval2 e (yc, yd) * t ^ D := by
      simp [Ptd]
    have htd_div : Ptd.eval t / Qy.eval t = td * eval2 e (yc, yd) / eval2 e (yc / t, yd / t) := by
      rw [hPtd_eval, hQy_eval]
      have htD : t ^ D ≠ 0 := pow_ne_zero D ht
      have heyt : eval2 e (yc / t, yd / t) ≠ 0 := fun h0 ↦ hQyt (by rw [hQy_eval, h0, mul_zero])
      field_simp [htD, heyt]
    have hNtd_eval : Ntd.eval t / (Qy.eval t) ^ k =
        eval2 e (tc, td * eval2 e (yc, yd) / eval2 e (yc / t, yd / t)) := by
      conv_rhs =>
        rw [← htd_div, ← eval_sliceD, Polynomial.eval_eq_sum_range' (n := k + 1)
          (by rw [natDegree_sliceD_eq hdk_t]; omega)]
      simp only [Ntd, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsplit : (Qy.eval t) ^ k = (Qy.eval t) ^ j * (Qy.eval t) ^ (k - j) := by
        rw [← pow_add, Nat.add_sub_of_le hjle]
      rw [hsplit, div_pow]
      have hqj : (Qy.eval t) ^ j ≠ 0 := pow_ne_zero j hQyt
      have hqkj : (Qy.eval t) ^ (k - j) ≠ 0 := pow_ne_zero (k - j) hQyt
      field_simp [hqj, hqkj]
    simp only [Num, Den, Polynomial.eval_mul, Polynomial.eval_pow]
    rw [mul_div_assoc, hNz_eval, hNtd_eval]

/-- Helper: given a valid root `r` of `U - C lam * V` (`r ≠ 0`, `E.eval r ≠ 0`), build a
solution `q'` of `LocalEquation4 (a1LowerTriBlock (eval2 e))` with `q'.2.1.2 = r`. -/
private theorem mk_a1LowerTri_sol {e : MvPolynomial (Fin 2) K}
    {xc xd yc yd zc zd tc td r : K}
    (hr : r ≠ 0) (hEr : (sliceD e (xc * zc + yc * zd)).eval r ≠ 0)
    (hroot :
      (homogRat e e.totalDegree (xd * zc) (yd * zd) *
        (homogRat e e.totalDegree (eval2 e (xc, xd) * tc) (eval2 e (yc, yd) * td)).comp
          (sliceD e (xc * zc + yc * zd)) -
        Polynomial.C (eval2 e (zc, zd) * eval2 e (tc, td)) *
          (Polynomial.X ^ e.totalDegree * (sliceD e (xc * zc + yc * zd)) ^ e.totalDegree)).eval r = 0) :
    ∃ q' : Quadruple (K × K), q'.2.1.2 = r ∧
      LocalEquation4 (a1LowerTriBlock (eval2 e))
        ((xc, xd), (yc, yd), (zc, zd), (tc, td)) q' := by
  let vc := xc * zc + yc * zd
  let v : K × K := (vc, r)
  let w : K × K := (xd * zc / r, yd * zd / r)
  let ev : K := eval2 e v
  have hev : ev ≠ 0 := by rwa [show ev = (sliceD e vc).eval r from (eval_sliceD e vc r).symm]
  let rc : K := eval2 e (xc, xd) * tc / ev
  let rd : K := eval2 e (yc, yd) * td / ev
  refine ⟨((xc, xd), v, w, (rc, rd)), rfl, ?_⟩
  rw [a1LowerTri_localEquation4_iff]
  refine ⟨rfl, rfl, mul_div_cancel₀ _ hr, mul_div_cancel₀ _ hr,
    mul_div_cancel₀ _ hev, mul_div_cancel₀ _ hev, ?_⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at hroot
  rw [eval_homogRat le_rfl (xd * zc) (yd * zd) r hr,
    eval_homogRat le_rfl (eval2 e (xc, xd) * tc) (eval2 e (yc, yd) * td) _ hEr] at hroot
  have hEr_eq : (sliceD e vc).eval r = ev := eval_sliceD e vc r
  rw [hEr_eq] at hroot
  have hfac : (r ^ e.totalDegree * ev ^ e.totalDegree) *
      (eval2 e w * eval2 e (rc, rd) - eval2 e (zc, zd) * eval2 e (tc, td)) = 0 := by
    linear_combination hroot
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
    (mul_ne_zero (pow_ne_zero _ hr) (pow_ne_zero _ hev)))

/-- **Arbitrary-degree `d`-dependent no-go for `[[1, 0, 0], [c, d, 0], [0, 0, e(c, d)]]`:**
over every algebraically closed field of characteristic zero, if `e : MvPolynomial (Fin 2) K`
depends on `d` (`1 ≤ e.degreeOf 1`), then `a1LowerTriBlock (eval2 e)` does NOT have generically
unique outputs. -/
theorem a1LowerTri_dep_d_not_generically_unique [IsAlgClosed K] [CharZero K]
    (e : MvPolynomial (Fin 2) K) (hk : 1 ≤ e.degreeOf 1)
    (R : Quadruple (K × K) → Quadruple (K × K)) :
    ¬ Generically fun x : Fin 4 × Fin 2 → K ↦
      ∀ q' : Quadruple (K × K),
        LocalEquation4 (a1LowerTriBlock (eval2 e))
          ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))) q' ↔
          q' = R ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))) := by
  classical
  rintro ⟨Du, hDu, Hu⟩
  let D := e.totalDegree
  let k := e.degreeOf 1
  have he_ne : e ≠ 0 := fun h0 ↦ by simp [h0] at hk
  have hD_pos : 1 ≤ D := by
    have h1 := dCoeffPoly_degreeOf_ne_zero he_ne
    obtain ⟨s, hs⟩ : ∃ s ∈ e.support, s 1 = k := by
      by_contra hno; push Not at hno
      apply h1; unfold dCoeffPoly
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      exact absurd (Finset.mem_filter.mp hs).2 (hno s (Finset.mem_filter.mp hs).1)
    have hle : (s.sum fun _ n ↦ n) ≤ D :=
      Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ n ↦ n) hs.1
    have hsum : (s.sum fun _ n ↦ n) = s 0 + s 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    omega
  -- Split the 8 coordinates `Fin 4 × Fin 2` into `α = (xc, yc, zc, zd)` and `β = (xd, yd, tc, td)`!
  let splitEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 4 × Fin 2 :=
    { toFun := Sum.elim ![(0, 0), (1, 0), (2, 0), (2, 1)] ![(0, 1), (1, 1), (3, 0), (3, 1)]
      invFun := fun p ↦ match p with
        | (0, 0) => Sum.inl 0 | (1, 0) => Sum.inl 1 | (2, 0) => Sum.inl 2 | (2, 1) => Sum.inl 3
        | (0, 1) => Sum.inr 0 | (1, 1) => Sum.inr 1 | (3, 0) => Sum.inr 2 | (3, 1) => Sum.inr 3
      left_inv := fun i ↦ by rcases i with i | i <;> fin_cases i <;> rfl
      right_inv := fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> rfl }
  let Du_s : MvPolynomial (Fin 4 ⊕ Fin 4) K := rename splitEquiv.symm Du
  have hDu_s : Du_s ≠ 0 := fun h0 ↦
    hDu (rename_injective splitEquiv.symm splitEquiv.symm.injective (by simpa [Du_s] using h0))
  -- Build the base-variable condition polynomial `Q_a` on `α = (xc, yc, zc, zd)`:
  --   zc * zd * dCoeff_k(xc) * dCoeff_k(yc) * dCoeff_k(zc) * dCoeff_k(xc*zc + yc*zd)
  --   * (if dCoeff_0 ≠ 0 then dCoeff_0(xc*zc + yc*zd) else 1)
  --   * (c-slice of botHomog at yc)
  let dk := dCoeffPoly e k
  have hdk_ne : dk ≠ 0 := dCoeffPoly_degreeOf_ne_zero he_ne
  let liftU (p : Polynomial K) (q : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K :=
    Polynomial.aeval q p
  have hliftU_eval : ∀ (p : Polynomial K) (q : MvPolynomial (Fin 4) K) (a : Fin 4 → K),
      eval a (liftU p q) = p.eval (eval a q) := fun p q a ↦ by
    unfold liftU
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by simp
  have hliftU_ne : ∀ {p : Polynomial K} {q : MvPolynomial (Fin 4) K}, p ≠ 0 →
      (∀ v : K, ∃ a : Fin 4 → K, eval a q = v) → liftU p q ≠ 0 := by
    intro p q hp hsurj h0
    apply hp
    refine Polynomial.funext fun v ↦ ?_
    obtain ⟨a, rfl⟩ := hsurj v
    have := congrArg (eval a) h0
    rw [hliftU_eval, map_zero] at this
    simpa using this
  have hsurjX : ∀ (i : Fin 4) (v : K), ∃ a : Fin 4 → K, eval a (X i : MvPolynomial (Fin 4) K) = v :=
    fun i v ↦ ⟨fun _ ↦ v, by simp⟩
  have hsurj_vc : ∀ v : K, ∃ a : Fin 4 → K,
      eval a ((X 0 * X 2 + X 1 * X 3 : MvPolynomial (Fin 4) K)) = v :=
    fun v ↦ ⟨![v, 0, 1, 0], by simp⟩
  -- For botHomog(yc, yd), find a nonzero polynomial in yc alone (evaluating yd at some y₀ where botHomog ≠ 0)
  obtain ⟨⟨yc_bot, yd_bot⟩, hyd_bot⟩ : ∃ p : K × K, eval2 (botHomog e) p ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_eval_ne_zero (botHomog_ne_zero he_ne)
    exact ⟨(v 0, v 1), by simpa [eval2, show ![v 0, v 1] = v from by funext i; fin_cases i <;> rfl] using hv⟩
  let bot_c : MvPolynomial (Fin 4) K := aeval ![X 1, C yd_bot] (botHomog e)
  have hbot_c_ne : bot_c ≠ 0 := by
    intro h0
    exact hyd_bot (by
      have hev : ∀ p : MvPolynomial (Fin 2) K, ∀ c : K,
          eval (![0, c, 0, 0] : Fin 4 → K) (aeval ![X 1, C yd_bot] p) = eval2 p (c, yd_bot) := by
        intro p c
        induction p using MvPolynomial.induction_on with
        | C a => simp [eval2]
        | add p q hp hq => simp [eval2] at hp hq ⊢; rw [hp, hq]
        | mul_X p i hp => fin_cases i <;> simp [eval2] at hp ⊢ <;> simp [hp]
      have := congrArg (eval (![0, yc_bot, 0, 0] : Fin 4 → K)) h0
      rw [hev, map_zero] at this
      exact this)
  let vcPoly : MvPolynomial (Fin 4) K := X 0 * X 2 + X 1 * X 3
  let d0 := dCoeffPoly e 0
  let d0_part : MvPolynomial (Fin 4) K := if d0 = 0 then 1 else liftU d0 vcPoly
  have hd0_part_ne : d0_part ≠ 0 := by
    dsimp only [d0_part]; split_ifs with h
    · exact one_ne_zero
    · exact hliftU_ne h hsurj_vc
  let Qa : MvPolynomial (Fin 4) K :=
    X 2 * X 3 * liftU dk (X 0) * liftU dk (X 1) * liftU dk (X 2) * liftU dk vcPoly *
      d0_part * bot_c
  have hQa_ne : Qa ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
        (hliftU_ne hdk_ne (hsurjX 0)))
        (hliftU_ne hdk_ne (hsurjX 1)))
        (hliftU_ne hdk_ne (hsurjX 2)))
        (hliftU_ne hdk_ne hsurj_vc))
      hd0_part_ne) hbot_c_ne
  obtain ⟨a, haQ, hDu_part⟩ := exists_split_eval_ne_zero hDu_s hQa_ne
  -- Unpack `a = (xc₀, yc₀, zc₀, zd₀)`
  let xc₀ := a 0; let yc₀ := a 1; let zc₀ := a 2; let zd₀ := a 3
  let vc₀ := xc₀ * zc₀ + yc₀ * zd₀
  simp only [Qa, map_mul, mul_ne_zero_iff, eval_X, hliftU_eval, vcPoly, map_add] at haQ
  obtain ⟨⟨⟨⟨⟨⟨⟨hzc₀, hzd₀⟩, hdk_x⟩, hdk_y⟩, hdk_z⟩, hdk_v⟩, hd0_v⟩, hbot_c_a⟩ := haQ
  let E : Polynomial K := sliceD e vc₀
  have hE_deg : E.natDegree = k := natDegree_sliceD_eq hdk_v
  have hE_ne : E ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hE_deg; omega
  -- Helper: evaluate a 2-var poly at two 4-var polys
  let comp2 (p : MvPolynomial (Fin 2) K) (q0 q1 : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K :=
    aeval ![q0, q1] p
  have hcomp2_eval : ∀ (p : MvPolynomial (Fin 2) K) (q0 q1 : MvPolynomial (Fin 4) K) (b : Fin 4 → K),
      eval b (comp2 p q0 q1) = eval2 p (eval b q0, eval b q1) := by
    intro p q0 q1 b; unfold comp2 eval2
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, aeval_X, eval_X, hp]; fin_cases i <;> simp
  -- Now construct a nonzero polynomial `Qb` in `β = (xd, yd, tc, td)` ensuring ALL nondegeneracy!
  let ex_b : MvPolynomial (Fin 4) K := comp2 e (C xc₀) (X 0)
  let ey_b : MvPolynomial (Fin 4) K := comp2 e (C yc₀) (X 1)
  have hex_b_ne : ex_b ≠ 0 := by
    intro h0
    have hs : sliceD e xc₀ = 0 := Polynomial.funext fun xd ↦ by
      rw [eval_sliceD, Polynomial.eval_zero]
      have := congrArg (eval ![xd, 0, 0, 0]) h0
      simpa [ex_b, hcomp2_eval] using this
    have := natDegree_sliceD_eq hdk_x
    rw [hs, Polynomial.natDegree_zero] at this; omega
  have hey_b_ne : ey_b ≠ 0 := by
    intro h0
    have hs : sliceD e yc₀ = 0 := Polynomial.funext fun yd ↦ by
      rw [eval_sliceD, Polynomial.eval_zero]
      have := congrArg (eval ![0, yd, 0, 0]) h0
      simpa [ey_b, hcomp2_eval] using this
    have := natDegree_sliceD_eq hdk_y
    rw [hs, Polynomial.natDegree_zero] at this; omega
  let topPQ_b : MvPolynomial (Fin 4) K := comp2 (topHomog e) (C zc₀ * X 0) (C zd₀ * X 1)
  have htopPQ_ne : topPQ_b ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_eval_ne_zero (topHomog_ne_zero he_ne)
    intro h0
    have := congrArg (eval ![v 0 / zc₀, v 1 / zd₀, 0, 0]) h0
    rw [hcomp2_eval, map_zero] at this
    simp only [map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, eval2] at this
    rw [mul_div_cancel₀ _ hzc₀, mul_div_cancel₀ _ hzd₀] at this
    have hv_eq : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
    rw [hv_eq] at this
    exact hv this
  let topAB_b : MvPolynomial (Fin 4) K := comp2 (topHomog e) (ex_b * X 2) (ey_b * X 3)
  have htopAB_ne : topAB_b ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_eval_ne_zero (topHomog_ne_zero he_ne)
    obtain ⟨b0, hb0⟩ := exists_eval_ne_zero (mul_ne_zero hex_b_ne hey_b_ne)
    rw [map_mul] at hb0
    have hx_ne : eval b0 ex_b ≠ 0 := left_ne_zero_of_mul hb0
    have hy_ne : eval b0 ey_b ≠ 0 := right_ne_zero_of_mul hb0
    intro h0
    let b1 : Fin 4 → K := ![b0 0, b0 1, v 0 / eval b0 ex_b, v 1 / eval b0 ey_b]
    have hsame_x : eval b1 ex_b = eval b0 ex_b := by simp [ex_b, hcomp2_eval, b1]
    have hsame_y : eval b1 ey_b = eval b0 ey_b := by simp [ey_b, hcomp2_eval, b1]
    have := congrArg (eval b1) h0
    rw [hcomp2_eval, map_zero] at this
    simp only [map_mul, eval_X, hsame_x, hsame_y, b1, Matrix.cons_val,
      mul_div_cancel₀ _ hx_ne, mul_div_cancel₀ _ hy_ne] at this
    exact hv (by simpa [eval2, show ![v 0, v 1] = v from by funext i; fin_cases i <;> rfl] using this)
  let bot_b : MvPolynomial (Fin 4) K := comp2 (botHomog e) (C yc₀) (X 1)
  have hbot_b_ne : bot_b ≠ 0 := by
    intro h0
    have := congrArg (eval ![0, yd_bot, 0, 0]) h0
    rw [hcomp2_eval, map_zero] at this
    apply hbot_c_a
    have hev : ∀ p : MvPolynomial (Fin 2) K,
        eval a (aeval ![X 1, C yd_bot] p) = eval2 p (yc₀, yd_bot) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp [eval2]
      | add p q hp hq => simp [eval2] at hp hq ⊢; rw [hp, hq]
      | mul_X p i hp => fin_cases i <;> simp [eval2] at hp ⊢ <;> simp [hp, yc₀]
    rw [hev]; simpa using this
  let dk_t_b : MvPolynomial (Fin 4) K := liftU dk (X 2)
  have hdk_t_ne : dk_t_b ≠ 0 := hliftU_ne hdk_ne (hsurjX 2)
  -- If minDeg2 e = 0, also require eval2 e (tc, td * ey / e(0,0)) ≠ 0!
  let m0_b : MvPolynomial (Fin 4) K :=
    if hm : minDeg2 e = 0 then
      comp2 e (X 2) (X 3 * ey_b * C (eval2 e (0, 0))⁻¹)
    else 1
  have hm0_b_ne : m0_b ≠ 0 := by
    dsimp only [m0_b]; split_ifs with hm
    · have he00 : eval2 e (0, 0) ≠ 0 := by
        intro h0
        apply hbot_b_ne
        have hbot0 : botHomog e = 0 := by
          unfold botHomog
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          have hs0 := (Finset.mem_filter.mp hs).2; rw [hm] at hs0
          have hs_eq : s = 0 := by ext i; fin_cases i <;> simp <;> omega
          subst hs_eq
          have hc0 : e.coeff 0 = eval2 e (0, 0) := by
            unfold eval2; rw [eval_eq']
            rw [Finset.sum_eq_single 0]
            · simp
            · intro t _ ht0
              have hzero : (∏ i : Fin 2, (![(0 : K), 0] i) ^ t i) = 0 := by
                rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val_fin_one]
                by_cases h0t : t 0 = 0
                · have h1t : t 1 ≠ 0 := fun h1 ↦ ht0 (by ext i; fin_cases i <;> simp [h0t, h1])
                  rw [zero_pow h1t, mul_zero]
                · rw [zero_pow h0t, zero_mul]
              rw [hzero, mul_zero]
            · intro hnot; simp [notMem_support_iff.mp hnot]
          rw [hc0, h0, map_zero]
        simp [bot_b, comp2, hbot0]
      obtain ⟨v, hv⟩ := exists_eval_ne_zero he_ne
      obtain ⟨b0, hb0⟩ := exists_eval_ne_zero hey_b_ne
      intro h0
      let b1 : Fin 4 → K := ![0, b0 1, v 0, v 1 * eval2 e (0, 0) / eval b0 ey_b]
      have hsame_y : eval b1 ey_b = eval b0 ey_b := by simp [ey_b, hcomp2_eval, b1]
      have := congrArg (eval b1) h0
      rw [hcomp2_eval, map_zero] at this
      simp only [map_mul, eval_X, eval_C, hsame_y, b1, Matrix.cons_val] at this
      have harg : v 1 * eval2 e (0, 0) / eval b0 ey_b * eval b0 ey_b * (eval2 e (0, 0))⁻¹ = v 1 := by
        field_simp [hb0, he00]
      rw [harg] at this
      exact hv (by simpa [eval2, show ![v 0, v 1] = v from by funext i; fin_cases i <;> rfl] using this)
    · exact one_ne_zero
  -- If d0 ≠ 0, E has a nonzero root r₀ and we also need N1(r₀) ≠ 0 and N2(E(0)) ≠ 0!
  have hex_extra : ∃ (extra_b : MvPolynomial (Fin 4) K), extra_b ≠ 0 ∧
      ∀ b : Fin 4 → K, eval b extra_b ≠ 0 →
        eval b topPQ_b ≠ 0 → eval b topAB_b ≠ 0 →
        let U : Polynomial K :=
          homogRat e D (b 0 * zc₀) (b 1 * zd₀) *
            (homogRat e D (eval2 e (xc₀, b 0) * b 2) (eval2 e (yc₀, b 1) * b 3)).comp E
        let V : Polynomial K := Polynomial.X ^ D * E ^ D
        ((Polynomial.X ^ 2 ∣ V) ∧ U.eval 0 ≠ 0) ∨
        (U.eval 0 ≠ 0 ∧ V.eval 0 = 0 ∧ ∃ r₀ : K, r₀ ≠ 0 ∧ U.eval r₀ ≠ 0 ∧ V.eval r₀ = 0) := by
    by_cases hd0 : d0 = 0
    · refine ⟨1, one_ne_zero, fun b _ hPQ hAB ↦ Or.inl ⟨?_, ?_⟩⟩
      · have hE0 : E.eval 0 = 0 := by
          have := coeff_sliceD e vc₀ 0
          rw [Polynomial.coeff_zero_eq_eval_zero, show dCoeffPoly e 0 = d0 from rfl, hd0,
            Polynomial.eval_zero] at this
          exact this
        have hXE : Polynomial.X ∣ E := by
          rw [show (Polynomial.X : Polynomial K) = Polynomial.X - Polynomial.C 0 by simp,
            Polynomial.dvd_iff_isRoot]
          exact hE0
        have hX2 : Polynomial.X ^ (D + D) ∣ Polynomial.X ^ D * E ^ D := by
          rw [pow_add]; exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hXE D)
        exact (pow_dvd_pow Polynomial.X (by omega : 2 ≤ D + D)).trans hX2
      · have hE0 : E.eval 0 = 0 := by
          have := coeff_sliceD e vc₀ 0
          rw [Polynomial.coeff_zero_eq_eval_zero, show dCoeffPoly e 0 = d0 from rfl, hd0,
            Polynomial.eval_zero] at this
          exact this
        simp only [Polynomial.eval_mul, Polynomial.eval_comp, hE0, D, eval_homogRat_zero]
        rw [hcomp2_eval] at hPQ hAB
        simp only [map_mul, eval_C, eval_X, ex_b, ey_b, hcomp2_eval] at hPQ hAB
        rw [mul_comm (b 0) zc₀, mul_comm (b 1) zd₀]
        exact mul_ne_zero hPQ hAB
    · have hE0 : E.eval 0 ≠ 0 := by
        dsimp only [d0_part] at hd0_v
        rw [ite_eq_right hd0, hliftU_eval] at hd0_v
        have := coeff_sliceD e vc₀ 0
        rw [Polynomial.coeff_zero_eq_eval_zero] at this
        dsimp only [E]
        rw [this]
        simpa [vc₀, xc₀, yc₀, zc₀, zd₀, d0, vcPoly] using hd0_v
      have hE_deg_ne0 : E.degree ≠ 0 := by
        intro h0
        have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
        omega
      obtain ⟨r₀, hr₀_root⟩ := IsAlgClosed.exists_root E hE_deg_ne0
      have hr₀_eval : E.eval r₀ = 0 := Polynomial.IsRoot.def.mp hr₀_root
      have hr₀_ne : r₀ ≠ 0 := fun h0 ↦ hE0 (h0 ▸ hr₀_eval)
      let N1_r0_b : MvPolynomial (Fin 4) K :=
        comp2 e (C (zc₀ / r₀) * X 0) (C (zd₀ / r₀) * X 1)
      let N2_E0_b : MvPolynomial (Fin 4) K :=
        comp2 e (ex_b * X 2 * C (E.eval 0)⁻¹) (ey_b * X 3 * C (E.eval 0)⁻¹)
      have hN1_ne : N1_r0_b ≠ 0 := by
        obtain ⟨v, hv⟩ := exists_eval_ne_zero he_ne
        intro h0
        have h1 : zc₀ / r₀ ≠ 0 := div_ne_zero hzc₀ hr₀_ne
        have h2 : zd₀ / r₀ ≠ 0 := div_ne_zero hzd₀ hr₀_ne
        have := congrArg (eval ![v 0 / (zc₀ / r₀), v 1 / (zd₀ / r₀), 0, 0]) h0
        rw [hcomp2_eval, map_zero] at this
        simp only [map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_div_cancel₀ _ h1, mul_div_cancel₀ _ h2] at this
        exact hv (by simpa [eval2, show ![v 0, v 1] = v from by funext i; fin_cases i <;> rfl] using this)
      have hN2_ne : N2_E0_b ≠ 0 := by
        obtain ⟨v, hv⟩ := exists_eval_ne_zero he_ne
        obtain ⟨b0, hb0⟩ := exists_eval_ne_zero (mul_ne_zero hex_b_ne hey_b_ne)
        rw [map_mul] at hb0
        have hx_ne : eval b0 ex_b ≠ 0 := left_ne_zero_of_mul hb0
        have hy_ne : eval b0 ey_b ≠ 0 := right_ne_zero_of_mul hb0
        intro h0
        let b1 : Fin 4 → K := ![b0 0, b0 1, v 0 * E.eval 0 / eval b0 ex_b, v 1 * E.eval 0 / eval b0 ey_b]
        have hsame_x : eval b1 ex_b = eval b0 ex_b := by simp [ex_b, hcomp2_eval, b1]
        have hsame_y : eval b1 ey_b = eval b0 ey_b := by simp [ey_b, hcomp2_eval, b1]
        have := congrArg (eval b1) h0
        rw [hcomp2_eval, map_zero] at this
        simp only [map_mul, eval_X, eval_C, hsame_x, hsame_y, b1, Matrix.cons_val] at this
        have ha1 : eval b0 ex_b * (v 0 * E.eval 0 / eval b0 ex_b) * (E.eval 0)⁻¹ = v 0 := by
          field_simp [hx_ne, hE0]
        have ha2 : eval b0 ey_b * (v 1 * E.eval 0 / eval b0 ey_b) * (E.eval 0)⁻¹ = v 1 := by
          field_simp [hy_ne, hE0]
        rw [ha1, ha2] at this
        exact hv (by simpa [eval2, show ![v 0, v 1] = v from by funext i; fin_cases i <;> rfl] using this)
      refine ⟨N1_r0_b * N2_E0_b, mul_ne_zero hN1_ne hN2_ne, fun b h12 hPQ hAB ↦ Or.inr ?_⟩
      rw [map_mul] at h12
      have hN1b : eval b N1_r0_b ≠ 0 := left_ne_zero_of_mul h12
      have hN2b : eval b N2_E0_b ≠ 0 := right_ne_zero_of_mul h12
      rw [hcomp2_eval] at hPQ hAB hN1b hN2b
      simp only [map_mul, eval_C, eval_X, ex_b, ey_b, hcomp2_eval] at hPQ hAB hN1b hN2b
      refine ⟨?_, ?_, r₀, hr₀_ne, ?_, ?_⟩
      · simp only [Polynomial.eval_mul, Polynomial.eval_comp, D, eval_homogRat_zero,
          eval_homogRat le_rfl _ _ (E.eval 0) hE0]
        rw [mul_comm (b 0) zc₀, mul_comm (b 1) zd₀]
        refine mul_ne_zero hPQ (mul_ne_zero (pow_ne_zero e.totalDegree hE0) ?_)
        simpa only [div_eq_mul_inv] using hN2b
      · simp [zero_pow (by omega : D ≠ 0)]
      · simp only [Polynomial.eval_mul, Polynomial.eval_comp, hr₀_eval, D, eval_homogRat_zero,
          eval_homogRat le_rfl _ _ r₀ hr₀_ne]
        refine mul_ne_zero (mul_ne_zero (pow_ne_zero e.totalDegree hr₀_ne) ?_) hAB
        have heq1 : b 0 * zc₀ / r₀ = zc₀ / r₀ * b 0 := by ring
        have heq2 : b 1 * zd₀ / r₀ = zd₀ / r₀ * b 1 := by ring
        rw [heq1, heq2]; exact hN1b
      · simp [hr₀_eval, zero_pow (by omega : D ≠ 0)]
  obtain ⟨extra_b, hextra_ne, Hextra⟩ := hex_extra
  let Qb : MvPolynomial (Fin 4) K :=
    partialEval a Du_s * X 3 * ex_b * ey_b * topPQ_b * topAB_b * bot_b * dk_t_b * m0_b * extra_b
  have hQb_ne : Qb ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hDu_part (X_ne_zero _)) hex_b_ne) hey_b_ne)
      htopPQ_ne) htopAB_ne) hbot_b_ne) hdk_t_ne) hm0_b_ne) hextra_ne
  obtain ⟨b, hbQ⟩ := exists_eval_ne_zero hQb_ne
  simp only [Qb, map_mul, mul_ne_zero_iff, eval_X] at hbQ
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hDu_ab, htd₀⟩, hex₀⟩, hey₀⟩, htopPQ₀⟩, htopAB₀⟩, hbot₀⟩, hdk_t₀⟩, hm0_val⟩, hextra₀⟩ := hbQ
  let xd₀ := b 0; let yd₀ := b 1; let tc₀ := b 2; let td₀ := b 3
  -- Unpack evaluations at b
  have hex₀' : eval2 e (xc₀, xd₀) ≠ 0 := by simpa [ex_b, hcomp2_eval] using hex₀
  have hey₀' : eval2 e (yc₀, yd₀) ≠ 0 := by simpa [ey_b, hcomp2_eval] using hey₀
  have hbot₀' : eval2 (botHomog e) (yc₀, yd₀) ≠ 0 := by simpa [bot_b, hcomp2_eval] using hbot₀
  have hdk_t₀' : (dCoeffPoly e k).eval tc₀ ≠ 0 := by simpa [dk_t_b, hliftU_eval, dk] using hdk_t₀
  have hm0' : minDeg2 e = 0 → eval2 e (tc₀, td₀ * eval2 e (yc₀, yd₀) / eval2 e (0, 0)) ≠ 0 := by
    intro hm
    dsimp only [m0_b] at hm0_val
    rw [dite_eq_left hm, hcomp2_eval] at hm0_val
    simp only [map_mul, eval_X, eval_C, ey_b, hcomp2_eval] at hm0_val
    simpa [div_eq_mul_inv, mul_assoc] using hm0_val
  -- Apply Wronskian multiple-roots lemma to (U, V) at fixed (P₀, Q₀, A₀, B₀, vc₀)!
  let U : Polynomial K :=
    homogRat e D (xd₀ * zc₀) (yd₀ * zd₀) *
      (homogRat e D (eval2 e (xc₀, xd₀) * tc₀) (eval2 e (yc₀, yd₀) * td₀)).comp E
  let V : Polynomial K := Polynomial.X ^ D * E ^ D
  have hV_ne : V ≠ 0 := mul_ne_zero (pow_ne_zero D Polynomial.X_ne_zero) (pow_ne_zero D hE_ne)
  have hpoles := Hextra b hextra₀ htopPQ₀ htopAB₀
  obtain ⟨Bad_lam, hBad_lam⟩ :=
    exists_two_roots_sub_smul_general hV_ne hpoles ({0} ∪ E.roots.toFinset)
  -- Apply homothety degree theorem + finite-zeros theorem along γ(t)!
  obtain ⟨hDen_ne, hDen_lt_Num, hlam_eval⟩ :=
    homothety_lam_deg_gt hk hzd₀ htd₀ hey₀' hbot₀' hdk_z hdk_t₀' hm0'
  obtain ⟨Avoid_lam, hAvoid_lam⟩ := finite_preimage_of_deg_gt hDen_ne hDen_lt_Num Bad_lam
  -- Build the rational parameterization N_i(t) / Q(t) of the homothety curve γ(t) on Fin 4 × Fin 2!
  let Qy : Polynomial K := homogRat e D yc₀ yd₀
  let Q_cur : Polynomial K := Polynomial.X * Qy
  let N_cur : Fin 4 × Fin 2 → Polynomial K := fun p ↦ match p with
    | (0, 0) => Polynomial.C xc₀ * Q_cur
    | (0, 1) => Polynomial.C xd₀ * Q_cur
    | (1, 0) => Polynomial.C yc₀ * Qy
    | (1, 1) => Polynomial.C yd₀ * Qy
    | (2, 0) => Polynomial.C zc₀ * Q_cur
    | (2, 1) => Polynomial.C zd₀ * Polynomial.X * Q_cur
    | (3, 0) => Polynomial.C tc₀ * Q_cur
    | (3, 1) => Polynomial.C (td₀ * eval2 e (yc₀, yd₀)) * Polynomial.X ^ (D + 1)
  have hQy_1 : Qy.eval 1 ≠ 0 := by
    rw [eval_homogRat le_rfl yc₀ yd₀ 1 one_ne_zero]; simpa using hey₀'
  have hQ_cur_1 : Q_cur.eval 1 ≠ 0 := by
    simp [Q_cur, hQy_1]
  have hpt_1 : (fun i ↦ (N_cur i).eval 1 / Q_cur.eval 1) = Sum.elim a b ∘ splitEquiv.symm := by
    funext ⟨i, j⟩
    have hQy_1' : Qy.eval 1 = eval2 e (yc₀, yd₀) := by
      rw [eval_homogRat le_rfl yc₀ yd₀ 1 one_ne_zero]; simp
    have hQc_1 : Q_cur.eval 1 = eval2 e (yc₀, yd₀) := by
      simp only [Q_cur, Polynomial.eval_mul, Polynomial.eval_X, one_mul, hQy_1']
    fin_cases i <;> fin_cases j <;>
      simp only [N_cur, splitEquiv, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow, one_pow, mul_one, hQc_1, hQy_1', Function.comp_apply,
        Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr] <;>
      exact mul_div_cancel_right₀ _ hey₀'
  have hDu_1 : eval (fun i ↦ (N_cur i).eval 1 / Q_cur.eval 1) Du ≠ 0 := by
    rw [hpt_1]
    have h1 := eval_partialEval a b Du_s
    rw [h1] at hDu_ab
    simpa [Du_s, eval_rename] using hDu_ab
  obtain ⟨Avoid_Du, hAvoid_Du⟩ := eval_mvPoly_div_finite_zeros Du N_cur Q_cur 1 hQ_cur_1 hDu_1
  -- Pick t₁ outside {0} ∪ Avoid_lam ∪ Avoid_Du!
  obtain ⟨t₁, ht₁⟩ := Infinite.exists_notMem_finset ({0} ∪ Avoid_lam ∪ Avoid_Du)
  have ht₁_0 : t₁ ≠ 0 := fun h ↦ ht₁ (by simp [h])
  have ht₁_lam : t₁ ∉ Avoid_lam := fun h ↦ ht₁ (by simp [h])
  have ht₁_Du : t₁ ∉ Avoid_Du := fun h ↦ ht₁ (by simp [h])
  obtain ⟨hDen_t1, hlam_not_bad⟩ := hAvoid_lam t₁ ht₁_lam
  obtain ⟨hQ_cur_t1, hDu_t1⟩ := hAvoid_Du t₁ ht₁_Du
  have hQy_t1 : Qy.eval t₁ ≠ 0 := by
    simp only [Q_cur, Polynomial.eval_mul, Polynomial.eval_X] at hQ_cur_t1
    exact right_ne_zero_of_mul hQ_cur_t1
  let x₁ : Fin 4 × Fin 2 → K := fun i ↦ (N_cur i).eval t₁ / Q_cur.eval t₁
  have hlam_eq :
      eval2 e (x₁ (2, 0), x₁ (2, 1)) * eval2 e (x₁ (3, 0), x₁ (3, 1)) =
        (((sliceD e zc₀).comp (Polynomial.C zd₀ * Polynomial.X)) *
          (∑ j ∈ Finset.range (k + 1),
            Polynomial.C ((sliceD e tc₀).coeff j) *
              (Polynomial.C (td₀ * eval2 e (yc₀, yd₀)) * Polynomial.X ^ D) ^ j * Qy ^ (k - j))).eval t₁ /
          (Qy ^ k).eval t₁ := by
    rw [hlam_eval t₁ ht₁_0 hQy_t1]
    have hx20 : x₁ (2, 0) = zc₀ := by simp [x₁, N_cur, mul_div_cancel_right₀ _ hQ_cur_t1]
    have hx21 : x₁ (2, 1) = t₁ * zd₀ := by
      simp only [x₁, N_cur, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [mul_div_cancel_right₀ _ hQ_cur_t1, mul_comm]
    have hx30 : x₁ (3, 0) = tc₀ := by simp [x₁, N_cur, mul_div_cancel_right₀ _ hQ_cur_t1]
    have hx31 : x₁ (3, 1) = td₀ * eval2 e (yc₀, yd₀) / eval2 e (yc₀ / t₁, yd₀ / t₁) := by
      have hQy_ev : Qy.eval t₁ = t₁ ^ D * eval2 e (yc₀ / t₁, yd₀ / t₁) :=
        eval_homogRat le_rfl yc₀ yd₀ t₁ ht₁_0
      have heyt1 : eval2 e (yc₀ / t₁, yd₀ / t₁) ≠ 0 :=
        fun h0 ↦ hQy_t1 (by rw [hQy_ev, h0, mul_zero])
      simp only [x₁, N_cur, Q_cur, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, hQy_ev, pow_succ]
      field_simp [ht₁_0, heyt1]
    rw [hx20, hx21, hx30, hx31]
  rw [← hlam_eq] at hlam_not_bad
  obtain ⟨r₁, r₂, hr12_ne, hr1S, hr2S, hroot1, hroot2, -, -⟩ := hBad_lam _ hlam_not_bad
  -- Verify that x₁ has the EXACT SAME (P₀, Q₀, A₀, B₀, vc₀)!
  have hx1_coords :
      x₁ (0, 0) = xc₀ ∧ x₁ (0, 1) = xd₀ ∧ x₁ (1, 0) = yc₀ / t₁ ∧ x₁ (1, 1) = yd₀ / t₁ ∧
      x₁ (2, 0) = zc₀ ∧ x₁ (2, 1) = t₁ * zd₀ ∧ x₁ (3, 0) = tc₀ ∧
      x₁ (3, 1) = td₀ * eval2 e (yc₀, yd₀) / eval2 e (yc₀ / t₁, yd₀ / t₁) := by
    have hQy_ev : Qy.eval t₁ = t₁ ^ D * eval2 e (yc₀ / t₁, yd₀ / t₁) :=
      eval_homogRat le_rfl yc₀ yd₀ t₁ ht₁_0
    have heyt1 : eval2 e (yc₀ / t₁, yd₀ / t₁) ≠ 0 :=
      fun h0 ↦ hQy_t1 (by rw [hQy_ev, h0, mul_zero])
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [x₁, N_cur, mul_div_cancel_right₀ _ hQ_cur_t1]
    · simp [x₁, N_cur, mul_div_cancel_right₀ _ hQ_cur_t1]
    · simp only [x₁, N_cur, Q_cur, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      field_simp [ht₁_0, hQy_t1]
    · simp only [x₁, N_cur, Q_cur, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      field_simp [ht₁_0, hQy_t1]
    · simp [x₁, N_cur, mul_div_cancel_right₀ _ hQ_cur_t1]
    · simp only [x₁, N_cur, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [mul_div_cancel_right₀ _ hQ_cur_t1, mul_comm]
    · simp [x₁, N_cur, mul_div_cancel_right₀ _ hQ_cur_t1]
    · simp only [x₁, N_cur, Q_cur, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, hQy_ev, pow_succ]
      field_simp [ht₁_0, heyt1]
  have hinv_PQ : x₁ (0, 1) * x₁ (2, 0) = xd₀ * zc₀ ∧ x₁ (1, 1) * x₁ (2, 1) = yd₀ * zd₀ := by
    rw [hx1_coords.2.1, hx1_coords.2.2.2.1, hx1_coords.2.2.2.2.1, hx1_coords.2.2.2.2.2.1]
    exact ⟨rfl, by field_simp [ht₁_0]⟩
  have hinv_vc : x₁ (0, 0) * x₁ (2, 0) + x₁ (1, 0) * x₁ (2, 1) = vc₀ := by
    rw [hx1_coords.1, hx1_coords.2.2.1, hx1_coords.2.2.2.2.1, hx1_coords.2.2.2.2.2.1]
    simp only [vc₀]; field_simp [ht₁_0]
  have hinv_AB : eval2 e (x₁ (0, 0), x₁ (0, 1)) * x₁ (3, 0) = eval2 e (xc₀, xd₀) * tc₀ ∧
      eval2 e (x₁ (1, 0), x₁ (1, 1)) * x₁ (3, 1) = eval2 e (yc₀, yd₀) * td₀ := by
    have hQy_ev : Qy.eval t₁ = t₁ ^ D * eval2 e (yc₀ / t₁, yd₀ / t₁) :=
      eval_homogRat le_rfl yc₀ yd₀ t₁ ht₁_0
    have heyt1 : eval2 e (yc₀ / t₁, yd₀ / t₁) ≠ 0 :=
      fun h0 ↦ hQy_t1 (by rw [hQy_ev, h0, mul_zero])
    rw [hx1_coords.1, hx1_coords.2.1, hx1_coords.2.2.1, hx1_coords.2.2.2.1,
      hx1_coords.2.2.2.2.2.2.1, hx1_coords.2.2.2.2.2.2.2]
    exact ⟨rfl, by field_simp [heyt1]⟩
  have hr1_ne0 : r₁ ≠ 0 := fun h ↦ hr1S (by simp [h])
  have hr2_ne0 : r₂ ≠ 0 := fun h ↦ hr2S (by simp [h])
  have hEr1 : E.eval r₁ ≠ 0 := fun h0 ↦ hr1S (Finset.mem_union_right _
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hE_ne).mpr h0)))
  have hEr2 : E.eval r₂ ≠ 0 := fun h0 ↦ hr2S (Finset.mem_union_right _
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hE_ne).mpr h0)))
  dsimp only [U, V, D] at hroot1 hroot2
  rw [← hinv_PQ.1, ← hinv_PQ.2, ← hinv_AB.1, ← hinv_AB.2, show E = sliceD e vc₀ from rfl,
    ← hinv_vc] at hroot1 hroot2
  rw [show E = sliceD e vc₀ from rfl, ← hinv_vc] at hEr1 hEr2
  obtain ⟨q₁', hq1v, hq1⟩ := mk_a1LowerTri_sol hr1_ne0 hEr1 hroot1
  obtain ⟨q₂', hq2v, hq2⟩ := mk_a1LowerTri_sol hr2_ne0 hEr2 hroot2
  have huniq_x1 := Hu x₁ hDu_t1
  have heq1 := (huniq_x1 q₁').mp hq1
  have heq2 := (huniq_x1 q₂').mp hq2
  exact hr12_ne (hq1v.symm.trans (congrArg (fun t : Quadruple (K × K) ↦ t.2.1.2)
    (heq1.trans heq2.symm)) |>.trans hq2v)

/-- **COMPLETE arbitrary-degree no-go for `[[1, 0, 0], [c, d, 0], [0, 0, e(c, d)]]`:**
over every algebraically closed field of characteristic zero, NO polynomial `e ∈ K[c, d]` of ANY
degree yields a two-sided birational family `A(c, d) = [[1, 0, 0], [c, d, 0], [0, 0, e(c, d)]]`. -/
theorem a1LowerTri_poly_not_birational [IsAlgClosed K] [CharZero K]
    (e : MvPolynomial (Fin 2) K)
    (R R' : Quadruple (K × K) → Quadruple (K × K))
    (huniq : Generically fun x : Fin 4 × Fin 2 → K ↦
      ∀ q' : Quadruple (K × K),
        LocalEquation4 (a1LowerTriBlock (eval2 e))
          ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))) q' ↔
          q' = R ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))))
    (hinv : Generically fun x : Fin 4 × Fin 2 → K ↦
      ∀ q : Quadruple (K × K),
        LocalEquation4 (a1LowerTriBlock (eval2 e)) q
          ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1))) ↔
          q = R' ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1)))) :
    False := by
  by_cases hk : 1 ≤ e.degreeOf 1
  · exact a1LowerTri_dep_d_not_generically_unique e hk R huniq
  · have hdeg0 : e.degreeOf 1 = 0 := by omega
    -- e depends only on X 0, so eval2 e l = (dCoeffPoly e 0).eval l.1!
    let f : Polynomial K := dCoeffPoly e 0
    have hfeq : eval2 e = fun l ↦ f.eval l.1 := by
      funext ⟨c, d⟩
      rw [← eval_sliceD]
      have hsd : sliceD e c = Polynomial.C (f.eval c) := by
        ext j
        rw [coeff_sliceD]
        cases j with
        | zero => simp [f]
        | succ j' =>
          rw [dCoeffPoly_eq_zero_of_gt e (by omega), Polynomial.eval_zero, Polynomial.coeff_C_succ]
      rw [hsd, Polynomial.eval_C]
    rw [hfeq] at huniq hinv
    by_cases hconst : ∃ c₀ : K, f = Polynomial.C c₀
    · obtain ⟨c₀, hf_eq⟩ := hconst
      rw [hf_eq] at huniq
      have hfc : (fun l : K × K ↦ (Polynomial.C c₀).eval l.1) = fun _ ↦ c₀ := by funext _; simp
      rw [hfc] at huniq
      have hne0 : (X (1, 1) * X (2, 1) : MvPolynomial (Fin 4 × Fin 2) K) ≠ 0 :=
        mul_ne_zero (X_ne_zero _) (X_ne_zero _)
      obtain ⟨D, hD, H⟩ := huniq.and ⟨X (1, 1) * X (2, 1), hne0, fun x hx ↦ hx⟩
      obtain ⟨x, hx⟩ := exists_eval_ne_zero hD
      obtain ⟨hux, hyz⟩ := H x hx
      let q := ((x (0, 0), x (0, 1)), (x (1, 0), x (1, 1)), (x (2, 0), x (2, 1)), (x (3, 0), x (3, 1)))
      have hsol : LocalEquation4 (a1LowerTriBlock (fun _ ↦ c₀)) q (R q) := (hux (R q)).mpr rfl
      have hv2_ne : (R q).2.1.2 ≠ 0 := by
        rw [a1LowerTri_localEquation4_iff] at hsol
        intro h0
        have hmul := hsol.2.2.2.1
        rw [h0, zero_mul] at hmul
        exact hyz (by simpa [q] using hmul.symm)
      have hsol2 := a1LowerTri_const_e_scaling c₀ hsol (lam := (2 : K)) (by norm_num)
      have heq := (hux _).mp hsol2
      have hv2_eq : 2 * (R q).2.1.2 = (R q).2.1.2 :=
        congrArg (fun t : Quadruple (K × K) ↦ t.2.1.2) heq
      exact hv2_ne (by linear_combination hv2_eq)
    · exact a1LowerTri_indep_d_not_surjective f hconst (hinv.mono fun x hx ↦ ⟨R' _, (hx _).mpr rfl⟩)

end A1LowerTriPoly

/-! ### Part 3: Arbitrary-degree polynomial no-go for `[[1, b, 0], [c, d, 0], [0, 0, e(b, c, d)]]` -/

section A1FullPoly

variable {K : Type*} [Field K]

/-- Evaluate `e : MvPolynomial (Fin 3) K` at `(b, c, d) : K × K × K`. -/
noncomputable def eval3 (e : MvPolynomial (Fin 3) K) (p : K × K × K) : K :=
  eval ![p.1, p.2.1, p.2.2] e

/-- The 3-parameter `ShapeA` block `[[1, b, 0], [c, d, 0], [0, 0, e(b, c, d)]]`. -/
noncomputable def a1FullBlock (e : MvPolynomial (Fin 3) K) (l : K × K × K) :
    Matrix (Fin 3) (Fin 3) K :=
  !![1, l.1, 0; l.2.1, l.2.2, 0; 0, 0, eval3 e l]

theorem a1FullBlock_isShapeA (e : MvPolynomial (Fin 3) K) (l : K × K × K) :
    IsShapeA (a1FullBlock e l) := by
  simp [IsShapeA, a1FullBlock]

/-- Denominator and numerator of the unique first-slot output `b_u` of `LocalEquation a1Full2`. -/
def a1FullBuDen (x y z : K × K × K) : K :=
  let (bx, cx, dx) := x; let (by_, cy, dy) := y; let (bz, cz, dz) := z
  (bx * cy * dz + cz * dx) * (by_ * (bz * cy + cx) - bz * dy) + dy * dz * (dx - bx * cx)

def a1FullBuNum (x y z : K × K × K) : K :=
  let (bx, cx, dx) := x; let (by_, cy, dy) := y; let (_, cz, dz) := z
  (dx - bx * cx) * (bx * dy * dz - by_ * (bx * cy * dz + cz * dx))

/-- Uniqueness of the first output slot `u` in `LocalEquation a1Full2 (x, y, z) (u, v, w)`
whenever `dy * dz ≠ 0` and `a1FullBuDen x y z ≠ 0`. -/
theorem a1Full_u_unique {x y z u v w : K × K × K}
    (h : LocalEquation a1Full2 (x, y, z) (u, v, w))
    (hdy : y.2.2 ≠ 0) (hdz : z.2.2 ≠ 0) (hden : a1FullBuDen x y z ≠ 0) :
    u.1 = a1FullBuNum x y z / a1FullBuDen x y z ∧
    u.2.1 = z.1 * y.2.1 + x.2.1 ∧
    u.2.2 = (x.2.2 - x.1 * x.2.1) + u.1 * u.2.1 := by
  have hdet := a1Full_det_conserved h
  simp only [a1Full2, Matrix.det_fin_two_of] at hdet
  have e := fun i j ↦ congrFun (congrFun h i) j
  have h01 := e 0 1; have h02 := e 0 2; have h10 := e 1 0
  have h12 := e 1 2; have h21 := e 2 1; have h22 := e 2 2
  simp [emb12, emb13, emb23, a1Full2] at h01 h02 h10 h12 h21 h22
  have hcu : u.2.1 = z.1 * y.2.1 + x.2.1 := by linear_combination h10
  have hdu : u.2.2 = (x.2.2 - x.1 * x.2.1) + u.1 * u.2.1 := by linear_combination hdet
  have hdv : v.2.2 ≠ 0 := fun h0 ↦ mul_ne_zero hdy hdz (by rw [h0, zero_mul] at h22; linear_combination -h22)
  have hlin : v.2.2 * (a1FullBuDen x y z * u.1 - a1FullBuNum x y z) = 0 := by
    rcases x with ⟨bx, cx, dx⟩; rcases y with ⟨by_, cy, dy⟩; rcases z with ⟨bz, cz, dz⟩
    rcases u with ⟨bu, cu, du⟩; rcases v with ⟨bv, cv, dv⟩; rcases w with ⟨bw, cw, dw⟩
    dsimp only [a1FullBuDen, a1FullBuNum] at *
    have hdu' : du = (dx - bx * cx) + bu * cu := hdu
    have hcu' : cu = bz * cy + cx := hcu
    simp only [hdu', hcu'] at h01 h02 h12 h21 h22 ⊢
    linear_combination
      (bx * cy * dz + cz * dx) * (bu * (dv * h12 - bv * (bz * cy + cx) * h22) -
        ((dx - bx * cx) + bu * (bz * cy + cx)) * (dv * h02 - bv * h22)) +
      (dy * dz) * (dx - bx * cx) * (dv * h01 - bv * h21)
  have hbu_eq : a1FullBuDen x y z * u.1 = a1FullBuNum x y z :=
    sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left hdv)
  exact ⟨eq_div_of_mul_eq hden (by rw [mul_comm]; exact hbu_eq), hcu, hdu⟩

/-- Explicit `(y, z, v, w)` solving `LocalEquation a1Full2 (x, y, z) (u, v, w)` for ANY `x` and
ANY target `u` with the same determinant (`du = dx - bx*cx + bu*cu`, `bx ≠ 0`, `du ≠ 0`). -/
theorem a1Full_exists_yz_for_target {bx cx dx bu cu : K} (hbx : bx ≠ 0)
    (hdu : dx - bx * cx + bu * cu ≠ 0) :
    let du := dx - bx * cx + bu * cu
    let bv := (bx - bu) / bx
    let bw := (cu - cx - bv * cu) / du
    let by_ := bu * bw + bv
    LocalEquation a1Full2 ((bx, cx, dx), (by_, 1, 1), (cu - cx, 0, 1))
      ((bu, cu, du), (bv, 1, 1), (bw, bx, 1)) ∧
    a1FullBuDen (bx, cx, dx) (by_, 1, 1) (cu - cx, 0, 1) = dx * (dx - bx * cx) / du := by
  intro du bv bw by_
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [emb12, emb13, emb23, a1Full2, du, bv, bw, by_] <;>
      field_simp [hbx, hdu] <;> ring
  · simp only [a1FullBuDen, du, bv, bw, by_]
    field_simp [hbx, hdu]; ring

/-- **Step 1 for `[[1, b, 0], [c, d, 0], [0, 0, e(b, c, d)]]`:**
over any infinite field `K`, generic existence of outputs forces `e(b, c, d) = f(d - b c)` for a
univariate polynomial `f : Polynomial K`! -/
theorem a1Full_e_eq_det_poly [Infinite K] (e : MvPolynomial (Fin 3) K)
    (hout : Generically fun x : Fin 4 × Fin 3 → K ↦
      ∃ q' : Quadruple (K × K × K),
        LocalEquation4 (a1FullBlock e)
          ((x (0, 0), x (0, 1), x (0, 2)), (x (1, 0), x (1, 1), x (1, 2)),
           (x (2, 0), x (2, 1), x (2, 2)), (x (3, 0), x (3, 1), x (3, 2))) q') :
    ∃ f : Polynomial K, ∀ l : K × K × K, eval3 e l = f.eval (l.2.2 - l.1 * l.2.1) := by
  -- First prove: for ALL (x, y, z) with dy * dz * a1FullBuDen x y z ≠ 0,
  -- eval3 e (bu, cu, du) = eval3 e x!
  let bxP : MvPolynomial (Fin 4 × Fin 3) K := X (0, 0)
  let cxP : MvPolynomial (Fin 4 × Fin 3) K := X (0, 1)
  let dxP : MvPolynomial (Fin 4 × Fin 3) K := X (0, 2)
  let byP : MvPolynomial (Fin 4 × Fin 3) K := X (1, 0)
  let cyP : MvPolynomial (Fin 4 × Fin 3) K := X (1, 1)
  let dyP : MvPolynomial (Fin 4 × Fin 3) K := X (1, 2)
  let bzP : MvPolynomial (Fin 4 × Fin 3) K := X (2, 0)
  let czP : MvPolynomial (Fin 4 × Fin 3) K := X (2, 1)
  let dzP : MvPolynomial (Fin 4 × Fin 3) K := X (2, 2)
  let denP : MvPolynomial (Fin 4 × Fin 3) K :=
    (bxP * cyP * dzP + czP * dxP) * (byP * (bzP * cyP + cxP) - bzP * dyP) +
      dyP * dzP * (dxP - bxP * cxP)
  let numP : MvPolynomial (Fin 4 × Fin 3) K :=
    (dxP - bxP * cxP) * (bxP * dyP * dzP - byP * (bxP * cyP * dzP + czP * dxP))
  let cuP : MvPolynomial (Fin 4 × Fin 3) K := bzP * cyP + cxP
  let duNumP : MvPolynomial (Fin 4 × Fin 3) K := (dxP - bxP * cxP) * denP + numP * cuP
  let D := e.totalDegree
  -- Cleared-denominator polynomial denP^D * (e(numP/denP, cuP, duNumP/denP) - e(bxP, cxP, dxP))
  let diffP : MvPolynomial (Fin 4 × Fin 3) K :=
    (∑ s ∈ e.support,
      C (e.coeff s) * numP ^ (s 0) * (cuP * denP) ^ (s 1) * duNumP ^ (s 2) *
        denP ^ (D - (s 0 + s 1 + s 2))) -
    denP ^ D * aeval ![bxP, cxP, dxP] e
  have hdenP_ne : denP ≠ 0 := by
    intro h0
    let pt : Fin 4 × Fin 3 → K := fun p ↦ ![![0, 0, 1], ![0, 0, 1], ![0, 0, 1], ![0, 0, 1]] p.1 p.2
    have := congrArg (eval pt) h0
    simp [denP, bxP, cxP, dxP, byP, cyP, dyP, bzP, czP, dzP, pt] at this
  have hdiffP_zero : diffP = 0 := by
    refine eq_zero_of_generically_eval_eq_zero ?_
    refine (hout.and ⟨dyP * dzP * denP,
      mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) hdenP_ne, fun x hx ↦ hx⟩).mono ?_
    rintro x ⟨⟨q', hq'⟩, hgood⟩
    simp only [map_mul, mul_ne_zero_iff, eval_X, dyP, dzP] at hgood
    obtain ⟨⟨hdy, hdz⟩, hden⟩ := hgood
    rw [shapeA_localEquation4_iff _ (a1FullBlock_isShapeA e)] at hq'
    obtain ⟨h3, h22, -, -, -, -⟩ := hq'
    have htop : (fun p ↦ topLeft (a1FullBlock e p)) = a1Full2 := by
      funext l; ext i j; fin_cases i <;> fin_cases j <;> simp [topLeft, a1FullBlock, a1Full2]
    rw [htop] at h3
    have hden' : a1FullBuDen (x (0, 0), x (0, 1), x (0, 2))
        (x (1, 0), x (1, 1), x (1, 2)) (x (2, 0), x (2, 1), x (2, 2)) ≠ 0 := by
      simpa [a1FullBuDen, denP, bxP, cxP, dxP, byP, cyP, dyP, bzP, czP, dzP] using hden
    obtain ⟨hbu, hcu, hdu⟩ := a1Full_u_unique h3 hdy hdz hden'
    have heu : eval3 e q'.1 = eval3 e (x (0, 0), x (0, 1), x (0, 2)) := by
      simpa [a1FullBlock] using h22
    -- Show eval x diffP = (eval x denP)^D * (eval3 e q'.1 - eval3 e x0) = 0
    have hden_eq : eval x denP = a1FullBuDen (x (0, 0), x (0, 1), x (0, 2))
        (x (1, 0), x (1, 1), x (1, 2)) (x (2, 0), x (2, 1), x (2, 2)) := by
      simp [denP, a1FullBuDen, bxP, cxP, dxP, byP, cyP, dyP, bzP, czP, dzP]
    have hnum_eq : eval x numP = a1FullBuNum (x (0, 0), x (0, 1), x (0, 2))
        (x (1, 0), x (1, 1), x (1, 2)) (x (2, 0), x (2, 1), x (2, 2)) := by
      simp [numP, a1FullBuNum, bxP, cxP, dxP, byP, cyP, dyP, czP, dzP]
    have hcu_eq : eval x cuP = q'.1.2.1 := by
      simp [cuP, bzP, cyP, cxP, hcu]
    have hdu_eq : eval x duNumP / eval x denP = q'.1.2.2 := by
      rw [hdu, hbu, ← hden_eq, ← hnum_eq, ← hcu_eq]
      simp only [duNumP, map_add, map_mul, map_sub, eval_X, dxP, bxP, cxP]
      field_simp [hden]
    have hbu_eq : eval x numP / eval x denP = q'.1.1 := by rw [hbu, ← hden_eq, ← hnum_eq]
    have heval_x0 : eval x (aeval ![bxP, cxP, dxP] e) = eval3 e (x (0, 0), x (0, 1), x (0, 2)) := by
      unfold eval3
      rw [eval_aeval_eq]
      exact congrArg (fun g ↦ eval g e) (by funext i; fin_cases i <;> simp [bxP, cxP, dxP])
    have hsum_eq : eval x (∑ s ∈ e.support,
        C (e.coeff s) * numP ^ (s 0) * (cuP * denP) ^ (s 1) * duNumP ^ (s 2) *
          denP ^ (D - (s 0 + s 1 + s 2))) = (eval x denP) ^ D * eval3 e q'.1 := by
      rw [map_sum]
      conv_rhs => rw [eval3, eval_eq' ![q'.1.1, q'.1.2.1, q'.1.2.2] e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hle : s 0 + s 1 + s 2 ≤ D := by
        have h1 : (s.sum fun _ n ↦ n) ≤ D :=
          Finset.le_sup (f := fun s : Fin 3 →₀ ℕ ↦ s.sum fun _ n ↦ n) hs
        have h2 : (s.sum fun _ n ↦ n) = s 0 + s 1 + s 2 := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
        omega
      have hprod : (∏ i : Fin 3, (![q'.1.1, q'.1.2.1, q'.1.2.2] i) ^ s i) =
          q'.1.1 ^ s 0 * q'.1.2.1 ^ s 1 * q'.1.2.2 ^ s 2 := by
        rw [Fin.prod_univ_three]; simp [mul_assoc]
      rw [hprod, ← hbu_eq, ← hcu_eq, ← hdu_eq]
      simp only [map_mul, map_pow, eval_C, div_pow]
      have hsplit : (eval x denP) ^ D =
          (eval x denP) ^ (D - (s 0 + s 1 + s 2)) *
            ((eval x denP) ^ s 0 * (eval x denP) ^ s 1 * (eval x denP) ^ s 2) := by
        rw [← pow_add, ← pow_add, ← pow_add, Nat.sub_add_cancel hle]
      rw [hsplit]
      have hd0 : (eval x denP) ^ s 0 ≠ 0 := pow_ne_zero _ hden
      have hd2 : (eval x denP) ^ s 2 ≠ 0 := pow_ne_zero _ hden
      field_simp [hd0, hd2]; ring
    simp only [diffP, map_sub, map_mul, map_pow, hsum_eq, heval_x0, heu, sub_self]
  -- Now define f(T) := e(0, 0, T) and prove eval3 e (b, c, d) = f.eval (d - b*c) for all b, c, d!
  let f : Polynomial K := aeval ![0, 0, Polynomial.X] e
  have hf_eval : ∀ t : K, f.eval t = eval3 e (0, 0, t) := by
    intro t
    have hgen : ∀ p : MvPolynomial (Fin 3) K,
        (aeval (![0, 0, Polynomial.X] : Fin 3 → Polynomial K) p).eval t = eval3 p (0, 0, t) := by
      intro p; unfold eval3
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
      | mul_X p i hp => simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, hp]; fin_cases i <;> simp
    exact hgen e
  refine ⟨f, fun ⟨b, c, d⟩ ↦ ?_⟩
  -- Prove the polynomial P(b, c, d) = e(b, c, d) - f(d - b*c) vanishes identically!
  let P : MvPolynomial (Fin 3) K := e - Polynomial.aeval (X 2 - X 0 * X 1) f
  have hP_eval : ∀ p : K × K × K,
      eval ![p.1, p.2.1, p.2.2] P = eval3 e p - f.eval (p.2.2 - p.1 * p.2.1) := by
    intro ⟨b, c, d⟩
    simp [P, eval3, eval_poly_aeval]
  suffices hP0 : P = 0 by
    have := congrArg (eval ![b, c, d]) hP0
    rw [hP_eval (b, c, d), map_zero] at this
    exact sub_eq_zero.mp this
  refine eq_zero_of_generically_eval_eq_zero
    ⟨X 0 * X 2 * (X 2 - X 0 * X 1), mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) (by
      intro h0; have := congrArg (eval ![0, 0, 1]) h0; simp at this), fun v hv ↦ ?_⟩
  simp only [map_mul, map_sub, eval_X, mul_ne_zero_iff] at hv
  obtain ⟨⟨hbx, hdx⟩, hdet⟩ := hv
  -- Apply a1Full_exists_yz_for_target from x = (v 0, v 1, v 2) to target u = (0, 0, v 2 - v 0 * v 1)!
  obtain ⟨hloc, hden_eq⟩ := a1Full_exists_yz_for_target (bx := v 0) (cx := v 1) (dx := v 2)
    (bu := 0) (cu := 0) hbx (by simpa using hdet)
  have hden_ne : a1FullBuDen (v 0, v 1, v 2)
      (0 * ((0 - v 1 - (v 0 - 0) / v 0 * 0) / (v 2 - v 0 * v 1 + 0 * 0)) + (v 0 - 0) / v 0, 1, 1)
      (0 - v 1, 0, 1) ≠ 0 := by
    rw [hden_eq]
    have : v 2 * (v 2 - v 0 * v 1) / (v 2 - v 0 * v 1 + 0 * 0) = v 2 := by
      simp only [mul_zero, add_zero]; exact mul_div_cancel_right₀ (v 2) hdet
    rw [this]; exact hdx
  obtain ⟨hbu, hcu, hdu⟩ := a1Full_u_unique hloc one_ne_zero one_ne_zero hden_ne
  let xpt : Fin 4 × Fin 3 → K := fun p ↦
    ![![v 0, v 1, v 2],
      ![0 * ((0 - v 1 - (v 0 - 0) / v 0 * 0) / (v 2 - v 0 * v 1 + 0 * 0)) + (v 0 - 0) / v 0, 1, 1],
      ![0 - v 1, 0, 1], ![0, 0, 1]] p.1 p.2
  have hdiff0 := congrArg (eval xpt) hdiffP_zero
  rw [map_zero] at hdiff0
  -- Evaluate diffP at xpt: gives den^D * (eval3 e (0, 0, v 2 - v 0 * v 1) - eval3 e (v 0, v 1, v 2)) = 0!
  have hden_xpt : eval xpt denP ≠ 0 := by
    simpa [denP, a1FullBuDen, bxP, cxP, dxP, byP, cyP, dyP, bzP, czP, dzP, xpt] using hden_ne
  have hbu_xpt : eval xpt numP / eval xpt denP = 0 := by
    have : a1FullBuNum (v 0, v 1, v 2)
        (0 * ((0 - v 1 - (v 0 - 0) / v 0 * 0) / (v 2 - v 0 * v 1 + 0 * 0)) + (v 0 - 0) / v 0, 1, 1)
        (0 - v 1, 0, 1) /
      a1FullBuDen (v 0, v 1, v 2)
        (0 * ((0 - v 1 - (v 0 - 0) / v 0 * 0) / (v 2 - v 0 * v 1 + 0 * 0)) + (v 0 - 0) / v 0, 1, 1)
        (0 - v 1, 0, 1) = 0 := hbu.symm
    have hnum_x : eval xpt numP = a1FullBuNum (v 0, v 1, v 2)
        (0 * ((0 - v 1 - (v 0 - 0) / v 0 * 0) / (v 2 - v 0 * v 1 + 0 * 0)) + (v 0 - 0) / v 0, 1, 1)
        (0 - v 1, 0, 1) := by
      simp [numP, a1FullBuNum, bxP, cxP, dxP, byP, cyP, dyP, czP, dzP, xpt]
    have hden_x : eval xpt denP = a1FullBuDen (v 0, v 1, v 2)
        (0 * ((0 - v 1 - (v 0 - 0) / v 0 * 0) / (v 2 - v 0 * v 1 + 0 * 0)) + (v 0 - 0) / v 0, 1, 1)
        (0 - v 1, 0, 1) := by
      simp [denP, a1FullBuDen, bxP, cxP, dxP, byP, cyP, dyP, bzP, czP, dzP, xpt]
    rw [hnum_x, hden_x]; exact this
  have hcu_xpt : eval xpt cuP = 0 := by
    simp [cuP, bzP, cyP, cxP, xpt]
  have hdu_xpt : eval xpt duNumP / eval xpt denP = v 2 - v 0 * v 1 := by
    have hdu_num : eval xpt duNumP = (v 2 - v 0 * v 1) * eval xpt denP := by
      simp only [duNumP, map_add, map_mul, map_sub, eval_X, dxP, bxP, cxP, hcu_xpt, mul_zero,
        add_zero]
      simp [xpt]
    rw [hdu_num]
    exact mul_div_cancel_right₀ (v 2 - v 0 * v 1) hden_xpt
  have hsum_xpt : eval xpt (∑ s ∈ e.support,
      C (e.coeff s) * numP ^ (s 0) * (cuP * denP) ^ (s 1) * duNumP ^ (s 2) *
        denP ^ (D - (s 0 + s 1 + s 2))) = (eval xpt denP) ^ D * eval3 e (0, 0, v 2 - v 0 * v 1) := by
    rw [map_sum]
    conv_rhs => rw [eval3, eval_eq' ![(0 : K), 0, v 2 - v 0 * v 1] e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hle : s 0 + s 1 + s 2 ≤ D := by
      have h1 : (s.sum fun _ n ↦ n) ≤ D :=
        Finset.le_sup (f := fun s : Fin 3 →₀ ℕ ↦ s.sum fun _ n ↦ n) hs
      have h2 : (s.sum fun _ n ↦ n) = s 0 + s 1 + s 2 := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
      omega
    have hprod : (∏ i : Fin 3, (![(0 : K), 0, v 2 - v 0 * v 1] i) ^ s i) =
        (eval xpt numP / eval xpt denP) ^ s 0 * (eval xpt cuP) ^ s 1 *
          (eval xpt duNumP / eval xpt denP) ^ s 2 := by
      rw [Fin.prod_univ_three, hbu_xpt, hcu_xpt, hdu_xpt]; simp [mul_assoc]
    rw [hprod]
    simp only [map_mul, map_pow, eval_C, div_pow]
    have hsplit : (eval xpt denP) ^ D =
        (eval xpt denP) ^ (D - (s 0 + s 1 + s 2)) *
          ((eval xpt denP) ^ s 0 * (eval xpt denP) ^ s 1 * (eval xpt denP) ^ s 2) := by
      rw [← pow_add, ← pow_add, ← pow_add, Nat.sub_add_cancel hle]
    rw [hsplit]
    have hd0 : (eval xpt denP) ^ s 0 ≠ 0 := pow_ne_zero _ hden_xpt
    have hd2 : (eval xpt denP) ^ s 2 ≠ 0 := pow_ne_zero _ hden_xpt
    field_simp [hd0, hd2]; ring
  have heval_v : eval xpt (aeval ![bxP, cxP, dxP] e) = eval3 e (v 0, v 1, v 2) := by
    unfold eval3
    rw [eval_aeval_eq]
    exact congrArg (fun g ↦ eval g e) (by funext i; fin_cases i <;> simp [bxP, cxP, dxP, xpt])
  simp only [diffP, map_sub, map_mul, map_pow, hsum_xpt, heval_v] at hdiff0
  have hfac : (eval xpt denP) ^ D * (eval3 e (0, 0, v 2 - v 0 * v 1) - eval3 e (v 0, v 1, v 2)) = 0 := by
    linear_combination hdiff0
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero D hden_xpt))
  have hv_eq : eval v P = eval ![v 0, v 1, v 2] P :=
    congrArg (fun g ↦ eval g P) (by funext i; fin_cases i <;> rfl)
  rw [hv_eq, hP_eval (v 0, v 1, v 2), hf_eval, heq, sub_self]

/-- Helper: homogenized univariate `fHom f a (t) = t^{deg f} * f(a / t)`. -/
private noncomputable def fHom (f : Polynomial K) (a : K) : Polynomial K :=
  ∑ i ∈ Finset.range (f.natDegree + 1),
    Polynomial.C (f.coeff i * a ^ i) * Polynomial.X ^ (f.natDegree - i)

private theorem eval_fHom (f : Polynomial K) (a t : K) (ht : t ≠ 0) :
    (fHom f a).eval t = t ^ f.natDegree * f.eval (a / t) := by
  unfold fHom
  rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, div_pow]
  have hsplit : t ^ f.natDegree = t ^ (f.natDegree - i) * t ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hsplit]
  have hti : t ^ i ≠ 0 := pow_ne_zero i ht
  field_simp [hti]

private theorem eval_fHom_zero (f : Polynomial K) (a : K) :
    (fHom f a).eval 0 = f.leadingCoeff * a ^ f.natDegree := by
  unfold fHom
  rw [Polynomial.eval_finsetSum, Finset.sum_eq_single f.natDegree]
  · simp only [Nat.sub_self, pow_zero, mul_one, Polynomial.eval_C, Polynomial.coeff_natDegree]
  · intro i hi hik
    have hpos : f.natDegree - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
    simp [zero_pow hpos]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self f.natDegree)) hnot

/-- Helper: non-constant `f` degree inequality along the determinant homothety curve. -/
private theorem fHom_deg_gt {f : Polynomial K} (hk : 1 ≤ f.natDegree)
    {Dy0 Dz0 Dt0 : K} (hDy0 : Dy0 ≠ 0) (hDz0 : Dz0 ≠ 0) (hDt0 : Dt0 ≠ 0)
    (hfy0' : f.eval Dy0 ≠ 0)
    (hm0_cond : f.eval 0 ≠ 0 → f.eval (Dt0 * f.eval Dy0 / f.eval 0) ≠ 0) :
    let k_f := f.natDegree
    let Qy := fHom f Dy0
    let P_dt := Polynomial.C (Dt0 * f.eval Dy0) * Polynomial.X ^ k_f
    let Nz := f.comp (Polynomial.C Dz0 * Polynomial.X)
    let Ntd := ∑ j ∈ Finset.range (k_f + 1), Polynomial.C (f.coeff j) * P_dt ^ j * Qy ^ (k_f - j)
    (Qy ^ k_f) ≠ 0 ∧ (Qy ^ k_f).natDegree < (Nz * Ntd).natDegree := by
  intro k_f Qy P_dt Nz Ntd
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hk
  have hQy_ne : Qy ≠ 0 := by
    intro h0
    have := eval_fHom f Dy0 1 one_ne_zero
    rw [show fHom f Dy0 = Qy from rfl, h0, Polynomial.eval_zero, one_pow, one_mul, div_one] at this
    exact hfy0' this.symm
  have hDen_ne : Qy ^ k_f ≠ 0 := pow_ne_zero k_f hQy_ne
  let m_f : ℕ := f.support.min' (Polynomial.support_nonempty.mpr hf_ne)
  have hm_le : ∀ i ∈ f.support, m_f ≤ i := fun i hi ↦ Finset.min'_le _ _ hi
  have hm_mem : m_f ∈ f.support := Finset.min'_mem _ _
  have hmf_ne : f.coeff m_f ≠ 0 := Polynomial.mem_support_iff.mp hm_mem
  have hmf_le_k : m_f ≤ k_f := Polynomial.le_natDegree_of_ne_zero hmf_ne
  have hQy_deg : Qy.natDegree = k_f - m_f := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      simp only [Qy, fHom, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hci : f.coeff i = 0
      · simp [hci]
      · have hmi := hm_le i (Polynomial.mem_support_iff.mpr hci)
        have hne : j ≠ k_f - i := by omega
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hne]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      simp only [Qy, fHom, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single m_f]
      · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
        exact mul_ne_zero hmf_ne (pow_ne_zero m_f hDy0)
      · intro i hi him
        have hle : i ≤ k_f := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hne : k_f - m_f ≠ k_f - i := by omega
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hNz_deg : Nz.natDegree = k_f := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ hDz0, mul_one]
  have hNz_ne : Nz ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hNz_deg; omega
  have hPdt_deg : P_dt.natDegree = k_f :=
    Polynomial.natDegree_C_mul_X_pow k_f _ (mul_ne_zero hDt0 hfy0')
  have hNtd_deg : Ntd.natDegree = k_f * k_f := by
    apply le_antisymm
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
      have hjle : j ≤ k_f := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      calc (Polynomial.C (f.coeff j) * P_dt ^ j * Qy ^ (k_f - j)).natDegree
          ≤ (Polynomial.C (f.coeff j) * P_dt ^ j).natDegree + (Qy ^ (k_f - j)).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ (P_dt ^ j).natDegree + (Qy ^ (k_f - j)).natDegree := by
            gcongr; exact Polynomial.natDegree_C_mul_le _ _
        _ = j * k_f + (k_f - j) * (k_f - m_f) := by
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow, hPdt_deg, hQy_deg]
        _ ≤ j * k_f + (k_f - j) * k_f := by gcongr; exact Nat.sub_le k_f m_f
        _ = k_f * k_f := by rw [← add_mul, Nat.add_sub_of_le hjle]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.finsetSum_coeff]
      by_cases hm0 : m_f = 0
      · have hf0_ne : f.eval 0 ≠ 0 := by
          rw [← Polynomial.coeff_zero_eq_eval_zero, ← hm0]; exact hmf_ne
        have hQy_degK : Qy.natDegree = k_f := by rw [hQy_deg, hm0, Nat.sub_zero]
        have hQy_lc : Qy.coeff k_f = f.eval 0 := by
          simp only [Qy, fHom, Polynomial.finsetSum_coeff]
          rw [Finset.sum_eq_single 0]
          · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left (Nat.sub_zero k_f).symm, pow_zero, mul_one,
              Polynomial.coeff_zero_eq_eval_zero]
          · intro i hi hi0
            have hne : k_f ≠ k_f - i := by have := Finset.mem_range.mp hi; omega
            rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hne]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        have hsum_eq :
            ∑ j ∈ Finset.range (k_f + 1),
              (Polynomial.C (f.coeff j) * P_dt ^ j * Qy ^ (k_f - j)).coeff (k_f * k_f) =
            (f.eval 0) ^ k_f * f.eval (Dt0 * f.eval Dy0 / f.eval 0) := by
          conv_rhs => arg 2; rw [Polynomial.eval_eq_sum_range]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjle : j ≤ k_f := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hPpow : P_dt ^ j = Polynomial.C ((Dt0 * f.eval Dy0) ^ j) * Polynomial.X ^ (j * k_f) := by
            simp only [P_dt, mul_pow, ← map_pow, ← pow_mul, mul_comm j k_f]
          rw [hPpow, show Polynomial.C (f.coeff j) *
              (Polynomial.C ((Dt0 * f.eval Dy0) ^ j) * Polynomial.X ^ (j * k_f)) * Qy ^ (k_f - j) =
              Polynomial.C (f.coeff j * (Dt0 * f.eval Dy0) ^ j) *
                (Polynomial.X ^ (j * k_f) * Qy ^ (k_f - j)) by rw [map_mul]; ring]
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
            ite_eq_left (Nat.mul_le_mul_right k_f hjle),
            show k_f * k_f - j * k_f = (k_f - j) * k_f by rw [Nat.sub_mul]]
          have hQpow : (Qy ^ (k_f - j)).coeff ((k_f - j) * k_f) = (f.eval 0) ^ (k_f - j) := by
            have h1 : (Qy ^ (k_f - j)).natDegree = (k_f - j) * k_f := by
              rw [Polynomial.natDegree_pow, hQy_degK]
            rw [← h1, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_pow,
              Polynomial.leadingCoeff, hQy_degK, hQy_lc]
          rw [hQpow]
          have hsplit : (f.eval 0) ^ k_f = (f.eval 0) ^ j * (f.eval 0) ^ (k_f - j) := by
            rw [← pow_add, Nat.add_sub_of_le hjle]
          rw [hsplit, div_pow]
          have hfj : (f.eval 0) ^ j ≠ 0 := pow_ne_zero j hf0_ne
          field_simp [hfj]
        rw [hsum_eq]
        exact mul_ne_zero (pow_ne_zero k_f hf0_ne) (hm0_cond hf0_ne)
      · rw [Finset.sum_eq_single k_f]
        · simp only [Nat.sub_self, pow_zero, mul_one]
          have hPpow : P_dt ^ k_f = Polynomial.C ((Dt0 * f.eval Dy0) ^ k_f) * Polynomial.X ^ (k_f * k_f) := by
            simp only [P_dt, mul_pow, ← map_pow, ← pow_mul]
          rw [hPpow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
          exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf_ne)
            (pow_ne_zero k_f (mul_ne_zero hDt0 hfy0'))
        · intro j hj hjk
          have hjlt : j < k_f := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjk
          have hlt : (Polynomial.C (f.coeff j) * P_dt ^ j * Qy ^ (k_f - j)).natDegree < k_f * k_f := by
            calc (Polynomial.C (f.coeff j) * P_dt ^ j * Qy ^ (k_f - j)).natDegree
                ≤ (Polynomial.C (f.coeff j) * P_dt ^ j).natDegree + (Qy ^ (k_f - j)).natDegree :=
                  Polynomial.natDegree_mul_le
              _ ≤ (P_dt ^ j).natDegree + (Qy ^ (k_f - j)).natDegree := by
                  gcongr; exact Polynomial.natDegree_C_mul_le _ _
              _ = j * k_f + (k_f - j) * (k_f - m_f) := by
                  rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow, hPdt_deg, hQy_deg]
              _ < j * k_f + (k_f - j) * k_f := by
                  have hsub : k_f - m_f < k_f := by omega
                  have := Nat.mul_lt_mul_of_pos_left hsub (by omega : 0 < k_f - j)
                  omega
              _ = k_f * k_f := by rw [← add_mul, Nat.add_sub_of_le (le_of_lt hjlt)]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k_f)) hnot
  have hNtd_ne : Ntd ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hNtd_deg
    have : 1 ≤ k_f * k_f := Nat.mul_pos (by omega) (by omega); omega
  refine ⟨hDen_ne, ?_⟩
  rw [Polynomial.natDegree_pow, hQy_deg, Polynomial.natDegree_mul hNz_ne hNtd_ne, hNz_deg, hNtd_deg]
  have : k_f * (k_f - m_f) ≤ k_f * k_f := Nat.mul_le_mul_left k_f (Nat.sub_le k_f m_f)
  omega

/-- Helper: existence of the extra nonvanishing polynomial for poles of `U / V` when `deg f ≥ 1`. -/
private theorem a1Full_exists_extra [IsAlgClosed K] [CharZero K]
    (f : Polynomial K) (hk : 1 ≤ f.natDegree) :
    let detY : MvPolynomial (Fin 4 × Fin 3) K := X (1, 2) - X (1, 0) * X (1, 1)
    let detZ : MvPolynomial (Fin 4 × Fin 3) K := X (2, 2) - X (2, 0) * X (2, 1)
    let detT : MvPolynomial (Fin 4 × Fin 3) K := X (3, 2) - X (3, 0) * X (3, 1)
    let fyP : MvPolynomial (Fin 4 × Fin 3) K := Polynomial.aeval detY f
    ∃ (ExtraP : MvPolynomial (Fin 4 × Fin 3) K), ExtraP ≠ 0 ∧
      ∀ x : Fin 4 × Fin 3 → K, eval x ExtraP ≠ 0 →
        eval x detY ≠ 0 → eval x detZ ≠ 0 → eval x detT ≠ 0 → eval x fyP ≠ 0 →
        let Dy := eval x detY; let Dz := eval x detZ; let Dt := eval x detT
        let U : Polynomial K := fHom f (Dy * Dz) * (fHom f (f.eval Dy * Dt)).comp f
        let V : Polynomial K := Polynomial.X ^ f.natDegree * f ^ f.natDegree
        (((Polynomial.X ^ 2 ∣ V) ∧ U.eval 0 ≠ 0) ∨
          (U.eval 0 ≠ 0 ∧ V.eval 0 = 0 ∧ ∃ r₀ : K, r₀ ≠ 0 ∧ U.eval r₀ ≠ 0 ∧ V.eval r₀ = 0)) ∧
        (f.eval 0 ≠ 0 → f.eval (Dt * f.eval Dy / f.eval 0) ≠ 0) := by
  intro detY detZ detT fyP
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hk
  have hlc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  by_cases hf0 : f.eval 0 = 0
  · refine ⟨1, one_ne_zero, fun x _ hDy hDz hDt hfy ↦ ⟨Or.inl ⟨?_, ?_⟩, fun h ↦ absurd hf0 h⟩⟩
    · have hXf : Polynomial.X ∣ f := by
        rw [show (Polynomial.X : Polynomial K) = Polynomial.X - Polynomial.C 0 by simp,
          Polynomial.dvd_iff_isRoot]; exact hf0
      exact (pow_dvd_pow Polynomial.X (by omega : 2 ≤ f.natDegree + f.natDegree)).trans
        (by rw [pow_add]; exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hXf f.natDegree))
    · simp only [Polynomial.eval_mul, Polynomial.eval_comp, hf0, eval_fHom_zero]
      have hfy' : f.eval (eval x detY) ≠ 0 := (eval_poly_aeval detY x f) ▸ hfy
      exact mul_ne_zero (mul_ne_zero hlc_ne (pow_ne_zero f.natDegree (mul_ne_zero hDy hDz)))
        (mul_ne_zero hlc_ne (pow_ne_zero f.natDegree (mul_ne_zero hfy' hDt)))
  · have hf_deg_ne0 : f.degree ≠ 0 := by
      intro h0; have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0); omega
    obtain ⟨r₀, hr₀_root⟩ := IsAlgClosed.exists_root f hf_deg_ne0
    have hr₀_eval : f.eval r₀ = 0 := Polynomial.IsRoot.def.mp hr₀_root
    have hr₀_ne : r₀ ≠ 0 := fun h0 ↦ hf0 (h0 ▸ hr₀_eval)
    let P1 : MvPolynomial (Fin 4 × Fin 3) K := Polynomial.aeval (detY * detZ * C r₀⁻¹) f
    let P2 : MvPolynomial (Fin 4 × Fin 3) K := Polynomial.aeval (fyP * detT * C (f.eval 0)⁻¹) f
    have hP1_ne : P1 ≠ 0 := by
      obtain ⟨t0, ht0⟩ : ∃ t0 : K, f.eval t0 ≠ 0 := by
        by_contra hno; push Not at hno
        exact hf_ne (Polynomial.funext fun t ↦ by simp [hno t])
      intro h0
      let pt : Fin 4 × Fin 3 → K := fun p ↦
        if p = (1, 2) then 1 else if p = (2, 2) then t0 * r₀ else 0
      have hdy_pt : eval pt detY = 1 := by simp [detY, pt]
      have hdz_pt : eval pt detZ = t0 * r₀ := by simp [detZ, pt]
      have := congrArg (eval pt) h0
      rw [show P1 = Polynomial.aeval (detY * detZ * C r₀⁻¹) f from rfl,
        eval_poly_aeval, map_mul, map_mul, eval_C, hdy_pt, hdz_pt, one_mul, mul_assoc,
        mul_inv_cancel₀ hr₀_ne, mul_one, map_zero] at this
      exact ht0 this
    have hP2_ne : P2 ≠ 0 := by
      obtain ⟨t0, ht0⟩ : ∃ t0 : K, f.eval t0 ≠ 0 := by
        by_contra hno; push Not at hno
        exact hf_ne (Polynomial.funext fun t ↦ by simp [hno t])
      intro h0
      let pt : Fin 4 × Fin 3 → K := fun p ↦
        if p = (1, 2) then t0 else if p = (3, 2) then t0 * f.eval 0 / f.eval t0 else 0
      have hdy_pt : eval pt detY = t0 := by simp [detY, pt]
      have hdt_pt : eval pt detT = t0 * f.eval 0 / f.eval t0 := by simp [detT, pt]
      have hev_fy : eval pt fyP = f.eval t0 := by
        rw [show fyP = Polynomial.aeval detY f from rfl, eval_poly_aeval, hdy_pt]
      have := congrArg (eval pt) h0
      rw [show P2 = Polynomial.aeval (fyP * detT * C (f.eval 0)⁻¹) f from rfl,
        eval_poly_aeval, map_mul, map_mul, eval_C, hev_fy, hdt_pt, map_zero] at this
      have ha : f.eval t0 * (t0 * f.eval 0 / f.eval t0) * (f.eval 0)⁻¹ = t0 := by
        field_simp [ht0, hf0]
      rw [ha] at this
      exact ht0 this
    refine ⟨P1 * P2, mul_ne_zero hP1_ne hP2_ne, fun x h12 hDy hDz hDt hfy ↦ ?_⟩
    rw [map_mul] at h12
    have hP1x := left_ne_zero_of_mul h12
    have hP2x := right_ne_zero_of_mul h12
    have hfy_eq : eval x fyP = f.eval (eval x detY) := eval_poly_aeval detY x f
    have hfy' : f.eval (eval x detY) ≠ 0 := hfy_eq ▸ hfy
    have hP1x' : f.eval (eval x detY * eval x detZ / r₀) ≠ 0 := by
      have : eval x P1 = f.eval (eval x detY * eval x detZ / r₀) := by
        rw [show P1 = Polynomial.aeval (detY * detZ * C r₀⁻¹) f from rfl,
          eval_poly_aeval, map_mul, map_mul, eval_C, div_eq_mul_inv]
      rwa [← this]
    have hP2x' : f.eval (f.eval (eval x detY) * eval x detT / f.eval 0) ≠ 0 := by
      have : eval x P2 = f.eval (f.eval (eval x detY) * eval x detT / f.eval 0) := by
        rw [show P2 = Polynomial.aeval (fyP * detT * C (f.eval 0)⁻¹) f from rfl,
          eval_poly_aeval, map_mul, map_mul, eval_C, hfy_eq, div_eq_mul_inv]
      rwa [← this]
    refine ⟨Or.inr ⟨?_, ?_, r₀, hr₀_ne, ?_, ?_⟩, fun _ ↦ by rwa [mul_comm (eval x detT)]⟩
    · simp only [Polynomial.eval_mul, Polynomial.eval_comp, eval_fHom_zero,
        eval_fHom f _ (f.eval 0) hf0]
      exact mul_ne_zero (mul_ne_zero hlc_ne (pow_ne_zero f.natDegree (mul_ne_zero hDy hDz)))
        (mul_ne_zero (pow_ne_zero f.natDegree hf0) hP2x')
    · simp [zero_pow (by omega : f.natDegree ≠ 0)]
    · simp only [Polynomial.eval_mul, Polynomial.eval_comp, hr₀_eval, eval_fHom_zero,
        eval_fHom f _ r₀ hr₀_ne]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero f.natDegree hr₀_ne) hP1x')
        (mul_ne_zero hlc_ne (pow_ne_zero f.natDegree (mul_ne_zero hfy' hDt)))
    · simp [hr₀_eval, zero_pow (by omega : f.natDegree ≠ 0)]

/-- Helper: local scaling of `(v, w)` preserves `LocalEquation a1Full2`. -/
private theorem a1Full2_scale {x y z u v w : K × K × K} {lam : K} (hlam : lam ≠ 0)
    (h : LocalEquation a1Full2 (x, y, z) (u, v, w)) :
    LocalEquation a1Full2 (x, y, z)
      (u, (lam * v.1, v.2.1, lam * v.2.2), (w.1, lam⁻¹ * w.2.1, lam⁻¹ * w.2.2)) := by
  ext i j; have hij := congrFun (congrFun h i) j
  fin_cases i <;> fin_cases j <;>
    (simp [emb12, emb13, emb23, a1Full2] at hij ⊢; try (field_simp [hlam]; linear_combination hij))

/-- Helper: non-constant `f` case (`1 ≤ f.natDegree`) of `a1Full_poly_not_generically_unique`. -/
private theorem a1Full_nonconst_f_not_generically_unique [IsAlgClosed K] [CharZero K]
    (e : MvPolynomial (Fin 3) K) (f : Polynomial K)
    (hf : ∀ l : K × K × K, eval3 e l = f.eval (l.2.2 - l.1 * l.2.1))
    (hk : 1 ≤ f.natDegree)
    (R : Quadruple (K × K × K) → Quadruple (K × K × K))
    (huniq : Generically fun x : Fin 4 × Fin 3 → K ↦
      ∀ q' : Quadruple (K × K × K),
        LocalEquation4 (a1FullBlock e)
          ((x (0, 0), x (0, 1), x (0, 2)), (x (1, 0), x (1, 1), x (1, 2)),
           (x (2, 0), x (2, 1), x (2, 2)), (x (3, 0), x (3, 1), x (3, 2))) q' ↔
          q' = R ((x (0, 0), x (0, 1), x (0, 2)), (x (1, 0), x (1, 1), x (1, 2)),
                  (x (2, 0), x (2, 1), x (2, 2)), (x (3, 0), x (3, 1), x (3, 2)))) : False := by
  classical
  obtain ⟨Du, hDu, Hu⟩ := huniq
  let detX : MvPolynomial (Fin 4 × Fin 3) K := X (0, 2) - X (0, 0) * X (0, 1)
  let detY : MvPolynomial (Fin 4 × Fin 3) K := X (1, 2) - X (1, 0) * X (1, 1)
  let detZ : MvPolynomial (Fin 4 × Fin 3) K := X (2, 2) - X (2, 0) * X (2, 1)
  let detT : MvPolynomial (Fin 4 × Fin 3) K := X (3, 2) - X (3, 0) * X (3, 1)
  have hdet_ne : ∀ k : Fin 4, (X (k, 2) - X (k, 0) * X (k, 1) : MvPolynomial (Fin 4 × Fin 3) K) ≠ 0 :=
    fun k h0 ↦ by
      have := congrArg (eval fun p : Fin 4 × Fin 3 ↦ if p = (k, 2) then (1 : K) else 0) h0
      simp at this
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hk
  have hfp_ne : ∀ (k : Fin 4), Polynomial.aeval (X (k, 2) - X (k, 0) * X (k, 1) : MvPolynomial (Fin 4 × Fin 3) K) f ≠ 0 := by
    intro k h0
    obtain ⟨t0, ht0⟩ : ∃ t0 : K, f.eval t0 ≠ 0 := by
      by_contra hno; push Not at hno
      exact hf_ne (Polynomial.funext fun t ↦ by simp [hno t])
    let pt : Fin 4 × Fin 3 → K := fun p ↦ if p = (k, 2) then t0 else 0
    have := congrArg (eval pt) h0
    rw [eval_poly_aeval, map_zero] at this
    have hdk : eval pt (X (k, 2) - X (k, 0) * X (k, 1)) = t0 := by simp [pt]
    rw [hdk] at this; exact ht0 this
  let fxP : MvPolynomial (Fin 4 × Fin 3) K := Polynomial.aeval detX f
  let fyP : MvPolynomial (Fin 4 × Fin 3) K := Polynomial.aeval detY f
  obtain ⟨ExtraP, hExtra_ne, Hextra⟩ := a1Full_exists_extra f hk
  let AllGood : MvPolynomial (Fin 4 × Fin 3) K :=
    Du * detX * detY * detZ * detT * fxP * fyP * ExtraP
  have hAllGood_ne : AllGood ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hDu (hdet_ne 0)) (hdet_ne 1)) (hdet_ne 2)) (hdet_ne 3)) (hfp_ne 0)) (hfp_ne 1))
      hExtra_ne
  obtain ⟨x₀, hx₀⟩ := exists_eval_ne_zero hAllGood_ne
  simp only [AllGood, map_mul, mul_ne_zero_iff] at hx₀
  obtain ⟨⟨⟨⟨⟨⟨⟨hDu0, hDx0⟩, hDy0⟩, hDz0⟩, hDt0⟩, hfx0⟩, hfy0⟩, hExtra0⟩ := hx₀
  let k_f := f.natDegree
  let Dy0 := eval x₀ detY; let Dz0 := eval x₀ detZ; let Dt0 := eval x₀ detT
  have hfy0' : f.eval Dy0 ≠ 0 := (eval_poly_aeval detY x₀ f) ▸ hfy0
  obtain ⟨hpoles, hm0_cond⟩ := Hextra x₀ hExtra0 hDy0 hDz0 hDt0 hfy0
  let U : Polynomial K := fHom f (Dy0 * Dz0) * (fHom f (f.eval Dy0 * Dt0)).comp f
  let V : Polynomial K := Polynomial.X ^ k_f * f ^ k_f
  have hV_ne : V ≠ 0 := mul_ne_zero (pow_ne_zero k_f Polynomial.X_ne_zero) (pow_ne_zero k_f hf_ne)
  obtain ⟨Bad_lam, hBad_lam⟩ :=
    exists_two_roots_sub_smul_general hV_ne hpoles ({0} ∪ f.roots.toFinset)
  let Qy : Polynomial K := fHom f Dy0
  let P_dt : Polynomial K := Polynomial.C (Dt0 * f.eval Dy0) * Polynomial.X ^ k_f
  let Nz : Polynomial K := f.comp (Polynomial.C Dz0 * Polynomial.X)
  let Ntd : Polynomial K :=
    ∑ j ∈ Finset.range (k_f + 1), Polynomial.C (f.coeff j) * P_dt ^ j * Qy ^ (k_f - j)
  let Num : Polynomial K := Nz * Ntd
  let Den : Polynomial K := Qy ^ k_f
  obtain ⟨hDen_ne, hDen_lt_Num⟩ := fHom_deg_gt hk hDy0 hDz0 hDt0 hfy0' hm0_cond
  obtain ⟨Avoid_lam, hAvoid_lam⟩ := finite_preimage_of_deg_gt hDen_ne hDen_lt_Num Bad_lam
  -- Build rational curve γ(s) on Fin 4 × Fin 3 modifying ONLY (1,2), (2,2), (3,2)!
  let Q_cur : Polynomial K := Polynomial.X * Qy
  let N_cur : Fin 4 × Fin 3 → Polynomial K := fun p ↦
    if p = (1, 2) then Polynomial.C (x₀ (1, 0) * x₀ (1, 1)) * Q_cur + Polynomial.C Dy0 * Qy
    else if p = (2, 2) then Polynomial.C (x₀ (2, 0) * x₀ (2, 1)) * Q_cur + Polynomial.C Dz0 * Polynomial.X * Q_cur
    else if p = (3, 2) then Polynomial.C (x₀ (3, 0) * x₀ (3, 1)) * Q_cur +
                  Polynomial.C (Dt0 * f.eval Dy0) * Polynomial.X ^ (k_f + 1)
    else Polynomial.C (x₀ p) * Q_cur
  have hQy_1 : Qy.eval 1 ≠ 0 := by
    rw [eval_fHom f Dy0 1 one_ne_zero]; simpa using hfy0'
  have hQ_cur_1 : Q_cur.eval 1 ≠ 0 := by simp [Q_cur, hQy_1]
  have hpt_1 : (fun i ↦ (N_cur i).eval 1 / Q_cur.eval 1) = x₀ := by
    funext p
    have hQy_1' : Qy.eval 1 = f.eval Dy0 := by rw [eval_fHom f Dy0 1 one_ne_zero]; simp
    have hQc_1 : Q_cur.eval 1 = f.eval Dy0 := by
      simp only [Q_cur, Polynomial.eval_mul, Polynomial.eval_X, one_mul, hQy_1']
    have hDy_eq : Dy0 = x₀ (1, 2) - x₀ (1, 0) * x₀ (1, 1) := by simp [Dy0, detY]
    have hDz_eq : Dz0 = x₀ (2, 2) - x₀ (2, 0) * x₀ (2, 1) := by simp [Dz0, detZ]
    have hDt_eq : Dt0 = x₀ (3, 2) - x₀ (3, 0) * x₀ (3, 1) := by simp [Dt0, detT]
    dsimp only [N_cur]
    split_ifs with h12 h22 h32
    · subst h12
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hQc_1, hQy_1']
      field_simp [hfy0']; rw [hDy_eq]; ring
    · subst h22
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        mul_one, hQc_1]
      field_simp [hfy0']; rw [hDz_eq]; ring
    · subst h32
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, one_pow, mul_one, hQc_1]
      field_simp [hfy0']; rw [hDt_eq]; ring
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, hQc_1]
      exact mul_div_cancel_right₀ _ hfy0'
  have hDu_1 : eval (fun i ↦ (N_cur i).eval 1 / Q_cur.eval 1) (Du * fxP) ≠ 0 := by
    rw [hpt_1, map_mul]; exact mul_ne_zero hDu0 hfx0
  obtain ⟨Avoid_Du, hAvoid_Du⟩ := eval_mvPoly_div_finite_zeros (Du * fxP) N_cur Q_cur 1 hQ_cur_1 hDu_1
  obtain ⟨s₁, hs₁⟩ := Infinite.exists_notMem_finset ({0} ∪ Avoid_lam ∪ Avoid_Du)
  have hs₁_0 : s₁ ≠ 0 := fun h ↦ hs₁ (by simp [h])
  obtain ⟨hDen_s1, hlam_not_bad⟩ := hAvoid_lam s₁ (fun h ↦ hs₁ (by simp [h]))
  obtain ⟨hQ_cur_s1, hDufx_s1⟩ := hAvoid_Du s₁ (fun h ↦ hs₁ (by simp [h]))
  rw [map_mul] at hDufx_s1
  have hDu_s1 : eval (fun i ↦ (N_cur i).eval s₁ / Q_cur.eval s₁) Du ≠ 0 := left_ne_zero_of_mul hDufx_s1
  have hfx_s1 : eval (fun i ↦ (N_cur i).eval s₁ / Q_cur.eval s₁) fxP ≠ 0 := right_ne_zero_of_mul hDufx_s1
  have hQy_s1 : Qy.eval s₁ ≠ 0 := by
    simp only [Q_cur, Polynomial.eval_mul, Polynomial.eval_X] at hQ_cur_s1
    exact right_ne_zero_of_mul hQ_cur_s1
  let x₁ : Fin 4 × Fin 3 → K := fun i ↦ (N_cur i).eval s₁ / Q_cur.eval s₁
  have hx1_other : ∀ p : Fin 4 × Fin 3, p ≠ (1, 2) → p ≠ (2, 2) → p ≠ (3, 2) → x₁ p = x₀ p := by
    intro p h1 h2 h3
    simp only [x₁, N_cur, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
      Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_div_cancel_right₀ _ hQ_cur_s1
  have hQy_ev : Qy.eval s₁ = s₁ ^ k_f * f.eval (Dy0 / s₁) := eval_fHom f Dy0 s₁ hs₁_0
  have hfy_s1_ne : f.eval (Dy0 / s₁) ≠ 0 := fun h0 ↦ hQy_s1 (by rw [hQy_ev, h0, mul_zero])
  have hdetY_s1 : x₁ (1, 2) - x₁ (1, 0) * x₁ (1, 1) = Dy0 / s₁ := by
    rw [hx1_other (1, 0) (by decide) (by decide) (by decide),
      hx1_other (1, 1) (by decide) (by decide) (by decide)]
    have hN12 : N_cur (1, 2) = Polynomial.C (x₀ (1, 0) * x₀ (1, 1)) * Q_cur + Polynomial.C Dy0 * Qy := by
      simp [N_cur]
    simp only [x₁, hN12, Q_cur, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    field_simp [hs₁_0, hQy_s1]; ring
  have hdetZ_s1 : x₁ (2, 2) - x₁ (2, 0) * x₁ (2, 1) = s₁ * Dz0 := by
    rw [hx1_other (2, 0) (by decide) (by decide) (by decide),
      hx1_other (2, 1) (by decide) (by decide) (by decide)]
    have hN22 : N_cur (2, 2) = Polynomial.C (x₀ (2, 0) * x₀ (2, 1)) * Q_cur + Polynomial.C Dz0 * Polynomial.X * Q_cur := by
      simp [N_cur]
    simp only [x₁, hN22, Q_cur, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    field_simp [hs₁_0, hQy_s1]; ring
  have hdetT_s1 : x₁ (3, 2) - x₁ (3, 0) * x₁ (3, 1) = Dt0 * f.eval Dy0 / f.eval (Dy0 / s₁) := by
    rw [hx1_other (3, 0) (by decide) (by decide) (by decide),
      hx1_other (3, 1) (by decide) (by decide) (by decide)]
    have hN32 : N_cur (3, 2) = Polynomial.C (x₀ (3, 0) * x₀ (3, 1)) * Q_cur +
        Polynomial.C (Dt0 * f.eval Dy0) * Polynomial.X ^ (k_f + 1) := by
      simp [N_cur]
    simp only [x₁, hN32, Q_cur, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, hQy_ev, pow_succ]
    field_simp [hs₁_0, hfy_s1_ne]; ring
  have hlam_s1 : Num.eval s₁ / Den.eval s₁ =
      f.eval (x₁ (2, 2) - x₁ (2, 0) * x₁ (2, 1)) * f.eval (x₁ (3, 2) - x₁ (3, 0) * x₁ (3, 1)) := by
    rw [hdetZ_s1, hdetT_s1]
    have hNz_ev : Nz.eval s₁ = f.eval (s₁ * Dz0) := by simp [Nz, mul_comm Dz0 s₁]
    have hPdt_div : P_dt.eval s₁ / Qy.eval s₁ = Dt0 * f.eval Dy0 / f.eval (Dy0 / s₁) := by
      simp only [P_dt, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, hQy_ev]
      have hsk : s₁ ^ k_f ≠ 0 := pow_ne_zero k_f hs₁_0
      field_simp [hsk, hfy_s1_ne]
    have hNtd_ev : Ntd.eval s₁ / (Qy.eval s₁) ^ k_f = f.eval (Dt0 * f.eval Dy0 / f.eval (Dy0 / s₁)) := by
      conv_rhs => rw [← hPdt_div, Polynomial.eval_eq_sum_range]
      simp only [Ntd, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ k_f := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsplit : (Qy.eval s₁) ^ k_f = (Qy.eval s₁) ^ j * (Qy.eval s₁) ^ (k_f - j) := by
        rw [← pow_add, Nat.add_sub_of_le hjle]
      rw [hsplit, div_pow]
      have hqj : (Qy.eval s₁) ^ j ≠ 0 := pow_ne_zero j hQy_s1
      have hqkj : (Qy.eval s₁) ^ (k_f - j) ≠ 0 := pow_ne_zero (k_f - j) hQy_s1
      field_simp [hqj, hqkj]
    simp only [Num, Den, Polynomial.eval_mul, Polynomial.eval_pow]
    rw [mul_div_assoc, hNz_ev, hNtd_ev]
  rw [hlam_s1] at hlam_not_bad
  obtain ⟨r₁, r₂, hr12_ne, hr1S, hr2S, hroot1, hroot2, -, -⟩ := hBad_lam _ hlam_not_bad
  let qx₁ : Quadruple (K × K × K) :=
    ((x₁ (0, 0), x₁ (0, 1), x₁ (0, 2)), (x₁ (1, 0), x₁ (1, 1), x₁ (1, 2)),
     (x₁ (2, 0), x₁ (2, 1), x₁ (2, 2)), (x₁ (3, 0), x₁ (3, 1), x₁ (3, 2)))
  have huniq_s1 := Hu x₁ hDu_s1
  have hbase : LocalEquation4 (a1FullBlock e) qx₁ (R qx₁) := (huniq_s1 (R qx₁)).mpr rfl
  rw [shapeA_localEquation4_iff _ (a1FullBlock_isShapeA e)] at hbase
  obtain ⟨hbase3, -, -, -, -, -⟩ := hbase
  have htop : (fun p ↦ topLeft (a1FullBlock e p)) = a1Full2 := by
    funext l; ext i j; fin_cases i <;> fin_cases j <;> simp [topLeft, a1FullBlock, a1Full2]
  rw [htop] at hbase3
  have hdet_u0 : (R qx₁).1.2.2 - (R qx₁).1.1 * (R qx₁).1.2.1 =
      x₁ (0, 2) - x₁ (0, 0) * x₁ (0, 1) := by
    have := a1Full_det_conserved hbase3
    simpa [a1Full2, Matrix.det_fin_two_of, qx₁] using this
  have hdet_vw : ((R qx₁).2.1.2.2 - (R qx₁).2.1.1 * (R qx₁).2.1.2.1) *
      ((R qx₁).2.2.1.2.2 - (R qx₁).2.2.1.1 * (R qx₁).2.2.1.2.1) = Dy0 * Dz0 := by
    have hdetM := congrArg Matrix.det hbase3
    simp only [Matrix.det_mul] at hdetM
    simp only [emb12, emb13, emb23, a1Full2, Matrix.det_fin_three, qx₁,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_one, one_mul, mul_zero, zero_mul, add_zero, sub_zero] at hdetM
    have hDx1_ne : x₁ (0, 2) - x₁ (0, 0) * x₁ (0, 1) ≠ 0 := by
      rw [hx1_other (0, 0) (by decide) (by decide) (by decide),
        hx1_other (0, 1) (by decide) (by decide) (by decide),
        hx1_other (0, 2) (by decide) (by decide) (by decide)]
      simpa [detX] using hDx0
    have hmul_eq : (x₁ (0, 2) - x₁ (0, 0) * x₁ (0, 1)) *
        (((R qx₁).2.1.2.2 - (R qx₁).2.1.1 * (R qx₁).2.1.2.1) *
          ((R qx₁).2.2.1.2.2 - (R qx₁).2.2.1.1 * (R qx₁).2.2.1.2.1) -
          (x₁ (1, 2) - x₁ (1, 0) * x₁ (1, 1)) * (x₁ (2, 2) - x₁ (2, 0) * x₁ (2, 1))) = 0 := by
      rw [hdet_u0] at hdetM; linear_combination hdetM
    have heq := sub_eq_zero.mp ((mul_eq_zero.mp hmul_eq).resolve_left hDx1_ne)
    rw [heq, hdetY_s1, hdetZ_s1]; field_simp [hs₁_0]
  set Dv0 := (R qx₁).2.1.2.2 - (R qx₁).2.1.1 * (R qx₁).2.1.2.1
  set Dw0 := (R qx₁).2.2.1.2.2 - (R qx₁).2.2.1.1 * (R qx₁).2.2.1.2.1
  have hDv0_ne : Dv0 ≠ 0 := left_ne_zero_of_mul (by rw [hdet_vw]; exact mul_ne_zero hDy0 hDz0)
  have hfx1_ne : f.eval (x₁ (0, 2) - x₁ (0, 0) * x₁ (0, 1)) ≠ 0 := by
    have := eval_poly_aeval detX x₁ f
    simp only [detX, map_sub, map_mul, eval_X] at this
    exact this ▸ hfx_s1
  have mk_sol : ∀ r : K, r ≠ 0 → f.eval r ≠ 0 →
      (U - Polynomial.C (f.eval (x₁ (2, 2) - x₁ (2, 0) * x₁ (2, 1)) *
        f.eval (x₁ (3, 2) - x₁ (3, 0) * x₁ (3, 1))) * V).eval r = 0 →
      ∃ q' : Quadruple (K × K × K),
        (q'.2.1.2.2 - q'.2.1.1 * q'.2.1.2.1) = r ∧ LocalEquation4 (a1FullBlock e) qx₁ q' := by
    intro r hr hfr hrt
    let lam := r / Dv0
    have hlam : lam ≠ 0 := div_ne_zero hr hDv0_ne
    let u := (R qx₁).1
    let v : K × K × K := (lam * (R qx₁).2.1.1, (R qx₁).2.1.2.1, lam * (R qx₁).2.1.2.2)
    let w : K × K × K := ((R qx₁).2.2.1.1, lam⁻¹ * (R qx₁).2.2.1.2.1, lam⁻¹ * (R qx₁).2.2.1.2.2)
    have hdet_v : v.2.2 - v.1 * v.2.1 = r := by
      simp only [v, lam]
      have : r / Dv0 * (R qx₁).2.1.2.2 - r / Dv0 * (R qx₁).2.1.1 * (R qx₁).2.1.2.1 =
          r / Dv0 * Dv0 := by simp only [Dv0]; ring
      rw [this, div_mul_cancel₀ _ hDv0_ne]
    have hdet_w : w.2.2 - w.1 * w.2.1 = Dy0 * Dz0 / r := by
      simp only [w, lam]
      have : (r / Dv0)⁻¹ * (R qx₁).2.2.1.2.2 - (R qx₁).2.2.1.1 * ((r / Dv0)⁻¹ * (R qx₁).2.2.1.2.1) =
          (Dv0 * Dw0) / r := by simp only [Dw0]; field_simp [hr, hDv0_ne]
      rw [this, hdet_vw]
    let ex1 := f.eval (x₁ (0, 2) - x₁ (0, 0) * x₁ (0, 1))
    have hex1_ne : ex1 ≠ 0 := hfx1_ne
    let ey1 := f.eval (Dy0 / s₁)
    let r_out : K × K × K :=
      (ey1 / ex1 * x₁ (3, 0), ex1 / f.eval r * x₁ (3, 1), ey1 / f.eval r * x₁ (3, 2))
    have hdet_r : r_out.2.2 - r_out.1 * r_out.2.1 = f.eval Dy0 * Dt0 / f.eval r := by
      simp only [r_out]
      have h1 : ey1 / f.eval r * x₁ (3, 2) - ey1 / ex1 * x₁ (3, 0) * (ex1 / f.eval r * x₁ (3, 1)) =
          ey1 * (x₁ (3, 2) - x₁ (3, 0) * x₁ (3, 1)) / f.eval r := by
        field_simp [hex1_ne, hfr]
      rw [h1, hdetT_s1]
      have h2 : ey1 * (Dt0 * f.eval Dy0 / f.eval (Dy0 / s₁)) = f.eval Dy0 * Dt0 := by
        simp only [ey1]; field_simp [hfy_s1_ne]
      rw [h2]
    refine ⟨(u, v, w, r_out), hdet_v, ?_⟩
    rw [shapeA_localEquation4_iff _ (a1FullBlock_isShapeA e), htop]
    refine ⟨a1Full2_scale hlam hbase3, ?_, ?_, ?_, ?_, ?_⟩
    · simp [a1FullBlock, hf, u, hdet_u0, qx₁]
    · simp only [a1FullBlock, hf, u, hdet_u0, qx₁, hdetY_s1, r_out, ey1, ex1,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.empty_val',
        Matrix.cons_val_fin_one]
      field_simp [hfx1_ne]
    · simp only [a1FullBlock, hf, hdet_v, qx₁, r_out, ex1,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.empty_val',
        Matrix.cons_val_fin_one]
      field_simp [hfr]
    · simp only [a1FullBlock, hf, hdet_v, qx₁, hdetY_s1, r_out, ey1,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.empty_val',
        Matrix.cons_val_fin_one]
      field_simp [hfr]
    · simp only [a1FullBlock, hf, hdet_w, hdet_r, qx₁,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.empty_val',
        Matrix.cons_val_fin_one]
      simp only [U, V, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        eval_fHom f _ r hr, eval_fHom f _ (f.eval r) hfr] at hrt
      have hfac : (r ^ k_f * (f.eval r) ^ k_f) *
          (f.eval (Dy0 * Dz0 / r) * f.eval (f.eval Dy0 * Dt0 / f.eval r) -
            f.eval (x₁ (2, 2) - x₁ (2, 0) * x₁ (2, 1)) *
              f.eval (x₁ (3, 2) - x₁ (3, 0) * x₁ (3, 1))) = 0 := by
        linear_combination hrt
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
        (mul_ne_zero (pow_ne_zero k_f hr) (pow_ne_zero k_f hfr)))
  have hr1_ne0 : r₁ ≠ 0 := fun h ↦ hr1S (by simp [h])
  have hr2_ne0 : r₂ ≠ 0 := fun h ↦ hr2S (by simp [h])
  have hfr1 : f.eval r₁ ≠ 0 := fun h0 ↦ hr1S (Finset.mem_union_right _
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf_ne).mpr h0)))
  have hfr2 : f.eval r₂ ≠ 0 := fun h0 ↦ hr2S (Finset.mem_union_right _
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf_ne).mpr h0)))
  obtain ⟨q₁', hq1d, hq1⟩ := mk_sol r₁ hr1_ne0 hfr1 hroot1
  obtain ⟨q₂', hq2d, hq2⟩ := mk_sol r₂ hr2_ne0 hfr2 hroot2
  have heq1 := (huniq_s1 q₁').mp hq1
  have heq2 := (huniq_s1 q₂').mp hq2
  exact hr12_ne (hq1d.symm.trans (congrArg (fun t : Quadruple (K × K × K) ↦
    t.2.1.2.2 - t.2.1.1 * t.2.1.2.1) (heq1.trans heq2.symm)) |>.trans hq2d)

/-- **COMPLETE arbitrary-degree no-go for `[[1, b, 0], [c, d, 0], [0, 0, e(b, c, d)]]`:**
over every algebraically closed field of characteristic zero, NO polynomial `e ∈ K[b, c, d]` of
ANY degree yields a generically forward-unique (hence never two-sided birational) local equation
for `A(b, c, d) = [[1, b, 0], [c, d, 0], [0, 0, e(b, c, d)]]`. -/
theorem a1Full_poly_not_generically_unique [IsAlgClosed K] [CharZero K]
    (e : MvPolynomial (Fin 3) K)
    (R : Quadruple (K × K × K) → Quadruple (K × K × K)) :
    ¬ Generically fun x : Fin 4 × Fin 3 → K ↦
      ∀ q' : Quadruple (K × K × K),
        LocalEquation4 (a1FullBlock e)
          ((x (0, 0), x (0, 1), x (0, 2)), (x (1, 0), x (1, 1), x (1, 2)),
           (x (2, 0), x (2, 1), x (2, 2)), (x (3, 0), x (3, 1), x (3, 2))) q' ↔
          q' = R ((x (0, 0), x (0, 1), x (0, 2)), (x (1, 0), x (1, 1), x (1, 2)),
                  (x (2, 0), x (2, 1), x (2, 2)), (x (3, 0), x (3, 1), x (3, 2))) := by
  classical
  intro huniq
  have hout : Generically fun x : Fin 4 × Fin 3 → K ↦
      ∃ q' : Quadruple (K × K × K),
        LocalEquation4 (a1FullBlock e)
          ((x (0, 0), x (0, 1), x (0, 2)), (x (1, 0), x (1, 1), x (1, 2)),
           (x (2, 0), x (2, 1), x (2, 2)), (x (3, 0), x (3, 1), x (3, 2))) q' :=
    huniq.mono fun x hx ↦ ⟨R _, (hx _).mpr rfl⟩
  obtain ⟨f, hf⟩ := a1Full_e_eq_det_poly e hout
  by_cases hfc : f.natDegree = 0
  · have hconst : ∀ t : K, f.eval t = f.coeff 0 := fun t ↦ by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hfc]; simp
    have hne0 : (X (1, 2) * X (2, 2) : MvPolynomial (Fin 4 × Fin 3) K) ≠ 0 :=
      mul_ne_zero (X_ne_zero _) (X_ne_zero _)
    obtain ⟨D, hD, H⟩ := huniq.and ⟨X (1, 2) * X (2, 2), hne0, fun x hx ↦ hx⟩
    obtain ⟨x, hx⟩ := exists_eval_ne_zero hD
    obtain ⟨hux, hyz⟩ := H x hx
    let q : Quadruple (K × K × K) :=
      ((x (0, 0), x (0, 1), x (0, 2)), (x (1, 0), x (1, 1), x (1, 2)),
       (x (2, 0), x (2, 1), x (2, 2)), (x (3, 0), x (3, 1), x (3, 2)))
    have hsol : LocalEquation4 (a1FullBlock e) q (R q) := (hux (R q)).mpr rfl
    rw [shapeA_localEquation4_iff _ (a1FullBlock_isShapeA e)] at hsol
    obtain ⟨h3, h22, h24, h42, h44, h55⟩ := hsol
    have htop : (fun p ↦ topLeft (a1FullBlock e p)) = a1Full2 := by
      funext l; ext i j; fin_cases i <;> fin_cases j <;> simp [topLeft, a1FullBlock, a1Full2]
    rw [htop] at h3
    have hdv_ne : (R q).2.1.2.2 ≠ 0 := by
      have h22' := congrFun (congrFun h3 2) 2
      simp [emb12, emb13, emb23, a1Full2] at h22'
      intro h0; rw [h0, zero_mul] at h22'
      exact hyz (by simp only [map_mul, eval_X]; linear_combination -h22')
    let q2 : Quadruple (K × K × K) :=
      ((R q).1, (2 * (R q).2.1.1, (R q).2.1.2.1, 2 * (R q).2.1.2.2),
       ((R q).2.2.1.1, (2 : K)⁻¹ * (R q).2.2.1.2.1, (2 : K)⁻¹ * (R q).2.2.1.2.2), (R q).2.2.2)
    have hsol2 : LocalEquation4 (a1FullBlock e) q q2 := by
      rw [shapeA_localEquation4_iff _ (a1FullBlock_isShapeA e), htop]
      refine ⟨a1Full2_scale (by norm_num) h3, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [a1FullBlock, hf, hconst] at h22 h24 h42 h44 h55 ⊢ <;> assumption
    have heq := (hux q2).mp hsol2
    have hdv_eq : 2 * (R q).2.1.2.2 = (R q).2.1.2.2 :=
      congrArg (fun t : Quadruple (K × K × K) ↦ t.2.1.2.2) heq
    exact hdv_ne (by linear_combination hdv_eq)
  · exact a1Full_nonconst_f_not_generically_unique e f hf (by omega) R huniq

end A1FullPoly

end IntegrableSystems.Simplex.OP6HigherN.ShapeAArbitraryDeg
