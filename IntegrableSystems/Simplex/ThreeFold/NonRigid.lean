module

public import IntegrableSystems.Simplex.GaugeClass3.GenericRigid
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Every hypersurface in `GL₂` is rigid on neither side, and the full `GL₂` scaling symmetry

Two foundational facts for 3-folds `X = {M ∈ GL₂(K) : h(a, b, c, d) = 0}`:

1. **Universal non-rigidity of hypersurfaces (`not_rightRigidAt_hypersurface`,
   `not_leftRigidAt_hypersurface`).** Over any algebraically closed field `K`, for any polynomial
   `h : MvPolynomial (Fin 4) K`, no point of the hypersurface `{M ∈ GL₂(K) : h(M) = 0}` is
   right-rigid or left-rigid. (This generalizes `prop:hyp-nonrigid` from coordinate hyperplanes
   to arbitrary hypersurfaces of `GL₂`.)

2. **Full `GL₂` scaling symmetry (`localEquation_scaleGL2_iff`).** On all of `Mat₂(K)` (not just
   inside `{b = 0}`), the scaling `[[a, b], [c, d]] ↦ [[l * a, b], [c, d / l]]` transforms both
   triple products by `P ↦ D P D` with `D = diag(l, 1, l⁻¹)`, so it preserves the local equation.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold

open Matrix MvPolynomial GroupTetrahedronMaps TrackT.LaxEmbeddingBridge GaugeClass GaugeClass3

section ScalingSymmetry

variable {K X : Type*} [Field K]

/-- The diagonal matrix `diag(l, 1, l⁻¹)`. -/
def dl (l : K) : Matrix (Fin 3) (Fin 3) K := !![l, 0, 0; 0, 1, 0; 0, 0, l⁻¹]

theorem dl_mul_dl_inv {l : K} (hl : l ≠ 0) : dl l * dl l⁻¹ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dl, Matrix.mul_apply, Fin.sum_univ_succ, hl]

theorem dl_inv_mul_dl {l : K} (hl : l ≠ 0) : dl l⁻¹ * dl l = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dl, Matrix.mul_apply, Fin.sum_univ_succ, hl]

/-- The full-`GL₂` scaling `[[a, b], [c, d]] ↦ [[l * a, b], [c, d / l]]`. -/
def scaleGL2 (l : K) (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![l * M 0 0, M 0 1; M 1 0, M 1 1 / l]

theorem fwd_scaleGL2 {l : K} (hl : l ≠ 0) (M₁ M₂ M₃ : Matrix (Fin 2) (Fin 2) K) :
    emb12 (scaleGL2 l M₁) * emb13 (scaleGL2 l M₂) * emb23 (scaleGL2 l M₃) =
      dl l * (emb12 M₁ * emb13 M₂ * emb23 M₃) * dl l := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scaleGL2, dl, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    field_simp

theorem rev_scaleGL2 {l : K} (hl : l ≠ 0) (M₁ M₂ M₃ : Matrix (Fin 2) (Fin 2) K) :
    emb23 (scaleGL2 l M₃) * emb13 (scaleGL2 l M₂) * emb12 (scaleGL2 l M₁) =
      dl l * (emb23 M₃ * emb13 M₂ * emb12 M₁) * dl l := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scaleGL2, dl, emb12, emb13, emb23, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    field_simp

theorem eq_of_dl_conj {l : K} (hl : l ≠ 0) {P Q : Matrix (Fin 3) (Fin 3) K}
    (h : dl l * P * dl l = dl l * Q * dl l) : P = Q := by
  have := congrArg (fun R ↦ dl l⁻¹ * R * dl l⁻¹) h
  simp only [← Matrix.mul_assoc, dl_inv_mul_dl hl, Matrix.one_mul] at this
  simpa only [Matrix.mul_assoc, dl_mul_dl_inv hl, Matrix.mul_one] using this

/-- The scaling `[[a, b], [c, d]] ↦ [[l * a, b], [c, d / l]]` preserves the local equation
for EVERY `2 × 2` matrix family over every field. -/
theorem localEquation_scaleGL2_iff {A : X → Matrix (Fin 2) (Fin 2) K} {l : K} (hl : l ≠ 0)
    (q q' : Triple X) :
    LocalEquation (fun x ↦ scaleGL2 l (A x)) q q' ↔ LocalEquation A q q' := by
  unfold LocalEquation
  rw [fwd_scaleGL2 hl, rev_scaleGL2 hl]
  exact ⟨eq_of_dl_conj hl, fun h ↦ by rw [h]⟩

end ScalingSymmetry

section HypersurfaceNonRigid

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Evaluate a `4`-variable polynomial `h` on the four entries `(a, b, c, d)` of a `2 × 2` matrix. -/
def evalMat (h : MvPolynomial (Fin 4) K) (M : Matrix (Fin 2) (Fin 2) K) : K :=
  MvPolynomial.eval ![M 0 0, M 0 1, M 1 0, M 1 1] h

/-- A bivariate polynomial over an algebraically closed field that vanishes at `(1, 1)` also
vanishes at some `(α, β)` with `α ≠ 0`, `β ≠ 0`, and `(α, β) ≠ (1, 1)`. -/
theorem exists_ne_one_root_bivar (p : Polynomial (Polynomial K))
    (hp11 : (p.map (Polynomial.evalRingHom 1)).eval 1 = 0) :
    ∃ α β : K, α ≠ 0 ∧ β ≠ 0 ∧ (α ≠ 1 ∨ β ≠ 1) ∧
      (p.map (Polynomial.evalRingHom β)).eval α = 0 := by
  classical
  -- Helper: evaluate p at (α, β) as a polynomial in α whose coeffs are evaluated at β.
  -- Case 1: there exist two distinct degrees i < j with p.coeff i ≠ 0 and p.coeff j ≠ 0.
  by_cases htwo : ∃ i j : ℕ, i < j ∧ p.coeff i ≠ 0 ∧ p.coeff j ≠ 0
  · obtain ⟨i, j, hij, hi, hj⟩ := htwo
    -- Pick β ∉ {0, 1} such that (p.coeff i).eval β ≠ 0 and (p.coeff j).eval β ≠ 0.
    let bad : Polynomial K := Polynomial.X * (Polynomial.X - 1) * p.coeff i * p.coeff j
    have hbad : bad ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero ?_) hi) hj
      exact Polynomial.X_sub_C_ne_zero 1
    -- Since K is algebraically closed, it is infinite, so bad has a non-root β.
    have hfin : (bad.roots.toFinset : Set K).Finite := Finset.finite_toSet _
    obtain ⟨β, hβbad⟩ := (Set.infinite_univ.sdiff hfin).nonempty
    have hβ_eval : bad.eval β ≠ 0 := by
      intro h0
      exact hβbad.2 (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hbad).mpr h0)))
    have hβ0 : β ≠ 0 := fun h ↦ hβ_eval (by simp [bad, h])
    have hβ1 : β ≠ 1 := fun h ↦ hβ_eval (by simp [bad, h])
    have hci : (p.coeff i).eval β ≠ 0 := fun h ↦ hβ_eval (by simp [bad, h])
    have hcj : (p.coeff j).eval β ≠ 0 := fun h ↦ hβ_eval (by simp [bad, h])
    -- Now q(X) = p(X, β) has nonzero coeffs at i < j, so q / X^i has degree ≥ j - i ≥ 1
    -- and nonzero constant term, hence has a nonzero root α over K!
    set q : Polynomial K := p.map (Polynomial.evalRingHom β) with hqdef
    have hqi : q.coeff i ≠ 0 := by simpa [hqdef] using hci
    have hqj : q.coeff j ≠ 0 := by simpa [hqdef] using hcj
    have hq0 : q ≠ 0 := fun h ↦ hqj (by simp [h])
    -- Factor out the highest power of X dividing q: q = X^k * r with r.coeff 0 ≠ 0.
    -- Since q has two nonzero coefficients at i < j, r has degree ≥ 1!
    let k := q.natTrailingDegree
    have hk_le_i : k ≤ i := Polynomial.natTrailingDegree_le_of_ne_zero hqi
    have hdeg_ge_j : j ≤ q.natDegree := Polynomial.le_natDegree_of_ne_zero hqj
    have hXk_dvd : Polynomial.X ^ k ∣ q := Polynomial.X_pow_dvd_iff.mpr fun d hd ↦
      Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
    obtain ⟨r, hr_eq⟩ := hXk_dvd
    have hq_eq : Polynomial.X ^ k * r = q := hr_eq.symm
    have hr0 : r.eval 0 ≠ 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      have hk_nz : q.coeff k ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hq0
      have hc : q.coeff k = r.coeff 0 := by
        rw [← hq_eq]
        simpa using Polynomial.coeff_X_pow_mul r k 0
      rwa [← hc]
    have hdeg_r : 0 < r.degree := by
      have hr_ne : r ≠ 0 := fun h ↦ hr0 (by simp [h])
      have hnat_q : q.natDegree = k + r.natDegree := by
        rw [← hq_eq, Polynomial.natDegree_mul (pow_ne_zero k Polynomial.X_ne_zero) hr_ne,
          Polynomial.natDegree_X_pow]
      have hnat_r : 0 < r.natDegree := by omega
      exact Polynomial.natDegree_pos_iff_degree_pos.mp hnat_r
    obtain ⟨α, hαr⟩ := IsAlgClosed.exists_root r (ne_of_gt hdeg_r)
    have hα0 : α ≠ 0 := fun h ↦ hr0 (by simpa [h] using hαr.eq_zero)
    refine ⟨α, β, hα0, hβ0, Or.inr hβ1, ?_⟩
    rw [← hqdef, ← hq_eq, Polynomial.eval_mul, hαr, mul_zero]
  · -- Case 2: p has at most one nonzero coefficient as a polynomial in α.
    -- Then p = C (p.coeff k) * X^k (or p = 0), and p(1,1) = 0 forces (p.coeff k).eval 1 = 0!
    -- So EVERY α ∈ K satisfies p(α, 1) = 0; choose α = 2 (or any α ≠ 0, 1 since K is infinite)!
    push Not at htwo
    have hfin : ({(0 : K), (1 : K)} : Set K).Finite := by simp
    obtain ⟨α, hα⟩ := (Set.infinite_univ.sdiff hfin).nonempty
    have hα0 : α ≠ 0 := fun h ↦ hα.2 (by simp [h])
    have hα1 : α ≠ 1 := fun h ↦ hα.2 (by simp [h])
    refine ⟨α, 1, hα0, one_ne_zero, Or.inl hα1, ?_⟩
    by_cases hp0 : p = 0
    · simp [hp0]
    · set k := p.natDegree
      have hk : p.coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
      have hother : ∀ m, m ≠ k → p.coeff m = 0 := fun m hm ↦ by
        rcases lt_or_gt_of_ne hm with hlt | hgt
        · by_contra hne
          exact hk (htwo m k hlt hne)
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt
      have hp_mon : p = Polynomial.monomial k (p.coeff k) := by
        apply Polynomial.ext
        intro m
        rw [Polynomial.coeff_monomial, Finsupp.single_apply]
        split_ifs with h
        · subst h; rfl
        · exact hother m (Ne.symm h)
      have hck1 : (p.coeff k).eval 1 = 0 := by
        rw [hp_mon, Polynomial.map_monomial, Polynomial.eval_monomial] at hp11
        simpa using hp11
      rw [hp_mon, Polynomial.map_monomial, Polynomial.eval_monomial]
      simp [hck1]

/-- The hypersurface `{M ∈ GL₂(K) : h(M) = 0}`. -/
abbrev Hypersurface (h : MvPolynomial (Fin 4) K) : Type _ :=
  {M : Matrix (Fin 2) (Fin 2) K // M.det ≠ 0 ∧ evalMat h M = 0}

/-- Build the bivariate polynomial `p(α, β) = h(M · diag(α, β))` in `K[β][α]`. -/
private noncomputable def rightBivar (h : MvPolynomial (Fin 4) K) (M : Matrix (Fin 2) (Fin 2) K) :
    Polynomial (Polynomial K) :=
  MvPolynomial.eval₂ (Polynomial.C.comp Polynomial.C)
    ![Polynomial.C (Polynomial.C (M 0 0)) * Polynomial.X,
      Polynomial.C (Polynomial.C (M 0 1) * Polynomial.X),
      Polynomial.C (Polynomial.C (M 1 0)) * Polynomial.X,
      Polynomial.C (Polynomial.C (M 1 1) * Polynomial.X)] h

omit [IsAlgClosed K] in
private theorem eval_rightBivar (h : MvPolynomial (Fin 4) K) (M : Matrix (Fin 2) (Fin 2) K)
    (α β : K) :
    ((rightBivar h M).map (Polynomial.evalRingHom β)).eval α =
      evalMat h (M * dg α β) := by
  let φ : Polynomial (Polynomial K) →+* K :=
    (Polynomial.evalRingHom α).comp (Polynomial.mapRingHom (Polynomial.evalRingHom β))
  have hφC : ∀ c : K, φ (Polynomial.C (Polynomial.C c)) = c := fun c ↦ by
    simp [φ]
  have hφX : φ Polynomial.X = α := by simp [φ]
  have hφCX : φ (Polynomial.C Polynomial.X) = β := by simp [φ]
  change φ (rightBivar h M) = evalMat h (M * dg α β)
  rw [rightBivar, evalMat, MvPolynomial.eval₂_eq', MvPolynomial.eval_eq']
  simp only [map_sum, map_mul, map_prod, map_pow]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  · exact hφC _
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    fin_cases i
    · change φ (Polynomial.C (Polynomial.C (M 0 0)) * Polynomial.X) = (M * dg α β) 0 0
      rw [map_mul, hφC, hφX]; simp [dg, Matrix.mul_apply, Fin.sum_univ_two]
    · change φ (Polynomial.C (Polynomial.C (M 0 1)) * Polynomial.C Polynomial.X) = (M * dg α β) 0 1
      rw [map_mul, hφC, hφCX]; simp [dg, Matrix.mul_apply, Fin.sum_univ_two]
    · change φ (Polynomial.C (Polynomial.C (M 1 0)) * Polynomial.X) = (M * dg α β) 1 0
      rw [map_mul, hφC, hφX]; simp [dg, Matrix.mul_apply, Fin.sum_univ_two]
    · change φ (Polynomial.C (Polynomial.C (M 1 1)) * Polynomial.C Polynomial.X) = (M * dg α β) 1 1
      rw [map_mul, hφC, hφCX]; simp [dg, Matrix.mul_apply, Fin.sum_univ_two]

/-- Build the bivariate polynomial `p(α, β) = h(diag(α, β) · M)` in `K[β][α]`. -/
private noncomputable def leftBivar (h : MvPolynomial (Fin 4) K) (M : Matrix (Fin 2) (Fin 2) K) :
    Polynomial (Polynomial K) :=
  MvPolynomial.eval₂ (Polynomial.C.comp Polynomial.C)
    ![Polynomial.C (Polynomial.C (M 0 0)) * Polynomial.X,
      Polynomial.C (Polynomial.C (M 0 1)) * Polynomial.X,
      Polynomial.C (Polynomial.C (M 1 0) * Polynomial.X),
      Polynomial.C (Polynomial.C (M 1 1) * Polynomial.X)] h

omit [IsAlgClosed K] in
private theorem eval_leftBivar (h : MvPolynomial (Fin 4) K) (M : Matrix (Fin 2) (Fin 2) K)
    (α β : K) :
    ((leftBivar h M).map (Polynomial.evalRingHom β)).eval α =
      evalMat h (dg α β * M) := by
  let φ : Polynomial (Polynomial K) →+* K :=
    (Polynomial.evalRingHom α).comp (Polynomial.mapRingHom (Polynomial.evalRingHom β))
  have hφC : ∀ c : K, φ (Polynomial.C (Polynomial.C c)) = c := fun c ↦ by
    simp [φ]
  have hφX : φ Polynomial.X = α := by simp [φ]
  have hφCX : φ (Polynomial.C Polynomial.X) = β := by simp [φ]
  change φ (leftBivar h M) = evalMat h (dg α β * M)
  rw [leftBivar, evalMat, MvPolynomial.eval₂_eq', MvPolynomial.eval_eq']
  simp only [map_sum, map_mul, map_prod, map_pow]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  · exact hφC _
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    fin_cases i
    · change φ (Polynomial.C (Polynomial.C (M 0 0)) * Polynomial.X) = (dg α β * M) 0 0
      rw [map_mul, hφC, hφX]; simp [dg, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    · change φ (Polynomial.C (Polynomial.C (M 0 1)) * Polynomial.X) = (dg α β * M) 0 1
      rw [map_mul, hφC, hφX]; simp [dg, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    · change φ (Polynomial.C (Polynomial.C (M 1 0)) * Polynomial.C Polynomial.X) = (dg α β * M) 1 0
      rw [map_mul, hφC, hφCX]; simp [dg, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    · change φ (Polynomial.C (Polynomial.C (M 1 1)) * Polynomial.C Polynomial.X) = (dg α β * M) 1 1
      rw [map_mul, hφC, hφCX]; simp [dg, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- **Every hypersurface in `GL₂(K)` over an algebraically closed field is right-rigid at no
point.** -/
theorem not_rightRigidAt_hypersurface (h : MvPolynomial (Fin 4) K) (x : Hypersurface h) :
    ¬ RightRigidAt (Subtype.val : Hypersurface h → Matrix (Fin 2) (Fin 2) K) x := by
  intro hrig
  have hp11 : ((rightBivar h x.1).map (Polynomial.evalRingHom 1)).eval 1 = 0 := by
    rw [eval_rightBivar, dg_one_one, mul_one]
    exact x.2.2
  obtain ⟨α, β, hα0, hβ0, hne, hroot⟩ := exists_ne_one_root_bivar (rightBivar h x.1) hp11
  rw [eval_rightBivar] at hroot
  have hdet : (x.1 * dg α β).det ≠ 0 := by
    rw [Matrix.det_mul, det_dg]
    exact mul_ne_zero x.2.1 (mul_ne_zero hα0 hβ0)
  let y : Hypersurface h := ⟨x.1 * dg α β, hdet, hroot⟩
  have h1 := hrig y (Units.mk0 α hα0) (Units.mk0 β hβ0) rfl
  rcases hne with hα1 | hβ1
  · exact hα1 (by simpa using congrArg Units.val h1.1)
  · exact hβ1 (by simpa using congrArg Units.val h1.2)

/-- **Every hypersurface in `GL₂(K)` over an algebraically closed field is left-rigid at no
point.** -/
theorem not_leftRigidAt_hypersurface (h : MvPolynomial (Fin 4) K) (x : Hypersurface h) :
    ¬ LeftRigidAt (Subtype.val : Hypersurface h → Matrix (Fin 2) (Fin 2) K) x := by
  intro hrig
  have hp11 : ((leftBivar h x.1).map (Polynomial.evalRingHom 1)).eval 1 = 0 := by
    rw [eval_leftBivar, dg_one_one, one_mul]
    exact x.2.2
  obtain ⟨α, β, hα0, hβ0, hne, hroot⟩ := exists_ne_one_root_bivar (leftBivar h x.1) hp11
  rw [eval_leftBivar] at hroot
  have hdet : (dg α β * x.1).det ≠ 0 := by
    rw [Matrix.det_mul, det_dg]
    exact mul_ne_zero (mul_ne_zero hα0 hβ0) x.2.1
  let y : Hypersurface h := ⟨dg α β * x.1, hdet, hroot⟩
  have h1 := hrig y (Units.mk0 α hα0) (Units.mk0 β hβ0) rfl
  rcases hne with hα1 | hβ1
  · exact hα1 (by simpa using congrArg Units.val h1.1)
  · exact hβ1 (by simpa using congrArg Units.val h1.2)

end HypersurfaceNonRigid

end IntegrableSystems.Simplex.ThreeFold
