module

public import IntegrableSystems.Simplex.OP3CharP.FrobeniusDegree
public import IntegrableSystems.Simplex.TGL2BirCurveFinal.Main
public import IntegrableSystems.Simplex.GaugeClass3.GenericRigid

/-!
# T-GL2-BIR holds on `𝔸¹` in positive characteristic, while degree-1 and S-RIGID fail

This file resolves **Open Problem 3 (Goal 1)** for birational polynomial curves in positive
characteristic `p > 0`:

1. **`birationalClaim_one_charP` (`[K]`):** Over **every** algebraically closed field `K` of
   characteristic `p > 0`, `TGL2Birational.BirationalClaim K 1` **HOLDS**.
   Every polynomial `2 × 2` curve family `A` on `𝔸¹` with `det A ≠ 0` and generically unique
   output `R` and generically unique input `R'` has Frobenius-linear off-diagonal entries
   (`birationalClaim_hyp_frobenius_linear`), which are still injective on `K`; dominance of both
   step maps follows from `TGL2BirCurveFinal.dominantSteps_pair` using the `p^m`-th root right
   inverse `fcinv`, and star recovery (`generically_tetrahedron_of_last_star'`,
   `generically_tetrahedron_of_first_star'`, and the diagonal-entry star recovery for the
   Frobenius-twisted Hirota families) yields the generic tetrahedron equation for `R`.

2. **`frobeniusCurve_birational_and_te` (`[K]`):** Sharp contrast with the char-0 degree bound
   (`TGL2BirCurveClass.Degree`): in every char `p > 0`, `A(t) = [[1, 0], [t^p, 1]]` has
   `deg c = p > 1`, is globally two-sidedly birational with purely inseparable local map
   `v = (y^p + x^p z^p)^(1/p) = y + x z`, and satisfies the tetrahedron equation everywhere.

3. **`scalarCurve_refutes_sRigid_char2` (`[K]`):** Sharp contrast with char-0 `S-RIGID` on
   curves (`GaugeClass3.SRigidCurves`): over every infinite (in particular algebraically closed)
   field of characteristic `2`, the scalar curve `A(t) = [[t, 0], [0, t]]` on `𝔸¹` satisfies all
   hypotheses of `BirationalClaim K 1` (with `R = R' = id`, since `u² = x² ↔ u = x` in char 2)
   and satisfies the tetrahedron equation everywhere, yet is **neither `GenericallyRightRigid` nor
   `GenericallyLeftRigid`**.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.OP3CharP

open MvPolynomial Matrix
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic (Generically stateOf tripleOf evalBlock)
open IntegrableSystems.Simplex.TGL2BirCurveGeneric
open IntegrableSystems.Simplex.TGL2BirCurveGeneric2
open IntegrableSystems.Simplex.TGL2BirCurveGeneric.LowerTriangular
  (lbl lbl_zero av ratOn_av exists_poly qx ratOn_qx exists_label)
open IntegrableSystems.Simplex.TGL2BirCurveFinal
  (dominantSteps_pair ratOn_stepC tetrahedron_of_inverse_two_sided generically_tetrahedron_of_id
    false_of_const false_of_prod const_of_eval eval_const_of_eq localEquation_self_of_diag
    entry20 entry02 generically_coord_ne_zero generically_of_forall
    generically_tetrahedron_of_first_star_diag generically_tetrahedron_of_last_star_diag
    generically_uniqueAt toPoly_zero toPoly_one)
open IntegrableSystems.Simplex.TGL2BirCurveClass (toPoly toPoly_injective eval_toPoly)

section FrobCoord

variable {K : Type*} [Field K]

/-- The Frobenius-linear entry `c(t) = c₁ * t^(p^m) + c₀`. -/
def fcv (p m : ℕ) (c₁ c₀ : K) (q : Fin 1 → K) : K := c₁ * (q 0) ^ (p ^ m) + c₀

lemma ratOn_pow {σ : Type*} {E : MvPolynomial σ K} {f : (σ → K) → K} (hf : RatOn E f) :
    ∀ k : ℕ, RatOn E fun x ↦ (f x) ^ k
  | 0 => by simpa using RatOn.const (E := E) (1 : K)
  | k + 1 => by
    simpa [pow_succ] using (ratOn_pow hf k).mul hf

lemma ratOn_fcv {σ : Type*} {E : MvPolynomial σ K} (p m : ℕ) (c₁ c₀ : K) {f : (σ → K) → K}
    (hf : RatOn E f) : RatOn E fun x ↦ c₁ * (f x) ^ (p ^ m) + c₀ :=
  ((RatOn.const c₁).mul (ratOn_pow hf (p ^ m))).add (RatOn.const c₀)

/-- The polynomial `C c₁ * X 0 ^ (p ^ m) + C c₀` evaluates to `fcv p m c₁ c₀`. -/
noncomputable def frobPoly (p m : ℕ) (c₁ c₀ : K) : MvPolynomial (Fin 1) K :=
  C c₁ * X 0 ^ (p ^ m) + C c₀

theorem av_frobPoly (p m : ℕ) (c₁ c₀ : K) (q : Fin 1 → K) :
    av (frobPoly p m c₁ c₀) q = fcv p m c₁ c₀ q := by
  simp [av, frobPoly, fcv]

variable {p : ℕ} [Fact p.Prime]

theorem frobPoly_ne_zero [IsAlgClosed K] {m : ℕ} {c₁ : K} (hc : c₁ ≠ 0) (c₀ : K) :
    frobPoly p m c₁ c₀ ≠ 0 := by
  intro h
  have e1 := congrArg (eval (lbl (1 : K))) h
  have e0 := congrArg (eval (lbl (0 : K))) h
  have hppos : p ^ m ≠ 0 := (pow_pos (Fact.out : p.Prime).pos m).ne'
  simp [frobPoly, lbl, zero_pow hppos] at e1 e0
  rw [e0, add_zero] at e1
  exact hc e1

/-- A generic label avoids the root of `c₁ * t^(p^m) + c₀`. -/
theorem generically_fcv_ne_zero [IsAlgClosed K] {m : ℕ} {c₁ : K} (hc : c₁ ≠ 0) (c₀ : K) :
    Generically fun q : Fin 1 → K ↦ fcv p m c₁ c₀ q ≠ 0 :=
  (generically_eval_ne_zero (frobPoly_ne_zero (p := p) hc c₀)).mono fun q hq ↦ by
    rwa [← av_frobPoly]

variable [CharP K p]

/-- The inverse of `fcv p m c₁ c₀` on an algebraically closed field of char `p`. -/
noncomputable def fcinv [IsAlgClosed K] (m : ℕ) (c₁ c₀ : K) (r : K) : Fin 1 → K :=
  lbl (frobInv (K := K) (p := p) m ((r - c₀) / c₁))

theorem fcv_fcinv [IsAlgClosed K] {m : ℕ} {c₁ c₀ : K} (hc : c₁ ≠ 0) (r : K) :
    fcv p m c₁ c₀ (fcinv (K := K) (p := p) m c₁ c₀ r) = r := by
  simp only [fcv, fcinv, lbl, frobInv_pow]
  field_simp [hc]
  ring

theorem fcinv_fcv [IsAlgClosed K] {m : ℕ} {c₁ c₀ : K} (hc : c₁ ≠ 0) (q : Fin 1 → K) :
    fcinv (K := K) (p := p) m c₁ c₀ (fcv p m c₁ c₀ q) = q := by
  simp only [fcinv, fcv, add_sub_cancel_right, mul_div_cancel_left₀ _ hc, frobInv_apply_pow, lbl_zero]

theorem fcv_injective [IsAlgClosed K] {m : ℕ} {c₁ c₀ : K} (hc : c₁ ≠ 0) {q q' : Fin 1 → K}
    (h : fcv p m c₁ c₀ q = fcv p m c₁ c₀ q') : q = q' := by
  rw [← fcinv_fcv (p := p) hc q, h, fcinv_fcv (p := p) hc q']

/-- **`P(fcinv(y_idx))` is generically nonzero for any nonzero polynomial `P`.**
In char `p`, `(P(fcinv r)) ^ (p ^ m)` is a nonzero polynomial in `r`. -/
theorem generically_av_fcinv_ne_zero [IsAlgClosed K] {P : MvPolynomial (Fin 1) K} (hP : P ≠ 0)
    (m : ℕ) {c₁ : K} (c₀ : K) (hc : c₁ ≠ 0) (idx : Fin 3) :
    Generically fun y : Fin 3 × Fin 1 → K ↦ av P (fcinv (K := K) (p := p) m c₁ c₀ (y (idx, 0))) ≠ 0 := by
  set Q : Polynomial K := (toPoly P).map (iterateFrobenius K p m)
  have htoP : toPoly P ≠ 0 := fun h0 ↦ hP (toPoly_injective (h0.trans toPoly_zero.symm))
  have hQ0 : Q ≠ 0 := by
    intro h0
    apply htoP
    exact Polynomial.map_injective _ (iterateFrobenius_bijective (K := K) (p := p) m).1
      (by rwa [Polynomial.map_zero])
  set R : Polynomial K := Q.comp (Polynomial.C c₁⁻¹ * Polynomial.X + Polynomial.C (-c₀ / c₁))
  have hR_eval : ∀ r : K, R.eval r = (av P (fcinv (K := K) (p := p) m c₁ c₀ r)) ^ (p ^ m) := by
    intro r
    set t : K := frobInv (K := K) (p := p) m ((r - c₀) / c₁)
    have ht : t ^ (p ^ m) = (r - c₀) / c₁ := frobInv_pow m _
    have hlin : c₁⁻¹ * r + -c₀ / c₁ = (r - c₀) / c₁ := by field_simp [hc]; ring
    have hev : av P (lbl t) = (toPoly P).eval t := by
      simp [av, eval_toPoly]; rfl
    rw [show fcinv (K := K) (p := p) m c₁ c₀ r = lbl t from rfl, hev, ← eval_map_iterateFrobenius, ht]
    simp only [R, Q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, hlin]
  have hR0 : R ≠ 0 := by
    obtain ⟨ρ, hρ⟩ := exists_label hP
    intro h0
    have e := congrArg (Polynomial.eval (fcv p m c₁ c₀ ρ)) h0
    rw [Polynomial.eval_zero, hR_eval, fcinv_fcv (p := p) hc] at e
    exact hρ (eq_zero_of_pow_eq_zero e)
  set E : MvPolynomial (Fin 3 × Fin 1) K := Polynomial.aeval (MvPolynomial.X (idx, 0)) R
  have hE_eval_gen : ∀ (y : Fin 3 × Fin 1 → K) (S : Polynomial K),
      eval y (Polynomial.aeval (MvPolynomial.X (idx, 0)) S) = S.eval (y (idx, 0)) := by
    intro y S
    induction S using Polynomial.induction_on' with
    | add f g hf hg => simp [hf, hg]
    | monomial n r => simp
  have hE_eval : ∀ y : Fin 3 × Fin 1 → K, eval y E = R.eval (y (idx, 0)) := fun y ↦
    hE_eval_gen y R
  have hE0 : E ≠ 0 := by
    intro h0
    apply hR0
    refine Polynomial.funext fun r ↦ ?_
    have e := congrArg (eval fun _ ↦ r) h0
    rw [hE_eval, map_zero] at e
    simpa using e
  exact (generically_eval_ne_zero hE0).mono fun y hy ↦ by
    rw [hE_eval, hR_eval] at hy
    intro h0
    apply hy
    rw [h0, zero_pow (pow_pos (Fact.out : p.Prime).pos m).ne']

end FrobCoord

section FrobLowerLeft

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- A polynomial curve family with Frobenius-linear lower-left entry `c₁ t^(p^m) + c₀`. -/
structure FrobLowerLeftFamily (K : Type*) [Field K] (p : ℕ) where
  a : MvPolynomial (Fin 1) K
  b : MvPolynomial (Fin 1) K
  d : MvPolynomial (Fin 1) K
  m : ℕ
  c₁ : K
  c₀ : K

namespace FrobLowerLeftFamily

variable (F : FrobLowerLeftFamily K p)

def c (q : Fin 1 → K) : K := fcv p F.m F.c₁ F.c₀ q

noncomputable def ci [IsAlgClosed K] (r : K) : Fin 1 → K := fcinv (K := K) (p := p) F.m F.c₁ F.c₀ r

def blk (q : Fin 1 → K) : Matrix (Fin 2) (Fin 2) K :=
  !![av F.a q, av F.b q; F.c q, av F.d q]

def nu (q : Triple (Fin 1 → K)) : K :=
  av F.a q.1 * av F.b q.2.2 * F.c q.2.1 + av F.a q.2.2 * F.c q.1

def nv (q : Triple (Fin 1 → K)) : K :=
  av F.a q.1 * av F.d q.2.2 * F.c q.2.1 + F.c q.1 * F.c q.2.2

def nw (q : Triple (Fin 1 → K)) : K :=
  av F.b q.1 * av F.d q.2.2 * F.c q.2.1 + F.c q.2.2 * av F.d q.1

omit [Fact p.Prime] [CharP K p] in
theorem entries {q q' : Triple (Fin 1 → K)} (h : LocalEquation F.blk q q') :
    F.c q'.2.1 = F.nv q ∧ av F.a q'.2.1 * F.c q'.1 = F.nu q ∧ F.c q'.2.2 * av F.d q'.2.1 = F.nw q := by
  have e10 := congrFun (congrFun h 1) 0
  have e20 := congrFun (congrFun h 2) 0
  have e21 := congrFun (congrFun h 2) 1
  simp [emb12, emb13, emb23, blk, Matrix.mul_apply, Fin.sum_univ_succ] at e10 e20 e21
  exact ⟨by simp only [nv]; linear_combination e20,
    by simp only [nu]; linear_combination e10,
    by simp only [nw]; linear_combination e21⟩

omit [Fact p.Prime] [CharP K p] in
theorem entry11 {q q' : Triple (Fin 1 → K)} (h : LocalEquation F.blk q q') :
    av F.a q'.2.2 * av F.d q'.1 + av F.b q'.2.1 * F.c q'.1 * F.c q'.2.2 =
      av F.a q.2.2 * av F.d q.1 + av F.b q.1 * av F.b q.2.2 * F.c q.2.1 := by
  have e := congrFun (congrFun h 1) 1
  simp [emb12, emb13, emb23, blk, Matrix.mul_apply, Fin.sum_univ_succ] at e
  linear_combination e

lemma ratOn_av₁ (i j k : Fin 6) (P : MvPolynomial (Fin 1) K) :
    RatOn (1 : MvPolynomial (Fin 6 × Fin 1) K) fun x ↦ av P (readTriple (stateOf x) i j k).1 :=
  ratOn_av P fun l ↦ (ratOn_qx i j k l).1

lemma ratOn_av₂ (i j k : Fin 6) (P : MvPolynomial (Fin 1) K) :
    RatOn (1 : MvPolynomial (Fin 6 × Fin 1) K) fun x ↦ av P (readTriple (stateOf x) i j k).2.1 :=
  ratOn_av P fun l ↦ (ratOn_qx i j k l).2.1

lemma ratOn_av₃ (i j k : Fin 6) (P : MvPolynomial (Fin 1) K) :
    RatOn (1 : MvPolynomial (Fin 6 × Fin 1) K) fun x ↦ av P (readTriple (stateOf x) i j k).2.2 :=
  ratOn_av P fun l ↦ (ratOn_qx i j k l).2.2

omit [Fact p.Prime] [CharP K p] in
lemma ratOn_c₁ (i j k : Fin 6) :
    RatOn (1 : MvPolynomial (Fin 6 × Fin 1) K) fun x ↦ F.c (readTriple (stateOf x) i j k).1 :=
  ratOn_fcv p F.m F.c₁ F.c₀ (ratOn_qx i j k 0).1

omit [Fact p.Prime] [CharP K p] in
lemma ratOn_c₂ (i j k : Fin 6) :
    RatOn (1 : MvPolynomial (Fin 6 × Fin 1) K) fun x ↦ F.c (readTriple (stateOf x) i j k).2.1 :=
  ratOn_fcv p F.m F.c₁ F.c₀ (ratOn_qx i j k 0).2.1

omit [Fact p.Prime] [CharP K p] in
lemma ratOn_c₃ (i j k : Fin 6) :
    RatOn (1 : MvPolynomial (Fin 6 × Fin 1) K) fun x ↦ F.c (readTriple (stateOf x) i j k).2.2 :=
  ratOn_fcv p F.m F.c₁ F.c₀ (ratOn_qx i j k 0).2.2

omit [Fact p.Prime] [CharP K p] in
lemma ratOn_nu (i j k : Fin 6) :
    RatOn (1 : MvPolynomial (Fin 6 × Fin 1) K) fun x ↦ F.nu (readTriple (stateOf x) i j k) :=
  (((ratOn_av₁ i j k F.a).mul (ratOn_av₃ i j k F.b)).mul (F.ratOn_c₂ i j k)).add
    ((ratOn_av₃ i j k F.a).mul (F.ratOn_c₁ i j k))

omit [Fact p.Prime] [CharP K p] in
lemma ratOn_nv (i j k : Fin 6) :
    RatOn (1 : MvPolynomial (Fin 6 × Fin 1) K) fun x ↦ F.nv (readTriple (stateOf x) i j k) :=
  (((ratOn_av₁ i j k F.a).mul (ratOn_av₃ i j k F.d)).mul (F.ratOn_c₂ i j k)).add
    ((F.ratOn_c₁ i j k).mul (F.ratOn_c₃ i j k))

omit [Fact p.Prime] [CharP K p] in
lemma ratOn_nw (i j k : Fin 6) :
    RatOn (1 : MvPolynomial (Fin 6 × Fin 1) K) fun x ↦ F.nw (readTriple (stateOf x) i j k) :=
  (((ratOn_av₁ i j k F.b).mul (ratOn_av₃ i j k F.d)).mul (F.ratOn_c₂ i j k)).add
    ((F.ratOn_c₃ i j k).mul (ratOn_av₁ i j k F.d))

section BothDiag

/-- `Λ` for `a ≠ 0, d ≠ 0`. -/
def fL (q : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (lbl (av F.a q.2.1 * F.c q.1), lbl (F.c q.2.1), lbl (F.c q.2.2 * av F.d q.2.1))

/-- `Γ` for `a ≠ 0, d ≠ 0`. -/
def fG (q : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (lbl (F.nu q), lbl (F.nv q), lbl (F.nw q))

/-- Right inverse `Ψ` of `fL`. -/
noncomputable def fΨ [IsAlgClosed K] (t : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (F.ci (t.1 0 / av F.a (F.ci (t.2.1 0))), F.ci (t.2.1 0),
    F.ci (t.2.2 0 / av F.d (F.ci (t.2.1 0))))

omit [Fact p.Prime] [CharP K p] in
theorem f_rel {q q' : Triple (Fin 1 → K)} (h : LocalEquation F.blk q q') :
    F.fL q' = F.fG q := by
  obtain ⟨e1, e2, e3⟩ := F.entries h
  simp only [fL, fG, e1, e2, e3]

theorem f_psi [IsAlgClosed K] (hc : F.c₁ ≠ 0) (t : Triple (Fin 1 → K))
    (ha : av F.a (F.ci (t.2.1 0)) ≠ 0) (hd : av F.d (F.ci (t.2.1 0)) ≠ 0) :
    F.fL (F.fΨ t) = t := by
  simp only [fL, fΨ, c, ci, fcv_fcinv (p := p) hc]
  simp only [ci] at ha hd
  rw [mul_div_cancel₀ _ ha, div_mul_cancel₀ _ hd, lbl_zero, lbl_zero, lbl_zero]

/-- **`a ≠ 0`, `d ≠ 0`, `c` Frobenius-linear.** -/
theorem bothDiag_main [IsAlgClosed K] (hc : F.c₁ ≠ 0) (ha : F.a ≠ 0) (hd : F.d ≠ 0)
    (hdet : Generically fun q : Fin 1 → K ↦ (F.blk q).det ≠ 0)
    (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation F.blk (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hrev : Generically fun y : Fin 3 × Fin 1 → K ↦
      LocalEquation F.blk (R' (tripleOf y)) (tripleOf y)) :
    DominantSteps R ∧ DominantSteps R' ∧
      Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  obtain ⟨hR, hR'⟩ := dominantSteps_pair F.blk (Λ := F.fL) (Γ := F.fG) (Ψ := F.fΨ)
    (fun _ _ h ↦ F.f_rel h)
    (fun i j k ↦ ratOn_stepC F.fL i j k
      (fun _ ↦ (ratOn_av₂ i j k F.a).mul (F.ratOn_c₁ i j k))
      (fun _ ↦ F.ratOn_c₂ i j k)
      (fun _ ↦ (F.ratOn_c₃ i j k).mul (ratOn_av₂ i j k F.d)))
    (fun i j k ↦ ratOn_stepC F.fG i j k
      (fun _ ↦ F.ratOn_nu i j k)
      (fun _ ↦ F.ratOn_nv i j k)
      (fun _ ↦ F.ratOn_nw i j k))
    (((generically_av_fcinv_ne_zero (p := p) ha F.m F.c₀ hc 1).and
      (generically_av_fcinv_ne_zero (p := p) hd F.m F.c₀ hc 1)).mono
        fun _ ⟨h1, h2⟩ ↦ F.f_psi hc _ h1 h2)
    (hloc.mono fun y hy ↦ (hy _).mpr rfl) hrev
  refine ⟨hR, hR', generically_tetrahedron_of_last_star' F.blk hR hloc
    ((generically_eval_ne_zero hd).mono fun q hq ↦ by simpa [blk, av] using hq)
    (fun q q' h ↦ fcv_injective (p := p) hc (by simpa [blk, c] using h))
    hdet⟩

end BothDiag

section ZeroCornerCharP

/-- `Λ` for `a ≡ 0`, `d ≠ 0`. -/
def fzaL (q : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (lbl (av F.b q.2.1 * F.c q.1 * F.c q.2.2), lbl (F.c q.2.1), lbl (F.c q.2.2 * av F.d q.2.1))

/-- `Γ` for `a ≡ 0`, `d ≠ 0`. -/
def fzaG (q : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (lbl (av F.b q.1 * av F.b q.2.2 * F.c q.2.1), lbl (F.c q.1 * F.c q.2.2), lbl (F.nw q))

/-- Right inverse `Ψ` of `fzaL`. -/
noncomputable def fzaΨ [IsAlgClosed K] (t : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (F.ci (t.1 0 * av F.d (F.ci (t.2.1 0)) / (av F.b (F.ci (t.2.1 0)) * t.2.2 0)),
    F.ci (t.2.1 0), F.ci (t.2.2 0 / av F.d (F.ci (t.2.1 0))))

omit [Fact p.Prime] [CharP K p] in
theorem fza_rel (ha : F.a = 0) {q q' : Triple (Fin 1 → K)} (h : LocalEquation F.blk q q') :
    F.fzaL q' = F.fzaG q := by
  obtain ⟨e1, -, e3⟩ := F.entries h
  have e4 := F.entry11 h
  have h0 : ∀ q, av F.a q = 0 := fun q ↦ by simp [av, ha]
  simp only [h0, zero_mul, zero_add] at e4
  simp only [nv, h0, zero_mul, zero_add] at e1
  simp only [fzaL, fzaG, e4, e1, e3]

theorem fza_psi [IsAlgClosed K] (hc : F.c₁ ≠ 0) (t : Triple (Fin 1 → K))
    (hb : av F.b (F.ci (t.2.1 0)) ≠ 0) (hd : av F.d (F.ci (t.2.1 0)) ≠ 0) (hS : t.2.2 0 ≠ 0) :
    F.fzaL (F.fzaΨ t) = t := by
  simp only [fzaL, fzaΨ, c, ci, fcv_fcinv (p := p) hc]
  simp only [ci] at hb hd
  generalize av F.b (fcinv (K := K) (p := p) F.m F.c₁ F.c₀ (t.2.1 0)) = B at hb ⊢
  generalize av F.d (fcinv (K := K) (p := p) F.m F.c₁ F.c₀ (t.2.1 0)) = D at hd ⊢
  have e1 : B * (t.1 0 * D / (B * t.2.2 0)) * (t.2.2 0 / D) = t.1 0 := by field_simp
  rw [e1, div_mul_cancel₀ _ hd, lbl_zero, lbl_zero, lbl_zero]

/-- **`a ≡ 0`, `d ≠ 0`, `c` Frobenius-linear.** -/
theorem fza_main [IsAlgClosed K] (hc : F.c₁ ≠ 0) (ha : F.a = 0) (hb : F.b ≠ 0) (hd : F.d ≠ 0)
    (hdet : Generically fun q : Fin 1 → K ↦ (F.blk q).det ≠ 0)
    (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation F.blk (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hrev : Generically fun y : Fin 3 × Fin 1 → K ↦
      LocalEquation F.blk (R' (tripleOf y)) (tripleOf y)) :
    DominantSteps R ∧ DominantSteps R' ∧
      Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  obtain ⟨hR, hR'⟩ := dominantSteps_pair F.blk (Λ := F.fzaL) (Γ := F.fzaG) (Ψ := F.fzaΨ)
    (fun _ _ h ↦ F.fza_rel ha h)
    (fun i j k ↦ ratOn_stepC F.fzaL i j k
      (fun _ ↦ ((ratOn_av₂ i j k F.b).mul (F.ratOn_c₁ i j k)).mul (F.ratOn_c₃ i j k))
      (fun _ ↦ F.ratOn_c₂ i j k)
      (fun _ ↦ (F.ratOn_c₃ i j k).mul (ratOn_av₂ i j k F.d)))
    (fun i j k ↦ ratOn_stepC F.fzaG i j k
      (fun _ ↦ ((ratOn_av₁ i j k F.b).mul (ratOn_av₃ i j k F.b)).mul (F.ratOn_c₂ i j k))
      (fun _ ↦ (F.ratOn_c₁ i j k).mul (F.ratOn_c₃ i j k))
      (fun _ ↦ F.ratOn_nw i j k))
    (((generically_av_fcinv_ne_zero (p := p) hb F.m F.c₀ hc 1).and
      ((generically_av_fcinv_ne_zero (p := p) hd F.m F.c₀ hc 1).and
        (generically_coord_ne_zero 2))).mono fun _ ⟨h1, h2, h3⟩ ↦ F.fza_psi hc _ h1 h2 h3)
    (hloc.mono fun y hy ↦ (hy _).mpr rfl) hrev
  refine ⟨hR, hR', generically_tetrahedron_of_last_star' F.blk hR hloc
    ((generically_eval_ne_zero hd).mono fun q hq ↦ by simpa [blk, av] using hq)
    (fun q q' h ↦ fcv_injective (p := p) hc (by simpa [blk, c] using h))
    hdet⟩

/-- `Λ` for `d ≡ 0`, `a ≠ 0`. -/
def fzdL (q : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (lbl (av F.a q.2.1 * F.c q.1), lbl (F.c q.2.1), lbl (av F.b q.2.1 * F.c q.1 * F.c q.2.2))

/-- `Γ` for `d ≡ 0`, `a ≠ 0`. -/
def fzdG (q : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (lbl (F.nu q), lbl (F.c q.1 * F.c q.2.2), lbl (av F.b q.1 * av F.b q.2.2 * F.c q.2.1))

/-- Right inverse `Ψ` of `fzdL`. -/
noncomputable def fzdΨ [IsAlgClosed K] (t : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (F.ci (t.1 0 / av F.a (F.ci (t.2.1 0))), F.ci (t.2.1 0),
    F.ci (t.2.2 0 * av F.a (F.ci (t.2.1 0)) / (av F.b (F.ci (t.2.1 0)) * t.1 0)))

omit [Fact p.Prime] [CharP K p] in
theorem fzd_rel (hd : F.d = 0) {q q' : Triple (Fin 1 → K)} (h : LocalEquation F.blk q q') :
    F.fzdL q' = F.fzdG q := by
  obtain ⟨e1, e2, -⟩ := F.entries h
  have e4 := F.entry11 h
  have h0 : ∀ q, av F.d q = 0 := fun q ↦ by simp [av, hd]
  simp only [h0, mul_zero, zero_add] at e4
  simp only [nv, h0, mul_zero, zero_mul, zero_add] at e1
  simp only [fzdL, fzdG, e2, e1, e4]

theorem fzd_psi [IsAlgClosed K] (hc : F.c₁ ≠ 0) (t : Triple (Fin 1 → K))
    (ha : av F.a (F.ci (t.2.1 0)) ≠ 0) (hb : av F.b (F.ci (t.2.1 0)) ≠ 0) (hP : t.1 0 ≠ 0) :
    F.fzdL (F.fzdΨ t) = t := by
  simp only [fzdL, fzdΨ, c, ci, fcv_fcinv (p := p) hc]
  simp only [ci] at ha hb
  generalize av F.a (fcinv (K := K) (p := p) F.m F.c₁ F.c₀ (t.2.1 0)) = A at ha ⊢
  generalize av F.b (fcinv (K := K) (p := p) F.m F.c₁ F.c₀ (t.2.1 0)) = B at hb ⊢
  have e1 : B * (t.1 0 / A) * (t.2.2 0 * A / (B * t.1 0)) = t.2.2 0 := by field_simp
  rw [e1, mul_div_cancel₀ _ ha, lbl_zero, lbl_zero, lbl_zero]

/-- **`d ≡ 0`, `a ≠ 0`, `c` Frobenius-linear.** -/
theorem fzd_main [IsAlgClosed K] (hc : F.c₁ ≠ 0) (hd : F.d = 0) (ha : F.a ≠ 0) (hb : F.b ≠ 0)
    (hdet : Generically fun q : Fin 1 → K ↦ (F.blk q).det ≠ 0)
    (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation F.blk (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hrev : Generically fun y : Fin 3 × Fin 1 → K ↦
      LocalEquation F.blk (R' (tripleOf y)) (tripleOf y)) :
    DominantSteps R ∧ DominantSteps R' ∧
      Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  obtain ⟨hR, hR'⟩ := dominantSteps_pair F.blk (Λ := F.fzdL) (Γ := F.fzdG) (Ψ := F.fzdΨ)
    (fun _ _ h ↦ F.fzd_rel hd h)
    (fun i j k ↦ ratOn_stepC F.fzdL i j k
      (fun _ ↦ (ratOn_av₂ i j k F.a).mul (F.ratOn_c₁ i j k))
      (fun _ ↦ F.ratOn_c₂ i j k)
      (fun _ ↦ ((ratOn_av₂ i j k F.b).mul (F.ratOn_c₁ i j k)).mul (F.ratOn_c₃ i j k)))
    (fun i j k ↦ ratOn_stepC F.fzdG i j k
      (fun _ ↦ F.ratOn_nu i j k)
      (fun _ ↦ (F.ratOn_c₁ i j k).mul (F.ratOn_c₃ i j k))
      (fun _ ↦ ((ratOn_av₁ i j k F.b).mul (ratOn_av₃ i j k F.b)).mul (F.ratOn_c₂ i j k)))
    (((generically_av_fcinv_ne_zero (p := p) ha F.m F.c₀ hc 1).and
      ((generically_av_fcinv_ne_zero (p := p) hb F.m F.c₀ hc 1).and
        (generically_coord_ne_zero 0))).mono fun _ ⟨h1, h2, h3⟩ ↦ F.fzd_psi hc _ h1 h2 h3)
    (hloc.mono fun y hy ↦ (hy _).mpr rfl) hrev
  refine ⟨hR, hR', generically_tetrahedron_of_first_star' F.blk hR hloc
    ((generically_eval_ne_zero ha).mono fun q hq ↦ by simpa [blk, av] using hq)
    (fun q q' h ↦ fcv_injective (p := p) hc (by simpa [blk, c] using h))
    hdet⟩

end ZeroCornerCharP

end FrobLowerLeftFamily

/-- **Nonconstant Frobenius-linear lower-left entry (`c₁ ≠ 0`).** -/
theorem frobLowerLeft_main [IsAlgClosed K]
    (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K))
    {m : ℕ} {c₁ c₀ : K} (hc : c₁ ≠ 0) (hA : A 1 0 = C c₁ * X 0 ^ (p ^ m) + C c₀)
    (hdet : A.det ≠ 0) (hdiag : A 0 0 ≠ 0 ∨ A 1 1 ≠ 0)
    (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (evalBlock A) (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hinv : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q, LocalEquation (evalBlock A) q (tripleOf y) ↔ q = R' (tripleOf y)) :
    DominantSteps R ∧ DominantSteps R' ∧
      Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  set F : FrobLowerLeftFamily K p := ⟨A 0 0, A 0 1, A 1 1, m, c₁, c₀⟩
  have hE : evalBlock A = F.blk := by
    funext q; ext i j
    fin_cases i <;> fin_cases j <;> simp [evalBlock, F, FrobLowerLeftFamily.blk, av,
      FrobLowerLeftFamily.c, fcv, hA]
  have hdet' : Generically fun q : Fin 1 → K ↦ (F.blk q).det ≠ 0 := by
    rw [← hE]; exact generically_evalBlock_det A hdet
  rw [hE] at hloc hinv
  have hrev := hinv.mono fun y hy ↦ (hy _).mpr rfl
  by_cases ha : A 0 0 = 0
  · have hd : A 1 1 ≠ 0 := hdiag.resolve_left (not_not.mpr ha)
    have hb : A 0 1 ≠ 0 := fun h0 ↦ hdet (by rw [Matrix.det_fin_two, ha, h0]; ring)
    exact F.fza_main hc ha hb hd hdet' R R' hloc hrev
  · by_cases hd : A 1 1 = 0
    · have hb : A 0 1 ≠ 0 := fun h0 ↦ hdet (by rw [Matrix.det_fin_two, hd, h0]; ring)
      exact F.fzd_main hc hd ha hb hdet' R R' hloc hrev
    · exact F.bothDiag_main hc ha hd hdet' R R' hloc hrev

/-- **Nonconstant Frobenius-linear upper-right entry (`b₁ ≠ 0`).** -/
theorem frobUpperRight_main [IsAlgClosed K]
    (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K))
    {n : ℕ} {b₁ b₀ : K} (hb : b₁ ≠ 0) (hA : A 0 1 = C b₁ * X 0 ^ (p ^ n) + C b₀)
    (hdet : A.det ≠ 0) (hdiag : A 0 0 ≠ 0 ∨ A 1 1 ≠ 0)
    (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (evalBlock A) (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hinv : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q, LocalEquation (evalBlock A) q (tripleOf y) ↔ q = R' (tripleOf y)) :
    Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  set B : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K) := Aᵀ
  have hE : evalBlock B = fun q ↦ (evalBlock A q)ᵀ := by
    funext q; ext i j
    fin_cases i <;> fin_cases j <;> simp [B, evalBlock]
  have hBdet : B.det ≠ 0 := by simpa [B] using hdet
  have hB10 : B 1 0 = C b₁ * X 0 ^ (p ^ n) + C b₀ := hA
  have hBdiag : B 0 0 ≠ 0 ∨ B 1 1 ≠ 0 := hdiag
  have hlocB : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (evalBlock B) (tripleOf y) q' ↔ q' = R' (tripleOf y) :=
    hinv.mono fun y hy q' ↦ by
      rw [hE, TGL2BirCurve.localEquation_transpose]
      exact hy q'
  have hinvB : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q, LocalEquation (evalBlock B) q (tripleOf y) ↔ q = R (tripleOf y) :=
    hloc.mono fun y hy q ↦ by
      rw [hE, TGL2BirCurve.localEquation_transpose]
      exact hy q
  obtain ⟨hR', hR, hT'⟩ :=
    frobLowerLeft_main (p := p) B hb hB10 hBdet hBdiag R' R hlocB hinvB
  exact tetrahedron_of_inverse_two_sided _ hloc hinv hR hR' hT'

end FrobLowerLeft

section FrobHirota

variable {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Frobenius-twisted Hirota upper family `[[α t^(p^m) + β, 1], [1, 0]]`. -/
def frobHirotaUpper (p m : ℕ) (α β : K) (q : Fin 1 → K) : Matrix (Fin 2) (Fin 2) K :=
  !![fcv p m α β q, 1; 1, 0]

def fhuL (p m : ℕ) (α β : K) (q : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (lbl (fcv p m α β q.1 * fcv p m α β q.2.1), lbl (fcv p m α β q.2.1),
    lbl (fcv p m α β q.1 + fcv p m α β q.2.2))

def fhuG (p m : ℕ) (α β : K) (q : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (lbl (fcv p m α β q.1 * fcv p m α β q.2.1), lbl (fcv p m α β q.1 + fcv p m α β q.2.2),
    lbl (fcv p m α β q.2.1))

noncomputable def fhuΨ (m : ℕ) (α β : K) (t : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (fcinv (K := K) (p := p) m α β (t.1 0 / t.2.1 0), fcinv (K := K) (p := p) m α β (t.2.1 0),
    fcinv (K := K) (p := p) m α β (t.2.2 0 - t.1 0 / t.2.1 0))

theorem frobHirotaUpper_tetrahedron {m : ℕ} {α β : K} (hα : α ≠ 0)
    (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (frobHirotaUpper p m α β) (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hrev : Generically fun y : Fin 3 × Fin 1 → K ↦
      LocalEquation (frobHirotaUpper p m α β) (R' (tripleOf y)) (tripleOf y)) :
    Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  have hrel : ∀ q q', LocalEquation (frobHirotaUpper p m α β) q q' →
      fhuL p m α β q' = fhuG p m α β q := by
    intro q q' h
    have e00 := congrFun (congrFun h 0) 0
    have e10 := congrFun (congrFun h 1) 0
    have e01 := congrFun (congrFun h 0) 1
    simp [emb12, emb13, emb23, frobHirotaUpper, Matrix.mul_apply, Fin.sum_univ_succ] at e00 e10 e01
    have f00 : fcv p m α β q'.1 * fcv p m α β q'.2.1 = fcv p m α β q.1 * fcv p m α β q.2.1 := by
      linear_combination e00
    have f10 : fcv p m α β q'.2.1 = fcv p m α β q.1 + fcv p m α β q.2.2 := by linear_combination e10
    have f01 : fcv p m α β q'.1 + fcv p m α β q'.2.2 = fcv p m α β q.2.1 := by linear_combination e01
    simp only [fhuL, fhuG]
    rw [f00, f10, f01]
  have hpsi : ∀ t : Triple (Fin 1 → K), t.2.1 0 ≠ 0 →
      fhuL p m α β (fhuΨ (K := K) (p := p) m α β t) = t := by
    intro t hQ
    simp only [fhuL, fhuΨ, fcv_fcinv (p := p) hα]
    have e : t.1 0 / t.2.1 0 + (t.2.2 0 - t.1 0 / t.2.1 0) = t.2.2 0 := by ring
    rw [div_mul_cancel₀ _ hQ, e, lbl_zero, lbl_zero, lbl_zero]
  obtain ⟨hR, -⟩ := dominantSteps_pair (frobHirotaUpper p m α β)
    (Λ := fhuL p m α β) (Γ := fhuG p m α β) (Ψ := fhuΨ (K := K) (p := p) m α β) hrel
    (fun i j k ↦ ratOn_stepC (fhuL p m α β) i j k
      (fun _ ↦ (ratOn_fcv p m α β (ratOn_qx i j k 0).1).mul
        (ratOn_fcv p m α β (ratOn_qx i j k 0).2.1))
      (fun _ ↦ ratOn_fcv p m α β (ratOn_qx i j k 0).2.1)
      (fun _ ↦ (ratOn_fcv p m α β (ratOn_qx i j k 0).1).add
        (ratOn_fcv p m α β (ratOn_qx i j k 0).2.2)))
    (fun i j k ↦ ratOn_stepC (fhuG p m α β) i j k
      (fun _ ↦ (ratOn_fcv p m α β (ratOn_qx i j k 0).1).mul
        (ratOn_fcv p m α β (ratOn_qx i j k 0).2.1))
      (fun _ ↦ (ratOn_fcv p m α β (ratOn_qx i j k 0).1).add
        (ratOn_fcv p m α β (ratOn_qx i j k 0).2.2))
      (fun _ ↦ ratOn_fcv p m α β (ratOn_qx i j k 0).2.1))
    ((generically_coord_ne_zero 1).mono fun y hy ↦ hpsi _ hy)
    (hloc.mono fun y hy ↦ (hy _).mpr rfl) hrev
  refine generically_tetrahedron_of_first_star_diag (frobHirotaUpper p m α β) hR hloc one_ne_zero
    (fun q ↦ by simp [frobHirotaUpper])
    (fun q q' h ↦ fcv_injective (p := p) hα (by simpa [frobHirotaUpper] using h))
    ((generically_fcv_ne_zero (p := p) hα β).mono fun q hq ↦ by simpa [frobHirotaUpper] using hq)
    (generically_of_forall fun q ↦ by simp [frobHirotaUpper, Matrix.det_fin_two])

/-- Frobenius-twisted Hirota lower family `[[0, 1], [1, δ₁ t^(p^m) + δ₀]]`. -/
def frobHirotaLower (p m : ℕ) (δ₁ δ₀ : K) (q : Fin 1 → K) : Matrix (Fin 2) (Fin 2) K :=
  !![0, 1; 1, fcv p m δ₁ δ₀ q]

def fhlL (p m : ℕ) (δ₁ δ₀ : K) (q : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (lbl (fcv p m δ₁ δ₀ q.1 + fcv p m δ₁ δ₀ q.2.2), lbl (fcv p m δ₁ δ₀ q.2.1),
    lbl (fcv p m δ₁ δ₀ q.2.1 * fcv p m δ₁ δ₀ q.2.2))

def fhlG (p m : ℕ) (δ₁ δ₀ : K) (q : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (lbl (fcv p m δ₁ δ₀ q.2.1), lbl (fcv p m δ₁ δ₀ q.1 + fcv p m δ₁ δ₀ q.2.2),
    lbl (fcv p m δ₁ δ₀ q.2.1 * fcv p m δ₁ δ₀ q.2.2))

noncomputable def fhlΨ (m : ℕ) (δ₁ δ₀ : K) (t : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (fcinv (K := K) (p := p) m δ₁ δ₀ (t.1 0 - t.2.2 0 / t.2.1 0),
    fcinv (K := K) (p := p) m δ₁ δ₀ (t.2.1 0),
    fcinv (K := K) (p := p) m δ₁ δ₀ (t.2.2 0 / t.2.1 0))

theorem frobHirotaLower_tetrahedron {m : ℕ} {δ₁ δ₀ : K} (hδ : δ₁ ≠ 0)
    (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (frobHirotaLower p m δ₁ δ₀) (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hrev : Generically fun y : Fin 3 × Fin 1 → K ↦
      LocalEquation (frobHirotaLower p m δ₁ δ₀) (R' (tripleOf y)) (tripleOf y)) :
    Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  have hrel : ∀ q q', LocalEquation (frobHirotaLower p m δ₁ δ₀) q q' →
      fhlL p m δ₁ δ₀ q' = fhlG p m δ₁ δ₀ q := by
    intro q q' h
    have e12 := congrFun (congrFun h 1) 2
    have e21 := congrFun (congrFun h 2) 1
    have e22 := congrFun (congrFun h 2) 2
    simp [emb12, emb13, emb23, frobHirotaLower, Matrix.mul_apply, Fin.sum_univ_succ] at e12 e21 e22
    have f12 : fcv p m δ₁ δ₀ q'.1 + fcv p m δ₁ δ₀ q'.2.2 = fcv p m δ₁ δ₀ q.2.1 := by
      linear_combination e12
    have f21 : fcv p m δ₁ δ₀ q'.2.1 = fcv p m δ₁ δ₀ q.1 + fcv p m δ₁ δ₀ q.2.2 := by
      linear_combination e21
    have f22 : fcv p m δ₁ δ₀ q'.2.1 * fcv p m δ₁ δ₀ q'.2.2 =
        fcv p m δ₁ δ₀ q.2.1 * fcv p m δ₁ δ₀ q.2.2 := by linear_combination e22
    simp only [fhlL, fhlG]
    rw [f12, f22, f21]
  have hpsi : ∀ t : Triple (Fin 1 → K), t.2.1 0 ≠ 0 →
      fhlL p m δ₁ δ₀ (fhlΨ (K := K) (p := p) m δ₁ δ₀ t) = t := by
    intro t hQ
    simp only [fhlL, fhlΨ, fcv_fcinv (p := p) hδ]
    have e : t.1 0 - t.2.2 0 / t.2.1 0 + t.2.2 0 / t.2.1 0 = t.1 0 := by ring
    rw [mul_div_cancel₀ _ hQ, e, lbl_zero, lbl_zero, lbl_zero]
  obtain ⟨hR, -⟩ := dominantSteps_pair (frobHirotaLower p m δ₁ δ₀)
    (Λ := fhlL p m δ₁ δ₀) (Γ := fhlG p m δ₁ δ₀) (Ψ := fhlΨ (K := K) (p := p) m δ₁ δ₀) hrel
    (fun i j k ↦ ratOn_stepC (fhlL p m δ₁ δ₀) i j k
      (fun _ ↦ (ratOn_fcv p m δ₁ δ₀ (ratOn_qx i j k 0).1).add
        (ratOn_fcv p m δ₁ δ₀ (ratOn_qx i j k 0).2.2))
      (fun _ ↦ ratOn_fcv p m δ₁ δ₀ (ratOn_qx i j k 0).2.1)
      (fun _ ↦ (ratOn_fcv p m δ₁ δ₀ (ratOn_qx i j k 0).2.1).mul
        (ratOn_fcv p m δ₁ δ₀ (ratOn_qx i j k 0).2.2)))
    (fun i j k ↦ ratOn_stepC (fhlG p m δ₁ δ₀) i j k
      (fun _ ↦ ratOn_fcv p m δ₁ δ₀ (ratOn_qx i j k 0).2.1)
      (fun _ ↦ (ratOn_fcv p m δ₁ δ₀ (ratOn_qx i j k 0).1).add
        (ratOn_fcv p m δ₁ δ₀ (ratOn_qx i j k 0).2.2))
      (fun _ ↦ (ratOn_fcv p m δ₁ δ₀ (ratOn_qx i j k 0).2.1).mul
        (ratOn_fcv p m δ₁ δ₀ (ratOn_qx i j k 0).2.2)))
    ((generically_coord_ne_zero 1).mono fun y hy ↦ hpsi _ hy)
    (hloc.mono fun y hy ↦ (hy _).mpr rfl) hrev
  refine generically_tetrahedron_of_last_star_diag (frobHirotaLower p m δ₁ δ₀) hR hloc one_ne_zero
    (fun q ↦ by simp [frobHirotaLower])
    (fun q q' h ↦ fcv_injective (p := p) hδ (by simpa [frobHirotaLower] using h))
    ((generically_fcv_ne_zero (p := p) hδ δ₀).mono fun q hq ↦ by simpa [frobHirotaLower] using hq)
    (generically_of_forall fun q ↦ by simp [frobHirotaLower, Matrix.det_fin_two])

end FrobHirota

section MainCharP

variable {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]

include p in
lemma false_of_zero_diag_charP (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K))
    (hdet : A.det ≠ 0) (ha : A 0 0 = 0) (hd : A 1 1 = 0)
    (R : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun x : Fin 3 × Fin 1 → K ↦
      ∀ q' : Triple (Fin 1 → K),
        LocalEquation (evalBlock A) (tripleOf x) q' ↔ q' = R (tripleOf x)) : False := by
  have hU := generically_uniqueAt A R hloc
  rw [ha, hd, toPoly_zero] at hU
  have hb : A 0 1 ≠ 0 := fun h0 ↦ hdet (by rw [Matrix.det_fin_two, h0, ha]; ring)
  have hc : A 1 0 ≠ 0 := fun h0 ↦ hdet (by rw [Matrix.det_fin_two, h0, ha]; ring)
  exact not_generically_unique_of_zero_diag_charP (p := p) _ _
    (TGL2BirCurveFinal.toPoly_ne_zero hb) (TGL2BirCurveFinal.toPoly_ne_zero hc) _ hU

include p in
theorem constant_case_charP (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K)) {b₀ c₀ : K}
    (hb : A 0 1 = C b₀) (hc : A 1 0 = C c₀) (hdet : A.det ≠ 0)
    (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (evalBlock A) (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hinv : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q, LocalEquation (evalBlock A) q (tripleOf y) ↔ q = R' (tripleOf y)) :
    Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  have hprodB : b₀ ≠ 0 → Generically fun y : Fin 3 × Fin 1 → K ↦
      eval (tripleOf y).1 (A 0 0) * eval (tripleOf y).2.2 (A 1 1) = 1 - b₀ := fun hb0 ↦
    hinv.mono fun y hy ↦ by
      have e := entry02 A ((hy _).mpr rfl)
      rw [hb] at e; simp only [eval_C] at e
      have e' : b₀ * (eval (tripleOf y).1 (A 0 0) * eval (tripleOf y).2.2 (A 1 1) - (1 - b₀)) =
          0 := by linear_combination -e
      exact sub_eq_zero.mp ((mul_eq_zero.mp e').resolve_left hb0)
  have hprodC : c₀ ≠ 0 → Generically fun y : Fin 3 × Fin 1 → K ↦
      eval (tripleOf y).1 (A 0 0) * eval (tripleOf y).2.2 (A 1 1) = 1 - c₀ := fun hc0 ↦
    hloc.mono fun y hy ↦ by
      have e := entry20 A ((hy _).mpr rfl)
      rw [hc] at e; simp only [eval_C] at e
      have e' : c₀ * (eval (tripleOf y).1 (A 0 0) * eval (tripleOf y).2.2 (A 1 1) - (1 - c₀)) =
          0 := by linear_combination -e
      exact sub_eq_zero.mp ((mul_eq_zero.mp e').resolve_left hc0)
  have hbc := eval_const_of_eq hb
  have hcc := eval_const_of_eq hc
  have hzero : (A 0 0 = 0 ∨ A 1 1 = 0) → b₀ ≠ 0 ∧ c₀ ≠ 0 := by
    intro h
    have hm : A.det = -(C b₀ * C c₀) := by
      rw [Matrix.det_fin_two, hb, hc]; rcases h with h | h <;> rw [h] <;> ring
    refine ⟨fun h0 ↦ hdet ?_, fun h0 ↦ hdet ?_⟩ <;> rw [hm, h0] <;> simp
  have one_of : ∀ {r : K}, (Generically fun y : Fin 3 × Fin 1 → K ↦
      eval (tripleOf y).1 (A 0 0) * eval (tripleOf y).2.2 (A 1 1) = 1 - r) →
      (A 0 0 = 0 ∨ A 1 1 = 0) → r = 1 := by
    intro r h hz
    obtain ⟨y, hy⟩ := h.exists_point
    rcases hz with hz | hz <;> rw [hz, map_zero] at hy <;> simp only [zero_mul, mul_zero] at hy <;>
      linear_combination hy
  by_cases hc0 : c₀ = 0
  · by_cases hb0 : b₀ = 0
    · have hb' : A 0 1 = 0 := by rw [hb, hb0, C_0]
      have hc' : A 1 0 = 0 := by rw [hc, hc0, C_0]
      exact generically_tetrahedron_of_id
        (hloc.mono fun y hy ↦ ((hy _).mp (localEquation_self_of_diag A hb' hc' _)).symm)
    · exfalso
      have ha : A 0 0 ≠ 0 := fun h ↦ (hzero (Or.inl h)).2 hc0
      have hd : A 1 1 ≠ 0 := fun h ↦ (hzero (Or.inr h)).2 hc0
      exact false_of_prod A hbc hcc ha hd (hprodB hb0) hloc
  · have hP := hprodC hc0
    by_cases ha : A 0 0 = 0
    · have hd : A 1 1 ≠ 0 := fun hd ↦ false_of_zero_diag_charP (p := p) A hdet ha hd R hloc
      have hc1 : c₀ = 1 := one_of hP (Or.inl ha)
      have hb1 : b₀ = 1 := one_of (hprodB (hzero (Or.inl ha)).1) (Or.inl ha)
      have hb' : A 0 1 = 1 := by rw [hb, hb1, C_1]
      have hc' : A 1 0 = 1 := by rw [hc, hc1, C_1]
      by_cases hdd : (toPoly (A 1 1)).natDegree = 0
      · exfalso
        have hdC : A 1 1 = C ((toPoly (A 1 1)).coeff 0) := toPoly_injective (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdd]; simp [toPoly])
        exact false_of_const _ (const_of_eval A (eval_const_of_eq (ha.trans C_0.symm))
          (eval_const_of_eq (hb'.trans C_1.symm)) (eval_const_of_eq (hc'.trans C_1.symm))
          (eval_const_of_eq hdC)) hloc
      · have hU := generically_uniqueAt A R hloc
        rw [ha, hb', hc', toPoly_zero, toPoly_one] at hU
        obtain ⟨m, δ₁, δ₀, hδp⟩ := frobenius_linear_hirota_lower_of_generic (p := p)
          (toPoly (A 1 1)) (Nat.pos_of_ne_zero hdd) _ hU
        have hδ : A 1 1 = C δ₁ * X 0 ^ (p ^ m) + C δ₀ :=
          toPoly_injective (by simpa [toPoly] using hδp)
        have hδ₁ : δ₁ ≠ 0 := by
          rintro rfl
          rw [Polynomial.C_0, zero_mul, zero_add] at hδp
          rw [hδp, Polynomial.natDegree_C] at hdd
          exact hdd rfl
        have hE : evalBlock A = frobHirotaLower p m δ₁ δ₀ := by
          funext q; ext i j
          fin_cases i <;> fin_cases j <;> simp [evalBlock, frobHirotaLower, ha, hb', hc', hδ, fcv]
        rw [hE] at hloc hinv
        exact frobHirotaLower_tetrahedron (p := p) hδ₁ R R' hloc (hinv.mono fun y hy ↦ (hy _).mpr rfl)
    · by_cases hd : A 1 1 = 0
      · have hc1 : c₀ = 1 := one_of hP (Or.inr hd)
        have hb1 : b₀ = 1 := one_of (hprodB (hzero (Or.inr hd)).1) (Or.inr hd)
        have hb' : A 0 1 = 1 := by rw [hb, hb1, C_1]
        have hc' : A 1 0 = 1 := by rw [hc, hc1, C_1]
        by_cases had : (toPoly (A 0 0)).natDegree = 0
        · exfalso
          have haC : A 0 0 = C ((toPoly (A 0 0)).coeff 0) := toPoly_injective (by
            rw [Polynomial.eq_C_of_natDegree_eq_zero had]; simp [toPoly])
          exact false_of_const _ (const_of_eval A (eval_const_of_eq haC)
            (eval_const_of_eq (hb'.trans C_1.symm)) (eval_const_of_eq (hc'.trans C_1.symm))
            (eval_const_of_eq (hd.trans C_0.symm))) hloc
        · have hU := generically_uniqueAt A R hloc
          rw [hd, hb', hc', toPoly_zero, toPoly_one] at hU
          obtain ⟨m, α, β, hαp⟩ := frobenius_linear_hirota_upper_of_generic (p := p)
            (toPoly (A 0 0)) (Nat.pos_of_ne_zero had) _ hU
          have hα : A 0 0 = C α * X 0 ^ (p ^ m) + C β :=
            toPoly_injective (by simpa [toPoly] using hαp)
          have hα₁ : α ≠ 0 := by
            rintro rfl
            rw [Polynomial.C_0, zero_mul, zero_add] at hαp
            rw [hαp, Polynomial.natDegree_C] at had
            exact had rfl
          have hE : evalBlock A = frobHirotaUpper p m α β := by
            funext q; ext i j
            fin_cases i <;> fin_cases j <;> simp [evalBlock, frobHirotaUpper, hα, hb', hc', hd, fcv]
          rw [hE] at hloc hinv
          exact frobHirotaUpper_tetrahedron (p := p) hα₁ R R' hloc
            (hinv.mono fun y hy ↦ (hy _).mpr rfl)
      · exact (false_of_prod A hbc hcc ha hd hP hloc).elim

include p in
/-- **T-GL2-BIR on `𝔸¹` in EVERY positive characteristic `p > 0`.**
Over every algebraically closed field `K` of characteristic `p > 0`, `BirationalClaim K 1` holds! -/
theorem birationalClaim_one_charP : TGL2Birational.BirationalClaim K 1 := by
  intro A R R' hdet hloc hinv
  obtain ⟨⟨m, c₁, c₀, hc⟩, ⟨n, b₁, b₀, hb⟩⟩ :=
    birationalClaim_hyp_frobenius_linear (p := p) A R R' hdet hloc hinv
  have hdiag : A 0 0 ≠ 0 ∨ A 1 1 ≠ 0 := by
    by_cases ha : A 0 0 = 0
    · exact Or.inr fun hd ↦ false_of_zero_diag_charP (p := p) A hdet ha hd R hloc
    · exact Or.inl ha
  by_cases hc₁ : c₁ = 0
  · by_cases hb₁ : b₁ = 0
    · rw [hc₁, C_0, zero_mul, zero_add] at hc
      rw [hb₁, C_0, zero_mul, zero_add] at hb
      exact constant_case_charP (p := p) A hb hc hdet R R' hloc hinv
    · exact frobUpperRight_main (p := p) A hb₁ hb hdet hdiag R R' hloc hinv
  · exact (frobLowerLeft_main (p := p) A hc₁ hc hdet hdiag R R' hloc hinv).2.2

end MainCharP

/-! ### Sharp positive-characteristic contrasts -/

section Contrasts

/-- **Frobenius-twisted curve `[[1, 0], [t^p, 1]]` in char `p`.**
Has `deg c = p > 1` (breaking the char-0 degree bound `deg c ≤ 1`), yet is globally two-sidedly
birational with local map `(x, y, z) ↦ (x, y + x z, z)` and satisfies TE everywhere! -/
theorem frobeniusCurve_birational_and_te {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] :
    let A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K) := !![1, 0; X 0 ^ p, 1]
    let R : Triple (Fin 1 → K) → Triple (Fin 1 → K) :=
      fun q ↦ (q.1, lbl (q.2.1 0 + q.1 0 * q.2.2 0), q.2.2)
    let R' : Triple (Fin 1 → K) → Triple (Fin 1 → K) :=
      fun q ↦ (q.1, lbl (q.2.1 0 - q.1 0 * q.2.2 0), q.2.2)
    1 < (toPoly (A 1 0)).natDegree ∧
    A.det ≠ 0 ∧
    (∀ q q', LocalEquation (evalBlock A) q q' ↔ q' = R q) ∧
    (∀ q q', LocalEquation (evalBlock A) q q' ↔ q = R' q') ∧
    IsTetrahedronMap R := by
  intro A R R'
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hinj : Function.Injective (fun t : K ↦ t ^ p) := frobenius_inj K p
  have hiff : ∀ q q' : Triple (Fin 1 → K),
      LocalEquation (evalBlock A) q q' ↔
        q'.1 = q.1 ∧ q'.2.1 0 = q.2.1 0 + q.1 0 * q.2.2 0 ∧ q'.2.2 = q.2.2 := by
    intro q q'
    constructor
    · intro h
      have e10 := congrFun (congrFun h 1) 0
      have e20 := congrFun (congrFun h 2) 0
      have e21 := congrFun (congrFun h 2) 1
      simp [emb12, emb13, emb23, evalBlock, A, Matrix.mul_apply, Fin.sum_univ_succ] at e10 e20 e21
      have h1 : q'.1 0 = q.1 0 := hinj (by linear_combination e10)
      have h3 : q'.2.2 0 = q.2.2 0 := hinj (by linear_combination e21)
      have h2p : (q'.2.1 0) ^ p = (q.2.1 0 + q.1 0 * q.2.2 0) ^ p := by
        rw [add_pow_char, mul_pow]
        linear_combination e20
      exact ⟨by rw [← lbl_zero q'.1, ← lbl_zero q.1, h1], hinj h2p,
        by rw [← lbl_zero q'.2.2, ← lbl_zero q.2.2, h3]⟩
    · rintro ⟨h1, h2, h3⟩
      unfold LocalEquation
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp [emb12, emb13, emb23, evalBlock, A, Matrix.mul_apply, Fin.sum_univ_succ, h1, h2, h3,
          add_pow_char, mul_pow]; try ring)
  have hloc : ∀ q q', LocalEquation (evalBlock A) q q' ↔ q' = R q := by
    intro q q'
    rw [hiff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine Prod.ext h1 (Prod.ext ?_ h3)
      rw [← lbl_zero q'.2.1, h2]
    · rintro rfl
      exact ⟨rfl, rfl, rfl⟩
  have hinv : ∀ q q', LocalEquation (evalBlock A) q q' ↔ q = R' q' := by
    intro q q'
    rw [hiff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine Prod.ext h1.symm (Prod.ext ?_ h3.symm)
      rw [← lbl_zero q.2.1]
      have h2' : q.2.1 0 = q'.2.1 0 - q'.1 0 * q'.2.2 0 := by
        rw [h1, h3]; linear_combination -h2
      rw [h2']
    · rintro rfl
      refine ⟨rfl, ?_, rfl⟩
      simp [R', lbl]
  refine ⟨?_, ?_, hloc, hinv, ?_⟩
  · have hto : toPoly (A 1 0) = Polynomial.X ^ p := by simp [A, toPoly]
    rw [hto, Polynomial.natDegree_X_pow]
    exact hp1
  · simp [A, Matrix.det_fin_two]
  · intro s
    funext i
    fin_cases i <;>
      funext l <;> fin_cases l <;>
      (simp [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, R, lbl];
       try ring)

/-- **Char-2 refutation of `S-RIGID` on `𝔸¹`: the scalar curve `A(t) = [[t, 0], [0, t]]`.**
Over every infinite field of characteristic `2`, `A(t) = t · I₂` satisfies all hypotheses of
`BirationalClaim K 1` (with `R = R' = id`) and the tetrahedron equation everywhere, yet is
**neither `GenericallyRightRigid` nor `GenericallyLeftRigid`**. -/
theorem scalarCurve_refutes_sRigid_char2 {K : Type*} [Field K] [Infinite K] [CharP K 2] :
    let A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K) := !![X 0, 0; 0, X 0]
    A.det ≠ 0 ∧
    (Generically fun x : Fin 3 × Fin 1 → K ↦
      ∀ q' : Triple (Fin 1 → K),
        LocalEquation (evalBlock A) (tripleOf x) q' ↔ q' = tripleOf x) ∧
    (Generically fun x : Fin 3 × Fin 1 → K ↦
      ∀ q : Triple (Fin 1 → K),
        LocalEquation (evalBlock A) q (tripleOf x) ↔ q = tripleOf x) ∧
    IsTetrahedronMap (id : Triple (Fin 1 → K) → Triple (Fin 1 → K)) ∧
    ¬ GaugeClass3.GenericallyRightRigid A ∧
    ¬ GaugeClass3.GenericallyLeftRigid A := by
  intro A
  have hinj2 : Function.Injective (fun t : K ↦ t ^ 2) := frobenius_inj K 2
  have hloc_at : ∀ q q' : Triple (Fin 1 → K),
      q.1 0 ≠ 0 → q.2.1 0 ≠ 0 → q.2.2 0 ≠ 0 →
      (LocalEquation (evalBlock A) q q' ↔ q' = q) := by
    intro q q' hx hy hz
    constructor
    · intro h
      have e00 := congrFun (congrFun h 0) 0
      have e11 := congrFun (congrFun h 1) 1
      have e22 := congrFun (congrFun h 2) 2
      simp [emb12, emb13, emb23, evalBlock, A, Matrix.mul_apply, Fin.sum_univ_succ] at e00 e11 e22
      have e00' : q'.1 0 * q'.2.1 0 = q.1 0 * q.2.1 0 := by linear_combination e00
      have e11' : q'.1 0 * q'.2.2 0 = q.1 0 * q.2.2 0 := by linear_combination e11
      have e22' : q'.2.1 0 * q'.2.2 0 = q.2.1 0 * q.2.2 0 := by linear_combination e22
      have hprod : q'.1 0 * q'.2.1 0 * q'.2.2 0 = q.1 0 * q.2.1 0 * q.2.2 0 := by
        apply hinj2
        dsimp only
        have e : (q'.1 0 * q'.2.1 0 * q'.2.2 0) ^ 2 =
            (q'.1 0 * q'.2.1 0) * (q'.1 0 * q'.2.2 0) * (q'.2.1 0 * q'.2.2 0) := by ring
        have e' : (q.1 0 * q.2.1 0 * q.2.2 0) ^ 2 =
            (q.1 0 * q.2.1 0) * (q.1 0 * q.2.2 0) * (q.2.1 0 * q.2.2 0) := by ring
        rw [e, e', e00', e11', e22']
      have hu : q'.1 0 = q.1 0 :=
        mul_right_cancel₀ (mul_ne_zero hy hz) (by linear_combination hprod - q'.1 0 * e22')
      have hv : q'.2.1 0 = q.2.1 0 :=
        mul_left_cancel₀ hx (by linear_combination e00' - q'.2.1 0 * hu)
      have hw : q'.2.2 0 = q.2.2 0 :=
        mul_left_cancel₀ hx (by linear_combination e11' - q'.2.2 0 * hu)
      exact Prod.ext (by rw [← lbl_zero q'.1, ← lbl_zero q.1, hu])
        (Prod.ext (by rw [← lbl_zero q'.2.1, ← lbl_zero q.2.1, hv])
          (by rw [← lbl_zero q'.2.2, ← lbl_zero q.2.2, hw]))
    · rintro rfl
      exact localEquation_self_of_diag A rfl rfl _
  have hnz3 : Generically fun x : Fin 3 × Fin 1 → K ↦
      (tripleOf x).1 0 ≠ 0 ∧ (tripleOf x).2.1 0 ≠ 0 ∧ (tripleOf x).2.2 0 ≠ 0 :=
    (generically_coord_ne_zero 0).and ((generically_coord_ne_zero 1).and (generically_coord_ne_zero 2))
  -- Pick `α ≠ 0, 1` in infinite `K` to refute both right and left rigidity at EVERY point `p`!
  obtain ⟨αval, _, hαmem⟩ := (Set.infinite_univ.sdiff (({0, 1} : Set K).toFinite)).nonempty
  have hα0 : αval ≠ 0 := fun h0 ↦ hαmem (by simp [h0])
  have hα1 : αval ≠ 1 := fun h1 ↦ hαmem (by simp [h1])
  let α : Kˣ := Units.mk0 αval hα0
  have hα_ne_one : α ≠ 1 := fun h ↦ hα1 (congrArg Units.val h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have e := congrArg (eval (lbl (1 : K))) h0
    simp [A, Matrix.det_fin_two, lbl] at e
  · exact hnz3.mono fun x ⟨hx, hy, hz⟩ q' ↦ hloc_at (tripleOf x) q' hx hy hz
  · exact hnz3.mono fun x ⟨hx, hy, hz⟩ q ↦ by
      rw [← TGL2BirCurve.localEquation_transpose]
      have hT : (fun p ↦ (evalBlock A p)ᵀ) = evalBlock A := by
        funext p; ext i j; fin_cases i <;> fin_cases j <;> simp [evalBlock, A]
      rw [hT]
      exact hloc_at (tripleOf x) q hx hy hz
  · intro s
    simp [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple]
  · intro hR
    obtain ⟨p, hp⟩ := hR.exists_point
    have heq : evalBlock A (lbl (p 0 * αval)) = evalBlock A p * GaugeClass.dg (α : K) (α : K) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [evalBlock, A, GaugeClass.dg, Matrix.mul_apply, Fin.sum_univ_succ, lbl, α]
    exact hα_ne_one (hp (lbl (p 0 * αval)) α α heq).1
  · intro hL
    obtain ⟨p, hp⟩ := hL.exists_point
    have heq : evalBlock A (lbl (αval * p 0)) = GaugeClass.dg (α : K) (α : K) * evalBlock A p := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [evalBlock, A, GaugeClass.dg, Matrix.mul_apply, Fin.sum_univ_succ, lbl, α]
    exact hα_ne_one (hp (lbl (αval * p 0)) α α heq).1

end Contrasts

end IntegrableSystems.Simplex.OP3CharP
