module

public import IntegrableSystems.Simplex.TGL2BirCurveFinal.General

/-!
# Generic T-GL2-BIR for curve families with a vanishing diagonal entry and a coordinate entry

Let `A(t) = [[a(t), b(t)], [c₁ t + c₀, d(t)]]` (`TGL2BirCurveGeneric2.LowerLeftFamily`) with
`c₁ ≠ 0` and exactly one diagonal entry identically zero. `LowerLeft.lean` assumes `a ≠ 0` and
`d ≠ 0`; here the explicit local formulas change, and dominance of the step maps is proved from
three entries through `dominantSteps_pair` (`General.lean`), for the output map and the input
map at once.

* `a ≡ 0`. Entries `(2,0)`, `(2,1)`, `(1,1)` read
  `c(v) = c(x) c(z)`, `c(w) d(v) = b(x) c(y) d(z) + c(z) d(x)`, `b(v) c(u) c(w) = b(x) b(z) c(y)`.
  The left-hand sides `Λ(u, v, w) = (b(v) c(u) c(w), c(v), c(w) d(v))` have the right inverse
  `v = c⁻¹(Q)`, `w = c⁻¹(S / d(v))`, `u = c⁻¹(P d(v) / (b(v) S))` where `b(v) d(v) S ≠ 0`.
  Recovery: last star, with `d` generically nonzero (`generically_tetrahedron_of_last_star'`).
* `d ≡ 0`. Entries `(1,0)`, `(2,0)`, `(1,1)` read
  `a(v) c(u) = a(x) b(z) c(y) + a(z) c(x)`, `c(v) = c(x) c(z)`, `b(v) c(u) c(w) = b(x) b(z) c(y)`,
  with right inverse `v = c⁻¹(Q)`, `u = c⁻¹(P / a(v))`, `w = c⁻¹(S a(v) / (b(v) P))`.
  Recovery: first star, with `a` generically nonzero.

Main results (over every infinite field):

* `zeroCorner_lowerLeft`: for a polynomial matrix `A` with `A 1 0 = c₁ X + c₀`, `c₁ ≠ 0`,
  `det A ≠ 0`, and `A 0 0 = 0, A 1 1 ≠ 0` or `A 1 1 = 0, A 0 0 ≠ 0`, generic two-sided
  uniqueness gives dominant step maps for both local maps and the tetrahedron equation of `R`.
* `zeroCorner_upperRight`: the same with `A 0 1 = b₁ X + b₀`, `b₁ ≠ 0`, by transposition and
  `tetrahedron_of_inverse_two_sided`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2BirCurveFinal

open MvPolynomial Matrix
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic (Generically stateOf tripleOf evalBlock)
open IntegrableSystems.Simplex.TGL2BirCurveGeneric
open IntegrableSystems.Simplex.TGL2BirCurveGeneric2
open IntegrableSystems.Simplex.TGL2BirCurveGeneric.LowerTriangular
  (lbl lbl_zero cv cinv cv_cinv cinv_cv cv_injective av ratOn_cv ratOn_av ratOn_cinv exists_poly
    qx ratOn_qx exists_label)

variable {K : Type*} [Field K]

section GenericLabels

variable [Infinite K]

/-- `P(c⁻¹(y_m))` is generically nonzero for a nonzero polynomial `P`. -/
theorem generically_av_cinv_ne_zero {P : MvPolynomial (Fin 1) K} (hP : P ≠ 0) {c₁ : K}
    (c₀ : K) (hc : c₁ ≠ 0) (m : Fin 3) :
    Generically fun y : Fin 3 × Fin 1 → K ↦ av P (cinv c₁ c₀ (y (m, 0))) ≠ 0 := by
  obtain ⟨E, hE⟩ := exists_poly (σ := Fin 3 × Fin 1) (K := K)
    (ratOn_av P (f := fun y ↦ cinv c₁ c₀ (y (m, 0)))
      fun l ↦ ratOn_cinv c₁ c₀ (RatOn.coord (m, 0)) l)
  obtain ⟨ρ, hρ⟩ := exists_label hP
  have hE0 : E ≠ 0 := by
    rintro rfl
    have e := hE fun _ ↦ cv c₁ c₀ ρ
    simp only [map_zero, cinv_cv hc] at e
    exact hρ e
  exact (generically_eval_ne_zero hE0).mono fun y hy ↦ by rwa [hE]

omit [Infinite K] in
/-- A coordinate is generically nonzero. -/
theorem generically_coord_ne_zero (m : Fin 3) :
    Generically fun y : Fin 3 × Fin 1 → K ↦ y (m, 0) ≠ 0 :=
  (generically_eval_ne_zero (X_ne_zero (m, 0))).mono fun y hy ↦ by simpa using hy

end GenericLabels

namespace ZeroCorner

variable (F : LowerLeftFamily K)

/-- Entry `(1,1)`: `a(w) d(u) + b(v) c(u) c(w) = a(z) d(x) + b(x) b(z) c(y)`. -/
theorem entry11 {q q' : Triple (Fin 1 → K)} (h : LocalEquation F.blk q q') :
    av F.a q'.2.2 * av F.d q'.1 + av F.b q'.2.1 * F.c q'.1 * F.c q'.2.2 =
      av F.a q.2.2 * av F.d q.1 + av F.b q.1 * av F.b q.2.2 * F.c q.2.1 := by
  have e := congrFun (congrFun h 1) 1
  simp [emb12, emb13, emb23, LowerLeftFamily.blk, Matrix.mul_apply, Fin.sum_univ_succ] at e
  linear_combination e

section UpperLeft

/-- The three left-hand sides when `a ≡ 0`. -/
def zaL (q : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (lbl (av F.b q.2.1 * F.c q.1 * F.c q.2.2), lbl (F.c q.2.1), lbl (F.c q.2.2 * av F.d q.2.1))

/-- The three right-hand sides when `a ≡ 0`. -/
def zaG (q : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (lbl (av F.b q.1 * av F.b q.2.2 * F.c q.2.1), lbl (F.c q.1 * F.c q.2.2), lbl (F.nw q))

/-- A right inverse of `zaL`. -/
def zaΨ (t : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (F.ci (t.1 0 * av F.d (F.ci (t.2.1 0)) / (av F.b (F.ci (t.2.1 0)) * t.2.2 0)),
    F.ci (t.2.1 0), F.ci (t.2.2 0 / av F.d (F.ci (t.2.1 0))))

theorem za_rel (ha : F.a = 0) {q q' : Triple (Fin 1 → K)} (h : LocalEquation F.blk q q') :
    zaL F q' = zaG F q := by
  obtain ⟨e1, -, e3⟩ := F.entries h
  have e4 := entry11 F h
  have h0 : ∀ p, av F.a p = 0 := fun p ↦ by simp [av, ha]
  simp only [h0, zero_mul, zero_add] at e4
  simp only [LowerLeftFamily.nv, h0, zero_mul, zero_add] at e1
  simp only [zaL, zaG]
  rw [e4, e1, e3]

theorem za_psi (hc : F.c₁ ≠ 0) (t : Triple (Fin 1 → K))
    (hb : av F.b (F.ci (t.2.1 0)) ≠ 0) (hd : av F.d (F.ci (t.2.1 0)) ≠ 0) (hS : t.2.2 0 ≠ 0) :
    zaL F (zaΨ F t) = t := by
  simp only [zaL, zaΨ, LowerLeftFamily.c, LowerLeftFamily.ci, cv_cinv hc]
  simp only [LowerLeftFamily.ci] at hb hd
  generalize av F.b (cinv F.c₁ F.c₀ (t.2.1 0)) = B at hb ⊢
  generalize av F.d (cinv F.c₁ F.c₀ (t.2.1 0)) = D at hd ⊢
  have e1 : B * (t.1 0 * D / (B * t.2.2 0)) * (t.2.2 0 / D) = t.1 0 := by
    field_simp
  rw [e1, div_mul_cancel₀ _ hd, lbl_zero, lbl_zero, lbl_zero]

variable [Infinite K]

theorem za_generically_psi (hc : F.c₁ ≠ 0) (hb : F.b ≠ 0) (hd : F.d ≠ 0) :
    Generically fun y : Fin 3 × Fin 1 → K ↦ zaL F (zaΨ F (tripleOf y)) = tripleOf y :=
  ((generically_av_cinv_ne_zero hb F.c₀ hc 1).and ((generically_av_cinv_ne_zero hd F.c₀ hc 1).and
    (generically_coord_ne_zero 2))).mono fun _ hy ↦ za_psi F hc _ hy.1 hy.2.1 hy.2.2

/-- **`a ≡ 0`, `c` a coordinate.** -/
theorem za_main (hc : F.c₁ ≠ 0) (ha : F.a = 0) (hb : F.b ≠ 0) (hd : F.d ≠ 0)
    (hdet : Generically fun p : Fin 1 → K ↦ (F.blk p).det ≠ 0)
    (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation F.blk (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hrev : Generically fun y : Fin 3 × Fin 1 → K ↦
      LocalEquation F.blk (R' (tripleOf y)) (tripleOf y)) :
    DominantSteps R ∧ DominantSteps R' ∧
      Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  obtain ⟨hR, hR'⟩ := dominantSteps_pair F.blk (Λ := zaL F) (Γ := zaG F) (Ψ := zaΨ F)
    (fun q q' h ↦ za_rel F ha h)
    (fun i j k ↦ ratOn_stepC (zaL F) i j k
      (fun _ ↦ ((LowerLeftFamily.ratOn_av₂ i j k F.b).mul (F.ratOn_c₁ i j k)).mul
        (F.ratOn_c₃ i j k))
      (fun _ ↦ F.ratOn_c₂ i j k)
      (fun _ ↦ (F.ratOn_c₃ i j k).mul (LowerLeftFamily.ratOn_av₂ i j k F.d)))
    (fun i j k ↦ ratOn_stepC (zaG F) i j k
      (fun _ ↦ ((LowerLeftFamily.ratOn_av₁ i j k F.b).mul
        (LowerLeftFamily.ratOn_av₃ i j k F.b)).mul (F.ratOn_c₂ i j k))
      (fun _ ↦ (F.ratOn_c₁ i j k).mul (F.ratOn_c₃ i j k))
      (fun _ ↦ F.ratOn_nw i j k))
    (za_generically_psi F hc hb hd) (hloc.mono fun y hy ↦ (hy _).mpr rfl) hrev
  refine ⟨hR, hR', generically_tetrahedron_of_last_star' F.blk hR hloc
    ((generically_eval_ne_zero hd).mono fun p hp ↦ by simpa [LowerLeftFamily.blk, av] using hp)
    (fun p p' h ↦ cv_injective hc (by simpa [LowerLeftFamily.blk, LowerLeftFamily.c] using h))
    hdet⟩

end UpperLeft

section LowerRight

/-- The three left-hand sides when `d ≡ 0`. -/
def zdL (q : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (lbl (av F.a q.2.1 * F.c q.1), lbl (F.c q.2.1), lbl (av F.b q.2.1 * F.c q.1 * F.c q.2.2))

/-- The three right-hand sides when `d ≡ 0`. -/
def zdG (q : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (lbl (F.nu q), lbl (F.c q.1 * F.c q.2.2), lbl (av F.b q.1 * av F.b q.2.2 * F.c q.2.1))

/-- A right inverse of `zdL`. -/
def zdΨ (t : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (F.ci (t.1 0 / av F.a (F.ci (t.2.1 0))), F.ci (t.2.1 0),
    F.ci (t.2.2 0 * av F.a (F.ci (t.2.1 0)) / (av F.b (F.ci (t.2.1 0)) * t.1 0)))

theorem zd_rel (hd : F.d = 0) {q q' : Triple (Fin 1 → K)} (h : LocalEquation F.blk q q') :
    zdL F q' = zdG F q := by
  obtain ⟨e1, e2, -⟩ := F.entries h
  have e4 := entry11 F h
  have h0 : ∀ p, av F.d p = 0 := fun p ↦ by simp [av, hd]
  simp only [h0, mul_zero, zero_add] at e4
  simp only [LowerLeftFamily.nv, h0, mul_zero, zero_add] at e1
  simp only [zdL, zdG]
  rw [e2, e1, e4]

theorem zd_psi (hc : F.c₁ ≠ 0) (t : Triple (Fin 1 → K))
    (ha : av F.a (F.ci (t.2.1 0)) ≠ 0) (hb : av F.b (F.ci (t.2.1 0)) ≠ 0) (hP : t.1 0 ≠ 0) :
    zdL F (zdΨ F t) = t := by
  simp only [zdL, zdΨ, LowerLeftFamily.c, LowerLeftFamily.ci, cv_cinv hc]
  simp only [LowerLeftFamily.ci] at ha hb
  generalize av F.a (cinv F.c₁ F.c₀ (t.2.1 0)) = A at ha ⊢
  generalize av F.b (cinv F.c₁ F.c₀ (t.2.1 0)) = B at hb ⊢
  have e1 : B * (t.1 0 / A) * (t.2.2 0 * A / (B * t.1 0)) = t.2.2 0 := by
    field_simp
  rw [e1, mul_div_cancel₀ _ ha, lbl_zero, lbl_zero, lbl_zero]

variable [Infinite K]

theorem zd_generically_psi (hc : F.c₁ ≠ 0) (ha : F.a ≠ 0) (hb : F.b ≠ 0) :
    Generically fun y : Fin 3 × Fin 1 → K ↦ zdL F (zdΨ F (tripleOf y)) = tripleOf y :=
  ((generically_av_cinv_ne_zero ha F.c₀ hc 1).and ((generically_av_cinv_ne_zero hb F.c₀ hc 1).and
    (generically_coord_ne_zero 0))).mono fun _ hy ↦ zd_psi F hc _ hy.1 hy.2.1 hy.2.2

/-- **`d ≡ 0`, `c` a coordinate.** -/
theorem zd_main (hc : F.c₁ ≠ 0) (hd : F.d = 0) (ha : F.a ≠ 0) (hb : F.b ≠ 0)
    (hdet : Generically fun p : Fin 1 → K ↦ (F.blk p).det ≠ 0)
    (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation F.blk (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hrev : Generically fun y : Fin 3 × Fin 1 → K ↦
      LocalEquation F.blk (R' (tripleOf y)) (tripleOf y)) :
    DominantSteps R ∧ DominantSteps R' ∧
      Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  obtain ⟨hR, hR'⟩ := dominantSteps_pair F.blk (Λ := zdL F) (Γ := zdG F) (Ψ := zdΨ F)
    (fun q q' h ↦ zd_rel F hd h)
    (fun i j k ↦ ratOn_stepC (zdL F) i j k
      (fun _ ↦ (LowerLeftFamily.ratOn_av₂ i j k F.a).mul (F.ratOn_c₁ i j k))
      (fun _ ↦ F.ratOn_c₂ i j k)
      (fun _ ↦ ((LowerLeftFamily.ratOn_av₂ i j k F.b).mul (F.ratOn_c₁ i j k)).mul
        (F.ratOn_c₃ i j k)))
    (fun i j k ↦ ratOn_stepC (zdG F) i j k
      (fun _ ↦ F.ratOn_nu i j k)
      (fun _ ↦ (F.ratOn_c₁ i j k).mul (F.ratOn_c₃ i j k))
      (fun _ ↦ ((LowerLeftFamily.ratOn_av₁ i j k F.b).mul
        (LowerLeftFamily.ratOn_av₃ i j k F.b)).mul (F.ratOn_c₂ i j k)))
    (zd_generically_psi F hc ha hb) (hloc.mono fun y hy ↦ (hy _).mpr rfl) hrev
  refine ⟨hR, hR', generically_tetrahedron_of_first_star' F.blk hR hloc
    ((generically_eval_ne_zero ha).mono fun p hp ↦ by simpa [LowerLeftFamily.blk, av] using hp)
    (fun p p' h ↦ cv_injective hc (by simpa [LowerLeftFamily.blk, LowerLeftFamily.c] using h))
    hdet⟩

end LowerRight

variable [Infinite K]

/-- Either diagonal entry vanishing identically, the other not. -/
theorem corner_main (hc : F.c₁ ≠ 0)
    (hcorner : (F.a = 0 ∧ F.d ≠ 0) ∨ (F.d = 0 ∧ F.a ≠ 0)) (hb : F.b ≠ 0)
    (hdet : Generically fun p : Fin 1 → K ↦ (F.blk p).det ≠ 0)
    (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation F.blk (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hrev : Generically fun y : Fin 3 × Fin 1 → K ↦
      LocalEquation F.blk (R' (tripleOf y)) (tripleOf y)) :
    DominantSteps R ∧ DominantSteps R' ∧
      Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  rcases hcorner with ⟨ha, hd⟩ | ⟨hd, ha⟩
  · exact za_main F hc ha hb hd hdet R R' hloc hrev
  · exact zd_main F hc hd ha hb hdet R R' hloc hrev

end ZeroCorner

section Polynomial

/-- With one diagonal entry zero, a nonzero determinant forces a nonzero upper-right entry. -/
theorem upperRight_ne_zero_of_corner (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K))
    (hcorner : (A 0 0 = 0 ∧ A 1 1 ≠ 0) ∨ (A 1 1 = 0 ∧ A 0 0 ≠ 0)) (hdet : A.det ≠ 0) :
    A 0 1 ≠ 0 := by
  intro hb
  apply hdet
  rw [Matrix.det_fin_two, hb]
  rcases hcorner with ⟨h0, -⟩ | ⟨h0, -⟩ <;> simp [h0]

/-- With one diagonal entry zero, a nonzero determinant forces a nonzero lower-left entry. -/
theorem lowerLeft_ne_zero_of_corner (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K))
    (hcorner : (A 0 0 = 0 ∧ A 1 1 ≠ 0) ∨ (A 1 1 = 0 ∧ A 0 0 ≠ 0)) (hdet : A.det ≠ 0) :
    A 1 0 ≠ 0 := by
  intro hb
  apply hdet
  rw [Matrix.det_fin_two, hb]
  rcases hcorner with ⟨h0, -⟩ | ⟨h0, -⟩ <;> simp [h0]

variable [Infinite K]

/-- **Lower-left entry of degree one, one diagonal entry identically zero.** Generic two-sided
uniqueness gives dominant step maps for both local maps and the tetrahedron equation of the
output map at a generic state. -/
theorem zeroCorner_lowerLeft (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K))
    {c₁ c₀ : K} (hc : c₁ ≠ 0) (hA : A 1 0 = C c₁ * X 0 + C c₀)
    (hcorner : (A 0 0 = 0 ∧ A 1 1 ≠ 0) ∨ (A 1 1 = 0 ∧ A 0 0 ≠ 0)) (hdet : A.det ≠ 0)
    (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (evalBlock A) (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hinv : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q, LocalEquation (evalBlock A) q (tripleOf y) ↔ q = R' (tripleOf y)) :
    DominantSteps R ∧ DominantSteps R' ∧
      Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  have hb := upperRight_ne_zero_of_corner A hcorner hdet
  have hdet' := generically_evalBlock_det A hdet
  rw [evalBlock_lowerLeft A hA] at hloc hinv hdet'
  exact ZeroCorner.corner_main _ hc hcorner hb hdet' R R' hloc
    (hinv.mono fun y hy ↦ (hy _).mpr rfl)

/-- **Upper-right entry of degree one, one diagonal entry identically zero.** -/
theorem zeroCorner_upperRight (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K))
    {b₁ b₀ : K} (hb : b₁ ≠ 0) (hA : A 0 1 = C b₁ * X 0 + C b₀)
    (hcorner : (A 0 0 = 0 ∧ A 1 1 ≠ 0) ∨ (A 1 1 = 0 ∧ A 0 0 ≠ 0)) (hdet : A.det ≠ 0)
    (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (evalBlock A) (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hinv : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q, LocalEquation (evalBlock A) q (tripleOf y) ↔ q = R' (tripleOf y)) :
    Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  set F : LowerLeftFamily K := ⟨A 0 0, A 1 0, A 1 1, b₁, b₀⟩
  have hc := lowerLeft_ne_zero_of_corner A hcorner hdet
  have hE := evalBlock_upperRight A hA
  have hdet' : Generically fun p : Fin 1 → K ↦ (F.blk p).det ≠ 0 :=
    (generically_evalBlock_det A hdet).mono fun p hp ↦ by
      rwa [hE, Matrix.det_transpose] at hp
  rw [hE] at hloc hinv
  have hfF : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation F.blk (tripleOf y) q' ↔ q' = R' (tripleOf y) :=
    hinv.mono fun y hy q' ↦ (TGL2BirCurve.localEquation_transpose _ _ _).symm.trans (hy q')
  have hrF : Generically fun y : Fin 3 × Fin 1 → K ↦
      LocalEquation F.blk (R (tripleOf y)) (tripleOf y) :=
    hloc.mono fun y hy ↦ (TGL2BirCurve.localEquation_transpose _ _ _).mp ((hy _).mpr rfl)
  obtain ⟨hR', hR, hT'⟩ := ZeroCorner.corner_main F hb hcorner hc hdet' R' R hfF hrF
  exact tetrahedron_of_inverse_two_sided _ hloc hinv hR hR' hT'

end Polynomial

end IntegrableSystems.Simplex.TGL2BirCurveFinal
