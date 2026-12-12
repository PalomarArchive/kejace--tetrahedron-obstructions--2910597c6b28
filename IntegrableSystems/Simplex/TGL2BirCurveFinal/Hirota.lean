module

public import IntegrableSystems.Simplex.TGL2BirCurveFinal.ZeroCorner
public import IntegrableSystems.Simplex.TGL2BirCurveClass.Degree

/-!
# Generic T-GL2-BIR for the Hirota curve families `[[a(t), 1], [1, 0]]` and `[[0, 1], [1, d(t)]]`

With constant off-diagonal entries the lower-left entry separates no labels, so star recovery
must use a diagonal entry instead.

* Star recovery through a diagonal entry (`paths_eq_of_first_star_diag_at`,
  `paths_eq_of_last_star_diag_at`): if the lower-left entry is a nonzero constant `γ`, column `0`
  of the canonical product is `(a₀a₁a₃, γ a₁a₃, γ a₃, γ)` and row `3` is
  `(γ, γ d₃, γ d₃d₄, d₃d₄d₅)`. So an injective nonvanishing upper-left (lower-right) entry
  recovers the first (last) vertex star.
* `[[a, 1], [1, 0]]` with `a = α t + β`, `α ≠ 0` (`hirota_upper`): entries `(0,0)`, `(1,0)`,
  `(0,1)` are `a(u) a(v) = a(x) a(y)`, `a(v) = a(x) + a(z)`, `a(u) + a(w) = a(y)` (the Hirota
  map in the values of `a`). Dominance: `dominantSteps_pair`. Recovery: first star.
* `[[0, 1], [1, d]]` with `d = δ₁ t + δ₀`, `δ₁ ≠ 0` (`hirota_lower`): entries `(1,2)`, `(2,1)`,
  `(2,2)` are `d(u) + d(w) = d(y)`, `d(v) = d(x) + d(z)`, `d(v) d(w) = d(y) d(z)`. Recovery: last
  star.
* Degree (`natDegree_le_one_hirota_upper`, `natDegree_le_one_hirota_lower`): over an
  algebraically closed field of characteristic zero, generic uniqueness of the output forces
  `deg a ≤ 1` (resp. `deg d ≤ 1`). Along the first slice the middle output satisfies
  `a(v(x)) = a(x) + a(z)`; if `deg a ≥ 2`, `TGL2BirCurveClass.tail_eq_of_fibrewise` with slope `1`
  gives `a(z) = 0`, false for generic `z`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2BirCurveFinal

open MvPolynomial Matrix
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TrackT.InvertibleLaxEmbedding
open IntegrableSystems.Simplex.TGL2BirCurve
open IntegrableSystems.Simplex.TGL2Algebraic (Generically stateOf tripleOf evalBlock)
open IntegrableSystems.Simplex.TGL2BirCurveGeneric
open IntegrableSystems.Simplex.TGL2BirCurveGeneric2
open IntegrableSystems.Simplex.TGL2BirCurveGeneric.LowerTriangular
  (lbl lbl_zero cv cinv cv_cinv cinv_cv cv_injective av ratOn_cv ratOn_av ratOn_cinv exists_poly
    qx ratOn_qx exists_label)

section AtState

variable {K X : Type*} [Field K]

variable (A : X → Matrix (Fin 2) (Fin 2) K) (R : Triple X → Triple X) (G : Triple X → Prop)
  (hG : ∀ q, G q → ∀ q', LocalEquation A q q' ↔ q' = R q)

include hG

/-- **First-star recovery through the upper-left entry**, for a constant nonzero lower-left
entry. -/
theorem paths_eq_of_first_star_diag_at {γ : K} (hγ : γ ≠ 0) (hc : ∀ x, A x 1 0 = γ)
    (hinj : ∀ x y, A x 0 0 = A y 0 0 → x = y) (s : State X)
    (hs : PathsDomain R G s) (hdet : ∀ m : Fin 6, (A (rightPath R s m)).det ≠ 0)
    (ha : ∀ m : Fin 6, A (rightPath R s m) 0 0 ≠ 0) :
    leftPath R s = rightPath R s := by
  have hloc : ∀ q, G q → LocalEquation A q (R q) := fun q hq ↦ (hG q hq (R q)).mpr rfl
  have hp := canonicalProduct_paths_of_local A R G hloc s hs
  have hf (i : Fin 4) := congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M i 0) hp
  simp only [forward_first_column] at hf
  have h3 : leftPath R s 3 = rightPath R s 3 := by
    have e : A (leftPath R s 1) 1 0 * A (leftPath R s 3) 0 0 =
        A (rightPath R s 1) 1 0 * A (rightPath R s 3) 0 0 := hf 2
    simp only [hc] at e
    exact hinj _ _ (mul_left_cancel₀ hγ e)
  have h1 : leftPath R s 1 = rightPath R s 1 := by
    have e : A (leftPath R s 0) 1 0 * A (leftPath R s 1) 0 0 * A (leftPath R s 3) 0 0 =
        A (rightPath R s 0) 1 0 * A (rightPath R s 1) 0 0 * A (rightPath R s 3) 0 0 := hf 1
    rw [h3] at e
    simp only [hc] at e
    exact hinj _ _ (mul_left_cancel₀ hγ (mul_right_cancel₀ (ha 3) e))
  have h0 : leftPath R s 0 = rightPath R s 0 := by
    have e : A (leftPath R s 0) 0 0 * A (leftPath R s 1) 0 0 * A (leftPath R s 3) 0 0 =
        A (rightPath R s 0) 0 0 * A (rightPath R s 1) 0 0 * A (rightPath R s 3) 0 0 := hf 0
    rw [h1, h3] at e
    exact hinj _ _ (mul_right_cancel₀ (ha 1) (mul_right_cancel₀ (ha 3) e))
  have he := face_product_eq_of_star (factor A) (disjointCommute A) _ _
    (congrArg (factor A 0) h0) (congrArg (factor A 1) h1) (congrArg (factor A 3) h3)
    (factor_isUnit_of_det A _ _ (hdet 0)) (factor_isUnit_of_det A _ _ (hdet 1))
    (factor_isUnit_of_det A _ _ (hdet 3)) hp
  let q := readTriple (step₁₃₄ R (step₁₂₄ R (step₁₂₃ R s))) 2 4 5
  have hGq : G q := (hs 3).1
  have hq : readTriple (leftPath R s) 2 4 5 = R q := by
    simp [q, leftPath, step₂₃₄, onTriple, readTriple]
  have hl : LocalUniqueness.LocalRelation (factor A) 2 4 5 q
      (readTriple (rightPath R s) 2 4 5) := by
    simpa only [LocalUniqueness.LocalRelation, LocalRefactorization, ← hq,
      readTriple, mul_assoc, he] using (refactorizes_of_local A R G hloc).face234 q hGq
  have ht := ((hG q hGq _).mp ((localRelation_iff A 3 q _).mp hl)).trans hq.symm
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact (congrArg (fun q : Triple X ↦ q.1) ht).symm
  · exact h3
  · exact (congrArg (fun q : Triple X ↦ q.2.1) ht).symm
  · exact (congrArg (fun q : Triple X ↦ q.2.2) ht).symm

/-- **Last-star recovery through the lower-right entry**, for a constant nonzero lower-left
entry. -/
theorem paths_eq_of_last_star_diag_at {γ : K} (hγ : γ ≠ 0) (hc : ∀ x, A x 1 0 = γ)
    (hinj : ∀ x y, A x 1 1 = A y 1 1 → x = y) (s : State X)
    (hs : PathsDomain R G s) (hdet : ∀ m : Fin 6, (A (rightPath R s m)).det ≠ 0)
    (hd : ∀ m : Fin 6, A (rightPath R s m) 1 1 ≠ 0) :
    leftPath R s = rightPath R s := by
  have hloc : ∀ q, G q → LocalEquation A q (R q) := fun q hq ↦ (hG q hq (R q)).mpr rfl
  have hp := canonicalProduct_paths_of_local A R G hloc s hs
  have hf (j : Fin 4) := congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M 3 j) hp
  simp only [forward_last_row] at hf
  have h3 : leftPath R s 3 = rightPath R s 3 := by
    have e : A (leftPath R s 3) 1 1 * A (leftPath R s 4) 1 0 =
        A (rightPath R s 3) 1 1 * A (rightPath R s 4) 1 0 := hf 1
    simp only [hc] at e
    exact hinj _ _ (mul_right_cancel₀ hγ e)
  have h4 : leftPath R s 4 = rightPath R s 4 := by
    have e : A (leftPath R s 3) 1 1 * A (leftPath R s 4) 1 1 * A (leftPath R s 5) 1 0 =
        A (rightPath R s 3) 1 1 * A (rightPath R s 4) 1 1 * A (rightPath R s 5) 1 0 := hf 2
    rw [h3] at e
    simp only [hc] at e
    exact hinj _ _ (mul_left_cancel₀ (hd 3) (mul_right_cancel₀ hγ e))
  have h5 : leftPath R s 5 = rightPath R s 5 := by
    have e : A (leftPath R s 3) 1 1 * A (leftPath R s 4) 1 1 * A (leftPath R s 5) 1 1 =
        A (rightPath R s 3) 1 1 * A (rightPath R s 4) 1 1 * A (rightPath R s 5) 1 1 := hf 3
    rw [h3, h4] at e
    exact hinj _ _ (mul_left_cancel₀ (mul_ne_zero (hd 3) (hd 4)) e)
  have he := face_product_eq_of_last_star (factor A) _ _
    (congrArg (factor A 3) h3) (congrArg (factor A 4) h4) (congrArg (factor A 5) h5)
    (factor_isUnit_of_det A _ _ (hdet 3)) (factor_isUnit_of_det A _ _ (hdet 4))
    (factor_isUnit_of_det A _ _ (hdet 5)) hp
  let q := readTriple (step₁₂₄ R (step₁₃₄ R (step₂₃₄ R s))) 0 1 2
  have hGq : G q := (hs 3).2
  have hq : readTriple (rightPath R s) 0 1 2 = R q := by
    simp [q, rightPath, step₁₂₃, onTriple, readTriple]
  have hl : LocalUniqueness.LocalRelation (factor A) 0 1 2 q
      (readTriple (leftPath R s) 0 1 2) := by
    simpa only [LocalUniqueness.LocalRelation, LocalRefactorization, ← hq,
      readTriple, mul_assoc, ← he] using (refactorizes_of_local A R G hloc).face123 q hGq
  have ht := ((hG q hGq _).mp ((localRelation_iff A 0 q _).mp hl)).trans hq.symm
  funext i
  fin_cases i
  · simpa [readTriple] using congrArg (fun q : Triple X ↦ q.1) ht
  · exact congrArg (fun q : Triple X ↦ q.2.1) ht
  · exact congrArg (fun q : Triple X ↦ q.2.2) ht
  · exact h3
  · exact h4
  · exact h5

end AtState

section GenericStar

variable {K : Type*} [Field K] {n : ℕ} {R : Triple (Fin n → K) → Triple (Fin n → K)}
  (A : (Fin n → K) → Matrix (Fin 2) (Fin 2) K)

/-- Generic first-star recovery through the upper-left entry. -/
theorem generically_tetrahedron_of_first_star_diag (hR : DominantSteps R)
    (hloc : Generically fun y : Fin 3 × Fin n → K ↦
      ∀ q', LocalEquation A (tripleOf y) q' ↔ q' = R (tripleOf y))
    {γ : K} (hγ : γ ≠ 0) (hc : ∀ p, A p 1 0 = γ) (hinj : ∀ p p', A p 0 0 = A p' 0 0 → p = p')
    (ha : Generically fun p : Fin n → K ↦ A p 0 0 ≠ 0)
    (hdet : Generically fun p : Fin n → K ↦ (A p).det ≠ 0) :
    Generically fun x : Fin 6 × Fin n → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) :=
  ((generically_pathsDomain hR hloc).and (generically_rightPath hR (hdet.and ha))).mono
    fun x hx ↦ paths_eq_of_first_star_diag_at A R (fun q ↦ ∀ q', LocalEquation A q q' ↔ q' = R q)
      (fun _ hq ↦ hq) hγ hc hinj (stateOf x) hx.1 (fun m ↦ (hx.2 m).1) (fun m ↦ (hx.2 m).2)

/-- Generic last-star recovery through the lower-right entry. -/
theorem generically_tetrahedron_of_last_star_diag (hR : DominantSteps R)
    (hloc : Generically fun y : Fin 3 × Fin n → K ↦
      ∀ q', LocalEquation A (tripleOf y) q' ↔ q' = R (tripleOf y))
    {γ : K} (hγ : γ ≠ 0) (hc : ∀ p, A p 1 0 = γ) (hinj : ∀ p p', A p 1 1 = A p' 1 1 → p = p')
    (hd : Generically fun p : Fin n → K ↦ A p 1 1 ≠ 0)
    (hdet : Generically fun p : Fin n → K ↦ (A p).det ≠ 0) :
    Generically fun x : Fin 6 × Fin n → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) :=
  ((generically_pathsDomain hR hloc).and (generically_rightPath hR (hdet.and hd))).mono
    fun x hx ↦ paths_eq_of_last_star_diag_at A R (fun q ↦ ∀ q', LocalEquation A q q' ↔ q' = R q)
      (fun _ hq ↦ hq) hγ hc hinj (stateOf x) hx.1 (fun m ↦ (hx.2 m).1) (fun m ↦ (hx.2 m).2)

end GenericStar

section Families

variable {K : Type*} [Field K]

/-- The affine coordinate `α t + β` as a polynomial. -/
noncomputable def affinePoly (α β : K) : MvPolynomial (Fin 1) K := C α * X 0 + C β

theorem av_affinePoly (α β : K) (p : Fin 1 → K) : av (affinePoly α β) p = cv α β p := by
  simp [av, affinePoly, cv]

theorem affinePoly_ne_zero {α : K} (hα : α ≠ 0) (β : K) : affinePoly α β ≠ 0 := by
  intro h
  have e1 := congrArg (eval (fun _ ↦ (1 : K))) h
  have e0 := congrArg (eval (fun _ ↦ (0 : K))) h
  simp [affinePoly] at e1 e0
  rw [e0, add_zero] at e1
  exact hα e1

/-- A generic label avoids the root of `α t + β`. -/
theorem generically_cv_ne_zero {α : K} (hα : α ≠ 0) (β : K) :
    Generically fun p : Fin 1 → K ↦ cv α β p ≠ 0 :=
  (generically_eval_ne_zero (affinePoly_ne_zero hα β)).mono fun p hp ↦ by
    rwa [← av_affinePoly]

/-- Every property that always holds is generic. -/
theorem generically_of_forall {σ : Type*} {P : (σ → K) → Prop} (h : ∀ x, P x) : Generically P :=
  ⟨1, one_ne_zero, fun x _ ↦ h x⟩

section Upper

variable (α β : K)

/-- The block `[[α t + β, 1], [1, 0]]`. -/
def hirotaUpper (p : Fin 1 → K) : Matrix (Fin 2) (Fin 2) K := !![cv α β p, 1; 1, 0]

/-- The three left-hand sides. -/
def huL (q : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (lbl (cv α β q.1 * cv α β q.2.1), lbl (cv α β q.2.1), lbl (cv α β q.1 + cv α β q.2.2))

/-- The three right-hand sides. -/
def huG (q : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (lbl (cv α β q.1 * cv α β q.2.1), lbl (cv α β q.1 + cv α β q.2.2), lbl (cv α β q.2.1))

/-- A right inverse of `huL`. -/
def huΨ (t : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (cinv α β (t.1 0 / t.2.1 0), cinv α β (t.2.1 0), cinv α β (t.2.2 0 - t.1 0 / t.2.1 0))

variable {α β}

theorem hu_rel {q q' : Triple (Fin 1 → K)} (h : LocalEquation (hirotaUpper α β) q q') :
    huL α β q' = huG α β q := by
  have e00 := congrFun (congrFun h 0) 0
  have e10 := congrFun (congrFun h 1) 0
  have e01 := congrFun (congrFun h 0) 1
  simp [emb12, emb13, emb23, hirotaUpper, Matrix.mul_apply, Fin.sum_univ_succ] at e00 e10 e01
  have f00 : cv α β q'.1 * cv α β q'.2.1 = cv α β q.1 * cv α β q.2.1 := by
    linear_combination e00
  have f10 : cv α β q'.2.1 = cv α β q.1 + cv α β q.2.2 := by linear_combination e10
  have f01 : cv α β q'.1 + cv α β q'.2.2 = cv α β q.2.1 := by linear_combination e01
  simp only [huL, huG]
  rw [f00, f10, f01]

theorem hu_psi (hα : α ≠ 0) (t : Triple (Fin 1 → K)) (hQ : t.2.1 0 ≠ 0) :
    huL α β (huΨ α β t) = t := by
  simp only [huL, huΨ, cv_cinv hα]
  have e : t.1 0 / t.2.1 0 + (t.2.2 0 - t.1 0 / t.2.1 0) = t.2.2 0 := by ring
  rw [div_mul_cancel₀ _ hQ, e, lbl_zero, lbl_zero, lbl_zero]

variable [Infinite K]

/-- **The Hirota family `[[α t + β, 1], [1, 0]]`.** -/
theorem hirotaUpper_tetrahedron (hα : α ≠ 0) (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (hirotaUpper α β) (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hrev : Generically fun y : Fin 3 × Fin 1 → K ↦
      LocalEquation (hirotaUpper α β) (R' (tripleOf y)) (tripleOf y)) :
    Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  obtain ⟨hR, -⟩ := dominantSteps_pair (hirotaUpper α β) (Λ := huL α β) (Γ := huG α β)
    (Ψ := huΨ α β) (fun q q' h ↦ hu_rel h)
    (fun i j k ↦ ratOn_stepC (huL α β) i j k
      (fun _ ↦ (ratOn_cv α β (ratOn_qx i j k 0).1).mul (ratOn_cv α β (ratOn_qx i j k 0).2.1))
      (fun _ ↦ ratOn_cv α β (ratOn_qx i j k 0).2.1)
      (fun _ ↦ (ratOn_cv α β (ratOn_qx i j k 0).1).add (ratOn_cv α β (ratOn_qx i j k 0).2.2)))
    (fun i j k ↦ ratOn_stepC (huG α β) i j k
      (fun _ ↦ (ratOn_cv α β (ratOn_qx i j k 0).1).mul (ratOn_cv α β (ratOn_qx i j k 0).2.1))
      (fun _ ↦ (ratOn_cv α β (ratOn_qx i j k 0).1).add (ratOn_cv α β (ratOn_qx i j k 0).2.2))
      (fun _ ↦ ratOn_cv α β (ratOn_qx i j k 0).2.1))
    ((generically_coord_ne_zero 1).mono fun y hy ↦ hu_psi hα _ hy)
    (hloc.mono fun y hy ↦ (hy _).mpr rfl) hrev
  refine generically_tetrahedron_of_first_star_diag (hirotaUpper α β) hR hloc one_ne_zero
    (fun p ↦ by simp [hirotaUpper]) (fun p p' h ↦ cv_injective hα (by simpa [hirotaUpper] using h))
    ((generically_cv_ne_zero hα β).mono fun p hp ↦ by simpa [hirotaUpper] using hp)
    (generically_of_forall fun p ↦ by simp [hirotaUpper, Matrix.det_fin_two])

end Upper

section Lower

variable (δ₁ δ₀ : K)

/-- The block `[[0, 1], [1, δ₁ t + δ₀]]`. -/
def hirotaLower (p : Fin 1 → K) : Matrix (Fin 2) (Fin 2) K := !![0, 1; 1, cv δ₁ δ₀ p]

/-- The three left-hand sides. -/
def hlL (q : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (lbl (cv δ₁ δ₀ q.1 + cv δ₁ δ₀ q.2.2), lbl (cv δ₁ δ₀ q.2.1),
    lbl (cv δ₁ δ₀ q.2.1 * cv δ₁ δ₀ q.2.2))

/-- The three right-hand sides. -/
def hlG (q : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (lbl (cv δ₁ δ₀ q.2.1), lbl (cv δ₁ δ₀ q.1 + cv δ₁ δ₀ q.2.2),
    lbl (cv δ₁ δ₀ q.2.1 * cv δ₁ δ₀ q.2.2))

/-- A right inverse of `hlL`. -/
def hlΨ (t : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (cinv δ₁ δ₀ (t.1 0 - t.2.2 0 / t.2.1 0), cinv δ₁ δ₀ (t.2.1 0), cinv δ₁ δ₀ (t.2.2 0 / t.2.1 0))

variable {δ₁ δ₀}

theorem hl_rel {q q' : Triple (Fin 1 → K)} (h : LocalEquation (hirotaLower δ₁ δ₀) q q') :
    hlL δ₁ δ₀ q' = hlG δ₁ δ₀ q := by
  have e12 := congrFun (congrFun h 1) 2
  have e21 := congrFun (congrFun h 2) 1
  have e22 := congrFun (congrFun h 2) 2
  simp [emb12, emb13, emb23, hirotaLower, Matrix.mul_apply, Fin.sum_univ_succ] at e12 e21 e22
  have f12 : cv δ₁ δ₀ q'.1 + cv δ₁ δ₀ q'.2.2 = cv δ₁ δ₀ q.2.1 := by linear_combination e12
  have f21 : cv δ₁ δ₀ q'.2.1 = cv δ₁ δ₀ q.1 + cv δ₁ δ₀ q.2.2 := by linear_combination e21
  have f22 : cv δ₁ δ₀ q'.2.1 * cv δ₁ δ₀ q'.2.2 = cv δ₁ δ₀ q.2.1 * cv δ₁ δ₀ q.2.2 := by
    linear_combination e22
  simp only [hlL, hlG]
  rw [f12, f22, f21]

theorem hl_psi (hδ : δ₁ ≠ 0) (t : Triple (Fin 1 → K)) (hQ : t.2.1 0 ≠ 0) :
    hlL δ₁ δ₀ (hlΨ δ₁ δ₀ t) = t := by
  simp only [hlL, hlΨ, cv_cinv hδ]
  have e : t.1 0 - t.2.2 0 / t.2.1 0 + t.2.2 0 / t.2.1 0 = t.1 0 := by ring
  rw [mul_div_cancel₀ _ hQ, e, lbl_zero, lbl_zero, lbl_zero]

variable [Infinite K]

/-- **The Hirota family `[[0, 1], [1, δ₁ t + δ₀]]`.** -/
theorem hirotaLower_tetrahedron (hδ : δ₁ ≠ 0) (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (hirotaLower δ₁ δ₀) (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hrev : Generically fun y : Fin 3 × Fin 1 → K ↦
      LocalEquation (hirotaLower δ₁ δ₀) (R' (tripleOf y)) (tripleOf y)) :
    Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  obtain ⟨hR, -⟩ := dominantSteps_pair (hirotaLower δ₁ δ₀) (Λ := hlL δ₁ δ₀) (Γ := hlG δ₁ δ₀)
    (Ψ := hlΨ δ₁ δ₀) (fun q q' h ↦ hl_rel h)
    (fun i j k ↦ ratOn_stepC (hlL δ₁ δ₀) i j k
      (fun _ ↦ (ratOn_cv δ₁ δ₀ (ratOn_qx i j k 0).1).add (ratOn_cv δ₁ δ₀ (ratOn_qx i j k 0).2.2))
      (fun _ ↦ ratOn_cv δ₁ δ₀ (ratOn_qx i j k 0).2.1)
      (fun _ ↦ (ratOn_cv δ₁ δ₀ (ratOn_qx i j k 0).2.1).mul
        (ratOn_cv δ₁ δ₀ (ratOn_qx i j k 0).2.2)))
    (fun i j k ↦ ratOn_stepC (hlG δ₁ δ₀) i j k
      (fun _ ↦ ratOn_cv δ₁ δ₀ (ratOn_qx i j k 0).2.1)
      (fun _ ↦ (ratOn_cv δ₁ δ₀ (ratOn_qx i j k 0).1).add (ratOn_cv δ₁ δ₀ (ratOn_qx i j k 0).2.2))
      (fun _ ↦ (ratOn_cv δ₁ δ₀ (ratOn_qx i j k 0).2.1).mul
        (ratOn_cv δ₁ δ₀ (ratOn_qx i j k 0).2.2)))
    ((generically_coord_ne_zero 1).mono fun y hy ↦ hl_psi hδ _ hy)
    (hloc.mono fun y hy ↦ (hy _).mpr rfl) hrev
  refine generically_tetrahedron_of_last_star_diag (hirotaLower δ₁ δ₀) hR hloc one_ne_zero
    (fun p ↦ by simp [hirotaLower]) (fun p p' h ↦ cv_injective hδ (by simpa [hirotaLower] using h))
    ((generically_cv_ne_zero hδ δ₀).mono fun p hp ↦ by simpa [hirotaLower] using hp)
    (generically_of_forall fun p ↦ by simp [hirotaLower, Matrix.det_fin_two])

end Lower

section Polynomial

variable [Infinite K]

/-- **`[[α X + β, 1], [1, 0]]` as a polynomial matrix**, `α ≠ 0`: the conclusion of
`TGL2Birational.BirationalClaim K 1`. -/
theorem hirota_upper (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K)) {α β : K}
    (hα : α ≠ 0) (h00 : A 0 0 = C α * X 0 + C β) (h01 : A 0 1 = 1) (h10 : A 1 0 = 1)
    (h11 : A 1 1 = 0) (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (evalBlock A) (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hinv : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q, LocalEquation (evalBlock A) q (tripleOf y) ↔ q = R' (tripleOf y)) :
    Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  have hE : evalBlock A = hirotaUpper α β := by
    funext p
    ext i j
    fin_cases i <;> fin_cases j <;> simp [evalBlock, hirotaUpper, h00, h01, h10, h11, cv]
  rw [hE] at hloc hinv
  exact hirotaUpper_tetrahedron hα R R' hloc (hinv.mono fun y hy ↦ (hy _).mpr rfl)

/-- **`[[0, 1], [1, δ₁ X + δ₀]]` as a polynomial matrix**, `δ₁ ≠ 0`. -/
theorem hirota_lower (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K)) {δ₁ δ₀ : K}
    (hδ : δ₁ ≠ 0) (h00 : A 0 0 = 0) (h01 : A 0 1 = 1) (h10 : A 1 0 = 1)
    (h11 : A 1 1 = C δ₁ * X 0 + C δ₀) (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (evalBlock A) (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hinv : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q, LocalEquation (evalBlock A) q (tripleOf y) ↔ q = R' (tripleOf y)) :
    Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  have hE : evalBlock A = hirotaLower δ₁ δ₀ := by
    funext p
    ext i j
    fin_cases i <;> fin_cases j <;> simp [evalBlock, hirotaLower, h00, h01, h10, h11, cv]
  rw [hE] at hloc hinv
  exact hirotaLower_tetrahedron hδ R R' hloc (hinv.mono fun y hy ↦ (hy _).mpr rfl)

end Polynomial

end Families

section Degree

open Polynomial TGL2BirCurveClass
open IntegrableSystems.Simplex.TGL2BirCurveGeneric.Classification (curveBlock)

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- **`[[a, 1], [1, 0]]`: generic uniqueness forces `deg a ≤ 1`.** -/
theorem natDegree_le_one_hirota_upper (a : K[X]) (ha : a ≠ 0) (R : Triple K → Triple K)
    (h : Generically fun q : Fin 3 → K ↦ UniqueAt (curveBlock a 1 1 0) R (q 0, q 1, q 2)) :
    a.natDegree ≤ 1 := by
  by_contra hm
  have hm2 : 2 ≤ a.natDegree := by omega
  obtain ⟨pt, hfin, hz⟩ :=
    ((generically_slice_first h).and (generically_eval_ne_zero ha 1)).exists_point
  set S := {x : K | UniqueAt (curveBlock a 1 1 0) R (x, pt 0, pt 1)}
  have hS : S.Infinite := infinite_of_finite_not hfin
  obtain ⟨N, D, hD, H⟩ := exists_rational_output a 1 1 0
    ![Polynomial.X, Polynomial.C (pt 0), Polynomial.C (pt 1)] R S hS
    (fun x hx ↦ by rw [inTriple_first]; exact hx) 1
  simp only [inTriple_first] at H
  have key := tail_eq_of_fibrewise hm2 one_ne_zero (fun x ↦ (R (x, pt 0, pt 1)).2.1) N D hD
    (β := a.eval (pt 1)) ((infinite_inter_ne_zero hS hD).mono fun x hx ↦ by
      obtain ⟨hxS, hD0⟩ := hx
      refine ⟨hD0, ?_, H x hxS hD0⟩
      have e := entry21 a 1 1 0 ((hxS _).mpr rfl)
      simp only [eval_one, one_mul, mul_one] at e
      rw [e, one_mul])
  rw [sub_self, mul_zero] at key
  exact hz key

/-- **`[[0, 1], [1, d]]`: generic uniqueness forces `deg d ≤ 1`.** -/
theorem natDegree_le_one_hirota_lower (d : K[X]) (hd : d ≠ 0) (R : Triple K → Triple K)
    (h : Generically fun q : Fin 3 → K ↦ UniqueAt (curveBlock 0 1 1 d) R (q 0, q 1, q 2)) :
    d.natDegree ≤ 1 := by
  by_contra hm
  have hm2 : 2 ≤ d.natDegree := by omega
  obtain ⟨pt, hfin, hz⟩ :=
    ((generically_slice_first h).and (generically_eval_ne_zero hd 1)).exists_point
  set S := {x : K | UniqueAt (curveBlock 0 1 1 d) R (x, pt 0, pt 1)}
  have hS : S.Infinite := infinite_of_finite_not hfin
  obtain ⟨N, D, hD, H⟩ := exists_rational_output 0 1 1 d
    ![Polynomial.X, Polynomial.C (pt 0), Polynomial.C (pt 1)] R S hS
    (fun x hx ↦ by rw [inTriple_first]; exact hx) 1
  simp only [inTriple_first] at H
  have key := tail_eq_of_fibrewise hm2 one_ne_zero (fun x ↦ (R (x, pt 0, pt 1)).2.1) N D hD
    (β := d.eval (pt 1)) ((infinite_inter_ne_zero hS hD).mono fun x hx ↦ by
      obtain ⟨hxS, hD0⟩ := hx
      refine ⟨hD0, ?_, H x hxS hD0⟩
      have e := entry32 0 1 1 d ((hxS _).mpr rfl)
      simp only [eval_one, one_mul, mul_one] at e
      rw [e]
      ring)
  rw [sub_self, mul_zero] at key
  exact hz key

end Degree

end IntegrableSystems.Simplex.TGL2BirCurveFinal
