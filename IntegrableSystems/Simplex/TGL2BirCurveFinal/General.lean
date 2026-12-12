module

public import IntegrableSystems.Simplex.TGL2BirCurveGeneric2.UpperRight

/-!
# General tools for the last cases of generic T-GL2-BIR on label curves

* `dominant_of_poly_of_comp`: a polynomial map `Γ` is dominant if `Γ ∘ Φ` agrees generically
  with a dominant map, for an arbitrary function `Φ`.
* `dominantSteps_pair`: **dominance of both local maps from three entries.** Let `Λ`, `Γ` be
  polynomial triple maps with `Λ q' = Γ q` whenever `q ↦ q'` solves the local equation, and let
  `Λ` have a generic right inverse `Ψ` (an arbitrary function). If the local equation holds at
  `(q, R q)` for generic input and at `(R' q', q')` for generic output, then the step maps of
  both `R` and `R'` are dominant. Proof: `Λ` is dominant (`dominant_of_rightInverse`); then
  `Γ ∘ R' = Λ` gives dominance of `R'` (`dominant_of_comp_eq`) and of `Γ`
  (`dominant_of_poly_of_comp`), and `Λ ∘ R = Γ` gives dominance of `R`.
* `tetrahedron_of_inverse_two_sided`: under generic two-sided uniqueness with dominant step
  maps, the tetrahedron equation of the input map `R'` implies that of the output map `R`.
* `generically_tetrahedron_of_id`: a map that is generically the identity satisfies the
  tetrahedron equation at a generic state.
* `false_of_const`: a constant family has no generically unique output.
* `eq_zero_of_generically`: a polynomial that vanishes generically is zero.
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
open IntegrableSystems.Simplex.TGL2BirCurveGeneric.LowerTriangular (exists_poly)

variable {K : Type*} [Field K]

section Poly

variable {σ : Type*}

/-- A polynomial that vanishes generically is zero. -/
theorem eq_zero_of_generically [Infinite K] {P : MvPolynomial σ K}
    (h : Generically fun x ↦ eval x P = 0) : P = 0 := by
  obtain ⟨Q, hQ, H⟩ := h
  have hPQ : P * Q = 0 := MvPolynomial.funext fun x ↦ by
    rw [map_mul, map_zero]
    by_cases hx : eval x Q = 0
    · rw [hx, mul_zero]
    · rw [H x hx, zero_mul]
  exact (mul_eq_zero.mp hPQ).resolve_right hQ

/-- **A polynomial map is dominant if some composite with it is.** `Φ` is an arbitrary
function. -/
theorem dominant_of_poly_of_comp [Infinite K] {Φ Γ Λ : (σ → K) → (σ → K)}
    (Gp : σ → MvPolynomial σ K) (hΓ : ∀ x j, Γ x j = eval x (Gp j)) (hΛ : Dominant Λ)
    (h : Generically fun x ↦ Γ (Φ x) = Λ x) : Dominant Γ := by
  intro P hP
  have hev : ∀ x, eval (Γ x) P = eval x (aeval Gp P) := by
    intro x
    rw [TGL2BirCurveGeneric2.eval_aeval]
    have e : Γ x = fun j ↦ eval x (Gp j) := funext (hΓ x)
    rw [e]
  have hG : aeval Gp P ≠ 0 := by
    intro h0
    obtain ⟨x, hx, he⟩ := ((hΛ P hP).and h).exists_point
    apply hx
    rw [← he, hev, h0, map_zero]
  exact (generically_eval_ne_zero hG).mono fun x hx ↦ by rwa [hev]

end Poly

section Steps

variable {n : ℕ}

/-- A triple map whose coordinates are `RatOn E` on the triangle `(i, j, k)` has a step map
with `RatOn E` coordinates. -/
theorem ratOn_stepC {E : MvPolynomial (Fin 6 × Fin n) K}
    (Λ : Triple (Fin n → K) → Triple (Fin n → K)) (i j k : Fin 6)
    (h1 : ∀ l, RatOn E fun x ↦ (Λ (readTriple (stateOf x) i j k)).1 l)
    (h2 : ∀ l, RatOn E fun x ↦ (Λ (readTriple (stateOf x) i j k)).2.1 l)
    (h3 : ∀ l, RatOn E fun x ↦ (Λ (readTriple (stateOf x) i j k)).2.2 l)
    (p : Fin 6 × Fin n) : RatOn E fun x ↦ stepC Λ i j k x p := by
  obtain ⟨m, l⟩ := p
  simp only [stepC, coordsOf, onTriple_apply]
  split_ifs
  · exact h3 l
  · exact h2 l
  · exact h1 l
  · exact RatOn.coord (m, l)

omit [Field K] in
/-- Two supported updates compose to a third where the triple maps do. -/
theorem stepC_comp_eq {F G H : Triple (Fin n → K) → Triple (Fin n → K)} {i j k : Fin 6}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : Fin 6 × Fin n → K)
    (h : F (G (readTriple (stateOf x) i j k)) = H (readTriple (stateOf x) i j k)) :
    stepC F i j k (stepC G i j k x) = stepC H i j k x := by
  show coordsOf (onTriple F i j k (onTriple G i j k (stateOf x))) =
    coordsOf (onTriple H i j k (stateOf x))
  rw [← onTriple_comp _ _ i j k _ hij hik hjk]
  simp only [onTriple, Function.comp_apply]
  rw [h]

variable [Infinite K] (B : (Fin n → K) → Matrix (Fin 2) (Fin 2) K)
  {Λ Γ Ψ R R' : Triple (Fin n → K) → Triple (Fin n → K)}

/-- **Dominance of both local maps on one triangle.** -/
theorem dominant_pair (hΛΓ : ∀ q q', LocalEquation B q q' → Λ q' = Γ q)
    {i j k : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hΛp : ∀ p, RatOn (1 : MvPolynomial (Fin 6 × Fin n) K) fun x ↦ stepC Λ i j k x p)
    (hΓp : ∀ p, RatOn (1 : MvPolynomial (Fin 6 × Fin n) K) fun x ↦ stepC Γ i j k x p)
    (hΨ : Generically fun y : Fin 3 × Fin n → K ↦ Λ (Ψ (tripleOf y)) = tripleOf y)
    (hfwd : Generically fun y : Fin 3 × Fin n → K ↦
      LocalEquation B (tripleOf y) (R (tripleOf y)))
    (hrev : Generically fun y : Fin 3 × Fin n → K ↦
      LocalEquation B (R' (tripleOf y)) (tripleOf y)) :
    Dominant (stepC R i j k) ∧ Dominant (stepC R' i j k) := by
  have hΛ : Dominant (stepC Λ i j k) :=
    dominant_of_rightInverse (Ψ := stepC Ψ i j k) 1 hΛp
      ((triGeneric_of (P := fun q ↦ Λ (Ψ q) = q) hΨ hij hik hjk).mono fun t ht ↦
        ⟨by simp, congrArg coordsOf (onTriple_onTriple _ _ i j k (stateOf t) hij hik hjk ht)⟩)
  choose Gp hGp using fun p ↦ exists_poly (hΓp p)
  choose Lp hLp using fun p ↦ exists_poly (hΛp p)
  have h' : Generically fun x ↦ stepC Γ i j k (stepC R' i j k x) = stepC Λ i j k x :=
    (triGeneric_of (P := fun q ↦ LocalEquation B (R' q) q) hrev hij hik hjk).mono fun x hx ↦
      stepC_comp_eq hij hik hjk x (hΛΓ _ _ hx).symm
  have hΓ : Dominant (stepC Γ i j k) := dominant_of_poly_of_comp Gp (fun x p ↦ hGp p x) hΛ h'
  refine ⟨dominant_of_comp_eq Lp (fun x p ↦ hLp p x) hΓ ?_,
    dominant_of_comp_eq Gp (fun x p ↦ hGp p x) hΛ h'⟩
  exact (triGeneric_of (P := fun q ↦ LocalEquation B q (R q)) hfwd hij hik hjk).mono
    fun x hx ↦ stepC_comp_eq hij hik hjk x (hΛΓ _ _ hx)

/-- **Dominance of both local maps from three entries.** -/
theorem dominantSteps_pair (hΛΓ : ∀ q q', LocalEquation B q q' → Λ q' = Γ q)
    (hΛp : ∀ i j k p, RatOn (1 : MvPolynomial (Fin 6 × Fin n) K) fun x ↦ stepC Λ i j k x p)
    (hΓp : ∀ i j k p, RatOn (1 : MvPolynomial (Fin 6 × Fin n) K) fun x ↦ stepC Γ i j k x p)
    (hΨ : Generically fun y : Fin 3 × Fin n → K ↦ Λ (Ψ (tripleOf y)) = tripleOf y)
    (hfwd : Generically fun y : Fin 3 × Fin n → K ↦
      LocalEquation B (tripleOf y) (R (tripleOf y)))
    (hrev : Generically fun y : Fin 3 × Fin n → K ↦
      LocalEquation B (R' (tripleOf y)) (tripleOf y)) :
    DominantSteps R ∧ DominantSteps R' := by
  have h1 := dominant_pair B hΛΓ (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
    (hΛp 0 1 2) (hΓp 0 1 2) hΨ hfwd hrev
  have h2 := dominant_pair B hΛΓ (i := 0) (j := 3) (k := 4) (by decide) (by decide) (by decide)
    (hΛp 0 3 4) (hΓp 0 3 4) hΨ hfwd hrev
  have h3 := dominant_pair B hΛΓ (i := 1) (j := 3) (k := 5) (by decide) (by decide) (by decide)
    (hΛp 1 3 5) (hΓp 1 3 5) hΨ hfwd hrev
  have h4 := dominant_pair B hΛΓ (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)
    (hΛp 2 4 5) (hΓp 2 4 5) hΨ hfwd hrev
  exact ⟨⟨h1.1, h2.1, h3.1, h4.1⟩, ⟨h1.2, h2.2, h3.2, h4.2⟩⟩

omit [Infinite K] in
/-- **Transfer through the inverse.** Under generic two-sided uniqueness with dominant step
maps, the tetrahedron equation of the input map `R'` gives that of the output map `R`. -/
theorem tetrahedron_of_inverse_two_sided
    (hloc : Generically fun y : Fin 3 × Fin n → K ↦
      ∀ q', LocalEquation B (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hinv : Generically fun y : Fin 3 × Fin n → K ↦
      ∀ q, LocalEquation B q (tripleOf y) ↔ q = R' (tripleOf y))
    (hR : DominantSteps R) (hR' : DominantSteps R')
    (hT : Generically fun x : Fin 6 × Fin n → K ↦
      leftPath R' (stateOf x) = rightPath R' (stateOf x)) :
    Generically fun x : Fin 6 × Fin n → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  have hrR : Generically fun y : Fin 3 × Fin n → K ↦
      LocalEquation (fun p ↦ (B p)ᵀ) (R (tripleOf y)) (tripleOf y) :=
    hloc.mono fun y hy ↦ (TGL2BirCurve.localEquation_transpose _ _ _).mpr ((hy _).mpr rfl)
  have hfT : Generically fun y : Fin 3 × Fin n → K ↦
      ∀ q', LocalEquation (fun p ↦ (B p)ᵀ) (tripleOf y) q' ↔ q' = R' (tripleOf y) :=
    hinv.mono fun y hy q' ↦ (TGL2BirCurve.localEquation_transpose _ _ _).trans (hy q')
  have hrR' : Generically fun y : Fin 3 × Fin n → K ↦
      LocalEquation B (R' (tripleOf y)) (tripleOf y) :=
    hinv.mono fun y hy ↦ (hy _).mpr rfl
  refine generically_tetrahedron_of_inverse (S := R') hR hR' ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ hT
  · exact triGeneric_inv _ hfT hrR (by decide) (by decide) (by decide) hR.s234
  · exact triGeneric_inv _ hfT hrR (by decide) (by decide) (by decide) hR.s134
  · exact triGeneric_inv _ hfT hrR (by decide) (by decide) (by decide) hR.s124
  · exact triGeneric_inv _ hfT hrR (by decide) (by decide) (by decide) hR.s123
  · exact triGeneric_inv B hloc hrR' (by decide) (by decide) (by decide) hR'.s234
  · exact triGeneric_inv B hloc hrR' (by decide) (by decide) (by decide) hR'.s134
  · exact triGeneric_inv B hloc hrR' (by decide) (by decide) (by decide) hR'.s124
  · exact triGeneric_inv B hloc hrR' (by decide) (by decide) (by decide) hR'.s123

end Steps

section Identity

omit [Field K] in
/-- An update that fixes its triple fixes the state. -/
theorem onTriple_eq_self {X : Type*} (R : Triple X → Triple X) (i j k : Fin 6) (s : State X)
    (h : R (readTriple s i j k) = readTriple s i j k) : onTriple R i j k s = s := by
  have h' : R (s i, s j, s k) = (s i, s j, s k) := h
  simp [onTriple, readTriple, h']

variable {n : ℕ}

/-- **A generic identity is a generic tetrahedron map.** -/
theorem generically_tetrahedron_of_id {R : Triple (Fin n → K) → Triple (Fin n → K)}
    (h : Generically fun y : Fin 3 × Fin n → K ↦ R (tripleOf y) = tripleOf y) :
    Generically fun x : Fin 6 × Fin n → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  have t1 := triGeneric_of (P := fun q ↦ R q = q) h (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide)
  have t2 := triGeneric_of (P := fun q ↦ R q = q) h (i := 0) (j := 3) (k := 4)
    (by decide) (by decide) (by decide)
  have t3 := triGeneric_of (P := fun q ↦ R q = q) h (i := 1) (j := 3) (k := 5)
    (by decide) (by decide) (by decide)
  have t4 := triGeneric_of (P := fun q ↦ R q = q) h (i := 2) (j := 4) (k := 5)
    (by decide) (by decide) (by decide)
  refine (t1.and (t2.and (t3.and t4))).mono fun x hx ↦ ?_
  have e1 := onTriple_eq_self R 0 1 2 (stateOf x) hx.1
  have e2 := onTriple_eq_self R 0 3 4 (stateOf x) hx.2.1
  have e3 := onTriple_eq_self R 1 3 5 (stateOf x) hx.2.2.1
  have e4 := onTriple_eq_self R 2 4 5 (stateOf x) hx.2.2.2
  simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄]
  simp only [e1, e2, e3, e4]

end Identity

section Const

variable [Infinite K]

/-- **A constant family has no generically unique output.** -/
theorem false_of_const (B : (Fin 1 → K) → Matrix (Fin 2) (Fin 2) K) (hB : ∀ p p', B p = B p')
    {R : Triple (Fin 1 → K) → Triple (Fin 1 → K)}
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation B (tripleOf y) q' ↔ q' = R (tripleOf y)) : False := by
  obtain ⟨y, hy⟩ := hloc.exists_point
  set r := R (tripleOf y)
  let q' : Triple (Fin 1 → K) := (fun _ ↦ r.1 0 + 1, r.2.1, r.2.2)
  have e : LocalEquation B (tripleOf y) q' := by
    have h0 := (hy r).mpr rfl
    unfold LocalEquation at h0 ⊢
    rwa [hB q'.1 r.1]
  have e' := congrArg (fun t : Triple (Fin 1 → K) ↦ t.1 0) ((hy q').mp e)
  simp [q'] at e'

end Const

end IntegrableSystems.Simplex.TGL2BirCurveFinal
