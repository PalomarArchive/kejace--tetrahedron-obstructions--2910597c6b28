module

public import IntegrableSystems.Simplex.TGL2BirCurveGeneric2.LowerLeft
public import IntegrableSystems.Simplex.TGL2BirCurveGeneric2.Hypersurface
public import IntegrableSystems.Simplex.TGL2BirCurve.Curves

/-!
# Generic T-GL2-BIR for curve families whose upper-right entry is a coordinate

Let `A(t) = [[a(t), b₁ t + b₀], [c(t), d(t)]]` with `b₁ ≠ 0`, `a ≠ 0`, `d ≠ 0`, `c` arbitrary.
Transposing every block exchanges the input and the output of the local equation
(`TGL2BirCurve.localEquation_transpose`), and `Aᵀ = [[a, c], [b₁ t + b₀, d]]` is a family of
`LowerLeft.lean`. Under generic two-sided uniqueness for `A` (output map `R`, input map `R'`),
`R'` is the generic output map of `Aᵀ` and `R` its generic input map, so `LowerLeft.lean` gives
the tetrahedron equation for `R'` at a generic state. It transfers to `R` through the generic
inverse (`GenericStar.generically_tetrahedron_of_inverse`) once the step maps of `R` are known to
be dominant.

`R` need not be rational: it is a generic inverse of the explicit rational map of `Aᵀ`.
Its dominance comes from `Hypersurface.dominant_of_comp_eq`. On a generic triangle the three
entries `(2,0)`, `(1,0)`, `(2,1)` of the local equation of `Aᵀ` at `(R q, q)` say that the
polynomial map `L₃ = (nu, nv, nw)` of `R q` equals the polynomial map
`G₃ q = (a(v) c(u), c(v), c(w) d(v))` of `q`, and `G₃` is dominant (explicit right inverse).

Main results (over every infinite field):

* `LowerLeftFamily.generically_tetrahedron_input`: for a family of `LowerLeft.lean` with generic
  forward uniqueness (map `R'`) and generic reverse uniqueness (map `R`), the input map `R`
  satisfies the tetrahedron equation at a generic state.
* `birationalClaim_upperRight`: the conclusion of `TGL2Birational.BirationalClaim K 1` for every
  polynomial matrix with `A 0 1 = b₁ X + b₀`, `b₁ ≠ 0`, `A 0 0 ≠ 0`, `A 1 1 ≠ 0`.
* `birationalClaim_of_offDiagonal_degree_one`: either off-diagonal entry of degree one.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2BirCurveGeneric2

open MvPolynomial Matrix
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic (Generically stateOf tripleOf evalBlock)
open IntegrableSystems.Simplex.TGL2BirCurveGeneric
open IntegrableSystems.Simplex.TGL2BirCurveGeneric.LowerTriangular
  (lbl lbl_zero cv cinv cv_cinv cinv_cv av ratOn_cv ratOn_av ratOn_cinv exists_poly qx ratOn_qx
    exists_label)

variable {K : Type*} [Field K]

section Inverse

variable {X : Type*} {n : ℕ}

/-- If `R` produces an input of the local equation of `B` for generic output, `S` is the generic
output map of `B`, and the step map of `R` on `(i, j, k)` is dominant, then `S ∘ R` is the
identity on the generic triangle `(i, j, k)`. -/
theorem triGeneric_inv (B : (Fin n → K) → Matrix (Fin 2) (Fin 2) K)
    {R S : Triple (Fin n → K) → Triple (Fin n → K)}
    (hfS : Generically fun y : Fin 3 × Fin n → K ↦
      ∀ q', LocalEquation B (tripleOf y) q' ↔ q' = S (tripleOf y))
    (hrR : Generically fun y : Fin 3 × Fin n → K ↦ LocalEquation B (R (tripleOf y)) (tripleOf y))
    {i j k : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hR : Dominant (stepC R i j k)) :
    TriGeneric (fun q ↦ S (R q) = q) i j k := by
  have h1 := triGeneric_of (P := fun q ↦ LocalEquation B (R q) q) hrR hij hik hjk
  have h2 := (triGeneric_of (P := fun q ↦ ∀ q', LocalEquation B q q' ↔ q' = S q) hfS
    hij hik hjk).comp hR
  refine (h1.and h2).mono fun x hx ↦ ?_
  have e : readTriple (stateOf (stepC R i j k x)) i j k = R (readTriple (stateOf x) i j k) :=
    onTriple_read R i j k (stateOf x) hij hik hjk
  have h3 : ∀ q', LocalEquation B (R (readTriple (stateOf x) i j k)) q' ↔
      q' = S (R (readTriple (stateOf x) i j k)) := by
    have h := hx.2
    beta_reduce at h
    rwa [e] at h
  exact ((h3 _).mp hx.1).symm

end Inverse

namespace LowerLeftFamily

variable (F : LowerLeftFamily K)

/-- The three polynomial entries `(1,0)`, `(2,0)`, `(2,1)` of the right-hand side. -/
def L₃ (q : Triple (Fin 1 → K)) : Triple (Fin 1 → K) := (lbl (F.nu q), lbl (F.nv q), lbl (F.nw q))

/-- The same three entries of the left-hand side, as a polynomial map of the output. -/
def G₃ (q : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (lbl (av F.a q.2.1 * F.c q.1), lbl (F.c q.2.1), lbl (F.c q.2.2 * av F.d q.2.1))

/-- A right inverse of `G₃`. -/
def G₃inv (q : Triple (Fin 1 → K)) : Triple (Fin 1 → K) :=
  (F.ci (q.1 0 / av F.a (F.ci (q.2.1 0))), F.ci (q.2.1 0),
    F.ci (q.2.2 0 / av F.d (F.ci (q.2.1 0))))

theorem L₃_eq {q q' : Triple (Fin 1 → K)} (h : LocalEquation F.blk q q') :
    F.L₃ q = F.G₃ q' := by
  obtain ⟨e1, e2, e3⟩ := F.entries h
  simp only [L₃, G₃, e1, e2, e3]

theorem G₃_G₃inv (hc : F.c₁ ≠ 0) (q : Triple (Fin 1 → K))
    (ha : av F.a (F.ci (q.2.1 0)) ≠ 0) (hd : av F.d (F.ci (q.2.1 0)) ≠ 0) :
    F.G₃ (F.G₃inv q) = q := by
  simp only [G₃, G₃inv, c, ci, cv_cinv hc]
  simp only [ci] at ha hd
  rw [mul_div_cancel₀ _ ha, div_mul_cancel₀ _ hd, lbl_zero, lbl_zero, lbl_zero]

section Coordinates

variable (i j k : Fin 6)

theorem ratOn_stepC_L₃ (p : Fin 6 × Fin 1) :
    RatOn (1 : MvPolynomial (Fin 6 × Fin 1) K) fun x ↦ stepC F.L₃ i j k x p := by
  obtain ⟨m, l⟩ := p
  simp only [stepC, coordsOf, onTriple_apply]
  split_ifs
  · exact F.ratOn_nw i j k
  · exact F.ratOn_nv i j k
  · exact F.ratOn_nu i j k
  · exact RatOn.coord (m, l)

theorem ratOn_stepC_G₃ (p : Fin 6 × Fin 1) :
    RatOn (1 : MvPolynomial (Fin 6 × Fin 1) K) fun x ↦ stepC F.G₃ i j k x p := by
  obtain ⟨m, l⟩ := p
  simp only [stepC, coordsOf, onTriple_apply]
  split_ifs
  · exact (F.ratOn_c₃ i j k).mul (ratOn_av₂ i j k F.d)
  · exact F.ratOn_c₂ i j k
  · exact (ratOn_av₂ i j k F.a).mul (F.ratOn_c₁ i j k)
  · exact RatOn.coord (m, l)

end Coordinates

variable [Infinite K]

/-- The polynomial step map of `G₃` is dominant. -/
theorem dominant_stepC_G₃ (hc : F.c₁ ≠ 0) (ha : F.a ≠ 0) (hd : F.d ≠ 0) {i j k : Fin 6}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Dominant (stepC F.G₃ i j k) := by
  obtain ⟨D, hD⟩ := exists_poly (σ := Fin 6 × Fin 1) (K := K)
    ((ratOn_av F.a fun l ↦ ratOn_cinv F.c₁ F.c₀ (ratOn_qx i j k 0).2.1 l).mul
      (ratOn_av F.d fun l ↦ ratOn_cinv F.c₁ F.c₀ (ratOn_qx i j k 0).2.1 l))
  obtain ⟨ρ, hρ⟩ := exists_label (mul_ne_zero ha hd)
  have hD0 : D ≠ 0 := by
    rintro rfl
    have e := hD fun _ ↦ F.c ρ
    rw [map_zero] at e
    have e' : F.ci (F.c ρ) = ρ := cinv_cv hc ρ
    simp only [ci] at e'
    simp only [qx, readTriple, stateOf] at e
    rw [e'] at e
    exact hρ (by rw [av, map_mul]; exact e)
  refine dominant_of_rightInverse (Ψ := stepC F.G₃inv i j k) 1 (F.ratOn_stepC_G₃ i j k)
    ((generically_eval_ne_zero hD0).mono fun t ht ↦ ⟨by simp, ?_⟩)
  rw [← hD t] at ht
  have hG := F.G₃_G₃inv hc (qx i j k t) (left_ne_zero_of_mul ht) (right_ne_zero_of_mul ht)
  exact congrArg coordsOf (onTriple_onTriple _ _ i j k (stateOf t) hij hik hjk hG)

/-- **The step maps of a generic input map are dominant.** `R` is any map with generic reverse
uniqueness; it need not be rational. -/
theorem dominant_stepC_input (hc : F.c₁ ≠ 0) (ha : F.a ≠ 0) (hd : F.d ≠ 0)
    {R : Triple (Fin 1 → K) → Triple (Fin 1 → K)}
    (hrev : Generically fun y : Fin 3 × Fin 1 → K ↦
      LocalEquation F.blk (R (tripleOf y)) (tripleOf y))
    {i j k : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Dominant (stepC R i j k) := by
  have hL (p : Fin 6 × Fin 1) := exists_poly (F.ratOn_stepC_L₃ i j k p)
  choose Lp hLp using hL
  refine dominant_of_comp_eq Lp (fun x p ↦ hLp p x) (F.dominant_stepC_G₃ hc ha hd hij hik hjk)
    ((triGeneric_of (P := fun q ↦ LocalEquation F.blk (R q) q) hrev hij hik hjk).mono
      fun x hx ↦ ?_)
  have he := F.L₃_eq hx
  show coordsOf (onTriple F.L₃ i j k (onTriple R i j k (stateOf x))) =
    coordsOf (onTriple F.G₃ i j k (stateOf x))
  rw [← onTriple_comp _ _ i j k _ hij hik hjk]
  simp only [onTriple, Function.comp_apply]
  rw [he]

/-- **Generic T-GL2-BIR for the input map.** For a family of `LowerLeft.lean` with generic
forward uniqueness (output map `R'`) and generic reverse uniqueness (input map `R`), the input
map `R` satisfies the tetrahedron equation at a generic state. -/
theorem generically_tetrahedron_input (hc : F.c₁ ≠ 0) (ha : F.a ≠ 0) (hd : F.d ≠ 0)
    (hdet : Generically fun p : Fin 1 → K ↦ (F.blk p).det ≠ 0)
    (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hfwd : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation F.blk (tripleOf y) q' ↔ q' = R' (tripleOf y))
    (hrev : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q, LocalEquation F.blk q (tripleOf y) ↔ q = R (tripleOf y)) :
    Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  have hrR : Generically fun y : Fin 3 × Fin 1 → K ↦
      LocalEquation F.blk (R (tripleOf y)) (tripleOf y) := hrev.mono fun y hy ↦ (hy _).mpr rfl
  have hS : DominantSteps R' := F.dominantSteps hc ha hd hfwd hrR
  have hR : DominantSteps R :=
    ⟨F.dominant_stepC_input hc ha hd hrR (by decide) (by decide) (by decide),
      F.dominant_stepC_input hc ha hd hrR (by decide) (by decide) (by decide),
      F.dominant_stepC_input hc ha hd hrR (by decide) (by decide) (by decide),
      F.dominant_stepC_input hc ha hd hrR (by decide) (by decide) (by decide)⟩
  have hT := F.generically_tetrahedron_of_two_sided hc ha hd hdet R' R hfwd hrev
  -- the transposed family: output map `R`, an input given by `R'`
  have hfT : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (fun p ↦ (F.blk p)ᵀ) (tripleOf y) q' ↔ q' = R (tripleOf y) :=
    hrev.mono fun y hy q' ↦ (TGL2BirCurve.localEquation_transpose _ _ _).trans (hy q')
  have hrT : Generically fun y : Fin 3 × Fin 1 → K ↦
      LocalEquation (fun p ↦ (F.blk p)ᵀ) (R' (tripleOf y)) (tripleOf y) :=
    hfwd.mono fun y hy ↦ (TGL2BirCurve.localEquation_transpose _ _ _).mpr ((hy _).mpr rfl)
  refine generically_tetrahedron_of_inverse (S := R') hR hS ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ hT
  · exact triGeneric_inv F.blk hfwd hrR (by decide) (by decide) (by decide) hR.s234
  · exact triGeneric_inv F.blk hfwd hrR (by decide) (by decide) (by decide) hR.s134
  · exact triGeneric_inv F.blk hfwd hrR (by decide) (by decide) (by decide) hR.s124
  · exact triGeneric_inv F.blk hfwd hrR (by decide) (by decide) (by decide) hR.s123
  · exact triGeneric_inv _ hfT hrT (by decide) (by decide) (by decide) hS.s234
  · exact triGeneric_inv _ hfT hrT (by decide) (by decide) (by decide) hS.s134
  · exact triGeneric_inv _ hfT hrT (by decide) (by decide) (by decide) hS.s124
  · exact triGeneric_inv _ hfT hrT (by decide) (by decide) (by decide) hS.s123

end LowerLeftFamily

section Polynomial

/-- A polynomial matrix with `A 0 1 = b₁ X + b₀` evaluates to the transposed family block. -/
theorem evalBlock_upperRight (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K)) {b₁ b₀ : K}
    (hA : A 0 1 = C b₁ * X 0 + C b₀) :
    evalBlock A = fun p ↦ ((⟨A 0 0, A 1 0, A 1 1, b₁, b₀⟩ : LowerLeftFamily K).blk p)ᵀ := by
  funext p
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evalBlock, LowerLeftFamily.blk, LowerLeftFamily.c, hA, av, cv]

variable [Infinite K]

/-- **The conclusion of `TGL2Birational.BirationalClaim K 1` for every polynomial family whose
upper-right entry has degree one and whose diagonal entries are nonzero polynomials.** The
lower-left entry `A 1 0` is arbitrary. -/
theorem birationalClaim_upperRight (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K))
    {b₁ b₀ : K} (hb : b₁ ≠ 0) (hA : A 0 1 = C b₁ * X 0 + C b₀) (ha : A 0 0 ≠ 0)
    (hd : A 1 1 ≠ 0) (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K)) (hdet : A.det ≠ 0)
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (evalBlock A) (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hinv : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q, LocalEquation (evalBlock A) q (tripleOf y) ↔ q = R' (tripleOf y)) :
    Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  set F : LowerLeftFamily K := ⟨A 0 0, A 1 0, A 1 1, b₁, b₀⟩
  have hE := evalBlock_upperRight A hA
  have hdet' : Generically fun p : Fin 1 → K ↦ (F.blk p).det ≠ 0 :=
    (generically_evalBlock_det A hdet).mono fun p hp ↦ by
      rwa [hE, Matrix.det_transpose] at hp
  rw [hE] at hloc hinv
  refine F.generically_tetrahedron_input hb ha hd hdet' R R' ?_ ?_
  · exact hinv.mono fun y hy q' ↦ (TGL2BirCurve.localEquation_transpose _ _ _).symm.trans (hy q')
  · exact hloc.mono fun y hy q ↦ (TGL2BirCurve.localEquation_transpose _ _ _).symm.trans (hy q)

/-- **Either off-diagonal entry of degree one.** The conclusion of
`TGL2Birational.BirationalClaim K 1` for every polynomial family with nonzero diagonal entries
whose lower-left or upper-right entry has degree exactly one. -/
theorem birationalClaim_of_offDiagonal_degree_one
    (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K))
    (hoff : (∃ c₁ c₀ : K, c₁ ≠ 0 ∧ A 1 0 = C c₁ * X 0 + C c₀) ∨
      (∃ b₁ b₀ : K, b₁ ≠ 0 ∧ A 0 1 = C b₁ * X 0 + C b₀))
    (ha : A 0 0 ≠ 0) (hd : A 1 1 ≠ 0) (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hdet : A.det ≠ 0)
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (evalBlock A) (tripleOf y) q' ↔ q' = R (tripleOf y))
    (hinv : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q, LocalEquation (evalBlock A) q (tripleOf y) ↔ q = R' (tripleOf y)) :
    Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) := by
  rcases hoff with ⟨c₁, c₀, hc, hA⟩ | ⟨b₁, b₀, hb, hA⟩
  · exact birationalClaim_lowerLeft A hc hA ha hd R R' hdet hloc hinv
  · exact birationalClaim_upperRight A hb hA ha hd R R' hdet hloc hinv

end Polynomial

end IntegrableSystems.Simplex.TGL2BirCurveGeneric2
