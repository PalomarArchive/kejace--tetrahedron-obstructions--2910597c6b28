module

public import IntegrableSystems.Simplex.GaugeClass8.BSFamily
public import IntegrableSystems.Simplex.TGL2BirSurface.Generic
public import IntegrableSystems.Simplex.TGL2Algebraic.Claim

/-!
# The family `bS`: generic uniqueness in both directions and rational dependence

Over a field of characteristic zero and for `g ≠ 0`:

* `generically_local_iff`: for generic input `(x, y, z) ∈ K⁶` the three blocks are invertible
  and the local equation has exactly one solution among all candidate outputs, `localMap g`.
* `generically_inverse_local_iff`: the same for inputs of a generic output, `invMap g`.
* `rationalLocal`: the local map preserves rational dependence of labels on its domain; used
  in `BSWitness.lean` to pass from one witness to a generic tetrahedron discrepancy.

The guards are nonzero polynomials for every `g ≠ 0`. No single test point whose labels are
Laurent polynomials in `g` makes a guard a monomial in `g` (the pieces `W` and `L` always keep
a factor `A g² + B` with `A, B ≠ 0`), so each guard is evaluated at two test points:

* guard: `768 (2 g² - 9) / g¹⁷` at `((1/g, -1), (1/g, -1), (1/g, -1))` and
  `2304 (2 g² - 27) / g¹⁷` at `((1/g, -1), (1/g, -1), (1/g, 1))`;
* inverse guard: `16384 g¹⁰ (g² - 2)` at `((-2/g, -g), (-2/g, -g), (1/g, -g))` and
  `-524288 g¹⁰ (g² + 1)` at `((1/g, -g), (1/g, -g), (1/g, 2g))`.

The two values of a pair have no common zero `g ≠ 0` (found by
`scripts/cas/gauge_class8/testpt2_bs.py`).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass8.BS

open MvPolynomial
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic
open IntegrableSystems.Simplex.TGL2BirSurface (labelOf coordTriple coordState ratState_coordState)

variable {σ K : Type*} [Field K]

/-- All six entries depend rationally on `x` near `p`. -/
def RationalEntriesAt (p : σ → K) (M : (σ → K) → Entries K) : Prop :=
  (RationalAt p (fun x ↦ (M x).e11) ∧ RationalAt p (fun x ↦ (M x).e21) ∧
    RationalAt p (fun x ↦ (M x).e22)) ∧
  (RationalAt p (fun x ↦ (M x).e31) ∧ RationalAt p (fun x ↦ (M x).e32) ∧
    RationalAt p (fun x ↦ (M x).e33))

/-- The entries of the reversed product are polynomial in the six input coordinates. -/
theorem rationalEntriesAt_reverse (g : K) {p : σ → K}
    {t1 d1 t2 d2 t3 d3 : (σ → K) → K}
    (ht1 : RationalAt p t1) (hd1 : RationalAt p d1) (ht2 : RationalAt p t2)
    (hd2 : RationalAt p d2) (ht3 : RationalAt p t3) (hd3 : RationalAt p d3) :
    RationalEntriesAt p fun x ↦ reverse g ((t1 x, d1 x), (t2 x, d2 x), (t3 x, d3 x)) := by
  simp only [RationalEntriesAt, reverse, alpha]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> rational_at

/-- The guard and the six outputs of `solve g` depend rationally on `x` near `p` when the six
entries do and the guard does not vanish at `p`. -/
theorem rationalAt_solve {g : K} (hg : g ≠ 0) {p : σ → K} {M : (σ → K) → Entries K}
    (hM : RationalEntriesAt p M) :
    RationalAt p (fun x ↦ (M x).guard g) ∧
    ((M p).guard g ≠ 0 →
      (RationalAt p (fun x ↦ (solve g (M x)).1.1) ∧
        RationalAt p (fun x ↦ (solve g (M x)).1.2)) ∧
      (RationalAt p (fun x ↦ (solve g (M x)).2.1.1) ∧
        RationalAt p (fun x ↦ (solve g (M x)).2.1.2)) ∧
      (RationalAt p (fun x ↦ (solve g (M x)).2.2.1) ∧
        RationalAt p (fun x ↦ (solve g (M x)).2.2.2))) := by
  obtain ⟨⟨h11, h21, h22⟩, h31, h32, h33⟩ := hM
  have hgc : RationalAt p fun _ : σ → K ↦ g := RationalAt.const _ _
  have hP : RationalAt p fun x ↦ (M x).P := by
    simp only [Entries.P]
    rational_at
  have hU : RationalAt p fun x ↦ (M x).U g := by
    simp only [Entries.U]
    rational_at
  have hW : RationalAt p fun x ↦ (M x).W g := by
    simp only [Entries.W]
    rational_at
  have hguard : RationalAt p fun x ↦ (M x).guard g := by
    simp only [Entries.guard]
    exact (((((h21.mul h31).mul h32).mul hP).mul hU).mul hW).mul ((h11.mul h22).mul h33)
  refine ⟨hguard, fun h0 ↦ ?_⟩
  simp only [Entries.guard, mul_ne_zero_iff] at h0
  obtain ⟨⟨⟨⟨⟨⟨e21, e31⟩, e32⟩, eP⟩, eU⟩, eW⟩, ⟨-, e22⟩, e33⟩ := h0
  have hgW : RationalAt p fun x ↦ g * (M x).W g := hgc.mul hW
  have egW : g * (M p).W g ≠ 0 := mul_ne_zero hg eW
  simp only [solve]
  exact ⟨⟨hP.neg.div (hgc.mul h21) (mul_ne_zero hg e21),
      hgW.div (((h31.mul h32).mul hP).mul hU)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero e31 e32) eP) eU)⟩,
    ⟨((((h22.mul (h31.pow 2)).mul h33).mul hP).neg).div hgW egW,
      hgW.neg.div (((h22.mul h31).mul h33).mul hP)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero e22 e31) e33) eP)⟩,
    h32.div h33 e33,
    ((((h22.mul h31).mul (h33.pow 2)).mul hP).neg).div hgW egW⟩

variable (σ) in
/-- Rational dependence of a label `(t, d)`: both coordinates are rational. The local map
preserves it on its domain. -/
def rationalLocal {g : K} (hg : g ≠ 0) : RationalLocal σ K (localMap g) (Domain g) where
  Rat p f := RationalAt p (fun x ↦ (f x).1) ∧ RationalAt p (fun x ↦ (f x).2)
  map h₁ h₂ h₃ hdom :=
    (rationalAt_solve hg (rationalEntriesAt_reverse g h₁.1 h₁.2 h₂.1 h₂.2 h₃.1 h₃.2)).2 hdom
  domain h₁ h₂ h₃ hdom :=
    (rationalAt_solve hg
      (rationalEntriesAt_reverse g h₁.1 h₁.2 h₂.1 h₂.2 h₃.1 h₃.2)).1.nearAt_ne_zero hdom
  separated := by
    intro p f f' hf hf' hne
    by_cases h1 : (f p).1 = (f' p).1
    · have h2 : (f p).2 ≠ (f' p).2 := fun h2 ↦ hne (Prod.ext h1 h2)
      exact (hf.2.nearAt_ne hf'.2 h2).mono fun x hx he ↦
        hx (congrArg (fun t : Label K ↦ t.2) he)
    · exact (hf.1.nearAt_ne hf'.1 h1).mono fun x hx he ↦ hx (congrArg Prod.fst he)

theorem ratState_coordState' {g : K} (hg : g ≠ 0) (p : Fin 6 × Fin 2 → K) :
    (rationalLocal (Fin 6 × Fin 2) hg).RatState p coordState :=
  fun k ↦ ⟨RationalAt.coord p (k, 0), RationalAt.coord p (k, 1)⟩

/-! ### The guards as polynomials -/

/-- The six coordinate polynomials, arranged as a triple of labels. -/
noncomputable def coordPolys : Triple (Label (MvPolynomial (Fin 3 × Fin 2) K)) :=
  ((X (0, 0), X (0, 1)), (X (1, 0), X (1, 1)), (X (2, 0), X (2, 1)))

/-- The guard of the local map as a polynomial in the six input coordinates. -/
noncomputable def guardPoly (g : K) : MvPolynomial (Fin 3 × Fin 2) K :=
  (reverse (C g) coordPolys).guard (C g)

/-- The guard of the inverse local map as a polynomial in the six output coordinates. -/
noncomputable def invGuardPoly (g : K) : MvPolynomial (Fin 3 × Fin 2) K :=
  (forward (C g) coordPolys).rguard (C g)

theorem eval_guardPoly (g : K) (x : Fin 3 × Fin 2 → K) :
    eval x (guardPoly g) = (reverse g (coordTriple x)).guard g := by
  simp [guardPoly, coordPolys, coordTriple, labelOf, reverse, alpha, Entries.guard, Entries.P,
    Entries.U, Entries.W]

theorem eval_invGuardPoly (g : K) (x : Fin 3 × Fin 2 → K) :
    eval x (invGuardPoly g) = (forward g (coordTriple x)).rguard g := by
  simp [invGuardPoly, coordPolys, coordTriple, labelOf, forward, alpha, Entries.rguard,
    Entries.Q, Entries.V, Entries.D, Entries.L]

/-- The test point `((1/g, -1), (1/g, -1), (1/g, -1))`. -/
def testPoint (g : K) : Fin 3 × Fin 2 → K :=
  fun i ↦ ![![1 / g, -1], ![1 / g, -1], ![1 / g, -1]] i.1 i.2

/-- The test point `((1/g, -1), (1/g, -1), (1/g, 1))`. -/
def testPoint' (g : K) : Fin 3 × Fin 2 → K :=
  fun i ↦ ![![1 / g, -1], ![1 / g, -1], ![1 / g, 1]] i.1 i.2

/-- The test point `((-2/g, -g), (-2/g, -g), (1/g, -g))`. -/
def invTestPoint (g : K) : Fin 3 × Fin 2 → K :=
  fun i ↦ ![![-2 / g, -g], ![-2 / g, -g], ![1 / g, -g]] i.1 i.2

/-- The test point `((1/g, -g), (1/g, -g), (1/g, 2g))`. -/
def invTestPoint' (g : K) : Fin 3 × Fin 2 → K :=
  fun i ↦ ![![1 / g, -g], ![1 / g, -g], ![1 / g, 2 * g]] i.1 i.2

theorem guard_testPoint {g : K} (hg : g ≠ 0) :
    (reverse g (coordTriple (testPoint g))).guard g = 768 * (2 * g ^ 2 - 9) / g ^ 17 := by
  simp only [testPoint, coordTriple, labelOf, reverse, alpha, Entries.guard, Entries.P,
    Entries.U, Entries.W, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem guard_testPoint' {g : K} (hg : g ≠ 0) :
    (reverse g (coordTriple (testPoint' g))).guard g = 2304 * (2 * g ^ 2 - 27) / g ^ 17 := by
  simp only [testPoint', coordTriple, labelOf, reverse, alpha, Entries.guard, Entries.P,
    Entries.U, Entries.W, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem rguard_invTestPoint {g : K} (hg : g ≠ 0) :
    (forward g (coordTriple (invTestPoint g))).rguard g = 16384 * g ^ 10 * (g ^ 2 - 2) := by
  simp only [invTestPoint, coordTriple, labelOf, forward, alpha, Entries.rguard, Entries.Q,
    Entries.V, Entries.D, Entries.L, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem rguard_invTestPoint' {g : K} (hg : g ≠ 0) :
    (forward g (coordTriple (invTestPoint' g))).rguard g = -(524288 * g ^ 10 * (g ^ 2 + 1)) := by
  simp only [invTestPoint', coordTriple, labelOf, forward, alpha, Entries.rguard, Entries.Q,
    Entries.V, Entries.D, Entries.L, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

variable [CharZero K]

/-- For `g ≠ 0` the guard is a nonzero polynomial: its values at `testPoint g` and
`testPoint' g` are `768 (2 g² - 9) / g¹⁷` and `2304 (2 g² - 27) / g¹⁷`, which do not vanish
together. -/
theorem guardPoly_ne_zero {g : K} (hg : g ≠ 0) : guardPoly g ≠ 0 := by
  intro h
  have he := congrArg (eval (testPoint g)) h
  have he' := congrArg (eval (testPoint' g)) h
  rw [eval_guardPoly, map_zero, guard_testPoint hg] at he
  rw [eval_guardPoly, map_zero, guard_testPoint' hg] at he'
  have h1 : 2 * g ^ 2 - 9 = 0 :=
    (mul_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right (pow_ne_zero 17 hg))).resolve_left
      (by norm_num)
  have h2 : 2 * g ^ 2 - 27 = 0 :=
    (mul_eq_zero.mp ((div_eq_zero_iff.mp he').resolve_right (pow_ne_zero 17 hg))).resolve_left
      (by norm_num)
  have h3 : (18 : K) = 0 := by linear_combination h1 - h2
  norm_num at h3

/-- For `g ≠ 0` the inverse guard is a nonzero polynomial: its values at `invTestPoint g` and
`invTestPoint' g` are `16384 g¹⁰ (g² - 2)` and `-524288 g¹⁰ (g² + 1)`, which do not vanish
together. -/
theorem invGuardPoly_ne_zero {g : K} (hg : g ≠ 0) : invGuardPoly g ≠ 0 := by
  intro h
  have he := congrArg (eval (invTestPoint g)) h
  have he' := congrArg (eval (invTestPoint' g)) h
  rw [eval_invGuardPoly, map_zero, rguard_invTestPoint hg] at he
  rw [eval_invGuardPoly, map_zero, rguard_invTestPoint' hg, neg_eq_zero] at he'
  have hc : (16384 : K) * g ^ 10 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 10 hg)
  have hc' : (524288 : K) * g ^ 10 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 10 hg)
  have h1 : g ^ 2 - 2 = 0 := (mul_eq_zero.mp he).resolve_left hc
  have h2 : g ^ 2 + 1 = 0 := (mul_eq_zero.mp he').resolve_left hc'
  have h3 : (3 : K) = 0 := by linear_combination h2 - h1
  norm_num at h3

/-- **Generic uniqueness of the output.** -/
theorem generically_local_iff {g : K} (hg : g ≠ 0) :
    Generically fun x : Fin 3 × Fin 2 → K ↦
      ((block g (coordTriple x).1).det ≠ 0 ∧ (block g (coordTriple x).2.1).det ≠ 0 ∧
        (block g (coordTriple x).2.2).det ≠ 0) ∧
      (∀ q' : Triple (Label K),
        LocalEquation (block g) (coordTriple x) q' ↔ q' = localMap g (coordTriple x)) ∧
      ((block g (localMap g (coordTriple x)).1).det ≠ 0 ∧
        (block g (localMap g (coordTriple x)).2.1).det ≠ 0 ∧
        (block g (localMap g (coordTriple x)).2.2).det ≠ 0) :=
  ⟨guardPoly g, guardPoly_ne_zero hg, fun x hx ↦
    have hd : Domain g (coordTriple x) := by rw [Domain, ← eval_guardPoly]; exact hx
    ⟨det_ne_zero_of_domain _ hd, local_iff hg _ hd, localMap_det_ne_zero hg _ hd⟩⟩

/-- **Generic uniqueness of the input.** -/
theorem generically_inverse_local_iff {g : K} (hg : g ≠ 0) :
    Generically fun x : Fin 3 × Fin 2 → K ↦
      ((block g (coordTriple x).1).det ≠ 0 ∧ (block g (coordTriple x).2.1).det ≠ 0 ∧
        (block g (coordTriple x).2.2).det ≠ 0) ∧
      (∀ q : Triple (Label K),
        LocalEquation (block g) q (coordTriple x) ↔ q = invMap g (coordTriple x)) ∧
      ((block g (invMap g (coordTriple x)).1).det ≠ 0 ∧
        (block g (invMap g (coordTriple x)).2.1).det ≠ 0 ∧
        (block g (invMap g (coordTriple x)).2.2).det ≠ 0) :=
  ⟨invGuardPoly g, invGuardPoly_ne_zero hg, fun x hx ↦
    have hd : InvDomain g (coordTriple x) := by rw [InvDomain, ← eval_invGuardPoly]; exact hx
    ⟨det_ne_zero_of_invDomain _ hd, inverse_local_iff hg _ hd, invMap_det_ne_zero hg _ hd⟩⟩

end IntegrableSystems.Simplex.GaugeClass8.BS
