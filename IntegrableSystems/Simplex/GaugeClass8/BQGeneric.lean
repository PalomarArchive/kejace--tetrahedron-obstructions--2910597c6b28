module

public import IntegrableSystems.Simplex.GaugeClass8.BQFamily
public import IntegrableSystems.Simplex.TGL2BirSurface.Generic
public import IntegrableSystems.Simplex.TGL2Algebraic.Claim

/-!
# The family `bQ`: generic uniqueness in both directions and rational dependence

Over a field of characteristic zero and for `g ≠ 0`, `e ≠ 0`:

* `generically_local_iff`: for generic input `(x, y, z) ∈ K⁶` the three blocks are invertible
  and the local equation has exactly one solution among all candidate outputs, `localMap g e`.
* `generically_inverse_local_iff`: the same for inputs of a generic output, `invMap g e`.
* `rationalLocal`: the local map preserves rational dependence of labels on its domain; used
  in `BQWitness.lean` to pass from one witness to a generic tetrahedron discrepancy.

The guards are nonzero polynomials for every `g ≠ 0`, `e ≠ 0`: their values at the test points
`((-1/g, -2e/g), (1/2, -g/e), (0, 1/g))` and `((0, e/2), (3e, -g/e), (0, 1/g))` are
`64 e⁸ / g¹⁴` and `81/128 · e⁵ g⁵` (found by `scripts/cas/gauge_class8/bq_testpt.py`).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass8.BQ

open MvPolynomial
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic
open IntegrableSystems.Simplex.TGL2BirSurface (labelOf coordTriple coordState ratState_coordState)

variable {σ K : Type*} [Field K]

/-- All six entries depend rationally on `x` near `p`. -/
def RationalEntriesAt (p : σ → K) (M : (σ → K) → Entries K) : Prop :=
  (RationalAt p (fun x ↦ (M x).m11) ∧ RationalAt p (fun x ↦ (M x).m21) ∧
    RationalAt p (fun x ↦ (M x).m22)) ∧
  (RationalAt p (fun x ↦ (M x).m31) ∧ RationalAt p (fun x ↦ (M x).m32) ∧
    RationalAt p (fun x ↦ (M x).m33))

/-- The entries of the reversed product are polynomial in the six input coordinates. -/
theorem rationalEntriesAt_reverse (g e : K) {p : σ → K}
    {t1 d1 t2 d2 t3 d3 : (σ → K) → K}
    (ht1 : RationalAt p t1) (hd1 : RationalAt p d1) (ht2 : RationalAt p t2)
    (hd2 : RationalAt p d2) (ht3 : RationalAt p t3) (hd3 : RationalAt p d3) :
    RationalEntriesAt p fun x ↦ reverse g e ((t1 x, d1 x), (t2 x, d2 x), (t3 x, d3 x)) := by
  simp only [RationalEntriesAt, reverse]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> rational_at

/-- The guard and the six outputs of `solve g e` depend rationally on `x` near `p` when the six
entries do and the guard does not vanish at `p`. -/
theorem rationalAt_solve {g e : K} (hg : g ≠ 0) {p : σ → K} {M : (σ → K) → Entries K}
    (hM : RationalEntriesAt p M) :
    RationalAt p (fun x ↦ (M x).guard g e) ∧
    ((M p).guard g e ≠ 0 →
      (RationalAt p (fun x ↦ (solve g e (M x)).1.1) ∧
        RationalAt p (fun x ↦ (solve g e (M x)).1.2)) ∧
      (RationalAt p (fun x ↦ (solve g e (M x)).2.1.1) ∧
        RationalAt p (fun x ↦ (solve g e (M x)).2.1.2)) ∧
      (RationalAt p (fun x ↦ (solve g e (M x)).2.2.1) ∧
        RationalAt p (fun x ↦ (solve g e (M x)).2.2.2))) := by
  obtain ⟨⟨h11, h21, h22⟩, h31, h32, h33⟩ := hM
  have hU : RationalAt p fun x ↦ (M x).U e := by
    simp only [Entries.U]
    rational_at
  have hN : RationalAt p fun x ↦ (M x).N g e := by
    simp only [Entries.N]
    rational_at
  have hV : RationalAt p fun x ↦ (M x).V g e := by
    simp only [Entries.V]
    rational_at
  have hY : RationalAt p fun x ↦ (M x).Y g e := by
    simp only [Entries.Y]
    rational_at
  have hguard : RationalAt p fun x ↦ (M x).guard g e := by
    simp only [Entries.guard]
    exact (((hU.mul hN).mul hV).mul hY).mul ((h11.mul h22).mul h33)
  have hgc : RationalAt p fun _ : σ → K ↦ g := RationalAt.const _ _
  refine ⟨hguard, fun h0 ↦ ?_⟩
  simp only [Entries.guard, mul_ne_zero_iff] at h0
  obtain ⟨⟨⟨⟨eU, eN⟩, eV⟩, eY⟩, ⟨-, e22⟩, e33⟩ := h0
  simp only [solve]
  exact ⟨⟨(h21.mul hV).div ((hgc.mul h22).mul hY) (mul_ne_zero (mul_ne_zero hg e22) eY),
      (((hgc.mul h22).mul h33).mul hU).div hV eV⟩,
    ⟨(h31.mul hN).div ((hgc.mul h33).mul hU) (mul_ne_zero (mul_ne_zero hg e33) eU),
      ((hgc.mul h33).mul hU).div hN eN⟩,
    h32.div h33 e33, hN.div (hgc.mul hU) (mul_ne_zero hg eU)⟩

variable (σ) in
/-- Rational dependence of a label `(t, d)`: both coordinates are rational. The local map
preserves it on its domain. -/
def rationalLocal {g : K} (e : K) (hg : g ≠ 0) :
    RationalLocal σ K (localMap g e) (Domain g e) where
  Rat p f := RationalAt p (fun x ↦ (f x).1) ∧ RationalAt p (fun x ↦ (f x).2)
  map h₁ h₂ h₃ hdom :=
    (rationalAt_solve hg (rationalEntriesAt_reverse g e h₁.1 h₁.2 h₂.1 h₂.2 h₃.1 h₃.2)).2 hdom
  domain h₁ h₂ h₃ hdom :=
    (rationalAt_solve hg
      (rationalEntriesAt_reverse g e h₁.1 h₁.2 h₂.1 h₂.2 h₃.1 h₃.2)).1.nearAt_ne_zero hdom
  separated := by
    intro p f f' hf hf' hne
    by_cases h1 : (f p).1 = (f' p).1
    · have h2 : (f p).2 ≠ (f' p).2 := fun h2 ↦ hne (Prod.ext h1 h2)
      exact (hf.2.nearAt_ne hf'.2 h2).mono fun x hx he ↦
        hx (congrArg (fun t : Label K ↦ t.2) he)
    · exact (hf.1.nearAt_ne hf'.1 h1).mono fun x hx he ↦ hx (congrArg Prod.fst he)

theorem ratState_coordState' {g : K} (e : K) (hg : g ≠ 0) (p : Fin 6 × Fin 2 → K) :
    (rationalLocal (Fin 6 × Fin 2) e hg).RatState p coordState :=
  fun k ↦ ⟨RationalAt.coord p (k, 0), RationalAt.coord p (k, 1)⟩

/-! ### The guards as polynomials -/

/-- The six coordinate polynomials, arranged as a triple of labels. -/
noncomputable def coordPolys : Triple (Label (MvPolynomial (Fin 3 × Fin 2) K)) :=
  ((X (0, 0), X (0, 1)), (X (1, 0), X (1, 1)), (X (2, 0), X (2, 1)))

/-- The guard of the local map as a polynomial in the six input coordinates. -/
noncomputable def guardPoly (g e : K) : MvPolynomial (Fin 3 × Fin 2) K :=
  (reverse (C g) (C e) coordPolys).guard (C g) (C e)

/-- The guard of the inverse local map as a polynomial in the six output coordinates. -/
noncomputable def invGuardPoly (g e : K) : MvPolynomial (Fin 3 × Fin 2) K :=
  (forward (C g) (C e) coordPolys).rguard (C g) (C e)

theorem eval_guardPoly (g e : K) (x : Fin 3 × Fin 2 → K) :
    eval x (guardPoly g e) = (reverse g e (coordTriple x)).guard g e := by
  simp [guardPoly, coordPolys, coordTriple, labelOf, reverse, Entries.guard, Entries.U,
    Entries.N, Entries.V, Entries.Y]

theorem eval_invGuardPoly (g e : K) (x : Fin 3 × Fin 2 → K) :
    eval x (invGuardPoly g e) = (forward g e (coordTriple x)).rguard g e := by
  simp [invGuardPoly, coordPolys, coordTriple, labelOf, forward, Entries.rguard, Entries.Kr,
    Entries.Ur, Entries.Nr, Entries.Vr, Entries.Yr]

/-- The test point `((-1/g, -2e/g), (1/2, -g/e), (0, 1/g))`. -/
def testPoint (g e : K) : Fin 3 × Fin 2 → K :=
  fun i ↦ ![![-1 / g, -2 * e / g], ![1 / 2, -g / e], ![0, 1 / g]] i.1 i.2

/-- The test point `((0, e/2), (3e, -g/e), (0, 1/g))`. -/
def invTestPoint (g e : K) : Fin 3 × Fin 2 → K :=
  fun i ↦ ![![0, e / 2], ![3 * e, -g / e], ![0, 1 / g]] i.1 i.2

variable [CharZero K]

/-- For `g ≠ 0`, `e ≠ 0` the guard is a nonzero polynomial: its value at `testPoint g e` is
`64 e⁸ / g¹⁴`. -/
theorem guardPoly_ne_zero {g e : K} (hg : g ≠ 0) (he : e ≠ 0) : guardPoly g e ≠ 0 := by
  intro h
  have hv := congrArg (eval (testPoint g e)) h
  rw [eval_guardPoly, map_zero] at hv
  have hval : (reverse g e (coordTriple (testPoint g e))).guard g e = 64 * e ^ 8 / g ^ 14 := by
    simp only [testPoint, coordTriple, labelOf, reverse, Entries.guard, Entries.U, Entries.N,
      Entries.V, Entries.Y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  rw [hval] at hv
  exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 8 he)) (pow_ne_zero 14 hg) hv

/-- For `g ≠ 0`, `e ≠ 0` the inverse guard is a nonzero polynomial: its value at
`invTestPoint g e` is `81/128 · e⁵ g⁵`. -/
theorem invGuardPoly_ne_zero {g e : K} (hg : g ≠ 0) (he : e ≠ 0) : invGuardPoly g e ≠ 0 := by
  intro h
  have hv := congrArg (eval (invTestPoint g e)) h
  rw [eval_invGuardPoly, map_zero] at hv
  have hval : (forward g e (coordTriple (invTestPoint g e))).rguard g e =
      81 / 128 * e ^ 5 * g ^ 5 := by
    simp only [invTestPoint, coordTriple, labelOf, forward, Entries.rguard, Entries.Kr,
      Entries.Ur, Entries.Nr, Entries.Vr, Entries.Yr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  rw [hval] at hv
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 5 he)) (pow_ne_zero 5 hg) hv

/-- **Generic uniqueness of the output.** -/
theorem generically_local_iff {g e : K} (hg : g ≠ 0) (he : e ≠ 0) :
    Generically fun x : Fin 3 × Fin 2 → K ↦
      ((block g e (coordTriple x).1).det ≠ 0 ∧ (block g e (coordTriple x).2.1).det ≠ 0 ∧
        (block g e (coordTriple x).2.2).det ≠ 0) ∧
      (∀ q' : Triple (Label K),
        LocalEquation (block g e) (coordTriple x) q' ↔ q' = localMap g e (coordTriple x)) ∧
      ((block g e (localMap g e (coordTriple x)).1).det ≠ 0 ∧
        (block g e (localMap g e (coordTriple x)).2.1).det ≠ 0 ∧
        (block g e (localMap g e (coordTriple x)).2.2).det ≠ 0) :=
  ⟨guardPoly g e, guardPoly_ne_zero hg he, fun x hx ↦
    have hd : Domain g e (coordTriple x) := by rw [Domain, ← eval_guardPoly]; exact hx
    ⟨det_ne_zero_of_domain _ hd, local_iff hg _ hd, localMap_det_ne_zero hg _ hd⟩⟩

/-- **Generic uniqueness of the input.** -/
theorem generically_inverse_local_iff {g e : K} (hg : g ≠ 0) (he : e ≠ 0) :
    Generically fun x : Fin 3 × Fin 2 → K ↦
      ((block g e (coordTriple x).1).det ≠ 0 ∧ (block g e (coordTriple x).2.1).det ≠ 0 ∧
        (block g e (coordTriple x).2.2).det ≠ 0) ∧
      (∀ q : Triple (Label K),
        LocalEquation (block g e) q (coordTriple x) ↔ q = invMap g e (coordTriple x)) ∧
      ((block g e (invMap g e (coordTriple x)).1).det ≠ 0 ∧
        (block g e (invMap g e (coordTriple x)).2.1).det ≠ 0 ∧
        (block g e (invMap g e (coordTriple x)).2.2).det ≠ 0) :=
  ⟨invGuardPoly g e, invGuardPoly_ne_zero hg he, fun x hx ↦
    have hd : InvDomain g e (coordTriple x) := by rw [InvDomain, ← eval_invGuardPoly]; exact hx
    ⟨det_ne_zero_of_invDomain _ hd, inverse_local_iff he _ hd, invMap_det_ne_zero he _ hd⟩⟩

end IntegrableSystems.Simplex.GaugeClass8.BQ
