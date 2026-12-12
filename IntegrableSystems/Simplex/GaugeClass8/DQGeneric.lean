module

public import IntegrableSystems.Simplex.GaugeClass8.DQFamily
public import IntegrableSystems.Simplex.TGL2BirSurface.Generic
public import IntegrableSystems.Simplex.TGL2Algebraic.Claim

/-!
# The family `dQ`: generic uniqueness in both directions and rational dependence

Over a field and for `g ≠ 0`, `e ≠ 0`:

* `generically_local_iff`: for generic input `(x, y, z) ∈ K⁶` the three blocks are invertible
  and the local equation has exactly one solution among all candidate outputs, `localMap g e`.
* `generically_inverse_local_iff`: the same for inputs of a generic output, `invMap g e`.
* `rationalLocal`: the local map preserves rational dependence of labels on its domain; the
  version with varying parameters in `DQWitness.lean` passes from one witness to a generic
  tetrahedron discrepancy.

The guards are nonzero polynomials for all `g ≠ 0`, `e ≠ 0`: at the test point
`((0, -1), (0, -1), (0, 0))` (labels `(w, n)`; the labels with `w = 0` are the line
`b = -1/g`, `c = -1/e` of the surface) their values are `-e⁹ g²` and `-e⁶ g⁹` (checked by
`scripts/cas/gauge_class8/testpt_dq.py check`).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass8.DQ

open MvPolynomial
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic
open IntegrableSystems.Simplex.TGL2BirSurface (labelOf coordTriple coordState ratState_coordState)

variable {σ K : Type*} [Field K]

/-- All six entries depend rationally on `x` near `p`. -/
def RationalEntriesAt (p : σ → K) (M : (σ → K) → Entries K) : Prop :=
  (RationalAt p (fun x ↦ (M x).e11) ∧ RationalAt p (fun x ↦ (M x).e12) ∧
    RationalAt p (fun x ↦ (M x).e13)) ∧
  (RationalAt p (fun x ↦ (M x).e21) ∧ RationalAt p (fun x ↦ (M x).e22) ∧
    RationalAt p (fun x ↦ (M x).e31))

/-- The entries of the reversed product are polynomial in the six input coordinates. -/
theorem rationalEntriesAt_reverse (g e : K) {p : σ → K}
    {w1 n1 w2 n2 w3 n3 : (σ → K) → K}
    (hw1 : RationalAt p w1) (hn1 : RationalAt p n1) (hw2 : RationalAt p w2)
    (hn2 : RationalAt p n2) (hw3 : RationalAt p w3) (hn3 : RationalAt p n3) :
    RationalEntriesAt p fun x ↦ reverse g e ((w1 x, n1 x), (w2 x, n2 x), (w3 x, n3 x)) := by
  simp only [RationalEntriesAt, reverse]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> rational_at

/-- The guard and the six outputs of `solve g e` depend rationally on `x` near `p` when the six
entries do and the guard does not vanish at `p`. -/
theorem rationalAt_solve {g e : K} (hg : g ≠ 0) (he : e ≠ 0) {p : σ → K}
    {M : (σ → K) → Entries K} (hM : RationalEntriesAt p M) :
    RationalAt p (fun x ↦ (M x).guard g e) ∧
    ((M p).guard g e ≠ 0 →
      (RationalAt p (fun x ↦ (solve g e (M x)).1.1) ∧
        RationalAt p (fun x ↦ (solve g e (M x)).1.2)) ∧
      (RationalAt p (fun x ↦ (solve g e (M x)).2.1.1) ∧
        RationalAt p (fun x ↦ (solve g e (M x)).2.1.2)) ∧
      (RationalAt p (fun x ↦ (solve g e (M x)).2.2.1) ∧
        RationalAt p (fun x ↦ (solve g e (M x)).2.2.2))) := by
  obtain ⟨⟨h11, h12, h13⟩, h21, h22, h31⟩ := hM
  have hgc : RationalAt p fun _ : σ → K ↦ g := RationalAt.const _ _
  have hec : RationalAt p fun _ : σ → K ↦ e := RationalAt.const _ _
  have hT : RationalAt p fun x ↦ (M x).T e := by
    simp only [Entries.T]
    rational_at
  have hN3 : RationalAt p fun x ↦ (M x).N3 g e := by
    simp only [Entries.N3]
    rational_at
  have hD1 : RationalAt p fun x ↦ (M x).D1 g e := by
    simp only [Entries.D1]
    rational_at
  have hD2 : RationalAt p fun x ↦ (M x).D2 g e := by
    simp only [Entries.D2]
    rational_at
  have hD3 : RationalAt p fun x ↦ (M x).D3 g e := by
    simp only [Entries.D3]
    rational_at
  have hU : RationalAt p fun x ↦ (M x).U := by
    simp only [Entries.U]
    rational_at
  have hguard : RationalAt p fun x ↦ (M x).guard g e := by
    simp only [Entries.guard]
    exact (((((h21.mul hT).mul hD1).mul hD2).mul hD3)).mul ((h13.mul h22).mul h31)
  refine ⟨hguard, fun h0 ↦ ?_⟩
  simp only [Entries.guard, mul_ne_zero_iff] at h0
  obtain ⟨⟨⟨⟨⟨e21, eT⟩, eD1⟩, eD2⟩, eD3⟩, -, e31⟩ := h0
  simp only [solve]
  exact ⟨⟨(((hgc.mul h31).mul hT).sub hD2).div ((hgc.mul h31).mul hT)
        (mul_ne_zero (mul_ne_zero hg e31) eT),
      (hgc.mul h11).div h21 e21⟩,
    ⟨(h31.add hec).div hec he, ((hec.mul h21).mul hT).neg.div hD2 eD2⟩,
    (hec.mul hN3).div hD1 eD1,
    (hU.mul hD1).div (hec.mul hD3) (mul_ne_zero he eD3)⟩

variable (σ) in
/-- Rational dependence of a label `(w, n)`: both coordinates are rational. The local map
preserves it on its domain. -/
def rationalLocal {g e : K} (hg : g ≠ 0) (he : e ≠ 0) :
    RationalLocal σ K (localMap g e) (Domain g e) where
  Rat p f := RationalAt p (fun x ↦ (f x).1) ∧ RationalAt p (fun x ↦ (f x).2)
  map h₁ h₂ h₃ hdom :=
    (rationalAt_solve hg he
      (rationalEntriesAt_reverse g e h₁.1 h₁.2 h₂.1 h₂.2 h₃.1 h₃.2)).2 hdom
  domain h₁ h₂ h₃ hdom :=
    (rationalAt_solve hg he
      (rationalEntriesAt_reverse g e h₁.1 h₁.2 h₂.1 h₂.2 h₃.1 h₃.2)).1.nearAt_ne_zero hdom
  separated := by
    intro p f f' hf hf' hne
    by_cases h1 : (f p).1 = (f' p).1
    · have h2 : (f p).2 ≠ (f' p).2 := fun h2 ↦ hne (Prod.ext h1 h2)
      exact (hf.2.nearAt_ne hf'.2 h2).mono fun x hx he ↦
        hx (congrArg (fun t : Label K ↦ t.2) he)
    · exact (hf.1.nearAt_ne hf'.1 h1).mono fun x hx he ↦ hx (congrArg Prod.fst he)

theorem ratState_coordState' {g e : K} (hg : g ≠ 0) (he : e ≠ 0) (p : Fin 6 × Fin 2 → K) :
    (rationalLocal (Fin 6 × Fin 2) hg he).RatState p coordState :=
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
  simp [guardPoly, coordPolys, coordTriple, labelOf, reverse, Entries.guard, Entries.T,
    Entries.N3, Entries.D1, Entries.D2, Entries.D3]

theorem eval_invGuardPoly (g e : K) (x : Fin 3 × Fin 2 → K) :
    eval x (invGuardPoly g e) = (forward g e (coordTriple x)).rguard g e := by
  simp [invGuardPoly, coordPolys, coordTriple, labelOf, forward, Entries.rguard, Entries.Tr,
    Entries.Nr, Entries.R1, Entries.R2, Entries.R3]

variable (K) in
/-- The test point `((0, -1), (0, -1), (0, 0))`, for both guards and all parameters. -/
def testPoint : Fin 3 × Fin 2 → K :=
  fun i ↦ ![![0, -1], ![0, -1], ![0, 0]] i.1 i.2

/-- For `g ≠ 0`, `e ≠ 0` the guard is a nonzero polynomial: its value at `testPoint` is
`-e⁹ g²`. -/
theorem guardPoly_ne_zero {g e : K} (hg : g ≠ 0) (he : e ≠ 0) : guardPoly g e ≠ 0 := by
  intro h
  have hev := congrArg (eval (testPoint K)) h
  rw [eval_guardPoly, map_zero] at hev
  have hv : (reverse g e (coordTriple (testPoint K))).guard g e = -(e ^ 9 * g ^ 2) := by
    simp only [testPoint, coordTriple, labelOf, reverse, Entries.guard, Entries.T, Entries.N3,
      Entries.D1, Entries.D2, Entries.D3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hv] at hev
  exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 9 he) (pow_ne_zero 2 hg)) hev

/-- For `g ≠ 0`, `e ≠ 0` the inverse guard is a nonzero polynomial: its value at `testPoint` is
`-e⁶ g⁹`. -/
theorem invGuardPoly_ne_zero {g e : K} (hg : g ≠ 0) (he : e ≠ 0) : invGuardPoly g e ≠ 0 := by
  intro h
  have hev := congrArg (eval (testPoint K)) h
  rw [eval_invGuardPoly, map_zero] at hev
  have hv : (forward g e (coordTriple (testPoint K))).rguard g e = -(e ^ 6 * g ^ 9) := by
    simp only [testPoint, coordTriple, labelOf, forward, Entries.rguard, Entries.Tr, Entries.Nr,
      Entries.R1, Entries.R2, Entries.R3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hv] at hev
  exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 6 he) (pow_ne_zero 9 hg)) hev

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
    ⟨det_ne_zero_of_domain hg he _ hd, local_iff hg he _ hd, localMap_det_ne_zero hg he _ hd⟩⟩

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
    ⟨det_ne_zero_of_invDomain hg he _ hd, inverse_local_iff hg he _ hd,
      invMap_det_ne_zero hg he _ hd⟩⟩

end IntegrableSystems.Simplex.GaugeClass8.DQ
