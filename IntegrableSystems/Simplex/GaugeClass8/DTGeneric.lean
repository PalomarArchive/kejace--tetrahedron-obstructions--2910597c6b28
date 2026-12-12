module

public import IntegrableSystems.Simplex.GaugeClass8.DTFamily
public import IntegrableSystems.Simplex.TGL2BirSurface.Generic
public import IntegrableSystems.Simplex.TGL2Algebraic.Claim

/-!
# The family `dT`: generic uniqueness in both directions and rational dependence

Over a field of characteristic zero and for `g ≠ 0`:

* `generically_local_iff`: for generic input `(x, y, z) ∈ K⁶` the three blocks are invertible
  and the local equation has exactly one solution among all candidate outputs, `localMap g`.
* `generically_inverse_local_iff`: the same for inputs of a generic output, `invMap g`.
* `rationalLocal`: the local map preserves rational dependence of labels on its domain; used
  in `DTWitness.lean` to pass from one witness to a generic tetrahedron discrepancy.

The guards are nonzero polynomials for every `g ≠ 0`: their values at the test points
`((-2,-2), (g,-1), (3,-1))` and `((-2/g, 1/(2g)), (-1, 1/g), (g/2, g/2))` are nonzero monomials
in `g` (found by `scripts/cas/gauge_class8/testpt.py`).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass8.DT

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
theorem rationalEntriesAt_reverse (g : K) {p : σ → K}
    {b1 c1 b2 c2 b3 c3 : (σ → K) → K}
    (hb1 : RationalAt p b1) (hc1 : RationalAt p c1) (hb2 : RationalAt p b2)
    (hc2 : RationalAt p c2) (hb3 : RationalAt p b3) (hc3 : RationalAt p c3) :
    RationalEntriesAt p fun x ↦ reverse g ((b1 x, c1 x), (b2 x, c2 x), (b3 x, c3 x)) := by
  simp only [RationalEntriesAt, reverse]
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
  obtain ⟨⟨h11, h12, h13⟩, h21, h22, h31⟩ := hM
  have hP : RationalAt p fun x ↦ (M x).P g := by
    simp only [Entries.P]
    rational_at
  have hS : RationalAt p fun x ↦ (M x).S := by
    simp only [Entries.S]
    rational_at
  have hW : RationalAt p fun x ↦ (M x).W g := by
    simp only [Entries.W]
    rational_at
  have hguard : RationalAt p fun x ↦ (M x).guard g := by
    simp only [Entries.guard]
    exact (((h21.mul hP).mul hS).mul hW).mul ((h13.mul h22).mul h31)
  have hgc : RationalAt p fun _ : σ → K ↦ g := RationalAt.const _ _
  refine ⟨hguard, fun h0 ↦ ?_⟩
  simp only [Entries.guard, mul_ne_zero_iff] at h0
  obtain ⟨⟨⟨⟨e21, eP⟩, eS⟩, eW⟩, -⟩ := h0
  simp only [solve]
  exact ⟨⟨(hP.mul hS).div (hgc.mul hW) (mul_ne_zero hg eW),
      (h21.mul hS).div (hgc.mul hW) (mul_ne_zero hg eW)⟩,
    ⟨((hgc.mul hP).mul h22).div hS eS, h31⟩,
    ((hgc.mul h13).mul hW).div (hP.mul hS) (mul_ne_zero eP eS),
    hW.div (h21.mul hP) (mul_ne_zero e21 eP)⟩

variable (σ) in
/-- Rational dependence of a label `(b, c)`: both coordinates are rational. The local map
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
  simp [guardPoly, coordPolys, coordTriple, labelOf, reverse, Entries.guard, Entries.P,
    Entries.S, Entries.W]

theorem eval_invGuardPoly (g : K) (x : Fin 3 × Fin 2 → K) :
    eval x (invGuardPoly g) = (forward g (coordTriple x)).rguard g := by
  simp [invGuardPoly, coordPolys, coordTriple, labelOf, forward, Entries.rguard, Entries.Q,
    Entries.Kq, Entries.L]

/-- The test point `((-2, -2), (g, -1), (3, -1))`. -/
def testPoint (g : K) : Fin 3 × Fin 2 → K :=
  fun i ↦ ![![-2, -2], ![g, -1], ![3, -1]] i.1 i.2

/-- The test point `((-2/g, 1/(2g)), (-1, 1/g), (g/2, g/2))`. -/
def invTestPoint (g : K) : Fin 3 × Fin 2 → K :=
  fun i ↦ ![![-2 / g, 1 / (2 * g)], ![-1, 1 / g], ![g / 2, g / 2]] i.1 i.2

variable [CharZero K]

/-- For `g ≠ 0` the guard is a nonzero polynomial: its value at `testPoint g` is
`-2¹⁷ · 3 · g⁸`. -/
theorem guardPoly_ne_zero {g : K} (hg : g ≠ 0) : guardPoly g ≠ 0 := by
  intro h
  have he := congrArg (eval (testPoint g)) h
  rw [eval_guardPoly, map_zero] at he
  have hv : (reverse g (coordTriple (testPoint g))).guard g = -(2 ^ 17 * 3 * g ^ 8) := by
    simp only [testPoint, coordTriple, labelOf, reverse, Entries.guard, Entries.P, Entries.S,
      Entries.W, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hv] at he
  exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 8 hg)) he

/-- For `g ≠ 0` the inverse guard is a nonzero polynomial: its value at `invTestPoint g` is
`5⁵ / 2¹² · g³`. -/
theorem invGuardPoly_ne_zero {g : K} (hg : g ≠ 0) : invGuardPoly g ≠ 0 := by
  intro h
  have he := congrArg (eval (invTestPoint g)) h
  rw [eval_invGuardPoly, map_zero] at he
  have hv : (forward g (coordTriple (invTestPoint g))).rguard g = 5 ^ 5 / 2 ^ 12 * g ^ 3 := by
    simp only [invTestPoint, coordTriple, labelOf, forward, Entries.rguard, Entries.Q,
      Entries.Kq, Entries.L, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  rw [hv] at he
  exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hg) he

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

end IntegrableSystems.Simplex.GaugeClass8.DT
