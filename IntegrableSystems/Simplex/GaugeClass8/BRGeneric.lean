module

public import IntegrableSystems.Simplex.GaugeClass8.BRFamily
public import IntegrableSystems.Simplex.TGL2BirSurface.Generic
public import IntegrableSystems.Simplex.TGL2Algebraic.Claim

/-!
# The family `bR`: generic uniqueness in both directions and rational dependence

Over a field of characteristic zero and for `g ≠ 0`:

* `generically_local_iff`: for generic input `(x, y, z) ∈ K⁶` the three blocks are invertible
  and the local equation has exactly one solution among all candidate outputs, `localMap g`.
* `generically_inverse_local_iff`: the same for inputs of a generic output, `invMap g`.
* `rationalLocal`: the local map preserves rational dependence of labels on its domain; used
  in `BRWitness.lean` to pass from one witness to a generic tetrahedron discrepancy.

The guards are nonzero polynomials for every `g ≠ 0`. No single point with labels in `ℚ[g, g⁻¹]`
makes a whole guard a monomial in `g`, so each guard is split into two factors with one test point
each (labels `(w, m)`, found by `scripts/cas/gauge_class8/testpt_br.py`):

* `guard = guardA * V`: `guardA = 192 / g¹⁰` at `((1/g,-1), (1/g,-1), (1/g,-1))` and
  `V = 2 / g` at `((1,-1), (-1/(2g),-1), (1/g,-1))`;
* `rguard = rguardA * Lq`: `rguardA = -256 g⁷` at `((1,-1), (1,-1), (1,-1))` and
  `Lq = 16 g³` at `((-1,-1), (1,-1), (1,-1))`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass8.BR

open MvPolynomial
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic
open IntegrableSystems.Simplex.TGL2BirSurface (labelOf coordTriple coordState ratState_coordState)

section Split

variable {R : Type*} [CommRing R] (g : R)

namespace Entries

variable (M : Entries R)

/-- The guard without its factor `V`. -/
def guardA : R := M.e21 * M.e31 * M.e32 * M.T * M.U g * (M.e11 * M.e22 * M.e33)

/-- The inverse guard without its factor `Lq`. -/
def rguardA : R := M.e21 * M.e32 * M.A * M.B g * M.Dq * (M.e11 * M.e22 * M.e33)

theorem guard_eq : M.guard g = M.guardA g * M.V g := by
  simp only [guard, guardA]
  ring

theorem rguard_eq : M.rguard g = M.rguardA g * M.Lq g := by
  simp only [rguard, rguardA]
  ring

end Entries

end Split

variable {σ K : Type*} [Field K]

/-- All six entries depend rationally on `x` near `p`. -/
def RationalEntriesAt (p : σ → K) (M : (σ → K) → Entries K) : Prop :=
  (RationalAt p (fun x ↦ (M x).e11) ∧ RationalAt p (fun x ↦ (M x).e21) ∧
    RationalAt p (fun x ↦ (M x).e22)) ∧
  (RationalAt p (fun x ↦ (M x).e31) ∧ RationalAt p (fun x ↦ (M x).e32) ∧
    RationalAt p (fun x ↦ (M x).e33))

/-- The entries of the reversed product are polynomial in the six input coordinates. -/
theorem rationalEntriesAt_reverse (g : K) {p : σ → K}
    {w1 m1 w2 m2 w3 m3 : (σ → K) → K}
    (hw1 : RationalAt p w1) (hm1 : RationalAt p m1) (hw2 : RationalAt p w2)
    (hm2 : RationalAt p m2) (hw3 : RationalAt p w3) (hm3 : RationalAt p m3) :
    RationalEntriesAt p fun x ↦ reverse g ((w1 x, m1 x), (w2 x, m2 x), (w3 x, m3 x)) := by
  simp only [RationalEntriesAt, reverse, aOf, cOf, dOf]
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
  have hT : RationalAt p fun x ↦ (M x).T := by
    simp only [Entries.T]
    rational_at
  have hU : RationalAt p fun x ↦ (M x).U g := by
    simp only [Entries.U]
    rational_at
  have hV : RationalAt p fun x ↦ (M x).V g := by
    simp only [Entries.V, Entries.U, Entries.T]
    rational_at
  have hguard : RationalAt p fun x ↦ (M x).guard g := by
    simp only [Entries.guard]
    exact (((((h21.mul h31).mul h32).mul hT).mul hU).mul hV).mul ((h11.mul h22).mul h33)
  have hgc : RationalAt p fun _ : σ → K ↦ g := RationalAt.const _ _
  refine ⟨hguard, fun h0 ↦ ?_⟩
  simp only [Entries.guard, mul_ne_zero_iff] at h0
  obtain ⟨⟨⟨⟨⟨⟨e21, e31⟩, e32⟩, eT⟩, eU⟩, eV⟩, ⟨e11, e22⟩, -⟩ := h0
  simp only [solve]
  exact ⟨⟨((((h21.pow 2).mul h22).mul h31).mul hT).div hV eV,
      h11.neg.div (hgc.mul h21) (mul_ne_zero hg e21)⟩,
    ⟨(((h11.mul h22).mul (h31.pow 3)).mul hT).div hV eV,
      hV.div (((h11.mul h22).mul (h31.pow 2)).mul hT)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero e11 e22) (pow_ne_zero 2 e31)) eT)⟩,
    (hT.mul hV).neg.div (((h21.mul h31).mul (h32.pow 2)).mul hU)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero e21 e31) (pow_ne_zero 2 e32)) eU),
    h32.div hT eT⟩

variable (σ) in
/-- Rational dependence of a label `(w, m)`: both coordinates are rational. The local map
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
  simp [guardPoly, coordPolys, coordTriple, labelOf, reverse, aOf, cOf, dOf, Entries.guard,
    Entries.T, Entries.U, Entries.V]

theorem eval_invGuardPoly (g : K) (x : Fin 3 × Fin 2 → K) :
    eval x (invGuardPoly g) = (forward g (coordTriple x)).rguard g := by
  simp [invGuardPoly, coordPolys, coordTriple, labelOf, forward, aOf, cOf, dOf, Entries.rguard,
    Entries.A, Entries.B, Entries.Dq, Entries.Lq]

theorem eval_guardA (g : K) (x : Fin 3 × Fin 2 → K) :
    eval x ((reverse (C g) coordPolys).guardA (C g)) = (reverse g (coordTriple x)).guardA g := by
  simp [coordPolys, coordTriple, labelOf, reverse, aOf, cOf, dOf, Entries.guardA, Entries.T,
    Entries.U]

theorem eval_V (g : K) (x : Fin 3 × Fin 2 → K) :
    eval x ((reverse (C g) coordPolys).V (C g)) = (reverse g (coordTriple x)).V g := by
  simp [coordPolys, coordTriple, labelOf, reverse, aOf, cOf, dOf, Entries.T, Entries.U,
    Entries.V]

theorem eval_rguardA (g : K) (x : Fin 3 × Fin 2 → K) :
    eval x ((forward (C g) coordPolys).rguardA (C g)) = (forward g (coordTriple x)).rguardA g := by
  simp [coordPolys, coordTriple, labelOf, forward, aOf, cOf, dOf, Entries.rguardA, Entries.A,
    Entries.B, Entries.Dq]

theorem eval_Lq (g : K) (x : Fin 3 × Fin 2 → K) :
    eval x ((forward (C g) coordPolys).Lq (C g)) = (forward g (coordTriple x)).Lq g := by
  simp [coordPolys, coordTriple, labelOf, forward, aOf, cOf, dOf, Entries.A, Entries.B,
    Entries.Dq, Entries.Lq]

/-- The test point `((1/g, -1), (1/g, -1), (1/g, -1))` for `guardA`. -/
def testPoint (g : K) : Fin 3 × Fin 2 → K :=
  fun i ↦ ![![1 / g, -1], ![1 / g, -1], ![1 / g, -1]] i.1 i.2

/-- The test point `((1, -1), (-1/(2g), -1), (1/g, -1))` for `V`; there `e31 = 0`. -/
def testPointV (g : K) : Fin 3 × Fin 2 → K :=
  fun i ↦ ![![1, -1], ![-1 / (2 * g), -1], ![1 / g, -1]] i.1 i.2

variable (K) in
/-- The test point `((1, -1), (1, -1), (1, -1))` for `rguardA`. -/
def invTestPoint : Fin 3 × Fin 2 → K :=
  fun i ↦ ![![1, -1], ![1, -1], ![1, -1]] i.1 i.2

variable (K) in
/-- The test point `((-1, -1), (1, -1), (1, -1))` for `Lq`; there `B = 0`. -/
def invTestPointL : Fin 3 × Fin 2 → K :=
  fun i ↦ ![![-1, -1], ![1, -1], ![1, -1]] i.1 i.2

variable [CharZero K]

/-- For `g ≠ 0` the guard is a nonzero polynomial: it is the product of `guardA`, with value
`192 / g¹⁰` at `testPoint g`, and `V`, with value `2 / g` at `testPointV g`. -/
theorem guardPoly_ne_zero {g : K} (hg : g ≠ 0) : guardPoly g ≠ 0 := by
  rw [guardPoly, Entries.guard_eq]
  refine mul_ne_zero (fun h ↦ ?_) (fun h ↦ ?_)
  · have he := congrArg (eval (testPoint g)) h
    rw [eval_guardA, map_zero] at he
    have hv : (reverse g (coordTriple (testPoint g))).guardA g = 192 / g ^ 10 := by
      simp only [testPoint, coordTriple, labelOf, reverse, aOf, cOf, dOf, Entries.guardA,
        Entries.T, Entries.U, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      field_simp
      ring
    rw [hv] at he
    exact div_ne_zero (by norm_num) (pow_ne_zero 10 hg) he
  · have he := congrArg (eval (testPointV g)) h
    rw [eval_V, map_zero] at he
    have hv : (reverse g (coordTriple (testPointV g))).V g = 2 / g := by
      simp only [testPointV, coordTriple, labelOf, reverse, aOf, cOf, dOf, Entries.T,
        Entries.U, Entries.V, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      field_simp
      ring
    rw [hv] at he
    exact div_ne_zero (by norm_num) hg he

/-- For `g ≠ 0` the inverse guard is a nonzero polynomial: it is the product of `rguardA`, with
value `-256 g⁷` at `invTestPoint`, and `Lq`, with value `16 g³` at `invTestPointL`. -/
theorem invGuardPoly_ne_zero {g : K} (hg : g ≠ 0) : invGuardPoly g ≠ 0 := by
  rw [invGuardPoly, Entries.rguard_eq]
  refine mul_ne_zero (fun h ↦ ?_) (fun h ↦ ?_)
  · have he := congrArg (eval (invTestPoint K)) h
    rw [eval_rguardA, map_zero] at he
    have hv : (forward g (coordTriple (invTestPoint K))).rguardA g = -(256 * g ^ 7) := by
      simp only [invTestPoint, coordTriple, labelOf, forward, aOf, cOf, dOf, Entries.rguardA,
        Entries.A, Entries.B, Entries.Dq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hv] at he
    exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 7 hg)) he
  · have he := congrArg (eval (invTestPointL K)) h
    rw [eval_Lq, map_zero] at he
    have hv : (forward g (coordTriple (invTestPointL K))).Lq g = 16 * g ^ 3 := by
      simp only [invTestPointL, coordTriple, labelOf, forward, aOf, cOf, dOf, Entries.A,
        Entries.B, Entries.Dq, Entries.Lq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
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

end IntegrableSystems.Simplex.GaugeClass8.BR
