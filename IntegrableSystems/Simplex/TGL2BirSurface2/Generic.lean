module

public import IntegrableSystems.Simplex.TGL2Algebraic.Generic
public import IntegrableSystems.Simplex.TGL2BirSurface2.Family

/-!
# The surface family `[[p, p - q], [q, 0]]`: generic uniqueness in both directions

Over a field of characteristic zero, with `Generically` as in `TGL2Algebraic/Generic.lean`:

* `generically_local_iff`: for generic input `(x, y, z) ∈ K⁶`, all three blocks are invertible
  and the original local equation has exactly one solution among all candidate outputs,
  namely `localMap (x, y, z)`, whose blocks are again invertible.
* `generically_inverse_local_iff`: for generic output `(u, v, w) ∈ K⁶`, all three blocks are
  invertible and the original local equation has exactly one solution among all candidate
  inputs, namely `invMap (u, v, w)`, whose blocks are again invertible.
* `rationalLocal`: the local map preserves rational dependence of labels on its domain.
  `Witness.lean` uses it to pass from one rational witness to a generic tetrahedron
  discrepancy.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2BirSurface2

open MvPolynomial
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic

variable {σ K : Type*} [Field K]

/-- All six corner entries depend rationally on `x` near `p`. -/
def RationalCornerAt (p : σ → K) (M : (σ → K) → Corner K) : Prop :=
  (RationalAt p (fun x ↦ (M x).e11) ∧ RationalAt p (fun x ↦ (M x).e12) ∧
    RationalAt p (fun x ↦ (M x).e13)) ∧
  (RationalAt p (fun x ↦ (M x).e21) ∧ RationalAt p (fun x ↦ (M x).e22) ∧
    RationalAt p (fun x ↦ (M x).e31))

/-- The corner entries of the reversed product are polynomial in the six input coordinates. -/
theorem rationalCornerAt_reverse {p : σ → K}
    {p1 q1 p2 q2 p3 q3 : (σ → K) → K}
    (hp1 : RationalAt p p1) (hq1 : RationalAt p q1) (hp2 : RationalAt p p2)
    (hq2 : RationalAt p q2) (hp3 : RationalAt p p3) (hq3 : RationalAt p q3) :
    RationalCornerAt p fun x ↦ reverse ((p1 x, q1 x), (p2 x, q2 x), (p3 x, q3 x)) := by
  simp only [RationalCornerAt, reverse]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> rational_at

/-- The guard and the six outputs of `solve` depend rationally on `x` near `p` when the six
entries do and the guard does not vanish at `p`. -/
theorem rationalAt_solve {p : σ → K} {M : (σ → K) → Corner K}
    (hM : RationalCornerAt p M) :
    RationalAt p (fun x ↦ (M x).guard) ∧
    ((M p).guard ≠ 0 →
      (RationalAt p (fun x ↦ (solve (M x)).1.1) ∧
        RationalAt p (fun x ↦ (solve (M x)).1.2)) ∧
      (RationalAt p (fun x ↦ (solve (M x)).2.1.1) ∧
        RationalAt p (fun x ↦ (solve (M x)).2.1.2)) ∧
      (RationalAt p (fun x ↦ (solve (M x)).2.2.1) ∧
        RationalAt p (fun x ↦ (solve (M x)).2.2.2))) := by
  obtain ⟨⟨h11, h12, h13⟩, h21, h22, h31⟩ := hM
  have hD : RationalAt p fun x ↦ (M x).D := by
    simp only [Corner.D]
    rational_at
  have hE : RationalAt p fun x ↦ (M x).E := by
    simp only [Corner.E]
    rational_at
  have hH : RationalAt p fun x ↦ (M x).Hf := by
    simp only [Corner.Hf]
    exact (h31.mul hE).sub (h22.mul hD)
  have hP : RationalAt p fun x ↦ (M x).P := by
    simp only [Corner.P]
    rational_at
  have hdet : RationalAt p fun x ↦ (M x).det := by
    simp only [Corner.det]
    rational_at
  have hguard : RationalAt p fun x ↦ (M x).guard := by
    simp only [Corner.guard]
    exact ((((h21.mul hD).mul hE).mul hH).mul hdet)
  refine ⟨hguard, fun h0 ↦ ?_⟩
  simp only [Corner.guard, mul_ne_zero_iff] at h0
  obtain ⟨⟨⟨⟨e21, eD⟩, eE⟩, eH⟩, -⟩ := h0
  simp only [solve]
  exact ⟨⟨(h11.mul hE).div hH eH, (h21.mul hE).div hH eH⟩,
    ⟨hH.div hE eE, h31⟩,
    (hP.mul hH).div ((hD.mul h21).mul hE) (mul_ne_zero (mul_ne_zero eD e21) eE),
    hH.neg.div (hD.mul h21) (mul_ne_zero eD e21)⟩

variable (σ K) in
/-- Rational dependence of a label `(p, q)`: both coordinates are rational. The local map
preserves it on its domain. -/
def rationalLocal : RationalLocal σ K (localMap (K := K)) Domain where
  Rat p f := RationalAt p (fun x ↦ (f x).1) ∧ RationalAt p (fun x ↦ (f x).2)
  map h₁ h₂ h₃ hdom :=
    (rationalAt_solve (rationalCornerAt_reverse h₁.1 h₁.2 h₂.1 h₂.2 h₃.1 h₃.2)).2 hdom
  domain h₁ h₂ h₃ hdom :=
    (rationalAt_solve
      (rationalCornerAt_reverse h₁.1 h₁.2 h₂.1 h₂.2 h₃.1 h₃.2)).1.nearAt_ne_zero hdom
  separated := by
    intro p f g hf hg hne
    by_cases h1 : (f p).1 = (g p).1
    · have h2 : (f p).2 ≠ (g p).2 := fun h2 ↦ hne (Prod.ext h1 h2)
      exact (hf.2.nearAt_ne hg.2 h2).mono fun x hx he ↦
        hx (congrArg (fun t : Label K ↦ t.2) he)
    · exact (hf.1.nearAt_ne hg.1 h1).mono fun x hx he ↦ hx (congrArg Prod.fst he)

/-- The label with coordinates `x (i, 0), x (i, 1)`. -/
def labelOf {ι : Type*} (x : ι × Fin 2 → K) (i : ι) : Label K := (x (i, 0), x (i, 1))

/-- The triple with coordinates `x`. -/
def coordTriple (x : Fin 3 × Fin 2 → K) : Triple (Label K) :=
  (labelOf x 0, labelOf x 1, labelOf x 2)

/-- The state with coordinates `x`. -/
def coordState (x : Fin 6 × Fin 2 → K) : State (Label K) := labelOf x

theorem ratState_coordState (p : Fin 6 × Fin 2 → K) :
    (rationalLocal (Fin 6 × Fin 2) K).RatState p coordState :=
  fun k ↦ ⟨RationalAt.coord p (k, 0), RationalAt.coord p (k, 1)⟩

/-- The six coordinate polynomials, arranged as a triple of labels. -/
noncomputable def coordPolys : Triple (Label (MvPolynomial (Fin 3 × Fin 2) K)) :=
  ((X (0, 0), X (0, 1)), (X (1, 0), X (1, 1)), (X (2, 0), X (2, 1)))

/-- The guard of the local map as a polynomial in the six input coordinates. -/
noncomputable def guardPoly : MvPolynomial (Fin 3 × Fin 2) K := (reverse coordPolys).guard

/-- The guard of the inverse local map as a polynomial in the six output coordinates. -/
noncomputable def invGuardPoly : MvPolynomial (Fin 3 × Fin 2) K := (forward coordPolys).rguard

theorem eval_guardPoly (x : Fin 3 × Fin 2 → K) :
    eval x guardPoly = (reverse (coordTriple x)).guard := by
  simp [guardPoly, coordPolys, coordTriple, labelOf, reverse, Corner.guard, Corner.D, Corner.E,
    Corner.Hf, Corner.det]

theorem eval_invGuardPoly (x : Fin 3 × Fin 2 → K) :
    eval x invGuardPoly = (forward (coordTriple x)).rguard := by
  simp [invGuardPoly, coordPolys, coordTriple, labelOf, forward, Corner.rguard, Corner.H,
    Corner.L, Corner.det]

/-- A test point: the labels `(2, 1), (2, 1), (1, 2)`. -/
def testPoint : Fin 3 × Fin 2 → K := fun i ↦
  if i.1 = 2 then (if i.2 = 0 then 1 else 2) else (if i.2 = 0 then 2 else 1)

theorem coordTriple_testPoint : coordTriple (testPoint (K := K)) = ((2, 1), (2, 1), (1, 2)) := by
  simp [coordTriple, labelOf, testPoint]

/-- In characteristic zero the guard is a nonzero polynomial: its value at `testPoint` is
`30`. -/
theorem guardPoly_ne_zero [CharZero K] : (guardPoly : MvPolynomial (Fin 3 × Fin 2) K) ≠ 0 := by
  intro h
  have he := congrArg (eval (testPoint (K := K))) h
  rw [eval_guardPoly, map_zero, coordTriple_testPoint] at he
  simp only [reverse, Corner.guard, Corner.D, Corner.E, Corner.Hf, Corner.det] at he
  norm_num at he

/-- In characteristic zero the inverse guard is a nonzero polynomial: its value at
`testPoint` is `30`. -/
theorem invGuardPoly_ne_zero [CharZero K] :
    (invGuardPoly : MvPolynomial (Fin 3 × Fin 2) K) ≠ 0 := by
  intro h
  have he := congrArg (eval (testPoint (K := K))) h
  rw [eval_invGuardPoly, map_zero, coordTriple_testPoint] at he
  simp only [forward, Corner.rguard, Corner.H, Corner.L, Corner.det] at he
  norm_num at he

/-- **Generic uniqueness of the output.** Over a field of characteristic zero and for generic
input, the three input blocks are invertible, the original local equation holds exactly for
the output `localMap` among all candidate outputs, and the three output blocks are
invertible. -/
theorem generically_local_iff [CharZero K] :
    Generically fun x : Fin 3 × Fin 2 → K ↦
      ((block (coordTriple x).1).det ≠ 0 ∧ (block (coordTriple x).2.1).det ≠ 0 ∧
        (block (coordTriple x).2.2).det ≠ 0) ∧
      (∀ q' : Triple (Label K),
        LocalEquation block (coordTriple x) q' ↔ q' = localMap (coordTriple x)) ∧
      ((block (localMap (coordTriple x)).1).det ≠ 0 ∧
        (block (localMap (coordTriple x)).2.1).det ≠ 0 ∧
        (block (localMap (coordTriple x)).2.2).det ≠ 0) :=
  ⟨guardPoly, guardPoly_ne_zero, fun x hx ↦
    have hd : Domain (coordTriple x) := by rw [Domain, ← eval_guardPoly]; exact hx
    ⟨det_ne_zero_of_domain _ hd, local_iff _ hd, localMap_det_ne_zero _ hd⟩⟩

/-- **Generic uniqueness of the input.** Over a field of characteristic zero and for generic
output, the three output blocks are invertible, the original local equation holds exactly for
the input `invMap` among all candidate inputs, and the three input blocks are invertible. -/
theorem generically_inverse_local_iff [CharZero K] :
    Generically fun x : Fin 3 × Fin 2 → K ↦
      ((block (coordTriple x).1).det ≠ 0 ∧ (block (coordTriple x).2.1).det ≠ 0 ∧
        (block (coordTriple x).2.2).det ≠ 0) ∧
      (∀ q : Triple (Label K),
        LocalEquation block q (coordTriple x) ↔ q = invMap (coordTriple x)) ∧
      ((block (invMap (coordTriple x)).1).det ≠ 0 ∧
        (block (invMap (coordTriple x)).2.1).det ≠ 0 ∧
        (block (invMap (coordTriple x)).2.2).det ≠ 0) :=
  ⟨invGuardPoly, invGuardPoly_ne_zero, fun x hx ↦
    have hd : InvDomain (coordTriple x) := by rw [InvDomain, ← eval_invGuardPoly]; exact hx
    ⟨det_ne_zero_of_invDomain _ hd, inverse_local_iff _ hd, invMap_det_ne_zero _ hd⟩⟩

end IntegrableSystems.Simplex.TGL2BirSurface2
