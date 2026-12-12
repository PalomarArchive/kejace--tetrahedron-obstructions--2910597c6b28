module

public import IntegrableSystems.Simplex.TGL2Algebraic.Generic
public import IntegrableSystems.Simplex.TGL2BirSurface.Family

/-!
# The surface family `[[1 + t + t d, t d], [0, d]]`: generic uniqueness in both directions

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

namespace IntegrableSystems.Simplex.TGL2BirSurface

open MvPolynomial
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic

variable {σ K : Type*} [Field K]

/-- All six entries depend rationally on `x` near `p`. -/
def RationalEntriesAt (p : σ → K) (M : (σ → K) → Entries K) : Prop :=
  (RationalAt p (fun x ↦ (M x).m11) ∧ RationalAt p (fun x ↦ (M x).m12) ∧
    RationalAt p (fun x ↦ (M x).m13)) ∧
  (RationalAt p (fun x ↦ (M x).m22) ∧ RationalAt p (fun x ↦ (M x).m23) ∧
    RationalAt p (fun x ↦ (M x).m33))

/-- The entries of the reversed product are polynomial in the six input coordinates. -/
theorem rationalEntriesAt_reverse {p : σ → K}
    {t1 d1 t2 d2 t3 d3 : (σ → K) → K}
    (ht1 : RationalAt p t1) (hd1 : RationalAt p d1) (ht2 : RationalAt p t2)
    (hd2 : RationalAt p d2) (ht3 : RationalAt p t3) (hd3 : RationalAt p d3) :
    RationalEntriesAt p fun x ↦ reverse ((t1 x, d1 x), (t2 x, d2 x), (t3 x, d3 x)) := by
  simp only [RationalEntriesAt, reverse]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> rational_at

/-- The guard and the six outputs of `solve` depend rationally on `x` near `p` when the six
entries do and the guard does not vanish at `p`. -/
theorem rationalAt_solve {p : σ → K} {M : (σ → K) → Entries K}
    (hM : RationalEntriesAt p M) :
    RationalAt p (fun x ↦ (M x).guard) ∧
    ((M p).guard ≠ 0 →
      (RationalAt p (fun x ↦ (solve (M x)).1.1) ∧
        RationalAt p (fun x ↦ (solve (M x)).1.2)) ∧
      (RationalAt p (fun x ↦ (solve (M x)).2.1.1) ∧
        RationalAt p (fun x ↦ (solve (M x)).2.1.2)) ∧
      (RationalAt p (fun x ↦ (solve (M x)).2.2.1) ∧
        RationalAt p (fun x ↦ (solve (M x)).2.2.2))) := by
  obtain ⟨⟨h11, h12, h13⟩, h22, h23, h33⟩ := hM
  have hK : RationalAt p fun x ↦ (M x).K1 := by
    simp only [Entries.K1]
    rational_at
  have hQ : RationalAt p fun x ↦ (M x).Q := by
    simp only [Entries.Q]
    rational_at
  have hW : RationalAt p fun x ↦ (M x).W := by
    simp only [Entries.W]
    rational_at
  have hV : RationalAt p fun x ↦ (M x).V := by
    simp only [Entries.V]
    rational_at
  have hP : RationalAt p fun x ↦ (M x).P := by
    simp only [Entries.P]
    rational_at
  have hdet : RationalAt p fun x ↦ (M x).det := by
    simp only [Entries.det]
    rational_at
  have hguard : RationalAt p fun x ↦ (M x).guard := by
    simp only [Entries.guard]
    exact (((((h22.mul h33).mul hK).mul hQ).mul hW).mul hV).mul hdet
  refine ⟨hguard, fun h0 ↦ ?_⟩
  simp only [Entries.guard, mul_ne_zero_iff] at h0
  obtain ⟨⟨⟨⟨⟨⟨e22, e33⟩, eK⟩, eQ⟩, eW⟩, eV⟩, -⟩ := h0
  simp only [solve]
  exact ⟨⟨h12.div h22 e22, hW.div (h33.mul hK) (mul_ne_zero e33 eK)⟩,
    ⟨(hP.mul hK).div hV eV, hQ.neg.div hK eK⟩,
    (h23.mul hQ).neg.div hW eW, (h33.mul hK).neg.div hQ eQ⟩

variable (σ K) in
/-- Rational dependence of a label `(t, d)`: both coordinates are rational. The local map
preserves it on its domain. -/
def rationalLocal : RationalLocal σ K (localMap (K := K)) Domain where
  Rat p f := RationalAt p (fun x ↦ (f x).1) ∧ RationalAt p (fun x ↦ (f x).2)
  map h₁ h₂ h₃ hdom :=
    (rationalAt_solve (rationalEntriesAt_reverse h₁.1 h₁.2 h₂.1 h₂.2 h₃.1 h₃.2)).2 hdom
  domain h₁ h₂ h₃ hdom :=
    (rationalAt_solve (rationalEntriesAt_reverse h₁.1 h₁.2 h₂.1 h₂.2 h₃.1 h₃.2)).1.nearAt_ne_zero
      hdom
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
  simp [guardPoly, coordPolys, coordTriple, labelOf, reverse, Entries.guard, Entries.K1,
    Entries.Q, Entries.W, Entries.V, Entries.det]

theorem eval_invGuardPoly (x : Fin 3 × Fin 2 → K) :
    eval x invGuardPoly = (forward (coordTriple x)).rguard := by
  simp [invGuardPoly, coordPolys, coordTriple, labelOf, forward, Entries.rguard, Entries.K2,
    Entries.Qr, Entries.Wr, Entries.Vr, Entries.det]

/-- A test point: all six coordinates equal to `1`. -/
def testPoint : Fin 3 × Fin 2 → K := fun _ ↦ 1

/-- In characteristic zero the guard is a nonzero polynomial: its value at `testPoint` is
`6200145`. -/
theorem guardPoly_ne_zero [CharZero K] : (guardPoly : MvPolynomial (Fin 3 × Fin 2) K) ≠ 0 := by
  intro h
  have he := congrArg (eval (testPoint (K := K))) h
  rw [eval_guardPoly, map_zero] at he
  simp only [testPoint, coordTriple, labelOf, reverse, Entries.guard, Entries.K1, Entries.Q,
    Entries.W, Entries.V, Entries.det] at he
  norm_num at he

/-- In characteristic zero the inverse guard is a nonzero polynomial: its value at
`testPoint` is `-688905`. -/
theorem invGuardPoly_ne_zero [CharZero K] :
    (invGuardPoly : MvPolynomial (Fin 3 × Fin 2) K) ≠ 0 := by
  intro h
  have he := congrArg (eval (testPoint (K := K))) h
  rw [eval_invGuardPoly, map_zero] at he
  simp only [testPoint, coordTriple, labelOf, forward, Entries.rguard, Entries.K2, Entries.Qr,
    Entries.Wr, Entries.Vr, Entries.det] at he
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

end IntegrableSystems.Simplex.TGL2BirSurface
