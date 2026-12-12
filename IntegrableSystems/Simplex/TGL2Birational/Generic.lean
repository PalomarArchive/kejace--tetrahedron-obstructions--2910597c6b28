module

public import IntegrableSystems.Simplex.TGL2Algebraic.Generic
public import IntegrableSystems.Simplex.TGL2Birational.Family

/-!
# The family `[[b + c, b], [c, d]]`: generic uniqueness in both directions

Over a field of characteristic zero, with `Generically` as in `TGL2Algebraic/Generic.lean`:

* `generically_local_iff`: for generic input `(x, y, z) ∈ K⁹`, all three blocks are invertible
  and the original local equation has exactly one solution among all candidate outputs,
  namely `localMap (x, y, z)`, whose blocks are again invertible.
* `generically_inverse_local_iff`: for generic output `(u, v, w) ∈ K⁹`, all three blocks are
  invertible and the original local equation has exactly one solution among all candidate
  inputs, namely `invMap (u, v, w)`, whose blocks are again invertible.
* `rationalLocal`: the local map preserves rational dependence of labels on its domain.
  `Witness.lean` uses it to pass from one rational witness to a generic tetrahedron
  discrepancy.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2Birational

open MvPolynomial
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic

variable {σ K : Type*} [Field K]

/-- All nine entries depend rationally on `x` near `p`. -/
def RationalEntriesAt (p : σ → K) (M : (σ → K) → Entries K) : Prop :=
  (RationalAt p (fun x ↦ (M x).m11) ∧ RationalAt p (fun x ↦ (M x).m12) ∧
    RationalAt p (fun x ↦ (M x).m13)) ∧
  (RationalAt p (fun x ↦ (M x).m21) ∧ RationalAt p (fun x ↦ (M x).m22) ∧
    RationalAt p (fun x ↦ (M x).m23)) ∧
  (RationalAt p (fun x ↦ (M x).m31) ∧ RationalAt p (fun x ↦ (M x).m32) ∧
    RationalAt p (fun x ↦ (M x).m33))

/-- The entries of the reversed product are polynomial in the nine input coordinates. -/
theorem rationalEntriesAt_reverse {p : σ → K}
    {b1 c1 d1 b2 c2 d2 b3 c3 d3 : (σ → K) → K}
    (hb1 : RationalAt p b1) (hc1 : RationalAt p c1) (hd1 : RationalAt p d1)
    (hb2 : RationalAt p b2) (hc2 : RationalAt p c2) (hd2 : RationalAt p d2)
    (hb3 : RationalAt p b3) (hc3 : RationalAt p c3) (hd3 : RationalAt p d3) :
    RationalEntriesAt p fun x ↦
      reverse ((b1 x, c1 x, d1 x), (b2 x, c2 x, d2 x), (b3 x, c3 x, d3 x)) := by
  simp only [RationalEntriesAt, reverse]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> rational_at

/-- The guard and the nine outputs of `solve` depend rationally on `x` near `p` when the nine
entries do and the guard does not vanish at `p`. -/
theorem rationalAt_solve {p : σ → K} {M : (σ → K) → Entries K}
    (hM : RationalEntriesAt p M) :
    RationalAt p (fun x ↦ (M x).guard) ∧
    ((M p).guard ≠ 0 →
      (RationalAt p (fun x ↦ (solve (M x)).1.1) ∧
        RationalAt p (fun x ↦ (solve (M x)).1.2.1) ∧
        RationalAt p (fun x ↦ (solve (M x)).1.2.2)) ∧
      (RationalAt p (fun x ↦ (solve (M x)).2.1.1) ∧
        RationalAt p (fun x ↦ (solve (M x)).2.1.2.1) ∧
        RationalAt p (fun x ↦ (solve (M x)).2.1.2.2)) ∧
      (RationalAt p (fun x ↦ (solve (M x)).2.2.1) ∧
        RationalAt p (fun x ↦ (solve (M x)).2.2.2.1) ∧
        RationalAt p (fun x ↦ (solve (M x)).2.2.2.2))) := by
  obtain ⟨⟨h11, h12, h13⟩, ⟨h21, h22, h23⟩, h31, h32, h33⟩ := hM
  have hN : RationalAt p fun x ↦ (M x).N := by
    simp only [Entries.N]
    rational_at
  have hΔ : RationalAt p fun x ↦ (M x).Δ := by
    simp only [Entries.Δ]
    rational_at
  have hE : RationalAt p fun x ↦ (M x).E := by
    simp only [Entries.E, Entries.Δ, Entries.N]
    rational_at
  have hG : RationalAt p fun x ↦ (M x).G := by
    simp only [Entries.G]
    rational_at
  have hP : RationalAt p fun x ↦ (M x).P := by
    simp only [Entries.P]
    rational_at
  have hS : RationalAt p fun x ↦ (M x).S := by
    simp only [Entries.S]
    rational_at
  have hT : RationalAt p fun x ↦ (M x).T := by
    simp only [Entries.T]
    rational_at
  have hQ : RationalAt p fun x ↦ (M x).Q := by
    simp only [Entries.Q, Entries.N, Entries.G, Entries.S, Entries.P]
    rational_at
  have hdet : RationalAt p fun x ↦ (M x).det := by
    simp only [Entries.det]
    rational_at
  have hguard : RationalAt p fun x ↦ (M x).guard := by
    simp only [Entries.guard]
    exact (((((h32.mul hS).mul hN).mul hG).mul hQ).mul hE).mul hdet
  refine ⟨hguard, fun h0 ↦ ?_⟩
  simp only [Entries.guard, mul_ne_zero_iff] at h0
  obtain ⟨⟨⟨⟨⟨⟨e32, eS⟩, eN⟩, eG⟩, eQ⟩, eE⟩, -⟩ := h0
  simp only [solve]
  exact ⟨⟨((hS.mul hN).mul hG).div hQ eQ, ((h21.mul hN).mul hG).div hQ eQ,
      ((hS.mul hΔ).mul hG).div hQ eQ⟩,
    ⟨((h32.mul hS).mul hP).neg.div (hN.mul hG) (mul_ne_zero eN eG), h31,
      ((h32.mul hS).mul hE).div hQ eQ⟩,
    (hT.mul hQ).div ((hS.mul hG).mul hE) (mul_ne_zero (mul_ne_zero eS eG) eE),
    hQ.div (hS.mul hE) (mul_ne_zero eS eE),
    (h33.mul hQ).div ((h32.mul hS).mul hE) (mul_ne_zero (mul_ne_zero e32 eS) eE)⟩

variable (σ K) in
/-- Rational dependence of a label `(b, c, d)`: all three coordinates are rational. The local
map preserves it on its domain. -/
def rationalLocal : RationalLocal σ K (localMap (K := K)) Domain where
  Rat p f := RationalAt p (fun x ↦ (f x).1) ∧ RationalAt p (fun x ↦ (f x).2.1) ∧
    RationalAt p (fun x ↦ (f x).2.2)
  map h₁ h₂ h₃ hdom :=
    (rationalAt_solve (rationalEntriesAt_reverse h₁.1 h₁.2.1 h₁.2.2 h₂.1 h₂.2.1 h₂.2.2
      h₃.1 h₃.2.1 h₃.2.2)).2 hdom
  domain h₁ h₂ h₃ hdom :=
    (rationalAt_solve (rationalEntriesAt_reverse h₁.1 h₁.2.1 h₁.2.2 h₂.1 h₂.2.1 h₂.2.2
      h₃.1 h₃.2.1 h₃.2.2)).1.nearAt_ne_zero hdom
  separated := by
    intro p f g hf hg hne
    by_cases h1 : (f p).1 = (g p).1
    · by_cases h2 : (f p).2.1 = (g p).2.1
      · have h3 : (f p).2.2 ≠ (g p).2.2 := fun h3 ↦ hne (Prod.ext h1 (Prod.ext h2 h3))
        exact (hf.2.2.nearAt_ne hg.2.2 h3).mono fun x hx he ↦
          hx (congrArg (fun t : Label K ↦ t.2.2) he)
      · exact (hf.2.1.nearAt_ne hg.2.1 h2).mono fun x hx he ↦
          hx (congrArg (fun t : Label K ↦ t.2.1) he)
    · exact (hf.1.nearAt_ne hg.1 h1).mono fun x hx he ↦ hx (congrArg Prod.fst he)

/-- The label with coordinates `x (i, 0), x (i, 1), x (i, 2)`. -/
def labelOf {ι : Type*} (x : ι × Fin 3 → K) (i : ι) : Label K := (x (i, 0), x (i, 1), x (i, 2))

/-- The triple with coordinates `x`. -/
def coordTriple (x : Fin 3 × Fin 3 → K) : Triple (Label K) :=
  (labelOf x 0, labelOf x 1, labelOf x 2)

/-- The state with coordinates `x`. -/
def coordState (x : Fin 6 × Fin 3 → K) : State (Label K) := labelOf x

theorem ratState_coordState (p : Fin 6 × Fin 3 → K) :
    (rationalLocal (Fin 6 × Fin 3) K).RatState p coordState :=
  fun k ↦ ⟨RationalAt.coord p (k, 0), RationalAt.coord p (k, 1), RationalAt.coord p (k, 2)⟩

/-- The nine coordinate polynomials, arranged as a triple of labels. -/
noncomputable def coordPolys : Triple (Label (MvPolynomial (Fin 3 × Fin 3) K)) :=
  ((X (0, 0), X (0, 1), X (0, 2)), (X (1, 0), X (1, 1), X (1, 2)), (X (2, 0), X (2, 1), X (2, 2)))

/-- The guard of the local map as a polynomial in the nine input coordinates. -/
noncomputable def guardPoly : MvPolynomial (Fin 3 × Fin 3) K := (reverse coordPolys).guard

/-- The guard of the inverse local map as a polynomial in the nine output coordinates. -/
noncomputable def invGuardPoly : MvPolynomial (Fin 3 × Fin 3) K := (forward coordPolys).tr.guard

theorem eval_guardPoly (x : Fin 3 × Fin 3 → K) :
    eval x guardPoly = (reverse (coordTriple x)).guard := by
  simp [guardPoly, coordPolys, coordTriple, labelOf, reverse, Entries.guard, Entries.Q,
    Entries.N, Entries.G, Entries.S, Entries.P, Entries.E, Entries.Δ, Entries.det]

theorem eval_invGuardPoly (x : Fin 3 × Fin 3 → K) :
    eval x invGuardPoly = (forward (coordTriple x)).tr.guard := by
  simp [invGuardPoly, coordPolys, coordTriple, labelOf, forward, Entries.tr, Entries.guard,
    Entries.Q, Entries.N, Entries.G, Entries.S, Entries.P, Entries.E, Entries.Δ, Entries.det]

/-- A test point: the labels `(-1, 1, -2), (-1, -1, 1), (-2, 1, 1)`. -/
def testPoint : Fin 3 × Fin 3 → K := fun i ↦
  (![![-1, 1, -2], ![-1, -1, 1], ![-2, 1, 1]] : Fin 3 → Fin 3 → K) i.1 i.2

/-- In characteristic zero the guard is a nonzero polynomial: its value at `testPoint` is
`-9`. -/
theorem guardPoly_ne_zero [CharZero K] : (guardPoly : MvPolynomial (Fin 3 × Fin 3) K) ≠ 0 := by
  intro h
  have he := congrArg (eval (testPoint (K := K))) h
  rw [eval_guardPoly, map_zero] at he
  simp only [testPoint, coordTriple, labelOf, reverse, Entries.guard, Entries.Q, Entries.N,
    Entries.G, Entries.S, Entries.P, Entries.E, Entries.Δ, Entries.det] at he
  norm_num at he

/-- In characteristic zero the inverse guard is a nonzero polynomial: its value at
`testPoint` is `9`. -/
theorem invGuardPoly_ne_zero [CharZero K] :
    (invGuardPoly : MvPolynomial (Fin 3 × Fin 3) K) ≠ 0 := by
  intro h
  have he := congrArg (eval (testPoint (K := K))) h
  rw [eval_invGuardPoly, map_zero] at he
  simp only [testPoint, coordTriple, labelOf, forward, Entries.tr, Entries.guard, Entries.Q,
    Entries.N, Entries.G, Entries.S, Entries.P, Entries.E, Entries.Δ, Entries.det] at he
  norm_num at he

/-- **Generic uniqueness of the output.** Over a field of characteristic zero and for generic
input, the three input blocks are invertible, the original local equation holds exactly for
the output `localMap` among all candidate outputs, and the three output blocks are
invertible. -/
theorem generically_local_iff [CharZero K] :
    Generically fun x : Fin 3 × Fin 3 → K ↦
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
    Generically fun x : Fin 3 × Fin 3 → K ↦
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

end IntegrableSystems.Simplex.TGL2Birational
