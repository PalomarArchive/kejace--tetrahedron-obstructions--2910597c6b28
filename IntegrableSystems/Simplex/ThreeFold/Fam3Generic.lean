module

public import IntegrableSystems.Simplex.ThreeFold.Fam3Family
public import IntegrableSystems.Simplex.TGL2Birational.Generic

/-!
# Family 3 (`a d = d + g c + e c d`, `b` free): generic birationality for all `g, e ≠ 0`

Over every field `K` of characteristic zero and for every `g ≠ 0`, `e ≠ 0`:

* `generically_local_iff`: for generic input `(x, y, z) ∈ K⁹`, all three blocks are invertible
  and the local equation has the unique output `localMap g e (x, y, z)` (whose blocks are
  invertible).
* `generically_inverse_local_iff`: for generic output `(u, v, w) ∈ K⁹`, all three blocks are
  invertible and the local equation has the unique input `invMap g e (u, v, w)` (whose blocks
  are invertible).
* `rationalLocal`: `localMap g e` preserves rational dependence on its domain.

The guard polynomials are nonzero for every `g ≠ 0`, `e ≠ 0` via the exact `b = 0` test points
of `GaugeClass8.BQ`:
* `testPoint g e = ((-1/g, 0, -2e/g), (1/2, 0, -g/e), (0, 0, 1/g))`, where `guard` equals
  `-65536 e¹⁷ / g²⁹`;
* `invTestPoint g e = ((0, 0, e/2), (3e, 0, -g/e), (0, 0, 1/g))`, where `rguard` equals
  `81 e³ g⁵ / 8192`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.Fam3

open MvPolynomial
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic
open IntegrableSystems.Simplex.TGL2Birational (labelOf coordTriple coordState)

variable {σ K : Type*} [Field K]

def RationalEntriesAt (p : σ → K) (M : (σ → K) → Entries K) : Prop :=
  (RationalAt p (fun x ↦ (M x).m11) ∧ RationalAt p (fun x ↦ (M x).m12) ∧
    RationalAt p (fun x ↦ (M x).m13)) ∧
  (RationalAt p (fun x ↦ (M x).m21) ∧ RationalAt p (fun x ↦ (M x).m22) ∧
    RationalAt p (fun x ↦ (M x).m23)) ∧
  (RationalAt p (fun x ↦ (M x).m31) ∧ RationalAt p (fun x ↦ (M x).m32) ∧
    RationalAt p (fun x ↦ (M x).m33))

theorem rationalEntriesAt_reverse (g e : K) {p : σ → K}
    {t1 b1 d1 t2 b2 d2 t3 b3 d3 : (σ → K) → K}
    (ht1 : RationalAt p t1) (hb1 : RationalAt p b1) (hd1 : RationalAt p d1)
    (ht2 : RationalAt p t2) (hb2 : RationalAt p b2) (hd2 : RationalAt p d2)
    (ht3 : RationalAt p t3) (hb3 : RationalAt p b3) (hd3 : RationalAt p d3) :
    RationalEntriesAt p fun x ↦
      reverse g e ((t1 x, b1 x, d1 x), (t2 x, b2 x, d2 x), (t3 x, b3 x, d3 x)) := by
  simp only [RationalEntriesAt, reverse, alpha]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> rational_at

theorem rationalAt_solve {g e : K} (hg : g ≠ 0) {p : σ → K} {M : (σ → K) → Entries K}
    (hM : RationalEntriesAt p M) :
    RationalAt p (fun x ↦ (M x).guard g e) ∧
    ((M p).guard g e ≠ 0 →
      (RationalAt p (fun x ↦ (solve g e (M x)).1.1) ∧
        RationalAt p (fun x ↦ (solve g e (M x)).1.2.1) ∧
        RationalAt p (fun x ↦ (solve g e (M x)).1.2.2)) ∧
      (RationalAt p (fun x ↦ (solve g e (M x)).2.1.1) ∧
        RationalAt p (fun x ↦ (solve g e (M x)).2.1.2.1) ∧
        RationalAt p (fun x ↦ (solve g e (M x)).2.1.2.2)) ∧
      (RationalAt p (fun x ↦ (solve g e (M x)).2.2.1) ∧
        RationalAt p (fun x ↦ (solve g e (M x)).2.2.2.1) ∧
        RationalAt p (fun x ↦ (solve g e (M x)).2.2.2.2))) := by
  obtain ⟨⟨h11, h12, h13⟩, ⟨h21, h22, h23⟩, h31, h32, h33⟩ := hM
  have hN : RationalAt p fun x ↦ (M x).N := by simp only [Entries.N]; rational_at
  have hΔ : RationalAt p fun x ↦ (M x).Δ := by simp only [Entries.Δ]; rational_at
  have hE : RationalAt p fun x ↦ (M x).E := by simp only [Entries.E, Entries.Δ, Entries.N]; rational_at
  have hK : RationalAt p fun x ↦ (M x).Km := by simp only [Entries.Km]; rational_at
  have hT : RationalAt p fun x ↦ (M x).T := by simp only [Entries.T]; rational_at
  have hP : RationalAt p fun x ↦ (M x).P := by simp only [Entries.P]; rational_at
  have hdet : RationalAt p fun x ↦ (M x).det := by simp only [Entries.det]; rational_at
  have hgc : RationalAt p fun _ : σ → K ↦ g := RationalAt.const _ _
  have hec : RationalAt p fun _ : σ → K ↦ e := RationalAt.const _ _
  have h1c : RationalAt p fun _ : σ → K ↦ (1 : K) := RationalAt.const _ _
  have hAu : RationalAt p fun x ↦ (M x).Au e := by simp only [Entries.Au]; exact h11.sub (hec.mul h21)
  have hBv : RationalAt p fun x ↦ (M x).Bv e := by simp only [Entries.Bv]; exact h1c.add (hec.mul h31)
  have hCw : RationalAt p fun x ↦ (M x).Cw g := by simp only [Entries.Cw]; exact h33.add (hgc.mul h32)
  have hH : RationalAt p fun x ↦ (M x).H e := by
    simp only [Entries.H]; exact ((h31.mul hK).mul hΔ).add (((hec.mul h21).mul h32).mul hE)
  have hN1 : RationalAt p fun x ↦ (M x).N1 g e := by
    simp only [Entries.N1]
    exact ((((hAu.mul h31).mul h33).mul hK).mul hΔ).add
      ((h21.mul hE).mul ((((hBv.mul hec).mul h32).mul h33).sub ((hgc.mul h31).mul hCw)))
  have hN2 : RationalAt p fun x ↦ (M x).N2 g e := by
    simp only [Entries.N2]
    exact ((hgc.mul h31).mul hCw).add (((hec.mul h32).mul h33).mul (hAu.sub hBv))
  have hN3 : RationalAt p fun x ↦ (M x).N3 g e := by
    simp only [Entries.N3]
    exact (((h33.mul hK).mul hΔ).mul (hAu.sub hBv)).sub (((hgc.mul h21).mul hE).mul hCw)
  have hguard : RationalAt p fun x ↦ (M x).guard g e := by
    simp only [Entries.guard]
    exact (((((((h33.mul hΔ).mul hE).mul hK).mul hH).mul hN1).mul hN2).mul hN3).mul hdet
  refine ⟨hguard, fun h0 ↦ ?_⟩
  simp only [Entries.guard, mul_ne_zero_iff] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨e33, eΔ⟩, eE⟩, -⟩, eH⟩, eN1⟩, eN2⟩, eN3⟩, -⟩ := h0
  simp only [solve]
  refine ⟨⟨((h21.mul hE).mul hN2).div (hgc.mul hN1) (mul_ne_zero hg eN1),
    (((hgc.mul h33).mul hH).mul hN).div ((hE.mul hΔ).mul hN2)
      (mul_ne_zero (mul_ne_zero eE eΔ) eN2),
    ((hgc.mul h33).mul hH).div (hE.mul hN2) (mul_ne_zero eE eN2)⟩,
    ⟨(h31.mul hN3).div ((hgc.mul h33).mul hH) (mul_ne_zero (mul_ne_zero hg e33) eH),
    ((hgc.mul hP).mul hN1).neg.div (hE.mul hN3) (mul_ne_zero eE eN3),
    ((hgc.mul h33).mul hH).div hN3 eN3⟩,
    h32.div h33 e33,
    ((hΔ.mul hT).mul hN2).div ((hgc.mul h33).mul hH) (mul_ne_zero (mul_ne_zero hg e33) eH),
    hN3.div (hgc.mul hH) (mul_ne_zero hg eH)⟩

variable (σ) in
def rationalLocal {g : K} (e : K) (hg : g ≠ 0) :
    RationalLocal σ K (localMap g e) (Domain g e) where
  Rat p f := RationalAt p (fun x ↦ (f x).1) ∧ RationalAt p (fun x ↦ (f x).2.1) ∧
    RationalAt p (fun x ↦ (f x).2.2)
  map h₁ h₂ h₃ hdom :=
    (rationalAt_solve hg (rationalEntriesAt_reverse g e h₁.1 h₁.2.1 h₁.2.2 h₂.1 h₂.2.1 h₂.2.2
      h₃.1 h₃.2.1 h₃.2.2)).2 hdom
  domain h₁ h₂ h₃ hdom :=
    (rationalAt_solve hg (rationalEntriesAt_reverse g e h₁.1 h₁.2.1 h₁.2.2 h₂.1 h₂.2.1 h₂.2.2
      h₃.1 h₃.2.1 h₃.2.2)).1.nearAt_ne_zero hdom
  separated := by
    intro p f f' hf hf' hne
    by_cases h1 : (f p).1 = (f' p).1
    · by_cases h2 : (f p).2.1 = (f' p).2.1
      · have h3 : (f p).2.2 ≠ (f' p).2.2 := fun h3 ↦ hne (Prod.ext h1 (Prod.ext h2 h3))
        exact (hf.2.2.nearAt_ne hf'.2.2 h3).mono fun x hx he ↦
          hx (congrArg (fun t : Label K ↦ t.2.2) he)
      · exact (hf.2.1.nearAt_ne hf'.2.1 h2).mono fun x hx he ↦
          hx (congrArg (fun t : Label K ↦ t.2.1) he)
    · exact (hf.1.nearAt_ne hf'.1 h1).mono fun x hx he ↦ hx (congrArg Prod.fst he)

theorem ratState_coordState' {g : K} (e : K) (hg : g ≠ 0) (p : Fin 6 × Fin 3 → K) :
    (rationalLocal (Fin 6 × Fin 3) e hg).RatState p coordState :=
  fun k ↦ ⟨RationalAt.coord p (k, 0), RationalAt.coord p (k, 1), RationalAt.coord p (k, 2)⟩

/-! ### The guards as polynomials -/

noncomputable def coordPolys : Triple (Label (MvPolynomial (Fin 3 × Fin 3) K)) :=
  ((X (0, 0), X (0, 1), X (0, 2)), (X (1, 0), X (1, 1), X (1, 2)), (X (2, 0), X (2, 1), X (2, 2)))

noncomputable def guardPoly (g e : K) : MvPolynomial (Fin 3 × Fin 3) K :=
  (reverse (C g) (C e) coordPolys).guard (C g) (C e)

noncomputable def invGuardPoly (g e : K) : MvPolynomial (Fin 3 × Fin 3) K :=
  (forward (C g) (C e) coordPolys).rguard (C g) (C e)

theorem eval_guardPoly (g e : K) (x : Fin 3 × Fin 3 → K) :
    eval x (guardPoly g e) = (reverse g e (coordTriple x)).guard g e := by
  simp [guardPoly, coordPolys, coordTriple, labelOf, reverse, alpha, Entries.guard, Entries.Au,
    Entries.Bv, Entries.Cw, Entries.H, Entries.N1, Entries.N2, Entries.N3, Entries.N, Entries.Δ,
    Entries.E, Entries.Km, Entries.det]

theorem eval_invGuardPoly (g e : K) (x : Fin 3 × Fin 3 → K) :
    eval x (invGuardPoly g e) = (forward g e (coordTriple x)).rguard g e := by
  simp [invGuardPoly, coordPolys, coordTriple, labelOf, forward, alpha, Entries.rguard,
    Entries.rguardAux, Entries.tr, Entries.Du, Entries.Ev, Entries.Fw, Entries.HR, Entries.R1,
    Entries.R2, Entries.R3, Entries.N, Entries.Δ, Entries.E, Entries.Km, Entries.T, Entries.P,
    Entries.det]

/-- Test point `((-1/g, 0, -2e/g), (1/2, 0, -g/e), (0, 0, 1/g))`. -/
def testPoint (g e : K) : Fin 3 × Fin 3 → K :=
  fun i ↦ ![![-1 / g, 0, -2 * e / g], ![1 / 2, 0, -g / e], ![0, 0, 1 / g]] i.1 i.2

/-- Inverse test point `((0, 0, e/2), (3e, 0, -g/e), (0, 0, 1/g))`. -/
def invTestPoint (g e : K) : Fin 3 × Fin 3 → K :=
  fun i ↦ ![![0, 0, e / 2], ![3 * e, 0, -g / e], ![0, 0, 1 / g]] i.1 i.2

variable [CharZero K]

/-- For every `g ≠ 0`, `e ≠ 0`, `guardPoly g e ≠ 0` (value `-65536 e¹⁷ / g²⁹`). -/
theorem guardPoly_ne_zero {g e : K} (hg : g ≠ 0) (he : e ≠ 0) : guardPoly g e ≠ 0 := by
  intro h
  have hv := congrArg (eval (testPoint g e)) h
  rw [eval_guardPoly, map_zero] at hv
  have hval : (reverse g e (coordTriple (testPoint g e))).guard g e =
      -(65536 * e ^ 17) / g ^ 29 := by
    simp only [testPoint, coordTriple, labelOf, reverse, alpha, Entries.guard, Entries.Au,
      Entries.Bv, Entries.Cw, Entries.H, Entries.N1, Entries.N2, Entries.N3, Entries.N, Entries.Δ,
      Entries.E, Entries.Km, Entries.det, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  rw [hval] at hv
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 17 he)))
    (pow_ne_zero 29 hg) hv

/-- For every `g ≠ 0`, `e ≠ 0`, `invGuardPoly g e ≠ 0` (value `81 e³ g⁵ / 8192`). -/
theorem invGuardPoly_ne_zero {g e : K} (hg : g ≠ 0) (he : e ≠ 0) : invGuardPoly g e ≠ 0 := by
  intro h
  have hv := congrArg (eval (invTestPoint g e)) h
  rw [eval_invGuardPoly, map_zero] at hv
  have hval : (forward g e (coordTriple (invTestPoint g e))).rguard g e =
      81 * e ^ 3 * g ^ 5 / 8192 := by
    simp only [invTestPoint, coordTriple, labelOf, forward, alpha, Entries.rguard,
      Entries.rguardAux, Entries.tr, Entries.Du, Entries.Ev, Entries.Fw, Entries.HR, Entries.R1,
      Entries.R2, Entries.R3, Entries.N, Entries.Δ, Entries.E, Entries.Km, Entries.T, Entries.P,
      Entries.det, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  rw [hval] at hv
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 he)) (pow_ne_zero 5 hg))
    (by norm_num) hv

/-- **Generic uniqueness of the output for Family 3 (every `g ≠ 0`, `e ≠ 0`).** -/
theorem generically_local_iff {g e : K} (hg : g ≠ 0) (he : e ≠ 0) :
    Generically fun x : Fin 3 × Fin 3 → K ↦
      ((block g e (coordTriple x).1).det ≠ 0 ∧ (block g e (coordTriple x).2.1).det ≠ 0 ∧
        (block g e (coordTriple x).2.2).det ≠ 0) ∧
      (∀ q' : Triple (Label K),
        LocalEquation (block g e) (coordTriple x) q' ↔ q' = localMap g e (coordTriple x)) ∧
      ((block g e (localMap g e (coordTriple x)).1).det ≠ 0 ∧
        (block g e (localMap g e (coordTriple x)).2.1).det ≠ 0 ∧
        (block g e (localMap g e (coordTriple x)).2.2).det ≠ 0) :=
  ⟨guardPoly g e, guardPoly_ne_zero hg he, fun x hx ↦
    have hd : Domain g e (coordTriple x) := by rw [Domain, ← eval_guardPoly]; exact hx
    ⟨det_ne_zero_of_domain g e _ hd, local_iff hg _ hd, localMap_det_ne_zero hg _ hd⟩⟩

/-- **Generic uniqueness of the input for Family 3 (every `g ≠ 0`, `e ≠ 0`).** -/
theorem generically_inverse_local_iff {g e : K} (hg : g ≠ 0) (he : e ≠ 0) :
    Generically fun x : Fin 3 × Fin 3 → K ↦
      ((block g e (coordTriple x).1).det ≠ 0 ∧ (block g e (coordTriple x).2.1).det ≠ 0 ∧
        (block g e (coordTriple x).2.2).det ≠ 0) ∧
      (∀ q : Triple (Label K),
        LocalEquation (block g e) q (coordTriple x) ↔ q = invMap g e (coordTriple x)) ∧
      ((block g e (invMap g e (coordTriple x)).1).det ≠ 0 ∧
        (block g e (invMap g e (coordTriple x)).2.1).det ≠ 0 ∧
        (block g e (invMap g e (coordTriple x)).2.2).det ≠ 0) :=
  ⟨invGuardPoly g e, invGuardPoly_ne_zero hg he, fun x hx ↦
    have hd : InvDomain g e (coordTriple x) := by rw [InvDomain, ← eval_invGuardPoly]; exact hx
    ⟨det_ne_zero_of_invDomain g e _ hd, inverse_local_iff he _ hd, invMap_det_ne_zero he _ hd⟩⟩

end IntegrableSystems.Simplex.ThreeFold.Fam3
