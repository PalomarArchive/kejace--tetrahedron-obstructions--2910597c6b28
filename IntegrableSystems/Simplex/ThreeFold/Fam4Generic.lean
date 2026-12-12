module

public import IntegrableSystems.Simplex.ThreeFold.Fam4Family
public import IntegrableSystems.Simplex.TGL2Birational.Generic

/-!
# Family 4 (`a d + β b c + γ b d + δ c d = 0`): generic birationality for all `γ, δ ≠ 0`

Over every field `K` of characteristic zero and for every `β : K` and `γ, δ ≠ 0`:

* `generically_local_iff`: for generic input `(x, y, z) ∈ K⁹`, all three blocks are invertible
  and the local equation has the unique output `localMap β γ δ (x, y, z)` (whose blocks are
  invertible).
* `generically_inverse_local_iff`: for generic output `(u, v, w) ∈ K⁹`, all three blocks are
  invertible and the local equation has the unique input `invMap β γ δ (u, v, w)` (whose blocks
  are invertible).
* `rationalLocal`: `localMap β γ δ` preserves rational dependence on its domain.

Nonvanishing of the guard polynomial for all `β` and `γ, δ ≠ 0` is proved using two sparse test
points `((1/γ, 0, 1), (1/γ, 0, 1), (0, ±1/δ, 1))`, where `guard` takes the values
`-(δ + 1) / (δ³ γ²)` and `(δ - 1) / (δ³ γ²)`, which cannot both vanish.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.ThreeFold.Fam4

open MvPolynomial
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic
open IntegrableSystems.Simplex.TGL2Birational (labelOf coordTriple coordState)

variable {σ K : Type*} [Field K]

/-- All nine entries depend rationally on `x` near `p`. -/
def RationalEntriesAt (p : σ → K) (M : (σ → K) → Entries K) : Prop :=
  (RationalAt p (fun x ↦ (M x).m11) ∧ RationalAt p (fun x ↦ (M x).m12) ∧
    RationalAt p (fun x ↦ (M x).m13)) ∧
  (RationalAt p (fun x ↦ (M x).m21) ∧ RationalAt p (fun x ↦ (M x).m22) ∧
    RationalAt p (fun x ↦ (M x).m23)) ∧
  (RationalAt p (fun x ↦ (M x).m31) ∧ RationalAt p (fun x ↦ (M x).m32) ∧
    RationalAt p (fun x ↦ (M x).m33))

theorem rationalEntriesAt_reverse (β γ δ : K) {p : σ → K}
    {p1 c1 d1 p2 c2 d2 p3 c3 d3 : (σ → K) → K}
    (hp1 : RationalAt p p1) (hc1 : RationalAt p c1) (hd1 : RationalAt p d1)
    (hp2 : RationalAt p p2) (hc2 : RationalAt p c2) (hd2 : RationalAt p d2)
    (hp3 : RationalAt p p3) (hc3 : RationalAt p c3) (hd3 : RationalAt p d3) :
    RationalEntriesAt p fun x ↦
      reverse β γ δ ((p1 x, c1 x, d1 x), (p2 x, c2 x, d2 x), (p3 x, c3 x, d3 x)) := by
  simp only [RationalEntriesAt, reverse, alpha]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> rational_at

theorem rationalAt_solve {β γ δ : K} (hγ : γ ≠ 0) (hδ : δ ≠ 0) {p : σ → K}
    {M : (σ → K) → Entries K} (hM : RationalEntriesAt p M) :
    RationalAt p (fun x ↦ (M x).guard β γ δ) ∧
    ((M p).guard β γ δ ≠ 0 →
      (RationalAt p (fun x ↦ (solve β γ δ (M x)).1.1) ∧
        RationalAt p (fun x ↦ (solve β γ δ (M x)).1.2.1) ∧
        RationalAt p (fun x ↦ (solve β γ δ (M x)).1.2.2)) ∧
      (RationalAt p (fun x ↦ (solve β γ δ (M x)).2.1.1) ∧
        RationalAt p (fun x ↦ (solve β γ δ (M x)).2.1.2.1) ∧
        RationalAt p (fun x ↦ (solve β γ δ (M x)).2.1.2.2)) ∧
      (RationalAt p (fun x ↦ (solve β γ δ (M x)).2.2.1) ∧
        RationalAt p (fun x ↦ (solve β γ δ (M x)).2.2.2.1) ∧
        RationalAt p (fun x ↦ (solve β γ δ (M x)).2.2.2.2))) := by
  obtain ⟨⟨h11, h12, h13⟩, ⟨h21, h22, h23⟩, h31, h32, h33⟩ := hM
  have hN : RationalAt p fun x ↦ (M x).N := by simp only [Entries.N]; rational_at
  have hΔ : RationalAt p fun x ↦ (M x).Δ := by simp only [Entries.Δ]; rational_at
  have hE : RationalAt p fun x ↦ (M x).E := by simp only [Entries.E, Entries.Δ, Entries.N]; rational_at
  have hK : RationalAt p fun x ↦ (M x).Km := by simp only [Entries.Km]; rational_at
  have hT : RationalAt p fun x ↦ (M x).T := by simp only [Entries.T]; rational_at
  have hP : RationalAt p fun x ↦ (M x).P := by simp only [Entries.P]; rational_at
  have hdet : RationalAt p fun x ↦ (M x).det := by simp only [Entries.det]; rational_at
  have hβc : RationalAt p fun _ : σ → K ↦ β := RationalAt.const _ _
  have hγc : RationalAt p fun _ : σ → K ↦ γ := RationalAt.const _ _
  have hδc : RationalAt p fun _ : σ → K ↦ δ := RationalAt.const _ _
  have hSu : RationalAt p fun x ↦ (M x).Su β δ := by
    simp only [Entries.Su]; exact ((h11.mul hΔ).add ((hβc.mul h21).mul hN)).add ((hδc.mul h21).mul hΔ)
  have hSw : RationalAt p fun x ↦ (M x).Sw β γ := by
    simp only [Entries.Sw]; exact ((h33.mul hK).add ((hβc.mul h32).mul hT)).add ((hγc.mul h33).mul hT)
  have hSv : RationalAt p fun x ↦ (M x).Sv β := by
    simp only [Entries.Sv]; exact hE.sub ((hβc.mul h31).mul hP)
  have hQ4 : RationalAt p fun x ↦ (M x).Q4 β γ δ := by
    simp only [Entries.Q4]
    exact (((h32.mul h33).mul hP).mul hSu).sub (((h31.mul hN).mul hΔ).mul hSw)
  have hguard : RationalAt p fun x ↦ (M x).guard β γ δ := by
    simp only [Entries.guard]
    exact (((((((((h32.mul h33).mul hN).mul hΔ).mul hE).mul hK).mul hSu).mul hSw).mul hSv).mul hQ4).mul hdet
  refine ⟨hguard, fun h0 ↦ ?_⟩
  simp only [Entries.guard, mul_ne_zero_iff] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e32, e33⟩, eN⟩, eΔ⟩, eE⟩, -⟩, eSu⟩, eSw⟩, eSv⟩, eQ4⟩, -⟩ := h0
  simp only [solve]
  refine ⟨⟨hN.div hΔ eΔ,
    ((((h21.mul hN).mul hΔ).mul hSv).mul hSw).div ((hE.mul hδc).mul hQ4)
      (mul_ne_zero (mul_ne_zero eE hδ) eQ4),
    (((hΔ.mul hSv).mul hSu).mul hSw).neg.div (((hE.mul hγc).mul hδc).mul hQ4)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero eE hγ) hδ) eQ4)⟩,
    ⟨((hδc.mul hP).mul hQ4).neg.div (((hN.mul hΔ).mul hSv).mul hSw)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero eN eΔ) eSv) eSw),
    h31,
    (((h32.mul h33).mul hSv).mul hSu).div (hγc.mul hQ4) (mul_ne_zero hγ eQ4)⟩,
    ((hδc.mul h32).mul hT).neg.div hSw eSw,
    (hγc.mul hQ4).div ((h33.mul hSv).mul hSu) (mul_ne_zero (mul_ne_zero e33 eSv) eSu),
    (hγc.mul hQ4).div ((h32.mul hSv).mul hSu) (mul_ne_zero (mul_ne_zero e32 eSv) eSu)⟩

variable (σ) in
def rationalLocal (β : K) {γ δ : K} (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    RationalLocal σ K (localMap β γ δ) (Domain β γ δ) where
  Rat p f := RationalAt p (fun x ↦ (f x).1) ∧ RationalAt p (fun x ↦ (f x).2.1) ∧
    RationalAt p (fun x ↦ (f x).2.2)
  map h₁ h₂ h₃ hdom :=
    (rationalAt_solve hγ hδ (rationalEntriesAt_reverse β γ δ h₁.1 h₁.2.1 h₁.2.2 h₂.1 h₂.2.1 h₂.2.2
      h₃.1 h₃.2.1 h₃.2.2)).2 hdom
  domain h₁ h₂ h₃ hdom :=
    (rationalAt_solve hγ hδ (rationalEntriesAt_reverse β γ δ h₁.1 h₁.2.1 h₁.2.2 h₂.1 h₂.2.1 h₂.2.2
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

theorem ratState_coordState' (β : K) {γ δ : K} (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (p : Fin 6 × Fin 3 → K) :
    (rationalLocal (Fin 6 × Fin 3) β hγ hδ).RatState p coordState :=
  fun k ↦ ⟨RationalAt.coord p (k, 0), RationalAt.coord p (k, 1), RationalAt.coord p (k, 2)⟩

/-! ### The guards as polynomials -/

noncomputable def coordPolys : Triple (Label (MvPolynomial (Fin 3 × Fin 3) K)) :=
  ((X (0, 0), X (0, 1), X (0, 2)), (X (1, 0), X (1, 1), X (1, 2)), (X (2, 0), X (2, 1), X (2, 2)))

noncomputable def guardPoly (β γ δ : K) : MvPolynomial (Fin 3 × Fin 3) K :=
  (reverse (C β) (C γ) (C δ) coordPolys).guard (C β) (C γ) (C δ)

noncomputable def invGuardPoly (β γ δ : K) : MvPolynomial (Fin 3 × Fin 3) K :=
  (forward (C β) (C γ) (C δ) coordPolys).tr.guard (C β) (C δ) (C γ)

theorem eval_guardPoly (β γ δ : K) (x : Fin 3 × Fin 3 → K) :
    eval x (guardPoly β γ δ) = (reverse β γ δ (coordTriple x)).guard β γ δ := by
  simp [guardPoly, coordPolys, coordTriple, labelOf, reverse, alpha, Entries.guard, Entries.Su,
    Entries.Sw, Entries.Sv, Entries.Q4, Entries.N, Entries.Δ, Entries.E, Entries.Km, Entries.T,
    Entries.P, Entries.det]

theorem eval_invGuardPoly (β γ δ : K) (x : Fin 3 × Fin 3 → K) :
    eval x (invGuardPoly β γ δ) = (forward β γ δ (coordTriple x)).tr.guard β δ γ := by
  simp [invGuardPoly, coordPolys, coordTriple, labelOf, forward, alpha, Entries.tr, Entries.guard,
    Entries.Su, Entries.Sw, Entries.Sv, Entries.Q4, Entries.N, Entries.Δ, Entries.E, Entries.Km,
    Entries.T, Entries.P, Entries.det]

/-- Sparse test point `((1/γ, 0, 1), (1/γ, 0, 1), (0, s/δ, 1))`. -/
def testPoint (γ δ s : K) : Fin 3 × Fin 3 → K :=
  fun i ↦ ![![1 / γ, 0, 1], ![1 / γ, 0, 1], ![0, s / δ, 1]] i.1 i.2

/-- Swapped sparse test point `((0, 1/δ, 1), (0, 1/δ, 1), (s/γ, 0, 1))` for `invGuardPoly`. -/
def invTestPoint (γ δ s : K) : Fin 3 × Fin 3 → K :=
  fun i ↦ ![![0, 1 / δ, 1], ![0, 1 / δ, 1], ![s / γ, 0, 1]] i.1 i.2

variable [CharZero K]

theorem guardPoly_ne_zero (β : K) {γ δ : K} (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    guardPoly β γ δ ≠ 0 := by
  intro h
  have hv1 := congrArg (eval (testPoint γ δ 1)) h
  have hv2 := congrArg (eval (testPoint γ δ (-1))) h
  rw [eval_guardPoly, map_zero] at hv1 hv2
  have h1 : (reverse β γ δ (coordTriple (testPoint γ δ 1))).guard β γ δ =
      -(δ + 1) / (δ ^ 3 * γ ^ 2) := by
    simp only [testPoint, coordTriple, labelOf, reverse, alpha, Entries.guard, Entries.Su,
      Entries.Sw, Entries.Sv, Entries.Q4, Entries.N, Entries.Δ, Entries.E, Entries.Km, Entries.T,
      Entries.P, Entries.det, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  have h2 : (reverse β γ δ (coordTriple (testPoint γ δ (-1)))).guard β γ δ =
      (δ - 1) / (δ ^ 3 * γ ^ 2) := by
    simp only [testPoint, coordTriple, labelOf, reverse, alpha, Entries.guard, Entries.Su,
      Entries.Sw, Entries.Sv, Entries.Q4, Entries.N, Entries.Δ, Entries.E, Entries.Km, Entries.T,
      Entries.P, Entries.det, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  rw [h1] at hv1
  rw [h2] at hv2
  have hden : δ ^ 3 * γ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 3 hδ) (pow_ne_zero 2 hγ)
  have hd1 : δ + 1 = 0 := neg_eq_zero.mp ((div_eq_zero_iff.mp hv1).resolve_right hden)
  have hd2 : δ - 1 = 0 := (div_eq_zero_iff.mp hv2).resolve_right hden
  have h20 : (2 : K) = 0 := by linear_combination hd1 - hd2
  exact two_ne_zero h20

theorem invGuardPoly_ne_zero (β : K) {γ δ : K} (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    invGuardPoly β γ δ ≠ 0 := by
  intro h
  have hv1 := congrArg (eval (invTestPoint γ δ 1)) h
  have hv2 := congrArg (eval (invTestPoint γ δ (-1))) h
  rw [eval_invGuardPoly, map_zero] at hv1 hv2
  have h1 : (forward β γ δ (coordTriple (invTestPoint γ δ 1))).tr.guard β δ γ =
      -(γ + 1) / (γ ^ 3 * δ ^ 2) := by
    simp only [invTestPoint, coordTriple, labelOf, forward, alpha, Entries.tr, Entries.guard,
      Entries.Su, Entries.Sw, Entries.Sv, Entries.Q4, Entries.N, Entries.Δ, Entries.E, Entries.Km,
      Entries.T, Entries.P, Entries.det, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  have h2 : (forward β γ δ (coordTriple (invTestPoint γ δ (-1)))).tr.guard β δ γ =
      (γ - 1) / (γ ^ 3 * δ ^ 2) := by
    simp only [invTestPoint, coordTriple, labelOf, forward, alpha, Entries.tr, Entries.guard,
      Entries.Su, Entries.Sw, Entries.Sv, Entries.Q4, Entries.N, Entries.Δ, Entries.E, Entries.Km,
      Entries.T, Entries.P, Entries.det, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  rw [h1] at hv1
  rw [h2] at hv2
  have hden : γ ^ 3 * δ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 3 hγ) (pow_ne_zero 2 hδ)
  have hg1 : γ + 1 = 0 := neg_eq_zero.mp ((div_eq_zero_iff.mp hv1).resolve_right hden)
  have hg2 : γ - 1 = 0 := (div_eq_zero_iff.mp hv2).resolve_right hden
  have h20 : (2 : K) = 0 := by linear_combination hg1 - hg2
  exact two_ne_zero h20

/-- **Generic uniqueness of the output for Family 4 (every `β`, `γ ≠ 0`, `δ ≠ 0`).** -/
theorem generically_local_iff (β : K) {γ δ : K} (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    Generically fun x : Fin 3 × Fin 3 → K ↦
      ((block β γ δ (coordTriple x).1).det ≠ 0 ∧ (block β γ δ (coordTriple x).2.1).det ≠ 0 ∧
        (block β γ δ (coordTriple x).2.2).det ≠ 0) ∧
      (∀ q' : Triple (Label K),
        LocalEquation (block β γ δ) (coordTriple x) q' ↔ q' = localMap β γ δ (coordTriple x)) ∧
      ((block β γ δ (localMap β γ δ (coordTriple x)).1).det ≠ 0 ∧
        (block β γ δ (localMap β γ δ (coordTriple x)).2.1).det ≠ 0 ∧
        (block β γ δ (localMap β γ δ (coordTriple x)).2.2).det ≠ 0) :=
  ⟨guardPoly β γ δ, guardPoly_ne_zero β hγ hδ, fun x hx ↦
    have hd : Domain β γ δ (coordTriple x) := by rw [Domain, ← eval_guardPoly]; exact hx
    ⟨det_ne_zero_of_domain β γ δ _ hd, local_iff hγ hδ _ hd, localMap_det_ne_zero hγ hδ _ hd⟩⟩

/-- **Generic uniqueness of the input for Family 4 (every `β`, `γ ≠ 0`, `δ ≠ 0`).** -/
theorem generically_inverse_local_iff (β : K) {γ δ : K} (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    Generically fun x : Fin 3 × Fin 3 → K ↦
      ((block β γ δ (coordTriple x).1).det ≠ 0 ∧ (block β γ δ (coordTriple x).2.1).det ≠ 0 ∧
        (block β γ δ (coordTriple x).2.2).det ≠ 0) ∧
      (∀ q : Triple (Label K),
        LocalEquation (block β γ δ) q (coordTriple x) ↔ q = invMap β γ δ (coordTriple x)) ∧
      ((block β γ δ (invMap β γ δ (coordTriple x)).1).det ≠ 0 ∧
        (block β γ δ (invMap β γ δ (coordTriple x)).2.1).det ≠ 0 ∧
        (block β γ δ (invMap β γ δ (coordTriple x)).2.2).det ≠ 0) :=
  ⟨invGuardPoly β γ δ, invGuardPoly_ne_zero β hγ hδ, fun x hx ↦
    have hd : InvDomain β γ δ (coordTriple x) := by rw [InvDomain, ← eval_invGuardPoly]; exact hx
    ⟨det_ne_zero_of_invDomain β γ δ _ hd, inverse_local_iff hγ hδ _ hd,
      invMap_det_ne_zero hγ hδ _ hd⟩⟩

end IntegrableSystems.Simplex.ThreeFold.Fam4
