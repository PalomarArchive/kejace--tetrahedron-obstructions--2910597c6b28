module

public import IntegrableSystems.Simplex.GaugeClass8.DMTFamily
public import IntegrableSystems.Simplex.TGL2BirSurface.Generic
public import IntegrableSystems.Simplex.TGL2Algebraic.Claim

/-!
# The family `dmT`: generic uniqueness in both directions and rational dependence

Over a field of characteristic zero and for `g ≠ 0`:

* `generically_local_iff`: for generic input `(x, y, z) ∈ K⁶` the three blocks are invertible
  and the local equation has exactly one solution among all candidate outputs, `localMap g`.
* `generically_inverse_local_iff`: the same for inputs of a generic output, `invMap g`.
* `rationalLocal`: the local map preserves rational dependence of labels on its domain; used
  in `DMTWitness.lean` to pass from one witness to a generic tetrahedron discrepancy.

The guards are nonzero polynomials for every `g ≠ 0`. No single test point with labels that are
Laurent polynomials in `g` makes a whole guard a nonzero monomial in `g`: when all other factors
are monomials, the factor `W` (for the inverse guard, `V`) is a sum of two monomials of different
degrees. A product of polynomials over a field is nonzero when each factor is, so two test points
are used for each guard (found by `scripts/cas/gauge_class8/testpt_dmt.py` and `testpt_dmt2.py`):

* guard without `W` at `((g, 2/g), (g, 2/g), (2g, 3/g))`: value `2²¹ · 3⁴ · 5 · g⁷`;
* `W` at `((1, 2/g), (-1, -1/g), (-1, 2/g))`: value `16 / g⁵`;
* inverse guard without `V` at `((2, 2/g), (3, 3/g), (1, 2/g))`: value
  `-2²⁰ · 3⁸ · 385 / g¹⁴`;
* `V` at `((1/2, 3/g), (1, 3/g), (3, 2/g))`: value `2916 / g⁵`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass8.DMT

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
    {w1 m1 w2 m2 w3 m3 : (σ → K) → K}
    (hw1 : RationalAt p w1) (hm1 : RationalAt p m1) (hw2 : RationalAt p w2)
    (hm2 : RationalAt p m2) (hw3 : RationalAt p w3) (hm3 : RationalAt p m3) :
    RationalEntriesAt p fun x ↦ reverse g ((w1 x, m1 x), (w2 x, m2 x), (w3 x, m3 x)) := by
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
  have hT : RationalAt p fun x ↦ (M x).T := by
    simp only [Entries.T, Entries.S]
    rational_at
  have hW : RationalAt p fun x ↦ (M x).W g := by
    simp only [Entries.W, Entries.P, Entries.S, Entries.T]
    rational_at
  have hguard : RationalAt p fun x ↦ (M x).guard g := by
    simp only [Entries.guard]
    exact (((((h11.mul h21).mul hP).mul hS).mul hT).mul hW).mul ((h13.mul h22).mul h31)
  have hgc : RationalAt p fun _ : σ → K ↦ g := RationalAt.const _ _
  refine ⟨hguard, fun h0 ↦ ?_⟩
  simp only [Entries.guard, mul_ne_zero_iff] at h0
  obtain ⟨⟨⟨⟨⟨⟨e11, e21⟩, eP⟩, eS⟩, eT⟩, eW⟩, ⟨e13, e22⟩, e31⟩ := h0
  simp only [solve]
  exact ⟨⟨((hgc.mul (h21.pow 2)).mul hW).div ((((hP.mul h11).mul h22).mul h31).mul hT)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero eP e11) e22) e31) eT),
      h11.div h21 e21⟩,
    ⟨hW.div ((hP.mul hS).mul h13) (mul_ne_zero (mul_ne_zero eP eS) e13),
      ((h11.mul h22).mul hT).div (hgc.mul hW) (mul_ne_zero hg eW)⟩,
    ((((h13.pow 2).mul h22).mul h31).mul hP).div hW eW,
    hT.div ((hgc.mul h13).mul h21) (mul_ne_zero (mul_ne_zero hg e13) e21)⟩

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
  simp [guardPoly, coordPolys, coordTriple, labelOf, reverse, Entries.guard, Entries.P,
    Entries.S, Entries.T, Entries.W]

theorem eval_invGuardPoly (g : K) (x : Fin 3 × Fin 2 → K) :
    eval x (invGuardPoly g) = (forward g (coordTriple x)).rguard g := by
  simp [invGuardPoly, coordPolys, coordTriple, labelOf, forward, Entries.rguard, Entries.Q,
    Entries.Kq, Entries.L, Entries.V]

theorem eval_guardRest (g : K) (x : Fin 3 × Fin 2 → K) :
    eval x ((reverse (C g) coordPolys).guardRest (C g)) =
      (reverse g (coordTriple x)).guardRest g := by
  simp [coordPolys, coordTriple, labelOf, reverse, Entries.guardRest, Entries.P, Entries.S,
    Entries.T]

theorem eval_W (g : K) (x : Fin 3 × Fin 2 → K) :
    eval x ((reverse (C g) coordPolys).W (C g)) = (reverse g (coordTriple x)).W g := by
  simp [coordPolys, coordTriple, labelOf, reverse, Entries.P, Entries.S, Entries.T, Entries.W]

theorem eval_rguardRest (g : K) (x : Fin 3 × Fin 2 → K) :
    eval x ((forward (C g) coordPolys).rguardRest (C g)) =
      (forward g (coordTriple x)).rguardRest g := by
  simp [coordPolys, coordTriple, labelOf, forward, Entries.rguardRest, Entries.Q, Entries.Kq,
    Entries.L]

theorem eval_V (g : K) (x : Fin 3 × Fin 2 → K) :
    eval x ((forward (C g) coordPolys).V (C g)) = (forward g (coordTriple x)).V g := by
  simp [coordPolys, coordTriple, labelOf, forward, Entries.Q, Entries.Kq, Entries.L, Entries.V]

/-- A polynomial with a nonzero value is nonzero. -/
theorem ne_zero_of_eval_ne_zero {f : MvPolynomial (Fin 3 × Fin 2) K} (x : Fin 3 × Fin 2 → K)
    (h : eval x f ≠ 0) : f ≠ 0 :=
  fun h0 ↦ h (by rw [h0, map_zero])

/-- The test point `((g, 2/g), (g, 2/g), (2g, 3/g))` for the guard without `W`. -/
def testPoint (g : K) : Fin 3 × Fin 2 → K :=
  fun i ↦ ![![g, 2 / g], ![g, 2 / g], ![2 * g, 3 / g]] i.1 i.2

/-- The test point `((1, 2/g), (-1, -1/g), (-1, 2/g))` for the factor `W` of the guard. -/
def testPointW (g : K) : Fin 3 × Fin 2 → K :=
  fun i ↦ ![![1, 2 / g], ![-1, -1 / g], ![-1, 2 / g]] i.1 i.2

/-- The test point `((2, 2/g), (3, 3/g), (1, 2/g))` for the inverse guard without `V`. -/
def invTestPoint (g : K) : Fin 3 × Fin 2 → K :=
  fun i ↦ ![![2, 2 / g], ![3, 3 / g], ![1, 2 / g]] i.1 i.2

/-- The test point `((1/2, 3/g), (1, 3/g), (3, 2/g))` for the factor `V` of the inverse guard. -/
def invTestPointV (g : K) : Fin 3 × Fin 2 → K :=
  fun i ↦ ![![1 / 2, 3 / g], ![1, 3 / g], ![3, 2 / g]] i.1 i.2

variable [CharZero K]

/-- For `g ≠ 0` the guard is a nonzero polynomial: the product of its factors other than `W` has
the value `2²¹ · 3⁴ · 5 · g⁷` at `testPoint g`, and `W` has the value `16 / g⁵` at
`testPointW g`. -/
theorem guardPoly_ne_zero {g : K} (hg : g ≠ 0) : guardPoly g ≠ 0 := by
  rw [guardPoly, Entries.guard_eq]
  refine mul_ne_zero (ne_zero_of_eval_ne_zero (testPoint g) ?_)
    (ne_zero_of_eval_ne_zero (testPointW g) ?_)
  · have hv : (reverse g (coordTriple (testPoint g))).guardRest g =
        2 ^ 21 * 3 ^ 4 * 5 * g ^ 7 := by
      simp only [testPoint, coordTriple, labelOf, reverse, Entries.guardRest, Entries.P,
        Entries.S, Entries.T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      field_simp
      ring
    rw [eval_guardRest, hv]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 7 hg)
  · have hv : (reverse g (coordTriple (testPointW g))).W g = 16 / g ^ 5 := by
      simp only [testPointW, coordTriple, labelOf, reverse, Entries.P, Entries.S, Entries.T,
        Entries.W, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      field_simp
      ring
    rw [eval_W, hv]
    exact div_ne_zero (by norm_num) (pow_ne_zero 5 hg)

/-- For `g ≠ 0` the inverse guard is a nonzero polynomial: the product of its factors other than
`V` has the value `-2²⁰ · 3⁸ · 385 / g¹⁴` at `invTestPoint g`, and `V` has the value
`2916 / g⁵` at `invTestPointV g`. -/
theorem invGuardPoly_ne_zero {g : K} (hg : g ≠ 0) : invGuardPoly g ≠ 0 := by
  rw [invGuardPoly, Entries.rguard_eq]
  refine mul_ne_zero (ne_zero_of_eval_ne_zero (invTestPoint g) ?_)
    (ne_zero_of_eval_ne_zero (invTestPointV g) ?_)
  · have hv : (forward g (coordTriple (invTestPoint g))).rguardRest g =
        -(2 ^ 20 * 3 ^ 8 * 385) / g ^ 14 := by
      simp only [invTestPoint, coordTriple, labelOf, forward, Entries.rguardRest, Entries.Q,
        Entries.Kq, Entries.L, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      field_simp
      ring
    rw [eval_rguardRest, hv]
    exact div_ne_zero (neg_ne_zero.mpr (by norm_num)) (pow_ne_zero 14 hg)
  · have hv : (forward g (coordTriple (invTestPointV g))).V g = 2916 / g ^ 5 := by
      simp only [invTestPointV, coordTriple, labelOf, forward, Entries.Q, Entries.Kq, Entries.L,
        Entries.V, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      field_simp
      ring
    rw [eval_V, hv]
    exact div_ne_zero (by norm_num) (pow_ne_zero 5 hg)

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

end IntegrableSystems.Simplex.GaugeClass8.DMT
