module

public import IntegrableSystems.Simplex.GaugeClass3.CurveCore

/-!
# S-RIGID on curves: birational curve families are one-sidedly rigid

Over an algebraically closed field of characteristic zero, let `A` be a polynomial `2 × 2`
family on the affine line satisfying the hypotheses of `TGL2Birational.BirationalClaim K 1`
(`det A ≠ 0`, a generically unique output `R`, a generically unique input `R'`), and suppose `A`
is not diagonal. Then `A` is right rigid at every label with invertible block, or left rigid at
every such label (`birational_curve_rigid`); in particular `A` is generically right or left rigid
(`birational_curve_genericallyRigid`).

Proof, on the curve level (`curve_rigid`, entries `a, b, c, d ∈ K[X]`):

* `deg b, deg c ≤ 1` (`TGL2BirCurveClass.natDegree_*_le_one_of_generic`).
* `c` a coordinate: `core_lower` gives `deg a, deg d ≤ 1` and a nonvanishing Wronskian among
  `(a, c)`, `(b, d)`, `(a, b)`, `(c, d)`; `rigid_of_wr` gives rigidity.
* `c` constant, `b` a coordinate: the same for the transposed family `[[a, c], [b, d]]`, whose
  outputs are the inputs of `A` (generic input existence).
* `b = b₀`, `c = c₀` constant, not both zero: entries `(2,0)` and `(0,2)` force
  `a(x) d(z) = 1 - c₀` (resp. `1 - b₀`) generically; with `a, d ≠ 0` the family would be constant
  (`const_of_prod`, `false_of_const_curve`), so `A` is a Hirota family `[[0, 1], [1, d]]` or
  `[[a, 1], [1, 0]]` with `d` (resp. `a`) of degree one, whose Wronskian `wr c d` (resp. `wr a c`)
  is nonzero.

The diagonal case `b = c = 0` is excluded by hypothesis: a diagonal family is rigid on neither
side, so S-RIGID on curves also needs that no diagonal curve family is birational
(`Diagonal.lean`, separate).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass3

open Polynomial
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.GaugeClass (dg)
open IntegrableSystems.Simplex.TGL2Algebraic (Generically evalBlock tripleOf mapTriple)
open IntegrableSystems.Simplex.TGL2BirCurveGeneric.Classification (curveBlock)
open IntegrableSystems.Simplex.TGL2BirCurveClass (UniqueAt entry31 entry13 toPoly lbl unlbl
  lbl_zero toPoly_injective evalBlock_lbl localEquation_lbl mapTriple_lbl_unlbl tripleOf_comp_fst
  transpose_curveBlock not_generically_unique_of_zero_diag natDegree_lowerLeft_le_one_of_generic
  natDegree_upperRight_le_one_of_generic)

variable {K : Type*} [Field K]

/-! ### Constant families -/

section Const

variable [Infinite K]

/-- If `a(x) d(z)` is generically constant and `a, d ≠ 0`, then `a` and `d` are constant. -/
theorem const_of_prod {a d : K[X]} (ha : a ≠ 0) (hd : d ≠ 0) {κ : K}
    (h : Generically fun q : Fin 3 → K ↦ a.eval (q 0) * d.eval (q 2) = κ) :
    a.natDegree = 0 ∧ d.natDegree = 0 := by
  set F : MvPolynomial (Fin 3) K :=
    aeval (MvPolynomial.X 0) a * aeval (MvPolynomial.X 2) d - MvPolynomial.C κ
  have hF : F = 0 := TGL2BirCurveFinal.eq_zero_of_generically (h.mono fun q hq ↦ by
    simp [F, eval_aeval, hq])
  have hall (x z : K) : a.eval x * d.eval z = κ := by
    have e := congrArg (MvPolynomial.eval ![x, 0, z]) hF
    simp only [F, map_sub, map_mul, eval_aeval, MvPolynomial.eval_X, MvPolynomial.eval_C,
      map_zero, sub_eq_zero] at e
    simpa using e
  obtain ⟨z₀, hz₀⟩ := exists_eval_ne_zero hd
  obtain ⟨x₀, hx₀⟩ := exists_eval_ne_zero ha
  have ha' : a = C (a.eval x₀) := eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun x _ ↦ by
    show a.eval x = (C (a.eval x₀)).eval x
    rw [eval_C]
    exact mul_right_cancel₀ hz₀ ((hall x z₀).trans (hall x₀ z₀).symm))
  have hd' : d = C (d.eval z₀) := eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun z _ ↦ by
    show d.eval z = (C (d.eval z₀)).eval z
    rw [eval_C]
    exact mul_left_cancel₀ hx₀ ((hall x₀ z).trans (hall x₀ z₀).symm))
  exact ⟨by rw [ha', natDegree_C], by rw [hd', natDegree_C]⟩

/-- A constant curve family has no generically unique output. -/
theorem false_of_const_curve {a b c d : K[X]} (ha : a.natDegree = 0) (hb : b.natDegree = 0)
    (hc : c.natDegree = 0) (hd : d.natDegree = 0) {R : Triple K → Triple K}
    (hU : Generically fun q : Fin 3 → K ↦ UniqueAt (curveBlock a b c d) R (q 0, q 1, q 2)) :
    False := by
  have hconst (s t : K) : curveBlock a b c d s = curveBlock a b c d t := by
    rw [eq_C_of_natDegree_eq_zero ha, eq_C_of_natDegree_eq_zero hb, eq_C_of_natDegree_eq_zero hc,
      eq_C_of_natDegree_eq_zero hd]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [curveBlock]
  obtain ⟨q, hq⟩ := hU.exists_point
  set r := R (q 0, q 1, q 2)
  have h0 : LocalEquation (curveBlock a b c d) (q 0, q 1, q 2) r := (hq r).mpr rfl
  have h1 : LocalEquation (curveBlock a b c d) (q 0, q 1, q 2) (r.1 + 1, r.2.1, r.2.2) := by
    unfold LocalEquation at h0 ⊢
    rwa [hconst (r.1 + 1) r.1]
  have := congrArg Prod.fst ((hq _).mp h1)
  simp [r] at this

end Const

/-! ### The curve-level theorem -/

section Curve

variable [IsAlgClosed K] [CharZero K]

private theorem coeff_one_ne_zero {p : K[X]} (hp : p.natDegree = 1) : p.coeff 1 ≠ 0 := by
  have h0 : p ≠ 0 := by rintro rfl; simp at hp
  have := leadingCoeff_ne_zero.mpr h0
  rwa [leadingCoeff, hp] at this

/-- **S-RIGID for curve families (curve level).** -/
theorem curve_rigid (a b c d : K[X]) (hdet : a * d - b * c ≠ 0) (R R' : Triple K → Triple K)
    (hU : Generically fun q : Fin 3 → K ↦ UniqueAt (curveBlock a b c d) R (q 0, q 1, q 2))
    (hU' : Generically fun q : Fin 3 → K ↦ ∀ q₀,
      LocalEquation (curveBlock a b c d) q₀ (q 0, q 1, q 2) ↔ q₀ = R' (q 0, q 1, q 2))
    (hdiag : ¬ (b = 0 ∧ c = 0)) :
    (∀ t, (curveBlock a b c d t).det ≠ 0 → RightRigidAt (curveBlock a b c d) t) ∨
      (∀ t, (curveBlock a b c d t).det ≠ 0 → LeftRigidAt (curveBlock a b c d) t) := by
  have hc1 := natDegree_lowerLeft_le_one_of_generic a b c d hdet R hU
  have hb1 := natDegree_upperRight_le_one_of_generic a b c d hdet R' hU'
  have hE : Generically fun q : Fin 3 → K ↦
      LocalEquation (curveBlock a b c d) (q 0, q 1, q 2) (R (q 0, q 1, q 2)) :=
    hU.mono fun q hq ↦ (hq _).mpr rfl
  have hET : Generically fun q : Fin 3 → K ↦
      LocalEquation (curveBlock a c b d) (q 0, q 1, q 2) (R' (q 0, q 1, q 2)) :=
    hU'.mono fun q hq ↦ by
      rw [← transpose_curveBlock, TGL2BirCurve.localEquation_transpose]
      exact (hq _).mpr rfl
  have hz : ¬ (a = 0 ∧ d = 0) := by
    rintro ⟨rfl, rfl⟩
    have hb : b ≠ 0 := by rintro rfl; simp at hdet
    have hc : c ≠ 0 := by rintro rfl; simp at hdet
    exact not_generically_unique_of_zero_diag b c hb hc R hU
  by_cases hcc : c.natDegree = 1
  · obtain ⟨ha1, hd1, hW⟩ := core_lower (eq_X_add_C_of_natDegree_le_one hc1)
      (coeff_one_ne_zero hcc) hb1 hdet hz hE
    exact rigid_of_wr ha1 hb1 hc1 hd1 hW
  by_cases hbb : b.natDegree = 1
  · obtain ⟨ha1, hd1, hW⟩ := core_lower (eq_X_add_C_of_natDegree_le_one hb1)
      (coeff_one_ne_zero hbb) hc1 (by rwa [mul_comm c b]) hz hET
    exact rigid_of_wr ha1 hb1 hc1 hd1 fun h ↦ hW (allWr0_transpose h)
  -- both off-diagonal entries constant
  have hc0 : c.natDegree = 0 := by omega
  have hb0 : b.natDegree = 0 := by omega
  set c₀ := c.coeff 0
  set b₀ := b.coeff 0
  have hcC : c = C c₀ := eq_C_of_natDegree_eq_zero hc0
  have hbC : b = C b₀ := eq_C_of_natDegree_eq_zero hb0
  -- entry `(2,0)` at a generic input
  have hPc : c₀ ≠ 0 → Generically fun q : Fin 3 → K ↦ a.eval (q 0) * d.eval (q 2) = 1 - c₀ :=
    fun h ↦ hE.mono fun q hq ↦ by
      have e := entry31 a b c d hq
      rw [hcC] at e
      simp only [eval_C] at e
      have e' : c₀ * (a.eval (q 0) * d.eval (q 2) - (1 - c₀)) = 0 := by linear_combination -e
      exact sub_eq_zero.mp ((mul_eq_zero.mp e').resolve_left h)
  -- entry `(0,2)` at a generic output
  have hPb : b₀ ≠ 0 → Generically fun q : Fin 3 → K ↦ a.eval (q 0) * d.eval (q 2) = 1 - b₀ :=
    fun h ↦ hU'.mono fun q hq ↦ by
      have e := entry13 a b c d ((hq _).mpr rfl)
      rw [hbC] at e
      simp only [eval_C] at e
      have e' : b₀ * (a.eval (q 0) * d.eval (q 2) - (1 - b₀)) = 0 := by linear_combination -e
      exact sub_eq_zero.mp ((mul_eq_zero.mp e').resolve_left h)
  have hzero : (a = 0 ∨ d = 0) → b₀ ≠ 0 ∧ c₀ ≠ 0 := by
    intro h
    have hm : a * d - b * c = -(C b₀ * C c₀) := by
      rw [hbC, hcC]
      rcases h with h | h <;> rw [h] <;> ring
    refine ⟨fun h0 ↦ hdet ?_, fun h0 ↦ hdet ?_⟩ <;> rw [hm, h0] <;> simp
  have one_of : ∀ {r : K}, (Generically fun q : Fin 3 → K ↦
      a.eval (q 0) * d.eval (q 2) = 1 - r) → (a = 0 ∨ d = 0) → r = 1 := by
    intro r h hz'
    obtain ⟨q, hq⟩ := h.exists_point
    rcases hz' with hz' | hz' <;> rw [hz', eval_zero] at hq <;>
      simp only [zero_mul, mul_zero] at hq <;> linear_combination hq
  have nonconst : ∀ {p : K[X]}, p ≠ 0 → (a = 0 ∨ d = 0) → p.natDegree ≤ 1 →
      (a.natDegree = 0 → d.natDegree = 0 → False) → True := fun _ _ _ _ ↦ trivial
  clear nonconst
  by_cases hc00 : c₀ = 0
  · have hb00 : b₀ ≠ 0 := fun h ↦ hdiag ⟨by rw [hbC, h, C_0], by rw [hcC, hc00, C_0]⟩
    have ha : a ≠ 0 := fun h ↦ (hzero (Or.inl h)).2 hc00
    have hd : d ≠ 0 := fun h ↦ (hzero (Or.inr h)).2 hc00
    obtain ⟨ha0, hd0⟩ := const_of_prod ha hd (hPb hb00)
    exact (false_of_const_curve ha0 hb0 hc0 hd0 hU).elim
  have hP := hPc hc00
  by_cases ha : a = 0
  · have hd : d ≠ 0 := fun h ↦ hz ⟨ha, h⟩
    have hc1' : c₀ = 1 := one_of hP (Or.inl ha)
    have hb1' : b₀ = 1 := one_of (hPb (hzero (Or.inl ha)).1) (Or.inl ha)
    have hb' : b = 1 := by rw [hbC, hb1', C_1]
    have hc' : c = 1 := by rw [hcC, hc1', C_1]
    have hd1 : d.natDegree ≤ 1 := by
      subst ha
      rw [hb', hc'] at hU
      exact TGL2BirCurveFinal.natDegree_le_one_hirota_lower d hd R hU
    by_cases hd0 : d.natDegree = 0
    · exact (false_of_const_curve (by rw [ha, natDegree_zero]) hb0 hc0 hd0 hU).elim
    refine rigid_of_wr (by rw [ha, natDegree_zero]; omega) hb1 hc1 hd1 fun ⟨_, _, _, hcd⟩ ↦ ?_
    have hd₁ := coeff_one_ne_zero (by omega : d.natDegree = 1)
    rw [hc'] at hcd
    simp [wr, coeff_one] at hcd
    exact hd₁ hcd
  by_cases hd : d = 0
  · have hc1' : c₀ = 1 := one_of hP (Or.inr hd)
    have hb1' : b₀ = 1 := one_of (hPb (hzero (Or.inr hd)).1) (Or.inr hd)
    have hb' : b = 1 := by rw [hbC, hb1', C_1]
    have hc' : c = 1 := by rw [hcC, hc1', C_1]
    have ha1 : a.natDegree ≤ 1 := by
      subst hd
      rw [hb', hc'] at hU
      exact TGL2BirCurveFinal.natDegree_le_one_hirota_upper a ha R hU
    by_cases ha0 : a.natDegree = 0
    · exact (false_of_const_curve ha0 hb0 hc0 (by rw [hd, natDegree_zero]) hU).elim
    refine rigid_of_wr ha1 hb1 hc1 (by rw [hd, natDegree_zero]; omega) fun ⟨hac, _, _, _⟩ ↦ ?_
    have ha₁ := coeff_one_ne_zero (by omega : a.natDegree = 1)
    rw [hc'] at hac
    simp [wr, coeff_one] at hac
    exact ha₁ hac
  obtain ⟨ha0, hd0⟩ := const_of_prod ha hd hP
  exact (false_of_const_curve ha0 hb0 hc0 hd0 hU).elim

end Curve

/-! ### The polynomial form -/

section Poly

variable [IsAlgClosed K] [CharZero K]

theorem rightRigidAt_evalBlock {A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K)}
    {p : Fin 1 → K}
    (h : RightRigidAt (curveBlock (toPoly (A 0 0)) (toPoly (A 0 1)) (toPoly (A 1 0))
      (toPoly (A 1 1))) (p 0)) : RightRigidAt (evalBlock A) p := by
  intro y α β hy
  refine h (y 0) α β ?_
  rw [← evalBlock_lbl, ← evalBlock_lbl, lbl_zero, lbl_zero]
  exact hy

theorem leftRigidAt_evalBlock {A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K)}
    {p : Fin 1 → K}
    (h : LeftRigidAt (curveBlock (toPoly (A 0 0)) (toPoly (A 0 1)) (toPoly (A 1 0))
      (toPoly (A 1 1))) (p 0)) : LeftRigidAt (evalBlock A) p := by
  intro y α β hy
  refine h (y 0) α β ?_
  rw [← evalBlock_lbl, ← evalBlock_lbl, lbl_zero, lbl_zero]
  exact hy

/-- **S-RIGID on curves.** Over an algebraically closed field of characteristic zero, a
non-diagonal polynomial curve family satisfying the hypotheses of
`TGL2Birational.BirationalClaim K 1` is right rigid at every label with invertible block, or left
rigid at every such label. -/
theorem birational_curve_rigid (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K))
    (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K)) (hA : A.det ≠ 0)
    (hloc : Generically fun x : Fin 3 × Fin 1 → K ↦
      ∀ q' : Triple (Fin 1 → K),
        LocalEquation (evalBlock A) (tripleOf x) q' ↔ q' = R (tripleOf x))
    (hinv : Generically fun x : Fin 3 × Fin 1 → K ↦
      ∀ q : Triple (Fin 1 → K),
        LocalEquation (evalBlock A) q (tripleOf x) ↔ q = R' (tripleOf x))
    (hdiag : ¬ (A 0 1 = 0 ∧ A 1 0 = 0)) :
    (∀ p, (evalBlock A p).det ≠ 0 → RightRigidAt (evalBlock A) p) ∨
      (∀ p, (evalBlock A p).det ≠ 0 → LeftRigidAt (evalBlock A) p) := by
  set a := toPoly (A 0 0)
  set b := toPoly (A 0 1)
  set c := toPoly (A 1 0)
  set d := toPoly (A 1 1)
  have hdet : a * d - b * c ≠ 0 := by
    intro h0
    apply hA
    apply toPoly_injective
    rw [Matrix.det_fin_two]
    simp only [toPoly, map_sub, map_mul, map_zero]
    exact h0
  have hf : Function.Injective (Prod.fst : Fin 3 × Fin 1 → Fin 3) := by
    intro p p' h
    exact Prod.ext h (Subsingleton.elim _ _)
  have hU : Generically fun q : Fin 3 → K ↦ UniqueAt (curveBlock a b c d)
      (fun q ↦ unlbl (R (mapTriple lbl q))) (q 0, q 1, q 2) :=
    (TGL2BirCurveGeneric.generically_comp_injective _ hf hloc).mono fun x hx q' ↦ by
      rw [tripleOf_comp_fst] at hx
      show _ ↔ q' = unlbl (R (mapTriple lbl (x 0, x 1, x 2)))
      rw [← localEquation_lbl, hx]
      constructor
      · intro e
        rw [← e]
        rfl
      · intro e
        rw [e, mapTriple_lbl_unlbl]
  have hU' : Generically fun q : Fin 3 → K ↦ ∀ q₀,
      LocalEquation (curveBlock a b c d) q₀ (q 0, q 1, q 2) ↔
        q₀ = unlbl (R' (mapTriple lbl (q 0, q 1, q 2))) :=
    (TGL2BirCurveGeneric.generically_comp_injective _ hf hinv).mono fun x hx q₀ ↦ by
      rw [tripleOf_comp_fst] at hx
      rw [← localEquation_lbl, hx]
      constructor
      · intro e
        rw [← e]
        rfl
      · intro e
        rw [e, mapTriple_lbl_unlbl]
  have hdiag' : ¬ (b = 0 ∧ c = 0) := by
    rintro ⟨hb, hc⟩
    refine hdiag ⟨toPoly_injective ?_, toPoly_injective ?_⟩
    · exact (hb : toPoly (A 0 1) = 0).trans (by simp [toPoly])
    · exact (hc : toPoly (A 1 0) = 0).trans (by simp [toPoly])
  have hdetp (p : Fin 1 → K) (hp : (evalBlock A p).det ≠ 0) :
      (curveBlock a b c d (p 0)).det ≠ 0 := by
    rwa [← evalBlock_lbl, lbl_zero]
  rcases curve_rigid a b c d hdet _ (fun q ↦ unlbl (R' (mapTriple lbl q))) hU hU' hdiag' with
    h | h
  · exact Or.inl fun p hp ↦ rightRigidAt_evalBlock (h _ (hdetp p hp))
  · exact Or.inr fun p hp ↦ leftRigidAt_evalBlock (h _ (hdetp p hp))

/-- **S-RIGID on curves, generic form.** -/
theorem birational_curve_genericallyRigid (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K))
    (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K)) (hA : A.det ≠ 0)
    (hloc : Generically fun x : Fin 3 × Fin 1 → K ↦
      ∀ q' : Triple (Fin 1 → K),
        LocalEquation (evalBlock A) (tripleOf x) q' ↔ q' = R (tripleOf x))
    (hinv : Generically fun x : Fin 3 × Fin 1 → K ↦
      ∀ q : Triple (Fin 1 → K),
        LocalEquation (evalBlock A) q (tripleOf x) ↔ q = R' (tripleOf x))
    (hdiag : ¬ (A 0 1 = 0 ∧ A 1 0 = 0)) :
    GenericallyRightRigid A ∨ GenericallyLeftRigid A := by
  rcases birational_curve_rigid A R R' hA hloc hinv hdiag with h | h
  · exact Or.inl ((generically_det_ne_zero hA).mono h)
  · exact Or.inr ((generically_det_ne_zero hA).mono h)

end Poly

end IntegrableSystems.Simplex.GaugeClass3
