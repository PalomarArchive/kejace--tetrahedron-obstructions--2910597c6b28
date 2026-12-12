module

public import IntegrableSystems.Simplex.GaugeClass7.TriFamily
public import IntegrableSystems.Simplex.TGL2BirCurveFinal.General

/-!
# The surface family `X_g` as a polynomial family on the affine plane: generic statements

`polyBlock g = [[1 + g t − (1 + g) t d, 0], [t d, d]]` with `t = X 0`, `d = X 1` is the polynomial
family on `𝔸²` whose image is `X_g` (`TriFamily.block_surface`, `block_of_surface`). Over a field of
characteristic zero with `g ≠ 0` and `1 + g ≠ 0`:

* `generically_domain`, `generically_invDomain`: the domains of the explicit local map and of its
  inverse contain nonempty principal open sets (test point `((0,1),(1,2),(0,1))`, where the guards
  are `256 g⁴ (1 + g)²` and `−1024 (1 + g)⁵`);
* `generically_poly_local_iff`, `generically_poly_inverse_local_iff`: for generic input the original
  local equation of `polyBlock g` has exactly one output, `polyMap g`, and for generic output exactly
  one input, `polyInvMap g` (the local map is birational);
* `dominantSteps`: the four step maps of `polyMap g` and of `polyInvMap g` are dominant
  (`TGL2BirCurveFinal.dominantSteps_pair` with the six lower-triangular entries of the two triple
  products).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass7.Tri

open MvPolynomial Matrix
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic (Generically evalBlock tripleOf stateOf mapTriple
  conjMap eq_conjMap_iff pairEquiv pairEquiv_apply)
open IntegrableSystems.Simplex.TGL2BirCurveGeneric (RatOn DominantSteps)

variable {K : Type*} [Field K] (g : K)

/-! ### Coordinates -/

/-- The label with coordinates `x (i, 0), x (i, 1)`. -/
def labelOf {ι : Type*} (x : ι × Fin 2 → K) (i : ι) : Label K := (x (i, 0), x (i, 1))

/-- The triple with coordinates `x`. -/
def coordTriple (x : Fin 3 × Fin 2 → K) : Triple (Label K) :=
  (labelOf x 0, labelOf x 1, labelOf x 2)

omit [Field K] in
theorem mapTriple_tripleOf (x : Fin 3 × Fin 2 → K) :
    mapTriple (pairEquiv K) (tripleOf x) = coordTriple x := rfl

/-- The six coordinate polynomials, arranged as a triple of labels. -/
noncomputable def coordPolys : Triple (Label (MvPolynomial (Fin 3 × Fin 2) K)) :=
  ((X (0, 0), X (0, 1)), (X (1, 0), X (1, 1)), (X (2, 0), X (2, 1)))

/-- The guard of the local map as a polynomial in the six input coordinates. -/
noncomputable def guardPoly : MvPolynomial (Fin 3 × Fin 2) K :=
  (reverse (C g) coordPolys).guard (C g)

/-- The guard of the inverse local map as a polynomial in the six output coordinates. -/
noncomputable def invGuardPoly : MvPolynomial (Fin 3 × Fin 2) K :=
  (forward (C g) coordPolys).rguard (C g)

theorem eval_guardPoly (x : Fin 3 × Fin 2 → K) :
    eval x (guardPoly g) = (reverse g (coordTriple x)).guard g := by
  simp [guardPoly, coordPolys, coordTriple, labelOf, reverse, Entries.guard, Entries.Kd,
    Entries.Z, Entries.A3, Entries.A2, Entries.det]

theorem eval_invGuardPoly (x : Fin 3 × Fin 2 → K) :
    eval x (invGuardPoly g) = (forward g (coordTriple x)).rguard g := by
  simp [invGuardPoly, coordPolys, coordTriple, labelOf, forward, Entries.rguard, Entries.Wn,
    Entries.Wd, Entries.D1n, Entries.A1n, Entries.det]

/-- The test point `((0, 1), (1, 2), (0, 1))`. -/
def testPoint : Fin 3 × Fin 2 → K := fun p ↦ ![![0, 1], ![1, 2], ![0, 1]] p.1 p.2

theorem guard_testPoint :
    (reverse g (coordTriple (testPoint (K := K)))).guard g = 256 * g ^ 4 * (1 + g) ^ 2 := by
  simp [testPoint, coordTriple, labelOf, reverse, Entries.guard, Entries.Kd, Entries.Z,
    Entries.A3, Entries.A2, Entries.det]
  ring

theorem rguard_testPoint :
    (forward g (coordTriple (testPoint (K := K)))).rguard g = -(1024 * (1 + g) ^ 5) := by
  simp [testPoint, coordTriple, labelOf, forward, Entries.rguard, Entries.Wn, Entries.Wd,
    Entries.D1n, Entries.A1n, Entries.det]
  ring

section CharZero

variable [CharZero K]

theorem guardPoly_ne_zero (hg : g ≠ 0) (hg1 : 1 + g ≠ 0) : guardPoly g ≠ 0 := by
  intro h
  have he := congrArg (eval (testPoint (K := K))) h
  rw [eval_guardPoly, map_zero, guard_testPoint] at he
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hg)) (pow_ne_zero _ hg1) he

theorem invGuardPoly_ne_zero (hg1 : 1 + g ≠ 0) : invGuardPoly g ≠ 0 := by
  intro h
  have he := congrArg (eval (testPoint (K := K))) h
  rw [eval_invGuardPoly, map_zero, rguard_testPoint, neg_eq_zero] at he
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hg1) he

/-- The domain of the local map contains a nonempty principal open set. -/
theorem generically_domain (hg : g ≠ 0) (hg1 : 1 + g ≠ 0) :
    Generically fun x : Fin 3 × Fin 2 → K ↦ Domain g (coordTriple x) :=
  ⟨guardPoly g, guardPoly_ne_zero g hg hg1, fun x hx ↦ by
    rw [eval_guardPoly] at hx
    exact hx⟩

/-- The domain of the inverse local map contains a nonempty principal open set. -/
theorem generically_invDomain (hg1 : 1 + g ≠ 0) :
    Generically fun x : Fin 3 × Fin 2 → K ↦ InvDomain g (coordTriple x) :=
  ⟨invGuardPoly g, invGuardPoly_ne_zero g hg1, fun x hx ↦ by
    rw [eval_invGuardPoly] at hx
    exact hx⟩

end CharZero

/-! ### The polynomial family -/

/-- The polynomial family `[[1 + g t − (1 + g) t d, 0], [t d, d]]` in `t = X 0`, `d = X 1`. -/
noncomputable def polyBlock : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K) :=
  !![1 + C g * X 0 - C (1 + g) * X 0 * X 1, 0; X 0 * X 1, X 1]

theorem polyBlock_det_ne_zero : (polyBlock g).det ≠ 0 := by
  intro h
  have he := congrArg (eval (![0, 1] : Fin 2 → K)) h
  simp [polyBlock, Matrix.det_fin_two] at he

/-- The polynomial family evaluates to `block g`. -/
theorem evalBlock_polyBlock (v : Fin 2 → K) :
    evalBlock (polyBlock g) v = block g (pairEquiv K v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evalBlock, polyBlock, block]

/-- The explicit local map on labels `Fin 2 → K`. -/
def polyMap : Triple (Fin 2 → K) → Triple (Fin 2 → K) := conjMap (pairEquiv K) (localMap g)

/-- The explicit inverse local map on labels `Fin 2 → K`. -/
def polyInvMap : Triple (Fin 2 → K) → Triple (Fin 2 → K) := conjMap (pairEquiv K) (invMap g)

theorem localEquation_poly_iff (q q' : Triple (Fin 2 → K)) :
    LocalEquation (evalBlock (polyBlock g)) q q' ↔
      LocalEquation (block g) (mapTriple (pairEquiv K) q) (mapTriple (pairEquiv K) q') := by
  simp only [LocalEquation, evalBlock_polyBlock, mapTriple]

section CharZero

variable [CharZero K]

/-- **Generic unique output.** -/
theorem generically_poly_local_iff (hg : g ≠ 0) (hg1 : 1 + g ≠ 0) :
    Generically fun y : Fin 3 × Fin 2 → K ↦
      ∀ q', LocalEquation (evalBlock (polyBlock g)) (tripleOf y) q' ↔
        q' = polyMap g (tripleOf y) :=
  (generically_domain g hg hg1).mono fun y hy q' ↦ by
    rw [localEquation_poly_iff, polyMap, eq_conjMap_iff]
    exact local_iff g _ hy _

/-- **Generic unique input.** -/
theorem generically_poly_inverse_local_iff (hg1 : 1 + g ≠ 0) :
    Generically fun y : Fin 3 × Fin 2 → K ↦
      ∀ q, LocalEquation (evalBlock (polyBlock g)) q (tripleOf y) ↔
        q = polyInvMap g (tripleOf y) :=
  (generically_invDomain g hg1).mono fun y hy q ↦ by
    rw [localEquation_poly_iff, polyInvMap, eq_conjMap_iff]
    exact inverse_local_iff g _ hy _

end CharZero

/-! ### Dominance of the step maps -/

/-- The six entries as a triple of labels. -/
def enc (M : Entries K) : Triple (Fin 2 → K) := (![M.m11, M.m21], ![M.m22, M.m31], ![M.m32, M.m33])

/-- A triple of labels read as six entries. -/
def dec (y : Triple (Fin 2 → K)) : Entries K :=
  ⟨y.1 0, y.1 1, y.2.1 0, y.2.1 1, y.2.2 0, y.2.2 1⟩

omit [Field K] in
theorem enc_dec (y : Triple (Fin 2 → K)) : enc (dec y) = y := by
  obtain ⟨a, b, c⟩ := y
  simp only [enc, dec, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> rfl

/-- The entries of the forward product, as a triple map. -/
def fwdL (q' : Triple (Fin 2 → K)) : Triple (Fin 2 → K) :=
  enc (forward g (mapTriple (pairEquiv K) q'))

/-- The entries of the reverse product, as a triple map. -/
def revG (q : Triple (Fin 2 → K)) : Triple (Fin 2 → K) :=
  enc (reverse g (mapTriple (pairEquiv K) q))

/-- A right inverse of `fwdL` on the guard. -/
def psiInv (y : Triple (Fin 2 → K)) : Triple (Fin 2 → K) :=
  mapTriple (pairEquiv K).symm (solve g (dec y))

theorem fwdL_psiInv (y : Triple (Fin 2 → K)) (h : (dec y).guard g ≠ 0) :
    fwdL g (psiInv g y) = y := by
  have e : mapTriple (pairEquiv K) (mapTriple (pairEquiv K).symm (solve g (dec y))) =
      solve g (dec y) := by
    simp only [mapTriple, Equiv.apply_symm_apply]
  rw [fwdL, psiInv, e, forward_solve g h, enc_dec]

theorem fwdL_eq_revG {q q' : Triple (Fin 2 → K)}
    (h : LocalEquation (evalBlock (polyBlock g)) q q') : fwdL g q' = revG g q := by
  rw [localEquation_poly_iff, localEquation_iff] at h
  rw [fwdL, revG, h]

/-- The guard of `solve`, as a polynomial in the six entries. -/
noncomputable def entryGuardPoly : MvPolynomial (Fin 3 × Fin 2) K :=
  Entries.guard (C g) ⟨X (0, 0), X (0, 1), X (1, 0), X (1, 1), X (2, 0), X (2, 1)⟩

theorem eval_entryGuardPoly (y : Fin 3 × Fin 2 → K) :
    eval y (entryGuardPoly g) = (dec (tripleOf y)).guard g := by
  simp [entryGuardPoly, dec, tripleOf, Entries.guard, Entries.Kd, Entries.Z, Entries.A3,
    Entries.A2, Entries.det]

/-- The entries of `forward` at the test point. -/
def entryPoint : Fin 3 × Fin 2 → K := fun p ↦ ![![-(1 + g), 0], ![1, 2], ![0, 2]] p.1 p.2

theorem entryGuard_entryPoint :
    (dec (tripleOf (entryPoint g))).guard g = 256 * g ^ 4 * (1 + g) ^ 2 := by
  simp [entryPoint, dec, tripleOf, Entries.guard, Entries.Kd, Entries.Z, Entries.A3, Entries.A2,
    Entries.det]
  ring

/-- Close `RatOn 1 (fun x ↦ e x)` for a polynomial expression `e` in the coordinates. -/
local macro "rat_on" : tactic =>
  `(tactic| repeat (first
    | exact RatOn.const _
    | exact RatOn.coord _
    | apply RatOn.add
    | apply RatOn.sub
    | apply RatOn.mul
    | apply RatOn.neg))

theorem ratOn_fwdL (i j k : Fin 6) (p : Fin 6 × Fin 2) :
    RatOn (1 : MvPolynomial (Fin 6 × Fin 2) K) fun x ↦ TGL2BirCurveGeneric.stepC (fwdL g) i j k x p := by
  refine TGL2BirCurveFinal.ratOn_stepC _ i j k (fun l ↦ ?_) (fun l ↦ ?_) (fun l ↦ ?_) p <;>
    fin_cases l <;>
    simp only [fwdL, enc, forward, mapTriple, readTriple, stateOf, pairEquiv_apply,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    rat_on

theorem ratOn_revG (i j k : Fin 6) (p : Fin 6 × Fin 2) :
    RatOn (1 : MvPolynomial (Fin 6 × Fin 2) K) fun x ↦ TGL2BirCurveGeneric.stepC (revG g) i j k x p := by
  refine TGL2BirCurveFinal.ratOn_stepC _ i j k (fun l ↦ ?_) (fun l ↦ ?_) (fun l ↦ ?_) p <;>
    fin_cases l <;>
    simp only [revG, enc, reverse, mapTriple, readTriple, stateOf, pairEquiv_apply,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    rat_on

section CharZero

variable [CharZero K]

theorem generically_psiInv (hg : g ≠ 0) (hg1 : 1 + g ≠ 0) :
    Generically fun y : Fin 3 × Fin 2 → K ↦ fwdL g (psiInv g (tripleOf y)) = tripleOf y := by
  have hne : entryGuardPoly g ≠ 0 := by
    intro h
    have he := congrArg (eval (entryPoint g)) h
    rw [eval_entryGuardPoly, map_zero, entryGuard_entryPoint] at he
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hg)) (pow_ne_zero _ hg1) he
  exact ⟨entryGuardPoly g, hne, fun y hy ↦
    fwdL_psiInv g _ (by rwa [eval_entryGuardPoly] at hy)⟩

/-- **Dominant steps.** The four step maps of the local map and of the inverse local map are
dominant. -/
theorem dominantSteps (hg : g ≠ 0) (hg1 : 1 + g ≠ 0) :
    DominantSteps (polyMap g) ∧ DominantSteps (polyInvMap g) :=
  TGL2BirCurveFinal.dominantSteps_pair (evalBlock (polyBlock g)) (Λ := fwdL g) (Γ := revG g)
    (Ψ := psiInv g) (fun _ _ h ↦ fwdL_eq_revG g h) (fun i j k p ↦ ratOn_fwdL g i j k p)
    (fun i j k p ↦ ratOn_revG g i j k p) (generically_psiInv g hg hg1)
    ((generically_poly_local_iff g hg hg1).mono fun _ hy ↦ (hy _).mpr rfl)
    ((generically_poly_inverse_local_iff g hg1).mono fun _ hy ↦ (hy _).mpr rfl)

end CharZero

end IntegrableSystems.Simplex.GaugeClass7.Tri
