module

public import IntegrableSystems.Simplex.SClassDimTest.OneSidedRigid
public import IntegrableSystems.Simplex.TGL2BirCurveGeneric.Steps

/-!
# The one-sided rigidity criterion in generic form

`SClassDimTest.tetrahedron_of_rightRigid` is pointwise: it assumes the original local iff at every
input, `Omega6` at every left endpoint and rigidity of the family at every label. This file proves
the generic version, in the style of `TGL2Birational.BirationalClaim`.

*Rigidity at a label.* `RightRigidAt A x`: `A y = A x · diag(α, β)` forces `α = β = 1`, for every
`y`. `LeftRigidAt A x` is the same with `diag(α, β) · A x`. The step-by-step argument of
`SClassDimTest.eq_one_of_rightRigid` only uses rigidity at the labels of the *source* tuple
(`eq_one_of_rightRigidAt`, `eq_one_of_leftRigidAt`).

*One state* (`paths_eq_of_rightRigidAt`, `paths_eq_of_leftRigidAt`): if the eight inputs of the two
paths lie in a set `D` of inputs where the local iff holds, the left endpoint lies in `Omega6`, the
right endpoint has invertible blocks and the family is right (or left) rigid at the six labels of
the left endpoint, then the two paths agree at that state. No global hypothesis is used.

*Generic form* (`generically_tetrahedron_of_rightRigid`, `…_leftRigid`): labels in affine
`n`-space, `A : Kⁿ → M₂(K)` arbitrary. If

* the local iff holds for generic input (as in `BirationalClaim`),
* the four step maps of `R` are dominant (`TGL2BirCurveGeneric.DominantSteps`),
* the blocks are generically invertible with generically nonzero diagonal entries,
* the family is right rigid (or left rigid) at a generic label,

then `R` satisfies the tetrahedron equation at a generic state. `…_omega` variants assume
`Omega6` at the left endpoint of a generic state instead of nonzero diagonals.

`generically_tetrahedron_of_rightRigid_poly`: the same for a polynomial family with
`det A ≠ 0`, `A 0 0 ≠ 0`, `A 1 1 ≠ 0`, and `GenericallyRightRigid A`.

The theorems hold over every field. Dominance of the step maps is a hypothesis: for the curve
families of `TGL2BirCurveFinal` it is proved case by case (`TGL2BirCurveGeneric2.LowerLeft`,
`TGL2BirCurveFinal.General.dominantSteps_pair`).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass3

open Matrix MvPolynomial GroupTetrahedronMaps RefactorizationPrinciple TrackT.LaxEmbeddingBridge
open GaugeClass GaugeClass2
open TGL2Algebraic (Generically stateOf tripleOf evalBlock)
open TGL2BirCurveGeneric (DominantSteps generically_pathsDomain generically_comp
  generically_comp_injective slotEmb slotEmb_injective)

variable {K X : Type*} [Field K]

/-! ### Rigidity at one label -/

/-- Right rigidity at the label `x`. -/
def RightRigidAt (A : X → Matrix (Fin 2) (Fin 2) K) (x : X) : Prop :=
  ∀ (y : X) (α β : Kˣ), A y = A x * dg (α : K) (β : K) → α = 1 ∧ β = 1

/-- Left rigidity at the label `x`. -/
def LeftRigidAt (A : X → Matrix (Fin 2) (Fin 2) K) (x : X) : Prop :=
  ∀ (y : X) (α β : Kˣ), A y = dg (α : K) (β : K) * A x → α = 1 ∧ β = 1

variable {A : X → Matrix (Fin 2) (Fin 2) K}

theorem rightRigid_iff_forall : SClassDimTest.RightRigid A ↔ ∀ x, RightRigidAt A x :=
  ⟨fun h x y ↦ h x y, fun h x y ↦ h x y⟩

theorem leftRigid_iff_forall : SClassDimTest.LeftRigid A ↔ ∀ x, LeftRigidAt A x :=
  ⟨fun h x y ↦ h x y, fun h x y ↦ h x y⟩

private theorem gauge_eq_one {p q : Fin 4 → Kˣ} (hp : ∀ r, p r = 1) (hq : ∀ r, q r = 1) :
    ((p, q) : Gauge6 K) = 1 := by
  have h1 : p = 1 := funext hp
  have h2 : q = 1 := funext hq
  rw [h1, h2]
  rfl

/-- A gauge element relating two label tuples is trivial if the family is right rigid at the labels
of the source tuple. -/
theorem eq_one_of_rightRigidAt {s t : State X} (hR : ∀ i, RightRigidAt A (s i)) {g : Gauge6 K}
    (hg : labels A t = act6 g (labels A s)) : g = 1 := by
  obtain ⟨p, q⟩ := g
  have h0 : A (t 0) = A (s 0) * dg (p 0 : K) (p 1 : K) := congrFun hg 0
  obtain ⟨e0, e1⟩ := hR 0 _ _ _ h0
  have h1 : A (t 1) = dg (((p 0)⁻¹ : Kˣ) : K) 1 * A (s 1) * dg (q 0 : K) (p 2 : K) :=
    congrFun hg 1
  rw [e0, inv_one, Units.val_one, dg_one_one, one_mul] at h1
  obtain ⟨f0, e2⟩ := hR 1 _ _ _ h1
  have h2 : A (t 2) = dg (((p 1)⁻¹ : Kˣ) : K) (((p 2)⁻¹ : Kˣ) : K) * A (s 2) *
      dg (q 1 : K) (q 2 : K) := congrFun hg 2
  rw [e1, e2, inv_one, Units.val_one, dg_one_one, one_mul] at h2
  obtain ⟨f1, f2⟩ := hR 2 _ _ _ h2
  have h3 : A (t 3) = dg (((q 0)⁻¹ : Kˣ) : K) 1 * A (s 3) * dg 1 (p 3 : K) := congrFun hg 3
  rw [f0, inv_one, Units.val_one, dg_one_one, one_mul] at h3
  obtain ⟨-, e3⟩ := hR 3 (t 3) 1 (p 3) (by rw [Units.val_one]; exact h3)
  have h4 : A (t 4) = dg (((q 1)⁻¹ : Kˣ) : K) (((p 3)⁻¹ : Kˣ) : K) * A (s 4) *
      dg 1 (q 3 : K) := congrFun hg 4
  rw [f1, e3, inv_one, Units.val_one, dg_one_one, one_mul] at h4
  obtain ⟨-, f3⟩ := hR 4 (t 4) 1 (q 3) (by rw [Units.val_one]; exact h4)
  refine gauge_eq_one (fun r ↦ ?_) (fun r ↦ ?_) <;> fin_cases r
  exacts [e0, e1, e2, e3, f0, f1, f2, f3]

/-- A gauge element relating two label tuples is trivial if the family is left rigid at the labels
of the source tuple. -/
theorem eq_one_of_leftRigidAt {s t : State X} (hL : ∀ i, LeftRigidAt A (s i)) {g : Gauge6 K}
    (hg : labels A t = act6 g (labels A s)) : g = 1 := by
  obtain ⟨p, q⟩ := g
  have h5 : A (t 5) = dg (((q 2)⁻¹ : Kˣ) : K) (((q 3)⁻¹ : Kˣ) : K) * A (s 5) := congrFun hg 5
  obtain ⟨a2, a3⟩ := hL 5 _ _ _ h5
  have f2 : q 2 = 1 := inv_eq_one.mp a2
  have f3 : q 3 = 1 := inv_eq_one.mp a3
  have h4 : A (t 4) = dg (((q 1)⁻¹ : Kˣ) : K) (((p 3)⁻¹ : Kˣ) : K) * A (s 4) *
      dg 1 (q 3 : K) := congrFun hg 4
  rw [f3, Units.val_one, dg_one_one, mul_one] at h4
  obtain ⟨a1, b3⟩ := hL 4 _ _ _ h4
  have f1 : q 1 = 1 := inv_eq_one.mp a1
  have e3 : p 3 = 1 := inv_eq_one.mp b3
  have h3 : A (t 3) = dg (((q 0)⁻¹ : Kˣ) : K) 1 * A (s 3) * dg 1 (p 3 : K) := congrFun hg 3
  rw [e3, Units.val_one, dg_one_one, mul_one] at h3
  obtain ⟨a0, -⟩ := hL 3 (t 3) (q 0)⁻¹ 1 (by rw [Units.val_one]; exact h3)
  have f0 : q 0 = 1 := inv_eq_one.mp a0
  have h2 : A (t 2) = dg (((p 1)⁻¹ : Kˣ) : K) (((p 2)⁻¹ : Kˣ) : K) * A (s 2) *
      dg (q 1 : K) (q 2 : K) := congrFun hg 2
  rw [f1, f2, Units.val_one, dg_one_one, mul_one] at h2
  obtain ⟨b1, b2⟩ := hL 2 _ _ _ h2
  have e1 : p 1 = 1 := inv_eq_one.mp b1
  have e2 : p 2 = 1 := inv_eq_one.mp b2
  have h1 : A (t 1) = dg (((p 0)⁻¹ : Kˣ) : K) 1 * A (s 1) * dg (q 0 : K) (p 2 : K) :=
    congrFun hg 1
  rw [f0, e2, Units.val_one, dg_one_one, mul_one] at h1
  obtain ⟨b0, -⟩ := hL 1 (t 1) (p 0)⁻¹ 1 (by rw [Units.val_one]; exact h1)
  have e0 : p 0 = 1 := inv_eq_one.mp b0
  refine gauge_eq_one (fun r ↦ ?_) (fun r ↦ ?_) <;> fin_cases r
  exacts [e0, e1, e2, e3, f0, f1, f2, f3]

/-! ### One state -/

section State

variable (A) (R : Triple X → Triple X) (D : Triple X → Prop)
  (hD : ∀ q, D q → ∀ q', LocalEquation A q q' ↔ q' = R q)
include hD

/-- Local uniqueness at an input of `D` separates each output coordinate from every label with the
same matrix. -/
theorem output_eq_of_matrix_eq {q : Triple X} (hq : D q) {y : X} :
    (A (R q).1 = A y → (R q).1 = y) ∧ (A (R q).2.1 = A y → (R q).2.1 = y) ∧
      (A (R q).2.2 = A y → (R q).2.2 = y) := by
  have h := hD q hq
  refine ⟨fun he ↦ ?_, fun he ↦ ?_, fun he ↦ ?_⟩
  · have hl : LocalEquation A q (y, (R q).2.1, (R q).2.2) := by
      simpa only [LocalEquation, ← he] using (h (R q)).mpr rfl
    exact (congrArg (fun t : Triple X ↦ t.1) ((h _).mp hl)).symm
  · have hl : LocalEquation A q ((R q).1, y, (R q).2.2) := by
      simpa only [LocalEquation, ← he] using (h (R q)).mpr rfl
    exact (congrArg (fun t : Triple X ↦ t.2.1) ((h _).mp hl)).symm
  · have hl : LocalEquation A q ((R q).1, (R q).2.1, y) := by
      simpa only [LocalEquation, ← he] using (h (R q)).mpr rfl
    exact (congrArg (fun t : Triple X ↦ t.2.2) ((h _).mp hl)).symm

/-- Equal matrix labels at the two endpoints force equal endpoints, when the inputs of the left path
lie in `D`. -/
theorem paths_eq_of_labels_eq (s : State X) (hs : PathsDomain R D s)
    (he : labels A (leftPath R s) = labels A (rightPath R s)) : leftPath R s = rightPath R s := by
  have l1 := output_eq_of_matrix_eq A R D hD (hs 1).1 (y := rightPath R s 0)
  have l2 := output_eq_of_matrix_eq A R D hD (hs 2).1 (y := rightPath R s 1)
  have l2' := output_eq_of_matrix_eq A R D hD (hs 2).1 (y := rightPath R s 3)
  have l3 := output_eq_of_matrix_eq A R D hD (hs 3).1 (y := rightPath R s 2)
  have l3' := output_eq_of_matrix_eq A R D hD (hs 3).1 (y := rightPath R s 4)
  have l3'' := output_eq_of_matrix_eq A R D hD (hs 3).1 (y := rightPath R s 5)
  have e (i : Fin 6) : A (leftPath R s i) = A (rightPath R s i) := congrFun he i
  have p0 : leftPath R s 0 = (R (leftInputs R s 1)).1 := by
    simp [leftPath, leftInputs, step₂₃₄, step₁₃₄, step₁₂₄, onTriple]
  have p1 : leftPath R s 1 = (R (leftInputs R s 2)).1 := by
    simp [leftPath, leftInputs, step₂₃₄, step₁₃₄, onTriple]
  have p3 : leftPath R s 3 = (R (leftInputs R s 2)).2.1 := by
    simp [leftPath, leftInputs, step₂₃₄, step₁₃₄, onTriple]
  have p2 : leftPath R s 2 = (R (leftInputs R s 3)).1 := by
    simp [leftPath, leftInputs, step₂₃₄, onTriple]
  have p4 : leftPath R s 4 = (R (leftInputs R s 3)).2.1 := by
    simp [leftPath, leftInputs, step₂₃₄, onTriple]
  have p5 : leftPath R s 5 = (R (leftInputs R s 3)).2.2 := by
    simp [leftPath, leftInputs, step₂₃₄, onTriple]
  funext i
  fin_cases i
  · show leftPath R s 0 = rightPath R s 0
    rw [p0]; exact l1.1 (by rw [← p0]; exact e 0)
  · show leftPath R s 1 = rightPath R s 1
    rw [p1]; exact l2.1 (by rw [← p1]; exact e 1)
  · show leftPath R s 2 = rightPath R s 2
    rw [p2]; exact l3.1 (by rw [← p2]; exact e 2)
  · show leftPath R s 3 = rightPath R s 3
    rw [p3]; exact l2'.2.1 (by rw [← p3]; exact e 3)
  · show leftPath R s 4 = rightPath R s 4
    rw [p4]; exact l3'.2.1 (by rw [← p4]; exact e 4)
  · show leftPath R s 5 = rightPath R s 5
    rw [p5]; exact l3''.2.2 (by rw [← p5]; exact e 5)

/-- The endpoint gauge element at a state whose eight inputs lie in `D`. -/
theorem exists_endpoint_gauge (s : State X) (hs : PathsDomain R D s)
    (hΩ : Omega6 (labels A (leftPath R s))) (hdet : ∀ i, (A (rightPath R s i)).det ≠ 0) :
    ∃ g : Gauge6 K, labels A (rightPath R s) = act6 g (labels A (leftPath R s)) :=
  (endpoints_gauge A R D (fun q hq ↦ (hD q hq (R q)).mpr rfl) s hs hΩ hdet).exists

/-- Trivial endpoint gauge forces equal endpoints. -/
theorem paths_eq_of_gauge_one (s : State X) (hs : PathsDomain R D s) {g : Gauge6 K}
    (hg : labels A (rightPath R s) = act6 g (labels A (leftPath R s))) (h1 : g = 1) :
    leftPath R s = rightPath R s := by
  subst h1
  rw [act6_one] at hg
  exact paths_eq_of_labels_eq A R D hD s hs hg.symm

/-- **Right rigidity at one state.** -/
theorem paths_eq_of_rightRigidAt (s : State X) (hs : PathsDomain R D s)
    (hΩ : Omega6 (labels A (leftPath R s))) (hdet : ∀ i, (A (rightPath R s i)).det ≠ 0)
    (hrig : ∀ i, RightRigidAt A (leftPath R s i)) : leftPath R s = rightPath R s := by
  obtain ⟨g, hg⟩ := exists_endpoint_gauge A R D hD s hs hΩ hdet
  exact paths_eq_of_gauge_one A R D hD s hs hg (eq_one_of_rightRigidAt hrig hg)

/-- **Left rigidity at one state.** -/
theorem paths_eq_of_leftRigidAt (s : State X) (hs : PathsDomain R D s)
    (hΩ : Omega6 (labels A (leftPath R s))) (hdet : ∀ i, (A (rightPath R s i)).det ≠ 0)
    (hrig : ∀ i, LeftRigidAt A (leftPath R s i)) : leftPath R s = rightPath R s := by
  obtain ⟨g, hg⟩ := exists_endpoint_gauge A R D hD s hs hΩ hdet
  exact paths_eq_of_gauge_one A R D hD s hs hg (eq_one_of_leftRigidAt hrig hg)

end State

/-! ### Generic form -/

section Generic

variable {n : ℕ} {R : Triple (Fin n → K) → Triple (Fin n → K)}

/-- **The endpoint labels of the left path stay generic.** -/
theorem generically_leftPath (hR : DominantSteps R) {Q : (Fin n → K) → Prop}
    (hQ : Generically Q) : Generically fun x ↦ ∀ m, Q (leftPath R (stateOf x) m) := by
  have hΦ := ((hR.s123.comp hR.s124).comp hR.s134).comp hR.s234
  have h (m : Fin 6) : Generically fun x ↦ Q (leftPath R (stateOf x) m) :=
    generically_comp hΦ (generically_comp_injective _ (slotEmb_injective m) hQ)
  refine ((h 0).and ((h 1).and ((h 2).and ((h 3).and ((h 4).and (h 5)))))).mono
    fun x hx m ↦ ?_
  fin_cases m
  exacts [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2]

variable (A : (Fin n → K) → Matrix (Fin 2) (Fin 2) K)

/-- `Omega6` at the left endpoint of a generic state, from generic invertibility and generically
nonzero diagonal entries. -/
theorem generically_omega6_leftPath (hR : DominantSteps R)
    (hdet : Generically fun p ↦ (A p).det ≠ 0)
    (hdiag : Generically fun p ↦ A p 0 0 ≠ 0 ∧ A p 1 1 ≠ 0) :
    Generically fun x ↦ Omega6 (labels A (leftPath R (stateOf x))) :=
  (generically_leftPath hR (hdet.and hdiag)).mono fun _ hx ↦
    ⟨fun i ↦ (hx i).1, (hx 1).2.1, (hx 1).2.2, (hx 3).2.1, (hx 3).2.2, (hx 4).2.1, (hx 4).2.2⟩

variable (hR : DominantSteps R)
  (hloc : Generically fun y : Fin 3 × Fin n → K ↦
    ∀ q', LocalEquation A (tripleOf y) q' ↔ q' = R (tripleOf y))
  (hdet : Generically fun p ↦ (A p).det ≠ 0)
include hR hloc hdet

/-- **Generic rigidity criterion, right side, with `Omega6` as a hypothesis.** -/
theorem generically_tetrahedron_of_rightRigid_omega
    (hΩ : Generically fun x ↦ Omega6 (labels A (leftPath R (stateOf x))))
    (hrig : Generically fun p ↦ RightRigidAt A p) :
    Generically fun x : Fin 6 × Fin n → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) :=
  ((generically_pathsDomain hR hloc).and ((TGL2BirCurveGeneric.generically_rightPath hR hdet).and
    (hΩ.and (generically_leftPath hR hrig)))).mono fun x hx ↦
    paths_eq_of_rightRigidAt A R _ (fun _ hq ↦ hq) (stateOf x) hx.1 hx.2.2.1 hx.2.1 hx.2.2.2

/-- **Generic rigidity criterion, left side, with `Omega6` as a hypothesis.** -/
theorem generically_tetrahedron_of_leftRigid_omega
    (hΩ : Generically fun x ↦ Omega6 (labels A (leftPath R (stateOf x))))
    (hrig : Generically fun p ↦ LeftRigidAt A p) :
    Generically fun x : Fin 6 × Fin n → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) :=
  ((generically_pathsDomain hR hloc).and ((TGL2BirCurveGeneric.generically_rightPath hR hdet).and
    (hΩ.and (generically_leftPath hR hrig)))).mono fun x hx ↦
    paths_eq_of_leftRigidAt A R _ (fun _ hq ↦ hq) (stateOf x) hx.1 hx.2.2.1 hx.2.1 hx.2.2.2

/-- **Generic rigidity criterion, right side.** Generic local iff, dominant steps, generically
invertible blocks with nonzero diagonal entries, and right rigidity at a generic label give the
tetrahedron equation at a generic state. -/
theorem generically_tetrahedron_of_rightRigid
    (hdiag : Generically fun p ↦ A p 0 0 ≠ 0 ∧ A p 1 1 ≠ 0)
    (hrig : Generically fun p ↦ RightRigidAt A p) :
    Generically fun x : Fin 6 × Fin n → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) :=
  generically_tetrahedron_of_rightRigid_omega A hR hloc hdet
    (generically_omega6_leftPath A hR hdet hdiag) hrig

/-- **Generic rigidity criterion, left side.** -/
theorem generically_tetrahedron_of_leftRigid
    (hdiag : Generically fun p ↦ A p 0 0 ≠ 0 ∧ A p 1 1 ≠ 0)
    (hrig : Generically fun p ↦ LeftRigidAt A p) :
    Generically fun x : Fin 6 × Fin n → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) :=
  generically_tetrahedron_of_leftRigid_omega A hR hloc hdet
    (generically_omega6_leftPath A hR hdet hdiag) hrig

end Generic

/-! ### Polynomial families -/

section Poly

variable {n : ℕ}

/-- A polynomial family is generically right rigid. -/
def GenericallyRightRigid (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) K)) : Prop :=
  Generically fun p : Fin n → K ↦ RightRigidAt (evalBlock A) p

/-- A polynomial family is generically left rigid. -/
def GenericallyLeftRigid (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) K)) : Prop :=
  Generically fun p : Fin n → K ↦ LeftRigidAt (evalBlock A) p

theorem generically_det_ne_zero {A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) K)}
    (hA : A.det ≠ 0) : Generically fun p : Fin n → K ↦ (evalBlock A p).det ≠ 0 :=
  ⟨A.det, hA, fun p hp ↦ by
    show (A.map (eval p)).det ≠ 0
    rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det]⟩

theorem generically_diag_ne_zero {A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) K)}
    (ha : A 0 0 ≠ 0) (hd : A 1 1 ≠ 0) :
    Generically fun p : Fin n → K ↦ evalBlock A p 0 0 ≠ 0 ∧ evalBlock A p 1 1 ≠ 0 :=
  (TGL2BirCurveGeneric.generically_eval_ne_zero ha).and
    (TGL2BirCurveGeneric.generically_eval_ne_zero hd)

variable (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) K))
  {R : Triple (Fin n → K) → Triple (Fin n → K)} (hR : DominantSteps R)
  (hloc : Generically fun y : Fin 3 × Fin n → K ↦
    ∀ q', LocalEquation (evalBlock A) (tripleOf y) q' ↔ q' = R (tripleOf y))
  (hA : A.det ≠ 0) (ha : A 0 0 ≠ 0) (hd : A 1 1 ≠ 0)
include hR hloc hA ha hd

/-- **Generic rigidity criterion for polynomial families, right side.** -/
theorem generically_tetrahedron_of_rightRigid_poly (hrig : GenericallyRightRigid A) :
    Generically fun x : Fin 6 × Fin n → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) :=
  generically_tetrahedron_of_rightRigid _ hR hloc (generically_det_ne_zero hA)
    (generically_diag_ne_zero ha hd) hrig

/-- **Generic rigidity criterion for polynomial families, left side.** -/
theorem generically_tetrahedron_of_leftRigid_poly (hrig : GenericallyLeftRigid A) :
    Generically fun x : Fin 6 × Fin n → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) :=
  generically_tetrahedron_of_leftRigid _ hR hloc (generically_det_ne_zero hA)
    (generically_diag_ne_zero ha hd) hrig

end Poly

end IntegrableSystems.Simplex.GaugeClass3
