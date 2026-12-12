module

public import IntegrableSystems.Classification.CubeTypeUniqueSolve
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# S3.H-rad: candidate predicates for multivalued cube equations

For `P : MvPolynomial (Fin 8) K` of arbitrary degree `m = P.degreeOf 7 ≥ 1` in the last vertex,
a lower face of the 4-cube test can have up to `m` solved values, so a choice of root at each
of the four lower faces (a *branch*) has to be recorded.

This file defines three **candidate definitions** of multivalued cube consistency (S3.H-rad),
none of them the project's chosen definition (the owner picks the headline later):
* `BranchEqual` (variant b-strong): every branch gives proportional top polynomials;
* `SharedBranch` (variant b-weak): every branch has a common top value;
* `AdmissibleBranch`: every local lower root extends to a branch with a common top value.

Main results (blueprint chapter `chap:cube_type_hrad_variants`):
* basic facts on the slot-7 polynomial `sevenPoly`;
* inclusions b-strong ⇒ b-weak ⇒ admissible over an algebraically closed field;
* refutation from generic failure on a principal open set (`not_*_of_dense`);
* for multi-affine `P` over an infinite field, all three variants are `GenericAgree (evalP P)`;
* the charge pencil `(X₇ - linCube) (X₇ - linCube - c)` is shared-branch for every `c`, and not
  branch-equal for `c ≠ 0` (infinite field, `2 ≠ 0`).

Scope: statements concern the project's forward test on the 4-cube only (four lower faces
solved, four upper faces compared). No variant is classified. Not O2, no BHCC result. The charge
pencil is a reducible product of two consistent equations, so it is no new irreducible class.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial Function

/-! ## Project-local Mathlib supplement — S3.H-rad candidate predicates -/

section HRad

variable {K : Type*} [Field K]

/-! ### Definitions -/

/-- The slot-7 polynomial of `P` at a face datum `f`: `T ↦ P(f[7 ↦ T])` as a polynomial.
Project-local: the univariate equation of S3.H-rad. -/
noncomputable def sevenPoly (P : MvPolynomial (Fin 8) K) (f : Fin 8 → K) : Polynomial K :=
  aeval (fun j : Fin 8 ↦ if j = 7 then Polynomial.X else Polynomial.C (f j)) P

/-- Evaluating the slot-7 polynomial is evaluating `P` at the updated face.
Project-local: S3.H-rad, lem:hrad_seven_basic (a). -/
theorem eval_sevenPoly (P : MvPolynomial (Fin 8) K) (f : Fin 8 → K) (t : K) :
    (sevenPoly P f).eval t = evalP P (update f 7 t) := by
  rw [sevenPoly, evalP]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp_all
  | mul_X p j hp =>
    simp only [map_mul, Polynomial.eval_mul, hp]
    by_cases hj : j = 7
    · subst hj; simp
    · simp [hj]

/-- The slot-7 polynomial is the vertex slice at `7`. -/
private theorem sevenPoly_eq_vertexSlice (P : MvPolynomial (Fin 8) K) (f : Fin 8 → K) :
    sevenPoly P f = vertexSlice P 7 (fun j ↦ f j) := by
  rw [sevenPoly, vertexSlice, vertexPolynomial]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp_all
  | mul_X p j hp =>
    simp only [map_mul, hp, Polynomial.map_mul]
    congr 1
    by_cases hj : j = 7
    · subst hj; simp
    · simp [hj, Equiv.optionSubtypeNe_symm_of_ne hj]

/-- The slot-7 polynomial has degree at most `degreeOf 7`.
Project-local: S3.H-rad, lem:hrad_seven_basic (b). -/
theorem natDegree_sevenPoly_le (P : MvPolynomial (Fin 8) K) (f : Fin 8 → K) :
    (sevenPoly P f).natDegree ≤ P.degreeOf 7 := by
  rw [sevenPoly_eq_vertexSlice, vertexSlice, ← natDegree_vertexPolynomial]
  exact Polynomial.natDegree_map_le

/-- The slot-7 polynomial is multiplicative. Project-local: S3.H-rad, lem:hrad_seven_basic (c). -/
theorem sevenPoly_mul (P Q : MvPolynomial (Fin 8) K) (f : Fin 8 → K) :
    sevenPoly (P * Q) f = sevenPoly P f * sevenPoly Q f := by
  simp [sevenPoly]

/-- For multi-affine `P` the slot-7 polynomial is `slope · T + P(f[7 ↦ 0])`.
Project-local: S3.H-rad, lem:hrad_seven_basic (d). -/
theorem sevenPoly_of_polyMA {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (f : Fin 8 → K) :
    sevenPoly P f = Polynomial.C (slope (evalP P) f) * Polynomial.X +
      Polynomial.C (evalP P (update f 7 0)) := by
  have hd : (sevenPoly P f).natDegree ≤ 1 := (natDegree_sevenPoly_le P f).trans (hP 7)
  have h0 : (sevenPoly P f).coeff 0 = evalP P (update f 7 0) := by
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_sevenPoly]
  have h1 : (sevenPoly P f).coeff 1 = slope (evalP P) f := by
    have h := eval_sevenPoly P f 1
    rw [Polynomial.eq_X_add_C_of_natDegree_le_one hd] at h
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_one] at h
    unfold slope
    rw [← h, ← h0]
    ring
  rw [Polynomial.eq_X_add_C_of_natDegree_le_one hd, h0, h1]

namespace Initial

/-- The slot-7 polynomials of the four lower faces `123, 124, 134, 234`.
Project-local: S3.H-rad. -/
noncomputable def lowerPolyR (P : MvPolynomial (Fin 8) K) (v : Initial K) (ℓ : Fin 4) :
    Polynomial K :=
  sevenPoly P (v.lowerFace ℓ)

/-- A branch: a choice of root `y ℓ` of each lower slot-7 polynomial (`y 0, …, y 3` stand for
`x₁₂₃, x₁₂₄, x₁₃₄, x₂₃₄`). Project-local: S3.H-rad. -/
def IsBranch (P : MvPolynomial (Fin 8) K) (v : Initial K) (y : Fin 4 → K) : Prop :=
  ∀ ℓ, (v.lowerPolyR P ℓ).eval (y ℓ) = 0

/-- The four upper faces with the chosen weight-three values, in the order of `upperFace`.
Project-local: S3.H-rad. -/
def upperFaceAt (v : Initial K) (y : Fin 4 → K) : Fin 4 → Fin 8 → K :=
  ![face v.x₁ v.x₁₂ v.x₁₃ v.x₁₄ (y 0) (y 1) (y 2),
    face v.x₂ v.x₁₂ v.x₂₃ v.x₂₄ (y 0) (y 1) (y 3),
    face v.x₃ v.x₁₃ v.x₂₃ v.x₃₄ (y 0) (y 2) (y 3),
    face v.x₄ v.x₁₄ v.x₂₄ v.x₃₄ (y 1) (y 2) (y 3)]

/-- The slot-7 polynomials of the four upper faces of a branch. Project-local: S3.H-rad. -/
noncomputable def upperPolyR (P : MvPolynomial (Fin 8) K) (v : Initial K) (y : Fin 4 → K)
    (i : Fin 4) : Polynomial K :=
  sevenPoly P (v.upperFaceAt y i)

/-- Lower regularity: every lower slot-7 polynomial has full degree `degreeOf 7`.
Project-local: S3.H-rad. -/
def LowerRegularR (P : MvPolynomial (Fin 8) K) (v : Initial K) : Prop :=
  ∀ ℓ, (v.lowerPolyR P ℓ).natDegree = P.degreeOf 7

/-- Upper regularity of a branch: every upper slot-7 polynomial has full degree.
Project-local: S3.H-rad. -/
def UpperRegularR (P : MvPolynomial (Fin 8) K) (v : Initial K) (y : Fin 4 → K) : Prop :=
  ∀ i, (v.upperPolyR P y i).natDegree = P.degreeOf 7

/-- Variant b-strong at a branch (candidate definition, not the project's chosen definition):
the four top polynomials are nonzero multiples of the first. Project-local: S3.H-rad. -/
def BranchEqualAt (P : MvPolynomial (Fin 8) K) (v : Initial K) (y : Fin 4 → K) : Prop :=
  ∀ i, ∃ c : K, c ≠ 0 ∧ v.upperPolyR P y i = Polynomial.C c * v.upperPolyR P y 0

/-- Variant b-weak at a branch (candidate definition, not the project's chosen definition):
a common top value. Project-local: S3.H-rad. -/
def SharedTopAt (P : MvPolynomial (Fin 8) K) (v : Initial K) (y : Fin 4 → K) : Prop :=
  ∃ t : K, ∀ i, (v.upperPolyR P y i).eval t = 0

end Initial

/-- The shell of a branch-wise candidate (not the project's chosen definition): degree at least
one in `X₇`, and on a nonempty principal open set of initial data the lower faces are regular
and every branch is upper regular and satisfies `A`. Forward 4-cube test only.
Project-local: S3.H-rad. -/
def RadShell (P : MvPolynomial (Fin 8) K) (A : Initial K → (Fin 4 → K) → Prop) : Prop :=
  1 ≤ P.degreeOf 7 ∧ ∃ g : MvPolynomial (Fin 11) K, g ≠ 0 ∧ ∀ z : Fin 11 → K, eval z g ≠ 0 →
    (initialOfCoords z).LowerRegularR P ∧ ∀ y, (initialOfCoords z).IsBranch P y →
      (initialOfCoords z).UpperRegularR P y ∧ A (initialOfCoords z) y

/-- Candidate definition (variant b-strong), not the project's chosen definition: every branch
gives the same top polynomial up to a scalar. Forward 4-cube test only. Project-local. -/
def BranchEqual (P : MvPolynomial (Fin 8) K) : Prop :=
  RadShell P (Initial.BranchEqualAt P)

/-- Candidate definition (variant b-weak), not the project's chosen definition: every branch
has a common top value. Forward 4-cube test only. Project-local. -/
def SharedBranch (P : MvPolynomial (Fin 8) K) : Prop :=
  RadShell P (Initial.SharedTopAt P)

/-- Candidate definition (variant admissible), not the project's chosen definition: every root
of every lower slot-7 polynomial extends to a branch with a common top value. Forward 4-cube
test only. Project-local. -/
def AdmissibleBranch (P : MvPolynomial (Fin 8) K) : Prop :=
  1 ≤ P.degreeOf 7 ∧ ∃ g : MvPolynomial (Fin 11) K, g ≠ 0 ∧ ∀ z : Fin 11 → K, eval z g ≠ 0 →
    (initialOfCoords z).LowerRegularR P ∧
      (∀ y, (initialOfCoords z).IsBranch P y → (initialOfCoords z).UpperRegularR P y) ∧
      ∀ ℓ r, ((initialOfCoords z).lowerPolyR P ℓ).eval r = 0 →
        ∃ y, (initialOfCoords z).IsBranch P y ∧ y ℓ = r ∧ (initialOfCoords z).SharedTopAt P y

/-! ### Inclusions -/

/-- A polynomial of positive degree over an algebraically closed field has a root. -/
private theorem exists_eval_eq_zero_of_one_le [IsAlgClosed K] {p : Polynomial K}
    (h : 1 ≤ p.natDegree) : ∃ t, p.eval t = 0 := by
  have hp : p ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root p (by
    rw [Polynomial.degree_eq_natDegree hp]
    exact_mod_cast (by omega : p.natDegree ≠ 0))
  exact ⟨t, ht⟩

/-- Over an algebraically closed field, b-strong implies b-weak (both candidate definitions).
Project-local: S3.H-rad. -/
theorem sharedBranch_of_branchEqual [IsAlgClosed K] {P : MvPolynomial (Fin 8) K}
    (h : BranchEqual P) : SharedBranch P := by
  obtain ⟨hdeg, g, hg, hz⟩ := h
  refine ⟨hdeg, g, hg, fun z hgz ↦ ?_⟩
  obtain ⟨hL, hB⟩ := hz z hgz
  refine ⟨hL, fun y hy ↦ ?_⟩
  obtain ⟨hU, hE⟩ := hB y hy
  refine ⟨hU, ?_⟩
  obtain ⟨t, ht⟩ := exists_eval_eq_zero_of_one_le
    (p := (initialOfCoords z).upperPolyR P y 0) (by rw [hU 0]; exact hdeg)
  refine ⟨t, fun i ↦ ?_⟩
  obtain ⟨c, -, hc⟩ := hE i
  rw [hc, Polynomial.eval_mul, ht, mul_zero]

/-- Over an algebraically closed field, b-weak implies admissible (both candidate definitions).
Project-local: S3.H-rad. -/
theorem admissibleBranch_of_sharedBranch [IsAlgClosed K] {P : MvPolynomial (Fin 8) K}
    (h : SharedBranch P) : AdmissibleBranch P := by
  obtain ⟨hdeg, g, hg, hz⟩ := h
  refine ⟨hdeg, g, hg, fun z hgz ↦ ?_⟩
  obtain ⟨hL, hB⟩ := hz z hgz
  refine ⟨hL, fun y hy ↦ (hB y hy).1, fun ℓ r hr ↦ ?_⟩
  choose s hs using fun k ↦ exists_eval_eq_zero_of_one_le
    (p := (initialOfCoords z).lowerPolyR P k) (by rw [hL k]; exact hdeg)
  have hy : (initialOfCoords z).IsBranch P (update s ℓ r) := fun k ↦ by
    by_cases hk : k = ℓ
    · subst hk
      simpa using hr
    · simpa [update_of_ne hk] using hs k
  exact ⟨update s ℓ r, hy, by simp, (hB _ hy).2⟩

/-- Generic failure of `A` on a principal open set refutes the shell `RadShell P A`.
Project-local: S3.H-rad, the consumer of CAS evidence. -/
theorem not_radShell_of_dense [Infinite K] {P : MvPolynomial (Fin 8) K}
    {A : Initial K → (Fin 4 → K) → Prop} {h : MvPolynomial (Fin 11) K} (hh : h ≠ 0)
    (H : ∀ z : Fin 11 → K, eval z h ≠ 0 →
      ∃ y, (initialOfCoords z).IsBranch P y ∧ ¬ A (initialOfCoords z) y) :
    ¬ RadShell P A := by
  rintro ⟨-, g, hg, hz⟩
  obtain ⟨z, hz'⟩ := (exists_eval_ne_zero_iff (g := g * h)).mpr (mul_ne_zero hg hh)
  rw [map_mul] at hz'
  obtain ⟨y, hy, hA⟩ := H z (right_ne_zero_of_mul hz')
  exact hA ((hz z (left_ne_zero_of_mul hz')).2 y hy).2

/-- Generic failure of b-strong at some branch refutes `BranchEqual`. Project-local. -/
theorem not_branchEqual_of_dense [Infinite K] {P : MvPolynomial (Fin 8) K}
    {h : MvPolynomial (Fin 11) K} (hh : h ≠ 0)
    (H : ∀ z : Fin 11 → K, eval z h ≠ 0 →
      ∃ y, (initialOfCoords z).IsBranch P y ∧ ¬ (initialOfCoords z).BranchEqualAt P y) :
    ¬ BranchEqual P :=
  not_radShell_of_dense hh H

/-- Generic failure of b-weak at some branch refutes `SharedBranch`. Project-local. -/
theorem not_sharedBranch_of_dense [Infinite K] {P : MvPolynomial (Fin 8) K}
    {h : MvPolynomial (Fin 11) K} (hh : h ≠ 0)
    (H : ∀ z : Fin 11 → K, eval z h ≠ 0 →
      ∃ y, (initialOfCoords z).IsBranch P y ∧ ¬ (initialOfCoords z).SharedTopAt P y) :
    ¬ SharedBranch P :=
  not_radShell_of_dense hh H

/-- A lower root that generically extends to no branch with a common top refutes
`AdmissibleBranch`. Project-local. -/
theorem not_admissibleBranch_of_dense [Infinite K] {P : MvPolynomial (Fin 8) K}
    {h : MvPolynomial (Fin 11) K} (hh : h ≠ 0)
    (H : ∀ z : Fin 11 → K, eval z h ≠ 0 → ∃ ℓ r,
      ((initialOfCoords z).lowerPolyR P ℓ).eval r = 0 ∧
        ∀ y, (initialOfCoords z).IsBranch P y → y ℓ = r →
          ¬ (initialOfCoords z).SharedTopAt P y) :
    ¬ AdmissibleBranch P := by
  rintro ⟨-, g, hg, hz⟩
  obtain ⟨z, hz'⟩ := (exists_eval_ne_zero_iff (g := g * h)).mpr (mul_ne_zero hg hh)
  rw [map_mul] at hz'
  obtain ⟨ℓ, r, hr, hno⟩ := H z (right_ne_zero_of_mul hz')
  obtain ⟨y, hy, hyℓ, hsh⟩ := (hz z (left_ne_zero_of_mul hz')).2.2 ℓ r hr
  exact hno y hy hyℓ hsh

/-! ### Multi-affine equations -/

/-- For multi-affine `P`, the slot-7 polynomial has degree one iff the slope is nonzero. -/
private theorem natDegree_sevenPoly_eq_one_iff {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (f : Fin 8 → K) : (sevenPoly P f).natDegree = 1 ↔ slope (evalP P) f ≠ 0 := by
  rw [sevenPoly_of_polyMA hP]
  constructor
  · intro h hs
    rw [hs] at h
    simp at h
  · intro hs
    exact Polynomial.natDegree_linear hs

/-- For multi-affine `P` with nonzero slope, the only root is `solve`. -/
private theorem eval_sevenPoly_eq_zero_iff {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    {f : Fin 8 → K} (hs : slope (evalP P) f ≠ 0) (t : K) :
    (sevenPoly P f).eval t = 0 ↔ t = solve (evalP P) f := by
  rw [eval_sevenPoly]
  exact solve_spec (multiAffine_evalP hP) f hs t

/-- For multi-affine `P` and nonzero lower slopes, the only branch is the solved one.
Project-local: S3.H-rad, lem:hrad_ma_branch (a). -/
theorem isBranch_iff_of_polyMA {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) (v : Initial K)
    (hs : ∀ ℓ, slope (evalP P) (v.lowerFace ℓ) ≠ 0) (y : Fin 4 → K) :
    v.IsBranch P y ↔ ∀ ℓ, y ℓ = solve (evalP P) (v.lowerFace ℓ) :=
  forall_congr' fun ℓ ↦ eval_sevenPoly_eq_zero_iff hP (hs ℓ) _

/-- The upper faces of the solved branch are the upper faces of the single-valued test.
Project-local: S3.H-rad, lem:hrad_ma_branch (b). -/
theorem upperFaceAt_solve (Q : (Fin 8 → K) → K) (v : Initial K) :
    v.upperFaceAt (fun ℓ ↦ solve Q (v.lowerFace ℓ)) = v.upperFace Q := by
  funext i
  fin_cases i <;> rfl

/-- Agreement as equality of every top with the first. -/
private theorem agree_iff_forall (Q : (Fin 8 → K) → K) (v : Initial K) :
    v.Agree Q ↔ ∀ i, solve Q (v.upperFace Q i) = solve Q (v.upperFace Q 0) := by
  constructor
  · rintro ⟨h2, h3, h4⟩ i
    fin_cases i
    · rfl
    · exact h2.symm
    · exact h3.symm
    · exact h4.symm
  · intro h
    exact ⟨(h 1).symm, (h 2).symm, (h 3).symm⟩

/-- Two linear polynomials with nonzero slopes and the same root are proportional. -/
private theorem linear_eq_C_mul {a b a' b' : K} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (h : -b' / a' = -b / a) :
    Polynomial.C a' * Polynomial.X + Polynomial.C b' =
      Polynomial.C (a' / a) * (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
  rw [neg_div, neg_div, neg_inj, div_eq_div_iff ha' ha] at h
  have hb : b' = a' / a * b := by
    field_simp
    linear_combination h
  rw [hb, mul_add, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul, div_mul_cancel₀ _ ha]

/-- The upper polynomials of the solved branch. -/
private theorem upperPolyR_solve (P : MvPolynomial (Fin 8) K) (v : Initial K) (i : Fin 4) :
    v.upperPolyR P (fun ℓ ↦ solve (evalP P) (v.lowerFace ℓ)) i =
      sevenPoly P (v.upperFace (evalP P) i) := by
  rw [Initial.upperPolyR, upperFaceAt_solve]

/-- The data of the single-valued test at a regular agreeing point: lower regularity, the
unique branch, its upper regularity, and its four proportional top polynomials. -/
private theorem ma_regular_agree {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h1 : P.degreeOf 7 = 1) {v : Initial K} (hreg : v.EightSlopeRegular (evalP P))
    (hag : v.Agree (evalP P)) :
    v.LowerRegularR P ∧ ∀ y, v.IsBranch P y →
      y = (fun ℓ ↦ solve (evalP P) (v.lowerFace ℓ)) ∧ v.UpperRegularR P y ∧
        v.BranchEqualAt P y ∧ v.SharedTopAt P y := by
  obtain ⟨hl, hu⟩ := (eightSlopeRegular_iff _).mp hreg
  refine ⟨fun ℓ ↦ by rw [h1]; exact (natDegree_sevenPoly_eq_one_iff hP _).mpr (hl ℓ),
    fun y hy ↦ ?_⟩
  have hye : y = fun ℓ ↦ solve (evalP P) (v.lowerFace ℓ) :=
    funext ((isBranch_iff_of_polyMA hP v hl y).mp hy)
  subst hye
  have hag' := (agree_iff_forall _ _).mp hag
  refine ⟨rfl, fun i ↦ ?_, fun i ↦ ?_, ⟨solve (evalP P) (v.upperFace (evalP P) 0), fun i ↦ ?_⟩⟩
  · rw [upperPolyR_solve, h1]
    exact (natDegree_sevenPoly_eq_one_iff hP _).mpr (hu i)
  · refine ⟨slope (evalP P) (v.upperFace (evalP P) i) / slope (evalP P) (v.upperFace (evalP P) 0),
      div_ne_zero (hu i) (hu 0), ?_⟩
    rw [upperPolyR_solve, upperPolyR_solve, sevenPoly_of_polyMA hP, sevenPoly_of_polyMA hP]
    exact linear_eq_C_mul (hu 0) (hu i) (hag' i)
  · rw [upperPolyR_solve, eval_sevenPoly_eq_zero_iff hP (hu i)]
    exact (hag' i).symm

/-- At a lower-regular point (degree one), the solved branch is a branch with nonzero lower
slopes; if it is upper regular, the point is eight-slope regular. -/
private theorem ma_solved_branch {P : MvPolynomial (Fin 8) K} (hP : PolyMA P)
    (h1 : P.degreeOf 7 = 1) {v : Initial K} (hL : v.LowerRegularR P) :
    (∀ ℓ, slope (evalP P) (v.lowerFace ℓ) ≠ 0) ∧
      v.IsBranch P (fun ℓ ↦ solve (evalP P) (v.lowerFace ℓ)) ∧
      (v.UpperRegularR P (fun ℓ ↦ solve (evalP P) (v.lowerFace ℓ)) →
        ∀ i, slope (evalP P) (v.upperFace (evalP P) i) ≠ 0) := by
  have hl : ∀ ℓ, slope (evalP P) (v.lowerFace ℓ) ≠ 0 := fun ℓ ↦
    (natDegree_sevenPoly_eq_one_iff hP _).mp ((hL ℓ).trans h1)
  refine ⟨hl, (isBranch_iff_of_polyMA hP v hl _).mpr fun ℓ ↦ rfl, fun hU i ↦ ?_⟩
  have := hU i
  rw [upperPolyR_solve, h1] at this
  exact (natDegree_sevenPoly_eq_one_iff hP _).mp this

/-- A common root of the solved branch's upper polynomials gives agreement. -/
private theorem ma_agree_of_root {P : MvPolynomial (Fin 8) K} (hP : PolyMA P) {v : Initial K}
    (hu : ∀ i, slope (evalP P) (v.upperFace (evalP P) i) ≠ 0) {t : K}
    (ht : ∀ i, (v.upperPolyR P (fun ℓ ↦ solve (evalP P) (v.lowerFace ℓ)) i).eval t = 0) :
    v.Agree (evalP P) := by
  have key : ∀ i, t = solve (evalP P) (v.upperFace (evalP P) i) := fun i ↦ by
    have := ht i
    rw [upperPolyR_solve, eval_sevenPoly_eq_zero_iff hP (hu i)] at this
    exact this
  exact (agree_iff_forall _ _).mpr fun i ↦ (key i).symm.trans (key 0)

/-- For multi-affine `P` over an infinite field, the candidate b-strong is generic agreement.
Project-local: S3.H-rad, thm:hrad_ma. -/
theorem branchEqual_iff_genericAgree [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) : BranchEqual P ↔ GenericAgree (evalP P) := by
  constructor
  · rintro ⟨hdeg, g, hg, hz⟩
    have h1 : P.degreeOf 7 = 1 := le_antisymm (hP 7) hdeg
    refine ⟨g, hg, fun z hgz ↦ ?_⟩
    obtain ⟨hL, hB⟩ := hz z hgz
    obtain ⟨hl, hys, hup⟩ := ma_solved_branch hP h1 hL
    obtain ⟨hU, hE⟩ := hB _ hys
    have hu := hup hU
    refine ⟨(eightSlopeRegular_iff _).mpr ⟨hl, hu⟩, ma_agree_of_root hP hu (t :=
      solve (evalP P) ((initialOfCoords z).upperFace (evalP P) 0)) fun i ↦ ?_⟩
    obtain ⟨c, -, hc⟩ := hE i
    rw [hc, Polynomial.eval_mul, upperPolyR_solve,
      (eval_sevenPoly_eq_zero_iff hP (hu 0) _).mpr rfl, mul_zero]
  · intro h
    have h1 := degreeOf_seven_of_genericAgree hP h
    obtain ⟨g, hg, hz⟩ := h
    refine ⟨h1.ge, g, hg, fun z hgz ↦ ?_⟩
    obtain ⟨hL, hB⟩ := ma_regular_agree hP h1 (hz z hgz).1 (hz z hgz).2
    exact ⟨hL, fun y hy ↦ ⟨(hB y hy).2.1, (hB y hy).2.2.1⟩⟩

/-- For multi-affine `P` over an infinite field, the candidate b-weak is generic agreement.
Project-local: S3.H-rad, thm:hrad_ma. -/
theorem sharedBranch_iff_genericAgree [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) : SharedBranch P ↔ GenericAgree (evalP P) := by
  constructor
  · rintro ⟨hdeg, g, hg, hz⟩
    have h1 : P.degreeOf 7 = 1 := le_antisymm (hP 7) hdeg
    refine ⟨g, hg, fun z hgz ↦ ?_⟩
    obtain ⟨hL, hB⟩ := hz z hgz
    obtain ⟨hl, hys, hup⟩ := ma_solved_branch hP h1 hL
    obtain ⟨hU, t, ht⟩ := hB _ hys
    have hu := hup hU
    exact ⟨(eightSlopeRegular_iff _).mpr ⟨hl, hu⟩, ma_agree_of_root hP hu ht⟩
  · intro h
    have h1 := degreeOf_seven_of_genericAgree hP h
    obtain ⟨g, hg, hz⟩ := h
    refine ⟨h1.ge, g, hg, fun z hgz ↦ ?_⟩
    obtain ⟨hL, hB⟩ := ma_regular_agree hP h1 (hz z hgz).1 (hz z hgz).2
    exact ⟨hL, fun y hy ↦ ⟨(hB y hy).2.1, (hB y hy).2.2.2⟩⟩

/-- For multi-affine `P` over an infinite field, the candidate admissible is generic agreement.
Project-local: S3.H-rad, thm:hrad_ma. -/
theorem admissibleBranch_iff_genericAgree [Infinite K] {P : MvPolynomial (Fin 8) K}
    (hP : PolyMA P) : AdmissibleBranch P ↔ GenericAgree (evalP P) := by
  constructor
  · rintro ⟨hdeg, g, hg, hz⟩
    have h1 : P.degreeOf 7 = 1 := le_antisymm (hP 7) hdeg
    refine ⟨g, hg, fun z hgz ↦ ?_⟩
    obtain ⟨hL, hU, hA⟩ := hz z hgz
    obtain ⟨hl, hys, hup⟩ := ma_solved_branch hP h1 hL
    have hu := hup (hU _ hys)
    obtain ⟨y, hy, -, t, ht⟩ := hA 0 (solve (evalP P) ((initialOfCoords z).lowerFace 0))
      ((eval_sevenPoly_eq_zero_iff hP (hl 0) _).mpr rfl)
    have hye := funext ((isBranch_iff_of_polyMA hP _ hl y).mp hy)
    subst hye
    exact ⟨(eightSlopeRegular_iff _).mpr ⟨hl, hu⟩, ma_agree_of_root hP hu ht⟩
  · intro h
    have h1 := degreeOf_seven_of_genericAgree hP h
    obtain ⟨g, hg, hz⟩ := h
    refine ⟨h1.ge, g, hg, fun z hgz ↦ ?_⟩
    obtain ⟨hL, hB⟩ := ma_regular_agree hP h1 (hz z hgz).1 (hz z hgz).2
    obtain ⟨hl, hys, -⟩ := ma_solved_branch hP h1 hL
    refine ⟨hL, fun y hy ↦ (hB y hy).2.1, fun ℓ r hr ↦ ?_⟩
    refine ⟨_, hys, ?_, (hB _ hys).2.2.2⟩
    exact ((eval_sevenPoly_eq_zero_iff hP (hl ℓ) r).mp hr).symm

/-! ### The charge pencil -/

/-- The linear cube form `X₄ + X₅ + X₆ - X₁ - X₂ - X₃ + X₀` (`Δ₁Δ₂Δ₃ x` with `X₇` moved out).
Project-local: the S3.H-rad separating example. -/
noncomputable def linCube : MvPolynomial (Fin 8) K :=
  X 4 + X 5 + X 6 - X 1 - X 2 - X 3 + X 0

/-- The value of `linCube` at a face datum. Project-local: the S3.H-rad separating example. -/
def linVal (f : Fin 8 → K) : K :=
  f 4 + f 5 + f 6 - f 1 - f 2 - f 3 + f 0

/-- The charge pencil `(X₇ - linCube) (X₇ - linCube - c)`, a product of two members of the
consistent pencil `Δ₁Δ₂Δ₃ x = κ`; reducible, so no new irreducible class.
Project-local: the S3.H-rad separating example. -/
noncomputable def chargePencil (c : K) : MvPolynomial (Fin 8) K :=
  (X 7 - linCube) * (X 7 - linCube - C c)

/-- The slot-7 polynomial of the charge pencil. Project-local: lem:hrad_pencil_seven (b). -/
theorem sevenPoly_chargePencil (c : K) (f : Fin 8 → K) :
    sevenPoly (chargePencil c) f =
      (Polynomial.X - Polynomial.C (linVal f)) *
        (Polynomial.X - Polynomial.C (linVal f) - Polynomial.C c) := by
  simp only [sevenPoly, chargePencil, linCube, linVal, map_mul, map_sub, map_add, aeval_X,
    aeval_C, Polynomial.algebraMap_eq]
  simp

private theorem eval_sevenPoly_chargePencil (c : K) (f : Fin 8 → K) (t : K) :
    (sevenPoly (chargePencil c) f).eval t = (t - linVal f) * (t - linVal f - c) := by
  simp [sevenPoly_chargePencil]

private theorem natDegree_sevenPoly_chargePencil (c : K) (f : Fin 8 → K) :
    (sevenPoly (chargePencil c) f).natDegree = 2 := by
  rw [sevenPoly_chargePencil, sub_sub, ← Polynomial.C_add,
    Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _),
    Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]

/-- The charge pencil has degree two in `X₇`. Project-local: lem:hrad_pencil_seven (a). -/
theorem degreeOf_chargePencil (c : K) : (chargePencil c).degreeOf 7 = 2 := by
  have hX : ∀ j, degreeOf 7 (X j : MvPolynomial (Fin 8) K) ≤ 1 := fun j ↦ by
    rw [degreeOf_X]
    split_ifs <;> omega
  have hL : degreeOf 7 (linCube : MvPolynomial (Fin 8) K) ≤ 1 := by
    unfold linCube
    refine (degreeOf_add_le _ _ _).trans (max_le ?_ (hX 0))
    refine (degreeOf_sub_le _ _ _).trans (max_le ?_ (hX 3))
    refine (degreeOf_sub_le _ _ _).trans (max_le ?_ (hX 2))
    refine (degreeOf_sub_le _ _ _).trans (max_le ?_ (hX 1))
    refine (degreeOf_add_le _ _ _).trans (max_le ?_ (hX 6))
    exact (degreeOf_add_le _ _ _).trans (max_le (hX 4) (hX 5))
  have h1 : degreeOf 7 (X 7 - linCube : MvPolynomial (Fin 8) K) ≤ 1 :=
    (degreeOf_sub_le _ _ _).trans (max_le (hX 7) hL)
  have h2 : degreeOf 7 (X 7 - linCube - C c : MvPolynomial (Fin 8) K) ≤ 1 :=
    (degreeOf_sub_le _ _ _).trans (max_le h1 (by rw [degreeOf_C]; omega))
  refine le_antisymm ((degreeOf_mul_le _ _ _).trans (by omega)) ?_
  rw [← natDegree_sevenPoly_chargePencil c 0]
  exact natDegree_sevenPoly_le _ _

/-- `linVal` on the lower and upper faces, entrywise. -/
private theorem linVal_faces (v : Initial K) (y : Fin 4 → K) :
    linVal (v.lowerFace 0) = v.x₁₂ + v.x₁₃ + v.x₂₃ - v.x₁ - v.x₂ - v.x₃ + v.x ∧
    linVal (v.lowerFace 1) = v.x₁₂ + v.x₁₄ + v.x₂₄ - v.x₁ - v.x₂ - v.x₄ + v.x ∧
    linVal (v.lowerFace 2) = v.x₁₃ + v.x₁₄ + v.x₃₄ - v.x₁ - v.x₃ - v.x₄ + v.x ∧
    linVal (v.lowerFace 3) = v.x₂₃ + v.x₂₄ + v.x₃₄ - v.x₂ - v.x₃ - v.x₄ + v.x ∧
    linVal (v.upperFaceAt y 0) = y 0 + y 1 + y 2 - v.x₁₂ - v.x₁₃ - v.x₁₄ + v.x₁ ∧
    linVal (v.upperFaceAt y 1) = y 0 + y 1 + y 3 - v.x₁₂ - v.x₂₃ - v.x₂₄ + v.x₂ ∧
    linVal (v.upperFaceAt y 2) = y 0 + y 2 + y 3 - v.x₁₃ - v.x₂₃ - v.x₃₄ + v.x₃ ∧
    linVal (v.upperFaceAt y 3) = y 1 + y 2 + y 3 - v.x₁₄ - v.x₂₄ - v.x₃₄ + v.x₄ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every branch of the charge pencil has a common top value. -/
private theorem sharedTopAt_chargePencil (c : K) (v : Initial K) {y : Fin 4 → K}
    (hy : v.IsBranch (chargePencil c) y) : v.SharedTopAt (chargePencil c) y := by
  obtain ⟨l0, l1, l2, l3, u0, u1, u2, u3⟩ := linVal_faces v y
  have hb : ∀ ℓ, (y ℓ - linVal (v.lowerFace ℓ)) * (y ℓ - linVal (v.lowerFace ℓ) - c) = 0 :=
    fun ℓ ↦ by
      have := hy ℓ
      rwa [Initial.lowerPolyR, eval_sevenPoly_chargePencil] at this
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  rw [l0] at h0
  rw [l1] at h1
  rw [l2] at h2
  rw [l3] at h3
  refine ⟨y 0 + y 1 + y 2 + y 3 - (v.x₁₂ + v.x₁₃ + v.x₁₄ + v.x₂₃ + v.x₂₄ + v.x₃₄) +
    (v.x₁ + v.x₂ + v.x₃ + v.x₄) - v.x, fun i ↦ ?_⟩
  rw [Initial.upperPolyR, eval_sevenPoly_chargePencil]
  fin_cases i
  · rw [show ((⟨0, by omega⟩ : Fin 4)) = 0 from rfl, u0]
    linear_combination h3
  · rw [show ((⟨1, by omega⟩ : Fin 4)) = 1 from rfl, u1]
    linear_combination h2
  · rw [show ((⟨2, by omega⟩ : Fin 4)) = 2 from rfl, u2]
    linear_combination h1
  · rw [show ((⟨3, by omega⟩ : Fin 4)) = 3 from rfl, u3]
    linear_combination h0

/-- For every field and every charge `c`, the charge pencil is shared-branch (candidate b-weak,
not the project's chosen definition), with witness `g = 1`. Reducible example.
Project-local: thm:hrad_pencil_shared. -/
theorem sharedBranch_chargePencil (c : K) : SharedBranch (chargePencil c) := by
  refine ⟨by rw [degreeOf_chargePencil]; omega, 1, one_ne_zero, fun z _ ↦ ?_⟩
  refine ⟨fun ℓ ↦ ?_, fun y hy ↦ ⟨fun i ↦ ?_, sharedTopAt_chargePencil c _ hy⟩⟩
  · rw [Initial.lowerPolyR, natDegree_sevenPoly_chargePencil, degreeOf_chargePencil]
  · rw [Initial.upperPolyR, natDegree_sevenPoly_chargePencil, degreeOf_chargePencil]

/-- The branch `(S₀ + c, S₁, S₂, S₃)` of the charge pencil fails b-strong when `2c² ≠ 0`. -/
private theorem not_branchEqualAt_chargePencil {c : K} (h2 : (2 : K) ≠ 0) (hc : c ≠ 0)
    (v : Initial K) {y : Fin 4 → K} (hy0 : y 0 = linVal (v.lowerFace 0) + c)
    (hy1 : y 1 = linVal (v.lowerFace 1)) (hy2 : y 2 = linVal (v.lowerFace 2))
    (hy3 : y 3 = linVal (v.lowerFace 3)) :
    v.IsBranch (chargePencil c) y ∧ ¬ v.BranchEqualAt (chargePencil c) y := by
  obtain ⟨l0, l1, l2, l3, u0, u1, u2, u3⟩ := linVal_faces v y
  refine ⟨fun ℓ ↦ ?_, fun H ↦ ?_⟩
  · rw [Initial.lowerPolyR, eval_sevenPoly_chargePencil]
    fin_cases ℓ
    · rw [show ((⟨0, by omega⟩ : Fin 4)) = 0 from rfl, hy0]
      ring
    · rw [show ((⟨1, by omega⟩ : Fin 4)) = 1 from rfl, hy1]
      ring
    · rw [show ((⟨2, by omega⟩ : Fin 4)) = 2 from rfl, hy2]
      ring
    · rw [show ((⟨3, by omega⟩ : Fin 4)) = 3 from rfl, hy3]
      ring
  · obtain ⟨d, hd, hE⟩ := H 3
    have he := congrArg (Polynomial.eval (linVal (v.upperFaceAt y 3))) hE
    rw [Polynomial.eval_mul, Polynomial.eval_C, Initial.upperPolyR, Initial.upperPolyR,
      eval_sevenPoly_chargePencil, eval_sevenPoly_chargePencil, u0, u3, hy0, hy1, hy2, hy3,
      l0, l1, l2, l3] at he
    have key : d * (2 * c ^ 2) = 0 := by linear_combination -he
    exact mul_ne_zero hd (mul_ne_zero h2 (pow_ne_zero 2 hc)) key

/-- Over an infinite field with `2 ≠ 0`, the charge pencil with `c ≠ 0` is not branch-equal
(candidate b-strong, not the project's chosen definition): with `sharedBranch_chargePencil`,
b-strong ⊊ b-weak on a reducible example. Project-local: thm:hrad_pencil_not_strong. -/
theorem not_branchEqual_chargePencil [Infinite K] {c : K} (h2 : (2 : K) ≠ 0) (hc : c ≠ 0) :
    ¬ BranchEqual (chargePencil c) := by
  refine not_branchEqual_of_dense (h := 1) one_ne_zero fun z _ ↦ ?_
  set v := initialOfCoords z
  exact ⟨![linVal (v.lowerFace 0) + c, linVal (v.lowerFace 1), linVal (v.lowerFace 2),
    linVal (v.lowerFace 3)], not_branchEqualAt_chargePencil h2 hc v rfl rfl rfl rfl⟩

end HRad

end IntegrableSystems.CubeType
