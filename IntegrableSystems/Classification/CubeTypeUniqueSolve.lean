module

public import IntegrableSystems.Classification.CubeTypeN2Cover

/-!
# S3.H: generic unique simple solvability forces degree one

For `P : MvPolynomial σ K` and a variable `i`, `vertexPolynomial P i` is `P` viewed as a
polynomial in `X i` over the other variables, and `vertexSlice P i z` its specialization at a
point `z` of the other variables. `GenericUniqueSimpleAt P i` says: on the principal open set of
a nonzero polynomial `g` in the other variables, every slice has exactly one root, and that root
is simple.

Main results (blueprint chapter `chap:cube_type_unique_solve`):
* `natDegree_eq_one_of_unique_simple_root`: over an algebraically closed field, a univariate
  polynomial with a unique root, which is simple, has degree one;
* `degreeOf_eq_one_of_genericUniqueSimpleAt` and its converse
  `genericUniqueSimpleAt_of_degreeOf_eq_one` (any field);
* `genericUniqueSimple_iff` and `polyMA_of_genericUniqueSimple`;
* `genericUniqueSimpleAt_cubic_rat`: algebraic closedness cannot be dropped.

Scope: only the *simple-root* notion of unique solvability. The multi-valued / radical case
S3.H-rad, consistency of any equation, N2, O2 and BHCC remain open. No bridge to the 4D
predicate `UniquelySolvableAt` of `BHCC/Spec.lean` is claimed.
-/

@[expose] public section

namespace IntegrableSystems.CubeType

open MvPolynomial

/-! ## Project-local Mathlib supplement — unique simple solvability -/

section UniqueSolve

variable {K : Type*} [Field K] {σ : Type*} [DecidableEq σ]

/-- `P` viewed as a polynomial in `X i` with coefficients in the other variables.
Project-local: the vertex-solvability set-up of S3.H. -/
noncomputable def vertexPolynomial (P : MvPolynomial σ K) (i : σ) :
    Polynomial (MvPolynomial {j : σ // j ≠ i} K) :=
  MvPolynomial.optionEquivLeft K _ (MvPolynomial.rename (Equiv.optionSubtypeNe i).symm P)

/-- The specialization of `vertexPolynomial P i` at a point `z` of the other variables.
Project-local: the univariate equation solved at vertex `i` in S3.H. -/
noncomputable def vertexSlice (P : MvPolynomial σ K) (i : σ) (z : {j : σ // j ≠ i} → K) :
    Polynomial K :=
  (vertexPolynomial P i).map (MvPolynomial.eval z)

/-- Generic unique simple solvability at `i`: off the zero set of a nonzero polynomial `g` in the
other variables, the slice has a root `r`, simple, and every root equals `r`.
Project-local: the S3.H solvability notion. -/
def GenericUniqueSimpleAt (P : MvPolynomial σ K) (i : σ) : Prop :=
  ∃ g : MvPolynomial {j : σ // j ≠ i} K, g ≠ 0 ∧ ∀ z, MvPolynomial.eval z g ≠ 0 →
    ∃ r : K, (vertexSlice P i z).eval r = 0 ∧ (vertexSlice P i z).derivative.eval r ≠ 0 ∧
      ∀ s : K, (vertexSlice P i z).eval s = 0 → s = r

/-- Generic unique simple solvability at every variable. Project-local: S3.H. -/
def GenericUniqueSimple (P : MvPolynomial σ K) : Prop :=
  ∀ i, GenericUniqueSimpleAt P i

/-- The degree of the vertex polynomial is the degree of `P` in `X i`.
Project-local: `MvPolynomial.degreeOf_eq_natDegree` in vertex notation. -/
theorem natDegree_vertexPolynomial (P : MvPolynomial σ K) (i : σ) :
    (vertexPolynomial P i).natDegree = P.degreeOf i :=
  (MvPolynomial.degreeOf_eq_natDegree i P).symm

/-- A slice at a point where the leading coefficient does not vanish has degree `degreeOf i`.
Project-local: degree control of the S3.H slices. -/
theorem natDegree_vertexSlice (P : MvPolynomial σ K) (i : σ) {z : {j : σ // j ≠ i} → K}
    (hz : MvPolynomial.eval z (vertexPolynomial P i).leadingCoeff ≠ 0) :
    (vertexSlice P i z).natDegree = P.degreeOf i := by
  rw [vertexSlice, Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hz,
    natDegree_vertexPolynomial]

/-- Evaluating a slice is evaluating `P` at the updated point.
Project-local: the S3.H slice is the vertex equation. -/
theorem eval_vertexSlice (P : MvPolynomial σ K) (i : σ) (f : σ → K) (y : K) :
    (vertexSlice P i (fun j ↦ f j)).eval y = MvPolynomial.eval (Function.update f i y) P := by
  rw [vertexSlice, vertexPolynomial, ← MvPolynomial.optionEquivLeft_elim_eval, eval_rename]
  refine congrArg (fun g ↦ MvPolynomial.eval g P) (funext fun x ↦ ?_)
  by_cases hx : x = i
  · subst hx
    simp
  · simp [Equiv.optionSubtypeNe_symm_of_ne hx, hx]

/-- Over an algebraically closed field, a polynomial with a unique root, which is simple, has
degree one. Project-local: the univariate step of S3.H. -/
theorem natDegree_eq_one_of_unique_simple_root [IsAlgClosed K] {p : Polynomial K} {r : K}
    (hr : p.eval r = 0) (hs : p.derivative.eval r ≠ 0) (hu : ∀ s, p.eval s = 0 → s = r) :
    p.natDegree = 1 := by
  set q := p /ₘ (Polynomial.X - Polynomial.C r) with hq
  have hpq : (Polynomial.X - Polynomial.C r) * q = p :=
    Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hr
  have hqr : q.eval r ≠ 0 := by
    have hd := congrArg (fun t ↦ (Polynomial.derivative t).eval r) hpq
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul,
      add_zero] at hd
    rw [hd]
    exact hs
  have hq0 : q ≠ 0 := by
    rintro h
    rw [h, Polynomial.eval_zero] at hqr
    exact hqr rfl
  have hqdeg : q.natDegree = 0 := by
    by_contra hne
    have hdeg : q.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hq0]
      exact_mod_cast hne
    obtain ⟨s, hs'⟩ := IsAlgClosed.exists_root q hdeg
    have hps : p.eval s = 0 := by
      rw [← hpq, Polynomial.eval_mul, hs'.eq_zero, mul_zero]
    exact hqr (hu s hps ▸ hs'.eq_zero)
  rw [← hpq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq0, hqdeg,
    Polynomial.natDegree_X_sub_C]

/-- Over any field, a polynomial of degree one has a unique root, and it is simple.
Project-local: the univariate step of the S3.H converse. -/
theorem exists_unique_simple_root_of_natDegree_eq_one {p : Polynomial K}
    (hp : p.natDegree = 1) :
    ∃ r : K, p.eval r = 0 ∧ p.derivative.eval r ≠ 0 ∧ ∀ s : K, p.eval s = 0 → s = r := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  have ha : p.coeff 1 ≠ 0 := by
    rw [← hp]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp0
  have hpe := Polynomial.eq_X_add_C_of_natDegree_le_one hp.le
  generalize p.coeff 1 = a at ha hpe
  generalize p.coeff 0 = b at hpe
  refine ⟨-b / a, ?_, ?_, ?_⟩
  · rw [hpe]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    field_simp
    ring
  · rw [hpe]
    simpa using ha
  · intro s hs
    rw [hpe] at hs
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at hs
    field_simp
    linear_combination hs

/-- Over an algebraically closed field, generic unique simple solvability at `i` forces degree
one in `X i`. Project-local: S3.H, necessity. -/
theorem degreeOf_eq_one_of_genericUniqueSimpleAt [IsAlgClosed K] {P : MvPolynomial σ K} {i : σ}
    (h : GenericUniqueSimpleAt P i) : P.degreeOf i = 1 := by
  obtain ⟨g, hg, hz⟩ := h
  have hV : vertexPolynomial P i ≠ 0 := by
    intro hV
    obtain ⟨z, hgz⟩ := (exists_eval_ne_zero_iff (g := g)).mpr hg
    obtain ⟨r, -, hs, -⟩ := hz z hgz
    apply hs
    simp [vertexSlice, hV]
  have hlc : g * (vertexPolynomial P i).leadingCoeff ≠ 0 :=
    mul_ne_zero hg (Polynomial.leadingCoeff_ne_zero.mpr hV)
  obtain ⟨z, hz'⟩ := (exists_eval_ne_zero_iff (g := g * (vertexPolynomial P i).leadingCoeff)).mpr
    hlc
  rw [map_mul] at hz'
  obtain ⟨r, hr, hs, hu⟩ := hz z (left_ne_zero_of_mul hz')
  rw [← natDegree_vertexSlice P i (right_ne_zero_of_mul hz')]
  exact natDegree_eq_one_of_unique_simple_root hr hs hu

/-- Over any field, degree one in `X i` gives generic unique simple solvability at `i`, with the
leading coefficient as genericity witness. Project-local: S3.H, sufficiency. -/
theorem genericUniqueSimpleAt_of_degreeOf_eq_one {P : MvPolynomial σ K} {i : σ}
    (h : P.degreeOf i = 1) : GenericUniqueSimpleAt P i := by
  have hV : vertexPolynomial P i ≠ 0 := by
    intro hV
    have := natDegree_vertexPolynomial P i
    rw [hV, Polynomial.natDegree_zero, h] at this
    exact absurd this zero_ne_one
  refine ⟨(vertexPolynomial P i).leadingCoeff, Polynomial.leadingCoeff_ne_zero.mpr hV,
    fun z hz ↦ ?_⟩
  exact exists_unique_simple_root_of_natDegree_eq_one ((natDegree_vertexSlice P i hz).trans h)

/-- Over an algebraically closed field, generic unique simple solvability is degree one in every
variable. Project-local: S3.H. -/
theorem genericUniqueSimple_iff [IsAlgClosed K] {P : MvPolynomial σ K} :
    GenericUniqueSimple P ↔ ∀ i, P.degreeOf i = 1 :=
  ⟨fun h i ↦ degreeOf_eq_one_of_genericUniqueSimpleAt (h i),
    fun h i ↦ genericUniqueSimpleAt_of_degreeOf_eq_one (h i)⟩

/-- Over an algebraically closed field, a generically uniquely simply solvable cube polynomial
is multiaffine. Project-local: the S3.H bridge to `PolyMA`. -/
theorem polyMA_of_genericUniqueSimple [IsAlgClosed K] {P : MvPolynomial (Fin 8) K}
    (h : GenericUniqueSimple P) : PolyMA P :=
  fun v ↦ (genericUniqueSimple_iff.mp h v).le

/-- Over `ℚ`, `X₀³ + X₀` is generically uniquely simply solvable at `0` although it has degree
three there: `IsAlgClosed` cannot be dropped. Project-local: S3.H sharpness. -/
theorem genericUniqueSimpleAt_cubic_rat :
    GenericUniqueSimpleAt (X 0 ^ 3 + X 0 : MvPolynomial (Fin 8) ℚ) 0 ∧
      (X 0 ^ 3 + X 0 : MvPolynomial (Fin 8) ℚ).degreeOf 0 = 3 := by
  have hV : vertexPolynomial (X 0 ^ 3 + X 0 : MvPolynomial (Fin 8) ℚ) 0 =
      Polynomial.X ^ 3 + Polynomial.X := by
    simp [vertexPolynomial]
  refine ⟨⟨1, one_ne_zero, fun z _ ↦ ⟨0, ?_, ?_, ?_⟩⟩, ?_⟩
  · simp [vertexSlice, hV]
  · simp [vertexSlice, hV]
  · intro s hs
    simp only [vertexSlice, hV, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X] at hs
    have h1 : s * (s ^ 2 + 1) = 0 := by linear_combination hs
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact h2
    · nlinarith [sq_nonneg s]
  · rw [MvPolynomial.degreeOf_eq_natDegree, ← vertexPolynomial, hV]
    compute_degree!

end UniqueSolve

end IntegrableSystems.CubeType
