module

public import IntegrableSystems.Simplex.TGL2Algebraic.Claim
public import IntegrableSystems.Simplex.GaugeFourSimplex.Witness

/-!
# S-GAUGE at N = 4: a birational local tetrahedron map that is not a 4-simplex map

`FourSimplexBirationalClaim K n` is the statement refuted by S-GAUGE at `N = 4`
(`atlas/data/conjectures.json`), in the style of `TGL2Birational.BirationalClaim`, for the
label variety `X = 𝔸ⁿ` and polynomial `3 × 3` families. Let `A` be a `3 × 3` matrix of
polynomials in `n` variables over `K` with `det A ≠ 0`, and let `R, R' : X⁴ → X⁴` be maps such
that

* for generic input `q ∈ X⁴`, a candidate output `q' ∈ X⁴` solves the local tetrahedron
  equation (Chirkov–Konstantinou-Rizos, arXiv:2403.17070, eq. (5))

      A₁₂₃(u) A₁₄₅(v) A₂₄₆(w) A₃₅₆(r) = A₃₅₆(t) A₂₄₆(z) A₁₄₅(y) A₁₂₃(x)

  (`q = (x, y, z, t)`, `q' = (u, v, w, r)`, `6 × 6` matrices) exactly when `q' = R q`;
* for generic output `q' ∈ X⁴`, a candidate input `q ∈ X⁴` solves it exactly when `q = R' q'`.

Then the two paths of the functional 4-simplex equation of `R` (`FourSimplex.lean`, supports
`(1234), (1567), (2589), (368,10), (479,10)`) agree at a generic state in `X¹⁰`.

`not_fourSimplexBirationalClaim_three`: over every field `K` of characteristic zero,
`FourSimplexBirationalClaim K 3` is false. The family is
`A(b, c, d) = [[b + c, b, 0], [c, d, 0], [0, 0, 1]]` (`Family.lean`).

Scope. This proves the N = 4 case of S-GAUGE as registered (a shared invertible family, here
affine-linear on `𝔸³`, with unique output for generic input and unique input for generic
output, whose local map fails the 4-simplex equation generically). The family is reducible:
its local map is the suspension `(x, y, z, t) ↦ (R₃(x, y, z), t)` of the N = 3
counterexample `R₃` of `TGL2Birational`, and the 4-simplex discrepancy is the tetrahedron
discrepancy of `R₃` on six of the ten slots. Nothing is claimed about families whose local
map couples all four labels, about other label dimensions, or about positive characteristic.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeFourSimplex

open MvPolynomial Matrix
open IntegrableSystems.Simplex.TGL2Algebraic (Generically tripleEquiv tripleEquiv_apply)
open IntegrableSystems.Simplex.TGL2Birational (Label)

section Claim

variable {K : Type*} [Field K] {n : ℕ}

/-- The value of a polynomial `3 × 3` block at a label of affine `n`-space. -/
noncomputable def evalBlock3 (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K))
    (p : Fin n → K) : Matrix (Fin 3) (Fin 3) K :=
  A.map (eval p)

/-- The quadruple with coordinates `x`. -/
def quadOf (x : Fin 4 × Fin n → K) : Quadruple (Fin n → K) :=
  (fun i ↦ x (0, i), fun i ↦ x (1, i), fun i ↦ x (2, i), fun i ↦ x (3, i))

/-- The ten-label state with coordinates `x`. -/
def stateOf (x : Fin 10 × Fin n → K) : FourSimplex.State (Fin n → K) := fun k i ↦ x (k, i)

variable (K n) in
/-- S-GAUGE's negation at `N = 4` for polynomial `3 × 3` families on affine `n`-space: if the
local tetrahedron equation has generically exactly one output for each input (the map `R`)
and generically exactly one input for each output (the map `R'`), then `R` satisfies the
functional 4-simplex equation at a generic state. A candidate statement, not a theorem; it is
false for `n = 3` in characteristic zero. -/
def FourSimplexBirationalClaim : Prop :=
  ∀ (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K))
    (R R' : Quadruple (Fin n → K) → Quadruple (Fin n → K)),
    A.det ≠ 0 →
    (Generically fun x : Fin 4 × Fin n → K ↦
      ∀ q' : Quadruple (Fin n → K),
        LocalEquation4 (evalBlock3 A) (quadOf x) q' ↔ q' = R (quadOf x)) →
    (Generically fun x : Fin 4 × Fin n → K ↦
      ∀ q : Quadruple (Fin n → K),
        LocalEquation4 (evalBlock3 A) q (quadOf x) ↔ q = R' (quadOf x)) →
    Generically fun x : Fin 10 × Fin n → K ↦
      FourSimplex.leftPath R (stateOf x) = FourSimplex.rightPath R (stateOf x)

end Claim

section Transfer

variable {X Y : Type*}

/-- Apply a map to the four labels of a quadruple. -/
def mapQuad (f : Y → X) (q : Quadruple Y) : Quadruple X :=
  (f q.1, f q.2.1, f q.2.2.1, f q.2.2.2)

/-- Transport a local map along a bijection of label sets. -/
def conjMap4 (e : Y ≃ X) (R : Quadruple X → Quadruple X) (q : Quadruple Y) : Quadruple Y :=
  mapQuad e.symm (R (mapQuad e q))

theorem eq_conjMap4_iff (e : Y ≃ X) (R : Quadruple X → Quadruple X) (q q' : Quadruple Y) :
    q' = conjMap4 e R q ↔ mapQuad e q' = R (mapQuad e q) := by
  constructor
  · rintro rfl
    simp [conjMap4, mapQuad]
  · intro h
    rw [conjMap4, ← h]
    simp [mapQuad]

theorem onQuadruple_conjMap4 (e : Y ≃ X) (R : Quadruple X → Quadruple X) (i j k l : Fin 10)
    (t : FourSimplex.State X) :
    onQuadruple (conjMap4 e R) i j k l (e.symm ∘ t) = e.symm ∘ onQuadruple R i j k l t := by
  simp only [onQuadruple, readQuadruple, Function.comp_update, Function.comp_apply, conjMap4,
    mapQuad, Equiv.apply_symm_apply]

theorem leftPath_conjMap4 (e : Y ≃ X) (R : Quadruple X → Quadruple X) (t : FourSimplex.State X) :
    FourSimplex.leftPath (conjMap4 e R) (e.symm ∘ t) = e.symm ∘ FourSimplex.leftPath R t := by
  simp only [FourSimplex.leftPath, FourSimplex.stepA, FourSimplex.stepB, FourSimplex.stepC,
    FourSimplex.stepD, FourSimplex.stepE, onQuadruple_conjMap4]

theorem rightPath_conjMap4 (e : Y ≃ X) (R : Quadruple X → Quadruple X)
    (t : FourSimplex.State X) :
    FourSimplex.rightPath (conjMap4 e R) (e.symm ∘ t) = e.symm ∘ FourSimplex.rightPath R t := by
  simp only [FourSimplex.rightPath, FourSimplex.stepA, FourSimplex.stepB, FourSimplex.stepC,
    FourSimplex.stepD, FourSimplex.stepE, onQuadruple_conjMap4]

/-- The transported map satisfies the 4-simplex equation at a transported state exactly when
the original map does at the original state. -/
theorem paths_conjMap4_iff (e : Y ≃ X) (R : Quadruple X → Quadruple X)
    (t : FourSimplex.State X) :
    FourSimplex.leftPath (conjMap4 e R) (e.symm ∘ t) =
        FourSimplex.rightPath (conjMap4 e R) (e.symm ∘ t) ↔
      FourSimplex.leftPath R t = FourSimplex.rightPath R t := by
  rw [leftPath_conjMap4, rightPath_conjMap4]
  exact ⟨fun h ↦ funext fun k ↦ e.symm.injective (congrFun h k), fun h ↦ by rw [h]⟩

end Transfer

section Refutation

variable {K : Type*} [Field K] {n : ℕ} {L : Type*}

/-- A polynomial `3 × 3` family on affine `n`-space whose labels are identified with a set `L`,
whose local tetrahedron equation has generically the unique output `R` and generically the
unique input `R'`, and for which the 4-simplex equation of `R` is not generic, refutes
`FourSimplexBirationalClaim K n`. -/
theorem not_fourSimplexBirationalClaim_of (e : (Fin n → K) ≃ L)
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K)) (hA : A.det ≠ 0)
    (B : L → Matrix (Fin 3) (Fin 3) K) (hB : ∀ v, evalBlock3 A v = B (e v))
    (R R' : Quadruple L → Quadruple L) (T : (Fin 4 × Fin n → K) → Quadruple L)
    (S : (Fin 10 × Fin n → K) → FourSimplex.State L)
    (hT : ∀ x, mapQuad e (quadOf x) = T x) (hS : ∀ x, stateOf x = e.symm ∘ S x)
    (hloc : Generically fun x ↦ ∀ q' : Quadruple L, LocalEquation4 B (T x) q' ↔ q' = R (T x))
    (hinv : Generically fun x ↦ ∀ q : Quadruple L, LocalEquation4 B q (T x) ↔ q = R' (T x))
    (hne : ¬ Generically fun x ↦ FourSimplex.leftPath R (S x) = FourSimplex.rightPath R (S x)) :
    ¬ FourSimplexBirationalClaim K n := by
  intro h
  have key : ∀ q q' : Quadruple (Fin n → K), LocalEquation4 (evalBlock3 A) q q' ↔
      LocalEquation4 B (mapQuad e q) (mapQuad e q') := by
    intro q q'
    simp only [LocalEquation4, TrackT.LocalTetrahedron3x3.LocalEquation, hB, mapQuad]
  refine hne ((h A (conjMap4 e R) (conjMap4 e R') hA ?_ ?_).mono fun x hx ↦ ?_)
  · refine hloc.mono fun x hx q' ↦ ?_
    rw [key, eq_conjMap4_iff, hT x]
    exact hx _
  · refine hinv.mono fun x hx q ↦ ?_
    rw [key, eq_conjMap4_iff, hT x]
    exact hx _
  · rw [hS x] at hx
    exact (paths_conjMap4_iff e R (S x)).mp hx

variable (K)

/-- The polynomial family `[[b + c, b, 0], [c, d, 0], [0, 0, 1]]` in the coordinates
`b = X 0`, `c = X 1`, `d = X 2`. -/
noncomputable def polyBlock3 : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) K) :=
  !![X 0 + X 1, X 0, 0; X 1, X 2, 0; 0, 0, 1]

variable {K}

theorem polyBlock3_det_ne_zero : (polyBlock3 K).det ≠ 0 := by
  intro h
  have he := congrArg (eval (![1, 0, 1] : Fin 3 → K)) h
  simp [polyBlock3, Matrix.det_fin_three] at he

/-- The polynomial family evaluates to `block3`. -/
theorem evalBlock3_polyBlock3 (v : Fin 3 → K) :
    evalBlock3 (polyBlock3 K) v = block3 (tripleEquiv K v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evalBlock3, polyBlock3, block3]

variable (K)

/-- The explicit local map of the family on labels `Fin 3 → K`. -/
def polyMap : Quadruple (Fin 3 → K) → Quadruple (Fin 3 → K) :=
  conjMap4 (tripleEquiv K) localMap

/-- The explicit inverse local map of the family on labels `Fin 3 → K`. -/
def polyInvMap : Quadruple (Fin 3 → K) → Quadruple (Fin 3 → K) :=
  conjMap4 (tripleEquiv K) invMap

omit [Field K] in
theorem stateOf_eq (x : Fin 10 × Fin 3 → K) :
    stateOf x = (tripleEquiv K).symm ∘ coordState K x := by
  funext k i
  fin_cases i <;> rfl

variable [CharZero K]

/-- **S-GAUGE at N = 4.** Over every field of characteristic zero the linear family
`[[b + c, b, 0], [c, d, 0], [0, 0, 1]]` has a birational local tetrahedron map: generically one
output for each input and generically one input for each output. The local map fails the
functional 4-simplex equation at a generic state. -/
theorem not_fourSimplexBirationalClaim_three : ¬ FourSimplexBirationalClaim K 3 :=
  not_fourSimplexBirationalClaim_of (tripleEquiv K) (polyBlock3 K) polyBlock3_det_ne_zero block3
    evalBlock3_polyBlock3 localMap invMap coordQuad (coordState K) (fun _ ↦ rfl) (stateOf_eq K)
    (generically_local_iff.mono fun _ hx ↦ hx.2.1)
    (generically_inverse_local_iff.mono fun _ hx ↦ hx.2.1)
    (not_generically_fourSimplex K)

/-- The counterexample with every part displayed: a polynomial `3 × 3` family with nonzero
determinant, generic uniqueness of the output, generic uniqueness of the input, and a generic
4-simplex discrepancy. -/
theorem counterexample :
    (polyBlock3 K).det ≠ 0 ∧
    (Generically fun x : Fin 4 × Fin 3 → K ↦
      ∀ q' : Quadruple (Fin 3 → K),
        LocalEquation4 (evalBlock3 (polyBlock3 K)) (quadOf x) q' ↔
          q' = polyMap K (quadOf x)) ∧
    (Generically fun x : Fin 4 × Fin 3 → K ↦
      ∀ q : Quadruple (Fin 3 → K),
        LocalEquation4 (evalBlock3 (polyBlock3 K)) q (quadOf x) ↔
          q = polyInvMap K (quadOf x)) ∧
    (Generically fun x : Fin 10 × Fin 3 → K ↦
      FourSimplex.leftPath (polyMap K) (stateOf x) ≠
        FourSimplex.rightPath (polyMap K) (stateOf x)) := by
  have key : ∀ q q' : Quadruple (Fin 3 → K), LocalEquation4 (evalBlock3 (polyBlock3 K)) q q' ↔
      LocalEquation4 block3 (mapQuad (tripleEquiv K) q) (mapQuad (tripleEquiv K) q') := by
    intro q q'
    simp only [LocalEquation4, TrackT.LocalTetrahedron3x3.LocalEquation, evalBlock3_polyBlock3,
      mapQuad]
  refine ⟨polyBlock3_det_ne_zero, ?_, ?_, ?_⟩
  · refine generically_local_iff.mono fun x hx q' ↦ ?_
    rw [key, polyMap, eq_conjMap4_iff]
    exact hx.2.1 _
  · refine generically_inverse_local_iff.mono fun x hx q ↦ ?_
    rw [key, polyInvMap, eq_conjMap4_iff]
    exact hx.2.1 _
  · refine (generically_discrepancy K).mono fun x hx he ↦ hx.2 ?_
    rw [stateOf_eq K x] at he
    exact (paths_conjMap4_iff (tripleEquiv K) _ (coordState K x)).mp he

end Refutation

end IntegrableSystems.Simplex.GaugeFourSimplex
