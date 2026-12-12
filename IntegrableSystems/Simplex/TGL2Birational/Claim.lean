module

public import IntegrableSystems.Simplex.TGL2Algebraic.Claim
public import IntegrableSystems.Simplex.TGL2Birational.Witness

/-!
# T-GL2-BIR is false: a birational local map on affine 3-space that is not a tetrahedron map

`BirationalClaim K n` states conjecture T-GL2-BIR (`atlas/data/conjectures.json`) for the label
variety `X = 𝔸ⁿ` and polynomial families. Let `A` be a `2 × 2` matrix of polynomials in `n`
variables over `K` with `det A ≠ 0`, and let `R, R' : X³ → X³` be maps such that

* for generic input `q ∈ X³`, a candidate output `q' ∈ X³` solves the original local equation

      A₁₂(u) A₁₃(v) A₂₃(w) = A₂₃(z) A₁₃(y) A₁₂(x)          (q = (x, y, z), q' = (u, v, w))

  exactly when `q' = R q` (one output for generic input);
* for generic output `q' ∈ X³`, a candidate input `q ∈ X³` solves it exactly when `q = R' q'`
  (one input for generic output).

Then the two tetrahedron paths of `R` agree at a generic state in `X⁶`. "Generic" is
`Generically`: outside the zero set of a nonzero polynomial. The two hypotheses say that the
local correspondence is the graph of a birational map `R` with inverse `R'`.

`not_birationalClaim_three`: over every field `K` of characteristic zero,
`BirationalClaim K 3` is false. The family is `A(b, c, d) = [[b + c, b], [c, d]]`, a linear
hyperplane of `2 × 2` matrices (`Family.lean`). Its local map and inverse local map are explicit
rational maps (`localMap`, `invMap`), all blocks are generically invertible, and the
tetrahedron paths differ at a generic state (`Witness.lean`).

Scope. This refutes the conjecture as registered (with `X = 𝔸³` and a polynomial, even linear,
family), over every field of characteristic zero, including algebraically closed ones. It says
nothing about label varieties of dimension one or two, or about positive characteristic.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2Birational

open MvPolynomial Matrix
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic (Generically evalBlock tripleOf stateOf mapTriple
  conjMap eq_conjMap_iff paths_conjMap_iff tripleEquiv tripleEquiv_apply)

section Claim

variable (K : Type*) [Field K] (n : ℕ)

/-- T-GL2-BIR for polynomial families on affine `n`-space: if the original local equation has
generically exactly one output for each input (the map `R`) and generically exactly one input
for each output (the map `R'`), then `R` satisfies the tetrahedron equation at a generic
state. A candidate statement, not a theorem; it is false for `n = 3` in characteristic
zero. -/
def BirationalClaim : Prop :=
  ∀ (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) K))
    (R R' : Triple (Fin n → K) → Triple (Fin n → K)),
    A.det ≠ 0 →
    (Generically fun x : Fin 3 × Fin n → K ↦
      ∀ q' : Triple (Fin n → K),
        LocalEquation (evalBlock A) (tripleOf x) q' ↔ q' = R (tripleOf x)) →
    (Generically fun x : Fin 3 × Fin n → K ↦
      ∀ q : Triple (Fin n → K),
        LocalEquation (evalBlock A) q (tripleOf x) ↔ q = R' (tripleOf x)) →
    Generically fun x : Fin 6 × Fin n → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x)

end Claim

section Refutation

variable {K : Type*} [Field K] {n : ℕ} {L : Type*}

/-- A polynomial family on affine `n`-space whose labels are identified with a set `L`, whose
local equation has generically the unique output `R` and generically the unique input `R'`,
and for which the tetrahedron equation of `R` is not generic, refutes `BirationalClaim K n`. -/
theorem not_birationalClaim_of (e : (Fin n → K) ≃ L)
    (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) K)) (hA : A.det ≠ 0)
    (B : L → Matrix (Fin 2) (Fin 2) K) (hB : ∀ v, evalBlock A v = B (e v))
    (R R' : Triple L → Triple L) (T : (Fin 3 × Fin n → K) → Triple L)
    (S : (Fin 6 × Fin n → K) → State L)
    (hT : ∀ x, mapTriple e (tripleOf x) = T x) (hS : ∀ x, stateOf x = e.symm ∘ S x)
    (hloc : Generically fun x ↦ ∀ q' : Triple L, LocalEquation B (T x) q' ↔ q' = R (T x))
    (hinv : Generically fun x ↦ ∀ q : Triple L, LocalEquation B q (T x) ↔ q = R' (T x))
    (hne : ¬ Generically fun x ↦ leftPath R (S x) = rightPath R (S x)) :
    ¬ BirationalClaim K n := by
  intro h
  have key : ∀ q q' : Triple (Fin n → K), LocalEquation (evalBlock A) q q' ↔
      LocalEquation B (mapTriple e q) (mapTriple e q') := by
    intro q q'
    simp only [LocalEquation, hB, mapTriple]
  refine hne ((h A (conjMap e R) (conjMap e R') hA ?_ ?_).mono fun x hx ↦ ?_)
  · refine hloc.mono fun x hx q' ↦ ?_
    rw [key, eq_conjMap_iff, hT x]
    exact hx _
  · refine hinv.mono fun x hx q ↦ ?_
    rw [key, eq_conjMap_iff, hT x]
    exact hx _
  · rw [hS x] at hx
    exact (paths_conjMap_iff e R (S x)).mp hx

variable (K)

/-- The polynomial family `[[b + c, b], [c, d]]` in the coordinates `b = X 0`, `c = X 1`,
`d = X 2`. -/
noncomputable def polyBlock : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3) K) :=
  !![X 0 + X 1, X 0; X 1, X 2]

variable {K}

theorem polyBlock_det_ne_zero : (polyBlock K).det ≠ 0 := by
  intro h
  have he := congrArg (eval (![1, 0, 1] : Fin 3 → K)) h
  simp [polyBlock, Matrix.det_fin_two] at he

/-- The polynomial family evaluates to `block`. -/
theorem evalBlock_polyBlock (v : Fin 3 → K) : evalBlock (polyBlock K) v = block (tripleEquiv K v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evalBlock, polyBlock, block]

variable (K)

/-- The explicit local map of the family on labels `Fin 3 → K`. -/
def polyMap : Triple (Fin 3 → K) → Triple (Fin 3 → K) := conjMap (tripleEquiv K) localMap

/-- The explicit inverse local map of the family on labels `Fin 3 → K`. -/
def polyInvMap : Triple (Fin 3 → K) → Triple (Fin 3 → K) := conjMap (tripleEquiv K) invMap

variable [CharZero K]

/-- **T-GL2-BIR is false on affine 3-space.** Over every field of characteristic zero the
linear family `[[b + c, b], [c, d]]` has a birational local map: generically one output for
each input and generically one input for each output. The local map fails the tetrahedron
equation at a generic state. -/
theorem not_birationalClaim_three : ¬ BirationalClaim K 3 :=
  not_birationalClaim_of (tripleEquiv K) (polyBlock K) polyBlock_det_ne_zero block
    evalBlock_polyBlock localMap invMap coordTriple coordState (fun _ ↦ rfl)
    (fun x ↦ by
      funext k i
      fin_cases i <;> rfl)
    (generically_local_iff.mono fun _ hx ↦ hx.2.1)
    (generically_inverse_local_iff.mono fun _ hx ↦ hx.2.1)
    (not_generically_tetrahedron K)

/-- The counterexample with every part displayed: a polynomial family with nonzero
determinant, generic uniqueness of the output, generic uniqueness of the input, and a generic
tetrahedron discrepancy. -/
theorem counterexample :
    (polyBlock K).det ≠ 0 ∧
    (Generically fun x : Fin 3 × Fin 3 → K ↦
      ∀ q' : Triple (Fin 3 → K),
        LocalEquation (evalBlock (polyBlock K)) (tripleOf x) q' ↔
          q' = polyMap K (tripleOf x)) ∧
    (Generically fun x : Fin 3 × Fin 3 → K ↦
      ∀ q : Triple (Fin 3 → K),
        LocalEquation (evalBlock (polyBlock K)) q (tripleOf x) ↔
          q = polyInvMap K (tripleOf x)) ∧
    (Generically fun x : Fin 6 × Fin 3 → K ↦
      leftPath (polyMap K) (stateOf x) ≠ rightPath (polyMap K) (stateOf x)) := by
  have key : ∀ q q' : Triple (Fin 3 → K), LocalEquation (evalBlock (polyBlock K)) q q' ↔
      LocalEquation block (mapTriple (tripleEquiv K) q) (mapTriple (tripleEquiv K) q') := by
    intro q q'
    simp only [LocalEquation, evalBlock_polyBlock, mapTriple]
  have hS : ∀ x : Fin 6 × Fin 3 → K, stateOf x = (tripleEquiv K).symm ∘ coordState x := by
    intro x
    funext k i
    fin_cases i <;> rfl
  refine ⟨polyBlock_det_ne_zero, ?_, ?_, ?_⟩
  · refine generically_local_iff.mono fun x hx q' ↦ ?_
    rw [key, polyMap, eq_conjMap_iff]
    exact hx.2.1 _
  · refine generically_inverse_local_iff.mono fun x hx q ↦ ?_
    rw [key, polyInvMap, eq_conjMap_iff]
    exact hx.2.1 _
  · refine (generically_discrepancy K).mono fun x hx he ↦ hx.2 ?_
    rw [hS x] at he
    exact (paths_conjMap_iff (tripleEquiv K) _ (coordState x)).mp he

end Refutation

end IntegrableSystems.Simplex.TGL2Birational
