module

public import IntegrableSystems.Simplex.TGL2Algebraic.TriangularGeneric
public import IntegrableSystems.Simplex.TGL2Algebraic.HypersurfaceWitness

/-!
# T-GL2-ALG is false for polynomial families on the affine plane and on affine 3-space

`AlgebraicClaim K n` states conjecture T-GL2-ALG (`atlas/data/conjectures.json`) for the label
variety `X = 𝔸ⁿ` and polynomial families: let `A` be a `2 × 2` matrix of polynomials in `n`
variables over `K` with `det A ≠ 0`, and let `R : X³ → X³` be a map such that for generic input
`q ∈ X³` the original local equation

    A₁₂(u) A₁₃(v) A₂₃(w) = A₂₃(z) A₁₃(y) A₁₂(x)

holds for a candidate output `q' = (u, v, w) ∈ X³` exactly when `q' = R q`. Then the two
tetrahedron paths of `R` agree at a generic state in `X⁶`. "Generic" is `Generically`:
outside the zero set of a nonzero polynomial.

For every field `K` of characteristic zero:

* `not_algebraicClaim_two`: `AlgebraicClaim K 2` is false. The family is
  `A(a, d) = [[a, a - 1], [0, d]]` (`TriangularSlice.lean`).
* `not_algebraicClaim_three`: `AlgebraicClaim K 3` is false. The family is
  `A(a, c, d) = [[a, a - 1], [c, d]]`, a hypersurface of `GL₂` that lies in no Borel subgroup
  (`HypersurfaceSlice.lean`).

In both cases `R` is an explicit rational map, transported from tuples to `Fin n → K`.

Scope. This refutes the conjecture as registered, already for affine-linear families and over
algebraically closed fields of characteristic zero. It says nothing about label varieties of
dimension one, about positive characteristic, or about the unrestricted all-input statement
T-GL2 (refuted separately in `TGL2CharZero`) and the finite statement T-GL2-FIN.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2Algebraic

open MvPolynomial Matrix
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge

section Claim

variable {K : Type*} [Field K] {n : ℕ}

/-- The value of a polynomial `2 × 2` block at a label of affine `n`-space. -/
noncomputable def evalBlock (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) K))
    (p : Fin n → K) : Matrix (Fin 2) (Fin 2) K :=
  A.map (eval p)

/-- The input triple with coordinates `x`. -/
def tripleOf (x : Fin 3 × Fin n → K) : Triple (Fin n → K) :=
  (fun i ↦ x (0, i), fun i ↦ x (1, i), fun i ↦ x (2, i))

/-- The state with coordinates `x`. -/
def stateOf (x : Fin 6 × Fin n → K) : State (Fin n → K) := fun k i ↦ x (k, i)

variable (K n) in
/-- T-GL2-ALG for polynomial families on affine `n`-space: generic uniqueness of the solution
of the original local equation implies the tetrahedron equation at a generic state.
A candidate statement, not a theorem; it is false for `n = 2` and `n = 3` in characteristic
zero. -/
def AlgebraicClaim : Prop :=
  ∀ (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) K))
    (R : Triple (Fin n → K) → Triple (Fin n → K)),
    A.det ≠ 0 →
    (Generically fun x : Fin 3 × Fin n → K ↦
      ∀ q' : Triple (Fin n → K),
        LocalEquation (evalBlock A) (tripleOf x) q' ↔ q' = R (tripleOf x)) →
    Generically fun x : Fin 6 × Fin n → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x)

end Claim

section Transfer

variable {X Y : Type*}

/-- Apply a map to the three labels of a triple. -/
def mapTriple (f : Y → X) (q : Triple Y) : Triple X := (f q.1, f q.2.1, f q.2.2)

/-- Transport a local map along a bijection of label sets. -/
def conjMap (e : Y ≃ X) (R : Triple X → Triple X) (q : Triple Y) : Triple Y :=
  mapTriple e.symm (R (mapTriple e q))

theorem eq_conjMap_iff (e : Y ≃ X) (R : Triple X → Triple X) (q q' : Triple Y) :
    q' = conjMap e R q ↔ mapTriple e q' = R (mapTriple e q) := by
  constructor
  · rintro rfl
    simp [conjMap, mapTriple]
  · intro h
    rw [conjMap, ← h]
    simp [mapTriple]

theorem onTriple_conjMap (e : Y ≃ X) (R : Triple X → Triple X) (i j k : Fin 6)
    (t : State X) :
    onTriple (conjMap e R) i j k (e.symm ∘ t) = e.symm ∘ onTriple R i j k t := by
  simp only [onTriple, readTriple, Function.comp_update, Function.comp_apply, conjMap,
    mapTriple, Equiv.apply_symm_apply]

theorem leftPath_conjMap (e : Y ≃ X) (R : Triple X → Triple X) (t : State X) :
    leftPath (conjMap e R) (e.symm ∘ t) = e.symm ∘ leftPath R t := by
  simp only [leftPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple_conjMap]

theorem rightPath_conjMap (e : Y ≃ X) (R : Triple X → Triple X) (t : State X) :
    rightPath (conjMap e R) (e.symm ∘ t) = e.symm ∘ rightPath R t := by
  simp only [rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple_conjMap]

/-- The transported map satisfies the tetrahedron equation at a transported state exactly
when the original map does at the original state. -/
theorem paths_conjMap_iff (e : Y ≃ X) (R : Triple X → Triple X) (t : State X) :
    leftPath (conjMap e R) (e.symm ∘ t) = rightPath (conjMap e R) (e.symm ∘ t) ↔
      leftPath R t = rightPath R t := by
  rw [leftPath_conjMap, rightPath_conjMap]
  exact ⟨fun h ↦ funext fun k ↦ e.symm.injective (congrFun h k), fun h ↦ by rw [h]⟩

end Transfer

section Refutation

variable {K : Type*} [Field K] {n : ℕ} {L : Type*}

/-- A polynomial family on affine `n`-space whose labels are identified with a set `L`, whose
local equation has generically the unique solution `R`, and for which the tetrahedron equation
of `R` is not generic, refutes `AlgebraicClaim K n`. -/
theorem not_algebraicClaim_of (e : (Fin n → K) ≃ L)
    (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) K)) (hA : A.det ≠ 0)
    (B : L → Matrix (Fin 2) (Fin 2) K) (hB : ∀ v, evalBlock A v = B (e v))
    (R : Triple L → Triple L) (T : (Fin 3 × Fin n → K) → Triple L)
    (S : (Fin 6 × Fin n → K) → State L)
    (hT : ∀ x, mapTriple e (tripleOf x) = T x) (hS : ∀ x, stateOf x = e.symm ∘ S x)
    (hloc : Generically fun x ↦ ∀ q' : Triple L, LocalEquation B (T x) q' ↔ q' = R (T x))
    (hne : ¬ Generically fun x ↦ leftPath R (S x) = rightPath R (S x)) :
    ¬ AlgebraicClaim K n := by
  intro h
  refine hne ((h A (conjMap e R) hA ?_).mono fun x hx ↦ ?_)
  · refine hloc.mono fun x hx q' ↦ ?_
    have key : LocalEquation (evalBlock A) (tripleOf x) q' ↔
        LocalEquation B (mapTriple e (tripleOf x)) (mapTriple e q') := by
      simp only [LocalEquation, hB, mapTriple]
    rw [key, eq_conjMap_iff, hT x]
    exact hx _
  · rw [hS x] at hx
    exact (paths_conjMap_iff e R (S x)).mp hx

variable (K)

/-- Labels of the affine plane as pairs. -/
def pairEquiv : (Fin 2 → K) ≃ K × K where
  toFun v := (v 0, v 1)
  invFun p := ![p.1, p.2]
  left_inv v := by
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl

/-- Labels of affine 3-space as triples. -/
def tripleEquiv : (Fin 3 → K) ≃ K × K × K where
  toFun v := (v 0, v 1, v 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv v := by
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl

/-- The polynomial family `[[a, a - 1], [0, d]]` in the coordinates `a = X 0`, `d = X 1`. -/
noncomputable def planeBlock : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) K) :=
  !![X 0, X 0 - 1; 0, X 1]

/-- The polynomial family `[[a, a - 1], [c, d]]` in the coordinates `a = X 0`, `c = X 1`,
`d = X 2`. -/
noncomputable def spaceBlock : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3) K) :=
  !![X 0, X 0 - 1; X 1, X 2]

variable {K}

omit [Field K] in
@[simp] theorem pairEquiv_apply (v : Fin 2 → K) : pairEquiv K v = (v 0, v 1) := rfl

omit [Field K] in
@[simp] theorem tripleEquiv_apply (v : Fin 3 → K) : tripleEquiv K v = (v 0, v 1, v 2) := rfl

theorem planeBlock_det_ne_zero : (planeBlock K).det ≠ 0 := by
  simp [planeBlock, Matrix.det_fin_two]

theorem spaceBlock_det_ne_zero : (spaceBlock K).det ≠ 0 := by
  intro h
  have he := congrArg (eval (![1, 0, 1] : Fin 3 → K)) h
  simp [spaceBlock, Matrix.det_fin_two] at he

/-- The plane family evaluates to the block of `TriangularSlice.lean` with `γ = -1`. -/
theorem evalBlock_planeBlock (v : Fin 2 → K) :
    evalBlock (planeBlock K) v = block (-1) (pairEquiv K v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evalBlock, planeBlock, block]

/-- The space family evaluates to the block of `HypersurfaceSlice.lean` with `γ = -1`. -/
theorem evalBlock_spaceBlock (v : Fin 3 → K) :
    evalBlock (spaceBlock K) v = Hypersurface.block (-1) (tripleEquiv K v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evalBlock, spaceBlock, Hypersurface.block]

variable (K)

/-- The explicit local map of the plane family on labels `Fin 2 → K`. -/
def planeMap : Triple (Fin 2 → K) → Triple (Fin 2 → K) :=
  conjMap (pairEquiv K) (localMap (-1))

/-- The explicit local map of the space family on labels `Fin 3 → K`. -/
def spaceMap : Triple (Fin 3 → K) → Triple (Fin 3 → K) :=
  conjMap (tripleEquiv K) (Hypersurface.localMap (-1))

variable [CharZero K]

/-- **T-GL2-ALG is false on the affine plane.** Over every field of characteristic zero the
polynomial family `[[a, a - 1], [0, d]]` has a generically unique local solution, and the
resulting rational map fails the tetrahedron equation at a generic state. -/
theorem not_algebraicClaim_two : ¬ AlgebraicClaim K 2 :=
  not_algebraicClaim_of (pairEquiv K) (planeBlock K) planeBlock_det_ne_zero (block (-1))
    evalBlock_planeBlock (localMap (-1)) pairTriple pairState (fun _ ↦ rfl)
    (fun x ↦ by
      funext k i
      fin_cases i <;> rfl)
    ((generically_local_iff (K := K) (γ := -1) (neg_ne_zero.mpr one_ne_zero)).mono
      fun _ hx ↦ hx.2.1)
    (not_generically_tetrahedron K)

/-- **T-GL2-ALG is false on affine 3-space.** Over every field of characteristic zero the
polynomial family `[[a, a - 1], [c, d]]` has a generically unique local solution, and the
resulting rational map fails the tetrahedron equation at a generic state. -/
theorem not_algebraicClaim_three : ¬ AlgebraicClaim K 3 :=
  not_algebraicClaim_of (tripleEquiv K) (spaceBlock K) spaceBlock_det_ne_zero
    (Hypersurface.block (-1)) evalBlock_spaceBlock (Hypersurface.localMap (-1))
    Hypersurface.coordTriple Hypersurface.coordState (fun _ ↦ rfl)
    (fun x ↦ by
      funext k i
      fin_cases i <;> rfl)
    ((Hypersurface.generically_local_iff (K := K) (γ := -1)
      (neg_ne_zero.mpr one_ne_zero)).mono fun _ hx ↦ hx.2.1)
    (Hypersurface.not_generically_tetrahedron K)

/-- The plane counterexample with every part displayed: a polynomial family with nonzero
determinant, generic local uniqueness, and a generic tetrahedron discrepancy. -/
theorem counterexample_two :
    (planeBlock K).det ≠ 0 ∧
    (Generically fun x : Fin 3 × Fin 2 → K ↦
      ∀ q' : Triple (Fin 2 → K),
        LocalEquation (evalBlock (planeBlock K)) (tripleOf x) q' ↔
          q' = planeMap K (tripleOf x)) ∧
    (Generically fun x : Fin 6 × Fin 2 → K ↦
      leftPath (planeMap K) (stateOf x) ≠ rightPath (planeMap K) (stateOf x)) := by
  have hS : ∀ x : Fin 6 × Fin 2 → K, stateOf x = (pairEquiv K).symm ∘ pairState x := by
    intro x
    funext k i
    fin_cases i <;> rfl
  refine ⟨planeBlock_det_ne_zero, ?_, ?_⟩
  · refine (generically_local_iff (K := K) (γ := -1) (neg_ne_zero.mpr one_ne_zero)).mono
      fun x hx q' ↦ ?_
    have key : LocalEquation (evalBlock (planeBlock K)) (tripleOf x) q' ↔
        LocalEquation (block (-1 : K)) (mapTriple (pairEquiv K) (tripleOf x))
          (mapTriple (pairEquiv K) q') := by
      simp only [LocalEquation, evalBlock_planeBlock, mapTriple]
    rw [key, planeMap, eq_conjMap_iff]
    exact hx.2.1 _
  · refine (generically_discrepancy K).mono fun x hx he ↦ hx.2 ?_
    rw [hS x] at he
    exact (paths_conjMap_iff (pairEquiv K) _ (pairState x)).mp he

/-- The space counterexample with every part displayed: a polynomial family with nonzero
determinant, generic local uniqueness, and a generic tetrahedron discrepancy. -/
theorem counterexample_three :
    (spaceBlock K).det ≠ 0 ∧
    (Generically fun x : Fin 3 × Fin 3 → K ↦
      ∀ q' : Triple (Fin 3 → K),
        LocalEquation (evalBlock (spaceBlock K)) (tripleOf x) q' ↔
          q' = spaceMap K (tripleOf x)) ∧
    (Generically fun x : Fin 6 × Fin 3 → K ↦
      leftPath (spaceMap K) (stateOf x) ≠ rightPath (spaceMap K) (stateOf x)) := by
  have hS : ∀ x : Fin 6 × Fin 3 → K,
      stateOf x = (tripleEquiv K).symm ∘ Hypersurface.coordState x := by
    intro x
    funext k i
    fin_cases i <;> rfl
  refine ⟨spaceBlock_det_ne_zero, ?_, ?_⟩
  · refine (Hypersurface.generically_local_iff (K := K) (γ := -1)
      (neg_ne_zero.mpr one_ne_zero)).mono fun x hx q' ↦ ?_
    have key : LocalEquation (evalBlock (spaceBlock K)) (tripleOf x) q' ↔
        LocalEquation (Hypersurface.block (-1 : K)) (mapTriple (tripleEquiv K) (tripleOf x))
          (mapTriple (tripleEquiv K) q') := by
      simp only [LocalEquation, evalBlock_spaceBlock, mapTriple]
    rw [key, spaceMap, eq_conjMap_iff]
    exact hx.2.1 _
  · refine (Hypersurface.generically_discrepancy K).mono fun x hx he ↦ hx.2 ?_
    rw [hS x] at he
    exact (paths_conjMap_iff (tripleEquiv K) _ (Hypersurface.coordState x)).mp he

end Refutation

end IntegrableSystems.Simplex.TGL2Algebraic
