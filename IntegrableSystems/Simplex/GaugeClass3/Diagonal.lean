module

public import IntegrableSystems.Simplex.GaugeClass3.DiagonalAux
public import IntegrableSystems.Simplex.TGL2BirCurveFinal.Main

/-!
# Diagonal polynomial curve families are never birational

Let `K` be an algebraically closed field of characteristic zero and `A(t) = diag(a(t), d(t))` a
diagonal polynomial family on the affine line with `det A = a d ≠ 0`. A diagonal family is right-
and left-non-rigid at every label (`A(y) = A(x) · diag(a(y)/a(x), d(y)/d(x))`), so it must be
excluded from statements that derive the tetrahedron equation from rigidity.

`false_of_diag`: no map `R` is the generically unique output of the original local equation of a
diagonal family. So no diagonal family satisfies the hypotheses of
`TGL2Birational.BirationalClaim K 1`; the first hypothesis (`hloc`) alone is contradictory.

For diagonal blocks the local equation `A₁₂(u) A₁₃(v) A₂₃(w) = A₂₃(z) A₁₃(y) A₁₂(x)` is

    a(u) a(v) = a(x) a(y),   a(w) d(u) = a(z) d(x),   d(v) d(w) = d(y) d(z)

(`localEquation_diag`), and the input `(x, y, z)` solves it. `exists_collision` gives, for every
nonzero polynomial `D`, an input `pt` with `D(pt) ≠ 0` and a second solution `q ≠ pt`:

* `a` constant: `(x, v, w)` with `v ≠ y` and `d(v) d(w) = d(y) d(z)` (`exists_eval_mul_eq`);
* `d` constant, `a` not: `(u, v, z)` with `u ≠ x` and `a(u) a(v) = a(x) a(y)`;
* `a` and `d` nonconstant: `Diagonal.exists_second_solution` (`DiagonalAux.lean`), by the degrees
  of the three products for a monomial order, Galois theory over `K(x, y, z)` and the
  Nullstellensatz. No bound on the degrees of `a` and `d` is needed.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass3

open MvPolynomial Matrix
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic (Generically tripleOf evalBlock mapTriple)
open IntegrableSystems.Simplex.TGL2BirCurveGeneric.Classification (curveBlock)
open IntegrableSystems.Simplex.TGL2BirCurveClass (toPoly UniqueAt)

variable {K : Type*} [Field K]

/-- The local equation of the diagonal family `diag(a, d)` is the three diagonal entries. -/
theorem localEquation_diag (a d : Polynomial K) {x y z u v w : K}
    (e1 : a.eval u * a.eval v = a.eval x * a.eval y)
    (e2 : a.eval w * d.eval u = a.eval z * d.eval x)
    (e3 : d.eval v * d.eval w = d.eval y * d.eval z) :
    LocalEquation (curveBlock a 0 0 d) (x, y, z) (u, v, w) := by
  unfold LocalEquation
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [emb12, emb13, emb23, curveBlock, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    first | linear_combination e1 | linear_combination e2 | linear_combination e3

section Collision

variable [IsAlgClosed K]

/-- For a nonzero polynomial `d` over an algebraically closed field and `y, z ∈ K` there are
`v ≠ y` and `w` with `d(v) d(w) = d(y) d(z)`. -/
theorem exists_eval_mul_eq {d : Polynomial K} (hd : d ≠ 0) (y z : K) :
    ∃ v w : K, v ≠ y ∧ d.eval v * d.eval w = d.eval y * d.eval z := by
  classical
  by_cases hdeg : d.natDegree = 0
  · obtain ⟨δ, rfl⟩ : ∃ δ, d = Polynomial.C δ := ⟨_, Polynomial.eq_C_of_natDegree_eq_zero hdeg⟩
    obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset ({y} : Finset K)
    exact ⟨v, z, fun h ↦ hv (by simp [h]), by simp⟩
  · obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset (insert y d.roots.toFinset)
    rw [Finset.mem_insert, not_or, Multiset.mem_toFinset, Polynomial.mem_roots hd] at hv
    have hv0 : d.eval v ≠ 0 := hv.2
    have hpos : 0 < d.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)
    have hdegP : (d * Polynomial.C (d.eval v) - Polynomial.C (d.eval y * d.eval z)).degree ≠ 0 := by
      have h1 : (d * Polynomial.C (d.eval v)).degree = d.degree := Polynomial.degree_mul_C hv0
      rw [Polynomial.degree_sub_C (h1 ▸ hpos), h1]
      exact hpos.ne'
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_root _ hdegP
    refine ⟨v, w, hv.1, ?_⟩
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_C, sub_eq_zero] at hw
    rw [mul_comm, hw]

variable [CharZero K]

/-- **A second solution at a generic input.** For nonzero `a, d ∈ K[t]` over an algebraically
closed field of characteristic zero and every nonzero polynomial `D` in three variables, there
are an input `pt ∈ K³` with `D(pt) ≠ 0` and `q ≠ pt` with the same three products
`a(·) a(·)`, `a(·) d(·)`, `d(·) d(·)`. -/
theorem exists_collision {a d : Polynomial K} (ha : a ≠ 0) (hd : d ≠ 0)
    {D : MvPolynomial (Fin 3) K} (hD : D ≠ 0) :
    ∃ pt q : Fin 3 → K, eval pt D ≠ 0 ∧ q ≠ pt ∧
      a.eval (q 0) * a.eval (q 1) = a.eval (pt 0) * a.eval (pt 1) ∧
      a.eval (q 2) * d.eval (q 0) = a.eval (pt 2) * d.eval (pt 0) ∧
      d.eval (q 1) * d.eval (q 2) = d.eval (pt 1) * d.eval (pt 2) := by
  by_cases hp : a.natDegree = 0
  · -- `a` constant
    obtain ⟨α, rfl⟩ : ∃ α, a = Polynomial.C α := ⟨_, Polynomial.eq_C_of_natDegree_eq_zero hp⟩
    obtain ⟨pt, hpt⟩ : ∃ pt, eval pt D ≠ 0 := by
      by_contra h
      exact hD (MvPolynomial.funext fun pt ↦ by
        rw [map_zero]
        exact not_not.mp fun h' ↦ h ⟨pt, h'⟩)
    obtain ⟨v, w, hv, hvw⟩ := exists_eval_mul_eq hd (pt 1) (pt 2)
    refine ⟨pt, ![pt 0, v, w], hpt, fun h ↦ hv ?_, ?_, ?_, ?_⟩
    · exact congrFun h 1
    · simp
    · simp
    · simpa using hvw
  by_cases hq : d.natDegree = 0
  · -- `d` constant
    obtain ⟨δ, rfl⟩ : ∃ δ, d = Polynomial.C δ := ⟨_, Polynomial.eq_C_of_natDegree_eq_zero hq⟩
    obtain ⟨pt, hpt⟩ : ∃ pt, eval pt D ≠ 0 := by
      by_contra h
      exact hD (MvPolynomial.funext fun pt ↦ by
        rw [map_zero]
        exact not_not.mp fun h' ↦ h ⟨pt, h'⟩)
    obtain ⟨u, v, hu, huv⟩ := exists_eval_mul_eq ha (pt 0) (pt 1)
    refine ⟨pt, ![u, v, pt 2], hpt, fun h ↦ hu ?_, ?_, ?_, ?_⟩
    · exact congrFun h 0
    · simpa using huv
    · simp
    · simp
  · -- `a` and `d` nonconstant
    obtain ⟨pt, q, hpt, hq', hne⟩ := Diagonal.exists_second_solution
      (Nat.pos_of_ne_zero hp) (Nat.pos_of_ne_zero hq) hD
    have e : (fun i ↦ MvPolynomial.aeval q (Diagonal.gens a d i)) =
        fun i ↦ MvPolynomial.aeval pt (Diagonal.gens a d i) := funext hq'
    rw [Diagonal.aeval_gens, Diagonal.aeval_gens] at e
    refine ⟨pt, q, hpt, fun h ↦ hne (congrFun h 0), ?_, ?_, ?_⟩
    · simpa using congrFun e 0
    · simpa using congrFun e 1
    · simpa using congrFun e 2

end Collision

/-- **Diagonal polynomial curve families are never birational.** Over an algebraically closed
field of characteristic zero, the original local equation of a diagonal polynomial family
`diag(a(t), d(t))` on the affine line with `a d ≠ 0` does not have a generically unique output:
at an input outside any proper hypersurface there is a solution different from the input, which
is itself a solution. So no diagonal family satisfies the hypotheses of
`TGL2Birational.BirationalClaim K 1`. -/
theorem false_of_diag {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K)) (hb : A 0 1 = 0) (hc : A 1 0 = 0)
    (hdet : A.det ≠ 0) (R : Triple (Fin 1 → K) → Triple (Fin 1 → K))
    (hloc : Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (evalBlock A) (tripleOf y) q' ↔ q' = R (tripleOf y)) : False := by
  have ha : A 0 0 ≠ 0 := fun h ↦ hdet (by rw [Matrix.det_fin_two, h, hb]; ring)
  have hd : A 1 1 ≠ 0 := fun h ↦ hdet (by rw [Matrix.det_fin_two, h, hb]; ring)
  have hU := TGL2BirCurveFinal.generically_uniqueAt A R hloc
  rw [hb, hc, TGL2BirCurveFinal.toPoly_zero] at hU
  obtain ⟨D, hD, H⟩ := hU
  obtain ⟨pt, q, hpt, hne, e1, e2, e3⟩ := exists_collision
    (TGL2BirCurveFinal.toPoly_ne_zero ha) (TGL2BirCurveFinal.toPoly_ne_zero hd) hD
  have hUpt := H pt hpt
  have h1 := (hUpt (pt 0, pt 1, pt 2)).mp (localEquation_diag _ _ rfl rfl rfl)
  have h2 := (hUpt (q 0, q 1, q 2)).mp (localEquation_diag _ _ e1 e2 e3)
  have h3 : (q 0, q 1, q 2) = (pt 0, pt 1, pt 2) := h2.trans h1.symm
  simp only [Prod.mk.injEq] at h3
  refine hne (funext fun i ↦ ?_)
  fin_cases i
  · exact h3.1
  · exact h3.2.1
  · exact h3.2.2

/-- The same statement in the form of the hypotheses of `TGL2Birational.BirationalClaim K 1`:
for a diagonal family the claim holds vacuously, its first hypothesis is never satisfied. -/
theorem not_generically_unique_of_diag {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K)) (hb : A 0 1 = 0) (hc : A 1 0 = 0)
    (hdet : A.det ≠ 0) (R : Triple (Fin 1 → K) → Triple (Fin 1 → K)) :
    ¬ Generically fun y : Fin 3 × Fin 1 → K ↦
      ∀ q', LocalEquation (evalBlock A) (tripleOf y) q' ↔ q' = R (tripleOf y) :=
  fun hloc ↦ false_of_diag A hb hc hdet R hloc

end IntegrableSystems.Simplex.GaugeClass3
