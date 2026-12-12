module

public import IntegrableSystems.Simplex.TrackT.PolynomialDifferentialTetrahedron
public import Mathlib.FieldTheory.Finite.Polynomial
public import Mathlib.Tactic

/-!
# Finite-grid degree bounds recover the polynomial tangent implication

Over a finite field, scalar tetrahedron equality determines the formal six-variable
path identity whenever every individual-variable degree of both actual four-step
paths is below the field cardinality. Formal equality then transports to arbitrary
coefficient rings and to the original full tangent map with its actual backgrounds.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.FiniteFieldTangentCriterion

open MvPolynomial RefactorizationPrinciple GroupTetrahedronMaps LinearTetrahedron
open PolynomialDifferentialTetrahedron

noncomputable section

universe u

variable {K : Type u} [Field K] [Fintype K]

/-- The actual six-variable polynomials computed by the left four-update path. -/
def leftPolynomials (P : Fin 3 → MvPolynomial (Fin 3) K) :
    Fin 6 → MvPolynomial (Fin 6) K := leftPath (evalMap C P) X

/-- The actual six-variable polynomials computed by the right four-update path. -/
def rightPolynomials (P : Fin 3 → MvPolynomial (Fin 3) K) :
    Fin 6 → MvPolynomial (Fin 6) K := rightPath (evalMap C P) X

/-- Both literal paths have individual-variable degree below the field cardinality.
This is a numeric degree condition on actual polynomials, not an identity premise. -/
def PathDegreeBound (P : Fin 3 → MvPolynomial (Fin 3) K) : Prop :=
  ∀ i j, (leftPolynomials P i).degreeOf j < Fintype.card K ∧
    (rightPolynomials P i).degreeOf j < Fintype.card K

/-- On a finite grid, scalar evaluations determine polynomials with every variable degree
strictly below the field cardinality. The two bounds may hold independently. -/
theorem finite_funext {σ : Type u} [Finite σ] {p q : MvPolynomial σ K}
    (hp : ∀ i, p.degreeOf i < Fintype.card K)
    (hq : ∀ i, q.degreeOf i < Fintype.card K)
    (h : ∀ x : σ → K, eval x p = eval x q) : p = q := by
  classical
  apply sub_eq_zero.mp
  apply MvPolynomial.eq_zero_of_eval_eq_zero σ K (p - q)
  · intro x
    simp only [map_sub, h x, sub_self]
  · apply (mem_restrictDegree σ (p - q) (Fintype.card K - 1)).mpr
    intro m hm i
    have hd := (degreeOf_sub_le i p q).trans_lt (max_lt (hp i) (hq i))
    exact Nat.le_sub_one_of_lt ((monomial_le_degreeOf i hm).trans_lt hd)

/-- The original scalar tetrahedron identity recovers equality of the actual formal
paths under the exact finite-grid path-degree condition. -/
theorem formal_paths_eq_of_path_degree (P : Fin 3 → MvPolynomial (Fin 3) K)
    (hP : IsTetrahedronMap (polynomialMap P)) (hd : PathDegreeBound P) :
    leftPolynomials P = rightPolynomials P := by
  funext i
  apply rename_injective (ULift.up : Fin 6 → ULift.{u} (Fin 6)) ULift.up_injective
  apply finite_funext
  · rintro ⟨j⟩
    simpa only [degreeOf_rename_of_injective ULift.up_injective] using (hd i j).1
  · rintro ⟨j⟩
    simpa only [degreeOf_rename_of_injective ULift.up_injective] using (hd i j).2
  · intro x
    have hs := paths_substitution (RingHom.id K) P (x ∘ ULift.up)
    simpa only [eval_rename, leftPolynomials, rightPolynomials, Function.comp_apply,
      coe_eval₂Hom, eval₂_id] using
      (congrFun hs.1 i).trans ((congrFun (hP (x ∘ ULift.up)) i).trans (congrFun hs.2 i).symm)

/-- The degree-controlled scalar identity survives evaluation in any commutative ring,
including rings with nilpotents. -/
theorem isTetrahedron_evalMap_of_path_degree {A : Type*} [CommRing A]
    (φ : K →+* A) (P : Fin 3 → MvPolynomial (Fin 3) K)
    (hP : IsTetrahedronMap (polynomialMap P)) (hd : PathDegreeBound P) :
    IsTetrahedronMap (evalMap φ P) := by
  have hformal := formal_paths_eq_of_path_degree P hP hd
  intro x
  have hs := paths_substitution φ P x
  change leftPath (evalMap C P) X = rightPath (evalMap C P) X at hformal
  rw [hformal] at hs
  exact hs.1.symm.trans hs.2

/-- The original full tangent tetrahedron implication over a finite field, with an
explicit individual-variable degree threshold on the two actual four-step paths. -/
theorem tangent_tetrahedron_of_path_degree (P : Fin 3 → MvPolynomial (Fin 3) K)
    (hP : IsTetrahedronMap (polynomialMap P)) (hd : PathDegreeBound P) :
    IsTetrahedronMap (tangentMap P) :=
  (evalMap_dual_eq_tangent P) ▸
    isTetrahedron_evalMap_of_path_degree (TrivSqZeroExt.inlHom K K) P hP hd

omit [Fintype K] in
private theorem totalDegree_substitution_le {σ τ : Type*} [Fintype σ]
    (P : MvPolynomial σ K) (g : σ → MvPolynomial τ K) (n : ℕ)
    (hg : ∀ i, (g i).totalDegree ≤ n) :
    (aeval g P).totalDegree ≤ P.totalDegree * n := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ ↦ (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left (m i) (hg i))).trans ?_
  rw [← Finset.sum_mul]
  apply Nat.mul_le_mul_right n
  simpa only [Finsupp.sum_fintype m (fun (_ : σ) (e : ℕ) ↦ e) (fun _ ↦ rfl)] using
    (le_totalDegree hm)

set_option maxHeartbeats 1000000 in
omit [Fintype K] in
private theorem onTriple_totalDegree_le (P : Fin 3 → MvPolynomial (Fin 3) K)
    (d n : ℕ) (hd : 1 ≤ d) (hP : ∀ i, (P i).totalDegree ≤ d)
    (s : State (MvPolynomial (Fin 6) K)) (hs : ∀ i, (s i).totalDegree ≤ n)
    (i j k l : Fin 6) :
    (onTriple (evalMap C P) i j k s l).totalDegree ≤ d * n := by
  have hg (r : Fin 3) : (![s i, s j, s k] r).totalDegree ≤ n := by
    fin_cases r <;> exact hs _
  have hv (r : Fin 3) : (eval₂ C ![s i, s j, s k] (P r)).totalDegree ≤ d * n :=
    (totalDegree_substitution_le (P r) _ n hg).trans (Nat.mul_le_mul_right n (hP r))
  have hkeep : (s l).totalDegree ≤ d * n :=
    (hs l).trans (by simpa using Nat.mul_le_mul_right n hd)
  simp only [onTriple, evalMap, readTriple, Function.update_apply]
  split_ifs <;> first | exact hv 2 | exact hv 1 | exact hv 0 | exact hkeep

omit [Fintype K] in
private theorem four_updates_totalDegree_le (P : Fin 3 → MvPolynomial (Fin 3) K)
    (d : ℕ) (hd : 1 ≤ d) (hP : ∀ i, (P i).totalDegree ≤ d)
    (t₀ t₁ t₂ t₃ : Triple (Fin 6)) (i : Fin 6) :
    (onTriple (evalMap C P) t₃.1 t₃.2.1 t₃.2.2
      (onTriple (evalMap C P) t₂.1 t₂.2.1 t₂.2.2
        (onTriple (evalMap C P) t₁.1 t₁.2.1 t₁.2.2
          (onTriple (evalMap C P) t₀.1 t₀.2.1 t₀.2.2 X))) i).totalDegree ≤ d ^ 4 := by
  have h₀ (j : Fin 6) : (X j : MvPolynomial (Fin 6) K).totalDegree ≤ 1 := by simp
  have h₁ := onTriple_totalDegree_le P d 1 hd hP X h₀ t₀.1 t₀.2.1 t₀.2.2
  have h₂ := onTriple_totalDegree_le P d (d * 1) hd hP _ h₁ t₁.1 t₁.2.1 t₁.2.2
  have h₃ := onTriple_totalDegree_le P d (d * (d * 1)) hd hP _ h₂ t₂.1 t₂.2.1 t₂.2.2
  have h₄ := onTriple_totalDegree_le P d (d * (d * (d * 1))) hd hP _ h₃ t₃.1 t₃.2.1 t₃.2.2 i
  simpa only [pow_succ, pow_zero, mul_one, one_mul, mul_assoc] using h₄

omit [Fintype K] in
/-- Four actual polynomial updates have total degree at most the fourth power of a
common source-degree bound at least one. Untouched coordinates are included at each stage. -/
theorem paths_totalDegree_le (P : Fin 3 → MvPolynomial (Fin 3) K) (d : ℕ)
    (hd : 1 ≤ d) (hP : ∀ i, (P i).totalDegree ≤ d) (i : Fin 6) :
    (leftPolynomials P i).totalDegree ≤ d ^ 4 ∧
      (rightPolynomials P i).totalDegree ≤ d ^ 4 :=
  ⟨four_updates_totalDegree_le P d hd hP (0, 1, 2) (0, 3, 4) (1, 3, 5) (2, 4, 5) i,
    four_updates_totalDegree_le P d hd hP (2, 4, 5) (1, 3, 5) (0, 3, 4) (0, 1, 2) i⟩

/-- A uniform source-degree estimate implies the exact finite-grid path condition.
The maximum with one covers constant sources and unchanged coordinates without extra premises. -/
theorem pathDegreeBound_of_totalDegree (P : Fin 3 → MvPolynomial (Fin 3) K) (d : ℕ)
    (hP : ∀ i, (P i).totalDegree ≤ d) (hsize : (max 1 d) ^ 4 < Fintype.card K) :
    PathDegreeBound P := by
  have hd := paths_totalDegree_le P (max 1 d) (Nat.le_max_left _ _)
    (fun i ↦ (hP i).trans (Nat.le_max_right _ _))
  intro i j
  exact ⟨((degreeOf_le_totalDegree _ _).trans (hd i).1).trans_lt hsize,
    ((degreeOf_le_totalDegree _ _).trans (hd i).2).trans_lt hsize⟩

/-- Explicit field-size criterion for the original full tangent tetrahedron implication:
source total degree at most `d` and `(max 1 d)^4 < |K|` suffice. This bound is not claimed optimal. -/
theorem tangent_tetrahedron_of_totalDegree (P : Fin 3 → MvPolynomial (Fin 3) K) (d : ℕ)
    (hP : IsTetrahedronMap (polynomialMap P)) (hdeg : ∀ i, (P i).totalDegree ≤ d)
    (hsize : (max 1 d) ^ 4 < Fintype.card K) : IsTetrahedronMap (tangentMap P) :=
  tangent_tetrahedron_of_path_degree P hP (pathDegreeBound_of_totalDegree P d hdeg hsize)

end

end IntegrableSystems.Simplex.TrackT.FiniteFieldTangentCriterion
