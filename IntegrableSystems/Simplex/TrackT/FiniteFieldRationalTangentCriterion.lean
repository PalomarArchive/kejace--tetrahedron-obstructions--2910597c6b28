module

public import IntegrableSystems.Simplex.TrackT.FiniteFieldTangentCriterion
public import IntegrableSystems.Simplex.TrackT.RationalDifferentialTetrahedron

/-!
# Finite-field rational tangent lifting on the original path chart

An individual-degree bound on the original chart polynomial times each cleared path
difference recovers formal rational identities from scalar tetrahedron equality. The
chart retains all three denominators at each of the eight actual calls. Transfer to
commutative rings and dual numbers therefore uses the original unit and background
charts, including denominators canceled from endpoint fractions.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.FiniteFieldRationalTangentCriterion

open MvPolynomial RefactorizationPrinciple RationalExpression RationalTripleCharts
open RationalDifferentialTetrahedron

universe u

variable {K : Type u} [Field K] [Fintype K]

/-- A finite-grid replacement for polynomial vanishing on a principal open chart.
The numeric bound is on the guard times the polynomial, before canceling the guard. -/
theorem polynomial_eq_zero_of_principal_open {σ : Type u} [Finite σ]
    (D p : MvPolynomial σ K) (hD : D ≠ 0)
    (hd : ∀ j, (D * p).degreeOf j < Fintype.card K)
    (hp : ∀ x : σ → K, MvPolynomial.eval x D ≠ 0 → MvPolynomial.eval x p = 0) :
    p = 0 := by
  have hDp : D * p = 0 := by
    apply FiniteFieldTangentCriterion.finite_funext hd
    · intro j
      simpa only [degreeOf_zero] using Fintype.card_pos (α := K)
    · intro x
      by_cases hx : MvPolynomial.eval x D = 0
      · simp [hx]
      · simp [hp x hx]
  exact (mul_eq_zero.mp hDp).resolve_left hD

/-- The cleared cross polynomial of the two literal rational expression paths. -/
def clearedPathCross (P Q : Fin 3 → MvPolynomial (Fin 3) K) (i : Fin 6) :
    MvPolynomial (Fin 6) K :=
  Expr.cross (leftPath (expressionMap P Q) variableState i)
    (rightPath (expressionMap P Q) variableState i)

/-- Every individual-variable degree of the original chart polynomial times a cleared
path difference is strictly below the field cardinality. No formal identity is assumed. -/
def ClearedPathDegreeBound (P Q : Fin 3 → MvPolynomial (Fin 3) K) : Prop :=
  ∀ i j, (chartPolynomial P Q * clearedPathCross P Q i).degreeOf j < Fintype.card K

/-- Scalar tetrahedron equality on the original nonempty eight-call chart determines
all six formal cross identities under the exact finite-grid degree condition. -/
theorem clearedPathCross_eq_zero (P Q : Fin 3 → MvPolynomial (Fin 3) K)
    (hne : ∃ x : State K, PathsDomain (rationalMap P Q) (LocalChart Q) x)
    (hTE : ∀ x : State K, PathsDomain (rationalMap P Q) (LocalChart Q) x →
      leftPath (rationalMap P Q) x = rightPath (rationalMap P Q) x)
    (hd : ClearedPathDegreeBound P Q) (i : Fin 6) : clearedPathCross P Q i = 0 := by
  have hD : chartPolynomial P Q ≠ 0 := by
    obtain ⟨y, hy⟩ := hne
    have hy' := (chartPolynomial_ne_zero_iff_actual P Q y).mpr hy
    intro h
    exact hy' (by rw [h, map_zero])
  have hc (y : State K) (hy : MvPolynomial.eval y (chartPolynomial P Q) ≠ 0) :
      MvPolynomial.eval y (clearedPathCross P Q i) = 0 := by
    have hys := (chartPolynomial_ne_zero_iff y P Q).mp hy
    have hr := (formal_paths_regular (RingHom.id K) y P Q variableState
      (variableState_regular (RingHom.id K) y)
      (by simpa only [evalState_variableState] using hys)).2
    have hs := paths_eval (RingHom.id K) y P Q variableState
    simp only [evalState_variableState, ringMap_id_eq] at hs
    exact (Expr.eval_eq_iff_cross_eq_zero (RingHom.id K) y _ _
      (hr.1 i) (hr.2 i)).mp ((congrFun hs.1 i).trans
        ((congrFun (hTE y ((chartPolynomial_ne_zero_iff_actual P Q y).mp hy)) i).trans
          (congrFun hs.2 i).symm))
  apply rename_injective (ULift.up : Fin 6 → ULift.{u} (Fin 6)) ULift.up_injective
  rw [map_zero]
  apply polynomial_eq_zero_of_principal_open
    (rename ULift.up (chartPolynomial P Q)) _
  · intro h
    apply hD
    apply rename_injective ULift.up ULift.up_injective
    simpa only [map_zero] using h
  · rintro ⟨j⟩
    simpa only [← map_mul, degreeOf_rename_of_injective ULift.up_injective] using hd i j
  · intro y hy
    simpa only [eval_rename] using hc (y ∘ ULift.up) (by simpa only [eval_rename] using hy)

/-- The recovered identities transfer to any commutative coefficient ring on its actual
eight-call unit chart. Only original unit denominators are canceled. -/
theorem tetrahedron_transfer {A : Type*} [CommRing A]
    (P Q : Fin 3 → MvPolynomial (Fin 3) K)
    (hne : ∃ x : State K, PathsDomain (rationalMap P Q) (LocalChart Q) x)
    (hTE : ∀ x : State K, PathsDomain (rationalMap P Q) (LocalChart Q) x →
      leftPath (rationalMap P Q) x = rightPath (rationalMap P Q) x)
    (hd : ClearedPathDegreeBound P Q)
    (φ : K →+* A) (x : State A)
    (hx : PathsDomain (ringMap φ P Q) (UnitChart φ Q) x) :
    leftPath (ringMap φ P Q) x = rightPath (ringMap φ P Q) x := by
  have hreg := (formal_paths_regular φ x P Q variableState (variableState_regular φ x)
    (by simpa only [evalState_variableState] using hx)).2
  have hp := paths_eval φ x P Q variableState
  simp only [evalState_variableState] at hp
  rw [← hp.1, ← hp.2]
  funext i
  apply (Expr.eval_eq_iff_cross_eq_zero φ x _ _ (hreg.1 i) (hreg.2 i)).mpr
  change eval₂ φ x (clearedPathCross P Q i) = 0
  rw [clearedPathCross_eq_zero P Q hne hTE hd, eval₂_zero]

/-- Finite-field rational differential tetrahedron theorem with the original scalar
path domain and unrestricted variations. The added hypothesis is solely a numeric
degree bound on the original guard times each formal cross polynomial. -/
theorem rational_differential_tetrahedron
    (P Q : Fin 3 → MvPolynomial (Fin 3) K)
    (hne : ∃ x : State K, PathsDomain (rationalMap P Q) (LocalChart Q) x)
    (hTE : ∀ x : State K, PathsDomain (rationalMap P Q) (LocalChart Q) x →
      leftPath (rationalMap P Q) x = rightPath (rationalMap P Q) x)
    (hd : ClearedPathDegreeBound P Q)
    (z : State (K × K))
    (hz : PathsDomain (rationalMap P Q) (LocalChart Q) (fun i ↦ (z i).1)) :
    leftPath (tangentMap P Q) z = rightPath (tangentMap P Q) z := by
  have hdual := tetrahedron_transfer P Q hne hTE hd (TrivSqZeroExt.inlHom K K) z
    ((dual_pathsDomain_iff P Q z).mpr hz)
  rw [ringMap_dual_eq_tangent] at hdual
  exact hdual

end IntegrableSystems.Simplex.TrackT.FiniteFieldRationalTangentCriterion
