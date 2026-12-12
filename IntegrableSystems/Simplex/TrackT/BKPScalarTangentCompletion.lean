module

public import IntegrableSystems.Simplex.TrackT.DualNumberConsistency
public import IntegrableSystems.Variational.Multiform.DilogFacePolynomials

/-!
# Exact scalar tangent completion for the eight BKP faces of a four-cube

The eleven initial vertices are the base, singleton, and pair vertices. On the nonzero base
pivot chart, every initial variation extends by the existing rational completion derivative.
Uniqueness holds exactly when at least one singleton background value is nonzero. If all four
singletons vanish, the pure top variation is an additional solution of the linearized faces.

This is a concrete instance of the original potential tangent-completion obligation. It does
not assert global potential reconstruction or a lifting theorem for arbitrary scalar systems.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.BKPScalarTangentCompletion

open MvPolynomial DualNumberConsistency
open IntegrableSystems.Variational.Multiform
open OppositePairThreeForm BKPCompletionCurves
open DilogFacePolynomials (faceVertex)

variable {K : Type*} [Field K]

/-- The actual oriented BKP polynomial on a specified face, over an arbitrary field. -/
def facePolynomial (i : Fin 4) (b : Bool) : MvPolynomial (Fin 16) K :=
  X (faceVertex i b 0) * X (faceVertex i b 7) -
    X (faceVertex i b 1) * X (faceVertex i b 6) +
    X (faceVertex i b 2) * X (faceVertex i b 5) -
    X (faceVertex i b 3) * X (faceVertex i b 4)

/-- All four lower faces followed by all four upper faces, in the existing order. -/
def faces : Fin 8 → MvPolynomial (Fin 16) K :=
  ![facePolynomial 0 false, facePolynomial 1 false, facePolynomial 2 false,
    facePolynomial 3 false, facePolynomial 0 true, facePolynomial 1 true,
    facePolynomial 2 true, facePolynomial 3 true]

/-- The base, singleton, and pair vertices form the eleven prescribed inputs. -/
def initial : Set (Fin 16) := {i | i.val < 11}

/-- Restriction to the actual initial vertices in their existing completion order. -/
def restrictInitial (v : CubeField K) : Fin 11 → K :=
  ![v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10]

/-- The polynomial faces evaluate to the literal existing lower and upper BKP equations. -/
theorem eval_facePolynomial (f : CubeField K) (i : Fin 4) (b : Bool) :
    eval f (facePolynomial i b) = bkp (if b then upper f i else lower f i) := by
  cases b <;> fin_cases i <;>
    simp [facePolynomial, faceVertex, bkp, IntegrableSystems.CubeType.miwa, lower, upper,
      sub_eq_add_neg]

/-- Vanishing of the eight stated face polynomials is exactly the original cube BKP predicate. -/
theorem faces_eq_zero_iff (f : CubeField K) :
    (∀ j, eval f (faces j) = 0) ↔ BKP f := by
  simp [faces, BKP, eval_facePolynomial, Fin.forall_fin_succ, and_assoc]

/-- The stated background solves all eight of the exact polynomial faces. -/
theorem completion_faces (z : Fin 11 → K) (hz : z 0 ≠ 0) :
    ∀ j, eval (completion z) (faces j) = 0 :=
  (faces_eq_zero_iff (completion z)).mpr (completion_bkp z hz)

/-- The ordinary first variation of one oriented BKP face. -/
def faceVariation (q dq : Fin 8 → K) : K :=
  q 0 * dq 7 + dq 0 * q 7 - (q 1 * dq 6 + dq 1 * q 6) +
    (q 2 * dq 5 + dq 2 * q 5) - (q 3 * dq 4 + dq 3 * q 4)

/-- The eight literal linearized face expressions. -/
def variations (f v : CubeField K) : Fin 8 → K :=
  ![faceVariation (lower f 0) (lower v 0), faceVariation (lower f 1) (lower v 1),
    faceVariation (lower f 2) (lower v 2), faceVariation (lower f 3) (lower v 3),
    faceVariation (upper f 0) (upper v 0), faceVariation (upper f 1) (upper v 1),
    faceVariation (upper f 2) (upper v 2), faceVariation (upper f 3) (upper v 3)]

private theorem linearization_mul (f v : CubeField K) (i j : Fin 16) :
    (∑ s, eval f (pderiv s (X i * X j : MvPolynomial (Fin 16) K)) * v s) =
      f i * v j + v i * f j := by
  simp only [pderiv_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib,
    pderiv_X, Pi.single_apply]
  simp [apply_ite, mul_comm, add_comm]

/-- The explicit first variations are exactly the original formal-partial-derivative relation. -/
theorem linearizedRelation_iff (f v : CubeField K) (j : Fin 8) :
    LinearizedRelation (faces j) f v ↔ variations f v j = 0 := by
  fin_cases j
  all_goals simp only [LinearizedRelation, faces, Matrix.cons_val_zero', Matrix.cons_val_succ']
  all_goals simp only [facePolynomial, map_sub, map_add, sub_mul, add_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, linearization_mul]
  all_goals rfl

/-- The existing rational completion derivative solves all eight formal face linearizations. -/
theorem completionDerivative_linearized (z η : Fin 11 → K) (hz : z 0 ≠ 0) (j : Fin 8) :
    LinearizedRelation (faces j) (completion z) (completionDerivative z η) := by
  rw [linearizedRelation_iff]
  fin_cases j
  all_goals dsimp [variations, faceVariation, lower, upper, completion,
    completionDerivative, numeratorVariation, numerator]
  all_goals field_simp [hz]
  all_goals ring

/-- The explicit derivative keeps every one of the eleven prescribed initial variations. -/
theorem completionDerivative_initial (z : Fin 11 → K) (v : CubeField K) (i : Fin 16)
    (hi : i ∈ initial) : completionDerivative z (restrictInitial v) i = v i := by
  fin_cases i <;> simp_all [initial, completionDerivative, restrictInitial]

/-- Every prescribed initial variation has a solution on the nonzero base-pivot chart. -/
theorem exists_tangent_completion (z : Fin 11 → K) (hz : z 0 ≠ 0) (v : CubeField K) :
    ∃ w : CubeField K, (∀ i ∈ initial, w i = v i) ∧
      ∀ j, LinearizedRelation (faces j) (completion z) w :=
  ⟨completionDerivative z (restrictInitial v), completionDerivative_initial z v,
    completionDerivative_linearized z (restrictInitial v) hz⟩

/-- The first variations are linear in the variation, with the background held fixed. -/
theorem variations_sub (f v w : CubeField K) (j : Fin 8) :
    variations f (v - w) j = variations f v j - variations f w j := by
  fin_cases j <;> dsimp [variations, faceVariation, lower, upper] <;> ring

/-- A nonzero base pivot and one nonzero singleton pivot kill every zero-initial tangent.
This rank statement needs no nonlinear equation on the background. -/
theorem tangent_zero_of_initial {f v : CubeField K} (h0 : f 0 ≠ 0)
    (hs : f 1 ≠ 0 ∨ f 2 ≠ 0 ∨ f 3 ≠ 0 ∨ f 4 ≠ 0)
    (hinit : ∀ i ∈ initial, v i = 0) (hv : ∀ j, LinearizedRelation (faces j) f v) :
    v = 0 := by
  have hI (i : Fin 16) (hi : i.val < 11) : v i = 0 := hinit i hi
  have he (j : Fin 8) : variations f v j = 0 := (linearizedRelation_iff f v j).mp (hv j)
  have h11 : v 11 = 0 := by
    apply (mul_eq_zero.mp (show f 0 * v 11 = 0 from ?_)).resolve_left h0
    simpa [variations, faceVariation, lower, hI] using he 0
  have h12 : v 12 = 0 := by
    apply (mul_eq_zero.mp (show f 0 * v 12 = 0 from ?_)).resolve_left h0
    simpa [variations, faceVariation, lower, hI] using he 1
  have h13 : v 13 = 0 := by
    apply (mul_eq_zero.mp (show f 0 * v 13 = 0 from ?_)).resolve_left h0
    simpa [variations, faceVariation, lower, hI] using he 2
  have h14 : v 14 = 0 := by
    apply (mul_eq_zero.mp (show f 0 * v 14 = 0 from ?_)).resolve_left h0
    simpa [variations, faceVariation, lower, hI] using he 3
  have h15 : v 15 = 0 := by
    rcases hs with hs | hs | hs | hs
    · apply (mul_eq_zero.mp (show f 1 * v 15 = 0 from ?_)).resolve_left hs
      simpa [variations, faceVariation, upper, hI, h11, h12, h13, h14] using he 7
    · apply (mul_eq_zero.mp (show f 2 * v 15 = 0 from ?_)).resolve_left hs
      simpa [variations, faceVariation, upper, hI, h11, h12, h13, h14] using he 6
    · apply (mul_eq_zero.mp (show f 3 * v 15 = 0 from ?_)).resolve_left hs
      simpa [variations, faceVariation, upper, hI, h11, h12, h13, h14] using he 5
    · apply (mul_eq_zero.mp (show f 4 * v 15 = 0 from ?_)).resolve_left hs
      simpa [variations, faceVariation, upper, hI, h11, h12, h13, h14] using he 4
  funext i
  fin_cases i <;> first
  | (apply hI; decide)
  | exact h11
  | exact h12
  | exact h13
  | exact h14
  | exact h15

/-- On the exact two-pivot chart, any two formal tangent completions with the same initial
data coincide. The background need not itself solve the nonlinear faces. -/
theorem tangent_unique {f v w : CubeField K} (h0 : f 0 ≠ 0)
    (hs : f 1 ≠ 0 ∨ f 2 ≠ 0 ∨ f 3 ≠ 0 ∨ f 4 ≠ 0)
    (hinit : ∀ i ∈ initial, v i = w i)
    (hv : ∀ j, LinearizedRelation (faces j) f v)
    (hw : ∀ j, LinearizedRelation (faces j) f w) : v = w := by
  apply sub_eq_zero.mp
  apply tangent_zero_of_initial h0 hs
  · intro i hi
    exact sub_eq_zero.mpr (hinit i hi)
  · intro j
    rw [linearizedRelation_iff, variations_sub,
      (linearizedRelation_iff f v j).mp (hv j), (linearizedRelation_iff f w j).mp (hw j), sub_self]

/-- If the four singleton backgrounds vanish, the nonzero pure-top variation has zero initial
data and satisfies all eight formal linearized faces. -/
theorem top_kernel_control {f : CubeField K}
    (hs : f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0) :
    (topDirection (K := K)) ≠ 0 ∧
      (∀ i ∈ initial, (topDirection (K := K)) i = 0) ∧
      ∀ j, LinearizedRelation (faces j) f topDirection := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have he := congrFun h 15
    norm_num [topDirection] at he
  · intro i hi
    fin_cases i <;> simp_all [initial, topDirection]
  · intro j
    rw [linearizedRelation_iff]
    fin_cases j <;> simp [variations, faceVariation, lower, upper, topDirection,
      hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]

/-- The zero-singleton stratum fails the original unique-completion obligation. -/
theorem not_tangentCompletion_of_singletons_zero {f : CubeField K}
    (hs : f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0) :
    ¬ PotentialTangentCompletionObligation faces initial f := by
  intro h
  have ht := top_kernel_control hs
  have hz : (∀ i ∈ initial, (0 : CubeField K) i = (0 : CubeField K) i) ∧
      ∀ j, LinearizedRelation (faces j) f 0 := by
    constructor
    · intros; rfl
    · intro j
      simp [LinearizedRelation]
  have he : (0 : CubeField K) = topDirection := (h 0).unique hz ⟨ht.2.1, ht.2.2⟩
  exact ht.1 he.symm

/-- Exact BKP instance of the original scalar tangent-completion obligation: with the base
pivot nonzero, uniqueness holds precisely off the all-zero singleton stratum. -/
theorem tangentCompletion_iff (z : Fin 11 → K) (hz : z 0 ≠ 0) :
    PotentialTangentCompletionObligation faces initial (completion z) ↔
      z 1 ≠ 0 ∨ z 2 ≠ 0 ∨ z 3 ≠ 0 ∨ z 4 ≠ 0 := by
  constructor
  · intro h
    by_contra hs
    push Not at hs
    exact not_tangentCompletion_of_singletons_zero (by simpa [completion] using hs) h
  · intro hs prescribed
    refine ⟨completionDerivative z (restrictInitial prescribed),
      ⟨completionDerivative_initial z prescribed,
        completionDerivative_linearized z (restrictInitial prescribed) hz⟩, ?_⟩
    intro w hw
    exact tangent_unique (by simpa [completion] using hz) (by simpa [completion] using hs)
      (fun i hi ↦ (hw.1 i hi).trans (completionDerivative_initial z prescribed i hi).symm)
      hw.2 (completionDerivative_linearized z (restrictInitial prescribed) hz)

/-- The all-one BKP background gives a nonempty regular instance over every field. -/
theorem ones_tangentCompletion :
    PotentialTangentCompletionObligation (faces (K := K)) initial (fun _ ↦ 1) := by
  have h := (tangentCompletion_iff (fun _ ↦ (1 : K)) one_ne_zero).mpr (Or.inl one_ne_zero)
  have he : completion (fun _ ↦ (1 : K)) = (fun _ ↦ 1) := by
    funext i
    fin_cases i <;> norm_num [completion, numerator]
  rwa [he] at h

end IntegrableSystems.Simplex.TrackT.BKPScalarTangentCompletion
