module

public import IntegrableSystems.Simplex.TrackT.HirotaTetrahedron
public import Mathlib.Algebra.DualNumber

/-!
# The full rational Hirota tangent map on its actual path charts

The quotient-rule tangent map transports both the background and its variation.
The proof computes the four-step paths in dual numbers, using only inverse pivots
whose scalar parts are nonzero. No field structure on the dual numbers is used.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.HirotaDifferentialTetrahedron

open RefactorizationPrinciple HirotaCompanionCharts

variable {K : Type*} [Field K]

private theorem snd_inverse (x : DualNumber K) :
    TrivSqZeroExt.snd x⁻¹ =
      -((TrivSqZeroExt.fst x)⁻¹ * TrivSqZeroExt.snd x * (TrivSqZeroExt.fst x)⁻¹) := rfl

/-- The literal Hirota expression evaluated in dual numbers, with the usual partial inverse. -/
def dualOriginal (q : Triple (DualNumber K)) : Triple (DualNumber K) :=
  ((q.1 + q.2.2)⁻¹ * q.1 * q.2.1, q.1 + q.2.2,
    (q.1 + q.2.2)⁻¹ * q.2.2 * q.2.1)

private def p (s : State (DualNumber K)) : DualNumber K :=
  s 0 * s 1 + s 4 * (s 0 + s 2)

private def q (s : State (DualNumber K)) : DualNumber K := s 0 + s 2 + s 5

private def h (s : State (DualNumber K)) : DualNumber K :=
  s 1 * s 2 + s 1 * s 5 + s 4 * s 5

private def dualEndpoint (s : State (DualNumber K)) : State (DualNumber K) :=
  ![s 0 * s 1 * s 3 * (p s)⁻¹, p s * (q s)⁻¹,
    s 1 * s 2 * s 3 * s 4 * q s * (p s * h s)⁻¹, q s, h s * (q s)⁻¹,
    s 3 * s 4 * s 5 * (h s)⁻¹]

private def leftOne (s : State (DualNumber K)) : State (DualNumber K) :=
  ![s 0 * s 1 * (s 0 + s 2)⁻¹, s 0 + s 2, s 1 * s 2 * (s 0 + s 2)⁻¹,
    s 3, s 4, s 5]

private def leftTwo (s : State (DualNumber K)) : State (DualNumber K) :=
  ![s 0 * s 1 * s 3 * (p s)⁻¹, s 0 + s 2, s 1 * s 2 * (s 0 + s 2)⁻¹,
    p s * (s 0 + s 2)⁻¹, s 3 * s 4 * (s 0 + s 2) * (p s)⁻¹, s 5]

private def leftThree (s : State (DualNumber K)) : State (DualNumber K) :=
  ![s 0 * s 1 * s 3 * (p s)⁻¹, p s * (q s)⁻¹,
    s 1 * s 2 * (s 0 + s 2)⁻¹, q s,
    s 3 * s 4 * (s 0 + s 2) * (p s)⁻¹,
    s 5 * p s * ((s 0 + s 2) * q s)⁻¹]

private def rightOne (s : State (DualNumber K)) : State (DualNumber K) :=
  ![s 0, s 1, s 2 * s 4 * (s 2 + s 5)⁻¹, s 3, s 2 + s 5,
    s 4 * s 5 * (s 2 + s 5)⁻¹]

private def rightTwo (s : State (DualNumber K)) : State (DualNumber K) :=
  ![s 0, s 1 * s 3 * (s 2 + s 5) * (h s)⁻¹, s 2 * s 4 * (s 2 + s 5)⁻¹,
    h s * (s 2 + s 5)⁻¹, s 2 + s 5, s 3 * s 4 * s 5 * (h s)⁻¹]

private def rightThree (s : State (DualNumber K)) : State (DualNumber K) :=
  ![s 0 * h s * ((s 2 + s 5) * q s)⁻¹,
    s 1 * s 3 * (s 2 + s 5) * (h s)⁻¹, s 2 * s 4 * (s 2 + s 5)⁻¹,
    q s, h s * (q s)⁻¹, s 3 * s 4 * s 5 * (h s)⁻¹]

private theorem left_fourth_denominator (s : State (DualNumber K))
    (hs : (s 0).1 + (s 2).1 ≠ 0) (hq : (q s).1 ≠ 0) :
    s 1 * s 2 * (s 0 + s 2)⁻¹ + s 5 * p s * ((s 0 + s 2) * q s)⁻¹ =
      h s * (q s)⁻¹ := by
  have hq' : (s 0).1 + (s 2).1 + (s 5).1 ≠ 0 := hq
  dsimp [p, q, h]
  apply TrivSqZeroExt.ext <;>
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inv,
      TrivSqZeroExt.snd_add, DualNumber.snd_mul, snd_inverse]
  all_goals dsimp only [TrivSqZeroExt.fst, TrivSqZeroExt.snd]
  all_goals field_simp [hs, hq']
  all_goals ring

private theorem left_four (s : State (DualNumber K))
    (hc : HirotaTetrahedron.DenominatorChart (fun i ↦ (s i).1)) :
    step₂₃₄ dualOriginal (leftThree s) = dualEndpoint s := by
  have hd := left_fourth_denominator s hc.1 hc.2.2.2.1
  have hp' : (p s).1 ≠ 0 := hc.2.2.1
  have hq' : (q s).1 ≠ 0 := hc.2.2.2.1
  have hh' : (h s).1 ≠ 0 := hc.2.2.2.2
  rcases hc with ⟨hs, hr, hp, hq, hh⟩
  funext i
  fin_cases i <;>
    simp [step₂₃₄, onTriple, readTriple, dualOriginal, leftThree, dualEndpoint, hd]
  all_goals apply TrivSqZeroExt.ext <;>
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inv,
      TrivSqZeroExt.snd_add, DualNumber.snd_mul, snd_inverse]
  all_goals dsimp only [TrivSqZeroExt.fst, TrivSqZeroExt.snd]
  all_goals field_simp [hs, hp', hq', hh']
  all_goals ring

private theorem right_fourth_denominator (s : State (DualNumber K))
    (hs : (s 2).1 + (s 5).1 ≠ 0) (hq : (q s).1 ≠ 0) :
    s 0 * h s * ((s 2 + s 5) * q s)⁻¹ + s 2 * s 4 * (s 2 + s 5)⁻¹ =
      p s * (q s)⁻¹ := by
  have hq' : (s 0).1 + (s 2).1 + (s 5).1 ≠ 0 := hq
  dsimp [p, q, h]
  apply TrivSqZeroExt.ext <;>
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inv,
      TrivSqZeroExt.snd_add, DualNumber.snd_mul, snd_inverse]
  all_goals dsimp only [TrivSqZeroExt.fst, TrivSqZeroExt.snd]
  all_goals field_simp [hs, hq']
  all_goals ring

private theorem right_four (s : State (DualNumber K))
    (hc : HirotaTetrahedron.DenominatorChart (fun i ↦ (s i).1)) :
    step₁₂₃ dualOriginal (rightThree s) = dualEndpoint s := by
  have hd := right_fourth_denominator s hc.2.1 hc.2.2.2.1
  have hp' : (p s).1 ≠ 0 := hc.2.2.1
  have hq' : (q s).1 ≠ 0 := hc.2.2.2.1
  have hh' : (h s).1 ≠ 0 := hc.2.2.2.2
  rcases hc with ⟨hs, hr, hp, hq, hh⟩
  funext i
  fin_cases i <;>
    simp [step₁₂₃, onTriple, readTriple, dualOriginal, rightThree, dualEndpoint, hd]
  all_goals apply TrivSqZeroExt.ext <;>
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inv,
      TrivSqZeroExt.snd_add, DualNumber.snd_mul, snd_inverse]
  all_goals dsimp only [TrivSqZeroExt.fst, TrivSqZeroExt.snd]
  all_goals field_simp [hr, hp', hq', hh']
  all_goals ring

private theorem left_one (s : State (DualNumber K)) :
    step₁₂₃ dualOriginal s = leftOne s := by
  funext i
  fin_cases i <;>
    simp [step₁₂₃, onTriple, readTriple, dualOriginal, leftOne,
      mul_comm, mul_left_comm, mul_assoc]

private theorem right_one (s : State (DualNumber K)) :
    step₂₃₄ dualOriginal s = rightOne s := by
  funext i
  fin_cases i <;>
    simp [step₂₃₄, onTriple, readTriple, dualOriginal, rightOne,
      mul_comm, mul_left_comm, mul_assoc]

private theorem left_second_denominator (s : State (DualNumber K))
    (hs : (s 0).1 + (s 2).1 ≠ 0) :
    s 0 * s 1 * (s 0 + s 2)⁻¹ + s 4 = p s * (s 0 + s 2)⁻¹ := by
  dsimp [p]
  apply TrivSqZeroExt.ext <;>
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inv,
      TrivSqZeroExt.snd_add, DualNumber.snd_mul, snd_inverse]
  all_goals dsimp only [TrivSqZeroExt.fst, TrivSqZeroExt.snd]
  all_goals field_simp [hs]
  all_goals ring

private theorem right_second_denominator (s : State (DualNumber K))
    (hs : (s 2).1 + (s 5).1 ≠ 0) :
    s 1 + s 4 * s 5 * (s 2 + s 5)⁻¹ = h s * (s 2 + s 5)⁻¹ := by
  dsimp [h]
  apply TrivSqZeroExt.ext <;>
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inv,
      TrivSqZeroExt.snd_add, DualNumber.snd_mul, snd_inverse]
  all_goals dsimp only [TrivSqZeroExt.fst, TrivSqZeroExt.snd]
  all_goals field_simp [hs]
  all_goals ring

private theorem left_two (s : State (DualNumber K))
    (hs : (s 0).1 + (s 2).1 ≠ 0) (hp : (p s).1 ≠ 0) :
    step₁₂₄ dualOriginal (leftOne s) = leftTwo s := by
  have hd := left_second_denominator s hs
  funext i
  fin_cases i <;>
    simp [step₁₂₄, onTriple, readTriple, dualOriginal, leftOne, leftTwo, hd]
  all_goals apply TrivSqZeroExt.ext <;>
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inv,
      TrivSqZeroExt.snd_add, DualNumber.snd_mul, snd_inverse]
  all_goals dsimp only [TrivSqZeroExt.fst, TrivSqZeroExt.snd]
  all_goals field_simp [hs, hp]
  all_goals ring

private theorem right_two (s : State (DualNumber K))
    (hr : (s 2).1 + (s 5).1 ≠ 0) (hh : (h s).1 ≠ 0) :
    step₁₃₄ dualOriginal (rightOne s) = rightTwo s := by
  have hd := right_second_denominator s hr
  funext i
  fin_cases i <;>
    simp [step₁₃₄, onTriple, readTriple, dualOriginal, rightOne, rightTwo, hd]
  all_goals apply TrivSqZeroExt.ext <;>
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inv,
      TrivSqZeroExt.snd_add, DualNumber.snd_mul, snd_inverse]
  all_goals dsimp only [TrivSqZeroExt.fst, TrivSqZeroExt.snd]
  all_goals field_simp [hr, hh]
  all_goals ring

private theorem left_three (s : State (DualNumber K))
    (hs : (s 0).1 + (s 2).1 ≠ 0) (hq : (q s).1 ≠ 0) :
    step₁₃₄ dualOriginal (leftTwo s) = leftThree s := by
  have he : s 0 + s 2 + s 5 = q s := rfl
  funext i
  fin_cases i <;>
    simp [step₁₃₄, onTriple, readTriple, dualOriginal, leftTwo, leftThree, he]
  all_goals apply TrivSqZeroExt.ext <;>
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inv,
      TrivSqZeroExt.snd_add, DualNumber.snd_mul, snd_inverse]
  all_goals dsimp only [TrivSqZeroExt.fst, TrivSqZeroExt.snd]
  all_goals field_simp [hs, hq]
  all_goals ring

private theorem right_three (s : State (DualNumber K))
    (hr : (s 2).1 + (s 5).1 ≠ 0) (hq : (q s).1 ≠ 0) :
    step₁₂₄ dualOriginal (rightTwo s) = rightThree s := by
  have he : s 0 + (s 2 + s 5) = q s := by dsimp [q]; ring
  funext i
  fin_cases i <;>
    simp [step₁₂₄, onTriple, readTriple, dualOriginal, rightTwo, rightThree, he]
  all_goals apply TrivSqZeroExt.ext <;>
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inv,
      TrivSqZeroExt.snd_add, DualNumber.snd_mul, snd_inverse]
  all_goals dsimp only [TrivSqZeroExt.fst, TrivSqZeroExt.snd]
  all_goals field_simp [hr, hq]
  all_goals ring

/-- The dual-number Hirota paths agree whenever the original five scalar denominators are
nonzero. Every infinitesimal direction is allowed. -/
theorem dual_tetrahedron_on_polynomial_chart (s : State (DualNumber K))
    (hc : HirotaTetrahedron.DenominatorChart (fun i ↦ (s i).1)) :
    leftPath dualOriginal s = rightPath dualOriginal s := by
  rw [leftPath, rightPath, left_one s, right_one s,
    left_two s hc.1 hc.2.2.1, right_two s hc.2.1 hc.2.2.2.2,
    left_three s hc.1 hc.2.2.2.1, right_three s hc.2.1 hc.2.2.2.1,
    left_four s hc, right_four s hc]

/-- The full quotient-rule tangent map of the original Hirota formula. The first component
of each pair is the moving background, and the second component is its variation. -/
def tangentMap (t : Triple (K × K)) : Triple (K × K) :=
  let x := t.1.1
  let y := t.2.1.1
  let z := t.2.2.1
  let dx := t.1.2
  let dy := t.2.1.2
  let dz := t.2.2.2
  ((x * y / (x + z), ((dx * y + x * dy) * (x + z) - x * y * (dx + dz)) / (x + z)^2),
    (x + z, dx + dz),
    (z * y / (x + z), ((dz * y + z * dy) * (x + z) - z * y * (dx + dz)) / (x + z)^2))

/-- The stated quotient-rule formula is exactly dual-number evaluation of the literal map.
This identity of formulas uses the zero convention for inverses at poles; the tetrahedron
theorems below only apply on their explicitly stated charts. -/
theorem tangentMap_eq_dualOriginal : tangentMap (K := K) = dualOriginal := by
  funext t
  by_cases hs : t.1.1 + t.2.2.1 = 0
  · apply Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply TrivSqZeroExt.ext <;>
      simp only [tangentMap, dualOriginal, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inv, TrivSqZeroExt.snd_add,
        DualNumber.snd_mul, snd_inverse, TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk]
    all_goals dsimp only [TrivSqZeroExt.fst, TrivSqZeroExt.snd]
    all_goals simp [hs]
  · apply Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply TrivSqZeroExt.ext <;>
      simp only [tangentMap, dualOriginal, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inv, TrivSqZeroExt.snd_add,
        DualNumber.snd_mul, snd_inverse, TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk]
    all_goals dsimp only [TrivSqZeroExt.fst, TrivSqZeroExt.snd]
    all_goals first | rfl | (field_simp [hs] <;> ring)

/-- The rational tangent equation on the original five sufficient denominator guards. -/
theorem tangent_tetrahedron_on_polynomial_chart (s : State (K × K))
    (hc : HirotaTetrahedron.DenominatorChart (fun i ↦ (s i).1)) :
    leftPath tangentMap s = rightPath tangentMap s := by
  rw [tangentMap_eq_dualOriginal]
  exact dual_tetrahedron_on_polynomial_chart s hc

/-- The full moving-background rational tangent equation on the exact original eight-call
path domain, without additional conditions on the variation. -/
theorem tangent_tetrahedron (s : State (K × K))
    (hc : PathsDomain original OriginalChart (fun i ↦ (s i).1)) :
    leftPath tangentMap s = rightPath tangentMap s :=
  tangent_tetrahedron_on_polynomial_chart s
    (HirotaTetrahedron.regularChart_of_pathsDomain _ hc).2

/-- The scalar background of a state of values and variations. -/
def background (s : State (K × K)) : State K := fun i ↦ (s i).1

/-- The scalar background of a local triple. -/
def backgroundTriple (t : Triple (K × K)) : Triple K := (t.1.1, t.2.1.1, t.2.2.1)

/-- Each supported tangent update advances its background by the literal original map. -/
theorem background_onTriple (s : State (K × K)) (i j k : Fin 6) :
    background (onTriple tangentMap i j k s) = onTriple original i j k (background s) := by
  funext l
  by_cases hli : l = i <;> by_cases hlj : l = j <;> by_cases hlk : l = k
  all_goals simp_all [background, onTriple, readTriple, tangentMap, original,
    Function.update, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- The backgrounds follow both original nonlinear paths, in their actual order. -/
theorem paths_background (s : State (K × K)) :
    background (leftPath tangentMap s) = leftPath original (background s) ∧
      background (rightPath tangentMap s) = rightPath original (background s) := by
  constructor <;> simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
    background_onTriple]

omit [Field K] in
private theorem backgroundTriple_readTriple (s : State (K × K)) (i j k : Fin 6) :
    backgroundTriple (readTriple s i j k) = readTriple (background s) i j k := rfl

/-- At every intermediate call, the projected tangent input is the original nonlinear input. -/
theorem actualInputs_background (s : State (K × K)) (i : Fin 4) :
    backgroundTriple (leftInputs tangentMap s i) = leftInputs original (background s) i ∧
      backgroundTriple (rightInputs tangentMap s i) = rightInputs original (background s) i := by
  fin_cases i <;>
    simp [leftInputs, rightInputs, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
      backgroundTriple_readTriple, background_onTriple]

/-- Genuine unit conditions in the dual-number ring, including the local inverse pivot. -/
def UnitChart (t : Triple (K × K)) : Prop :=
  IsUnit (M := DualNumber K) t.1 ∧ IsUnit (M := DualNumber K) t.2.1 ∧
    IsUnit (M := DualNumber K) t.2.2 ∧ IsUnit (M := DualNumber K) (t.1 + t.2.2)

/-- A dual-number local chart is equivalent to the original scalar chart. -/
theorem unitChart_iff (t : Triple (K × K)) :
    UnitChart t ↔ OriginalChart (backgroundTriple t) := by
  have hu (x : DualNumber K) : IsUnit x ↔ x.1 ≠ 0 :=
    TrivSqZeroExt.isUnit_iff_isUnit_fst.trans isUnit_iff_ne_zero
  exact and_congr (hu t.1) (and_congr (hu t.2.1) (and_congr (hu t.2.2) (hu (t.1 + t.2.2))))

/-- The exact eight original scalar charts are equivalent to genuine unit charts at all
eight actual tangent calls. In particular, every dual inverse used there is legitimate. -/
theorem pathsDomain_tangent_iff (s : State (K × K)) :
    PathsDomain tangentMap UnitChart s ↔ PathsDomain original OriginalChart (background s) := by
  apply forall_congr'
  intro i
  rw [unitChart_iff (leftInputs tangentMap s i), unitChart_iff (rightInputs tangentMap s i),
    (actualInputs_background s i).1, (actualInputs_background s i).2]

/-- A rational state with all-one background and six nonzero, distinct variations. -/
def rationalState : State (ℚ × ℚ) := ![(1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6)]

/-- The common rational endpoint, recording both the new background and its variation. -/
def rationalEndpoint : State (ℚ × ℚ) :=
  ![(1/3, 4/9), (1, 7/3), (1/3, 11/9), (3, 10), (1, 14/3), (1/3, 7/3)]

/-- The rational control lies in all eight original charts and all eight tangent unit charts. -/
theorem rational_charts :
    PathsDomain original OriginalChart (background rationalState) ∧
      PathsDomain tangentMap UnitChart rationalState := by
  have hb : background rationalState = (![1, 1, 1, 1, 1, 1] : State ℚ) := by
    funext i
    fin_cases i <;> rfl
  have hc : PathsDomain original OriginalChart (background rationalState) := by
    rw [hb]
    exact HirotaTetrahedron.rational_regular_control
  exact ⟨hc, (pathsDomain_tangent_iff rationalState).mpr hc⟩

/-- A concrete control checks the full tangent endpoint and a background that actually moves. -/
theorem rational_moving_control :
    leftPath tangentMap rationalState = rationalEndpoint ∧
      rightPath tangentMap rationalState = rationalEndpoint ∧
      background rationalEndpoint ≠ background rationalState := by
  have hl : leftPath tangentMap rationalState = rationalEndpoint := by
    funext i
    fin_cases i <;>
      norm_num [rationalState, rationalEndpoint, leftPath, step₁₂₃, step₁₂₄, step₁₃₄,
        step₂₃₄, onTriple, readTriple, tangentMap]
  refine ⟨hl, (tangent_tetrahedron rationalState rational_charts.1).symm.trans hl, ?_⟩
  intro he
  have h3 := congrFun he 3
  norm_num [background, rationalState, rationalEndpoint] at h3

end IntegrableSystems.Simplex.TrackT.HirotaDifferentialTetrahedron
