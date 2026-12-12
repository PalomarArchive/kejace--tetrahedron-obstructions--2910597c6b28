module

public import IntegrableSystems.Simplex.TrackT.RawABRegularCore
public import IntegrableSystems.Simplex.TrackT.RawAGauge
public import IntegrableSystems.Simplex.TrackT.RawAParametrization

/-!
# Full raw-A gauge fibres on the original A/B denominator chart

Combine the original block chart with the scalar input torus. This is an
additional full-correspondence chart, with no `a`, `h`, `E`, or middle
determinant guard. No containment of all previously studied charts is asserted.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.RawABRegularFibres

open LocalTetrahedron3x3 LocalTetrahedron3x3.Selected
open NormalizedSixBlockFactorization ABPlaneRefactorization RawAParametrization

variable {K : Type*} [Field K]

/-- Precisely the original A/B formula chart and the eight-scalar input torus. -/
def InputChart (x y z t : Fin 5 → K) : Prop :=
  ABRegular x y z ∧ RawAScalarComponents.InputTorus (x 4) (y 4) (z 4) t

/-- The first three two-by-two blocks of a full output quadruple. -/
def project (o : Quadruple (Fin 5 → K)) : Triple (Block K) :=
  (block o.1, block o.2.1, block o.2.2.1)

/-- The three block weights inside the six-unit action. -/
def restrictGauge (g : RawAGauge.Parameters K) : RawABRegularCore.Gauge K :=
  ![g 0, g 1, g 2]

/-- Original full regularity supplies exactly the original core chart. -/
theorem core_regular (x y z t : Fin 5 → K) (h : InputChart x y z t) :
    CoreRegular (project (x, y, z, t)) := by
  have hc : abDet x ≠ 0 ∧ abDet z ≠ 0 ∧ abDenom x y z ≠ 0 :=
    ⟨h.1.1, h.1.2.1, h.1.2.2.1⟩
  simpa [CoreRegular, project, block, pad, abDet, abDenom] using hc

/-- Every full raw solution projects to its actual block relation. -/
theorem core_relation_of_solves (x y z t : Fin 5 → K) (o : Quadruple (Fin 5 → K))
    (ho : Solves x y z t o) : CoreRelation (project (x, y, z, t)) (project o) := by
  have hc := (solves_iff_core_scalar x y z t o).1 ho
  simpa [CoreRelation, CoreA, project, block, pad] using hc.1

/-- Projecting the global action gives exactly the verified three-unit block action. -/
theorem project_act (g : RawAGauge.Parameters K) (o : Quadruple (Fin 5 → K)) :
    project (RawAGauge.act g o) = RawABRegularCore.act (restrictGauge g) (project o) := by
  ext i <;> fin_cases i <;> rfl

/-- Every full solution on this chart has three nonzero output scalar parameters. -/
theorem output_scalars (x y z t : Fin 5 → K) (o : Quadruple (Fin 5 → K))
    (h : InputChart x y z t) (ho : Solves x y z t o) :
    o.1 4 ≠ 0 ∧ o.2.1 4 ≠ 0 ∧ o.2.2.1 4 ≠ 0 :=
  RawAScalarComponents.parameters_ne_zero (x 4) (y 4) (z 4)
    (o.1 4) (o.2.1 4) (o.2.2.1 4) t o.2.2.2 h.2
    ((solves_iff_core_scalar x y z t o).1 ho).2

omit [Field K] in
private theorem eq_of_block_scalar (x y : Fin 5 → K)
    (hb : block x = block y) (hs : x 4 = y 4) : x = y := by
  funext i
  fin_cases i
  · exact congrFun hb 0
  · exact congrFun hb 1
  · exact congrFun hb 2
  · exact congrFun hb 3
  · exact hs

/-- Blocks and the three scalar parameters determine the full solution on this chart. -/
theorem eq_of_project_scalars (x y z t : Fin 5 → K) (h : InputChart x y z t)
    (o o' : Quadruple (Fin 5 → K)) (ho : Solves x y z t o) (ho' : Solves x y z t o')
    (hb : project o = project o')
    (hu4 : o.1 4 = o'.1 4) (hv4 : o.2.1 4 = o'.2.1 4)
    (hw4 : o.2.2.1 4 = o'.2.2.1 4) : o = o' := by
  have hu := eq_of_block_scalar o.1 o'.1 (congrArg Prod.fst hb) hu4
  have hv := eq_of_block_scalar o.2.1 o'.2.1
    (congrArg (fun p : Triple (Block K) ↦ p.2.1) hb) hv4
  have hw := eq_of_block_scalar o.2.2.1 o'.2.2.1
    (congrArg (fun p : Triple (Block K) ↦ p.2.2) hb) hw4
  obtain ⟨hn0, hn1, hn2⟩ := output_scalars x y z t o h ho
  obtain ⟨hn0', hn1', hn2'⟩ := output_scalars x y z t o' h ho'
  have hr := (RawAScalarComponents.relation_iff_paramR (x 4) (y 4) (z 4)
    (o.1 4) (o.2.1 4) (o.2.2.1 4) t o.2.2.2 hn0 hn1 hn2).1
    ((solves_iff_core_scalar x y z t o).1 ho).2
  have hr' := (RawAScalarComponents.relation_iff_paramR (x 4) (y 4) (z 4)
    (o'.1 4) (o'.2.1 4) (o'.2.2.1 4) t o'.2.2.2 hn0' hn1' hn2').1
    ((solves_iff_core_scalar x y z t o').1 ho').2
  rw [hu4, hv4, hw4] at hr
  exact Prod.ext hu (Prod.ext hv (Prod.ext hw (hr.trans hr'.symm)))

/-- Extend a block gauge by the three ratios of the desired nonzero scalar parameters. -/
def liftGauge (c : RawABRegularCore.Gauge K) (o o' : Quadruple (Fin 5 → K))
    (hs : o.1 4 ≠ 0 ∧ o.2.1 4 ≠ 0 ∧ o.2.2.1 4 ≠ 0)
    (hs' : o'.1 4 ≠ 0 ∧ o'.2.1 4 ≠ 0 ∧ o'.2.2.1 4 ≠ 0) : RawAGauge.Parameters K :=
  ![c 0, c 1, c 2,
    Units.mk0 (o'.1 4) hs'.1 / Units.mk0 (o.1 4) hs.1,
    Units.mk0 (o'.2.1 4) hs'.2.1 / Units.mk0 (o.2.1 4) hs.2.1,
    Units.mk0 (o'.2.2.1 4) hs'.2.2 / Units.mk0 (o.2.2.1 4) hs.2.2]

/-- The lifted action has exactly its original three block weights. -/
theorem restrict_liftGauge (c : RawABRegularCore.Gauge K) (o o' : Quadruple (Fin 5 → K))
    (hs : o.1 4 ≠ 0 ∧ o.2.1 4 ≠ 0 ∧ o.2.2.1 4 ≠ 0)
    (hs' : o'.1 4 ≠ 0 ∧ o'.2.1 4 ≠ 0 ∧ o'.2.2.1 4 ≠ 0) :
    restrictGauge (liftGauge c o o' hs hs') = c := by
  funext i
  fin_cases i <;> rfl

/-- Its last three weights send the scalar parameters to their specified target values. -/
theorem liftGauge_scalars (c : RawABRegularCore.Gauge K) (o o' : Quadruple (Fin 5 → K))
    (hs : o.1 4 ≠ 0 ∧ o.2.1 4 ≠ 0 ∧ o.2.2.1 4 ≠ 0)
    (hs' : o'.1 4 ≠ 0 ∧ o'.2.1 4 ≠ 0 ∧ o'.2.2.1 4 ≠ 0) :
    (RawAGauge.act (liftGauge c o o' hs hs') o).1 4 = o'.1 4 ∧
      (RawAGauge.act (liftGauge c o o' hs hs') o).2.1 4 = o'.2.1 4 ∧
      (RawAGauge.act (liftGauge c o o' hs hs') o).2.2.1 4 = o'.2.2.1 4 := by
  simp [RawAGauge.act, liftGauge, div_eq_mul_inv, hs.1, hs.2.1, hs.2.2]

/-- The six-unit action is free at every full solution on this chart. -/
theorem act_parameters_injective (x y z t : Fin 5 → K) (o : Quadruple (Fin 5 → K))
    (h : InputChart x y z t) (ho : Solves x y z t o) :
    Function.Injective (fun g : RawAGauge.Parameters K ↦ RawAGauge.act g o) := by
  obtain ⟨hdu, hv0, hv3, _⟩ := RawABRegularCore.output_pivots
    (project (x, y, z, t)) (project o) (core_regular x y z t h)
    (core_relation_of_solves x y z t o ho)
  obtain ⟨hs0, hs1, hs2⟩ := output_scalars x y z t o h ho
  intro g g' he
  have hp := congrArg project he
  rw [project_act, project_act] at hp
  have hc := RawABRegularCore.act_parameters_injective (project o) hdu hv0 hv3 hp
  funext i
  fin_cases i
  · exact congrFun hc 0
  · exact congrFun hc 1
  · exact congrFun hc 2
  · apply Units.ext
    exact mul_right_cancel₀ hs0
      (congrArg (fun r : Quadruple (Fin 5 → K) ↦ r.1 4) he)
  · apply Units.ext
    exact mul_right_cancel₀ hs1
      (congrArg (fun r : Quadruple (Fin 5 → K) ↦ r.2.1 4) he)
  · apply Units.ext
    exact mul_right_cancel₀ hs2
      (congrArg (fun r : Quadruple (Fin 5 → K) ↦ r.2.2.1 4) he)

/-- Exactly one six-unit gauge joins any two full raw solutions for the same regular input. -/
theorem existsUnique_gauge (x y z t : Fin 5 → K) (h : InputChart x y z t)
    (o o' : Quadruple (Fin 5 → K)) (ho : Solves x y z t o) (ho' : Solves x y z t o') :
    ∃! g : RawAGauge.Parameters K, RawAGauge.act g o = o' := by
  obtain ⟨c, hc, _⟩ := RawABRegularCore.existsUnique_gauge
    (project (x, y, z, t)) (project o) (project o') (core_regular x y z t h)
    (core_relation_of_solves x y z t o ho) (core_relation_of_solves x y z t o' ho')
  have hs := output_scalars x y z t o h ho
  have hs' := output_scalars x y z t o' h ho'
  let g := liftGauge c o o' hs hs'
  have hg : Solves x y z t (RawAGauge.act g o) := (RawAGauge.local_iff g x y z t o).2 ho
  have hp : project (RawAGauge.act g o) = project o' := by
    rw [project_act]
    change RawABRegularCore.act (restrictGauge (liftGauge c o o' hs hs')) (project o) = _
    rw [restrict_liftGauge]
    exact hc
  have hsc := liftGauge_scalars c o o' hs hs'
  have he : RawAGauge.act g o = o' :=
    eq_of_project_scalars x y z t h _ o' hg ho' hp hsc.1 hsc.2.1 hsc.2.2
  exact ⟨g, he, fun g' hg' ↦ act_parameters_injective x y z t o h ho (hg'.trans he.symm)⟩

/-- The full raw A relation on this chart is exactly the free orbit of literal selected A. -/
theorem solves_iff_unique_gauge (x y z t : Fin 5 → K) (h : InputChart x y z t)
    (o : Quadruple (Fin 5 → K)) :
    Solves x y z t o ↔
      ∃! g : RawAGauge.Parameters K, RawAGauge.act g (selectedA (x, y, z, t)) = o := by
  have hs : Solves x y z t (selectedA (x, y, z, t)) := selectedA_local x y z t h.1
  constructor
  · intro ho
    exact existsUnique_gauge x y z t h (selectedA (x, y, z, t)) o hs ho
  · rintro ⟨g, he, _⟩
    rw [← he]
    exact (RawAGauge.local_iff g x y z t _).2 hs

/-- Identity block with scalar one for the full-chart controls. -/
def identityControl : Fin 5 → K := ![1, 0, 0, 1, 1]

/-- Singular all-ones middle block, also with scalar one. -/
def singularControl : Fin 5 → K := ![1, 1, 1, 1, 1]

/-- The full orbit chart includes a singular middle input outside the earlier input chart. -/
theorem singular_control :
    InputChart (identityControl (K := K)) singularControl identityControl (fun _ ↦ 1) ∧
      abDet (singularControl (K := K)) = 0 ∧
      ¬ RawAParametrization.InputChart
        (identityControl (K := K)) singularControl identityControl (fun _ ↦ 1) := by
  norm_num [InputChart, RawAParametrization.InputChart, ABRegular,
    RawAScalarComponents.InputTorus, identityControl, singularControl, abDet, abDenom,
    RawACoreParametrization.Chart, RawACoreParametrization.fromInputs,
    RawACoreParametrization.pivotJ, RawACoreParametrization.pivotE,
    RawACoreParametrization.minorL]

/-- Invertible swap block with scalar one for the zero-first-coordinate control. -/
def zeroFirstControl : Fin 5 → K := ![0, 1, 1, 0, 1]

/-- A zero first source product is also allowed, while the earlier chart excludes it. -/
theorem zero_first_control :
    InputChart (zeroFirstControl (K := K)) identityControl identityControl (fun _ ↦ 1) ∧
      zeroFirstControl (K := K) 0 * identityControl (K := K) 0 = 0 ∧
      ¬ RawAParametrization.InputChart
        (zeroFirstControl (K := K)) identityControl identityControl (fun _ ↦ 1) := by
  norm_num [InputChart, RawAParametrization.InputChart, ABRegular,
    RawAScalarComponents.InputTorus, identityControl, zeroFirstControl, abDet, abDenom,
    RawACoreParametrization.Chart, RawACoreParametrization.fromInputs,
    RawACoreParametrization.pivotJ, RawACoreParametrization.pivotE,
    RawACoreParametrization.minorL]

end IntegrableSystems.Simplex.TrackT.RawABRegularFibres
