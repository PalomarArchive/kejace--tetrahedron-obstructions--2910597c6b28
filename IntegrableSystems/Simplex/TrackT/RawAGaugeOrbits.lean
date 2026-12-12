module

public import IntegrableSystems.Simplex.TrackT.RawAGauge
public import IntegrableSystems.Simplex.TrackT.RawAParametrization

/-!
# Unique gauge transport on the exact raw-A parametrization chart

The global action is restricted to the already specified input chart of
`RawAParametrization`. Its six recovered coordinates are nonzero there.
No assertion about exceptional fibres or algebraic components is made.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.RawAGaugeOrbits

open LocalTetrahedron3x3 RawAGauge RawAParametrization

variable {K : Type*} [Field K]

/-- The unique candidate gauge between two nonzero six-coordinate tuples. -/
def parameterGauge (p q : Fin 6 → K) (hp : UnitParameters p) (hq : UnitParameters q) :
    Parameters K :=
  ![Units.mk0 (p 0) (hp 0) / Units.mk0 (q 0) (hq 0),
    Units.mk0 (p 2) (hp 2) / Units.mk0 (q 2) (hq 2),
    Units.mk0 (q 1) (hq 1) / Units.mk0 (p 1) (hp 1),
    Units.mk0 (q 3) (hq 3) / Units.mk0 (p 3) (hp 3),
    Units.mk0 (q 4) (hq 4) / Units.mk0 (p 4) (hp 4),
    Units.mk0 (q 5) (hq 5) / Units.mk0 (p 5) (hp 5)]

/-- These six unit ratios transport the recovered coordinates exactly. -/
theorem scale_parameterGauge (p q : Fin 6 → K) (hp : UnitParameters p)
    (hq : UnitParameters q) : scaleCoordinates (parameterGauge p q hp hq) p = q := by
  change ∀ i, p i ≠ 0 at hp
  funext i
  fin_cases i <;>
    simp [scaleCoordinates, parameterGauge, div_eq_mul_inv, hp, mul_comm]

/-- Nonzero readback coordinates determine all six gauge parameters. -/
theorem scale_parameters_injective (p : Fin 6 → K) (hp : UnitParameters p) :
    Function.Injective (fun g : Parameters K ↦ scaleCoordinates g p) := by
  intro g h he
  funext i
  fin_cases i
  · apply inv_injective
    apply Units.ext
    exact mul_right_cancel₀ (hp 0) (congrFun he 0)
  · apply inv_injective
    apply Units.ext
    exact mul_right_cancel₀ (hp 2) (congrFun he 2)
  · apply Units.ext
    exact mul_right_cancel₀ (hp 1) (congrFun he 1)
  · apply Units.ext
    exact mul_right_cancel₀ (hp 3) (congrFun he 3)
  · apply Units.ext
    exact mul_right_cancel₀ (hp 4) (congrFun he 4)
  · apply Units.ext
    exact mul_right_cancel₀ (hp 5) (congrFun he 5)

/-- The parametrization's recovery function is the already verified gauge readback. -/
theorem recover_act (g : Parameters K) (o : Quadruple (Fin 5 → K)) :
    recover (act g o) = scaleCoordinates g (recover o) := readCoordinates_act g o

/-- The gauge action is free at every output whose six recovered coordinates are nonzero. -/
theorem act_parameters_injective (o : Quadruple (Fin 5 → K))
    (ho : UnitParameters (recover o)) : Function.Injective (fun g : Parameters K ↦ act g o) := by
  intro g h he
  apply scale_parameters_injective (recover o) ho
  exact (recover_act g o).symm.trans ((congrArg recover he).trans (recover_act h o))

/-- On the existing input chart, precisely one six-unit gauge joins any two raw solutions. -/
theorem existsUnique_gauge (x y z t : Fin 5 → K) (hc : InputChart x y z t)
    (o o' : Quadruple (Fin 5 → K)) (ho : Solves x y z t o) (ho' : Solves x y z t o') :
    ∃! g : Parameters K, act g o = o' := by
  have hp := recover_units x y z t o hc ho
  have hq := recover_units x y z t o' hc ho'
  let g := parameterGauge (recover o) (recover o') hp hq
  have hg : Solves x y z t (act g o) := (local_iff g x y z t o).2 ho
  have hr : recover (act g o) = recover o' :=
    (recover_act g o).trans (scale_parameterGauge (recover o) (recover o') hp hq)
  have he : act g o = o' := by
    calc
      act g o = param x y z t (recover (act g o)) := reconstruct x y z t _ hc hg
      _ = param x y z t (recover o') := congrArg (param x y z t) hr
      _ = o' := (reconstruct x y z t o' hc ho').symm
  exact ⟨g, he, fun h hh ↦ act_parameters_injective o hp (hh.trans he.symm)⟩

end IntegrableSystems.Simplex.TrackT.RawAGaugeOrbits
