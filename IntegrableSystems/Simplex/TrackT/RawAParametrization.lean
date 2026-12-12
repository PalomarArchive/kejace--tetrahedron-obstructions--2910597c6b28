module

public import IntegrableSystems.Simplex.TrackT.RawACoreParametrization
public import IntegrableSystems.Simplex.TrackT.RawAScalarComponents

/-!
# An exact six-unit chart of the full raw shape-A correspondence

Combine the already proved core chart with the scalar input torus. The output
contains all twenty coordinates of the original 6 × 6 local equation. Six
nonzero parameters are read back from six specified output coordinates.
Exceptional input loci and algebraic component claims remain separate.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.RawAParametrization

open LocalTetrahedron3x3 LocalTetrahedron3x3.Selected

open RawACoreParametrization RawAScalarComponents

variable {K : Type*} [Field K]

/-- Exactly the intersection of the verified core input chart and scalar input torus. -/
def InputChart (x y z t : Fin 5 → K) : Prop :=
  Chart (fromInputs x y z) ∧ InputTorus (x 4) (y 4) (z 4) t

/-- All six coordinates of a parameter tuple are units in the field. -/
def UnitParameters (p : Fin 6 → K) : Prop := ∀ i, p i ≠ 0

/-- The original raw local equation, with its four output factors packaged together. -/
def Solves (x y z t : Fin 5 → K) (o : Quadruple (Fin 5 → K)) : Prop :=
  LocalEquation shapeA x y z t o.1 o.2.1 o.2.2.1 o.2.2.2

/-- The full twenty-coordinate output associated with six parameters. -/
def param (x y z t : Fin 5 → K) (p : Fin 6 → K) : Quadruple (Fin 5 → K) :=
  (Fin.snoc (paramU (fromInputs x y z) (p 0) (p 2)) (p 3),
    Fin.snoc (paramV (fromInputs x y z) (p 0) (p 1)) (p 4),
    Fin.snoc (paramW (fromInputs x y z) (p 1) (p 2)) (p 5),
    paramR (x 4) (y 4) (z 4) t (p 3) (p 4) (p 5))

/-- Parameter recovery in source coordinates: `(v₁,v₄,w₁,u₅,v₅,w₅)`. -/
def recover (o : Quadruple (Fin 5 → K)) : Fin 6 → K :=
  ![o.2.1 0, o.2.1 3, o.2.2.1 0, o.1 4, o.2.1 4, o.2.2.1 4]

/-- The packaged local equation has exactly the established core/scalar split. -/
theorem solves_iff_core_scalar (x y z t : Fin 5 → K) (o : Quadruple (Fin 5 → K)) :
    Solves x y z t o ↔ CoreA x y z o.1 o.2.1 o.2.2.1 ∧
      RawAScalarComponents.Relation (x 4) (y 4) (z 4) (o.1 4) (o.2.1 4) (o.2.2.1 4) t o.2.2.2 :=
  (localEquation_shapeA_iff x y z t o.1 o.2.1 o.2.2.1 o.2.2.2).trans
    (corrA_iff_core_scalar x y z t o.1 o.2.1 o.2.2.1 o.2.2.2)

/-- The six parameters are recovered without any chart or nonzero hypotheses. -/
theorem recover_param (x y z t : Fin 5 → K) (p : Fin 6 → K) :
    recover (param x y z t p) = p := by
  ext i
  fin_cases i <;> rfl

/-- The full parametrization is injective even before imposing any chart conditions. -/
theorem param_injective (x y z t : Fin 5 → K) : Function.Injective (param x y z t) :=
  fun p q h ↦ (recover_param x y z t p).symm.trans
    ((congrArg recover h).trans (recover_param x y z t q))

/-- Every six-unit parameter tuple gives a solution of the original local matrix equation. -/
theorem param_solves (x y z t : Fin 5 → K) (p : Fin 6 → K)
    (hc : InputChart x y z t) (hp : UnitParameters p) : Solves x y z t (param x y z t p) :=
  let hcore : CoreA x y z (param x y z t p).1 (param x y z t p).2.1
      (param x y z t p).2.2.1 :=
    (relation_fromInputs x y z _ _ _).1
      (by
        simpa only [param, Fin.snoc_castSucc] using
          RawACoreParametrization.relation_param (fromInputs x y z) (p 0) (p 1) (p 2)
            hc.1.2.2.1 hc.1.2.2.2 (hp 0) (hp 1) (hp 2))
  let hscalar : RawAScalarComponents.Relation (x 4) (y 4) (z 4)
      ((param x y z t p).1 4) ((param x y z t p).2.1 4)
      ((param x y z t p).2.2.1 4) t (param x y z t p).2.2.2 := by
    simpa [param, Fin.snoc] using
      RawAScalarComponents.relation_param (x 4) (y 4) (z 4) t (p 3) (p 4) (p 5)
        (hp 3) (hp 4) (hp 5)
  (solves_iff_core_scalar x y z t _).2 ⟨hcore, hscalar⟩

/-- Every solution on the stated input chart has six nonzero recovered parameters. -/
theorem recover_units (x y z t : Fin 5 → K) (o : Quadruple (Fin 5 → K))
    (hc : InputChart x y z t) (ho : Solves x y z t o) : UnitParameters (recover o) :=
  let hsplit := (solves_iff_core_scalar x y z t o).1 ho
  let hcore := (relation_fromInputs x y z o.1 o.2.1 o.2.2.1).2 hsplit.1
  let hn := RawACoreParametrization.relation_parameters_ne_zero
    (fromInputs x y z) _ _ _ hc.1 hcore
  let hs := parameters_ne_zero (x 4) (y 4) (z 4)
    (o.1 4) (o.2.1 4) (o.2.2.1 4) t o.2.2.2 hc.2 hsplit.2
  by
    simpa [UnitParameters, recover, Fin.forall_fin_succ] using
      And.intro hn.1 (And.intro hn.2.1
        (And.intro hn.2.2 (And.intro hs.1 (And.intro hs.2.1 hs.2.2))))

/-- Every full raw-A solution is reconstructed from the six designated output coordinates. -/
theorem reconstruct (x y z t : Fin 5 → K) (o : Quadruple (Fin 5 → K))
    (hc : InputChart x y z t) (ho : Solves x y z t o) : o = param x y z t (recover o) :=
  let hsplit := (solves_iff_core_scalar x y z t o).1 ho
  let hcore := (relation_fromInputs x y z o.1 o.2.1 o.2.2.1).2 hsplit.1
  let he := relation_reconstruct (fromInputs x y z) _ _ _ hc.1 hcore
  let hs := (relation_iff_parameters (x 4) (y 4) (z 4)
    (o.1 4) (o.2.1 4) (o.2.2.1 4) t o.2.2.2 hc.2).1 hsplit.2
  let hu := (Fin.snoc_init_self o.1).symm.trans
    (congrArg (fun b : Fin 4 → K ↦ (Fin.snoc b (o.1 4) : Fin 5 → K)) he.1)
  let hv := (Fin.snoc_init_self o.2.1).symm.trans
    (congrArg (fun b : Fin 4 → K ↦ (Fin.snoc b (o.2.1 4) : Fin 5 → K)) he.2.1)
  let hw := (Fin.snoc_init_self o.2.2.1).symm.trans
    (congrArg (fun b : Fin 4 → K ↦ (Fin.snoc b (o.2.2.1 4) : Fin 5 → K)) he.2.2)
  Prod.ext hu (Prod.ext hv (Prod.ext hw hs.2.2.2))

/-- Exact full-correspondence classification on the stated chart,
with unique six-unit parameters. -/
theorem solves_iff_exists_unique (x y z t : Fin 5 → K) (o : Quadruple (Fin 5 → K))
    (hc : InputChart x y z t) :
    Solves x y z t o ↔ ∃! p : Fin 6 → K, UnitParameters p ∧ o = param x y z t p :=
  ⟨fun ho ↦ ⟨recover o, ⟨recover_units x y z t o hc ho, reconstruct x y z t o hc ho⟩,
    fun p hp ↦ ((congrArg recover hp.2).trans (recover_param x y z t p)).symm⟩,
    fun ⟨p, ⟨hp, he⟩, _⟩ ↦ he.symm ▸ param_solves x y z t p hc hp⟩

/-- Every input in the combined chart admits a raw local-equation solution over its field. -/
theorem solution_exists (x y z t : Fin 5 → K) (hc : InputChart x y z t) :
    ∃ o, Solves x y z t o :=
  ⟨param x y z t (fun _ ↦ 1), param_solves x y z t _ hc (fun _ ↦ one_ne_zero)⟩

/-- Actual source inputs lie in the combined chart and admit a solution over every field. -/
theorem source_control :
    InputChart ![(1 : K), 1, 0, 1, 1] ![1, 0, 0, 1, 1] ![1, 0, 1, 1, 1] (fun _ ↦ 1) ∧
      ∃ o, Solves ![(1 : K), 1, 0, 1, 1] ![1, 0, 0, 1, 1] ![1, 0, 1, 1, 1]
        (fun _ ↦ 1) o :=
  let hc : InputChart ![(1 : K), 1, 0, 1, 1] ![1, 0, 0, 1, 1]
      ![1, 0, 1, 1, 1] (fun _ ↦ 1) :=
    ⟨chart_fromInputs_control, inputTorus_control⟩
  ⟨hc, solution_exists _ _ _ _ hc⟩

end IntegrableSystems.Simplex.TrackT.RawAParametrization
