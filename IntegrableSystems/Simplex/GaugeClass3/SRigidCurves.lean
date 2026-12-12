module

public import IntegrableSystems.Simplex.GaugeClass3.CurveRigid
public import IntegrableSystems.Simplex.GaugeClass3.Diagonal

/-!
# S-RIGID holds on the affine line

Over an algebraically closed field of characteristic zero, every polynomial curve family `A` on
`𝔸¹` satisfying the hypotheses of `TGL2Birational.BirationalClaim K 1` (`det A ≠ 0`, generically
unique output `R`, generically unique input `R'`)

* is right rigid at every label with invertible block, or left rigid at every such label
  (`birational_curve_rigid'`), hence generically one-sidedly rigid
  (`birational_curve_genericallyRigid'`);
* and its local map satisfies the tetrahedron equation at a generic state
  (`TGL2BirCurveFinal.birationalClaim_one`).

So on curves both sides of S-RIGID hold: birational curve families are always tetrahedron
families and always one-sidedly rigid (`sRigid_curves`). The non-diagonal case is
`CurveRigid.lean`; diagonal families are never birational (`false_of_diag`, `Diagonal.lean`).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass3

open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic (Generically evalBlock tripleOf stateOf)

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
  (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) K))
  (R R' : Triple (Fin 1 → K) → Triple (Fin 1 → K)) (hA : A.det ≠ 0)
  (hloc : Generically fun x : Fin 3 × Fin 1 → K ↦
    ∀ q' : Triple (Fin 1 → K), LocalEquation (evalBlock A) (tripleOf x) q' ↔ q' = R (tripleOf x))
  (hinv : Generically fun x : Fin 3 × Fin 1 → K ↦
    ∀ q : Triple (Fin 1 → K), LocalEquation (evalBlock A) q (tripleOf x) ↔ q = R' (tripleOf x))
include hA hloc hinv

/-- **S-RIGID on curves, pointwise form.** -/
theorem birational_curve_rigid' :
    (∀ p, (evalBlock A p).det ≠ 0 → RightRigidAt (evalBlock A) p) ∨
      (∀ p, (evalBlock A p).det ≠ 0 → LeftRigidAt (evalBlock A) p) :=
  birational_curve_rigid A R R' hA hloc hinv fun h ↦ false_of_diag A h.1 h.2 hA R hloc

/-- **S-RIGID on curves, generic form.** -/
theorem birational_curve_genericallyRigid' : GenericallyRightRigid A ∨ GenericallyLeftRigid A :=
  birational_curve_genericallyRigid A R R' hA hloc hinv fun h ↦ false_of_diag A h.1 h.2 hA R hloc

/-- **S-RIGID on the affine line.** A birational polynomial curve family is generically
one-sidedly rigid, and its local map satisfies the tetrahedron equation generically. -/
theorem sRigid_curves :
    (GenericallyRightRigid A ∨ GenericallyLeftRigid A) ∧
      Generically fun x : Fin 6 × Fin 1 → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x) :=
  ⟨birational_curve_genericallyRigid' A R R' hA hloc hinv,
    TGL2BirCurveFinal.birationalClaim_one A R R' hA hloc hinv⟩

end IntegrableSystems.Simplex.GaugeClass3
