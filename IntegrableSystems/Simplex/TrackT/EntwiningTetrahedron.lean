module

public import IntegrableSystems.Simplex.GroupTetrahedronMaps
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Entwining tetrahedron maps and a source symmetry counterexample

The arbitrary-set definition uses the exact path convention of
`GroupTetrahedronMaps`. Kassotakis, arXiv:2410.06888, §2, Theorem 2.1,
equation `es3`, fails for a general simultaneous symmetry: an explicit
bijective symmetry of a tetrahedron map on `ZMod 5` gives unequal paths.
No invertibility or field structure is built into the general definitions.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.EntwiningTetrahedron

open RefactorizationPrinciple GroupTetrahedronMaps

variable {X : Type*}

/-- The four successive supported updates, in the existing left-path convention. -/
def leftPath (T₁ T₂ T₃ T₄ : Triple X → Triple X) (s : State X) : State X :=
  step₂₃₄ T₄ (step₁₃₄ T₃ (step₁₂₄ T₂ (step₁₂₃ T₁ s)))

/-- The same four supported updates in reverse order. -/
def rightPath (T₁ T₂ T₃ T₄ : Triple X → Triple X) (s : State X) : State X :=
  step₁₂₃ T₁ (step₁₂₄ T₂ (step₁₃₄ T₃ (step₂₃₄ T₄ s)))

/-- The arbitrary-set entwining equation, with maps on placements 123, 145, 246, 356. -/
def Entwining (T₁ T₂ T₃ T₄ : Triple X → Triple X) : Prop :=
  ∀ s, leftPath T₁ T₂ T₃ T₄ s = rightPath T₁ T₂ T₃ T₄ s

/-- The constant case is exactly the existing tetrahedron-map definition. -/
theorem constant_iff (T : Triple X → Triple X) :
    Entwining T T T T ↔ IsTetrahedronMap T := Iff.rfl

/-- Apply a unary map simultaneously to all three coordinates. -/
def mapAll (φ : X → X) (q : Triple X) : Triple X := (φ q.1, φ q.2.1, φ q.2.2)

/-- Source definition `def_sym`: simultaneous commutation, with no invertibility condition. -/
def Symmetry (T : Triple X → Triple X) (φ : X → X) : Prop :=
  ∀ q, T (mapAll φ q) = mapAll φ (T q)

/-- Apply the unary map to exactly one of the three local coordinates. -/
def mapCoordinate (i : Fin 3) (φ : X → X) (q : Triple X) : Triple X :=
  (if i = 0 then φ q.1 else q.1,
    if i = 1 then φ q.2.1 else q.2.1,
    if i = 2 then φ q.2.2 else q.2.2)

/-- The source overline convention: apply the unary map before the triple map. -/
def pre (i : Fin 3) (T : Triple X → Triple X) (φ : X → X) : Triple X → Triple X :=
  T ∘ mapCoordinate i φ

/-- The source underline convention: apply the unary map after the triple map. -/
def post (i : Fin 3) (T : Triple X → Triple X) (φ : X → X) : Triple X → Triple X :=
  mapCoordinate i φ ∘ T

/-- The additive abelian-group version of the existing group map `T₁`. -/
def additiveT {A : Type*} [AddCommGroup A] (q : Triple A) : Triple A :=
  (q.2.1, q.1, q.2.1 + q.2.2 - q.1)

/-- This concrete map satisfies the existing tetrahedron identity over every abelian group. -/
theorem additiveT_tetrahedron {A : Type*} [AddCommGroup A] :
    IsTetrahedronMap (additiveT (A := A)) := by
  intro s
  funext i
  fin_cases i <;>
    simp [RefactorizationPrinciple.leftPath, RefactorizationPrinciple.rightPath,
      step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, Function.update,
      additiveT]
  all_goals abel

/-- A bijection of the five-element carrier which is not an involution. -/
def finiteSymmetry (x : ZMod 5) : ZMod 5 := 2 * x

/-- Doubling commutes with the simultaneous additive tetrahedron map. -/
theorem finiteSymmetry_symmetry : Symmetry additiveT finiteSymmetry := by
  rintro ⟨x, y, z⟩
  simp [additiveT, mapAll, finiteSymmetry, mul_add, mul_sub]

/-- The counterexample does not arise from failure of bijectivity. -/
theorem finiteSymmetry_bijective : Function.Bijective finiteSymmetry := by
  decide

/-- The source's mixed equation `es3` fails for this tetrahedron map and symmetry. -/
theorem source_es3_counterexample :
    ¬ Entwining (pre 0 additiveT finiteSymmetry) additiveT
      (post 1 additiveT finiteSymmetry) (post 1 additiveT finiteSymmetry) := by
  intro h
  have he := congrArg (fun s : State (ZMod 5) ↦ s 1) (h ![0, 1, 0, 0, 0, 0])
  norm_num [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
    onTriple, readTriple, Function.update, pre, post, mapCoordinate,
    additiveT, finiteSymmetry] at he
  exact (by decide : (1 : ZMod 5) ≠ 4) he

/-- The same map and bijective symmetry also refute source equation `es4`. -/
theorem source_es4_counterexample :
    ¬ Entwining (pre 1 additiveT finiteSymmetry) (pre 1 additiveT finiteSymmetry)
      additiveT (post 2 additiveT finiteSymmetry) := by
  intro h
  have he := congrArg (fun s : State (ZMod 5) ↦ s 5) (h ![0, 1, 0, 0, 0, 0])
  norm_num [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
    onTriple, readTriple, Function.update, pre, post, mapCoordinate,
    additiveT, finiteSymmetry] at he
  exact (by decide : (4 : ZMod 5) ≠ 1) he

/-- The same map and bijective symmetry also refute source equation `es6`. -/
theorem source_es6_counterexample :
    ¬ Entwining (post 0 additiveT finiteSymmetry) additiveT
      (pre 1 additiveT finiteSymmetry) (pre 1 additiveT finiteSymmetry) := by
  intro h
  have he := congrArg (fun s : State (ZMod 5) ↦ s 1) (h ![0, 1, 0, 0, 0, 0])
  norm_num [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
    onTriple, readTriple, Function.update, pre, post, mapCoordinate,
    additiveT, finiteSymmetry] at he
  exact (by decide : (4 : ZMod 5) ≠ 1) he

/-- The same map and bijective symmetry also refute source equation `es7`. -/
theorem source_es7_counterexample :
    ¬ Entwining (post 1 additiveT finiteSymmetry) (post 1 additiveT finiteSymmetry)
      additiveT (pre 2 additiveT finiteSymmetry) := by
  intro h
  have he := congrArg (fun s : State (ZMod 5) ↦ s 5) (h ![0, 1, 0, 0, 0, 0])
  norm_num [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
    onTriple, readTriple, Function.update, pre, post, mapCoordinate,
    additiveT, finiteSymmetry] at he
  exact (by decide : (2 : ZMod 5) ≠ 4) he

end IntegrableSystems.Simplex.TrackT.EntwiningTetrahedron
