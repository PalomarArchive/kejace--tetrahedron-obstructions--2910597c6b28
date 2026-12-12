module

public import IntegrableSystems.Simplex.TrackT.LaxFamilyObstruction
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Tactic

/-!
# Symmetric exponent-three group counterexample in `C₃ × S₃ × S₃` (order `108`)

This improves the exponent-three affine counterexample family from `S₃⁵` (order `7776`) to
`C₃ × S₃ × S₃` (order `108`, a `72×` reduction), using only three distinct factor maps with
opposite-plane symmetry `L₀ = L₅`, `L₁ = L₄`, `L₂ = L₃`.

The construction works uniformly for every nontrivial abelian group `V` of exponent `3`,
with ambient group `Multiplicative V × Equiv.Perm V × Equiv.Perm V` and involutive local
map `R (x, y, z) = (x - y - z, x + z, -x - y + z)`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.OP7Smallest.Order108ExponentThreeGroup

open GroupTetrahedronMaps RefactorizationPrinciple LocalUniqueness

variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]

/-- The ambient group `V × Perm V × Perm V` (for `V = ZMod 3`, isomorphic to `C₃ × S₃ × S₃`
of order `108`). -/
abbrev Ambient (V : Type*) := Multiplicative V × Equiv.Perm V × Equiv.Perm V

/-- A translation or translated reflection on `V`. -/
def affine (negative : Bool) (offset : V) : Equiv.Perm V where
  toFun y := (if negative then -y else y) + offset
  invFun y := if negative then -y + offset else y - offset
  left_inv := by cases negative <;> intro y <;> simp
  right_inv := by cases negative <;> intro y <;> simp

/-- The six factor maps, with opposite-plane symmetry `L₀ = L₅`, `L₁ = L₄`, `L₂ = L₃`. -/
def factors : Fin 6 → V → Ambient V
  | 0, x => (Multiplicative.ofAdd x, affine false x, affine false x)
  | 1, x => (Multiplicative.ofAdd x, affine false x, affine true 0)
  | 2, x => (Multiplicative.ofAdd x, affine true 0,  affine false x)
  | 3, x => (Multiplicative.ofAdd x, affine true 0,  affine false x)
  | 4, x => (Multiplicative.ofAdd x, affine false x, affine true 0)
  | 5, x => (Multiplicative.ofAdd x, affine false x, affine false x)

omit [Module (ZMod 3) V] in
/-- Opposite planes share identical factor maps. -/
theorem factors_symm (x : V) :
    factors 5 x = factors 0 x ∧ factors 4 x = factors 1 x ∧ factors 3 x = factors 2 x :=
  ⟨rfl, rfl, rfl⟩

/-- The common linear local map on `V³`. -/
def map (q : Triple V) : Triple V :=
  (q.1 - q.2.1 - q.2.2, q.1 + q.2.2, -q.1 - q.2.1 + q.2.2)

/-- The four ordered factor triples of `T-GROUP`. -/
def face : Fin 4 → Triple (Fin 6) := ![(0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5)]

/-- The forward three-factor product on face `f`. -/
def forward (f : Fin 4) (q : Triple V) : Ambient V :=
  factors (face f).1 q.1 * factors (face f).2.1 q.2.1 * factors (face f).2.2 q.2.2

/-- Explicit left inverse of `forward f`, reading only the `Multiplicative V` coordinate
and the evaluations at `0` of the two permutation coordinates. -/
def decode (f : Fin 4) (g : Ambient V) : Triple V :=
  let c0 := Multiplicative.toAdd g.1
  let c1 := g.2.1 0
  let c2 := g.2.2 0
  match f with
  | 0 =>
    let w := c0 - c1
    let u := c2 + w
    (u, c1 - u, w)
  | 1 =>
    let w := c0 - c2
    let u := c1 + w
    (u, c2 - u, w)
  | 2 =>
    let u := c0 + c2
    let w := u - c1
    (u, -c2 - w, w)
  | 3 =>
    let u := c0 + c1
    let w := u - c2
    (u, -c1 - w, w)

omit [Module (ZMod 3) V] in
/-- Every forward three-factor product has the displayed left inverse. -/
theorem decode_forward (f : Fin 4) (q : Triple V) : decode f (forward f q) = q := by
  rcases q with ⟨u, v, w⟩
  fin_cases f <;>
    simp [decode, forward, face, factors, affine, Equiv.Perm.mul_apply] <;>
    exact ⟨by abel, by abel, by abel⟩

/-- Existence of the local refactorization on every face, using only the exponent-3 identity. -/
theorem exists_face (f : Fin 4) (q : Triple V) :
    LocalRelation factors (face f).1 (face f).2.1 (face f).2.2 q (map q) := by
  rcases q with ⟨x, y, z⟩
  fin_cases f
  all_goals
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply Multiplicative.toAdd.injective
      simp [face, factors, map]
      module_nf with ZMod 3
      simp [show (2 : ZMod 3) = -1 by decide]
    · ext t
      simp [face, factors, affine, map, Equiv.Perm.mul_apply]
      module_nf with ZMod 3
      all_goals try norm_num
      all_goals try simp [show (2 : ZMod 3) = -1 by decide]
    · ext t
      simp [face, factors, affine, map, Equiv.Perm.mul_apply]
      module_nf with ZMod 3
      all_goals try norm_num
      all_goals try simp [show (2 : ZMod 3) = -1 by decide]

omit [Module (ZMod 3) V] in
/-- Every forward product is injective on `V³`. -/
theorem forward_injective (f : Fin 4) : Function.Injective (forward (V := V) f) :=
  (show Function.LeftInverse (decode f) (forward f) from decode_forward f).injective

/-- Global local iff on every face. -/
theorem local_iff (f : Fin 4) (q q' : Triple V) :
    LocalRelation factors (face f).1 (face f).2.1 (face f).2.2 q q' ↔ q' = map q :=
  ⟨fun h ↦ forward_injective f (h.symm.trans (exists_face f q)),
    fun h ↦ h.symm ▸ exists_face f q⟩

/-- The literal four-face `UniqueLocalSolution` premise holds globally. -/
theorem uniqueLocalSolution : UniqueLocalSolution (factors (V := V)) map where
  refactorizes := {
    face123 := fun q _ ↦ exists_face 0 q
    face124 := fun q _ ↦ exists_face 1 q
    face134 := fun q _ ↦ exists_face 2 q
    face234 := fun q _ ↦ exists_face 3 q }
  unique123 := fun q q' ↦ (local_iff 0 q q').mp
  unique124 := fun q q' ↦ (local_iff 1 q q').mp
  unique134 := fun q q' ↦ (local_iff 2 q q').mp
  unique234 := fun q q' ↦ (local_iff 3 q q').mp

omit [Module (ZMod 3) V] in
/-- All three opposite pairs commute for every pair of labels. -/
theorem disjointCommute : DisjointCommute (factors (V := V)) := by
  constructor <;> intro a b
  all_goals
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply Multiplicative.toAdd.injective
      simp [factors, add_comm]
    · ext t; simp [factors, affine, Equiv.Perm.mul_apply, add_comm, add_left_comm]
    · ext t; simp [factors, affine, Equiv.Perm.mul_apply, add_comm, add_left_comm]

omit [Module (ZMod 3) V] in
/-- Every factor map is injective. -/
theorem factors_injective (i : Fin 6) : Function.Injective (factors (V := V) i) := by
  intro x y h
  have h1 := congrArg (fun g : Ambient V ↦ Multiplicative.toAdd g.1) h
  fin_cases i <;> simpa [factors] using h1

/-- The local map is an involution on every `ZMod 3`-module. -/
theorem map_involutive : Function.Involutive (map (V := V)) := by
  intro ⟨x, y, z⟩
  simp only [map, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  all_goals module_nf with ZMod 3
  all_goals first
    | (simp [show (2 : ZMod 3) = -1 by decide]; done)
    | (simp; left; decide)

/-- Left tetrahedron path on `![a, 0, 0, 0, 0, 0]`. -/
theorem left_path_control (a : V) :
    leftPath map ![a, 0, 0, 0, 0, 0] = ![a, 0, -a, a, 0, 0] := by
  ext i
  fin_cases i <;>
    simp [leftPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, map]
  all_goals module_nf with ZMod 3
  all_goals first
    | (simp [show (2 : ZMod 3) = -1 by decide]; done)
    | (simp; left; decide)

omit [Module (ZMod 3) V] in
/-- Right tetrahedron path on `![a, 0, 0, 0, 0, 0]`. -/
theorem right_path_control (a : V) :
    rightPath map ![a, 0, 0, 0, 0, 0] = ![a, a, -a, a, -a, 0] := by
  ext i
  fin_cases i <;>
    simp [rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple, map]

/-- Any nonzero element witnesses a tetrahedron failure. -/
theorem not_isTetrahedronMap [Nontrivial V] : ¬ IsTetrahedronMap (map (V := V)) :=
  fun h ↦ (exists_ne (0 : V)).elim fun a ha ↦
    ha (congrFun ((left_path_control a).symm.trans ((h _).trans (right_path_control a))) 1).symm

/-- The group folklore claim fails for every nontrivial `ZMod 3`-module in `Ambient V`. -/
theorem not_folkloreClaim [Nontrivial V] : ¬ FolkloreClaim V (Ambient V) :=
  fun h ↦ not_isTetrahedronMap (h factors map disjointCommute uniqueLocalSolution)

/-- Derived from the exponent-3 hypothesis alone. -/
theorem not_folklore_of_exponent_three (A : Type*) [AddCommGroup A] [Nontrivial A]
    (h : ∀ a : A, (3 : ℕ) • a = 0) : ¬ FolkloreClaim A (Ambient A) := by
  let : Module (ZMod 3) A := AddCommGroup.zmodModule h
  exact not_folkloreClaim (V := A)

/-- For `V = ZMod 3`, the ambient group `C₃ × S₃ × S₃` has exact order `108`. -/
theorem card_ambient_zmod3 : Fintype.card (Ambient (ZMod 3)) = 108 := by
  simp [Ambient, Fintype.card_perm]
  decide

/-- Existential summary: `T-GROUP` fails on `ZMod 3` in a finite group of order `108`. -/
theorem exists_zmod3_counterexample_card_108 :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G),
      Fintype.card G = 108 ∧ ¬ FolkloreClaim (ZMod 3) G :=
  ⟨Ambient (ZMod 3), inferInstance, inferInstance, card_ambient_zmod3, not_folkloreClaim⟩

end IntegrableSystems.Simplex.OP7Smallest.Order108ExponentThreeGroup
