module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.Candidates
public import IntegrableSystems.Simplex.TetrahedronPolytopes.PolytopeGeometry

/-! The polytopes in the classification, with the negative triangle given
literally by negation. The checked list uses its translate by (1,1,1). -/

@[expose] public section

open scoped Pointwise
namespace IntegrableSystems.Simplex.TetrahedronPolytopes

def d0T : Finset Z3 := {![0, 0, 1], ![0, 1, 0], ![1, 0, 0]}
def d0MinusT : Finset Z3 := d0T.image Neg.neg
def d0D2 : Finset Z3 := {![0, 0, 1], ![0, 1, 1], ![1, 0, 0], ![1, 0, 1]}
def d0D3 : Finset Z3 := {![0, 1, 0], ![0, 1, 1], ![1, 0, 0], ![1, 1, 0]}

def b0B1 : Finset Z3 := {![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![1, 0, 1]}
def b0B2 : Finset Z3 := {![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 1, 0]}
def b0B3 : Finset Z3 := {![0, 1, 1], ![0, 2, 0], ![1, 0, 1]}
def b0B4 : Finset Z3 := {![0, 2, 0], ![1, 0, 1], ![1, 1, 0]}

theorem d0Survivors_named :
    d0Survivors = {d0T, {![1, 1, 1]} + d0MinusT, d0D2, d0D3} := by decide

theorem b0Survivors_named : b0Survivors = {b0B1, b0B2, b0B3, b0B4} := by decide

/-- An actual real polytope is an integer translate of the named support's hull. -/
def IsLatticeTranslateOf (N : Set R3) (A : Finset Z3) : Prop :=
  ∃ t : Z3, N = {embed t} + hull A

theorem isLatticeTranslateOf_translate (N : Set R3) (A : Finset Z3) (t : Z3) :
    IsLatticeTranslateOf N ({t} + A) ↔ IsLatticeTranslateOf N A := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s + t, ?_⟩
    rw [hull_translate, ← add_assoc, Set.singleton_add_singleton, ← map_add] at hs
    exact hs
  · rintro ⟨s, hs⟩
    refine ⟨s - t, ?_⟩
    rw [hull_translate, ← add_assoc, Set.singleton_add_singleton, ← map_add, sub_add_cancel]
    exact hs

theorem d0_survivor_translate_iff (N : Set R3) :
    (∃ A ∈ d0Survivors, IsLatticeTranslateOf N A) ↔
      IsLatticeTranslateOf N d0T ∨ IsLatticeTranslateOf N d0MinusT ∨
        IsLatticeTranslateOf N d0D2 ∨ IsLatticeTranslateOf N d0D3 := by
  simp [d0Survivors_named, isLatticeTranslateOf_translate]

theorem b0_survivor_translate_iff (N : Set R3) :
    (∃ A ∈ b0Survivors, IsLatticeTranslateOf N A) ↔
      IsLatticeTranslateOf N b0B1 ∨ IsLatticeTranslateOf N b0B2 ∨
        IsLatticeTranslateOf N b0B3 ∨ IsLatticeTranslateOf N b0B4 := by
  simp [b0Survivors_named]

end IntegrableSystems.Simplex.TetrahedronPolytopes
