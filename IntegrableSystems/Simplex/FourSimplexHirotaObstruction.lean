module

public import IntegrableSystems.Simplex.FourSimplexHirotaFaces
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Generic-point obstruction to single-pair completion for the Hirota four-simplex map

The second coordinates of equation (16) in Konstantinou-Rizos,
arXiv:2303.13333v2, satisfy four disjoint copy identities. Omitting any one of
the eight local pair-valued roles leaves at least one copy identity involving
only prescribed roles. Thus the fourteen independently prescribed scalar
coordinates cannot be algebraically independent at a completed local graph.

The obstruction holds even for Lean's totalized map outside its rational domain;
in particular imposing the denominator domain cannot remove it. This concerns
single-pair completion from seven prescribed pairs, not the proved block
completion from four inputs. The explicit rational-function example is a generic
point, not a claim here about Zariski topology or arbitrary lattice reconstructions.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.FourSimplex.Hirota.Obstruction

open Faces (LocalSite LocalGraph)

/-- The second-coordinate permutation from output roles to input roles. -/
def copySource : Fin 4 → Fin 4 := ![1, 0, 2, 3]

/-- A copy pair disjoint from the omitted role: use pair 2 unless that index is omitted. -/
def survivingCopy (v : LocalSite) : Fin 4 := if v.1 = 2 then 0 else 2

theorem survivingCopy_avoids : ∀ v : LocalSite,
    (survivingCopy v, true) ≠ v ∧ (copySource (survivingCopy v), false) ≠ v := by decide

/-- Two actual prescribed roles linked by a necessary copy identity. -/
def outputRole (v : LocalSite) : SingleSite.InputSite v :=
  ⟨(survivingCopy v, true), (survivingCopy_avoids v).1⟩

def inputRole (v : LocalSite) : SingleSite.InputSite v :=
  ⟨(copySource (survivingCopy v), false), (survivingCopy_avoids v).2⟩

theorem roles_ne (v : LocalSite) : outputRole v ≠ inputRole v := by
  intro h
  have hb := congrArg (fun t : SingleSite.InputSite v ↦ t.val.2) h
  cases hb

/-- Both scalar coordinates of each of the seven prescribed pair-valued roles. -/
abbrev Coordinate (v : LocalSite) := SingleSite.InputSite v × Bool

theorem card_coordinates (v : LocalSite) : Fintype.card (Coordinate v) = 14 := by
  have h : ∀ v : LocalSite, Fintype.card (Coordinate v) = 14 := by decide
  exact h v

def coordinates {K : Type*} {v : LocalSite}
    (a : Configuration (SingleSite.InputSite v) (K × K)) : Coordinate v → K :=
  fun t ↦ if t.2 then (a t.1).2 else (a t.1).1

def pairs {K : Type*} {v : LocalSite} (a : Coordinate v → K) :
    Configuration (SingleSite.InputSite v) (K × K) := fun t ↦ (a (t, false), a (t, true))

@[simp]
theorem coordinates_pairs {K : Type*} {v : LocalSite} (a : Coordinate v → K) :
    coordinates (pairs a) = a := by
  funext t
  rcases t with ⟨t, b⟩
  cases b <;> rfl

section Map

variable {K : Type*} [Field K]

/-- The four exact copy identities require no denominator assumption. -/
theorem second_copy (f : Configuration LocalSite (K × K)) (hf : LocalGraph map f)
    (i : Fin 4) : (f (i, true)).2 = (f (copySource i, false)).2 := by
  fin_cases i
  · exact congrArg (fun q : Quadruple (K × K) ↦ q.1.2) hf
  · exact congrArg (fun q : Quadruple (K × K) ↦ q.2.1.2) hf
  · exact congrArg (fun q : Quadruple (K × K) ↦ q.2.2.1.2) hf
  · exact congrArg (fun q : Quadruple (K × K) ↦ q.2.2.2.2) hf

/-- At every missing role, a completed graph forces equality between two already
prescribed second coordinates. The missing value does not enter this equation. -/
theorem prescribed_copy (v : LocalSite)
    (a : Configuration (SingleSite.InputSite v) (K × K)) (y : K × K)
    (h : LocalGraph map (SingleSite.fill a y)) :
    (a (outputRole v)).2 = (a (inputRole v)).2 := by
  have hh := second_copy (SingleSite.fill a y) h (survivingCopy v)
  change (SingleSite.fill a y (outputRole v).val).2 =
    (SingleSite.fill a y (inputRole v).val).2 at hh
  simpa only [SingleSite.fill_other] using hh

/-- Even pairwise distinct prescribed second coordinates rule out completion at any role. -/
theorem no_completion_of_injective_seconds (v : LocalSite)
    (a : Configuration (SingleSite.InputSite v) (K × K))
    (ha : Function.Injective (fun t ↦ (a t).2)) :
    ∀ y, ¬ LocalGraph map (SingleSite.fill a y) := by
  intro y h
  exact roles_ne v (ha (prescribed_copy v a y h))

variable {k : Type*} [CommRing k] [Nontrivial k] [Algebra k K]

/-- Algebraic independence of just the seven second coordinates already obstructs completion. -/
theorem no_completion_of_independent_seconds (v : LocalSite)
    (a : Configuration (SingleSite.InputSite v) (K × K))
    (ha : AlgebraicIndependent k (fun t ↦ (a t).2)) :
    ∀ y, ¬ LocalGraph map (SingleSite.fill a y) :=
  no_completion_of_injective_seconds v a ha.injective

/-- Every omitted local pair is obstructed at the generic point of its fourteen
prescribed scalar coordinates, over any nontrivial coefficient ring. -/
theorem no_completion_of_algebraicIndependent (v : LocalSite)
    (a : Configuration (SingleSite.InputSite v) (K × K))
    (ha : AlgebraicIndependent k (coordinates a)) :
    ∀ y, ¬ LocalGraph map (SingleSite.fill a y) := by
  apply no_completion_of_injective_seconds v a
  intro s t h
  have hh : coordinates a (s, true) = coordinates a (t, true) := h
  exact congrArg Prod.fst (ha.injective hh)

end Map

section Polynomial

variable (k : Type*) [CommRing k] [Nontrivial k]

/-- An explicit nonzero linear polynomial in prescribed coordinates that every
completion must annihilate; the omitted pair is absent from its variables. -/
noncomputable def obstructionPolynomial (v : LocalSite) : MvPolynomial (Coordinate v) k :=
  MvPolynomial.X (outputRole v, true) - MvPolynomial.X (inputRole v, true)

theorem obstructionPolynomial_ne_zero (v : LocalSite) : obstructionPolynomial k v ≠ 0 := by
  intro h
  have he := MvPolynomial.X_injective (sub_eq_zero.mp h)
  exact roles_ne v (congrArg Prod.fst he)

variable {K : Type*} [Field K] [Algebra k K]

omit [Nontrivial k] in
/-- The copy obstruction is a genuine polynomial constraint on the prescribed data. -/
theorem eval_obstruction_eq_zero (v : LocalSite)
    (a : Configuration (SingleSite.InputSite v) (K × K)) (y : K × K)
    (h : LocalGraph map (SingleSite.fill a y)) :
    MvPolynomial.aeval (coordinates a) (obstructionPolynomial k v) = 0 := by
  simpa [obstructionPolynomial, coordinates] using sub_eq_zero.mpr (prescribed_copy v a y h)

end Polynomial

section GenericPoint

variable (k : Type*) [Field k]

/-- Rational functions in all fourteen independently prescribed scalar coordinates. -/
abbrev GenericField (v : LocalSite) := FractionRing (MvPolynomial (Coordinate v) k)

/-- The actual coordinate indeterminates embedded into their fraction field. -/
noncomputable def genericCoordinate (v : LocalSite) : Coordinate v → GenericField k v :=
  fun t ↦ algebraMap (MvPolynomial (Coordinate v) k) (GenericField k v) (MvPolynomial.X t)

/-- Seven prescribed pairs, with fourteen different rational-function indeterminates. -/
noncomputable def genericInput (v : LocalSite) :
    Configuration (SingleSite.InputSite v) (GenericField k v × GenericField k v) :=
  pairs (genericCoordinate k v)

/-- This is a verified generic point, not a numerical nonemptiness witness. -/
theorem genericCoordinate_independent (v : LocalSite) :
    AlgebraicIndependent k (genericCoordinate k v) :=
  (MvPolynomial.algebraicIndependent_X (Coordinate v) k).map'
    (f := IsScalarTower.toAlgHom k (MvPolynomial (Coordinate v) k) (GenericField k v))
    (IsFractionRing.injective _ _)

theorem genericInput_independent (v : LocalSite) :
    AlgebraicIndependent k (coordinates (genericInput k v)) := by
  simpa only [genericInput, coordinates_pairs] using genericCoordinate_independent k v

/-- At every omitted role, the explicit generic seven-pair input has no completion. -/
theorem genericInput_no_completion (v : LocalSite) :
    ∀ y, ¬ LocalGraph map (SingleSite.fill (genericInput k v) y) :=
  no_completion_of_algebraicIndependent v (genericInput k v) (genericInput_independent k v)

/-- The same generic input remains impossible after any field extension: allowing
new algebraic or transcendental values for the missing pair cannot repair the copied data. -/
theorem genericInput_no_completion_extension (v : LocalSite)
    (L : Type*) [Field L] [Algebra (GenericField k v) L] :
    ∀ y, ¬ LocalGraph map (SingleSite.fill
      (fun t ↦ (algebraMap (GenericField k v) L (genericInput k v t).1,
        algebraMap (GenericField k v) L (genericInput k v t).2)) y) := by
  apply no_completion_of_injective_seconds
  intro s t h
  have he := (algebraMap (GenericField k v) L).injective h
  have hc : genericCoordinate k v (s, true) = genericCoordinate k v (t, true) := he
  exact congrArg Prod.fst ((genericCoordinate_independent k v).injective hc)

end GenericPoint

end IntegrableSystems.Simplex.FourSimplex.Hirota.Obstruction
