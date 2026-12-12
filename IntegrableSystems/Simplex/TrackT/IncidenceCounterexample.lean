module

public import IntegrableSystems.Simplex.LocalUniqueness
public import IntegrableSystems.Simplex.FourSimplexRefactorization
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Track T2/T5a: local uniqueness does not imply higher-product injectivity

Weighted incidence vectors give commuting factors in a group. Triangle incidence over ℚ
recovers each of three weights, but a signed four-cycle has zero total incidence. Thus the
six-factor product is not injective despite unique local solutions. The local map is the
identity: this is not a counterexample to the group folklore simplex conclusion.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.IncidenceCounterexample

open LocalUniqueness RefactorizationPrinciple GroupTetrahedronMaps

/-- An additive incidence group, written multiplicatively for the refactorization API. -/
abbrev IncidenceGroup (n : ℕ) := Multiplicative (Fin n → ℚ)

/-- The six edges in the library's order `(12,13,23,14,24,34)`. -/
def triangleFactor : Fin 6 → ℚ → IncidenceGroup 4 :=
  ![fun a ↦ Multiplicative.ofAdd ![a, a, 0, 0],
    fun a ↦ Multiplicative.ofAdd ![a, 0, a, 0],
    fun a ↦ Multiplicative.ofAdd ![0, a, a, 0],
    fun a ↦ Multiplicative.ofAdd ![a, 0, 0, a],
    fun a ↦ Multiplicative.ofAdd ![0, a, 0, a],
    fun a ↦ Multiplicative.ofAdd ![0, 0, a, a]]

/-- All factors commute, in particular the required disjoint factors. -/
theorem triangle_disjoint : DisjointCommute triangleFactor :=
  ⟨fun _ _ ↦ Commute.all _ _, fun _ _ ↦ Commute.all _ _, fun _ _ ↦ Commute.all _ _⟩

/-- Every face refactorizes by the identity update. -/
theorem triangle_refactorizes : Refactorizes triangleFactor id (fun _ ↦ True) := by
  constructor <;> intros <;> unfold LocalRefactorization <;> dsimp <;> ac_rfl

/-- Three incidence weights on a triangle are determined by the three vertex sums over ℚ. -/
theorem triangle_unique {i j k : Fin 6} (hf : IsFace i j k) (q q' : Triple ℚ)
    (h : LocalRelation triangleFactor i j k q q') : q' = q := by
  rcases hf with hface | hface | hface | hface
  all_goals simp only [Prod.mk.injEq] at hface
  all_goals obtain ⟨rfl, rfl, rfl⟩ := hface
  all_goals have he := congrArg Multiplicative.toAdd h
  all_goals simp [triangleFactor, funext_iff, Fin.forall_fin_succ] at he
  all_goals obtain ⟨h₁, h₂, h₃⟩ := he
  all_goals ext
  all_goals linarith

/-- Unique local solutions on all four triangles, in an actual commutative group. -/
theorem triangle_uniqueLocal : UniqueLocalSolution triangleFactor id :=
  { refactorizes := triangle_refactorizes
    unique123 := triangle_unique (Or.inl rfl)
    unique124 := triangle_unique (Or.inr (Or.inl rfl))
    unique134 := triangle_unique (Or.inr (Or.inr (Or.inl rfl)))
    unique234 := triangle_unique (Or.inr (Or.inr (Or.inr rfl))) }

/-- A signed four-cycle has zero incidence at each vertex. -/
def triangleCycle : State ℚ := ![1, -1, 0, 0, -1, 1]

/-- The six-factor product cannot distinguish this nonzero cycle from zero. -/
theorem triangle_collision :
    canonicalProduct triangleFactor triangleCycle = canonicalProduct triangleFactor 0 := by
  change Multiplicative.ofAdd _ = Multiplicative.ofAdd _
  simp [triangleFactor, triangleCycle]

/-- Unique local factorization does not imply six-factor injectivity, even in a group. -/
theorem triangle_not_injective : ¬ Function.Injective (canonicalProduct triangleFactor) := by
  intro h
  have he := congrFun (h triangle_collision) 0
  norm_num [triangleCycle] at he

namespace Ten

open FourSimplex FourSimplex.Refactorization

/-- Weighted incidence on the ten edges of K₅, in the four-simplex API's edge order. -/
def factor (i : Fin 10) (x : ℚ) : IncidenceGroup 5 :=
  Multiplicative.ofAdd fun v ↦ if v = (endpoints i).1 ∨ v = (endpoints i).2 then x else 0

/-- All five ordered stars used in the local four-factor relation. -/
def IsStar (i j k l : Fin 10) : Prop :=
  (i, j, k, l) = (0, 1, 2, 3) ∨ (i, j, k, l) = (0, 4, 5, 6) ∨
    (i, j, k, l) = (1, 4, 7, 8) ∨ (i, j, k, l) = (2, 5, 7, 9) ∨
    (i, j, k, l) = (3, 6, 8, 9)

/-- The local relation with a separately specified output. -/
def Relation (i j k l : Fin 10) (q q' : Quadruple ℚ) : Prop :=
  factor l q.2.2.2 * factor k q.2.2.1 * factor j q.2.1 * factor i q.1 =
    factor i q'.1 * factor j q'.2.1 * factor k q'.2.2.1 * factor l q'.2.2.2

/-- Star weights are determined by their values at the four outer vertices. -/
theorem unique {i j k l : Fin 10} (hs : IsStar i j k l) (q q' : Quadruple ℚ)
    (h : Relation i j k l q q') : q' = q := by
  rcases hs with hs | hs | hs | hs | hs
  all_goals simp only [Prod.mk.injEq] at hs
  all_goals obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
  all_goals have he := congrArg Multiplicative.toAdd h
  all_goals simp [factor, endpoints, funext_iff, Fin.forall_fin_succ] at he
  all_goals obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := he
  all_goals simp_all [Prod.ext_iff]

/-- Every one of the five stars has exactly one local solution, the unchanged input. -/
theorem unique_local {i j k l : Fin 10} (hs : IsStar i j k l) (q : Quadruple ℚ) :
    ∃! q', Relation i j k l q q' := by
  refine ⟨q, ?_, fun q' h ↦ unique hs q q' h⟩
  unfold Relation
  ac_rfl

/-- The disjoint-commutation hypothesis holds in this commutative group. -/
theorem disjoint : FourSimplex.Refactorization.DisjointCommute factor :=
  fun _ _ _ _ _ ↦ Commute.all _ _

/-- The unique local map refactorizes all five stars on the whole parameter space. -/
theorem refactorizes : FourSimplex.Refactorization.Refactorizes factor id (fun _ ↦ True) := by
  constructor <;> intros <;> unfold FourSimplex.Refactorization.LocalRefactorization <;>
    dsimp <;> ac_rfl

/-- A signed four-cycle in K₅. -/
def cycle : FourSimplex.State ℚ := ![1, -1, 0, 0, 0, -1, 0, 1, 0, 0]

/-- An explicit collision of the canonical ten-factor product. -/
theorem collision :
    FourSimplex.Refactorization.canonicalProduct factor cycle =
      FourSimplex.Refactorization.canonicalProduct factor 0 := by
  apply Multiplicative.toAdd.injective
  norm_num [FourSimplex.Refactorization.canonicalProduct, FourSimplex.Refactorization.word,
    factor, endpoints, cycle, funext_iff, Fin.forall_fin_succ]

/-- The ten-factor injectivity implication fails despite global unique local solutions. -/
theorem not_injective :
    ¬ Function.Injective (FourSimplex.Refactorization.canonicalProduct factor) := by
  intro h
  have he := congrFun (h collision) 0
  norm_num [cycle] at he

end Ten

end IntegrableSystems.Simplex.TrackT.IncidenceCounterexample
