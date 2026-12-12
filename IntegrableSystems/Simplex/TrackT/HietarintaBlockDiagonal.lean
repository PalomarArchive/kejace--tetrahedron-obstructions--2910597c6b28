module

public import IntegrableSystems.Simplex.TrackT.HietarintaSlaved

/-!
# A faithful singular shape-A realization of Hietarinta's affine family

The shared generator `diag(0,x,0)` is injectively labelled. Its literal local
equation is exactly `v*w=y*z`, which the published affine family satisfies on
the whole space. Existence with a faithful generator is distinct from raw local
uniqueness: the relation leaves the first and fourth outputs unrestricted.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.HietarintaBlockDiagonal

open LocalTetrahedron3x3 HietarintaSlaved

variable {K : Type*} [CommRing K]

/-- A polynomial shape-A family with only its middle diagonal entry varying. -/
def generator (x : K) : Matrix (Fin 3) (Fin 3) K := shapeA ![0, 0, 0, x, 0]

/-- The literal local equation has exactly one scalar constraint. -/
theorem localEquation_iff (x y z t u v w r : K) :
    LocalEquation generator x y z t u v w r ↔ v * w = y * z := by
  change LocalEquation shapeA _ _ _ _ _ _ _ _ ↔ _
  simp [localEquation_shapeA_iff, CorrA]

/-- Distinct scalar labels give distinct matrices, although all matrices are singular. -/
theorem generator_injective : Function.Injective (generator (K := K)) :=
  fun _ _ h ↦ congrArg (fun M ↦ M 1 1) h

/-- Hietarinta's full affine family satisfies this local relation on the whole space. -/
theorem map_local (p q : K) (s : Quadruple K) :
    LocalEquation generator s.1 s.2.1 s.2.2.1 s.2.2.2
      (map p q s).1 (map p q s).2.1 (map p q s).2.2.1 (map p q s).2.2.2 := by
  simp [localEquation_iff, map, mul_comm]

/-- The shape-A realization uses no denominator chart and is faithful. -/
theorem faithful_realization (p q : K) :
    Function.Injective (generator (K := K)) ∧
    ∀ s : Quadruple K, LocalEquation generator s.1 s.2.1 s.2.2.1 s.2.2.2
      (map p q s).1 (map p q s).2.1 (map p q s).2.2.1 (map p q s).2.2.2 :=
  ⟨generator_injective, map_local p q⟩

/-- Every block in this realization is singular. -/
theorem generator_det (x : K) : (generator x).det = 0 := by
  simp [generator, shapeA, Matrix.det_fin_three]

/-- Faithfulness does not make this generator determine the affine map uniquely. -/
theorem not_local_iff [Nontrivial K] (p q : K) :
    ¬ ∀ s o : Quadruple K, LocalEquation generator s.1 s.2.1 s.2.2.1 s.2.2.2
      o.1 o.2.1 o.2.2.1 o.2.2.2 ↔ o = map p q s := by
  intro h
  have he := congrArg Prod.fst ((h (0, 0, 0, 0) (p + 1, 0, 0, q)).mp
    (by simp [localEquation_iff]))
  simp [map] at he

/-- The same generator in the one-coordinate presentation of the accepted slaving predicate. -/
def vectorGenerator (x : Fin 1 → K) : Matrix (Fin 3) (Fin 3) K := generator (x 0)

/-- The one-coordinate presentation also has distinct matrices for distinct labels. -/
theorem vectorGenerator_injective : Function.Injective (vectorGenerator (K := K)) := by
  intro x y h
  have he := generator_injective h
  funext i
  fin_cases i
  exact he

/-- The exact vector-valued map used for slaving has the same literal local relation. -/
theorem vectorMap_local (p q : K) (s : Quadruple (Fin 1 → K)) :
    LocalEquation vectorGenerator s.1 s.2.1 s.2.2.1 s.2.2.2
      (vectorMap p q s).1 (vectorMap p q s).2.1
      (vectorMap p q s).2.2.1 (vectorMap p q s).2.2.2 :=
  map_local p q (s.1 0, s.2.1 0, s.2.2.1 0, s.2.2.2 0)

/-- A published strong-slaving family with a faithful shape-A local realization
on its full domain. -/
theorem strong_faithful_control [Nontrivial K] (p q : K) :
    Slaving.StronglySlavedFourth (vectorMap p q) Set.univ ∧
    Function.Injective (vectorGenerator (K := K)) ∧
    ∀ s : Quadruple (Fin 1 → K),
      LocalEquation vectorGenerator s.1 s.2.1 s.2.2.1 s.2.2.2
        (vectorMap p q s).1 (vectorMap p q s).2.1
        (vectorMap p q s).2.2.1 (vectorMap p q s).2.2.2 :=
  ⟨stronglySlavedFourth p q, vectorGenerator_injective, vectorMap_local p q⟩

end IntegrableSystems.Simplex.TrackT.HietarintaBlockDiagonal
