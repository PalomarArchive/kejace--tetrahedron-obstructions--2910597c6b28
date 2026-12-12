module

public import IntegrableSystems.Simplex.TrackT.HirotaTetrahedron
public import Mathlib.Basic.Real.Basic

/-!
# A total Hirota tetrahedron map on positive coordinates

The literal original map from Kassotakis, arXiv:2410.06888, equations
hirota0 and hirotaq, preserves positive coordinates in an ordered field.
This gives a genuine total involutive map and the existing tetrahedron predicate
on every positive six-input state. The difference-chart companions are separate.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.HirotaPositive

open RefactorizationPrinciple HirotaCompanionCharts GroupTetrahedronMaps

/-- The common positive one-coordinate carrier. -/
abbrev Positive (K : Type*) [Zero K] [LT K] := {x : K // 0 < x}

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Forget the positivity witnesses of an ordered triple. -/
def tripleValue (q : Triple (Positive K)) : Triple K := (q.1.val, q.2.1.val, q.2.2.val)

/-- Forget the positivity witnesses of a six-coordinate state. -/
def stateValue (s : State (Positive K)) : State K := fun i ↦ (s i).val

/-- Positive inputs make every original output coordinate strictly positive. -/
theorem original_positive (q : Triple K) (hx : 0 < q.1) (hy : 0 < q.2.1)
    (hz : 0 < q.2.2) :
    0 < (original q).1 ∧ 0 < (original q).2.1 ∧ 0 < (original q).2.2 := by
  have hs := add_pos hx hz
  exact ⟨mul_pos (mul_pos (inv_pos.mpr hs) hx) hy, hs,
    mul_pos (mul_pos (inv_pos.mpr hs) hz) hy⟩

/-- The original Hirota formula is a total self-map of positive triples. -/
def map (q : Triple (Positive K)) : Triple (Positive K) :=
  let hp := original_positive (tripleValue q) q.1.property q.2.1.property q.2.2.property
  (⟨(original (tripleValue q)).1, hp.1⟩,
    ⟨(original (tripleValue q)).2.1, hp.2.1⟩,
    ⟨(original (tripleValue q)).2.2, hp.2.2⟩)

/-- The total map is exactly the stated original formula after taking values. -/
theorem tripleValue_map (q : Triple (Positive K)) :
    tripleValue (map q) = original (tripleValue q) := rfl

omit [IsStrictOrderedRing K] in
/-- Taking triple values is injective. -/
theorem tripleValue_injective : Function.Injective (tripleValue (K := K)) := by
  intro q r h
  apply Prod.ext
  · exact Subtype.ext (congrArg Prod.fst h)
  · apply Prod.ext
    · exact Subtype.ext (congrArg (fun t ↦ t.2.1) h)
    · exact Subtype.ext (congrArg (fun t ↦ t.2.2) h)

/-- Every positive triple belongs to the actual original chart. -/
theorem originalChart (q : Triple (Positive K)) : OriginalChart (tripleValue q) :=
  ⟨ne_of_gt q.1.property, ne_of_gt q.2.1.property, ne_of_gt q.2.2.property,
    ne_of_gt (add_pos q.1.property q.2.2.property)⟩

/-- The total positive map is involutive, using the actual original inverse theorem. -/
theorem map_involutive : Function.Involutive (map (K := K)) := by
  intro q
  apply tripleValue_injective
  rw [tripleValue_map, tripleValue_map]
  rw [← originalInverse_eq]
  exact original_inverse_left (tripleValue q) (originalChart q)

/-- Positivity discharges all five source path polynomials and the initial units. -/
theorem regularChart (s : State (Positive K)) :
    HirotaTetrahedron.RegularChart (stateValue s) := by
  refine ⟨fun i ↦ ne_of_gt (s i).property,
    ne_of_gt (add_pos (s 0).property (s 2).property),
    ne_of_gt (add_pos (s 2).property (s 5).property), ?_, ?_, ?_⟩
  · exact ne_of_gt (add_pos (mul_pos (s 0).property (s 1).property)
      (mul_pos (s 4).property (add_pos (s 0).property (s 2).property)))
  · exact ne_of_gt (add_pos (add_pos (s 0).property (s 2).property) (s 5).property)
  · exact ne_of_gt (add_pos
      (add_pos (mul_pos (s 1).property (s 2).property)
        (mul_pos (s 1).property (s 5).property))
      (mul_pos (s 4).property (s 5).property))

/-- Every one of the eight actual original path inputs satisfies its chart. -/
theorem pathsDomain (s : State (Positive K)) :
    PathsDomain original OriginalChart (stateValue s) :=
  HirotaTetrahedron.pathsDomain_of_regularChart _ (regularChart s)

/-- Taking values commutes with each actual supported update, for any support indices. -/
theorem stateValue_onTriple (s : State (Positive K)) (i j k : Fin 6) :
    stateValue (onTriple map i j k s) = onTriple original i j k (stateValue s) := by
  funext l
  by_cases hli : l = i <;> by_cases hlj : l = j <;> by_cases hlk : l = k
  all_goals simp_all [stateValue, onTriple, readTriple, map, tripleValue, Function.update]

/-- The positive left path projects to the literal field-valued left path. -/
theorem stateValue_leftPath (s : State (Positive K)) :
    stateValue (leftPath map s) = leftPath original (stateValue s) := by
  simp only [leftPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, stateValue_onTriple]

/-- The positive right path projects to the literal field-valued right path. -/
theorem stateValue_rightPath (s : State (Positive K)) :
    stateValue (rightPath map s) = rightPath original (stateValue s) := by
  simp only [rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, stateValue_onTriple]

omit [IsStrictOrderedRing K] in
/-- Taking state values is injective. -/
theorem stateValue_injective : Function.Injective (stateValue (K := K)) := by
  intro s t h
  funext i
  exact Subtype.ext (congrFun h i)

/-- The original Hirota formula is a genuine total tetrahedron map on positive coordinates. -/
theorem isTetrahedronMap : IsTetrahedronMap (map (K := K)) := by
  intro s
  apply stateValue_injective
  rw [stateValue_leftPath, stateValue_rightPath]
  exact HirotaTetrahedron.tetrahedron (stateValue s) (pathsDomain s)

/-- The total positive map is bijective. -/
theorem map_bijective : Function.Bijective (map (K := K)) := map_involutive.bijective

/-- The carrier, triple input domain and six-input domain are all nonempty. -/
theorem domains_nonempty :
    Nonempty (Positive K) ∧ Nonempty (Triple (Positive K)) ∧ Nonempty (State (Positive K)) := by
  let p : Positive K := ⟨1, zero_lt_one⟩
  exact ⟨⟨p⟩, ⟨(p, p, p)⟩, ⟨fun _ ↦ p⟩⟩

/-- A strictly positive real input that the map changes. -/
def control : Triple (Positive ℝ) := (⟨1, by norm_num⟩, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩)

/-- A second strictly positive real input, fixed by the map. -/
def fixedControl : Triple (Positive ℝ) :=
  (⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨1, by norm_num⟩)

/-- The two explicit image formulas distinguish actual outputs of the total map. -/
theorem control_images :
    tripleValue (map control) = ((1 / 2 : ℝ), 2, 1 / 2) ∧
      tripleValue (map fixedControl) = ((1 : ℝ), 2, 1) := by
  simp only [tripleValue_map]
  norm_num [tripleValue, control, fixedControl, original]

/-- The first control is changed, while the second is an actual fixed point. -/
theorem control_moved_and_fixed : map control ≠ control ∧ map fixedControl = fixedControl := by
  constructor
  · intro h
    have he := congrArg tripleValue h
    rw [control_images.1] at he
    norm_num [tripleValue, control] at he
  · apply tripleValue_injective
    exact control_images.2

/-- The actual total real map is nonconstant. -/
theorem map_not_constant (q : Triple (Positive ℝ)) : map ≠ (fun _ ↦ q) := by
  intro h
  have he : map control = map fixedControl := by rw [h]
  have hv := congrArg tripleValue he
  rw [control_images.1, control_images.2] at hv
  norm_num at hv

/-- A positive six-coordinate input for a complete path calculation. -/
def unitState : State (Positive ℝ) := fun _ ↦ ⟨1, by norm_num⟩

/-- Both actual four-step paths have the displayed nontrivial positive endpoint. -/
theorem unitState_paths :
    stateValue (leftPath map unitState) = ![(1 / 3 : ℝ), 1, 1 / 3, 3, 1, 1 / 3] ∧
      stateValue (rightPath map unitState) = ![(1 / 3 : ℝ), 1, 1 / 3, 3, 1, 1 / 3] := by
  rw [stateValue_leftPath, stateValue_rightPath,
    HirotaTetrahedron.left_endpoint _ (regularChart unitState).2,
    HirotaTetrahedron.right_endpoint _ (regularChart unitState).2]
  norm_num [HirotaTetrahedron.endpoint, HirotaTetrahedron.P,
    HirotaTetrahedron.Q, HirotaTetrahedron.H, stateValue, unitState]

end IntegrableSystems.Simplex.TrackT.HirotaPositive
