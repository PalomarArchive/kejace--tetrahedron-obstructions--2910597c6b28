module

public import IntegrableSystems.Simplex.TrackT.SlavedFourth

/-!
# The selected shape-D four-simplex map and its weakly slaved coordinate

Primary source: Chirkov–Konstantinou-Rizos, arXiv:2403.17070, Proposition 4.6,
the last map of section 4.2. The displayed arrow is mistakenly labelled `S_C`;
we use its actual twelve-coordinate formula as `map`.

The map is weakly slaved at its third fourth-input coordinate, but not strongly
slaved on the original rational chart. Its published generator is shape D.
This does not exclude an alternative shape-A realization and does not settle
the existence interpretation of F-ORIGIN.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.SelectedDSlaving

open LocalTetrahedron3x3

variable {K : Type*} [Field K]

/-- The twelve-coordinate map in the last proposition of the source's section 4.2. -/
def map (q : Quadruple (Fin 3 → K)) : Quadruple (Fin 3 → K) :=
  let x := q.1
  let y := q.2.1
  let z := q.2.2.1
  let t := q.2.2.2
  (x, ![x 0 * z 0, y 1, y 2], ![t 0 * x 1 / y 1, t 1 * y 1, z 2],
    ![t 0 * x 2 / y 2, t 1 * y 2 / z 2, t 2])

/-- Exactly the denominators printed in the selected D formula. -/
def Regular (q : Quadruple (Fin 3 → K)) : Prop :=
  q.2.1 1 ≠ 0 ∧ q.2.1 2 ≠ 0 ∧ q.2.2.1 2 ≠ 0


/-- The published selected formula solves the literal shape-D matrix equation. -/
theorem localEquation (q : Quadruple (Fin 3 → K)) (h : Regular q) :
    LocalEquation shapeD q.1 q.2.1 q.2.2.1 q.2.2.2
      (map q).1 (map q).2.1 (map q).2.2.1 (map q).2.2.2 := by
  rcases h with ⟨h1, h2, h3⟩
  simp [localEquation_shapeD_iff, CorrD, map, mul_comm]
  field_simp
  trivial

/-- The source's six supplementary scalar equations, grouping the three equations for `u`. -/
def Supplementary (q o : Quadruple (Fin 3 → K)) : Prop :=
  o.1 = q.1 ∧ o.2.1 1 = q.2.1 1 ∧ o.2.1 2 = q.2.1 2 ∧ o.2.2.1 2 = q.2.2.1 2

/-- The literal local relation plus exactly the published supplements selects this map uniquely. -/
theorem supplemented_iff (q o : Quadruple (Fin 3 → K)) (h : Regular q) :
    (LocalEquation shapeD q.1 q.2.1 q.2.2.1 q.2.2.2
      o.1 o.2.1 o.2.2.1 o.2.2.2 ∧ Supplementary q o) ↔ o = map q := by
  constructor <;> intro ho
  all_goals simp_all [Regular, Supplementary, localEquation_shapeD_iff, CorrD,
    map, Prod.ext_iff, funext_iff, Fin.forall_fin_succ, eq_div_iff, mul_comm]
  rcases ho with ⟨⟨_, hw0, hr0, _, hr1, hr2⟩, _, hv1, hv2, hw2⟩
  exact ⟨hv1 ▸ hw0, hv2 ▸ hr0, hw2 ▸ hr1, mul_left_cancel₀ h.2.2 (hw2 ▸ hr2)⟩

/-- The original rational domain, with all three printed denominator conditions. -/
def domain : Set (Quadruple (Fin 3 → K)) := {q | Regular q}

/-- The first three all-one inputs lie in the chart, for any fourth input. -/
theorem regular_control (t : Fin 3 → K) : Regular (1, 1, 1, t) := by
  simp [Regular]

/-- Shape D is not literally of shape A when its bottom-left block entry is nonzero. -/
theorem shapeD_ne_shapeA (x : Fin 3 → K) (hx : x 1 ≠ 0) (a : Fin 5 → K) :
    shapeD x ≠ shapeA a :=
  fun h ↦ hx (congrArg (fun M ↦ M 2 1) h)

/-- The third coordinate of the fourth input is passive on every domain. -/
theorem passive (D : Set (Quadruple (Fin 3 → K))) : Slaving.Passive map D 2 := by
  rintro ⟨x, y, z, t⟩ _ ⟨x', y', z', t'⟩ _ ⟨rfl, rfl, rfl, ht⟩
  dsimp only at ht
  simp [map, ht 0 (by decide), ht 1 (by decide)]

/-- Varying only the third fourth-input coordinate gives a regular activity witness. -/
theorem active : Slaving.Active (map (K := K)) domain 2 := by
  refine ⟨(1, 1, 1, 0), regular_control _, (1, 1, 1, ![0, 0, 1]),
    regular_control _, ?_, ?_⟩
  all_goals simp [Slaving.DiffersOnlyAt, map, funext_iff, Fin.forall_fin_succ]

/-- The displayed D map is weakly slaved on its original rational domain. -/
theorem slavedFourth : Slaving.SlavedFourth (map (K := K)) domain :=
  ⟨2, passive domain, active⟩

/-- Its first three outputs are not independent of the entire fourth input. -/
theorem not_closedFirstThree : ¬ Slaving.ClosedFirstThree (map (K := K)) domain := by
  intro hc
  have he := congrFun ((hc (1, 1, 1, 0) (regular_control _)
    (1, 1, 1, ![1, 0, 0]) (regular_control _) rfl rfl rfl).2.2) 0
  simp [map] at he

/-- The same published D map fails the strong predicate on the original rational domain. -/
theorem not_stronglySlavedFourth :
    ¬ Slaving.StronglySlavedFourth (map (K := K)) domain :=
  fun h ↦ not_closedFirstThree h.1

/-- The original domain is nonempty over every field. -/
theorem domain_nonempty : (domain (K := K)).Nonempty :=
  ⟨(1, 1, 1, 0), regular_control _⟩

/-- Exact weak/strong slaving classification of the selected D map. -/
theorem classification : Slaving.SlavedFourth (map (K := K)) domain ∧
    ¬ Slaving.StronglySlavedFourth (map (K := K)) domain :=
  ⟨slavedFourth, not_stronglySlavedFourth⟩

end IntegrableSystems.Simplex.TrackT.SelectedDSlaving
