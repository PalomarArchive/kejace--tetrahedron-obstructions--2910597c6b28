module

public import IntegrableSystems.Simplex.GroupTetrahedronMaps
public import IntegrableSystems.Simplex.PairMap
public import Mathlib.Tactic.Linarith

/-!
# The tropical Hirota tetrahedron map and a tropical Yang–Baxter map

Yoneyama, *Boundary from bulk integrability in three dimensions*, arXiv 2103.01105, §3.1: the
positive Hirota map `(x₁,x₂,x₃) ↦ (x₁x₂/(x₁+x₃), x₁+x₃, x₂x₃/(x₁+x₃))` "with `ab → a+b` and
`a+b → min(a,b)`" gives `(x₁,x₂,x₃) ↦ (x₁+x₂−min(x₁,x₃), min(x₁,x₃), x₂+x₃−min(x₁,x₃))`, which
"also gives the involutive and symmetric tetrahedron map" (attributed there to Lusztig, stated
without proof).

* `map_involutive`, `map_symmetric`: over every linearly ordered additive commutative group.
* `isTetrahedronMap_int`, `isTetrahedronMap_field`: the tetrahedron property over `ℤ` and over
  every linearly ordered field, in the library's convention (`GroupTetrahedronMaps.IsTetrahedronMap`);
  Yoneyama's own index convention is not used. The case of an arbitrary linearly ordered additive
  group is `TropicalHirota.isTetrahedronMap` in `Simplex/TropicalHirotaGeneral.lean`.
* `map_nonneg`: the map preserves the nonnegative cone, Yoneyama's domain `ℤ≥0³`.
* `ybMap`, `yang_baxter_int`: Kakei–Nimmo–Willox, arXiv 0911.2684, eq. (A₁⁽¹⁾BBS), the
  ultradiscrete limit `(U,V) ↦ (V+P, U−P)`, `P = max(0,U+V−K) − max(0,U+V−M)` of their H_III^B map,
  is a Yang–Baxter map on `ℤ` in the path convention of `Examples/H1YangBaxter` when the pair at
  sites `(i,j)` carries the parameters `(λⱼ, λᵢ)`. With `(λᵢ, λⱼ)` the identity fails on integer data
  in a finite check (not proved here).

Here the map is proved a tetrahedron map directly; the transfer from the positive Hirota map by a
valuation, and the general ordered group, are in `Simplex/TropicalHirotaGeneral.lean`. The
identification with the combinatorial R of A₁⁽¹⁾ cited by Kakei–Nimmo–Willox is not addressed. Nothing here is a scalar lattice equation or a BHCC statement.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TropicalHirota

open RefactorizationPrinciple GroupTetrahedronMaps

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- The tropical Hirota map `(x, y, z) ↦ (x + y − m, m, y + z − m)`, `m = min x z`. -/
def map (q : Triple G) : Triple G :=
  (q.1 + q.2.1 - min q.1 q.2.2, min q.1 q.2.2, q.2.1 + q.2.2 - min q.1 q.2.2)

/-- The tropical Hirota map is an involution. -/
theorem map_involutive : Function.Involutive (map (G := G)) := by
  rintro ⟨x, y, z⟩
  have hm : min (x + y - min x z) (y + z - min x z) = y := by
    rw [show x + y - min x z = x + (y - min x z) by abel,
      show y + z - min x z = z + (y - min x z) by abel, min_add_add_right]
    abel
  simp only [map, hm]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> abel

omit [IsOrderedAddMonoid G] in
/-- The tropical Hirota map is symmetric: reversing the input reverses the output. -/
theorem map_symmetric (x y z : G) :
    map (z, y, x) = ((map (x, y, z)).2.2, (map (x, y, z)).2.1, (map (x, y, z)).1) := by
  simp only [map, min_comm z x]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> abel

/-- The tropical Hirota map on `ℤ` is a tetrahedron map: the two four-flip paths agree on every
state. -/
theorem isTetrahedronMap_int : IsTetrahedronMap (map (G := ℤ)) := by
  intro x
  funext i
  fin_cases i <;>
  simp [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update, map] <;>
  omega

set_option maxHeartbeats 4000000 in
/-- The tropical Hirota map on a linearly ordered field (for instance `ℚ`, `ℝ`) is a tetrahedron
map. -/
theorem isTetrahedronMap_field {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    IsTetrahedronMap (map (G := K)) := by
  intro x
  funext i
  fin_cases i <;>
  simp [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
    Function.update, map, min_def] <;>
  split_ifs <;> first | ring1 | linarith

/-- The tropical Hirota map preserves the nonnegative cone. -/
theorem map_nonneg {x y z : G} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ (map (x, y, z)).1 ∧ 0 ≤ (map (x, y, z)).2.1 ∧ 0 ≤ (map (x, y, z)).2.2 := by
  simp only [map]
  refine ⟨?_, le_min hx hz, ?_⟩
  · rw [add_sub_right_comm]
    exact add_nonneg (sub_nonneg.2 (min_le_left x z)) hy
  · rw [add_sub_assoc]
    exact add_nonneg hy (sub_nonneg.2 (min_le_right x z))

/-! ## The tropical H_III^B Yang–Baxter map -/

/-- Kakei–Nimmo–Willox (A₁⁽¹⁾BBS): `(U, V) ↦ (V + P, U − P)` with
`P = max(0, U+V−K) − max(0, U+V−M)`. -/
def ybMap (K M : G) (t : G × G) : G × G :=
  (t.2 + (max 0 (t.1 + t.2 - K) - max 0 (t.1 + t.2 - M)),
    t.1 - (max 0 (t.1 + t.2 - K) - max 0 (t.1 + t.2 - M)))

/-- The pair update at sites `(i, j)`, with the parameters in the order `(p j, p i)`. -/
def ybStep (p : Fin 3 → G) (i j : Fin 3) : (Fin 3 → G) → Fin 3 → G :=
  onPair (ybMap (p j) (p i)) i j

set_option maxHeartbeats 4000000 in
/-- The Yang–Baxter identity for `ybMap` on `ℤ` in the path convention of `Examples/H1YangBaxter`
(pairs 01, 02, 12 against 12, 02, 01, in evaluation order), for all parameters and all data. -/
theorem yang_baxter_int (p x : Fin 3 → ℤ) :
    ybStep p 1 2 (ybStep p 0 2 (ybStep p 0 1 x)) =
      ybStep p 0 1 (ybStep p 0 2 (ybStep p 1 2 x)) := by
  funext i
  fin_cases i <;>
  simp [ybStep, onPair, readPair, Function.update, ybMap] <;>
  omega

end IntegrableSystems.Simplex.TropicalHirota
