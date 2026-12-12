module

public import IntegrableSystems.Simplex.SupportedMap
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# The star-triangle tetrahedron map

Bobenko–Suris, *Discrete Differential Geometry*, Theorem 6.44, equation (6.137).
The map sends `(a,b,c)` to `(ab/D,D,bc/D)`, where `D=a+c-abc`.
All rational identities below state their denominator assumptions explicitly.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.Tetrahedron

variable {K : Type*} [Field K]

/-- The denominator of the star-triangle tetrahedron map. -/
def denominator (a b c : K) : K := a + c - a * b * c

/-- Equation (6.137), read as an ordered triple map. -/
def map (t : Triple K) : Triple K :=
  let D := denominator t.1 t.2.1 t.2.2
  (t.1 * t.2.1 / D, D, t.2.1 * t.2.2 / D)

/-- After one regular update, the new denominator is the original middle coordinate. -/
theorem denominator_map (a b c : K) (hD : denominator a b c ≠ 0) :
    denominator (map (a, b, c)).1 (map (a, b, c)).2.1 (map (a, b, c)).2.2 = b := by
  dsimp [map, denominator] at *
  field_simp

/-- The map is an involution wherever its original and reverse denominators are nonzero. -/
theorem map_involutive (a b c : K) (hD : denominator a b c ≠ 0) (hb : b ≠ 0) :
    map (map (a, b, c)) = (a, b, c) := by
  rw [map, denominator_map a b c hD]
  simp [map, hD, hb]
  field_simp

end IntegrableSystems.Simplex.Tetrahedron
