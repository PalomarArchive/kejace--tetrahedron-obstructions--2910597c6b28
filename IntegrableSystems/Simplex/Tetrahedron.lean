module

public import IntegrableSystems.Simplex.Refactorization
public import Mathlib.Tactic.NormNum

/-!
# The functional tetrahedron identity for the star-triangle map

Bobenko–Suris, *Discrete Differential Geometry*, Theorem 6.44 and equation (6.136).
The six coordinates `(a,b,c,d,e,f)` label planes `(12,13,23,14,24,34)`. Thus the four
triangle maps act on coordinate triples `(0,1,2)`, `(0,3,4)`, `(1,3,5)`, `(2,4,5)`.

Both four-step compositions are compared with an explicit common rational normal form.
`Regular` states five polynomial nonvanishing conditions; the corresponding eight actual
step denominators are computed explicitly. The independent unique-refactorization theorem
is in `Refactorization.lean`; the composition proof here uses rational identities directly.
No essentially four-dimensional scalar cube equation is asserted.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.Tetrahedron

variable {K : Type*} [Field K]

/-- Six face parameters in the book's order `(a,b,c,d,e,f)`. -/
abbrev State (K : Type*) := Fin 6 → K

/-- The update on the three faces of triangle `123`. -/
def step₁₂₃ : State K → State K := onTriple map 0 1 2

/-- The update on the three faces of triangle `124`. -/
def step₁₂₄ : State K → State K := onTriple map 0 3 4

/-- The update on the three faces of triangle `134`. -/
def step₁₃₄ : State K → State K := onTriple map 1 3 5

/-- The update on the three faces of triangle `234`. -/
def step₂₃₄ : State K → State K := onTriple map 2 4 5

/-- First denominator on the left composition path. -/
def D (x : State K) : K := denominator (x 0) (x 1) (x 2)

/-- First denominator on the right composition path. -/
def E (x : State K) : K := denominator (x 2) (x 4) (x 5)

/-- Numerator of the second left-path denominator. -/
def P (x : State K) : K := x 0 * x 1 + x 4 * D x - x 0 * x 1 * x 3 * x 4

/-- Numerator of the second right-path denominator. -/
def Q (x : State K) : K := x 4 * x 5 + x 1 * E x - x 1 * x 3 * x 4 * x 5

/-- The common third-step denominator on the two paths. -/
def T (x : State K) : K := D x + x 5 - P x * x 5

/-- Explicit regular domain for both four-step compositions. -/
def Regular (x : State K) : Prop :=
  D x ≠ 0 ∧ E x ≠ 0 ∧ P x ≠ 0 ∧ Q x ≠ 0 ∧ T x ≠ 0

/-- The same common denominator, expressed from the right path. -/
theorem T_right (x : State K) : T x = x 0 + E x - x 0 * Q x := by
  dsimp [T, P, Q, D, E, denominator]
  ring

/-- The second left denominator is `P/D`. -/
theorem denominator_left₂ (x : State K) (hD : D x ≠ 0) :
    denominator (x 0 * x 1 / D x) (x 3) (x 4) = P x / D x := by
  dsimp [denominator, P]
  field_simp

/-- The second right denominator is `Q/E`. -/
theorem denominator_right₂ (x : State K) (hE : E x ≠ 0) :
    denominator (x 1) (x 3) (x 4 * x 5 / E x) = Q x / E x := by
  dsimp [denominator, Q]
  field_simp
  ring

/-- The third left denominator is `T`. -/
theorem denominator_left₃ (x : State K) (hD : D x ≠ 0) :
    denominator (D x) (P x / D x) (x 5) = T x := by
  dsimp [denominator, T]
  field_simp

/-- The third right denominator is the same `T`. -/
theorem denominator_right₃ (x : State K) (hE : E x ≠ 0) :
    denominator (x 0) (Q x / E x) (E x) = T x := by
  rw [T_right]
  dsimp [denominator]
  field_simp

/-- The final left denominator is `Q/T`. -/
theorem denominator_left₄ (x : State K) (hD : D x ≠ 0) (hP : P x ≠ 0)
    (hT : T x ≠ 0) :
    denominator (x 1 * x 2 / D x) (x 3 * x 4 * D x / P x)
      (P x * x 5 / (D x * T x)) = Q x / T x := by
  dsimp [denominator]
  field_simp
  dsimp [T, P, Q, D, E, denominator]
  ring

/-- The final right denominator is `P/T`. -/
theorem denominator_right₄ (x : State K) (hE : E x ≠ 0) (hQ : Q x ≠ 0)
    (hT : T x ≠ 0) :
    denominator (x 0 * Q x / (E x * T x)) (x 1 * x 3 * E x / Q x)
      (x 2 * x 4 / E x) = P x / T x := by
  dsimp [denominator]
  field_simp
  dsimp [T, P, Q, D, E, denominator]
  ring

/-- First intermediate state on the left path. -/
def left₁Form (x : State K) : State K :=
  ![x 0 * x 1 / D x, D x, x 1 * x 2 / D x, x 3, x 4, x 5]

/-- Second intermediate state on the left path. -/
def left₂Form (x : State K) : State K :=
  ![x 0 * x 1 * x 3 / P x, D x, x 1 * x 2 / D x,
    P x / D x, x 3 * x 4 * D x / P x, x 5]

/-- Third intermediate state on the left path. -/
def left₃Form (x : State K) : State K :=
  ![x 0 * x 1 * x 3 / P x, P x / T x, x 1 * x 2 / D x,
    T x, x 3 * x 4 * D x / P x, P x * x 5 / (D x * T x)]

/-- First intermediate state on the right path. -/
def right₁Form (x : State K) : State K :=
  ![x 0, x 1, x 2 * x 4 / E x, x 3, E x, x 4 * x 5 / E x]

/-- Second intermediate state on the right path. -/
def right₂Form (x : State K) : State K :=
  ![x 0, x 1 * x 3 * E x / Q x, x 2 * x 4 / E x,
    Q x / E x, E x, x 3 * x 4 * x 5 / Q x]

/-- Third intermediate state on the right path. -/
def right₃Form (x : State K) : State K :=
  ![x 0 * Q x / (E x * T x), x 1 * x 3 * E x / Q x,
    x 2 * x 4 / E x, T x, Q x / T x, x 3 * x 4 * x 5 / Q x]

/-- The common endpoint of the two four-step compositions. -/
def common (x : State K) : State K :=
  ![x 0 * x 1 * x 3 / P x, P x / T x,
    x 1 * x 2 * x 3 * x 4 * T x / (P x * Q x),
    T x, Q x / T x, x 3 * x 4 * x 5 / Q x]

/-- The first left step, with no algebraic cancellation required. -/
theorem step₁₂₃_eq (x : State K) : step₁₂₃ x = left₁Form x := by
  ext i
  fin_cases i <;> rfl

/-- The first right step, with no algebraic cancellation required. -/
theorem step₂₃₄_eq (x : State K) : step₂₃₄ x = right₁Form x := by
  ext i
  fin_cases i <;> rfl

/-- The second left step in normalized form. -/
theorem step₁₂₄_left₁ (x : State K) (hD : D x ≠ 0) (hP : P x ≠ 0) :
    step₁₂₄ (left₁Form x) = left₂Form x := by
  ext i
  fin_cases i <;> simp [step₁₂₄, left₁Form, left₂Form, onTriple, readTriple, map,
    denominator_left₂ x hD]
  all_goals field_simp

/-- The second right step in normalized form. -/
theorem step₁₃₄_right₁ (x : State K) (hE : E x ≠ 0) (hQ : Q x ≠ 0) :
    step₁₃₄ (right₁Form x) = right₂Form x := by
  ext i
  fin_cases i <;> simp [step₁₃₄, right₁Form, right₂Form, onTriple, readTriple, map,
    denominator_right₂ x hE]
  all_goals field_simp

/-- The third left step in normalized form. -/
theorem step₁₃₄_left₂ (x : State K) (hD : D x ≠ 0) (hT : T x ≠ 0) :
    step₁₃₄ (left₂Form x) = left₃Form x := by
  ext i
  fin_cases i <;> simp [step₁₃₄, left₂Form, left₃Form, onTriple, readTriple, map,
    denominator_left₃ x hD]
  all_goals field_simp

/-- The third right step in normalized form. -/
theorem step₁₂₄_right₂ (x : State K) (hE : E x ≠ 0) (hT : T x ≠ 0) :
    step₁₂₄ (right₂Form x) = right₃Form x := by
  ext i
  fin_cases i <;> simp [step₁₂₄, right₂Form, right₃Form, onTriple, readTriple, map,
    denominator_right₃ x hE]
  all_goals field_simp

/-- The final left step equals the common endpoint. -/
theorem step₂₃₄_left₃ (x : State K) (hD : D x ≠ 0) (hP : P x ≠ 0)
    (hQ : Q x ≠ 0) (hT : T x ≠ 0) : step₂₃₄ (left₃Form x) = common x := by
  ext i
  fin_cases i <;> simp [step₂₃₄, left₃Form, common, onTriple, readTriple, map,
    denominator_left₄ x hD hP hT]
  all_goals field_simp

/-- The final right step equals the same common endpoint. -/
theorem step₁₂₃_right₃ (x : State K) (hE : E x ≠ 0) (hP : P x ≠ 0)
    (hQ : Q x ≠ 0) (hT : T x ≠ 0) : step₁₂₃ (right₃Form x) = common x := by
  ext i
  fin_cases i <;> simp [step₁₂₃, right₃Form, common, onTriple, readTriple, map,
    denominator_right₄ x hE hQ hT]
  all_goals field_simp

/-- The left side of the book's functional tetrahedron equation. -/
def leftPath (x : State K) : State K := step₂₃₄ (step₁₃₄ (step₁₂₄ (step₁₂₃ x)))

/-- The right side of the book's functional tetrahedron equation. -/
def rightPath (x : State K) : State K := step₁₂₃ (step₁₂₄ (step₁₃₄ (step₂₃₄ x)))

/-- The left composition has the specified common normal form on the regular domain. -/
theorem leftPath_eq_common (x : State K) (h : Regular x) : leftPath x = common x := by
  rcases h with ⟨hD, _, hP, hQ, hT⟩
  rw [leftPath, step₁₂₃_eq, step₁₂₄_left₁ x hD hP, step₁₃₄_left₂ x hD hT,
    step₂₃₄_left₃ x hD hP hQ hT]

/-- The right composition has the same common normal form on the regular domain. -/
theorem rightPath_eq_common (x : State K) (h : Regular x) : rightPath x = common x := by
  rcases h with ⟨_, hE, hP, hQ, hT⟩
  rw [rightPath, step₂₃₄_eq, step₁₃₄_right₁ x hE hQ, step₁₂₄_right₂ x hE hT,
    step₁₂₃_right₃ x hE hP hQ hT]

/-- The functional tetrahedron identity, Theorem 6.44, with explicit regular domain. -/
theorem tetrahedron (x : State K) (h : Regular x) :
    step₂₃₄ (step₁₃₄ (step₁₂₄ (step₁₂₃ x))) =
      step₁₂₃ (step₁₂₄ (step₁₃₄ (step₂₃₄ x))) :=
  (leftPath_eq_common x h).trans (rightPath_eq_common x h).symm

/-- The domain is nonempty; the six unit inputs are regular over every field. -/
theorem regular_one : Regular (fun _ : Fin 6 ↦ (1 : K)) := by
  norm_num [Regular, D, E, P, Q, T, denominator]

/-- The four actual denominators encountered successively on the left path. -/
def leftDenominators (x : State K) : Fin 4 → K :=
  ![D x,
    denominator (step₁₂₃ x 0) (step₁₂₃ x 3) (step₁₂₃ x 4),
    denominator (step₁₂₄ (step₁₂₃ x) 1) (step₁₂₄ (step₁₂₃ x) 3)
      (step₁₂₄ (step₁₂₃ x) 5),
    denominator (step₁₃₄ (step₁₂₄ (step₁₂₃ x)) 2)
      (step₁₃₄ (step₁₂₄ (step₁₂₃ x)) 4) (step₁₃₄ (step₁₂₄ (step₁₂₃ x)) 5)]

/-- The four actual denominators encountered successively on the right path. -/
def rightDenominators (x : State K) : Fin 4 → K :=
  ![E x,
    denominator (step₂₃₄ x 1) (step₂₃₄ x 3) (step₂₃₄ x 5),
    denominator (step₁₃₄ (step₂₃₄ x) 0) (step₁₃₄ (step₂₃₄ x) 3)
      (step₁₃₄ (step₂₃₄ x) 4),
    denominator (step₁₂₄ (step₁₃₄ (step₂₃₄ x)) 0)
      (step₁₂₄ (step₁₃₄ (step₂₃₄ x)) 1) (step₁₂₄ (step₁₃₄ (step₂₃₄ x)) 2)]

/-- Both actual four-step computations avoid every division by zero. -/
def PathsRegular (x : State K) : Prop :=
  ∀ i, leftDenominators x i ≠ 0 ∧ rightDenominators x i ≠ 0

/-- The second actual left denominator, needing only the first-step domain. -/
theorem leftDenominators_one (x : State K) (hD : D x ≠ 0) :
    leftDenominators x 1 = P x / D x := by
  simpa [leftDenominators, step₁₂₃_eq, left₁Form] using denominator_left₂ x hD

/-- The second actual right denominator, needing only the first-step domain. -/
theorem rightDenominators_one (x : State K) (hE : E x ≠ 0) :
    rightDenominators x 1 = Q x / E x := by
  simpa [rightDenominators, step₂₃₄_eq, right₁Form] using denominator_right₂ x hE

/-- The third actual left denominator, needing regularity of its first two steps. -/
theorem leftDenominators_two (x : State K) (hD : D x ≠ 0) (hP : P x ≠ 0) :
    leftDenominators x 2 = T x := by
  simp only [leftDenominators, step₁₂₃_eq, step₁₂₄_left₁ x hD hP]
  exact denominator_left₃ x hD

/-- Every left-path denominator has an explicit rational expression. -/
theorem leftDenominators_eq (x : State K) (hD : D x ≠ 0) (hP : P x ≠ 0)
    (hT : T x ≠ 0) : leftDenominators x = ![D x, P x / D x, T x, Q x / T x] := by
  simp only [leftDenominators, step₁₂₃_eq, step₁₂₄_left₁ x hD hP, step₁₃₄_left₂ x hD hT]
  simp [left₁Form, left₂Form, left₃Form, denominator_left₂ x hD,
    denominator_left₃ x hD, denominator_left₄ x hD hP hT]

/-- Every right-path denominator has the symmetric explicit rational expression. -/
theorem rightDenominators_eq (x : State K) (hE : E x ≠ 0) (hQ : Q x ≠ 0)
    (hT : T x ≠ 0) : rightDenominators x = ![E x, Q x / E x, T x, P x / T x] := by
  simp only [rightDenominators, step₂₃₄_eq, step₁₃₄_right₁ x hE hQ, step₁₂₄_right₂ x hE hT]
  simp [right₁Form, right₂Form, right₃Form, denominator_right₂ x hE,
    denominator_right₃ x hE, denominator_right₄ x hE hQ hT]

/-- The five polynomial conditions ensure that every actual step is regular. -/
theorem pathsRegular_of_regular (x : State K) (h : Regular x) : PathsRegular x := by
  rcases h with ⟨hD, hE, hP, hQ, hT⟩
  intro i
  rw [leftDenominators_eq x hD hP hT, rightDenominators_eq x hE hQ hT]
  fin_cases i <;> simp [hD, hE, hP, hQ, hT]

/-- Conversely, regularity of the actual computations forces the five polynomial conditions. -/
theorem regular_of_pathsRegular (x : State K) (h : PathsRegular x) : Regular x := by
  have hD : D x ≠ 0 := (h 0).1
  have hE : E x ≠ 0 := (h 0).2
  have hP : P x ≠ 0 :=
    (div_ne_zero_iff.mp ((leftDenominators_one x hD) ▸ (h 1).1)).1
  have hQ : Q x ≠ 0 :=
    (div_ne_zero_iff.mp ((rightDenominators_one x hE) ▸ (h 1).2)).1
  exact ⟨hD, hE, hP, hQ, (leftDenominators_two x hD hP) ▸ (h 2).1⟩

/-- The declared polynomial domain is exactly the simultaneous domain of the two paths,
with no additional nonzero-input restrictions. -/
theorem regular_iff_pathsRegular (x : State K) : Regular x ↔ PathsRegular x :=
  ⟨pathsRegular_of_regular x, regular_of_pathsRegular x⟩

/-- Equivalent formulation of the tetrahedron equation using only its actual step domains. -/
theorem tetrahedron_of_pathsRegular (x : State K) (h : PathsRegular x) :
    leftPath x = rightPath x := tetrahedron x (regular_of_pathsRegular x h)

end IntegrableSystems.Simplex.Tetrahedron
