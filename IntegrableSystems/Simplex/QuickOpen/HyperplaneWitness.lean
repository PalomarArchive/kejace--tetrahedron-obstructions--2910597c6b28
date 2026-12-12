module

public import IntegrableSystems.Simplex.QuickOpen.HyperplaneFamily

/-!
# The hyperplanes `a = β b + γ c` fail the tetrahedron equation generically

For the block `A_{β,γ}(b, c, d) = [[β b + γ c, b], [c, d]]` of `HyperplaneFamily.lean` and
parameters `β, γ` with `Good β γ`, that is `β ≠ 0`, `γ ≠ 0` and

    2β + γ + 1,  3β + γ,  β + 1,  β + γ + 1,  βγ + 1,  βγ - β - γ,
    β² + β + γ + 1,  β²γ + β + γ,  β²γ + βγ + β + γ + 1          all nonzero,

the six labels `(b, c, d)`

    (-1/β, 0, 1), (γ, -β, 0), (-β, -β, -1), (γ, -1, 0), (0, -1/β, 1/β), (0, β, -1/γ)

form a state at which all eight local steps of the two tetrahedron paths lie in the domain of
local uniqueness (`pathsDomain_witness`), and the two paths end at different states
(`leftPath_ne_rightPath`): in slot 2 (plane `23`) the `c`-coordinate is `1` on the left path and
`β² + β + γ + 1` on the right path, and in slot 5 (plane `34`) the `b`-coordinate is `β²/γ` on
the left path and `-β` on the right path. The two pairs agree only if `β² + β + γ = 0` and
`β (β + γ) = 0`, which forces `β = 0`.

Consequences, by `RationalLocal.nearAt_discrepancy`:

* `generically_discrepancy`: for a generic state in `K¹⁸` all eight local steps lie in the
  domain and the two paths end at different states (every field).
* `not_generically_tetrahedron`: the tetrahedron equation does not hold generically (infinite
  fields).
* `counterexample`: the polynomial family `polyBlock β γ` on `𝔸³` has nonzero determinant,
  generically one output for each input, generically one input for each output, and a generic
  tetrahedron discrepancy (every field; all hypotheses on `β, γ` are explicit).
* `not_birationalClaim_three_of`: every such `(β, γ)` refutes
  `TGL2Birational.BirationalClaim K 3` over an infinite field.

The nine polynomials are sufficient conditions for this one witness state. They are not claimed
to be necessary for the failure of the tetrahedron equation.

Each of the eight local values is certified by `localMap_eq_of_forward`: the stated output has
the same forward product as the reverse product of the input (nine identities of rational
functions in `β, γ`), and seven quantities of the output are nonzero. The witness and the
intermediate states were found by `scripts/cas/quick_open/hyp_w1.py`
(`cas-data/quick-open/hyp_w1.txt`), which is discovery data only.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.QuickOpen.Hyperplane

open Matrix MvPolynomial
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic (Generically NearAt RationalAt RationalLocal evalBlock
  tripleOf stateOf mapTriple conjMap eq_conjMap_iff paths_conjMap_iff tripleEquiv
  tripleEquiv_apply onTriple_eq pathsDomain_iff)
open IntegrableSystems.Simplex.TGL2Birational (Label Entries labelOf coordTriple coordState
  BirationalClaim not_birationalClaim_of)

variable {K : Type*} [Field K]

/-- The polynomial `2β + γ + 1`. -/
def fac1 (β γ : K) : K := 2 * β + γ + 1

/-- The polynomial `3β + γ`. -/
def fac2 (β γ : K) : K := 3 * β + γ

/-- The polynomial `β + 1`. -/
def fac3 (β _γ : K) : K := β + 1

/-- The polynomial `β + γ + 1`. -/
def fac4 (β γ : K) : K := β + γ + 1

/-- The polynomial `βγ + 1`. -/
def fac5 (β γ : K) : K := β * γ + 1

/-- The polynomial `βγ - β - γ`. -/
def fac6 (β γ : K) : K := β * γ - β - γ

/-- The polynomial `β² + β + γ + 1`. -/
def fac7 (β γ : K) : K := β ^ 2 + β + γ + 1

/-- The polynomial `β²γ + β + γ`. -/
def fac8 (β γ : K) : K := β ^ 2 * γ + β + γ

/-- The polynomial `β²γ + βγ + β + γ + 1`. -/
def fac9 (β γ : K) : K := β ^ 2 * γ + β * γ + β + γ + 1

/-- The parameters at which the witness state is regular: `β`, `γ` and the nine polynomials
`fac1, …, fac9` are nonzero. -/
structure Good (β γ : K) : Prop where
  /-- `β ≠ 0`. -/
  hβ : β ≠ 0
  /-- `γ ≠ 0`. -/
  hγ : γ ≠ 0
  /-- `2β + γ + 1 ≠ 0`. -/
  h1 : fac1 β γ ≠ 0
  /-- `3β + γ ≠ 0`. -/
  h2 : fac2 β γ ≠ 0
  /-- `β + 1 ≠ 0`. -/
  h3 : fac3 β γ ≠ 0
  /-- `β + γ + 1 ≠ 0`. -/
  h4 : fac4 β γ ≠ 0
  /-- `βγ + 1 ≠ 0`. -/
  h5 : fac5 β γ ≠ 0
  /-- `βγ - β - γ ≠ 0`. -/
  h6 : fac6 β γ ≠ 0
  /-- `β² + β + γ + 1 ≠ 0`. -/
  h7 : fac7 β γ ≠ 0
  /-- `β²γ + β + γ ≠ 0`. -/
  h8 : fac8 β γ ≠ 0
  /-- `β²γ + βγ + β + γ + 1 ≠ 0`. -/
  h9 : fac9 β γ ≠ 0

/-- In characteristic zero the parameters `β = γ = 1` of `TGL2Birational` are good. -/
theorem good_one_one [CharZero K] : Good (1 : K) 1 := by
  refine ⟨one_ne_zero, one_ne_zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [fac1, fac2, fac3, fac4, fac5, fac6, fac7, fac8, fac9]

variable (β γ : K)

local notation "f₁" => fac1 β γ
local notation "f₂" => fac2 β γ
local notation "f₃" => fac3 β γ
local notation "f₄" => fac4 β γ
local notation "f₅" => fac5 β γ
local notation "f₆" => fac6 β γ
local notation "f₇" => fac7 β γ
local notation "f₈" => fac8 β γ
local notation "f₉" => fac9 β γ

/-- The witness state, labels `(b, c, d)` in the plane order `(12,13,23,14,24,34)`. -/
def witness : State (Label K) :=
  ![(-1 / β, 0, 1),
    (γ, -β, 0),
    (-β, -β, -1),
    (γ, -1, 0),
    (0, -1 / β, 1 / β),
    (0, β, -1 / γ)]

/-- The left path after the update on face `123`. -/
def left1 : State (Label K) :=
  ![(-β / f₁, β ^ 2 / (γ * f₁), 0),
    (-(γ * f₄) / β, -β, -f₃ / f₁),
    (-(γ * f₁) / β, f₁, 0),
    (γ, -1, 0),
    (0, -1 / β, 1 / β),
    (0, β, -1 / γ)]

/-- The left path after the updates on faces `123, 124`. -/
def left2 : State (Label K) :=
  ![(-γ / β, 1, 0),
    (-(γ * f₄) / β, -β, -f₃ / f₁),
    (-(γ * f₁) / β, f₁, 0),
    (0, -β / (γ * f₁), γ / (β ^ 2 * f₂)),
    (-β, β ^ 2 * f₂ / (γ * f₁), 0),
    (0, β, -1 / γ)]

/-- The left path after the updates on faces `123, 124, 134`. -/
def left3 : State (Label K) :=
  ![(-γ / β, 1, 0),
    (-γ / β, β * γ / f₅, γ * f₃ / f₄),
    (-(γ * f₁) / β, f₁, 0),
    (0, -(β * f₅) / γ, f₉ / (β * f₄)),
    (-β, β ^ 2 * f₂ / (γ * f₁), 0),
    (0, -(β * f₄) / (γ * f₁), -f₄ / (β * f₂ * f₉))]

/-- The end of the left path. -/
def left4 : State (Label K) :=
  ![(-γ / β, 1, 0),
    (-γ / β, β * γ / f₅, γ * f₃ / f₄),
    (-γ / β, 1, 0),
    (0, -(β * f₅) / γ, f₉ / (β * f₄)),
    (0, -(β * f₄) / γ, γ ^ 2 * f₄ / (β ^ 2 * f₆ * f₉)),
    (β ^ 2 / γ, β ^ 2 * f₆ / γ ^ 2, 0)]

/-- The right path after the update on face `234`. -/
def right1 : State (Label K) :=
  ![(-1 / β, 0, 1),
    (γ, -β, 0),
    (-γ / β, γ * β ^ 2 / f₈, γ),
    (γ, -1, 0),
    (0, -f₈ / γ, f₅ / β),
    (0, -β / γ, -1 / (γ * f₅))]

/-- The right path after the updates on faces `234, 134`. -/
def right2 : State (Label K) :=
  ![(-1 / β, 0, 1),
    (-γ / β, 1, 0),
    (-γ / β, γ * β ^ 2 / f₈, γ),
    (0, β ^ 2 / γ, -γ / (β * f₆ * f₅)),
    (0, -f₈ / γ, f₅ / β),
    (-β, -(β * f₆) / γ, 0)]

/-- The right path after the updates on faces `234, 134, 124`. -/
def right3 : State (Label K) :=
  ![(1 / f₅, 0, f₈ / (β * f₅)),
    (-γ / β, 1, 0),
    (-γ / β, γ * β ^ 2 / f₈, γ),
    (0, -(β * f₅) / γ, f₉ / (β * f₅)),
    (0, -(β * f₅) / γ, -(γ * f₅) / (β * f₆ * f₉)),
    (-β, -(β * f₆) / γ, 0)]

/-- The end of the right path. -/
def right4 : State (Label K) :=
  ![(1 / f₇, -β / (γ * f₇), 0),
    (γ ^ 2 * f₄ / (β ^ 2 * f₅), β * γ / f₅, γ * f₃ / (f₅ * f₇)),
    (-(γ * f₇) / β, f₇, 0),
    (0, -(β * f₅) / γ, f₉ / (β * f₅)),
    (0, -(β * f₅) / γ, -(γ * f₅) / (β * f₆ * f₉)),
    (-β, -(β * f₆) / γ, 0)]

/-- Check an identity of rational functions in `β, γ` whose denominators are products of `β`,
`γ` and the nine polynomials: clear denominators with the polynomials kept as atoms, then
expand them. -/
local macro "cert" : tactic =>
  `(tactic| (
    try simp only [blockDet, forward, reverse]
    try field_simp
    first
      | done
      | (simp only [fac1, fac2, fac3, fac4, fac5, fac6, fac7, fac8, fac9]; ring1)
      | ring1))

/-- Prove that a product or quotient of nonzero factors is nonzero. -/
local macro "nz" : tactic =>
  `(tactic| repeat' first
    | assumption
    | exact one_ne_zero
    | apply div_ne_zero
    | apply mul_ne_zero
    | apply neg_ne_zero.mpr
    | apply pow_ne_zero)

variable {β γ}

theorem local_left1 (h : Good β γ) :
    Domain β γ ((-1 / β, 0, 1), (γ, -β, 0), (-β, -β, -1)) ∧
    localMap β γ ((-1 / β, 0, 1), (γ, -β, 0), (-β, -β, -1)) =
      ((-β / f₁, β ^ 2 / (γ * f₁), 0), (-(γ * f₄) / β, -β, -f₃ / f₁),
        (-(γ * f₁) / β, f₁, 0)) := by
  obtain ⟨hβ, hγ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have ha2 : β * (-(γ * f₄) / β) + γ * -β = -(γ * f₁) := by cert
  have hδ1 : blockDet β γ (-β / f₁, β ^ 2 / (γ * f₁), 0) = β ^ 3 / (γ * f₁ ^ 2) := by cert
  have hδ2 : blockDet β γ (-(γ * f₄) / β, -β, -f₃ / f₁) = -γ ^ 2 := by cert
  have hδ3 : blockDet β γ (-(γ * f₁) / β, f₁, 0) = γ * f₁ ^ 2 / β := by cert
  refine localMap_eq_of_forward β γ hβ hγ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext <;> cert
  · nz
  · nz
  · nz
  · rw [ha2]; nz
  · rw [hδ1]; nz
  · rw [hδ2]; nz
  · rw [hδ3]; nz

theorem local_left2 (h : Good β γ) :
    Domain β γ ((-β / f₁, β ^ 2 / (γ * f₁), 0), (γ, -1, 0), (0, -1 / β, 1 / β)) ∧
    localMap β γ ((-β / f₁, β ^ 2 / (γ * f₁), 0), (γ, -1, 0), (0, -1 / β, 1 / β)) =
      ((-γ / β, 1, 0), (0, -β / (γ * f₁), γ / (β ^ 2 * f₂)),
        (-β, β ^ 2 * f₂ / (γ * f₁), 0)) := by
  obtain ⟨hβ, hγ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have ha2 : β * 0 + γ * (-β / (γ * f₁)) = -β / f₁ := by cert
  have hδ1 : blockDet β γ (-γ / β, 1, 0) = γ / β := by cert
  have hδ2 : blockDet β γ (0, -β / (γ * f₁), γ / (β ^ 2 * f₂)) = -γ / (β * f₁ * f₂) := by cert
  have hδ3 : blockDet β γ (-β, β ^ 2 * f₂ / (γ * f₁), 0) = β ^ 3 * f₂ / (γ * f₁) := by cert
  refine localMap_eq_of_forward β γ hβ hγ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext <;> cert
  · nz
  · nz
  · nz
  · rw [ha2]; nz
  · rw [hδ1]; nz
  · rw [hδ2]; nz
  · rw [hδ3]; nz

theorem local_left3 (h : Good β γ) :
    Domain β γ
      ((-(γ * f₄) / β, -β, -f₃ / f₁), (0, -β / (γ * f₁), γ / (β ^ 2 * f₂)), (0, β, -1 / γ)) ∧
    localMap β γ
      ((-(γ * f₄) / β, -β, -f₃ / f₁), (0, -β / (γ * f₁), γ / (β ^ 2 * f₂)), (0, β, -1 / γ)) =
      ((-γ / β, β * γ / f₅, γ * f₃ / f₄), (0, -(β * f₅) / γ, f₉ / (β * f₄)),
        (0, -(β * f₄) / (γ * f₁), -f₄ / (β * f₂ * f₉))) := by
  obtain ⟨hβ, hγ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have ha2 : β * 0 + γ * (-(β * f₅) / γ) = -(β * f₅) := by cert
  have hδ1 : blockDet β γ (-γ / β, β * γ / f₅, γ * f₃ / f₄) = γ ^ 3 / (f₄ * f₅) := by cert
  have hδ2 : blockDet β γ (0, -(β * f₅) / γ, f₉ / (β * f₄)) = -(f₅ * f₉) / f₄ := by cert
  have hδ3 : blockDet β γ (0, -(β * f₄) / (γ * f₁), -f₄ / (β * f₂ * f₉)) =
      f₄ ^ 2 / (f₁ * f₂ * f₉) := by cert
  refine localMap_eq_of_forward β γ hβ hγ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext <;> cert
  · nz
  · nz
  · nz
  · rw [ha2]; nz
  · rw [hδ1]; nz
  · rw [hδ2]; nz
  · rw [hδ3]; nz

theorem local_left4 (h : Good β γ) :
    Domain β γ
      ((-(γ * f₁) / β, f₁, 0), (-β, β ^ 2 * f₂ / (γ * f₁), 0),
        (0, -(β * f₄) / (γ * f₁), -f₄ / (β * f₂ * f₉))) ∧
    localMap β γ
      ((-(γ * f₁) / β, f₁, 0), (-β, β ^ 2 * f₂ / (γ * f₁), 0),
        (0, -(β * f₄) / (γ * f₁), -f₄ / (β * f₂ * f₉))) =
      ((-γ / β, 1, 0), (0, -(β * f₄) / γ, γ ^ 2 * f₄ / (β ^ 2 * f₆ * f₉)),
        (β ^ 2 / γ, β ^ 2 * f₆ / γ ^ 2, 0)) := by
  obtain ⟨hβ, hγ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have ha2 : β * 0 + γ * (-(β * f₄) / γ) = -(β * f₄) := by cert
  have hδ1 : blockDet β γ (-γ / β, 1, 0) = γ / β := by cert
  have hδ2 : blockDet β γ (0, -(β * f₄) / γ, γ ^ 2 * f₄ / (β ^ 2 * f₆ * f₉)) =
      -(γ ^ 2 * f₄ ^ 2) / (β * f₆ * f₉) := by cert
  have hδ3 : blockDet β γ (β ^ 2 / γ, β ^ 2 * f₆ / γ ^ 2, 0) = -(β ^ 4 * f₆) / γ ^ 3 := by cert
  refine localMap_eq_of_forward β γ hβ hγ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext <;> cert
  · nz
  · nz
  · nz
  · rw [ha2]; nz
  · rw [hδ1]; nz
  · rw [hδ2]; nz
  · rw [hδ3]; nz

theorem local_right1 (h : Good β γ) :
    Domain β γ ((-β, -β, -1), (0, -1 / β, 1 / β), (0, β, -1 / γ)) ∧
    localMap β γ ((-β, -β, -1), (0, -1 / β, 1 / β), (0, β, -1 / γ)) =
      ((-γ / β, γ * β ^ 2 / f₈, γ), (0, -f₈ / γ, f₅ / β), (0, -β / γ, -1 / (γ * f₅))) := by
  obtain ⟨hβ, hγ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have ha2 : β * 0 + γ * (-f₈ / γ) = -f₈ := by cert
  have hδ1 : blockDet β γ (-γ / β, γ * β ^ 2 / f₈, γ) = -γ ^ 3 / f₈ := by cert
  have hδ2 : blockDet β γ (0, -f₈ / γ, f₅ / β) = -(f₅ * f₈) / β := by cert
  have hδ3 : blockDet β γ (0, -β / γ, -1 / (γ * f₅)) = β / (γ * f₅) := by cert
  refine localMap_eq_of_forward β γ hβ hγ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext <;> cert
  · nz
  · nz
  · nz
  · rw [ha2]; nz
  · rw [hδ1]; nz
  · rw [hδ2]; nz
  · rw [hδ3]; nz

theorem local_right2 (h : Good β γ) :
    Domain β γ ((γ, -β, 0), (γ, -1, 0), (0, -β / γ, -1 / (γ * f₅))) ∧
    localMap β γ ((γ, -β, 0), (γ, -1, 0), (0, -β / γ, -1 / (γ * f₅))) =
      ((-γ / β, 1, 0), (0, β ^ 2 / γ, -γ / (β * f₆ * f₅)), (-β, -(β * f₆) / γ, 0)) := by
  obtain ⟨hβ, hγ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have ha2 : β * 0 + γ * (β ^ 2 / γ) = β ^ 2 := by cert
  have hδ1 : blockDet β γ (-γ / β, 1, 0) = γ / β := by cert
  have hδ2 : blockDet β γ (0, β ^ 2 / γ, -γ / (β * f₆ * f₅)) = -(β * γ) / (f₆ * f₅) := by cert
  have hδ3 : blockDet β γ (-β, -(β * f₆) / γ, 0) = -(β ^ 2 * f₆) / γ := by cert
  refine localMap_eq_of_forward β γ hβ hγ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext <;> cert
  · nz
  · nz
  · nz
  · rw [ha2]; nz
  · rw [hδ1]; nz
  · rw [hδ2]; nz
  · rw [hδ3]; nz

theorem local_right3 (h : Good β γ) :
    Domain β γ
      ((-1 / β, 0, 1), (0, β ^ 2 / γ, -γ / (β * f₆ * f₅)), (0, -f₈ / γ, f₅ / β)) ∧
    localMap β γ
      ((-1 / β, 0, 1), (0, β ^ 2 / γ, -γ / (β * f₆ * f₅)), (0, -f₈ / γ, f₅ / β)) =
      ((1 / f₅, 0, f₈ / (β * f₅)), (0, -(β * f₅) / γ, f₉ / (β * f₅)),
        (0, -(β * f₅) / γ, -(γ * f₅) / (β * f₆ * f₉))) := by
  obtain ⟨hβ, hγ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have ha2 : β * 0 + γ * (-(β * f₅) / γ) = -(β * f₅) := by cert
  have hδ1 : blockDet β γ (1 / f₅, 0, f₈ / (β * f₅)) = f₈ / f₅ ^ 2 := by cert
  have hδ2 : blockDet β γ (0, -(β * f₅) / γ, f₉ / (β * f₅)) = -f₉ := by cert
  have hδ3 : blockDet β γ (0, -(β * f₅) / γ, -(γ * f₅) / (β * f₆ * f₉)) =
      γ * f₅ ^ 2 / (f₆ * f₉) := by cert
  refine localMap_eq_of_forward β γ hβ hγ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext <;> cert
  · nz
  · nz
  · nz
  · rw [ha2]; nz
  · rw [hδ1]; nz
  · rw [hδ2]; nz
  · rw [hδ3]; nz

theorem local_right4 (h : Good β γ) :
    Domain β γ
      ((1 / f₅, 0, f₈ / (β * f₅)), (-γ / β, 1, 0), (-γ / β, γ * β ^ 2 / f₈, γ)) ∧
    localMap β γ
      ((1 / f₅, 0, f₈ / (β * f₅)), (-γ / β, 1, 0), (-γ / β, γ * β ^ 2 / f₈, γ)) =
      ((1 / f₇, -β / (γ * f₇), 0),
        (γ ^ 2 * f₄ / (β ^ 2 * f₅), β * γ / f₅, γ * f₃ / (f₅ * f₇)),
        (-(γ * f₇) / β, f₇, 0)) := by
  obtain ⟨hβ, hγ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have ha2 : β * (γ ^ 2 * f₄ / (β ^ 2 * f₅)) + γ * (β * γ / f₅) = γ ^ 2 * f₇ / (β * f₅) := by
    cert
  have hδ1 : blockDet β γ (1 / f₇, -β / (γ * f₇), 0) = β / (γ * f₇ ^ 2) := by cert
  have hδ2 : blockDet β γ (γ ^ 2 * f₄ / (β ^ 2 * f₅), β * γ / f₅, γ * f₃ / (f₅ * f₇)) =
      -γ ^ 4 / (β * f₅ ^ 2) := by cert
  have hδ3 : blockDet β γ (-(γ * f₇) / β, f₇, 0) = γ * f₇ ^ 2 / β := by cert
  refine localMap_eq_of_forward β γ hβ hγ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext <;> cert
  · nz
  · nz
  · nz
  · rw [ha2]; nz
  · rw [hδ1]; nz
  · rw [hδ2]; nz
  · rw [hδ3]; nz

theorem step_left1 (h : Good β γ) : step₁₂₃ (localMap β γ) (witness β γ) = left1 β γ := by
  rw [step₁₂₃, onTriple_eq _ 0 1 2 _ _ _ _ (local_left1 h).2]
  funext i
  fin_cases i <;> rfl

theorem step_left2 (h : Good β γ) : step₁₂₄ (localMap β γ) (left1 β γ) = left2 β γ := by
  rw [step₁₂₄, onTriple_eq _ 0 3 4 _ _ _ _ (local_left2 h).2]
  funext i
  fin_cases i <;> rfl

theorem step_left3 (h : Good β γ) : step₁₃₄ (localMap β γ) (left2 β γ) = left3 β γ := by
  rw [step₁₃₄, onTriple_eq _ 1 3 5 _ _ _ _ (local_left3 h).2]
  funext i
  fin_cases i <;> rfl

theorem step_left4 (h : Good β γ) : step₂₃₄ (localMap β γ) (left3 β γ) = left4 β γ := by
  rw [step₂₃₄, onTriple_eq _ 2 4 5 _ _ _ _ (local_left4 h).2]
  funext i
  fin_cases i <;> rfl

theorem step_right1 (h : Good β γ) : step₂₃₄ (localMap β γ) (witness β γ) = right1 β γ := by
  rw [step₂₃₄, onTriple_eq _ 2 4 5 _ _ _ _ (local_right1 h).2]
  funext i
  fin_cases i <;> rfl

theorem step_right2 (h : Good β γ) : step₁₃₄ (localMap β γ) (right1 β γ) = right2 β γ := by
  rw [step₁₃₄, onTriple_eq _ 1 3 5 _ _ _ _ (local_right2 h).2]
  funext i
  fin_cases i <;> rfl

theorem step_right3 (h : Good β γ) : step₁₂₄ (localMap β γ) (right2 β γ) = right3 β γ := by
  rw [step₁₂₄, onTriple_eq _ 0 3 4 _ _ _ _ (local_right3 h).2]
  funext i
  fin_cases i <;> rfl

theorem step_right4 (h : Good β γ) : step₁₂₃ (localMap β γ) (right3 β γ) = right4 β γ := by
  rw [step₁₂₃, onTriple_eq _ 0 1 2 _ _ _ _ (local_right4 h).2]
  funext i
  fin_cases i <;> rfl

/-- The actual left tetrahedron path of the witness. -/
theorem leftPath_witness (h : Good β γ) :
    leftPath (localMap β γ) (witness β γ) = left4 β γ := by
  rw [leftPath, step_left1 h, step_left2 h, step_left3 h, step_left4 h]

/-- The actual right tetrahedron path of the witness. -/
theorem rightPath_witness (h : Good β γ) :
    rightPath (localMap β γ) (witness β γ) = right4 β γ := by
  rw [rightPath, step_right1 h, step_right2 h, step_right3 h, step_right4 h]

/-- All eight local steps of the two paths of the witness lie in the domain of local
uniqueness. -/
theorem pathsDomain_witness (h : Good β γ) :
    PathsDomain (localMap β γ) (Domain β γ) (witness β γ) := by
  rw [pathsDomain_iff, step_left1 h, step_left2 h, step_left3 h, step_right1 h, step_right2 h,
    step_right3 h]
  exact ⟨⟨(local_left1 h).1, (local_left2 h).1, (local_left3 h).1, (local_left4 h).1⟩,
    (local_right1 h).1, (local_right2 h).1, (local_right3 h).1, (local_right4 h).1⟩

/-- The two paths of the witness end at different states. In slot 2 the `c`-coordinate is `1`
on the left and `β² + β + γ + 1` on the right; in slot 5 the `b`-coordinate is `β²/γ` on the
left and `-β` on the right. Equality of both pairs forces `β² = 0`. -/
theorem leftPath_ne_rightPath (h : Good β γ) :
    leftPath (localMap β γ) (witness β γ) ≠ rightPath (localMap β γ) (witness β γ) := by
  rw [leftPath_witness h, rightPath_witness h]
  intro he
  have e1 : (1 : K) = fac7 β γ := congrArg (fun s : State (Label K) ↦ (s 2).2.1) he
  have e2 : β ^ 2 / γ = -β := congrArg (fun s : State (Label K) ↦ (s 5).1) he
  rw [fac7] at e1
  rw [div_eq_iff h.hγ] at e2
  have e3 : β * (β + γ) = 0 := by linear_combination e2
  have e4 : β + γ = 0 := (mul_eq_zero.mp e3).resolve_left h.hβ
  have e5 : β ^ 2 = 0 := by linear_combination (-1 : K) * e1 - e4
  exact h.hβ ((pow_eq_zero_iff two_ne_zero).mp e5)

/-- For good parameters the explicit rational local map of the family
`[[β b + γ c, b], [c, d]]` is not a tetrahedron map. -/
theorem not_isTetrahedronMap (h : Good β γ) : ¬ IsTetrahedronMap (localMap β γ) :=
  fun ht ↦ leftPath_ne_rightPath h (ht (witness β γ))

variable (β γ) in
/-- The coordinates of the witness state. -/
def witnessPoint : Fin 6 × Fin 3 → K := fun i ↦
  if i.2 = 0 then (witness β γ i.1).1 else if i.2 = 1 then (witness β γ i.1).2.1
  else (witness β γ i.1).2.2

theorem coordState_witnessPoint : coordState (witnessPoint β γ) = witness β γ := by
  funext k
  simp [coordState, labelOf, witnessPoint]

/-- Near the witness, all eight local steps of the two paths lie in the domain of local
uniqueness and the two paths end at different states. -/
theorem nearAt_discrepancy (h : Good β γ) :
    NearAt (witnessPoint β γ) fun x ↦
      PathsDomain (localMap β γ) (Domain β γ) (coordState x) ∧
        leftPath (localMap β γ) (coordState x) ≠ rightPath (localMap β γ) (coordState x) := by
  refine (rationalLocal (Fin 6 × Fin 3) β γ h.hβ h.hγ).nearAt_discrepancy
    (ratState_coordState β γ h.hβ h.hγ _) ?_ ?_
  · rw [coordState_witnessPoint]
    exact pathsDomain_witness h
  · rw [coordState_witnessPoint]
    exact leftPath_ne_rightPath h

/-- **Generic tetrahedron discrepancy.** For good parameters and a generic state of the family
`[[β b + γ c, b], [c, d]]`, all eight local steps of the two tetrahedron paths lie in the
domain of local uniqueness, and the two paths end at different states. -/
theorem generically_discrepancy (h : Good β γ) :
    Generically fun x : Fin 6 × Fin 3 → K ↦
      PathsDomain (localMap β γ) (Domain β γ) (coordState x) ∧
        leftPath (localMap β γ) (coordState x) ≠ rightPath (localMap β γ) (coordState x) :=
  (nearAt_discrepancy h).generically

/-- For good parameters over an infinite field, the tetrahedron equation is not a generic
identity for the local map of the family `[[β b + γ c, b], [c, d]]`. -/
theorem not_generically_tetrahedron [Infinite K] (h : Good β γ) :
    ¬ Generically fun x : Fin 6 × Fin 3 → K ↦
      leftPath (localMap β γ) (coordState x) = rightPath (localMap β γ) (coordState x) :=
  Generically.not_of_not ((generically_discrepancy h).mono fun _ hx ↦ hx.2)

/-- The counterexample for good parameters with every part displayed: a polynomial family with
nonzero determinant, generic uniqueness of the output, generic uniqueness of the input, and a
generic tetrahedron discrepancy. -/
theorem counterexample_of_good (h : Good β γ) :
    (polyBlock β γ).det ≠ 0 ∧
    (Generically fun x : Fin 3 × Fin 3 → K ↦
      ∀ q' : Triple (Fin 3 → K),
        LocalEquation (evalBlock (polyBlock β γ)) (tripleOf x) q' ↔
          q' = polyMap β γ (tripleOf x)) ∧
    (Generically fun x : Fin 3 × Fin 3 → K ↦
      ∀ q : Triple (Fin 3 → K),
        LocalEquation (evalBlock (polyBlock β γ)) q (tripleOf x) ↔
          q = polyInvMap β γ (tripleOf x)) ∧
    (Generically fun x : Fin 6 × Fin 3 → K ↦
      leftPath (polyMap β γ) (stateOf x) ≠ rightPath (polyMap β γ) (stateOf x)) := by
  have hS : ∀ x : Fin 6 × Fin 3 → K, stateOf x = (tripleEquiv K).symm ∘ coordState x := by
    intro x
    funext k i
    fin_cases i <;> rfl
  refine ⟨polyBlock_det_ne_zero β γ, generically_poly_local_iff β γ h.hβ h.hγ,
    generically_poly_inverse_local_iff β γ h.hβ h.hγ, ?_⟩
  refine (generically_discrepancy h).mono fun x hx he ↦ hx.2 ?_
  rw [hS x] at he
  exact (paths_conjMap_iff (tripleEquiv K) _ (coordState x)).mp he

/-- **The hyperplanes `a = β b + γ c` are birational and fail the tetrahedron equation.** Over
every field `K`, for `β ≠ 0`, `γ ≠ 0` outside the zero sets of the nine displayed polynomials,
the polynomial family `[[β b + γ c, b], [c, d]]` on `𝔸³` has nonzero determinant, generically
one output for each input (`polyMap β γ`), generically one input for each output
(`polyInvMap β γ`), and its two tetrahedron paths differ at a generic state. -/
theorem counterexample (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (h1 : 2 * β + γ + 1 ≠ 0) (h2 : 3 * β + γ ≠ 0) (h3 : β + 1 ≠ 0) (h4 : β + γ + 1 ≠ 0)
    (h5 : β * γ + 1 ≠ 0) (h6 : β * γ - β - γ ≠ 0) (h7 : β ^ 2 + β + γ + 1 ≠ 0)
    (h8 : β ^ 2 * γ + β + γ ≠ 0) (h9 : β ^ 2 * γ + β * γ + β + γ + 1 ≠ 0) :
    (polyBlock β γ).det ≠ 0 ∧
    (Generically fun x : Fin 3 × Fin 3 → K ↦
      ∀ q' : Triple (Fin 3 → K),
        LocalEquation (evalBlock (polyBlock β γ)) (tripleOf x) q' ↔
          q' = polyMap β γ (tripleOf x)) ∧
    (Generically fun x : Fin 3 × Fin 3 → K ↦
      ∀ q : Triple (Fin 3 → K),
        LocalEquation (evalBlock (polyBlock β γ)) q (tripleOf x) ↔
          q = polyInvMap β γ (tripleOf x)) ∧
    (Generically fun x : Fin 6 × Fin 3 → K ↦
      leftPath (polyMap β γ) (stateOf x) ≠ rightPath (polyMap β γ) (stateOf x)) :=
  counterexample_of_good ⟨hβ, hγ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- Over an infinite field and under the hypotheses of `counterexample`, the tetrahedron
equation of `polyMap β γ` is not a generic identity. -/
theorem not_generically_poly_tetrahedron [Infinite K] (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (h1 : 2 * β + γ + 1 ≠ 0) (h2 : 3 * β + γ ≠ 0) (h3 : β + 1 ≠ 0) (h4 : β + γ + 1 ≠ 0)
    (h5 : β * γ + 1 ≠ 0) (h6 : β * γ - β - γ ≠ 0) (h7 : β ^ 2 + β + γ + 1 ≠ 0)
    (h8 : β ^ 2 * γ + β + γ ≠ 0) (h9 : β ^ 2 * γ + β * γ + β + γ + 1 ≠ 0) :
    ¬ Generically fun x : Fin 6 × Fin 3 → K ↦
      leftPath (polyMap β γ) (stateOf x) = rightPath (polyMap β γ) (stateOf x) :=
  Generically.not_of_not (counterexample β γ hβ hγ h1 h2 h3 h4 h5 h6 h7 h8 h9).2.2.2

/-- Over an infinite field every pair `(β, γ)` as in `counterexample` refutes T-GL2-BIR on
affine 3-space. -/
theorem not_birationalClaim_three_of [Infinite K] (β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (h1 : 2 * β + γ + 1 ≠ 0) (h2 : 3 * β + γ ≠ 0) (h3 : β + 1 ≠ 0) (h4 : β + γ + 1 ≠ 0)
    (h5 : β * γ + 1 ≠ 0) (h6 : β * γ - β - γ ≠ 0) (h7 : β ^ 2 + β + γ + 1 ≠ 0)
    (h8 : β ^ 2 * γ + β + γ ≠ 0) (h9 : β ^ 2 * γ + β * γ + β + γ + 1 ≠ 0) :
    ¬ BirationalClaim K 3 :=
  not_birationalClaim_of (tripleEquiv K) (polyBlock β γ) (polyBlock_det_ne_zero β γ)
    (block β γ) (evalBlock_polyBlock β γ) (localMap β γ) (invMap β γ) coordTriple coordState
    (fun _ ↦ rfl)
    (fun x ↦ by
      funext k i
      fin_cases i <;> rfl)
    ((generically_local_iff β γ hβ hγ).mono fun _ hx ↦ hx.2.1)
    ((generically_inverse_local_iff β γ hβ hγ).mono fun _ hx ↦ hx.2.1)
    (not_generically_tetrahedron ⟨hβ, hγ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩)

end IntegrableSystems.Simplex.QuickOpen.Hyperplane
