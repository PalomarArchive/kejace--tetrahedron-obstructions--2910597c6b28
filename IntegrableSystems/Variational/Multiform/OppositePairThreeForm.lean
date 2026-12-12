module

public import IntegrableSystems.Classification.MiwaCube
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic

/-!
# The opposite-pair quadratic three-form ansatz for τ-BKP

The density uses the same four constant coefficients on every increasing ordered triple.
Its coboundary is `Δ₄L₁₂₃ - Δ₃L₁₂₄ + Δ₂L₁₃₄ - Δ₁L₂₃₄`, the orientation of
Lobb–Nijhoff–Quispel, arXiv:0906.5282, (2.11). This finite polynomial ansatz is distinct
from that source's octahedral KP logarithm/dilogarithm density (2.5), (2.9).
-/

@[expose] public section

namespace IntegrableSystems.Variational.Multiform.OppositePairThreeForm

variable {K : Type*} [Field K]

/-- The sixteen vertices, in order
`x, x₁, x₂, x₃, x₄, x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄, x₁₂₃, x₁₂₄, x₁₃₄, x₂₃₄, top`. -/
abbrev CubeField (K : Type*) := Fin 16 → K

/-- The four lower faces, ordered `123, 124, 134, 234`, each in cube weight order. -/
def lower (f : CubeField K) : Fin 4 → Fin 8 → K :=
  ![![f 0, f 1, f 2, f 3, f 5, f 6, f 8, f 11],
    ![f 0, f 1, f 2, f 4, f 5, f 7, f 9, f 12],
    ![f 0, f 1, f 3, f 4, f 6, f 7, f 10, f 13],
    ![f 0, f 2, f 3, f 4, f 8, f 9, f 10, f 14]]

/-- The corresponding four upper faces, translated in the missing direction. -/
def upper (f : CubeField K) : Fin 4 → Fin 8 → K :=
  ![![f 4, f 7, f 9, f 10, f 12, f 13, f 14, f 15],
    ![f 3, f 6, f 8, f 10, f 11, f 13, f 14, f 15],
    ![f 2, f 5, f 8, f 9, f 11, f 12, f 14, f 15],
    ![f 1, f 5, f 6, f 7, f 11, f 12, f 13, f 15]]

/-- A parameter-free homogeneous quadratic density supported at the four opposite pairs. -/
def density (c : Fin 4 → K) (q : Fin 8 → K) : K :=
  IntegrableSystems.CubeType.miwa (c 0) (c 1) (c 2) (c 3) q

/-- Actual oriented eight-face coboundary of the density. -/
def action (c : Fin 4 → K) (f : CubeField K) : K :=
  (density c (upper f 0) - density c (lower f 0)) -
    (density c (upper f 1) - density c (lower f 1)) +
    (density c (upper f 2) - density c (lower f 2)) -
    (density c (upper f 3) - density c (lower f 3))

/-- The exact oriented τ-BKP equation from the existing cube library. -/
def bkp (q : Fin 8 → K) : K := IntegrableSystems.CubeType.miwa 1 (-1) 1 (-1) q

/-- Every one of the eight three-faces satisfies τ-BKP. -/
def BKP (f : CubeField K) : Prop :=
  (∀ i, bkp (lower f i) = 0) ∧ ∀ i, bkp (upper f i) = 0

/-- The full-support chart: all sixteen potential values are nonzero. -/
def FullSupport (f : CubeField K) : Prop := ∀ i, f i ≠ 0

/-- Closure on all full-support τ-BKP four-cubes. -/
def Closed (c : Fin 4 → K) : Prop := ∀ f, FullSupport f → BKP f → action c f = 0

/-- An unrestricted variation of all independent vertex values. -/
def vary (f η : CubeField K) (t : K) : CubeField K := fun i ↦ f i + t * η i

/-- Polarization of the actual homogeneous quadratic action. -/
def firstVariation (c : Fin 4 → K) (f η : CubeField K) : K :=
  action c (fun i ↦ f i + η i) - action c f - action c η

/-- Corner stationarity requires every independent first variation to vanish at each solution. -/
def Stationary (c : Fin 4 → K) : Prop :=
  ∀ f, FullSupport f → BKP f → ∀ η, firstVariation c f η = 0

/-- Exact variation formula, certifying that polarization is the action's linear coefficient. -/
theorem action_variation (c : Fin 4 → K) (f η : CubeField K) (t : K) :
    action c (vary f η t) =
      action c f + t * firstVariation c f η + t ^ 2 * action c η := by
  dsimp [action, density, IntegrableSystems.CubeType.miwa, lower, upper, vary, firstVariation]
  ring

/-- Three explicit completed cubes; their initial values were found by the exact Singular pilot.
All subsequent uses are certified over the coefficient field by kernel-checked arithmetic. -/
def probe : Fin 3 → CubeField K :=
  ![![1, 1, 1, 4, 1, 1, 1, 2, 3, 3, 2, 6, 2, -5, -7, 5],
    ![1, 2, 4, 4, 1, 2, 1, 3, 1, 4, 4, 6, -2, -3, 1, 7],
    ![1, 1, 4, 1, 2, 1, 3, 2, 2, 3, 3, -9, -3, 7, 13, -2]]

/-- Every probe has full support and satisfies all eight τ-BKP equations. -/
theorem probe_valid [CharZero K] (i : Fin 3) :
    FullSupport (probe (K := K) i) ∧ BKP (probe (K := K) i) := by
  fin_cases i
  all_goals norm_num [FullSupport, BKP, probe, bkp, lower, upper,
    IntegrableSystems.CubeType.miwa, Fin.forall_fin_succ]

/-- The three independent linear necessary-condition rows, evaluated on actual solutions. -/
theorem action_probe (c : Fin 4 → K) :
    action c (probe 0) = -21 * c 0 - 9 * c 1 + 9 * c 2 - 3 * c 3 ∧
    action c (probe 1) = -11 * c 0 + 24 * c 1 + 3 * c 2 - 32 * c 3 ∧
    action c (probe 2) = 4 * c 0 + 3 * c 1 + 7 * c 2 + 8 * c 3 := by
  dsimp [action, density, IntegrableSystems.CubeType.miwa, probe, lower, upper]
  constructor <;> [ring; constructor <;> ring]

/-- Solving the three certified closure rows imposes exactly the equation-proportional pattern. -/
theorem coefficients_of_rows [CharZero K] (c : Fin 4 → K)
    (h₀ : -21 * c 0 - 9 * c 1 + 9 * c 2 - 3 * c 3 = 0)
    (h₁ : -11 * c 0 + 24 * c 1 + 3 * c 2 - 32 * c 3 = 0)
    (h₂ : 4 * c 0 + 3 * c 1 + 7 * c 2 + 8 * c 3 = 0) :
    c 0 + c 3 = 0 ∧ c 1 - c 3 = 0 ∧ c 2 + c 3 = 0 := by
  have ha : c 0 + c 3 = 0 := by
    linear_combination (-53 / 1767 : K) * h₀ + (-30 / 1767 : K) * h₁ +
      (81 / 1767 : K) * h₂
  have hb : c 1 - c 3 = 0 := by
    linear_combination (-89 / 5301 : K) * h₀ + (183 / 5301 : K) * h₁ +
      (36 / 5301 : K) * h₂
  refine ⟨ha, hb, ?_⟩
  linear_combination (1 / 9 : K) * h₀ + (7 / 3 : K) * ha + hb

/-- Closure forces the three relations found from the full-support solutions. -/
theorem coefficients_of_closed [CharZero K] (c : Fin 4 → K) (h : Closed c) :
    c 0 + c 3 = 0 ∧ c 1 - c 3 = 0 ∧ c 2 + c 3 = 0 :=
  coefficients_of_rows c
    ((action_probe c).1.symm.trans (h _ (probe_valid 0).1 (probe_valid 0).2))
    ((action_probe c).2.1.symm.trans (h _ (probe_valid 1).1 (probe_valid 1).2))
    ((action_probe c).2.2.symm.trans (h _ (probe_valid 2).1 (probe_valid 2).2))

/-- The allowed coefficient pattern is exactly a multiple of the face equation. -/
theorem density_of_coefficients (c : Fin 4 → K) (q : Fin 8 → K)
    (h : c 0 + c 3 = 0 ∧ c 1 - c 3 = 0 ∧ c 2 + c 3 = 0) :
    density c q = -c 3 * bkp q := by
  dsimp [density, bkp, IntegrableSystems.CubeType.miwa]
  linear_combination (q 0 * q 7) * h.1 + (q 1 * q 6) * h.2.1 + (q 2 * q 5) * h.2.2

/-- Sufficiency holds on every solution, including solutions outside the full-support chart. -/
theorem action_eq_zero_of_coefficients (c : Fin 4 → K) (f : CubeField K)
    (hc : c 0 + c 3 = 0 ∧ c 1 - c 3 = 0 ∧ c 2 + c 3 = 0) (hf : BKP f) :
    action c f = 0 := by
  simp only [action, density_of_coefficients c _ hc, hf.1, hf.2, mul_zero, sub_zero, add_zero]

/-- Complete closure classification in the four-parameter opposite-pair quadratic ansatz. -/
theorem closed_iff [CharZero K] (c : Fin 4 → K) :
    Closed c ↔ c 0 + c 3 = 0 ∧ c 1 - c 3 = 0 ∧ c 2 + c 3 = 0 :=
  ⟨coefficients_of_closed c, fun hc f _ hf ↦ action_eq_zero_of_coefficients c f hc hf⟩

/-- Euler's identity for the homogeneous quadratic action. -/
theorem firstVariation_self (c : Fin 4 → K) (f : CubeField K) :
    firstVariation c f f = 2 * action c f := by
  dsimp [firstVariation, action, density, IntegrableSystems.CubeType.miwa, lower, upper]
  ring

/-- The variation supported at the top vertex. -/
def topDirection : CubeField K := fun i ↦ if i = 15 then 1 else 0

/-- The actual top-corner variation has a particularly simple coefficient. -/
theorem firstVariation_top (c : Fin 4 → K) (f : CubeField K) :
    firstVariation c f topDirection = c 0 * (f 4 - f 3 + f 2 - f 1) := by
  norm_num [firstVariation, action, density, IntegrableSystems.CubeType.miwa, lower, upper,
    topDirection]
  ring

/-- Stationarity implies closure in this homogeneous quadratic class. -/
theorem closed_of_stationary [CharZero K] (c : Fin 4 → K) (h : Stationary c) : Closed c :=
  fun f hs hb ↦
    (mul_eq_zero.mp ((firstVariation_self c f).symm.trans (h f hs hb f))).resolve_left
      (by norm_num)

/-- The first coefficient of a stationary density vanishes on one full-support solution. -/
theorem first_coefficient_of_stationary [CharZero K] (c : Fin 4 → K) (h : Stationary c) :
    c 0 = 0 := by
  have ht := h (probe 0) (probe_valid 0).1 (probe_valid 0).2 topDirection
  norm_num [firstVariation_top, probe, mul_eq_zero] at ht
  exact ht

/-- There is no nonzero stationary density in the specified opposite-pair quadratic class. -/
theorem stationary_iff_zero [CharZero K] (c : Fin 4 → K) :
    Stationary c ↔ ∀ i, c i = 0 := by
  constructor
  · intro h
    obtain ⟨h₃, h₁, h₂⟩ := coefficients_of_closed c (closed_of_stationary c h)
    have h₀ := first_coefficient_of_stationary c h
    simp_all [Fin.forall_fin_succ]
  · intro h
    simp [Stationary, firstVariation, action, density, IntegrableSystems.CubeType.miwa, h]

/-- Over a normed field, the certified algebraic first variation is the actual derivative. -/
theorem hasDerivAt_action_vary {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (c : Fin 4 → 𝕜) (f η : CubeField 𝕜) :
    HasDerivAt (fun t ↦ action c (vary f η t)) (firstVariation c f η) 0 := by
  have h := HasDerivAt.add
    (HasDerivAt.add (hasDerivAt_const (0 : 𝕜) (action c f))
      (HasDerivAt.mul_const (hasDerivAt_id (0 : 𝕜)) (firstVariation c f η)))
    (HasDerivAt.mul_const (hasDerivAt_pow 2 (0 : 𝕜)) (action c η))
  simpa [action_variation] using! h

end IntegrableSystems.Variational.Multiform.OppositePairThreeForm
