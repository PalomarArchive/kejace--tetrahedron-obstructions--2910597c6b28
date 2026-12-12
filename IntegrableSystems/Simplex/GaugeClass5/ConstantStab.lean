module

public import IntegrableSystems.Simplex.GaugeClass5.Transport

/-!
# Constant stabilizers: the admissibility conditions of the S-RIGID case (b)

`IsStab A l₁ l₂ r₁ r₂`: every block of the family can be moved inside the family by
`M ↦ diag(l₁, l₂) · M · diag(r₁, r₂)` (a constant element of the left-right torus stabilizing
`A(X)`). Case (b) of the conditional reduction of S-RIGID (`scripts/cas/gauge_class4/fb_sigma.py`)
assumes that every relation of the family lies in a fixed set `Σ` of such elements. This file
proves, over every field and for every family, the conditions that the transports and the
uniqueness of outputs and inputs impose on `Σ`:

* `isStab_one`, `IsStab.mul`: the stabilizers form a monoid.
* `injL_of_isStab`, `injR_of_isStab` (`Inj_L`, `Inj_R`): one input with a unique output
  (invertible first two output blocks) excludes every nontrivial forward triple of stabilizers;
  one output with a unique input excludes every nontrivial reverse triple.
* `right_left_stab_trivial`, `right_left_stab_trivial'`, `scalar_stab_trivial`: the special
  cases `diag(1, s)` on the right together with `diag(1, 1/s)` on the left, `diag(r, 1)` on the
  right together with `diag(1/r, 1)` on the left, and the scalars `t`, `1/t` together with
  `diag(1/t, 1) · M · diag(1, t)`, are excluded by unique outputs (inputs) at one point.
* `cI_of_rel`, `cII_of_rel`, `cIII_of_rel`, `cIV_of_rel`: if every relation lies in `Σ`, a right
  stabilizer at the first input (left at the last input, right at the last output, left at the
  first output) of a local solution whose moved input (output) is solvable produces three
  elements of `Σ` of the shapes of `C_I`–`C_IV`.

These are the kernel versions of the group conditions used to list the admissible finite groups
(none with both one-sided parts nontrivial for `n = 2, 4`; for `n = 3` only
`⟨ω I, conjugation by diag(1, ω)⟩`; nine for `n = 5`). They do not exclude those groups.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass5

open Matrix GroupTetrahedronMaps TrackT.LaxEmbeddingBridge GaugeClass GaugeClass4

variable {K X : Type*} [Field K] (A : X → Matrix (Fin 2) (Fin 2) K)

/-- `diag(l₁, l₂) · A(X) · diag(r₁, r₂) ⊆ A(X)`. -/
def IsStab (l₁ l₂ r₁ r₂ : K) : Prop := ∀ x, ∃ y, A y = dg l₁ l₂ * A x * dg r₁ r₂

/-- `Σ` contains every relation of the family. -/
def RelIn (S : K → K → K → K → Prop) : Prop :=
  ∀ x y (l₁ l₂ r₁ r₂ : K), A y = dg l₁ l₂ * A x * dg r₁ r₂ → S l₁ l₂ r₁ r₂

theorem isStab_one : IsStab A 1 1 1 1 := fun x ↦ ⟨x, by simp [dg_one_one]⟩

theorem IsStab.mul {l₁ l₂ r₁ r₂ l₁' l₂' r₁' r₂' : K} (h : IsStab A l₁ l₂ r₁ r₂)
    (h' : IsStab A l₁' l₂' r₁' r₂') : IsStab A (l₁' * l₁) (l₂' * l₂) (r₁ * r₁') (r₂ * r₂') := by
  intro x
  obtain ⟨y, hy⟩ := h x
  obtain ⟨z, hz⟩ := h' y
  refine ⟨z, ?_⟩
  rw [hz, hy, ← dg_mul_dg, ← dg_mul_dg]
  simp only [Matrix.mul_assoc]

variable {A}

/-- **`Inj_L` for stabilizers.** -/
theorem injL_of_isStab {q : Triple X} {u v w : X}
    (huniq : ∀ q', LocalEquation A q q' ↔ q' = (u, v, w)) (hu : (A u).det ≠ 0)
    (hv : (A v).det ≠ 0) {e₁ e₂ f : Kˣ} (h₁ : IsStab A 1 1 e₁ e₂)
    (h₂ : IsStab A ((e₁⁻¹ : Kˣ) : K) 1 1 f) (h₃ : IsStab A ((e₂⁻¹ : Kˣ) : K) ((f⁻¹ : Kˣ) : K) 1 1) :
    e₁ = 1 ∧ e₂ = 1 ∧ f = 1 := by
  obtain ⟨u₁, hu₁⟩ := h₁ u
  obtain ⟨v₁, hv₁⟩ := h₂ v
  obtain ⟨w₁, hw₁⟩ := h₃ w
  exact fwd_trivial_of_unique A huniq hu hv (u₁ := u₁) (v₁ := v₁) (w₁ := w₁)
    (by simpa [dg_one_one] using hu₁) hv₁ (by simpa [dg_one_one] using hw₁)

/-- **`Inj_R` for stabilizers.** -/
theorem injR_of_isStab {q' : Triple X} {x y z : X}
    (huniq : ∀ q, LocalEquation A q q' ↔ q = (x, y, z)) (hy : (A y).det ≠ 0)
    (hz : (A z).det ≠ 0) {f g k : Kˣ} (h₁ : IsStab A 1 1 f g)
    (h₂ : IsStab A 1 ((g⁻¹ : Kˣ) : K) k 1) (h₃ : IsStab A ((k⁻¹ : Kˣ) : K) ((f⁻¹ : Kˣ) : K) 1 1) :
    f = 1 ∧ g = 1 ∧ k = 1 := by
  obtain ⟨z₁, hz₁⟩ := h₁ z
  obtain ⟨y₁, hy₁⟩ := h₂ y
  obtain ⟨x₁, hx₁⟩ := h₃ x
  exact rev_trivial_of_unique A huniq hy hz (x₁ := x₁) (y₁ := y₁) (z₁ := z₁)
    (by simpa [dg_one_one] using hz₁) hy₁ (by simpa [dg_one_one] using hx₁)

/-- A right stabilizer `diag(1, s)` and a left stabilizer `diag(1, 1/s)` together are excluded by
one input with a unique output. -/
theorem right_left_stab_trivial {q : Triple X} {u v w : X}
    (huniq : ∀ q', LocalEquation A q q' ↔ q' = (u, v, w)) (hu : (A u).det ≠ 0)
    (hv : (A v).det ≠ 0) {s : Kˣ} (hR : IsStab A 1 1 1 s)
    (hL : IsStab A 1 ((s⁻¹ : Kˣ) : K) 1 1) : s = 1 := by
  have := injL_of_isStab huniq hu hv (e₁ := 1) (e₂ := 1) (f := s)
    (by simpa using isStab_one A) (by simpa using hR) (by simpa using hL)
  exact this.2.2

/-- A right stabilizer `diag(r, 1)` and a left stabilizer `diag(1/r, 1)` together are excluded by
one output with a unique input. -/
theorem right_left_stab_trivial' {q' : Triple X} {x y z : X}
    (huniq : ∀ q, LocalEquation A q q' ↔ q = (x, y, z)) (hy : (A y).det ≠ 0)
    (hz : (A z).det ≠ 0) {r : Kˣ} (hR : IsStab A 1 1 r 1)
    (hL : IsStab A ((r⁻¹ : Kˣ) : K) 1 1 1) : r = 1 := by
  have := injR_of_isStab huniq hy hz (f := 1) (g := 1) (k := r)
    (by simpa using isStab_one A) (by simpa using hR) (by simpa using hL)
  exact this.2.2

/-- A scalar stabilizer `t` together with `M ↦ diag(1/t, 1) · M · diag(1, t)` is excluded by one
input with a unique output. -/
theorem scalar_stab_trivial {q : Triple X} {u v w : X}
    (huniq : ∀ q', LocalEquation A q q' ↔ q' = (u, v, w)) (hu : (A u).det ≠ 0)
    (hv : (A v).det ≠ 0) {t : Kˣ} (hS : IsStab A 1 1 t t)
    (hS' : IsStab A ((t⁻¹ : Kˣ) : K) ((t⁻¹ : Kˣ) : K) 1 1)
    (hC : IsStab A ((t⁻¹ : Kˣ) : K) 1 1 t) : t = 1 :=
  (injL_of_isStab huniq hu hv hS hC hS').1

/-! ### Transport conditions on a relation set `Σ` -/

section Transport

variable {S : K → K → K → K → Prop} (hrel : RelIn A S)
include hrel

/-- **`C_I`.** -/
theorem cI_of_rel {x y z x₁ u v w u₁ v₁ w₁ : X}
    (hq : LocalEquation A (x, y, z) (u, v, w)) (hq₁ : LocalEquation A (x₁, y, z) (u₁, v₁, w₁))
    {α β : K} (hx : A x₁ = A x * dg α β) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hu : (A u).det ≠ 0) (hw : (A w).det ≠ 0) (hu₁ : (A u₁).det ≠ 0) (hw₁ : (A w₁).det ≠ 0)
    (hv : A v 0 0 ≠ 0 ∧ A v 1 1 ≠ 0) :
    ∃ e₁ e₂ f : Kˣ, S 1 1 e₁ e₂ ∧ S ((e₁⁻¹ : Kˣ) : K) 1 α f ∧
      S ((e₂⁻¹ : Kˣ) : K) ((f⁻¹ : Kˣ) : K) β 1 := by
  obtain ⟨e₁, e₂, f, h1, h2, h3⟩ :=
    rightInput_transport A hq hq₁ hx hα hβ hu hw hu₁ hw₁ hv
  exact ⟨e₁, e₂, f, hrel u u₁ _ _ _ _ (by simpa [dg_one_one] using h1), hrel v v₁ _ _ _ _ h2,
    hrel w w₁ _ _ _ _ h3⟩

/-- **`C_II`.** -/
theorem cII_of_rel {x y z z₁ u v w u₁ v₁ w₁ : X}
    (hq : LocalEquation A (x, y, z) (u, v, w)) (hq₁ : LocalEquation A (x, y, z₁) (u₁, v₁, w₁))
    {γ δ : K} (hz : A z₁ = dg γ δ * A z) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (hu : (A u).det ≠ 0) (hw : (A w).det ≠ 0) (hu₁ : (A u₁).det ≠ 0) (hw₁ : (A w₁).det ≠ 0)
    (hv : A v 0 0 ≠ 0 ∧ A v 1 1 ≠ 0) :
    ∃ e₁ e₂ f : Kˣ, S 1 γ e₁ e₂ ∧ S ((e₁⁻¹ : Kˣ) : K) δ 1 f ∧
      S ((e₂⁻¹ : Kˣ) : K) ((f⁻¹ : Kˣ) : K) 1 1 := by
  obtain ⟨e₁, e₂, f, h1, h2, h3⟩ :=
    leftInput_transport A hq hq₁ hz hγ hδ hu hw hu₁ hw₁ hv
  exact ⟨e₁, e₂, f, hrel u u₁ _ _ _ _ h1, hrel v v₁ _ _ _ _ h2,
    hrel w w₁ _ _ _ _ (by simpa [dg_one_one] using h3)⟩

/-- **`C_III`.** -/
theorem cIII_of_rel {x y z x₁ y₁ z₁ u v w w₁ : X}
    (hq : LocalEquation A (x, y, z) (u, v, w)) (hq₁ : LocalEquation A (x₁, y₁, z₁) (u, v, w₁))
    {α β : K} (hw : A w₁ = A w * dg α β) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hx : (A x).det ≠ 0) (hz : (A z).det ≠ 0) (hx₁ : (A x₁).det ≠ 0) (hz₁ : (A z₁).det ≠ 0)
    (hy : A y 0 0 ≠ 0 ∧ A y 1 1 ≠ 0) :
    ∃ f g k : Kˣ, S ((k⁻¹ : Kˣ) : K) ((f⁻¹ : Kˣ) : K) 1 α ∧ S 1 ((g⁻¹ : Kˣ) : K) k β ∧
      S 1 1 f g := by
  obtain ⟨f, g, k, h1, h2, h3⟩ :=
    rightOutput_transport A hq hq₁ hw hα hβ hx hz hx₁ hz₁ hy
  exact ⟨f, g, k, hrel x x₁ _ _ _ _ h1, hrel y y₁ _ _ _ _ h2,
    hrel z z₁ _ _ _ _ (by simpa [dg_one_one] using h3)⟩

/-- **`C_IV`.** -/
theorem cIV_of_rel {x y z x₁ y₁ z₁ u u₁ v w : X}
    (hq : LocalEquation A (x, y, z) (u, v, w)) (hq₁ : LocalEquation A (x₁, y₁, z₁) (u₁, v, w))
    {γ δ : K} (hu : A u₁ = dg γ δ * A u) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (hx : (A x).det ≠ 0) (hz : (A z).det ≠ 0) (hx₁ : (A x₁).det ≠ 0) (hz₁ : (A z₁).det ≠ 0)
    (hy : A y 0 0 ≠ 0 ∧ A y 1 1 ≠ 0) :
    ∃ f g k : Kˣ, S ((k⁻¹ : Kˣ) : K) ((f⁻¹ : Kˣ) : K) 1 1 ∧ S γ ((g⁻¹ : Kˣ) : K) k 1 ∧
      S δ 1 f g := by
  obtain ⟨f, g, k, h1, h2, h3⟩ :=
    leftOutput_transport A hq hq₁ hu hγ hδ hx hz hx₁ hz₁ hy
  exact ⟨f, g, k, hrel x x₁ _ _ _ _ (by simpa [dg_one_one] using h1), hrel y y₁ _ _ _ _ h2,
    hrel z z₁ _ _ _ _ h3⟩

end Transport

end IntegrableSystems.Simplex.GaugeClass5
