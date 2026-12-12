module

public import IntegrableSystems.Simplex.TrackT.SlavedCatalogue

/-!
# Solution theory along iterates for slaved and non-slaved 4-simplex maps

A *solution* here is an orbit `S^[n] q` of one map. This is the single-map dynamics only. It is not a field on a 4-simplex lattice,
and the theorems below describe the scalar sector of each orbit, not the full orbit.

* General theorem: over a given orbit of the base, a skew-product fibre has exactly one orbit from each initial value, and a
  multiplicative fibre is the initial value times a product along the base.
* Strongly slaved maps (11), (16), (19), weakly slaved maps (10), (15), (23), (24), and the non-slaved selected B and C, and A: each has an
  explicit scalar subsystem of period two (or one), with the fibre coordinate given in closed form.

The closed forms hold on an explicit nonvanishing chart for the scalars alone. They need no regularity of the other coordinates.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.SlavedSolutions

open Slaving C2EmbeddingObstructions C2HirotaLocal C2SergeevLocal SlavedCatalogue LocalTetrahedron3x3.Selected

section General

variable {B F : Type*}

/-- **Skew-product solution theory.** Over any orbit of the base, each initial fibre value has exactly one fibre orbit.
Project-local: thm:skew_unique. -/
theorem existsUnique_fibre (A : B → F → F) (b : ℕ → B) (f₀ : F) :
    ∃! f : ℕ → F, f 0 = f₀ ∧ ∀ n, f (n + 1) = A (b n) (f n) := by
  refine ⟨fun n => Nat.rec f₀ (fun k v => A (b k) v) n, ⟨rfl, fun _ => rfl⟩, ?_⟩
  rintro g ⟨h₀, hs⟩
  funext n
  induction n with
  | zero => exact h₀
  | succ n ih => simp only; rw [hs, ih]

/-- A multiplicative fibre is the initial value times the product of the multipliers along the base. Project-local: thm:skew_unique. -/
theorem fibre_mul {K : Type*} [CommMonoid K] (c : ℕ → K) (f : ℕ → K) (hs : ∀ n, f (n + 1) = c n * f n) (n : ℕ) :
    f n = (∏ k ∈ Finset.range n, c k) * f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [hs, ih, Finset.prod_range_succ, mul_assoc, mul_left_comm, ← mul_assoc]

/-- If a statistic returns after two steps on a good set, it returns at every even time. Project-local: thm:skew_unique. -/
theorem iterate_two {X Y : Type*} (S : X → X) (σ : X → Y) (G : Y → Prop) (h : ∀ q, G (σ q) → σ (S (S q)) = σ q) (n : ℕ)
    (q : X) (hg : G (σ q)) : σ (S^[2 * n] q) = σ q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Function.iterate_succ_apply', Function.iterate_succ_apply', h _ (ih ▸ hg), ih]

/-- If a fibre coordinate is multiplied by a fixed `m` every two steps, it is multiplied by `m ^ n` at time `2 n`. -/
theorem iterate_two_mul {X Y K : Type*} [Monoid K] (S : X → X) (σ : X → Y) (G : Y → Prop) (f : X → K) (m : K) (q₀ : X)
    (h₁ : ∀ q, G (σ q) → σ (S (S q)) = σ q) (h₂ : ∀ q, σ q = σ q₀ → f (S (S q)) = m * f q) (hg : G (σ q₀)) (n : ℕ) :
    f (S^[2 * n] q₀) = m ^ n * f q₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hσ := iterate_two S σ G h₁ n q₀ hg
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Function.iterate_succ_apply', Function.iterate_succ_apply', h₂ _ hσ, ih,
      pow_succ', mul_assoc]

end General

variable {K : Type*} [Field K]

/-- The second coordinates of the four factors. -/
def sec (q : Quadruple (Pair K)) : K × K × K × K := (q.1.2, q.2.1.2, q.2.2.1.2, q.2.2.2.2)

/-- **Map (11)**: the second coordinates return every two steps. Project-local: thm:slaved_orbits. -/
theorem sergeev11_sec (k : K) (q : Quadruple (Pair K)) (hy : q.2.1.2 ≠ 0) (hz : q.2.2.1.2 ≠ 0) (n : ℕ) :
    sec ((sergeev11 k)^[2 * n] q) = sec q :=
  iterate_two (sergeev11 k) sec (fun s => s.2.1 ≠ 0 ∧ s.2.2.1 ≠ 0) (by
    rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩, ⟨t₁, t₂⟩⟩ ⟨h₁, h₂⟩
    simp only [sec] at h₁ h₂
    simp only [sec, sergeev11]
    field_simp) n q ⟨hy, hz⟩

/-- **Map (11)**: closed form for the slaved coordinate `t₁`. Project-local: thm:slaved_orbits. -/
theorem sergeev11_t₁ (k : K) (q : Quadruple (Pair K)) (hx : q.1.2 ≠ 0) (hy : q.2.1.2 ≠ 0) (hz : q.2.2.1.2 ≠ 0) (n : ℕ) :
    ((sergeev11 k)^[2 * n] q).2.2.2.1 = (q.2.1.2 * q.2.2.1.2 / q.1.2 ^ 2) ^ n * q.2.2.2.1 :=
  iterate_two_mul (sergeev11 k) sec (fun s => s.2.1 ≠ 0 ∧ s.2.2.1 ≠ 0) (fun o => o.2.2.2.1) _ q (by
    rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩, ⟨t₁, t₂⟩⟩ ⟨h₁, h₂⟩
    simp only [sec] at h₁ h₂
    simp only [sec, sergeev11]
    field_simp) (by
    rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩, ⟨t₁, t₂⟩⟩ h
    simp only [sec, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, -⟩ := h
    simp only [sergeev11]
    by_cases h₀ : q.1.2 = 0
    · exact absurd h₀ hx
    · field_simp) ⟨hy, hz⟩ n

/-- **Map (16)**: all four second coordinates and `t₁` return every two steps. Project-local: thm:slaved_orbits. -/
theorem hirota16_period (q : Quadruple (Pair K)) (hx : q.1.2 ≠ 0) (hy : q.2.1.2 ≠ 0) (n : ℕ) :
    (sec (hirota16^[2 * n] q), (hirota16^[2 * n] q).2.2.2.1) = (sec q, q.2.2.2.1) :=
  iterate_two hirota16 (fun o => (sec o, o.2.2.2.1)) (fun s => s.1.1 ≠ 0 ∧ s.1.2.1 ≠ 0) (by
    rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩, ⟨t₁, t₂⟩⟩ ⟨h₁, h₂⟩
    simp only [sec] at h₁ h₂
    simp only [sec, hirota16]
    field_simp) n q ⟨hx, hy⟩

/-- **Map (19)**: after one step, the second coordinates and `t₁` return every two steps. Project-local: thm:slaved_orbits. -/
theorem hirota19_period (q : Quadruple (Pair K)) (hx : q.1.2 ≠ 0) (hy : q.2.1.2 ≠ 0) (hz : q.2.2.1.2 ≠ 0) (n : ℕ) :
    (sec (hirota19^[2 * n] (hirota19 q)), (hirota19^[2 * n] (hirota19 q)).2.2.2.1) = (sec (hirota19 q), (hirota19 q).2.2.2.1) :=
  iterate_two hirota19 (fun o => (sec o, o.2.2.2.1)) (fun s => s.1.1 ≠ 0 ∧ s.1.2.1 ≠ 0 ∧ s.1.2.2.1 = 1) (by
    rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩, ⟨t₁, t₂⟩⟩ ⟨h₁, h₂, h₃⟩
    simp only [sec] at h₁ h₂ h₃
    subst h₃
    simp only [sec, hirota19]
    field_simp) n (hirota19 q) (by
    simp only [sec, hirota19]
    exact ⟨hy, mul_ne_zero hx hz, trivial⟩)

/-- **Map (10)**: the second coordinates return every two steps. Project-local: thm:slaved_orbits. -/
theorem sergeev10_sec (k : K) (q : Quadruple (Pair K)) (hz : q.2.2.1.2 ≠ 0) (ht : q.2.2.2.2 ≠ 0) (n : ℕ) :
    sec ((sergeev10 k)^[2 * n] q) = sec q :=
  iterate_two (sergeev10 k) sec (fun s => s.2.2.1 ≠ 0 ∧ s.2.2.2 ≠ 0) (by
    rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩, ⟨t₁, t₂⟩⟩ ⟨h₁, h₂⟩
    simp only [sec] at h₁ h₂
    simp only [sec, sergeev10]
    field_simp) n q ⟨hz, ht⟩

/-- **Map (15)**: the second coordinates and `t₁` return every two steps. Project-local: thm:slaved_orbits. -/
theorem hirota15_period (q : Quadruple (Pair K)) (hx : q.1.2 ≠ 0) (hy : q.2.1.2 ≠ 0) (hz : q.2.2.1.2 ≠ 0) (ht : q.2.2.2.2 ≠ 0)
    (n : ℕ) : (sec (hirota15^[2 * n] q), (hirota15^[2 * n] q).2.2.2.1) = (sec q, q.2.2.2.1) :=
  iterate_two hirota15 (fun o => (sec o, o.2.2.2.1)) (fun s => s.1.1 ≠ 0 ∧ s.1.2.1 ≠ 0 ∧ s.1.2.2.1 ≠ 0 ∧ s.1.2.2.2 ≠ 0) (by
    rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩, ⟨t₁, t₂⟩⟩ ⟨h₁, h₂, h₃, h₄⟩
    simp only [sec] at h₁ h₂ h₃ h₄
    simp only [sec, hirota15]
    field_simp) n q ⟨hx, hy, hz, ht⟩

/-- The first coordinates of the four factors and `t₂`. -/
def firsts (q : Quadruple (Pair K)) : K × K × K × K × K := (q.1.1, q.2.1.1, q.2.2.1.1, q.2.2.2.1, q.2.2.2.2)

/-- **Map (23)**: the first coordinates and `t₂` return every two steps. Project-local: thm:slaved_orbits. -/
theorem electric23_period (q : Quadruple (Pair K)) (hz : q.2.2.1.1 ≠ 0) (ht : q.2.2.2.1 ≠ 0) (n : ℕ) :
    firsts (electric23^[2 * n] q) = firsts q :=
  iterate_two electric23 firsts (fun s => s.2.2.1 ≠ 0 ∧ s.2.2.2.1 ≠ 0) (by
    rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩, ⟨t₁, t₂⟩⟩ ⟨h₁, h₂⟩
    simp only [firsts] at h₁ h₂
    simp only [firsts, electric23]
    field_simp) n q ⟨hz, ht⟩

/-- **Map (24)**: after one step, the first coordinates and `t₂` return every two steps. Project-local: thm:slaved_orbits. -/
theorem electric24_period (q : Quadruple (Pair K)) (hz : q.2.2.1.1 ≠ 0) (ht : q.2.2.2.1 ≠ 0) (n : ℕ) :
    firsts (electric24^[2 * n] (electric24 q)) = firsts (electric24 q) :=
  iterate_two electric24 firsts (fun s => s.2.1 = 1 ∧ s.2.2.1 ≠ 0 ∧ s.2.2.2.1 ≠ 0) (by
    rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩, ⟨t₁, t₂⟩⟩ ⟨h₁, h₂, h₃⟩
    simp only [firsts] at h₁ h₂ h₃
    subst h₁
    simp only [firsts, electric24]
    field_simp) n (electric24 q) (by
    simp only [firsts, electric24]
    exact ⟨trivial, ht, hz⟩)

/-- The two scalar blocks of the selected A and B maps are constant along iterates. -/
theorem selected_scalars (S : Quadruple (Fin 5 → K) → Quadruple (Fin 5 → K))
    (hS : ∀ q, (S q).1 4 = q.1 4 ∧ (S q).2.1 4 = q.2.1 4) (q : Quadruple (Fin 5 → K)) (n : ℕ) :
    (S^[n] q).1 4 = q.1 4 ∧ (S^[n] q).2.1 4 = q.2.1 4 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(hS _).1.trans ih.1, (hS _).2.trans ih.2⟩

/-- **Selected A, strongly slaved**: the fourth factor in closed form at every time. Project-local: thm:selected_orbits. -/
theorem selectedA_fourth_iterate (q : Quadruple (Fin 5 → K)) (n : ℕ) :
    (selectedA^[n] q).2.2.2 = ![q.2.2.2 0, q.2.2.2 1 * (q.2.1 4 / q.1 4) ^ n, q.2.2.2 2 * (q.1 4 / q.2.1 4) ^ n, q.2.2.2 3,
      q.2.2.2 4] := by
  have hS := selected_scalars selectedA (fun _ => ⟨rfl, rfl⟩) q
  induction n with
  | zero =>
    ext l
    fin_cases l <;> simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    show aFourth _ _ _ = _
    obtain ⟨hx, hy⟩ := hS n
    ext l
    fin_cases l <;> simp [aFourth, ih, hx, hy, pow_succ, mul_assoc, mul_div_assoc]

/-- **Selected B, not slaved**: `(z₅, t₅)` returns every two steps. Project-local: thm:selected_orbits. -/
theorem selectedB_scalar_period (q : Quadruple (Fin 5 → K)) (hy : q.2.1 4 ≠ 0) (n : ℕ) :
    ((selectedB^[2 * n] q).2.1 4, (selectedB^[2 * n] q).2.2.1 4, (selectedB^[2 * n] q).2.2.2 4) =
      (q.2.1 4, q.2.2.1 4, q.2.2.2 4) :=
  iterate_two selectedB (fun o => (o.2.1 4, o.2.2.1 4, o.2.2.2 4)) (fun s => s.1 ≠ 0) (by
    rintro ⟨x, y, z, t⟩ h
    simp only at h
    simp only [selectedB, abV, abW, bFourth, Matrix.cons_val]
    field_simp) n q hy

/-- **Selected C, not slaved**: the coordinates with index 2 return every two steps. Project-local: thm:selected_orbits. -/
theorem selectedC_scalar_period (q : Quadruple (Fin 4 → K)) (hx : q.1 2 ≠ 0) (hy : q.2.1 2 ≠ 0) (n : ℕ) :
    ((selectedC^[2 * n] q).1 2, (selectedC^[2 * n] q).2.1 2, (selectedC^[2 * n] q).2.2.1 2, (selectedC^[2 * n] q).2.2.2 2) =
      (q.1 2, q.2.1 2, q.2.2.1 2, q.2.2.2 2) :=
  iterate_two selectedC (fun o => (o.1 2, o.2.1 2, o.2.2.1 2, o.2.2.2 2)) (fun s => s.1 ≠ 0 ∧ s.2.1 ≠ 0) (by
    rintro ⟨x, y, z, t⟩ ⟨h₁, h₂⟩
    simp only at h₁ h₂
    simp only [selectedC, cU, cV, cW, cR, Matrix.cons_val]
    field_simp) n q ⟨hx, hy⟩

end IntegrableSystems.Simplex.TrackT.SlavedSolutions
