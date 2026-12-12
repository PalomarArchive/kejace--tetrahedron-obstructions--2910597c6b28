module

public import IntegrableSystems.Simplex.GenericDomainMatrixEquation

/-!
# Two-step rigidity on cofinite local domains

The full-chart rigidity argument survives finite exceptional sets. The resulting
matrix equality holds cofinitely, retaining arbitrary entries and singular branches.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.CoordinatewiseMatrixCofinite

open Filter TrackT.LocalTetrahedron3x3 GenericOtherShapes

variable {X E : Type*} [Field E]

/-- A function vanishing cofinitely also repeats after two injective updates cofinitely. -/
theorem twice_of_eventually_zero (f : X ≃ X) (a : X → E)
    (h : ∀ᶠ x in cofinite, a x = 0) : ∀ᶠ x in cofinite, a (f (f x)) = a x := by
  filter_upwards [h, f.injective.tendsto_cofinite (f.injective.tendsto_cofinite h)]
    with x hx hfx using hfx.trans hx.symm

/-- Pair-product preservation on a cofinite Cartesian square forces two-step repetition. -/
theorem twice_of_pair_product (f : X ≃ X) (a : X → E) (s : Set X)
    (hs : s ∈ (cofinite : Filter X))
    (h : ∀ x ∈ s, ∀ y ∈ s, a (f x) * a (f y) = a x * a y) :
    ∀ᶠ x in cofinite, a (f (f x)) = a x := by
  by_cases hz : ∀ᶠ x in cofinite, a x = 0
  · exact twice_of_eventually_zero f a hz
  · obtain ⟨q, hq, hqs⟩ := ((Filter.not_eventually.mp hz).and_eventually hs).exists
    have hq' : a (f q) ≠ 0 := fun hzero ↦ hq (mul_self_eq_zero.mp (by
      simpa only [hzero, zero_mul] using (h q hqs q hqs).symm))
    filter_upwards [hs, f.injective.tendsto_cofinite hs] with x hx hfx
    exact mul_right_cancel₀ (mul_ne_zero hq' hq') (by
      linear_combination a (f q) * h (f x) hfx q hqs +
        a q * h x hx q hqs - a x * h q hqs q hqs)

/-- The local relation restricted to a Cartesian domain of labels. -/
def ObeysOn (s : Set X) (f : X → X) (L : X → Matrix (Fin 3) (Fin 3) E) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, ∀ t ∈ s,
    LocalEquation L x y z t (f x) (f y) (f z) (f t)

/-- The actual nine matrix entries remain available at every permitted input. -/
theorem nine {s : Set X} {f : X → X} {L : X → Matrix (Fin 3) (Fin 3) E}
    (h : ObeysOn s f L) {x y z t : X} (hx : x ∈ s) (hy : y ∈ s)
    (hz : z ∈ s) (ht : t ∈ s) :
    NineEntries (L x) (L y) (L z) (L t) (L (f x)) (L (f y)) (L (f z)) (L (f t)) :=
  nineEntries_of_eq (h x hx y hy z hz t ht)

/-- Every diagonal entry repeats cofinitely after two updates. -/
theorem diagonal_twice (f : X ≃ X) (L : X → Matrix (Fin 3) (Fin 3) E)
    (s : Set X) (hs : s ∈ (cofinite : Filter X)) (h : ObeysOn s f L) (i : Fin 3) :
    ∀ᶠ x in cofinite, L (f (f x)) i i = L x i i := by
  apply twice_of_pair_product f (fun x ↦ L x i i) s hs
  intro x hx y hy
  fin_cases i
  · simpa [mul_comm] using (nine h hx hy hx hx).e11
  · simpa [mul_comm] using (nine h hx hx hy hx).e44
  · simpa [mul_comm] using (nine h hx hx hx hy).e66

/-- The lower adjacent entry also repeats cofinitely. -/
theorem entry10_twice (f : X ≃ X) (L : X → Matrix (Fin 3) (Fin 3) E)
    (s : Set X) (hs : s ∈ (cofinite : Filter X)) (h : ObeysOn s f L) :
    ∀ᶠ x in cofinite, L (f (f x)) 1 0 = L x 1 0 := by
  by_cases hz : ∀ᶠ x in cofinite, L x 1 0 = 0
  · exact twice_of_eventually_zero f _ hz
  · obtain ⟨z, hz, hzs⟩ := ((Filter.not_eventually.mp hz).and_eventually hs).exists
    filter_upwards [hs, f.injective.tendsto_cofinite (f.injective.tendsto_cofinite hs),
      diagonal_twice f L s hs h 0] with x hx hffx hd
    exact mul_left_cancel₀ hz (by
      linear_combination (nine h hx hx hzs hx).e41 -
        (nine h hffx hx hzs hx).e41 - L z 1 1 * L x 1 0 * hd)

/-- The upper adjacent entry uses a nonzero witness with an admissible preimage. -/
theorem entry01_twice (f : X ≃ X) (L : X → Matrix (Fin 3) (Fin 3) E)
    (s : Set X) (hs : s ∈ (cofinite : Filter X)) (h : ObeysOn s f L) :
    ∀ᶠ x in cofinite, L (f (f x)) 0 1 = L x 0 1 := by
  by_cases hz : ∀ᶠ x in cofinite, L x 0 1 = 0
  · exact twice_of_eventually_zero f _ hz
  · obtain ⟨z, hz, hzs⟩ := ((Filter.not_eventually.mp hz).and_eventually
      (f.symm.injective.tendsto_cofinite hs)).exists
    filter_upwards [hs, f.injective.tendsto_cofinite hs,
      f.symm.injective.tendsto_cofinite hs, diagonal_twice f L s hs h 0]
      with x hx hfx hpx hd
    have h1 := (nine h hfx hx hzs hx).e14
    have h2 := (nine h hpx hx hzs hx).e14
    simp only [Equiv.apply_symm_apply] at h1 h2
    exact mul_right_cancel₀ hz (by
      linear_combination h1 - h2 - L (f x) 0 1 * L z 1 1 * hd)

/-- The second lower adjacent entry repeats cofinitely. -/
theorem entry21_twice (f : X ≃ X) (L : X → Matrix (Fin 3) (Fin 3) E)
    (s : Set X) (hs : s ∈ (cofinite : Filter X)) (h : ObeysOn s f L) :
    ∀ᶠ x in cofinite, L (f (f x)) 2 1 = L x 2 1 := by
  by_cases hz : ∀ᶠ x in cofinite, L x 2 1 = 0
  · exact twice_of_eventually_zero f _ hz
  · obtain ⟨z, hz, hzs⟩ := ((Filter.not_eventually.mp hz).and_eventually hs).exists
    filter_upwards [hs, f.injective.tendsto_cofinite (f.injective.tendsto_cofinite hs),
      diagonal_twice f L s hs h 2] with x hx hffx hd
    exact mul_right_cancel₀ hz (by
      linear_combination (nine h hx hzs hx hx).e64 -
        (nine h hx hzs hx hffx).e64 - L x 2 1 * L z 1 1 * hd)

/-- The second upper adjacent entry repeats cofinitely. -/
theorem entry12_twice (f : X ≃ X) (L : X → Matrix (Fin 3) (Fin 3) E)
    (s : Set X) (hs : s ∈ (cofinite : Filter X)) (h : ObeysOn s f L) :
    ∀ᶠ x in cofinite, L (f (f x)) 1 2 = L x 1 2 := by
  by_cases hz : ∀ᶠ x in cofinite, L x 1 2 = 0
  · exact twice_of_eventually_zero f _ hz
  · obtain ⟨z, hz, hzs⟩ := ((Filter.not_eventually.mp hz).and_eventually
      (f.symm.injective.tendsto_cofinite hs)).exists
    filter_upwards [hs, f.injective.tendsto_cofinite hs,
      f.symm.injective.tendsto_cofinite hs, diagonal_twice f L s hs h 1]
      with x hx hfx hpx hd
    have h1 := (nine h hx hfx hx hzs).e46
    have h2 := (nine h hx hpx hx hzs).e46
    simp only [Equiv.apply_symm_apply] at h1 h2
    exact mul_right_cancel₀ hz (by
      linear_combination h1 - h2 - L (f x) 1 2 * L z 2 2 * hd)

/-- The lower corner repeats once the diagonal and adjacent entries do. -/
theorem entry20_twice (f : X ≃ X) (L : X → Matrix (Fin 3) (Fin 3) E)
    (s : Set X) (hs : s ∈ (cofinite : Filter X)) (h : ObeysOn s f L) :
    ∀ᶠ x in cofinite, L (f (f x)) 2 0 = L x 2 0 := by
  by_cases hz : ∀ᶠ x in cofinite, L x 2 0 = 0
  · exact twice_of_eventually_zero f _ hz
  · obtain ⟨z, hz, hzs⟩ := ((Filter.not_eventually.mp hz).and_eventually hs).exists
    filter_upwards [hs, f.injective.tendsto_cofinite (f.injective.tendsto_cofinite hs),
      diagonal_twice f L s hs h 0, entry10_twice f L s hs h] with x hx hffx hd ha
    have h1 := (nine h hffx hx hx hzs).e61
    have h2 := (nine h hx hx hx hzs).e61
    rw [hd, ha] at h1
    exact mul_left_cancel₀ hz (by linear_combination h2 - h1)

/-- The upper corner repeats, with all preimage and exceptional-set guards retained. -/
theorem entry02_twice (f : X ≃ X) (L : X → Matrix (Fin 3) (Fin 3) E)
    (s : Set X) (hs : s ∈ (cofinite : Filter X)) (h : ObeysOn s f L) :
    ∀ᶠ x in cofinite, L (f (f x)) 0 2 = L x 0 2 := by
  by_cases hz : ∀ᶠ x in cofinite, L x 0 2 = 0
  · exact twice_of_eventually_zero f _ hz
  · obtain ⟨z, hz, hzs⟩ := ((Filter.not_eventually.mp hz).and_eventually
      (f.symm.injective.tendsto_cofinite hs)).exists
    filter_upwards [hs, f.injective.tendsto_cofinite hs,
      f.symm.injective.tendsto_cofinite hs, diagonal_twice f L s hs h 0,
      entry01_twice f L s hs h] with x hx hfx hpx hd ha
    have h1 := (nine h hfx hx hx hzs).e16
    have h2 := (nine h hpx hx hx hzs).e16
    simp only [Equiv.apply_symm_apply, hd, ha] at h1 h2
    exact mul_right_cancel₀ hz (by linear_combination h1 - h2)

/-- Every shared three-by-three generator repeats cofinitely after two updates. -/
theorem twice (f : X ≃ X) (L : X → Matrix (Fin 3) (Fin 3) E)
    (s : Set X) (hs : s ∈ (cofinite : Filter X)) (h : ObeysOn s f L) :
    ∀ᶠ x in cofinite, L (f (f x)) = L x := by
  filter_upwards [diagonal_twice f L s hs h 0, diagonal_twice f L s hs h 1,
    diagonal_twice f L s hs h 2, entry10_twice f L s hs h, entry01_twice f L s hs h,
    entry21_twice f L s hs h, entry12_twice f L s hs h, entry20_twice f L s hs h,
    entry02_twice f L s hs h] with x h00 h11 h22 h10 h01 h21 h12 h20 h02
  ext i j
  fin_cases i <;> fin_cases j
  exacts [h00, h01, h02, h10, h11, h12, h20, h21, h22]

/-- Faithfulness on any cofinite label domain forces involutivity cofinitely. -/
theorem eventually_involutive_of_injOn (f : X ≃ X)
    (L : X → Matrix (Fin 3) (Fin 3) E) (s d : Set X)
    (hs : s ∈ (cofinite : Filter X)) (hd : d ∈ (cofinite : Filter X))
    (h : ObeysOn s f L) (hL : Set.InjOn L d) : ∀ᶠ x in cofinite, f (f x) = x := by
  filter_upwards [twice f L s hs h, hd,
    f.injective.tendsto_cofinite (f.injective.tendsto_cofinite hd)]
    with x he hx hffx using hL hffx hx he

end IntegrableSystems.Simplex.CoordinatewiseMatrixCofinite
