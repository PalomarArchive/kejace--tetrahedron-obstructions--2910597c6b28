module

public import IntegrableSystems.Simplex.TrackT.FixedDiagonalLaxStructure

/-!
# Necessary support structure for singular fixed-diagonal Lax families

With first diagonal zero and second diagonal nonzero, global solvability forces the
off-diagonal product to vanish everywhere or nowhere. On the zero-product branch the
whole family has one triangular orientation. Product values need not be assumed constant.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.SingularLaxSupport

open GroupTetrahedronMaps RefactorizationPrinciple FixedDiagonalLaxStructure

variable {K X : Type*} [Field K]

/-- Three necessary equations retain the actual last-output product conservation law. -/
theorem local_constraints (d : K) (b c : X → K) (hd : d ≠ 0) (q q' : Triple X)
    (h : LocalEquation 0 d b c q q') :
    b q'.1 * b q'.2.2 = b q.2.1 ∧
      c q'.2.2 = c q.2.2 + b q.1 * c q.2.1 ∧
      b q'.2.2 * c q'.2.2 = b q.2.2 * c q.2.2 := by
  obtain ⟨_, h2, _, h4, h5, _, h7⟩ := (local_iff 0 d b c q q').mp h
  simp only [zero_mul, add_zero] at h2
  have h5' := mul_left_cancel₀ hd h5
  have h7' := mul_left_cancel₀ hd h7
  refine ⟨h2, h7', ?_⟩
  linear_combination c q'.2.2 * h5' - h4 + b q.2.2 * h7'

private theorem product_nonzero_propagation (d : K) (b c : X → K) (hd : d ≠ 0)
    (hs : ∀ q : Triple X, ∃ q', LocalEquation 0 d b c q q')
    (y : X) (hy : b y * c y ≠ 0) (z : X) : b z * c z ≠ 0 := by
  intro hz
  have hby := left_ne_zero_of_mul hy
  by_cases hcz : c z = 0
  · obtain ⟨q', hq'⟩ := hs (y, y, z)
    obtain ⟨h2, hw, hp⟩ := local_constraints d b c hd (y, y, z) q' hq'
    have hbw := right_ne_zero_of_mul (h2.trans_ne hby)
    have hcw : c q'.2.2 ≠ 0 := by
      simp only [hcz, zero_add] at hw
      exact hw.trans_ne hy
    exact (mul_ne_zero hbw hcw) (hp.trans hz)
  · have hbz := (mul_eq_zero.mp hz).resolve_right hcz
    obtain ⟨q', hq'⟩ := hs (z, y, z)
    obtain ⟨h2, hw, hp⟩ := local_constraints d b c hd (z, y, z) q' hq'
    have hbw := right_ne_zero_of_mul (h2.trans_ne hby)
    have hcw : c q'.2.2 ≠ 0 := by
      simp only [hbz, zero_mul, add_zero] at hw
      exact hw.trans_ne hcz
    exact (mul_ne_zero hbw hcw) (hp.trans hz)

/-- Under global existence, the off-diagonal product vanishes everywhere or nowhere.
No local uniqueness, label injectivity or constant-product premise is used. -/
theorem product_support_dichotomy (d : K) (b c : X → K) (hd : d ≠ 0)
    (hs : ∀ q : Triple X, ∃ q', LocalEquation 0 d b c q q') :
    (∀ x, b x * c x = 0) ∨ (∀ x, b x * c x ≠ 0) := by
  by_cases hz : ∀ x, b x * c x = 0
  · exact Or.inl hz
  · push Not at hz
    obtain ⟨y, hy⟩ := hz
    exact Or.inr (product_nonzero_propagation d b c hd hs y hy)

/-- On the everywhere-zero product branch, global existence forces one common triangular
orientation even though the first fixed diagonal is zero. -/
theorem axis_dichotomy_of_zero_product (d : K) (b c : X → K) (hd : d ≠ 0)
    (hs : ∀ q : Triple X, ∃ q', LocalEquation 0 d b c q q')
    (hz : ∀ x, b x * c x = 0) : (∀ x, b x = 0) ∨ (∀ x, c x = 0) := by
  by_cases hb : ∀ x, b x = 0
  · exact Or.inl hb
  · push Not at hb
    obtain ⟨x, hx⟩ := hb
    refine Or.inr (fun y ↦ ?_)
    by_contra hy
    have hcx := (mul_eq_zero.mp (hz x)).resolve_left hx
    obtain ⟨q', hq'⟩ := hs (x, x, y)
    obtain ⟨h2, hw, hp⟩ := local_constraints d b c hd (x, x, y) q' hq'
    have hbw := right_ne_zero_of_mul (h2.trans_ne hx)
    have hcw : c q'.2.2 ≠ 0 := by
      simp only [hcx, mul_zero, add_zero] at hw
      exact hw.trans_ne hy
    exact (mul_ne_zero hbw hcw) (hp.trans (hz y))

/-- On the nonzero-product branch, an actual local output adds one to any upper label. -/
theorem upper_increment_of_solvable (d : K) (b c : X → K) (hd : d ≠ 0)
    (hs : ∀ q : Triple X, ∃ q', LocalEquation 0 d b c q q')
    (hn : ∀ x, b x * c x ≠ 0) (x : X) : ∃ y, b y = b x + 1 := by
  obtain ⟨q', hq'⟩ := hs (x, x, x)
  obtain ⟨h2, hw, hp⟩ := local_constraints d b c hd (x, x, x) q' hq'
  refine ⟨q'.1, ?_⟩
  apply mul_right_cancel₀ (left_ne_zero_of_mul (hn q'.2.2))
  apply mul_right_cancel₀ (right_ne_zero_of_mul (hn x))
  linear_combination c x * h2 - hp + b q'.2.2 * hw

/-- Two actual local calls construct a carrier point with upper label one. -/
theorem upper_one_of_solvable (d : K) (b c : X → K) (hd : d ≠ 0)
    (hs : ∀ q : Triple X, ∃ q', LocalEquation 0 d b c q q')
    (hn : ∀ x, b x * c x ≠ 0) (x : X) : ∃ y, b y = 1 := by
  obtain ⟨u, hu⟩ := upper_increment_of_solvable d b c hd hs hn x
  obtain ⟨q', hq'⟩ := hs (x, u, u)
  obtain ⟨_, hw, hp⟩ := local_constraints d b c hd (x, u, u) q' hq'
  have he : c q'.2.2 = b u * c u := by linear_combination hw - c u * hu
  refine ⟨q'.2.2, ?_⟩
  apply mul_right_cancel₀ (right_ne_zero_of_mul (hn q'.2.2))
  simpa only [one_mul] using hp.trans he.symm

/-- A nonempty globally solvable nonzero-product branch requires characteristic zero.
This uses only actual local outputs and existence, without local uniqueness or any
constant-product assumption. -/
theorem charZero_of_solvable_of_nonzero_products (d : K) (b c : X → K) (hd : d ≠ 0)
    (hs : ∀ q : Triple X, ∃ q', LocalEquation 0 d b c q q')
    (hn : ∀ x, b x * c x ≠ 0) (x : X) : CharZero K := by
  have hnats (n : ℕ) : ∃ y, b y = (n : K) + 1 := by
    induction n with
    | zero => simpa only [Nat.cast_zero, zero_add] using upper_one_of_solvable d b c hd hs hn x
    | succ n ih =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨z, hz⟩ := upper_increment_of_solvable d b c hd hs hn y
      exact ⟨z, by simpa only [hy, Nat.cast_succ] using hz⟩
  apply charZero_of_inj_zero
  intro n hn0
  by_contra hn1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn1
  obtain ⟨y, hy⟩ := hnats m
  apply (left_ne_zero_of_mul (hn y))
  exact hy.trans (by simpa only [Nat.cast_succ] using hn0)

end IntegrableSystems.Simplex.TrackT.SingularLaxSupport
