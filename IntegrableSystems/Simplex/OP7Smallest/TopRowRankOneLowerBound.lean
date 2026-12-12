module

public import IntegrableSystems.Simplex.TrackT.RankOneMonomialLaxFolklore
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

/-!
# Sharp lower bound for top-row rank-one `T-LAX` (`|X| ≤ 3`)

For any field `K` (arbitrary characteristic) and any finite carrier `X` with `Fintype.card X ≤ 3`,
every top-row rank-one Lax family `A x = !![a x, b x; 0, 0]` satisfying the literal global
local iff `emb12 (A u) * emb13 (A v) * emb23 (A w) = emb23 (A z) * emb13 (A y) * emb12 (A x) ↔
(u, v, w) = R (x, y, z)` forces `IsTetrahedronMap R`.

In particular:
- `|X| ≤ 1`: trivial (`Subsingleton X`).
- `|X| = 2`: impossible (no top-row rank-one family satisfies the global local iff).
- `|X| = 3`: every solution has all `a x, b x ≠ 0` and corresponds to an affine orthomorphism of
  the cyclic group of cube roots of unity `μ₃(K)`, giving a map conjugate to
  `RankOneMonomialLaxFolklore.groupMap` (hence always a tetrahedron map).

Combined with `FourLabelRankOneLaxCounterexample`, this establishes `|X| = 4` as the exact
minimum carrier size for top-row rank-one counterexamples to `FolkloreClaimLax` over every field.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.OP7Smallest.TopRowRankOneLowerBound

open GroupTetrahedronMaps RefactorizationPrinciple LocalUniqueness

section General

variable {K X : Type*} [Field K]

/-- The top-row rank-one `2 × 2` matrix with entries `a, b`. -/
def topRow (a b : K) : Matrix (Fin 2) (Fin 2) K := !![a, b; 0, 0]

/-- The literal `3 × 3` embedded local equation for a top-row rank-one family. -/
def TopRowLocal (a b : X → K) (q q' : Triple X) : Prop :=
  emb12 (topRow (a q'.1) (b q'.1)) * emb13 (topRow (a q'.2.1) (b q'.2.1)) *
      emb23 (topRow (a q'.2.2) (b q'.2.2)) =
    emb23 (topRow (a q.2.2) (b q.2.2)) * emb13 (topRow (a q.2.1) (b q.2.1)) *
      emb12 (topRow (a q.1) (b q.1))

/-- Reduction of the `3 × 3` matrix equation to the three scalar equations. -/
theorem topRowLocal_iff (a b : X → K) (q q' : Triple X) :
    TopRowLocal a b q q' ↔
      a q'.1 * a q'.2.1 = a q.1 * a q.2.1 ∧
      b q'.1 * a q'.2.2 = b q.1 * a q.2.1 ∧
      b q'.1 * b q'.2.2 = b q.2.1 := by
  simp [TopRowLocal, topRow, emb12, emb13, emb23, mul_comm, and_assoc]
  intro _ _ _
  ext i
  fin_cases i <;> rfl

/-- On any nontrivial carrier, every `b`-entry is nonzero. -/
theorem b_ne_zero_of_nontrivial [Nontrivial X] (a b : X → K) (R : Triple X → Triple X)
    (h : ∀ q q', TopRowLocal a b q q' ↔ q' = R q) (o : X) : b o ≠ 0 := by
  intro ho
  have hsol : TopRowLocal a b (o, o, o) (R (o, o, o)) := (h _ _).mpr rfl
  obtain ⟨h1, h2, h3⟩ := (topRowLocal_iff a b _ _).mp hsol
  rw [ho, zero_mul] at h2
  rw [ho] at h3
  by_cases hbu : b (R (o, o, o)).1 = 0
  · obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    have hx : TopRowLocal a b (o, o, o) ((R (o, o, o)).1, (R (o, o, o)).2.1, x) := by
      rw [topRowLocal_iff]; exact ⟨h1, by rw [hbu, zero_mul, ho, zero_mul], by rw [hbu, zero_mul, ho]⟩
    have hy : TopRowLocal a b (o, o, o) ((R (o, o, o)).1, (R (o, o, o)).2.1, y) := by
      rw [topRowLocal_iff]; exact ⟨h1, by rw [hbu, zero_mul, ho, zero_mul], by rw [hbu, zero_mul, ho]⟩
    exact hxy (congrArg (fun t : Triple X ↦ t.2.2) (((h _ _).mp hx).trans ((h _ _).mp hy).symm))
  · have hbw : b (R (o, o, o)).2.2 = 0 := (mul_eq_zero.mp h3).resolve_left hbu
    have haw : a (R (o, o, o)).2.2 = 0 := (mul_eq_zero.mp h2).resolve_left hbu
    set w := (R (o, o, o)).2.2
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    have hx : TopRowLocal a b (w, w, w) (w, x, w) := by
      rw [topRowLocal_iff]; simp [haw, hbw]
    have hy : TopRowLocal a b (w, w, w) (w, y, w) := by
      rw [topRowLocal_iff]; simp [haw, hbw]
    exact hxy (congrArg (fun t : Triple X ↦ t.2.1) (((h _ _).mp hx).trans ((h _ _).mp hy).symm))

/-- On any nontrivial carrier, the first output of `R` never has `a = 0`. -/
theorem a_fst_ne_zero [Nontrivial X] (a b : X → K) (R : Triple X → Triple X)
    (h : ∀ q q', TopRowLocal a b q q' ↔ q' = R q) (q : Triple X) : a (R q).1 ≠ 0 := by
  intro hu
  have hsol : TopRowLocal a b q (R q) := (h _ _).mpr rfl
  obtain ⟨h1, h2, h3⟩ := (topRowLocal_iff a b _ _).mp hsol
  rw [hu, zero_mul] at h1
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hx : TopRowLocal a b q ((R q).1, x, (R q).2.2) := by
    rw [topRowLocal_iff]; exact ⟨by rw [hu, zero_mul, h1], h2, h3⟩
  have hy : TopRowLocal a b q ((R q).1, y, (R q).2.2) := by
    rw [topRowLocal_iff]; exact ⟨by rw [hu, zero_mul, h1], h2, h3⟩
  exact hxy (congrArg (fun t : Triple X ↦ t.2.1) (((h _ _).mp hx).trans ((h _ _).mp hy).symm))

/-- If `a` has a zero on a nontrivial carrier, that zero is unique. -/
theorem a_zero_unique [Nontrivial X] (a b : X → K) (R : Triple X → Triple X)
    (h : ∀ q q', TopRowLocal a b q q' ↔ q' = R q) {o₁ o₂ : X}
    (ho₁ : a o₁ = 0) (ho₂ : a o₂ = 0) : o₁ = o₂ := by
  have hsol : TopRowLocal a b (o₁, o₁, o₁) (R (o₁, o₁, o₁)) := (h _ _).mpr rfl
  obtain ⟨_, h2, h3⟩ := (topRowLocal_iff a b _ _).mp hsol
  have h1' : TopRowLocal a b (o₁, o₁, o₁) ((R (o₁, o₁, o₁)).1, o₁, (R (o₁, o₁, o₁)).2.2) := by
    rw [topRowLocal_iff]; exact ⟨by simp [ho₁], h2, h3⟩
  have h2' : TopRowLocal a b (o₁, o₁, o₁) ((R (o₁, o₁, o₁)).1, o₂, (R (o₁, o₁, o₁)).2.2) := by
    rw [topRowLocal_iff]; exact ⟨by simp [ho₁, ho₂], h2, h3⟩
  exact congrArg (fun t : Triple X ↦ t.2.1) (((h _ _).mp h1').trans ((h _ _).mp h2').symm)

/-- On any nontrivial carrier, `b` cannot be constantly `1`. -/
theorem not_b_const_one [Nontrivial X] (a b : X → K) (R : Triple X → Triple X)
    (h : ∀ q q', TopRowLocal a b q q' ↔ q' = R q) (hb1 : ∀ x, b x = 1) : False := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have h1 : TopRowLocal a b (x, y, x) (x, y, y) := by
    rw [topRowLocal_iff]; simp [hb1]
  have h2 : TopRowLocal a b (x, y, x) (y, x, y) := by
    rw [topRowLocal_iff]; simp [hb1, mul_comm]
  exact hxy (congrArg Prod.fst (((h _ _).mp h1).trans ((h _ _).mp h2).symm))

/-- Ratio equation `a w / b w = b s * (a t / b t)` whenever `b` is nowhere zero. -/
private theorem ratio_eq_of_local {a b : X → K} {s t u w : X}
    (hbu : b u ≠ 0) (hbw : b w ≠ 0) (hbt : b t ≠ 0)
    (h2 : b u * a w = b s * a t) (h3 : b u * b w = b t) :
    a w / b w = b s * (a t / b t) := by
  field_simp [hbw, hbt]
  apply mul_left_cancel₀ hbu
  linear_combination b t * h2 - b s * a t * h3

/-- Helper: extract the two distinct elements of a 2-element type. -/
private theorem exists_two_elts [Fintype X] (hcard : Fintype.card X = 2) :
    ∃ x y : X, x ≠ y ∧ ∀ z : X, z = x ∨ z = y := by
  let e : X ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  refine ⟨e.symm 0, e.symm 1, fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (e.symm.injective h), ?_⟩
  intro z
  have hz : e z = 0 ∨ e z = 1 := by generalize e z = k; fin_cases k <;> simp
  rcases hz with h0 | h1
  · left; exact (e.symm_apply_eq.mpr h0.symm).symm
  · right; exact (e.symm_apply_eq.mpr h1.symm).symm

/-- Helper: extract the three distinct elements of a 3-element type. -/
private theorem exists_three_elts [Fintype X] (hcard : Fintype.card X = 3) :
    ∃ x y z : X, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ∀ w : X, w = x ∨ w = y ∨ w = z := by
  let e : X ≃ Fin 3 := Fintype.equivFinOfCardEq hcard
  refine ⟨e.symm 0, e.symm 1, e.symm 2,
    fun h ↦ (by decide : (0 : Fin 3) ≠ 1) (e.symm.injective h),
    fun h ↦ (by decide : (0 : Fin 3) ≠ 2) (e.symm.injective h),
    fun h ↦ (by decide : (1 : Fin 3) ≠ 2) (e.symm.injective h), ?_⟩
  intro w
  have hw : e w = 0 ∨ e w = 1 ∨ e w = 2 := by generalize e w = k; fin_cases k <;> simp
  rcases hw with h0 | h1 | h2
  · left; exact (e.symm_apply_eq.mpr h0.symm).symm
  · right; left; exact (e.symm_apply_eq.mpr h1.symm).symm
  · right; right; exact (e.symm_apply_eq.mpr h2.symm).symm

/-- On a 2-element carrier, no top-row rank-one family satisfies the global local iff. -/
theorem not_topRowLocal_card_two [Fintype X] (hcard : Fintype.card X = 2)
    (a b : X → K) (R : Triple X → Triple X)
    (h : ∀ q q', TopRowLocal a b q q' ↔ q' = R q) : False := by
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hb : ∀ x, b x ≠ 0 := b_ne_zero_of_nontrivial a b R h
  obtain ⟨x, y, hxy, hX⟩ := exists_two_elts hcard
  have ha : ∀ s, a s ≠ 0 := by
    intro o ho
    have hsol0 := (topRowLocal_iff a b _ _).mp ((h (o, o, o) (R (o, o, o))).mpr rfl)
    set e := (R (o, o, o)).1
    have hae : a e ≠ 0 := a_fst_ne_zero a b R h (o, o, o)
    have heo : e ≠ o := fun heq ↦ hae (heq ▸ ho)
    have hXoe : ∀ s : X, s = o ∨ s = e := by
      intro s
      rcases hX o with ho1 | ho1 <;> rcases hX e with he1 | he1 <;> rcases hX s with hs1 | hs1
      · exact absurd (he1.trans ho1.symm) heo
      · exact absurd (he1.trans ho1.symm) heo
      · left; exact hs1.trans ho1.symm
      · right; exact hs1.trans he1.symm
      · right; exact hs1.trans he1.symm
      · left; exact hs1.trans ho1.symm
      · exact absurd (he1.trans ho1.symm) heo
      · exact absurd (he1.trans ho1.symm) heo
    have hw0 : (R (o, o, o)).2.2 = o := by
      have haw : a (R (o, o, o)).2.2 = 0 := by
        have h2 := hsol0.2.1; rw [ho, mul_zero] at h2
        exact (mul_eq_zero.mp h2).resolve_left (hb e)
      exact a_zero_unique a b R h haw ho
    have hbe : b e = 1 := by
      have h3 := hsol0.2.2; rw [hw0] at h3
      exact mul_right_cancel₀ (hb o) (by simpa [one_mul] using h3)
    have hsol1 := (topRowLocal_iff a b _ _).mp ((h (o, e, o) (R (o, e, o))).mpr rfl)
    have hu1 : (R (o, e, o)).1 = e := by
      rcases hXoe (R (o, e, o)).1 with h1 | h1
      · exfalso; exact a_fst_ne_zero a b R h (o, e, o) (by rw [h1]; exact ho)
      · exact h1
    have hw1 : (R (o, e, o)).2.2 = e := by
      rcases hXoe (R (o, e, o)).2.2 with h1 | h1
      · exfalso
        have h2 := hsol1.2.1; rw [h1, ho, mul_zero] at h2
        exact mul_ne_zero (hb o) hae h2.symm
      · exact h1
    have hbo : b o = 1 := by
      have h2 := hsol1.2.1; rw [hu1, hw1, hbe, one_mul] at h2
      exact mul_right_cancel₀ hae (by simpa [one_mul] using h2.symm)
    have hbad : TopRowLocal a b (o, e, o) (o, o, e) := by
      rw [topRowLocal_iff]; simp [ho, hbo, hbe]
    have hfst := congrArg Prod.fst ((h _ _).mp hbad)
    exact a_fst_ne_zero a b R h (o, e, o) (by simpa [← hfst] using ho)
  have hrat : ∀ s t : X, ∃ w : X, a w / b w = b s * (a t / b t) := by
    intro s t
    obtain ⟨_, h2, h3⟩ := (topRowLocal_iff a b _ _).mp ((h (s, t, s) (R (s, t, s))).mpr rfl)
    exact ⟨(R (s, t, s)).2.2, ratio_eq_of_local (hb _) (hb _) (hb t) h2 h3⟩
  by_cases hd : a x / b x = a y / b y
  · apply not_b_const_one a b R h
    intro s
    obtain ⟨w, hw⟩ := hrat s x
    have hdw : a w / b w = a x / b x := by
      rcases hX w with hwx | hwy
      · rw [hwx]
      · rw [hwy, hd]
    rw [hdw] at hw
    exact mul_right_cancel₀ (div_ne_zero (ha x) (hb x)) (by simpa [one_mul] using hw.symm)
  · have hbs : ∀ s : X, b s = 1 ∨ b s = -1 := by
      intro s
      obtain ⟨w1, hw1⟩ := hrat s x
      obtain ⟨w2, hw2⟩ := hrat s y
      have hdx : a x / b x ≠ 0 := div_ne_zero (ha x) (hb x)
      have hdy : a y / b y ≠ 0 := div_ne_zero (ha y) (hb y)
      rcases hX w1 with h1 | h1
      · left; rw [h1] at hw1
        exact mul_right_cancel₀ hdx (by simpa [one_mul] using hw1.symm)
      · rw [h1] at hw1
        rcases hX w2 with h2 | h2
        · rw [h2] at hw2
          have hsq : b s ^ 2 = 1 := mul_right_cancel₀ hdx (by
            calc b s ^ 2 * (a x / b x) = b s * (b s * (a x / b x)) := by ring
              _ = b s * (a y / b y) := by rw [← hw1]
              _ = a x / b x := hw2.symm
              _ = 1 * (a x / b x) := (one_mul _).symm)
          exact sq_eq_one_iff.mp hsq
        · left; rw [h2] at hw2
          exact mul_right_cancel₀ hdy (by simpa [one_mul] using hw2.symm)
    by_cases hbeq : b x = b y
    · rcases hbs x with hx1 | hx1
      · apply not_b_const_one a b R h
        intro s; rcases hX s with hs | hs <;> simp [hs, hx1, ← hbeq]
      · obtain ⟨_, _, h3⟩ := (topRowLocal_iff a b _ _).mp ((h (x, x, x) (R (x, x, x))).mpr rfl)
        have hbu : b (R (x, x, x)).1 = -1 := by
          rcases hX (R (x, x, x)).1 with h1 | h1 <;> simp [h1, hx1, ← hbeq]
        have hbw : b (R (x, x, x)).2.2 = -1 := by
          rcases hX (R (x, x, x)).2.2 with h1 | h1 <;> simp [h1, hx1, ← hbeq]
        rw [hbu, hbw, hx1] at h3
        have h1m1 : (1 : K) = -1 := by simpa using h3
        apply not_b_const_one a b R h
        intro s; rcases hX s with hs | hs <;> simp [hs, hx1, ← hbeq, ← h1m1]
    · have ha_eq : a x = a y := by
        rcases hbs x with hx1 | hx1 <;> rcases hbs y with hy1 | hy1
        · exact absurd (hx1.trans hy1.symm) hbeq
        · obtain ⟨w, hw⟩ := hrat y x
          rw [hy1] at hw
          rcases hX w with hwx | hwy
          · exfalso; rw [hwx] at hw
            have h1m1 : (1 : K) = -1 := mul_right_cancel₀ (div_ne_zero (ha x) (hb x)) (by simpa using hw)
            exact hbeq (hx1.trans (h1m1.trans hy1.symm))
          · rw [hwy, hx1, hy1] at hw
            simp only [div_one, div_neg, neg_one_mul] at hw
            exact neg_inj.mp hw.symm
        · obtain ⟨w, hw⟩ := hrat x y
          rw [hx1] at hw
          rcases hX w with hwx | hwy
          · rw [hwx, hx1, hy1] at hw
            simp only [div_one, div_neg, neg_one_mul] at hw
            exact neg_inj.mp hw
          · exfalso; rw [hwy] at hw
            have h1m1 : (1 : K) = -1 := mul_right_cancel₀ (div_ne_zero (ha y) (hb y)) (by simpa using hw)
            exact hbeq (hx1.trans (h1m1.symm.trans hy1.symm))
        · exact absurd (hx1.trans hy1.symm) hbeq
      obtain ⟨h1, h2, h3⟩ := (topRowLocal_iff a b _ _).mp ((h (x, x, x) (R (x, x, x))).mpr rfl)
      have hv_eq : a (R (x, x, x)).2.1 = a x := by
        rcases hX (R (x, x, x)).2.1 with hv | hv <;> simp [hv, ha_eq]
      have hx_sol : TopRowLocal a b (x, x, x) ((R (x, x, x)).1, x, (R (x, x, x)).2.2) := by
        rw [topRowLocal_iff]
        exact ⟨by simpa only [← hv_eq] using h1, h2, h3⟩
      have hy_sol : TopRowLocal a b (x, x, x) ((R (x, x, x)).1, y, (R (x, x, x)).2.2) := by
        rw [topRowLocal_iff]
        exact ⟨by simpa only [← ha_eq, ← hv_eq] using h1, h2, h3⟩
      exact hxy (congrArg (fun t : Triple X ↦ t.2.1)
        (((h _ _).mp hx_sol).trans ((h _ _).mp hy_sol).symm))

/-- On a 3-element carrier, `a` can never vanish. -/
theorem a_ne_zero_of_card_three [Fintype X] (hcard : Fintype.card X = 3)
    (a b : X → K) (R : Triple X → Triple X)
    (h : ∀ q q', TopRowLocal a b q q' ↔ q' = R q) (o : X) : a o ≠ 0 := by
  intro ho
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hb : ∀ x, b x ≠ 0 := b_ne_zero_of_nontrivial a b R h
  have hsol0 := (topRowLocal_iff a b _ _).mp ((h (o, o, o) (R (o, o, o))).mpr rfl)
  set e := (R (o, o, o)).1
  have hae : a e ≠ 0 := a_fst_ne_zero a b R h (o, o, o)
  have heo : e ≠ o := fun heq ↦ hae (heq ▸ ho)
  obtain ⟨c, hco, hce, hX⟩ : ∃ c : X, c ≠ o ∧ c ≠ e ∧ ∀ w : X, w = o ∨ w = e ∨ w = c := by
    obtain ⟨x, y, z, hxy, hxz, hyz, hall⟩ := exists_three_elts hcard
    rcases hall o with ho' | ho' | ho' <;> rcases hall e with he' | he' | he'
    · exact absurd (he'.trans ho'.symm) heo
    · exact ⟨z, fun h' ↦ hxz (ho'.symm.trans h'.symm), fun h' ↦ hyz (he'.symm.trans h'.symm),
        fun w ↦ by rw [ho', he']; exact hall w⟩
    · exact ⟨y, fun h' ↦ hxy (ho'.symm.trans h'.symm), fun h' ↦ hyz (h'.trans he'),
        fun w ↦ by rw [ho', he']; rcases hall w with h1 | h1 | h1 <;> tauto⟩
    · exact ⟨z, fun h' ↦ hyz (ho'.symm.trans h'.symm), fun h' ↦ hxz (he'.symm.trans h'.symm),
        fun w ↦ by rw [ho', he']; rcases hall w with h1 | h1 | h1 <;> tauto⟩
    · exact absurd (he'.trans ho'.symm) heo
    · exact ⟨x, fun h' ↦ hxy (h'.trans ho'), fun h' ↦ hxz (h'.trans he'),
        fun w ↦ by rw [ho', he']; rcases hall w with h1 | h1 | h1 <;> tauto⟩
    · exact ⟨y, fun h' ↦ hyz (h'.trans ho'), fun h' ↦ hxy (he'.symm.trans h'.symm),
        fun w ↦ by rw [ho', he']; rcases hall w with h1 | h1 | h1 <;> tauto⟩
    · exact ⟨x, fun h' ↦ hxz (h'.trans ho'), fun h' ↦ hxy (h'.trans he'),
        fun w ↦ by rw [ho', he']; rcases hall w with h1 | h1 | h1 <;> tauto⟩
    · exact absurd (he'.trans ho'.symm) heo
  have hac : a c ≠ 0 := fun hc ↦ hco (a_zero_unique a b R h hc ho)
  have hw0 : (R (o, o, o)).2.2 = o := by
    have haw : a (R (o, o, o)).2.2 = 0 := by
      have h2 := hsol0.2.1; rw [ho, mul_zero] at h2
      exact (mul_eq_zero.mp h2).resolve_left (hb e)
    exact a_zero_unique a b R h haw ho
  have hbe : b e = 1 := by
    have h3 := hsol0.2.2; rw [hw0] at h3
    exact mul_right_cancel₀ (hb o) (by simpa [one_mul] using h3)
  have hbo_ne1 : b o ≠ 1 := by
    intro hbo1
    have hbad : TopRowLocal a b (o, e, o) (o, o, e) := by
      rw [topRowLocal_iff]; simp [ho, hbo1, hbe]
    have hfst := congrArg Prod.fst ((h _ _).mp hbad)
    exact a_fst_ne_zero a b R h (o, e, o) (by simpa [← hfst] using ho)
  have hbc_ne1 : b c ≠ 1 := by
    intro hbc1
    have h1 : TopRowLocal a b (o, o, o) (e, o, o) := by
      rw [topRowLocal_iff]; simp [ho, hbe]
    have h2 : TopRowLocal a b (o, o, o) (c, o, o) := by
      rw [topRowLocal_iff]; simp [ho, hbc1]
    exact hce.symm (congrArg Prod.fst (((h _ _).mp h1).trans ((h _ _).mp h2).symm))
  have hrat : ∀ s t : X, a t ≠ 0 →
      (R (s, t, o)).2.2 ≠ o ∧ a (R (s, t, o)).2.2 / b (R (s, t, o)).2.2 = b s * (a t / b t) := by
    intro s t hat
    obtain ⟨_, h2, h3⟩ := (topRowLocal_iff a b _ _).mp ((h (s, t, o) (R (s, t, o))).mpr rfl)
    have haw : a (R (s, t, o)).2.2 ≠ 0 := by
      intro hz; rw [hz, mul_zero] at h2; exact mul_ne_zero (hb s) hat h2.symm
    exact ⟨fun hwo ↦ haw (by rw [hwo]; exact ho), ratio_eq_of_local (hb _) (hb _) (hb t) h2 h3⟩
  have hde_ne : a e / b e ≠ 0 := div_ne_zero hae (hb e)
  have hdc_ne : a c / b c ≠ 0 := div_ne_zero hac (hb c)
  obtain ⟨hw1_ne, hw1_eq⟩ := hrat o e hae
  have hdc_eq : a c / b c = b o * (a e / b e) := by
    rcases hX (R (o, e, o)).2.2 with h1 | h1 | h1
    · exact absurd h1 hw1_ne
    · exfalso; rw [h1] at hw1_eq
      exact hbo_ne1 (mul_right_cancel₀ hde_ne (by simpa [one_mul] using hw1_eq.symm))
    · rwa [h1] at hw1_eq
  obtain ⟨hw2_ne, hw2_eq⟩ := hrat o c hac
  have hde_eq : a e / b e = b o * (a c / b c) := by
    rcases hX (R (o, c, o)).2.2 with h1 | h1 | h1
    · exact absurd h1 hw2_ne
    · rwa [h1] at hw2_eq
    · exfalso; rw [h1] at hw2_eq
      exact hbo_ne1 (mul_right_cancel₀ hdc_ne (by simpa [one_mul] using hw2_eq.symm))
  obtain ⟨hw3_ne, hw3_eq⟩ := hrat c e hae
  have hbc_eq_bo : b c = b o := by
    rcases hX (R (c, e, o)).2.2 with h1 | h1 | h1
    · exact absurd h1 hw3_ne
    · exfalso; rw [h1] at hw3_eq
      exact hbc_ne1 (mul_right_cancel₀ hde_ne (by simpa [one_mul] using hw3_eq.symm))
    · rw [h1] at hw3_eq
      exact mul_right_cancel₀ hde_ne (hw3_eq.symm.trans hdc_eq)
  have hbad : TopRowLocal a b (o, c, o) (o, o, e) := by
    rw [topRowLocal_iff]
    refine ⟨by simp [ho], ?_, by simp [hbe, hbc_eq_bo]⟩
    have hbo := hb o
    rw [hbe, div_one, hbc_eq_bo] at hde_eq
    rw [hde_eq]
    field_simp [hbo]
  have hfst := congrArg Prod.fst ((h _ _).mp hbad)
  exact a_fst_ne_zero a b R h (o, c, o) (by simpa [← hfst] using ho)

/-- Helper 1 for `|X| = 3`: the ratio `a / b` is injective. -/
private theorem ratio_injective_of_card_three {a b : X → K} {R : Triple X → Triple X}
    (h : ∀ q q', TopRowLocal a b q q' ↔ q' = R q)
    (ha : ∀ s, a s ≠ 0) (hb : ∀ s, b s ≠ 0)
    (p q r : X) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hall : ∀ w : X, w = p ∨ w = q ∨ w = r)
    (hdpq : a p / b p = a q / b q) : False := by
  have : Nontrivial X := ⟨⟨p, q, hpq⟩⟩
  let d : X → K := fun s ↦ a s / b s
  have hd_ne : ∀ s, d s ≠ 0 := fun s ↦ div_ne_zero (ha s) (hb s)
  have hrat : ∀ s t : X, ∃ w : X, d w = b s * d t := by
    intro s t
    obtain ⟨_, h2, h3⟩ := (topRowLocal_iff a b _ _).mp ((h (s, t, s) (R (s, t, s))).mpr rfl)
    exact ⟨(R (s, t, s)).2.2, ratio_eq_of_local (hb _) (hb _) (hb t) h2 h3⟩
  by_cases hdr : d r = d p
  · apply not_b_const_one a b R h
    intro s
    obtain ⟨w, hw⟩ := hrat s p
    have hdw : d w = d p := by
      rcases hall w with h1 | h1 | h1
      · rw [h1]
      · rw [h1]; exact hdpq.symm
      · rw [h1]; exact hdr
    rw [hdw] at hw
    exact mul_right_cancel₀ (hd_ne p) (by simpa [one_mul] using hw.symm)
  · have hbs : ∀ s : X, b s = 1 ∨ b s = -1 := by
      intro s
      obtain ⟨w1, hw1⟩ := hrat s p
      obtain ⟨w2, hw2⟩ := hrat s r
      rcases hall w1 with h1 | h1 | h1
      · left; rw [h1] at hw1
        exact mul_right_cancel₀ (hd_ne p) (by simpa [one_mul] using hw1.symm)
      · left; rw [h1] at hw1
        have : d p = b s * d p := hdpq.trans hw1
        exact mul_right_cancel₀ (hd_ne p) (by simpa [one_mul] using this.symm)
      · rw [h1] at hw1
        rcases hall w2 with h2 | h2 | h2
        · rw [h2] at hw2
          have hsq : b s ^ 2 = 1 := mul_right_cancel₀ (hd_ne p) (by
            calc b s ^ 2 * d p = b s * (b s * d p) := by ring
              _ = b s * d r := by rw [← hw1]
              _ = d p := hw2.symm
              _ = 1 * d p := (one_mul _).symm)
          exact sq_eq_one_iff.mp hsq
        · rw [h2] at hw2
          have hsq : b s ^ 2 = 1 := mul_right_cancel₀ (hd_ne p) (by
            calc b s ^ 2 * d p = b s * (b s * d p) := by ring
              _ = b s * d r := by rw [← hw1]
              _ = d q := hw2.symm
              _ = 1 * d p := by rw [show d q = d p from hdpq.symm, one_mul])
          exact sq_eq_one_iff.mp hsq
        · left; rw [h2] at hw2
          exact mul_right_cancel₀ (hd_ne r) (by simpa [one_mul] using hw2.symm)
    have hex_m1 : ∃ s, b s = -1 := by
      by_contra hno; push Not at hno
      exact not_b_const_one a b R h (fun s ↦ (hbs s).resolve_right (hno s))
    obtain ⟨sm, hsm⟩ := hex_m1
    have h1m1 : (1 : K) ≠ -1 := by
      intro heq
      exact not_b_const_one a b R h (fun s ↦ by
        rcases hbs s with h1 | h1; exact h1; exact h1.trans heq.symm)
    have hdr_neg : d r = -d p := by
      obtain ⟨w, hw⟩ := hrat sm p
      rw [hsm, neg_one_mul] at hw
      rcases hall w with h1 | h1 | h1
      · exfalso; rw [h1] at hw; exact h1m1 (mul_right_cancel₀ (hd_ne p) (by simpa using hw))
      · exfalso; rw [h1] at hw
        have : d p = -d p := hdpq.trans hw
        exact h1m1 (mul_right_cancel₀ (hd_ne p) (by simpa using this))
      · rwa [h1] at hw
    have ha_val : ∀ s : X, a s = d p ∨ a s = -d p := by
      intro s
      have has : a s = d s * b s := by dsimp only [d]; field_simp [hb s]
      rw [has]
      rcases hall s with hs | hs | hs
      · rw [hs]; rcases hbs p with hb1 | hb1 <;> [left; right] <;> simp [hb1]
      · rw [hs, show d q = d p from hdpq.symm]
        rcases hbs q with hb1 | hb1 <;> [left; right] <;> simp [hb1]
      · rw [hs, hdr_neg]
        rcases hbs r with hb1 | hb1 <;> [right; left] <;> simp [hb1]
    have hv_sep : ∀ s1 s2 : X, s1 ≠ s2 → a s1 = a s2 → ∀ q0 : Triple X, (R q0).2.1 ≠ s1 := by
      intro s1 s2 hne haeq q0 hveq
      obtain ⟨h1, h2, h3⟩ := (topRowLocal_iff a b _ _).mp ((h q0 (R q0)).mpr rfl)
      have hsol2 : TopRowLocal a b q0 ((R q0).1, s2, (R q0).2.2) := by
        rw [topRowLocal_iff]; exact ⟨by rw [← haeq, ← hveq]; exact h1, h2, h3⟩
      exact hne (hveq.symm.trans (congrArg (fun t : Triple X ↦ t.2.1) ((h _ _).mp hsol2)).symm)
    have hconst_v : ∃ u0 s1 s2 : X,
        (∀ w, w = u0 ∨ w = s1 ∨ w = s2) ∧ a s1 = a s2 ∧ a s1 = -a u0 ∧
        ∀ q0 : Triple X, (R q0).2.1 = u0 := by
      have mk_branch : ∀ u0 s1 s2 : X, s1 ≠ s2 → (∀ w, w = u0 ∨ w = s1 ∨ w = s2) →
          a s1 = a s2 → a s1 = -a u0 →
          ∃ u0' s1' s2' : X, (∀ w, w = u0' ∨ w = s1' ∨ w = s2') ∧ a s1' = a s2' ∧
            a s1' = -a u0' ∧ ∀ q0 : Triple X, (R q0).2.1 = u0' := by
        intro u0 s1 s2 h12 hall0 ha12 haneg
        refine ⟨u0, s1, s2, hall0, ha12, haneg, fun q0 ↦ ?_⟩
        have h1 := hv_sep s1 s2 h12 ha12 q0
        have h2 := hv_sep s2 s1 h12.symm ha12.symm q0
        rcases hall0 (R q0).2.1 with h0 | h0 | h0
        · exact h0
        · exact absurd h0 h1
        · exact absurd h0 h2
      rcases ha_val p with hp1 | hp1 <;> rcases ha_val q with hq1 | hq1 <;> rcases ha_val r with hr1 | hr1
      · exfalso
        have h1 := hv_sep p q hpq (hp1.trans hq1.symm) (p, p, p)
        have h2 := hv_sep q r hqr (hq1.trans hr1.symm) (p, p, p)
        have h3 := hv_sep r p hpr.symm (hr1.trans hp1.symm) (p, p, p)
        rcases hall (R (p, p, p)).2.1 with h0 | h0 | h0 <;> tauto
      · exact mk_branch r p q hpq (fun w ↦ by rcases hall w with h0 | h0 | h0 <;> tauto)
          (hp1.trans hq1.symm) (by rw [hp1, hr1, neg_neg])
      · exact mk_branch q p r hpr (fun w ↦ by rcases hall w with h0 | h0 | h0 <;> tauto)
          (hp1.trans hr1.symm) (by rw [hp1, hq1, neg_neg])
      · exact mk_branch p q r hqr hall (hq1.trans hr1.symm) (by rw [hq1, hp1])
      · exact mk_branch p q r hqr hall (hq1.trans hr1.symm) (by rw [hq1, hp1, neg_neg])
      · exact mk_branch q p r hpr (fun w ↦ by rcases hall w with h0 | h0 | h0 <;> tauto)
          (hp1.trans hr1.symm) (by rw [hp1, hq1])
      · exact mk_branch r p q hpq (fun w ↦ by rcases hall w with h0 | h0 | h0 <;> tauto)
          (hp1.trans hq1.symm) (by rw [hp1, hr1])
      · exfalso
        have h1 := hv_sep p q hpq (hp1.trans hq1.symm) (p, p, p)
        have h2 := hv_sep q r hqr (hq1.trans hr1.symm) (p, p, p)
        have h3 := hv_sep r p hpr.symm (hr1.trans hp1.symm) (p, p, p)
        rcases hall (R (p, p, p)).2.1 with h0 | h0 | h0 <;> tauto
    obtain ⟨u0, s1, s2, hall', ha12, ha_neg, hRv⟩ := hconst_v
    have heq_u0 : ∀ t : X, a t = a u0 → t = u0 := by
      intro t ht
      rcases hall' t with h0 | h0 | h0
      · exact h0
      · exfalso; rw [h0, ha_neg] at ht
        exact h1m1 (mul_right_cancel₀ (ha u0) (by simpa using ht.symm))
      · exfalso; rw [h0, ← ha12, ha_neg] at ht
        exact h1m1 (mul_right_cancel₀ (ha u0) (by simpa using ht.symm))
    have hbu0 : b u0 = 1 := by
      obtain ⟨h1, h2, h3⟩ := (topRowLocal_iff a b _ _).mp ((h (u0, u0, u0) (R (u0, u0, u0))).mpr rfl)
      rw [hRv] at h1
      have hu_eq : (R (u0, u0, u0)).1 = u0 := heq_u0 _ (mul_right_cancel₀ (ha u0) h1)
      rw [hu_eq] at h2 h3
      have hw_eq : (R (u0, u0, u0)).2.2 = u0 := heq_u0 _ (mul_left_cancel₀ (hb u0) h2)
      rw [hw_eq] at h3
      exact mul_right_cancel₀ (hb u0) (by simpa [one_mul] using h3)
    have hsm_ne : sm ≠ u0 := fun heq ↦ h1m1 (hbu0.symm.trans (heq ▸ hsm))
    have hasm : a sm = -a u0 := by
      rcases hall' sm with h0 | h0 | h0
      · exact absurd h0 hsm_ne
      · rw [h0, ha_neg]
      · rw [h0, ← ha12, ha_neg]
    obtain ⟨h1, h2, h3⟩ := (topRowLocal_iff a b _ _).mp ((h (sm, sm, sm) (R (sm, sm, sm))).mpr rfl)
    rw [hRv, hasm] at h1
    have hu_eq : (R (sm, sm, sm)).1 = u0 :=
      heq_u0 _ (mul_right_cancel₀ (ha u0) (by simpa [neg_mul, mul_neg, neg_neg] using h1))
    rw [hu_eq, hbu0, one_mul, hsm, hasm] at h2
    rw [hu_eq, hbu0, one_mul, hsm] at h3
    have hw_eq : (R (sm, sm, sm)).2.2 = u0 :=
      heq_u0 _ (by simpa [neg_mul, mul_neg, neg_neg] using h2)
    rw [hw_eq, hbu0] at h3
    exact h1m1 h3

/-- Helper 2 for `|X| = 3`: once `a / b` is injective and `b s ^ 3 = 1`, `b` is injective. -/
private theorem b_injective_of_card_three {a b : X → K} {R : Triple X → Triple X}
    (h : ∀ q q', TopRowLocal a b q q' ↔ q' = R q)
    (hb : ∀ s, b s ≠ 0) (hd_ne : ∀ s, a s / b s ≠ 0)
    (hd_inj : Function.Injective (fun s ↦ a s / b s))
    (hb3 : ∀ s, b s ^ 3 = 1)
    {s₀ : X} (hω1 : b s₀ ≠ 1)
    (p q r : X) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hall : ∀ w : X, w = p ∨ w = q ∨ w = r) (hbpq : b p = b q) : False := by
  set ω := b s₀
  let f : X → X := fun t ↦ (R (s₀, t, s₀)).2.2
  have hf_d : ∀ t, a (f t) / b (f t) = ω * (a t / b t) := by
    intro t
    obtain ⟨_, h2, h3⟩ := (topRowLocal_iff a b _ _).mp ((h (s₀, t, s₀) (R (s₀, t, s₀))).mpr rfl)
    exact ratio_eq_of_local (hb _) (hb _) (hb t) h2 h3
  have hf_ne : ∀ t, f t ≠ t := by
    intro t heq
    have hdt := hf_d t; rw [heq] at hdt
    exact hω1 (mul_right_cancel₀ (hd_ne t) (by simpa [one_mul] using hdt.symm))
  have hf_inj : Function.Injective f := by
    intro s t hst
    exact hd_inj (mul_left_cancel₀ (hb s₀) ((hf_d s).symm.trans ((congrArg (fun u ↦ a u / b u) hst).trans (hf_d t))))
  have hdiv_mem : ∀ t, ∃ u : X, b u * b (f t) = b t := fun t ↦
    ⟨(R (s₀, t, s₀)).1, ((topRowLocal_iff a b _ _).mp ((h (s₀, t, s₀) (R (s₀, t, s₀))).mpr rfl)).2.2⟩
  have hfp_or_fq : f p = r ∨ f q = r := by
    rcases hall (f p) with h1 | h1 | h1
    · exact absurd h1 (hf_ne p)
    · rcases hall (f q) with h2 | h2 | h2
      · exfalso
        rcases hall (f r) with h3 | h3 | h3
        · exact hqr.symm (hf_inj (h3.trans h2.symm))
        · exact hpr.symm (hf_inj (h3.trans h1.symm))
        · exact hf_ne r h3
      · exact absurd h2 (hf_ne q)
      · right; exact h2
    · left; exact h1
  have hb_eq_1 : b p = 1 ∨ b r = 1 := by
    rcases hfp_or_fq with hfp | hfq
    · have hfq : f q = p := by
        rcases hall (f q) with h1 | h1 | h1
        · exact h1
        · exact absurd h1 (hf_ne q)
        · exact absurd (hf_inj (h1.trans hfp.symm)) hpq.symm
      obtain ⟨u, hu⟩ := hdiv_mem q
      rw [hfq, ← hbpq] at hu
      have hbu1 : b u = 1 := mul_right_cancel₀ (hb p) (by simpa [one_mul] using hu)
      rcases hall u with hu' | hu' | hu'
      · left; rwa [← hu']
      · left; exact hbpq.trans (hu' ▸ hbu1)
      · right; rwa [← hu']
    · have hfp : f p = q := by
        rcases hall (f p) with h1 | h1 | h1
        · exact absurd h1 (hf_ne p)
        · exact h1
        · exact absurd (hf_inj (h1.trans hfq.symm)) hpq
      obtain ⟨u, hu⟩ := hdiv_mem p
      rw [hfp, ← hbpq] at hu
      have hbu1 : b u = 1 := mul_right_cancel₀ (hb p) (by simpa [one_mul] using hu)
      rcases hall u with hu' | hu' | hu'
      · left; rwa [← hu']
      · left; exact hbpq.trans (hu' ▸ hbu1)
      · right; rwa [← hu']
  by_cases hbrp : b r = b p
  · have hωp : b p = ω := by
      rcases hall s₀ with h0 | h0 | h0
      · rw [← h0]
      · rw [hbpq, ← h0]
      · rw [← hbrp, ← h0]
    rcases hb_eq_1 with h1 | h1
    · exact hω1 (hωp.symm.trans h1)
    · exact hω1 (hωp.symm.trans (hbrp.symm.trans h1))
  · rcases hb_eq_1 with hbp1 | hbr1
    · have hbr_ne1 : b r ≠ 1 := fun h1 ↦ hbrp (h1.trans hbp1.symm)
      obtain ⟨t, ht_eq, hft⟩ : ∃ t, b t = 1 ∧ f t = r := by
        rcases hfp_or_fq with hfp | hfq
        · exact ⟨p, hbp1, hfp⟩
        · exact ⟨q, hbpq.symm.trans hbp1, hfq⟩
      obtain ⟨u, hu⟩ := hdiv_mem t
      rw [hft, ht_eq] at hu
      rcases hall u with hu' | hu' | hu'
      · rw [hu', hbp1, one_mul] at hu; exact hbr_ne1 hu
      · rw [hu', ← hbpq, hbp1, one_mul] at hu; exact hbr_ne1 hu
      · rw [hu'] at hu
        exact hbr_ne1 (by
          calc b r = b r * 1 := (mul_one _).symm
            _ = b r * (b r * b r) := by rw [hu]
            _ = b r ^ 3 := by ring
            _ = 1 := hb3 r)
    · have hbp_ne1 : b p ≠ 1 := fun h1 ↦ hbrp (hbr1.trans h1.symm)
      have hbfr : b (f r) = b p := by
        rcases hall (f r) with h1 | h1 | h1
        · rw [h1]
        · rw [h1, hbpq]
        · exact absurd h1 (hf_ne r)
      obtain ⟨u, hu⟩ := hdiv_mem r
      rw [hbfr, hbr1] at hu
      rcases hall u with hu' | hu' | hu'
      · rw [hu'] at hu
        exact hbp_ne1 (by
          calc b p = b p * 1 := (mul_one _).symm
            _ = b p * (b p * b p) := by rw [hu]
            _ = b p ^ 3 := by ring
            _ = 1 := hb3 p)
      · rw [hu', ← hbpq] at hu
        exact hbp_ne1 (by
          calc b p = b p * 1 := (mul_one _).symm
            _ = b p * (b p * b p) := by rw [hu]
            _ = b p ^ 3 := by ring
            _ = 1 := hb3 p)
      · rw [hu', hbr1, one_mul] at hu; exact hbp_ne1 hu

/-- On a 3-element carrier, every top-row rank-one family with global local iff yields a
tetrahedron map. -/
theorem topRowRankOne_isTetrahedronMap_of_card_three [Fintype X] (hcard : Fintype.card X = 3)
    (a b : X → K) (R : Triple X → Triple X)
    (h : ∀ q q', TopRowLocal a b q q' ↔ q' = R q) : IsTetrahedronMap R := by
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hb : ∀ x, b x ≠ 0 := b_ne_zero_of_nontrivial a b R h
  have ha : ∀ x, a x ≠ 0 := a_ne_zero_of_card_three hcard a b R h
  obtain ⟨x, y, z, hxy, hxz, hyz, hX⟩ := exists_three_elts hcard
  let d : X → K := fun s ↦ a s / b s
  have hd_ne : ∀ s, d s ≠ 0 := fun s ↦ div_ne_zero (ha s) (hb s)
  have hrat : ∀ s t : X, ∃ w : X, d w = b s * d t := by
    intro s t
    obtain ⟨_, h2, h3⟩ := (topRowLocal_iff a b _ _).mp ((h (s, t, s) (R (s, t, s))).mpr rfl)
    exact ⟨(R (s, t, s)).2.2, ratio_eq_of_local (hb _) (hb _) (hb t) h2 h3⟩
  -- Step 1: `d` is injective.
  have hd_inj : Function.Injective d := by
    intro s t hst
    by_contra hne
    rcases hX s with hs | hs | hs <;> rcases hX t with ht | ht | ht
    all_goals rw [hs, ht] at hst hne
    all_goals first
      | exact hne rfl
      | exact ratio_injective_of_card_three h ha hb x y z hxy hxz hyz hX hst
      | exact ratio_injective_of_card_three h ha hb y x z hxy.symm hyz hxz
          (fun w ↦ by rcases hX w with h1 | h1 | h1 <;> tauto) hst
      | exact ratio_injective_of_card_three h ha hb x z y hxz hxy hyz.symm
          (fun w ↦ by rcases hX w with h1 | h1 | h1 <;> tauto) hst
      | exact ratio_injective_of_card_three h ha hb z x y hxz.symm hyz.symm hxy
          (fun w ↦ by rcases hX w with h1 | h1 | h1 <;> tauto) hst
      | exact ratio_injective_of_card_three h ha hb y z x hyz hxy.symm hxz.symm
          (fun w ↦ by rcases hX w with h1 | h1 | h1 <;> tauto) hst
      | exact ratio_injective_of_card_three h ha hb z y x hyz.symm hxz.symm hxy.symm
          (fun w ↦ by rcases hX w with h1 | h1 | h1 <;> tauto) hst
  -- Step 2: `b s ^ 3 = 1` for all `s`.
  have hb3 : ∀ s : X, b s ^ 3 = 1 := by
    intro s
    obtain ⟨wx, hwx⟩ := hrat s x
    obtain ⟨wy, hwy⟩ := hrat s y
    obtain ⟨wz, hwz⟩ := hrat s z
    have hprod : d wx * d wy * d wz = b s ^ 3 * (d x * d y * d z) := by
      rw [hwx, hwy, hwz]; ring
    have hne_xy : wx ≠ wy := fun heq ↦ hxy (hd_inj (mul_left_cancel₀ (hb s) (hwx.symm.trans (heq ▸ hwy))))
    have hne_xz : wx ≠ wz := fun heq ↦ hxz (hd_inj (mul_left_cancel₀ (hb s) (hwx.symm.trans (heq ▸ hwz))))
    have hne_yz : wy ≠ wz := fun heq ↦ hyz (hd_inj (mul_left_cancel₀ (hb s) (hwy.symm.trans (heq ▸ hwz))))
    have hperm : d wx * d wy * d wz = d x * d y * d z := by
      rcases hX wx with h1 | h1 | h1 <;>
        rcases hX wy with h2 | h2 | h2 <;>
        rcases hX wz with h3 | h3 | h3
      all_goals rw [h1, h2] at hne_xy
      all_goals rw [h1, h3] at hne_xz
      all_goals rw [h2, h3] at hne_yz
      all_goals rw [h1, h2, h3]
      all_goals first | exact absurd rfl hne_xy | exact absurd rfl hne_xz | exact absurd rfl hne_yz | ring
    rw [hperm] at hprod
    exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (hd_ne x) (hd_ne y)) (hd_ne z))
      (by simpa [one_mul] using hprod.symm)
  -- Step 3: primitive cube root `ω = b s₀`.
  have hex_ω : ∃ s₀ : X, b s₀ ≠ 1 := by
    by_contra hno; push Not at hno
    exact not_b_const_one a b R h hno
  obtain ⟨s₀, hs₀⟩ := hex_ω
  set ω := b s₀
  have hω3 : ω ^ 3 = 1 := hb3 s₀
  have hω1 : ω ≠ 1 := hs₀
  have hcube_cases : ∀ t : K, t ^ 3 = 1 → t = 1 ∨ t = ω ∨ t = ω ^ 2 := by
    intro t ht
    have hsum : 1 + ω + ω ^ 2 = 0 := by
      have h0 : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by linear_combination hω3
      exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hω1)
    have hfac : (t - 1) * (t - ω) * (t - ω ^ 2) = 0 := by
      linear_combination ht - (t ^ 2 - t) * hsum + (t - 1) * hω3
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · left; exact sub_eq_zero.mp h1
      · right; left; exact sub_eq_zero.mp h2
    · right; right; exact sub_eq_zero.mp h3
  -- Step 4: `b` is injective.
  have hb_inj : Function.Injective b := by
    intro s t hst
    by_contra hne
    rcases hX s with hs | hs | hs <;> rcases hX t with ht | ht | ht
    all_goals rw [hs, ht] at hst hne
    all_goals first
      | exact hne rfl
      | exact b_injective_of_card_three h hb hd_ne hd_inj hb3 hω1 x y z hxy hxz hyz hX hst
      | exact b_injective_of_card_three h hb hd_ne hd_inj hb3 hω1 y x z hxy.symm hyz hxz
          (fun w ↦ by rcases hX w with h1 | h1 | h1 <;> tauto) hst
      | exact b_injective_of_card_three h hb hd_ne hd_inj hb3 hω1 x z y hxz hxy hyz.symm
          (fun w ↦ by rcases hX w with h1 | h1 | h1 <;> tauto) hst
      | exact b_injective_of_card_three h hb hd_ne hd_inj hb3 hω1 z x y hxz.symm hyz.symm hxy
          (fun w ↦ by rcases hX w with h1 | h1 | h1 <;> tauto) hst
      | exact b_injective_of_card_three h hb hd_ne hd_inj hb3 hω1 y z x hyz hxy.symm hxz.symm
          (fun w ↦ by rcases hX w with h1 | h1 | h1 <;> tauto) hst
      | exact b_injective_of_card_three h hb hd_ne hd_inj hb3 hω1 z y x hyz.symm hxz.symm hxy.symm
          (fun w ↦ by rcases hX w with h1 | h1 | h1 <;> tauto) hst
  -- Step 5: classify the orthomorphism on `{1, ω, ω ^ 2}` and reduce to `RankOneMonomialLaxFolklore`.
  have hω21 : ω ^ 2 ≠ 1 := by
    intro h2
    exact hω1 (by
      calc ω = ω * 1 := (mul_one _).symm
        _ = ω * ω ^ 2 := by rw [h2]
        _ = ω ^ 3 := by ring
        _ = 1 := hω3)
  have hω2ω : ω ^ 2 ≠ ω := by
    intro h2; exact hω1 (mul_left_cancel₀ (hb s₀) (by simpa [sq] using h2))
  obtain ⟨e0, e1, e2, he0, he1, he2⟩ : ∃ e0 e1 e2 : X, b e0 = 1 ∧ b e1 = ω ∧ b e2 = ω ^ 2 := by
    have hbx := hcube_cases (b x) (hb3 x)
    have hby := hcube_cases (b y) (hb3 y)
    have hbz := hcube_cases (b z) (hb3 z)
    have hne1 : b x ≠ b y := fun h' ↦ hxy (hb_inj h')
    have hne2 : b x ≠ b z := fun h' ↦ hxz (hb_inj h')
    have hne3 : b y ≠ b z := fun h' ↦ hyz (hb_inj h')
    rcases hbx with hx' | hx' | hx' <;> rcases hby with hy' | hy' | hy' <;> rcases hbz with hz' | hz' | hz'
    all_goals first
      | exact absurd (hx'.trans hy'.symm) hne1
      | exact absurd (hx'.trans hz'.symm) hne2
      | exact absurd (hy'.trans hz'.symm) hne3
      | exact ⟨x, y, z, hx', hy', hz'⟩
      | exact ⟨x, z, y, hx', hz', hy'⟩
      | exact ⟨y, x, z, hy', hx', hz'⟩
      | exact ⟨y, z, x, hy', hz', hx'⟩
      | exact ⟨z, x, y, hz', hx', hy'⟩
      | exact ⟨z, y, x, hz', hy', hx'⟩
  have h01 : e0 ≠ e1 := fun heq ↦ hω1 (he1.symm.trans (heq ▸ he0))
  have hE : ∀ s : X, s = e0 ∨ s = e1 ∨ s = e2 := by
    intro s
    rcases hcube_cases (b s) (hb3 s) with h1 | h2 | h3
    · left; exact hb_inj (h1.trans he0.symm)
    · right; left; exact hb_inj (h2.trans he1.symm)
    · right; right; exact hb_inj (h3.trans he2.symm)
  have hd_coset : (d e1 = ω * d e0 ∧ d e2 = ω ^ 2 * d e0) ∨
      (d e1 = ω ^ 2 * d e0 ∧ d e2 = ω * d e0) := by
    obtain ⟨w1, hw1⟩ := hrat e1 e0
    obtain ⟨w2, hw2⟩ := hrat e2 e0
    rw [he1] at hw1; rw [he2] at hw2
    rcases hE w1 with h1 | h1 | h1
    · exfalso; rw [h1] at hw1
      exact hω1 (mul_right_cancel₀ (hd_ne e0) (by simpa [one_mul] using hw1.symm))
    · rw [h1] at hw1
      left
      refine ⟨hw1, ?_⟩
      rcases hE w2 with h2 | h2 | h2
      · exfalso; rw [h2] at hw2
        exact hω21 (mul_right_cancel₀ (hd_ne e0) (by simpa [one_mul] using hw2.symm))
      · exfalso; rw [h2] at hw2
        exact hω2ω (mul_right_cancel₀ (hd_ne e0) (hw2.symm.trans hw1))
      · rwa [h2] at hw2
    · rw [h1] at hw1
      right
      refine ⟨?_, hw1⟩
      rcases hE w2 with h2 | h2 | h2
      · exfalso; rw [h2] at hw2
        exact hω21 (mul_right_cancel₀ (hd_ne e0) (by simpa [one_mul] using hw2.symm))
      · rwa [h2] at hw2
      · exfalso; rw [h2] at hw2
        exact hω2ω (mul_right_cancel₀ (hd_ne e0) (hw2.symm.trans hw1))
  rcases hd_coset with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
  · have ha_formula : ∀ s : X, a s = d e0 * b s ^ 2 := by
      intro s
      have has : a s = d s * b s := by dsimp only [d]; field_simp [hb s]
      rw [has]
      rcases hE s with hs | hs | hs
      · rw [hs, he0]; ring
      · rw [hs, hd1, he1]; ring
      · rw [hs, hd2, he2]; ring
    let c : X → Kˣ := fun s ↦ Units.mk0 (b s) (hb s)
    apply TrackT.LowerTriangularLaxFolklore.tetrahedron_of_injective_label c R
      TrackT.RankOneMonomialLaxFolklore.groupMap
    · intro s t hst
      exact hb_inj (congrArg Units.val hst)
    · intro q
      obtain ⟨h1, h2, h3⟩ := (topRowLocal_iff a b _ _).mp ((h q (R q)).mpr rfl)
      rw [ha_formula, ha_formula, ha_formula, ha_formula] at h1
      rw [ha_formula, ha_formula] at h2
      have hde0 := hd_ne e0
      have hw_val : b (R q).2.2 = b q.1 * b q.2.1 := by
        have h2' : b (R q).1 * b (R q).2.2 ^ 2 = b q.1 * b q.2.1 ^ 2 :=
          mul_left_cancel₀ hde0 (by linear_combination h2)
        apply mul_left_cancel₀ (hb q.2.1)
        linear_combination h2' - b (R q).2.2 * h3
      have hu_val : b (R q).1 = (b q.1)⁻¹ := by
        have hbx := hb q.1
        rw [hw_val] at h3
        apply mul_right_cancel₀ hbx
        rw [inv_mul_cancel₀ hbx]
        apply mul_right_cancel₀ (hb q.2.1)
        simpa [mul_assoc, one_mul] using h3
      have hv_val : b (R q).2.1 = b q.1 ^ 2 * b q.2.1 := by
        have h1' : b (R q).1 ^ 2 * b (R q).2.1 ^ 2 = b q.1 ^ 2 * b q.2.1 ^ 2 :=
          mul_left_cancel₀ (mul_ne_zero hde0 hde0) (by linear_combination h1)
        have hbx := hb q.1
        have hsq : b (R q).2.1 ^ 2 = (b q.1 ^ 2 * b q.2.1) ^ 2 := by
          rw [hu_val] at h1'
          calc
            b (R q).2.1 ^ 2 = b q.1 ^ 2 * ((b q.1)⁻¹ ^ 2 * b (R q).2.1 ^ 2) := by field_simp [hbx]
            _ = b q.1 ^ 2 * (b q.1 ^ 2 * b q.2.1 ^ 2) := by rw [h1']
            _ = (b q.1 ^ 2 * b q.2.1) ^ 2 := by ring
        have ht3 : b (R q).2.1 ^ 3 = 1 := hb3 _
        have hs3 : (b q.1 ^ 2 * b q.2.1) ^ 3 = 1 := by
          calc (b q.1 ^ 2 * b q.2.1) ^ 3 = (b q.1 ^ 3) ^ 2 * b q.2.1 ^ 3 := by ring
            _ = 1 := by rw [hb3, hb3]; ring
        have hne_s : b q.1 ^ 2 * b q.2.1 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hbx) (hb q.2.1)
        have hne_t : b (R q).2.1 ≠ 0 := hb _
        calc
          b (R q).2.1 = b (R q).2.1 ^ 3 / b (R q).2.1 ^ 2 := by field_simp [hne_t]
          _ = 1 / (b q.1 ^ 2 * b q.2.1) ^ 2 := by rw [ht3, hsq]
          _ = (b q.1 ^ 2 * b q.2.1) ^ 3 / (b q.1 ^ 2 * b q.2.1) ^ 2 := by rw [hs3]
          _ = b q.1 ^ 2 * b q.2.1 := by field_simp [hne_s]
      exact Prod.ext (Units.ext hu_val) (Prod.ext (Units.ext hv_val) (Units.ext hw_val))
    · exact TrackT.RankOneMonomialLaxFolklore.isTetrahedronMap_groupMap
  · exfalso
    have ha_const : ∀ s : X, a s = d e0 := by
      intro s
      have has : a s = d s * b s := by dsimp only [d]; field_simp [hb s]
      rw [has]
      rcases hE s with hs | hs | hs
      · rw [hs, he0, mul_one]
      · rw [hs, hd1, he1]
        calc ω ^ 2 * d e0 * ω = ω ^ 3 * d e0 := by ring
          _ = d e0 := by rw [hω3, one_mul]
      · rw [hs, hd2, he2]
        calc ω * d e0 * ω ^ 2 = ω ^ 3 * d e0 := by ring
          _ = d e0 := by rw [hω3, one_mul]
    obtain ⟨_, h2, h3⟩ := (topRowLocal_iff a b _ _).mp ((h (e0, e0, e0) (R (e0, e0, e0))).mpr rfl)
    have hsol0 : TopRowLocal a b (e0, e0, e0) ((R (e0, e0, e0)).1, e0, (R (e0, e0, e0)).2.2) := by
      rw [topRowLocal_iff]; exact ⟨by simp [ha_const], h2, h3⟩
    have hsol1 : TopRowLocal a b (e0, e0, e0) ((R (e0, e0, e0)).1, e1, (R (e0, e0, e0)).2.2) := by
      rw [topRowLocal_iff]; exact ⟨by simp [ha_const], h2, h3⟩
    exact h01 (congrArg (fun t : Triple X ↦ t.2.1)
      (((h _ _).mp hsol0).trans ((h _ _).mp hsol1).symm))

/-- Main sharp lower-bound theorem: over every field `K` and every finite carrier `X` of
cardinality `≤ 3`, any top-row rank-one Lax family satisfying the literal global local iff
produces a tetrahedron map. -/
theorem topRowRankOne_isTetrahedronMap_of_card_le_three [Fintype X] (hcard : Fintype.card X ≤ 3)
    (a b : X → K) (R : Triple X → Triple X)
    (h : ∀ q q' : Triple X,
      emb12 (topRow (a q'.1) (b q'.1)) * emb13 (topRow (a q'.2.1) (b q'.2.1)) *
          emb23 (topRow (a q'.2.2) (b q'.2.2)) =
        emb23 (topRow (a q.2.2) (b q.2.2)) * emb13 (topRow (a q.2.1) (b q.2.1)) *
          emb12 (topRow (a q.1) (b q.1)) ↔ q' = R q) : IsTetrahedronMap R := by
  have hle : Fintype.card X ≤ 1 ∨ Fintype.card X = 2 ∨ Fintype.card X = 3 := by omega
  rcases hle with h1 | h2 | h3
  · have : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp h1
    intro _; exact Subsingleton.elim _ _
  · exact (not_topRowLocal_card_two h2 a b R h).elim
  · exact topRowRankOne_isTetrahedronMap_of_card_three h3 a b R h

end General

end IntegrableSystems.Simplex.OP7Smallest.TopRowRankOneLowerBound
