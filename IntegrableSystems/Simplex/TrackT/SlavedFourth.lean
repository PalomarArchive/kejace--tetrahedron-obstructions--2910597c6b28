module

public import IntegrableSystems.Simplex.TrackT.LocalTetrahedronSelectedAB
public import IntegrableSystems.Simplex.TrackT.LocalTetrahedronSelected

/-!
# Conjecture F-BC: the selected B and C maps have no slaved fourth coordinate

The candidate predicate of `docs/conjectures/simplex.md` section 4, in fixed coordinates. An input coordinate `j` of the fourth
factor is *passive* if changing it alone never changes the first three output factors, and *active* if changing it alone can
change the fourth output factor. The map is slaved at `j` if both hold.

The selected A map is slaved at its first coordinate (positive control). The selected B and C maps are slaved at no
coordinate, for every field and on every domain, so in particular on their stated regular charts.

This concerns the displayed coordinates only. It says nothing after a birational change of variables, and it does not show that
no other realization of these maps is block-diagonal. It does not address F-ORIGIN.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.Slaving

open LocalTetrahedron3x3.Selected

variable {K : Type*} [Field K] {d : ℕ}

/-- Two inputs differ at most in coordinate `j` of the fourth factor. Project-local: def:slaved_fourth. -/
def DiffersOnlyAt (j : Fin d) (q q' : Quadruple (Fin d → K)) : Prop :=
  q'.1 = q.1 ∧ q'.2.1 = q.2.1 ∧ q'.2.2.1 = q.2.2.1 ∧ ∀ l, l ≠ j → q'.2.2.2 l = q.2.2.2 l

/-- Changing coordinate `j` of the fourth input never changes the first three outputs. Project-local: def:slaved_fourth. -/
def Passive (S : Quadruple (Fin d → K) → Quadruple (Fin d → K)) (D : Set (Quadruple (Fin d → K))) (j : Fin d) : Prop :=
  ∀ q ∈ D, ∀ q' ∈ D, DiffersOnlyAt j q q' → (S q').1 = (S q).1 ∧ (S q').2.1 = (S q).2.1 ∧ (S q').2.2.1 = (S q).2.2.1

/-- Changing coordinate `j` of the fourth input can change the fourth output. Project-local: def:slaved_fourth. -/
def Active (S : Quadruple (Fin d → K) → Quadruple (Fin d → K)) (D : Set (Quadruple (Fin d → K))) (j : Fin d) : Prop :=
  ∃ q ∈ D, ∃ q' ∈ D, DiffersOnlyAt j q q' ∧ (S q').2.2.2 ≠ (S q).2.2.2

/-- The candidate slaving predicate. Project-local: def:slaved_fourth. -/
def SlavedFourth (S : Quadruple (Fin d → K) → Quadruple (Fin d → K)) (D : Set (Quadruple (Fin d → K))) : Prop :=
  ∃ j, Passive S D j ∧ Active S D j

/-- The regular domain of the selected A and B maps. -/
def abDomain : Set (Quadruple (Fin 5 → K)) := {q | ABRegular q.1 q.2.1 q.2.2.1}

/-- The regular domain of the selected C map. -/
def cDomain : Set (Quadruple (Fin 4 → K)) := {q | CRegular q.1 q.2.1 q.2.2.1 q.2.2.2}

/-- A regular coefficient vector for the A and B charts, over any field. -/
def e₀ : Fin 5 → K := ![1, 0, 0, 1, 1]

theorem abRegular_e₀ : ABRegular (e₀ : Fin 5 → K) e₀ e₀ := by
  simp [ABRegular, abDet, abDenom, e₀]

/-- **Positive control**: the selected A map is slaved at its first coordinate. Project-local: thm:slaved_a. -/
theorem slavedFourth_selectedA : SlavedFourth (selectedA (K := K)) abDomain := by
  refine ⟨0, ?_, (e₀, e₀, e₀, 0), abRegular_e₀, (e₀, e₀, e₀, ![1, 0, 0, 0, 0]), abRegular_e₀, ?_, ?_⟩
  · rintro ⟨x, y, z, t⟩ _ ⟨x', y', z', t'⟩ _ ⟨rfl, rfl, rfl, _⟩
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨rfl, rfl, rfl, fun l hl => ?_⟩
    fin_cases l
    · exact absurd rfl hl
    all_goals rfl
  · intro h
    have := congrFun h 0
    simp [selectedA, aFourth] at this

/-- **The selected B map is not slaved**, on any domain and over any field. Its fourth output ignores the fourth input.
Project-local: thm:slaved_b. -/
theorem not_slavedFourth_selectedB (D : Set (Quadruple (Fin 5 → K))) : ¬ SlavedFourth (selectedB (K := K)) D := by
  rintro ⟨j, -, ⟨x, y, z, t⟩, -, ⟨x', y', z', t'⟩, -, ⟨rfl, rfl, rfl, -⟩, hne⟩
  exact hne rfl

theorem cR_eq_of {x y z t t' : Fin 4 → K} (hd : cDenom x y z t' = cDenom x y z t)
    (h1 : t' 1 * x 3 = t 1 * x 3) : cR x y z t' = cR x y z t := by
  ext l
  fin_cases l <;> simp [cR, hd, h1]

/-- **The selected C map is not slaved**, on any domain and over any field. Its fourth output depends on the fourth input only
through `t₂ x₄` and the denominator `Δ`, and passivity of the second output freezes `Δ`. Project-local: thm:slaved_c. -/
theorem not_slavedFourth_selectedC (D : Set (Quadruple (Fin 4 → K))) : ¬ SlavedFourth (selectedC (K := K)) D := by
  rintro ⟨j, hpass, ⟨x, y, z, t⟩, hq, ⟨x', y', z', t'⟩, hq', ⟨hx, hy, hz, ht⟩, hne⟩
  simp only at hx hy hz ht
  subst hx hy hz
  have hΔ : cDenom x' y' z' t' = cDenom x' y' z' t := by
    fin_cases j
    · simp [cDenom, ht 1 (by decide), ht 2 (by decide)]
    · have h := (hpass _ hq _ hq' ⟨rfl, rfl, rfl, ht⟩).2.1
      exact congrFun h 3
    · have h := (hpass _ hq _ hq' ⟨rfl, rfl, rfl, ht⟩).2.1
      exact congrFun h 3
    · simp [cDenom, ht 1 (by decide), ht 2 (by decide)]
  have h1 : t' 1 * x' 3 = t 1 * x' 3 := by
    by_cases hj : j = 1
    · have h2 : t' 2 = t 2 := ht 2 (by rw [hj]; decide)
      simp only [cDenom, h2] at hΔ
      exact add_right_cancel hΔ
    · rw [ht 1 (Ne.symm hj)]
  exact hne (cR_eq_of hΔ h1)

/-- **F-BC**, in the fixed displayed coordinates, on the stated regular charts, over every field.
Project-local: thm:f_bc. -/
theorem f_bc : ¬ SlavedFourth (selectedB (K := K)) abDomain ∧ ¬ SlavedFourth (selectedC (K := K)) cDomain :=
  ⟨not_slavedFourth_selectedB _, not_slavedFourth_selectedC _⟩

/-- The regular chart of C is nonempty over every field, so `f_bc` is not vacuous for it. -/
theorem cDomain_nonempty : (cDomain : Set (Quadruple (Fin 4 → K))).Nonempty :=
  ⟨(![0, 0, 1, 1], 0, 0, ![1, 1, 0, 0]), by simp [cDomain, CRegular, cDenom]⟩

/-- The regular chart of B is nonempty over every field. -/
theorem abDomain_nonempty : (abDomain : Set (Quadruple (Fin 5 → K))).Nonempty :=
  ⟨(e₀, e₀, e₀, 0), abRegular_e₀⟩

/-! ## The strong reading

The first three factors form a closed subsystem: they are independent of the whole fourth input, and some coordinate of the fourth
input can change the fourth output. The owner asked (2026-11-09) that both this reading and the single-coordinate reading above be
pursued, as separate statements. The strong reading implies the weak one, so a positive result is stronger under the strong reading and a
negative result is stronger under the weak one. -/

/-- The first three outputs do not depend on the fourth input at all. Project-local: def:strongly_slaved. -/
def ClosedFirstThree (S : Quadruple (Fin d → K) → Quadruple (Fin d → K)) (D : Set (Quadruple (Fin d → K))) : Prop :=
  ∀ q ∈ D, ∀ q' ∈ D, q'.1 = q.1 → q'.2.1 = q.2.1 → q'.2.2.1 = q.2.2.1 →
    (S q').1 = (S q).1 ∧ (S q').2.1 = (S q).2.1 ∧ (S q').2.2.1 = (S q).2.2.1

/-- The strong slaving predicate: a closed three-factor subsystem and an active fourth-input coordinate.
Project-local: def:strongly_slaved. -/
def StronglySlavedFourth (S : Quadruple (Fin d → K) → Quadruple (Fin d → K)) (D : Set (Quadruple (Fin d → K))) : Prop :=
  ClosedFirstThree S D ∧ ∃ j, Active S D j

/-- The stronger predicate implies the single-coordinate one. Project-local: def:strongly_slaved. -/
theorem StronglySlavedFourth.slavedFourth {S : Quadruple (Fin d → K) → Quadruple (Fin d → K)}
    {D : Set (Quadruple (Fin d → K))} (h : StronglySlavedFourth S D) : SlavedFourth S D := by
  obtain ⟨hc, j, ha⟩ := h
  exact ⟨j, fun q hq q' hq' hd => hc q hq q' hq' hd.1 hd.2.1 hd.2.2.1, ha⟩

/-- The selected A map is strongly slaved. Project-local: thm:strong_a. -/
theorem stronglySlavedFourth_selectedA : StronglySlavedFourth (selectedA (K := K)) abDomain := by
  obtain ⟨j, -, ha⟩ := slavedFourth_selectedA (K := K)
  refine ⟨?_, j, ha⟩
  rintro ⟨x, y, z, t⟩ _ ⟨x', y', z', t'⟩ _ rfl rfl rfl
  exact ⟨rfl, rfl, rfl⟩

/-- The first three outputs of B are not a closed subsystem on its chart: `t₅` reaches the third output.
Project-local: thm:strong_bc. -/
theorem not_closedFirstThree_selectedB : ¬ ClosedFirstThree (selectedB (K := K)) abDomain := by
  intro h
  have := (h (e₀, e₀, e₀, 0) abRegular_e₀ (e₀, e₀, e₀, ![0, 0, 0, 0, 1]) abRegular_e₀ rfl rfl rfl).2.2
  have h4 := congrFun this 4
  simp [selectedB, abW, e₀] at h4

/-- The first three outputs of C are not a closed subsystem on its chart: `t₃` reaches the third output.
Project-local: thm:strong_bc. -/
theorem not_closedFirstThree_selectedC : ¬ ClosedFirstThree (selectedC (K := K)) cDomain := by
  intro h
  have := (h (![0, 0, 1, 1], ![0, 0, 1, 0], 0, ![1, 1, 0, 0]) (by simp [cDomain, CRegular, cDenom])
    (![0, 0, 1, 1], ![0, 0, 1, 0], 0, ![1, 1, 1, 0]) (by simp [cDomain, CRegular, cDenom]) rfl rfl rfl).2.2
  have h2 := congrFun this 2
  simp [selectedC, cW] at h2

/-- **F-BC under the strong reading**, in the displayed coordinates, over every field. It also follows from `f_bc`.
Project-local: thm:strong_bc. -/
theorem f_bc_strong : ¬ StronglySlavedFourth (selectedB (K := K)) abDomain ∧
    ¬ StronglySlavedFourth (selectedC (K := K)) cDomain :=
  ⟨fun h => not_closedFirstThree_selectedB h.1, fun h => not_closedFirstThree_selectedC h.1⟩

/-- A map that is slaved in the weak sense only: `t₀` drives the fourth output, while `t₁` reaches the first output. -/
def weakOnly (q : Quadruple (Fin 2 → K)) : Quadruple (Fin 2 → K) :=
  (![q.2.2.2 1, 0], 0, 0, ![q.2.2.2 0, 0])

/-- **The two readings differ**: `weakOnly` is slaved in the weak sense and not in the strong sense. Project-local: thm:slaved_separation. -/
theorem weakOnly_separates :
    SlavedFourth (weakOnly (K := K)) Set.univ ∧ ¬ StronglySlavedFourth (weakOnly (K := K)) Set.univ := by
  constructor
  · refine ⟨0, ?_, (0, 0, 0, 0), trivial, (0, 0, 0, ![1, 0]), trivial, ?_, ?_⟩
    · rintro ⟨x, y, z, t⟩ _ ⟨x', y', z', t'⟩ _ ⟨-, -, -, ht⟩
      have h1 : t' 1 = t 1 := ht 1 (by decide)
      simp [weakOnly, h1]
    · refine ⟨rfl, rfl, rfl, fun l hl => ?_⟩
      fin_cases l
      · exact absurd rfl hl
      · rfl
    · intro h
      have := congrFun h 0
      simp [weakOnly] at this
  · rintro ⟨hc, -⟩
    have := (hc (0, 0, 0, 0) trivial (0, 0, 0, ![0, 1]) trivial rfl rfl rfl).1
    have h0 := congrFun this 0
    simp [weakOnly] at h0

/-- Negative control: a map constant in the fourth output is never slaved. -/
theorem not_slavedFourth_of_fourth_const (S : Quadruple (Fin d → K) → Quadruple (Fin d → K))
    (D : Set (Quadruple (Fin d → K))) (c : Fin d → K) (h : ∀ q, (S q).2.2.2 = c) : ¬ SlavedFourth S D := by
  rintro ⟨j, -, q, -, q', -, -, hne⟩
  exact hne (by rw [h, h])

end IntegrableSystems.Simplex.TrackT.Slaving
