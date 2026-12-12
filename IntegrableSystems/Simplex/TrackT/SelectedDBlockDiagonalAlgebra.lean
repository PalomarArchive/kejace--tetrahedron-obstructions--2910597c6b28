module

public import IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3

/-!
# Scalar constraints for the three-label shape-A obstruction

These are the literal shape-A correspondences for the finite restriction of
the selected D map. All arguments take place over an arbitrary coefficient
field; neither a matrix unit nor a characteristic restriction is assumed.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.SelectedDBlockDiagonal

open LocalTetrahedron3x3

variable {E : Type*} [Field E]

/-- The exact finite restriction of the shape-A local equations for selected D. -/
def Obeys (f : Fin 3 → Fin 5 → E) : Prop :=
  ∀ x y z t : Fin 3, y ≠ 0 →
    CorrA (f x) (f y) (f z) (f t) (f x)
      (f (if x = 2 ∧ z = 2 then 2 else 1))
      (f (if x = 0 ∧ t = 2 then 1 else t)) (f t)

/-- Two cross-square equalities force equality, including in characteristic two. -/
theorem eq_of_cross_squares (a b : E) (ha : a * a = a * b) (hb : b * b = b * a) :
    a = b := by
  apply sub_eq_zero.mp
  apply mul_self_eq_zero.mp
  linear_combination ha + hb

/-- Four of the five shape-A entries agree on the two labels of the erased line. -/
theorem erased_coordinates (f : Fin 3 → Fin 5 → E) (h : Obeys f) :
    f 1 0 = f 2 0 ∧ f 1 1 = f 2 1 ∧ f 1 3 = f 2 3 ∧ f 1 4 = f 2 4 := by
  rcases h 1 2 1 1 (by decide) with ⟨ha1, _, hb2, _, _, _, _, _, _, _, hd1, _, _, _⟩
  rcases h 2 1 2 2 (by decide) with ⟨ha2, _, _, _, _, _, _, _, _, _, hd2, _, _, _⟩
  rcases h 1 1 1 1 (by decide) with ⟨_, _, hb1, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases h 1 1 1 2 (by decide) with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, he2⟩
  rcases h 1 1 2 1 (by decide) with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, he1⟩
  refine ⟨eq_of_cross_squares _ _ ha1 ha2, hb1.symm.trans hb2, ?_,
    eq_of_cross_squares _ _ he1 he2⟩
  exact eq_of_cross_squares _ _ (by simpa [mul_comm] using hd1)
    (by simpa [mul_comm] using hd2)

/-- Separating the erased line forces the lower-right block entry to vanish at all three labels. -/
theorem diagonal_zero_of_separated (f : Fin 3 → Fin 5 → E) (h : Obeys f)
    (hc : f 1 2 ≠ f 2 2) : f 0 3 = 0 ∧ f 1 3 = 0 ∧ f 2 3 = 0 := by
  rcases h 1 1 1 1 (by decide) with ⟨_, _, _, _, _, _, _, _, _, h1, _, _, _, _⟩
  rcases h 1 1 1 2 (by decide) with ⟨_, _, _, _, _, _, _, _, _, h2, _, _, _, _⟩
  have hd1 : f 1 3 = 0 := by
    by_contra hd
    exact hc (mul_left_cancel₀ hd (h1.trans h2.symm))
  have hd2 : f 2 3 = 0 := (erased_coordinates f h).2.2.1.symm.trans hd1
  rcases h 0 1 1 1 (by decide) with ⟨_, _, _, _, _, _, _, _, _, h01, _, _, _, _⟩
  rcases h 0 1 2 1 (by decide) with ⟨_, _, _, _, _, _, _, _, _, h02, _, _, _, _⟩
  simp only [hd1, hd2, mul_zero, add_zero] at h01 h02
  refine ⟨?_, hd1, hd2⟩
  by_contra hd
  exact hc (mul_left_cancel₀ hd (h01.symm.trans h02))

/-- In the separated branch the lower-left entries are exactly zero, zero and one. -/
theorem lower_entries_of_separated (f : Fin 3 → Fin 5 → E) (h : Obeys f)
    (hc : f 1 2 ≠ f 2 2) : f 0 2 = 0 ∧ f 1 2 = 0 ∧ f 2 2 = 1 := by
  obtain ⟨_, hd1, hd2⟩ := diagonal_zero_of_separated f h hc
  rcases h 1 1 1 1 (by decide) with ⟨_, _, _, _, _, _, _, _, h11, _, _, _, _, _⟩
  rcases h 1 1 2 1 (by decide) with ⟨_, _, _, _, _, _, _, _, h12, _, _, _, _, _⟩
  rcases h 2 1 2 1 (by decide) with ⟨_, _, _, _, _, _, _, _, h22, _, _, _, _, _⟩
  simp only [hd1, hd2, mul_zero, add_zero] at h11 h12 h22
  have hc1 : f 1 2 = 0 := by
    by_contra hn
    exact hc (mul_left_cancel₀ hn (h11.symm.trans h12))
  have hn2 : f 2 2 ≠ 0 := fun hz ↦ hc (hc1.trans hz.symm)
  have hc2 : f 2 2 = 1 := by
    apply mul_left_cancel₀ hn2
    simpa using h22.symm
  rcases h 0 1 2 1 (by decide) with ⟨_, _, _, _, _, _, _, _, h02, _, _, _, _, _⟩
  refine ⟨?_, hc1, hc2⟩
  simpa [hc1, hc2, hd2] using h02.symm

/-- The finite shape-A constraints always identify one of two fixed pairs of labels. -/
theorem collision (f : Fin 3 → Fin 5 → E) (h : Obeys f) : f 1 = f 2 ∨ f 0 = f 1 := by
  obtain ⟨ha, hb, hd, he⟩ := erased_coordinates f h
  by_cases hc : f 1 2 = f 2 2
  · left
    funext i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact he
  · right
    obtain ⟨hd0, hd1, hd2⟩ := diagonal_zero_of_separated f h hc
    obtain ⟨hc0, hc1, hc2⟩ := lower_entries_of_separated f h hc
    rcases h 2 1 1 2 (by decide) with ⟨_, _, _, _, hbb, _, _, _, _, _, _, _, _, _⟩
    have hb1 : f 1 1 = 0 := by simpa [hd2, hc1, hc2] using hbb
    rcases h 0 1 1 0 (by decide) with ⟨_, _, hb00, _, _, _, _, _, _, _, _, _, _, _⟩
    have hb0 : f 0 1 = 0 := mul_self_eq_zero.mp (by simpa [hb1] using hb00)
    rcases h 2 1 0 1 (by decide) with ⟨_, _, _, ha01, _, _, _, _, _, _, _, _, _, _⟩
    have ha0 : f 0 0 = f 1 0 := by simpa [hc1, hc2] using ha01.symm
    rcases h 1 1 1 0 (by decide) with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, he0⟩
    rcases h 1 1 0 1 (by decide) with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, he1⟩
    have he01 : f 0 4 = f 1 4 := eq_of_cross_squares _ _ he0 he1
    funext i
    fin_cases i
    · exact ha0
    · exact hb0.trans hb1.symm
    · exact hc0.trans hc1.symm
    · exact hd0.trans hd1.symm
    · exact he01

end IntegrableSystems.Simplex.TrackT.SelectedDBlockDiagonal
