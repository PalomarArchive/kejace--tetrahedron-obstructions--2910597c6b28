module

public import IntegrableSystems.Simplex.TGL2CharP.Basic

/-!
# Transporting a rational computation to a field of any characteristic

Let `K` be a field. A rational number is *good for `K`* when its denominator is nonzero in `K`.
The good rationals form a subring `goodSubring K` of `ℚ`, and `Rat.cast` restricted to it is a
ring homomorphism `goodCast K` to `K`. So a polynomial identity between good rationals holds
for their images in `K`, and a good rational whose inverse is good has a nonzero image.

This is how one rational witness of a tetrahedron discrepancy serves every characteristic `p`
that divides no denominator occurring in it (`goodOf_dvd_pow`: denominators dividing a power of
`N` when `N ≠ 0` in `K`; `goodOf_not_dvd`: denominators prime to `p` in characteristic `p`).

The second half is family-independent bookkeeping for the two tetrahedron paths: a label map
`m : X → Y` that intertwines two local maps on the eight inputs of the paths carries paths to
paths (`onTriple_comp`).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2CharP

open IntegrableSystems.Simplex.RefactorizationPrinciple

section Good

variable (K : Type*) [Field K]

/-- A rational number whose denominator is nonzero in `K`. -/
def Good (x : ℚ) : Prop := ((x.den : ℕ) : K) ≠ 0

variable {K}

theorem natCast_ne_zero_of_dvd {d m : ℕ} (h : d ∣ m) (hm : (m : K) ≠ 0) : (d : K) ≠ 0 := by
  obtain ⟨e, rfl⟩ := h
  push_cast at hm
  exact left_ne_zero_of_mul hm

/-- Denominators dividing a power of `N` are good when `N ≠ 0` in `K`. -/
theorem goodOf_dvd_pow {N k : ℕ} (hN : (N : K) ≠ 0) {x : ℚ} (h : x.den ∣ N ^ k) : Good K x :=
  natCast_ne_zero_of_dvd h (by push_cast; exact pow_ne_zero k hN)

/-- In characteristic `p`, denominators prime to `p` are good. -/
theorem goodOf_not_dvd {p : ℕ} (hp : ringChar K = p) {x : ℚ} (h : ¬ p ∣ x.den) : Good K x := by
  intro h0
  rw [ringChar.spec, hp] at h0
  exact h h0

variable (K)

/-- The good rationals. -/
def goodSubring : Subring ℚ where
  carrier := {x | Good K x}
  mul_mem' {a b} ha hb := natCast_ne_zero_of_dvd (Rat.mul_den_dvd a b)
    (by push_cast; exact mul_ne_zero ha hb)
  one_mem' := by simp [Good]
  add_mem' {a b} ha hb := natCast_ne_zero_of_dvd (Rat.add_den_dvd a b)
    (by push_cast; exact mul_ne_zero ha hb)
  zero_mem' := by simp [Good]
  neg_mem' {a} ha := by simpa [Good, Rat.neg_den] using ha

/-- `Rat.cast` on the good rationals is a ring homomorphism. -/
noncomputable def goodCast : goodSubring K →+* K where
  toFun x := ((x : ℚ) : K)
  map_one' := by simp
  map_mul' x y := by
    simp only [Subring.coe_mul]
    exact Rat.cast_mul_of_ne_zero x.2 y.2
  map_zero' := by simp
  map_add' x y := by
    simp only [Subring.coe_add]
    exact Rat.cast_add_of_ne_zero x.2 y.2

variable {K}

@[simp] theorem goodCast_apply (x : goodSubring K) : goodCast K x = ((x : ℚ) : K) := rfl

/-- The image of a good rational with a good inverse is nonzero. -/
theorem cast_ne_zero_of_good {x : ℚ} (hx : Good K x) (hx' : Good K x⁻¹) (h0 : x ≠ 0) :
    (x : K) ≠ 0 := by
  have h := congrArg (goodCast K) (Subtype.ext (by simp [mul_inv_cancel₀ h0]) :
    (⟨x, hx⟩ : goodSubring K) * ⟨x⁻¹, hx'⟩ = 1)
  rw [map_mul, map_one] at h
  exact left_ne_zero_of_mul_eq_one h

/-- Two good rationals with a good inverse of their difference have different images. -/
theorem cast_ne_of_good {x y : ℚ} (hx : Good K x) (hy : Good K y) (h' : Good K (x - y)⁻¹)
    (hne : x ≠ y) : (x : K) ≠ (y : K) := by
  have hs : Good K (x - y) := (goodSubring K).sub_mem hx hy
  have h := cast_ne_zero_of_good hs h' (sub_ne_zero.mpr hne)
  have he : ((x - y : ℚ) : K) = (x : K) - y := map_sub (goodCast K) ⟨x, hx⟩ ⟨y, hy⟩
  rw [he] at h
  exact sub_ne_zero.mp h

end Good

section Paths

variable {X Y : Type*}

/-- Apply a map to the three labels of a triple. -/
def mapT (m : X → Y) (q : Triple X) : Triple Y := (m q.1, m q.2.1, m q.2.2)

/-- A label map that intertwines two local maps at the input of one update carries the
update to the update. -/
theorem onTriple_comp (m : X → Y) (RX : Triple X → Triple X) (RY : Triple Y → Triple Y)
    (i j k : Fin 6) (t : State X)
    (h : RY (mapT m (readTriple t i j k)) = mapT m (RX (readTriple t i j k))) :
    onTriple RY i j k (m ∘ t) = m ∘ onTriple RX i j k t := by
  have hr : readTriple (m ∘ t) i j k = mapT m (readTriple t i j k) := rfl
  simp only [onTriple]
  rw [hr, h]
  simp only [mapT, Function.comp_update]

/-- A label map that intertwines the two local maps at the eight inputs of the two
tetrahedron paths carries the paths, and their inputs, to the paths of the image state. -/
theorem paths_comp (m : X → Y) (RX : Triple X → Triple X) (RY : Triple Y → Triple Y)
    (s : State X)
    (h : ∀ i, RY (mapT m (leftInputs RX s i)) = mapT m (RX (leftInputs RX s i)) ∧
      RY (mapT m (rightInputs RX s i)) = mapT m (RX (rightInputs RX s i))) :
    (∀ i, leftInputs RY (m ∘ s) i = mapT m (leftInputs RX s i) ∧
      rightInputs RY (m ∘ s) i = mapT m (rightInputs RX s i)) ∧
    leftPath RY (m ∘ s) = m ∘ leftPath RX s ∧ rightPath RY (m ∘ s) = m ∘ rightPath RX s := by
  have l1 : step₁₂₃ RY (m ∘ s) = m ∘ step₁₂₃ RX s := onTriple_comp m RX RY 0 1 2 s (h 0).1
  have l2 : step₁₂₄ RY (m ∘ step₁₂₃ RX s) = m ∘ step₁₂₄ RX (step₁₂₃ RX s) :=
    onTriple_comp m RX RY 0 3 4 (step₁₂₃ RX s) (h 1).1
  have l3 : step₁₃₄ RY (m ∘ step₁₂₄ RX (step₁₂₃ RX s)) =
      m ∘ step₁₃₄ RX (step₁₂₄ RX (step₁₂₃ RX s)) :=
    onTriple_comp m RX RY 1 3 5 (step₁₂₄ RX (step₁₂₃ RX s)) (h 2).1
  have l4 : step₂₃₄ RY (m ∘ step₁₃₄ RX (step₁₂₄ RX (step₁₂₃ RX s))) =
      m ∘ step₂₃₄ RX (step₁₃₄ RX (step₁₂₄ RX (step₁₂₃ RX s))) :=
    onTriple_comp m RX RY 2 4 5 (step₁₃₄ RX (step₁₂₄ RX (step₁₂₃ RX s))) (h 3).1
  have r1 : step₂₃₄ RY (m ∘ s) = m ∘ step₂₃₄ RX s := onTriple_comp m RX RY 2 4 5 s (h 0).2
  have r2 : step₁₃₄ RY (m ∘ step₂₃₄ RX s) = m ∘ step₁₃₄ RX (step₂₃₄ RX s) :=
    onTriple_comp m RX RY 1 3 5 (step₂₃₄ RX s) (h 1).2
  have r3 : step₁₂₄ RY (m ∘ step₁₃₄ RX (step₂₃₄ RX s)) =
      m ∘ step₁₂₄ RX (step₁₃₄ RX (step₂₃₄ RX s)) :=
    onTriple_comp m RX RY 0 3 4 (step₁₃₄ RX (step₂₃₄ RX s)) (h 2).2
  have r4 : step₁₂₃ RY (m ∘ step₁₂₄ RX (step₁₃₄ RX (step₂₃₄ RX s))) =
      m ∘ step₁₂₃ RX (step₁₂₄ RX (step₁₃₄ RX (step₂₃₄ RX s))) :=
    onTriple_comp m RX RY 0 1 2 (step₁₂₄ RX (step₁₃₄ RX (step₂₃₄ RX s))) (h 3).2
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i
    · exact ⟨rfl, rfl⟩
    · refine ⟨?_, ?_⟩
      · show readTriple (step₁₂₃ RY (m ∘ s)) 0 3 4 = mapT m (readTriple (step₁₂₃ RX s) 0 3 4)
        rw [l1]; rfl
      · show readTriple (step₂₃₄ RY (m ∘ s)) 1 3 5 = mapT m (readTriple (step₂₃₄ RX s) 1 3 5)
        rw [r1]; rfl
    · refine ⟨?_, ?_⟩
      · show readTriple (step₁₂₄ RY (step₁₂₃ RY (m ∘ s))) 1 3 5 =
          mapT m (readTriple (step₁₂₄ RX (step₁₂₃ RX s)) 1 3 5)
        rw [l1, l2]; rfl
      · show readTriple (step₁₃₄ RY (step₂₃₄ RY (m ∘ s))) 0 3 4 =
          mapT m (readTriple (step₁₃₄ RX (step₂₃₄ RX s)) 0 3 4)
        rw [r1, r2]; rfl
    · refine ⟨?_, ?_⟩
      · show readTriple (step₁₃₄ RY (step₁₂₄ RY (step₁₂₃ RY (m ∘ s)))) 2 4 5 =
          mapT m (readTriple (step₁₃₄ RX (step₁₂₄ RX (step₁₂₃ RX s))) 2 4 5)
        rw [l1, l2, l3]; rfl
      · show readTriple (step₁₂₄ RY (step₁₃₄ RY (step₂₃₄ RY (m ∘ s)))) 0 1 2 =
          mapT m (readTriple (step₁₂₄ RX (step₁₃₄ RX (step₂₃₄ RX s))) 0 1 2)
        rw [r1, r2, r3]; rfl
  · rw [leftPath, leftPath, l1, l2, l3, l4]
  · rw [rightPath, rightPath, r1, r2, r3, r4]

end Paths

end IntegrableSystems.Simplex.TGL2CharP
