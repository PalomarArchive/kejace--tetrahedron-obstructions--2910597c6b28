module

public import IntegrableSystems.Simplex.TrackT.ReciprocalLaxFolklore
public import IntegrableSystems.Simplex.TrackT.FixedDiagonalLaxFolklore

/-!
# All fixed diagonals for the constant nonzero off-diagonal product family

The both-zero diagonal stratum has a symmetric outer-output ambiguity. Actual global
solvability provides enough product labels to turn that ambiguity into carrier collapse.
Together with the two single-zero orientations and the regular diagonal theorem, this
settles the literal Lax implication for every fixed-diagonal constant-product family.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.ConstantProductLaxFolklore

open GroupTetrahedronMaps RefactorizationPrinciple FixedDiagonalLaxStructure

variable {K X : Type*} [Field K]

/-- The actual both-zero diagonal equation has precisely these two scalar constraints on
the nonzero constant-product slice; the remaining central entry is then redundant. -/
theorem antidiagonal_local_iff (κ : K) (b c : X → K) (hκ : κ ≠ 0)
    (hp : ∀ x, b x * c x = κ) (q q' : Triple X) :
    LocalEquation 0 0 b c q q' ↔
      c q'.1 * c q'.2.2 = κ * c q.2.1 ∧ c q'.2.1 = c q.1 * c q.2.2 := by
  have hc (x : X) := right_ne_zero_of_mul ((hp x).trans_ne hκ)
  rw [local_iff]
  simp only [zero_mul, mul_zero, zero_add, add_zero, true_and, and_true]
  constructor
  · rintro ⟨h2, _, h6⟩
    refine ⟨?_, h6⟩
    apply mul_left_cancel₀ hκ
    calc
      κ * (c q'.1 * c q'.2.2) = (b q.2.1 * c q.2.1) * (c q'.1 * c q'.2.2) :=
        by rw [hp]
      _ = (b q'.1 * b q'.2.2) * c q.2.1 * (c q'.1 * c q'.2.2) := by rw [h2]
      _ = (b q'.1 * c q'.1) * (b q'.2.2 * c q'.2.2) * c q.2.1 := by ring
      _ = κ * (κ * c q.2.1) := by rw [hp, hp]; ring
  · rintro ⟨hu, hv⟩
    refine ⟨?_, ?_, hv⟩
    · apply mul_right_cancel₀ (mul_ne_zero (hc q'.1) (hc q'.2.2))
      calc
        (b q'.1 * b q'.2.2) * (c q'.1 * c q'.2.2) =
            (b q'.1 * c q'.1) * (b q'.2.2 * c q'.2.2) := by ring
        _ = κ * κ := by rw [hp, hp]
        _ = b q.2.1 * (κ * c q.2.1) := by rw [← hp q.2.1]; ring
        _ = b q.2.1 * (c q'.1 * c q'.2.2) := by rw [hu]
    · apply mul_right_cancel₀ (hc q'.2.1)
      calc
        c q'.1 * b q'.2.1 * c q'.2.2 * c q'.2.1 =
            (c q'.1 * c q'.2.2) * (b q'.2.1 * c q'.2.1) := by ring
        _ = κ * c q.2.1 * κ := by rw [hu, hp]
        _ = (b q.1 * c q.1) * (b q.2.2 * c q.2.2) * c q.2.1 := by rw [hp, hp]; ring
        _ = b q.1 * b q.2.2 * c q.2.1 * c q'.2.1 := by rw [hv]; ring

/-- When both fixed diagonals vanish, the original local iff forces the carrier to be a
subsingleton. The proof constructs all needed labels as actual local outputs, without
assuming scalar-label injectivity, image saturation or an inhabited carrier. -/
theorem subsingleton_of_zero_diagonals (κ : K) (b c : X → K)
    (R : Triple X → Triple X) (hκ : κ ≠ 0) (hp : ∀ x, b x * c x = κ)
    (h : ∀ q q', LocalEquation 0 0 b c q q' ↔ q' = R q) : Subsingleton X := by
  have hs (q : Triple X) : LocalEquation 0 0 b c q (R q) := (h q (R q)).mpr rfl
  have ho (q q' : Triple X) (hq : LocalEquation 0 0 b c q q') : q'.1 = q'.2.2 := by
    obtain ⟨hu, hv⟩ := (antidiagonal_local_iff κ b c hκ hp q q').mp hq
    have hswap : LocalEquation 0 0 b c q (q'.2.2, q'.2.1, q'.1) :=
      (antidiagonal_local_iff κ b c hκ hp _ _).mpr ⟨by simpa only [mul_comm] using hu, hv⟩
    have he := ((h q _).mp hswap).trans ((h q q').mp hq).symm
    exact (congrArg (fun t : Triple X ↦ t.1) he).symm
  have hm (q : Triple X) : c (R q).2.1 = c q.1 * c q.2.2 :=
    ((antidiagonal_local_iff κ b c hκ hp q (R q)).mp (hs q)).2
  refine ⟨fun x z ↦ ?_⟩
  let u := (R (x, x, x)).1
  have hu : c u * c u = κ * c x := by
    have he := ((antidiagonal_local_iff κ b c hκ hp (x, x, x) _).mp (hs (x, x, x))).1
    rw [← ho (x, x, x) (R (x, x, x)) (hs (x, x, x))] at he
    exact he
  let xκ := (R (u, x, u)).2.1
  have hxκ : c xκ = κ * c x := (hm (u, x, u)).trans hu
  let v := (R (x, x, x)).2.1
  have hv : c v = c x * c x := hm (x, x, x)
  have hall (w : X) : xκ = w := by
    let y := (R (x, x, w)).2.1
    have hy : c y = c x * c w := hm (x, x, w)
    apply ho (x, y, x) (xκ, v, w)
    apply (antidiagonal_local_iff κ b c hκ hp _ _).mpr
    refine ⟨?_, hv⟩
    change c xκ * c w = κ * c y
    rw [hxκ, hy]
    ring
  exact (hall x).symm.trans (hall z)

/-- The original literal Lax implication for all fixed diagonals and constant nonzero
off-diagonal product. All four zero/nonzero diagonal strata are covered, with no added
regularity, injective-label, nonempty-carrier or characteristic premise. -/
theorem fixedDiagonal_constantProduct (a d κ : K) (b c : X → K)
    (R : Triple X → Triple X) (hκ : κ ≠ 0) (hp : ∀ x, b x * c x = κ)
    (h : ∀ q q' : Triple X,
      emb12 (matrix a d (b q'.1) (c q'.1)) * emb13 (matrix a d (b q'.2.1) (c q'.2.1)) *
          emb23 (matrix a d (b q'.2.2) (c q'.2.2)) =
        emb23 (matrix a d (b q.2.2) (c q.2.2)) * emb13 (matrix a d (b q.2.1) (c q.2.1)) *
          emb12 (matrix a d (b q.1) (c q.1)) ↔ q' = R q) : IsTetrahedronMap R := by
  by_cases ha : a = 0
  · subst a
    by_cases hd : d = 0
    · subst d
      let := subsingleton_of_zero_diagonals κ b c R hκ hp h
      intro s
      exact Subsingleton.elim _ _
    · exact ReciprocalLaxFolklore.zeroFirstDiagonal_constantProduct d κ b c R hd hκ hp h
  · by_cases hd : d = 0
    · subst d
      exact ReciprocalLaxFolklore.zeroSecondDiagonal_constantProduct a κ b c R ha hκ hp h
    · exact FixedDiagonalLaxFolklore.fixedDiagonal_of_diagonal_product_ne_zero
        a d b c R (mul_ne_zero ha hd) h

/-- The both-zero stratum is nonvacuous on a singleton carrier: both off-diagonal labels
equal one and the unique triple map satisfies exactly the original local iff. -/
theorem antidiagonal_unit_control (q q' : Triple Unit) :
    LocalEquation (0 : K) 0 (fun _ : Unit ↦ 1) (fun _ : Unit ↦ 1) q q' ↔ q' = q := by
  constructor
  · intro _
    exact Subsingleton.elim _ _
  · intro _
    exact (antidiagonal_local_iff (1 : K) (fun _ : Unit ↦ 1) (fun _ : Unit ↦ 1)
      one_ne_zero (fun _ ↦ one_mul 1) q q').mpr ⟨rfl, (one_mul 1).symm⟩

end IntegrableSystems.Simplex.TrackT.ConstantProductLaxFolklore
