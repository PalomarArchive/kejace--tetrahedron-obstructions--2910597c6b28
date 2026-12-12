module

public import IntegrableSystems.Simplex.SGaugeN4.CoupledOneSided

/-!
# Generic 4-simplex discrepancy and one-sided refutation for the coupled `3 × 3` family

For the coupled affine-linear family `A(c, d) = [[1, 0, 0], [c, d, 0], [0, 0, c + 1]]` on `𝔸²`
(`CoupledOneSided.lean`), over every field `K` of characteristic zero:

* `polyBlock`: the polynomial `3 × 3` matrix `!![1, 0, 0; X 0, X 1, 0; 0, 0, X 0 + 1]` on `𝔸²`,
  with `polyBlock_det_ne_zero`.
* `generically_local_iff`: for generic input in `𝔸⁸`, all four input blocks are invertible, the
  local tetrahedron equation has the unique output `localMap`, and all four output blocks are
  invertible.
* `witness`: the all-ones ten-label state `fun _ ↦ (1, 1)`. All ten local calls along the two
  4-simplex paths lie in `Domain` (`pathsRegular_witness`), and the two paths end at different
  states (`leftPath_ne_rightPath`: slot 5 has first coordinate `21 / 5` on the left path and `4`
  on the right path).
* `RationalLocal4`: the 4-simplex analogue of `TGL2Algebraic.RationalLocal`, propagating one
  regular discrepancy to a principal open set (`nearAt_discrepancy`).
* `generically_discrepancy`, `not_generically_fourSimplex`: the functional 4-simplex equation
  fails on a nonempty principal open set of `𝔸²⁰`.
* `not_fourSimplexOneSidedClaim_two`: refutes the one-sided algebraic `N = 4` claim on `𝔸²` with
  a genuinely 4-label-coupled polynomial `3 × 3` family.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.SGaugeN4.CoupledOneSided

open MvPolynomial Matrix
open IntegrableSystems.Simplex.FourSimplex (stepA stepB stepC stepD stepE PathsRegular)
open IntegrableSystems.Simplex.GaugeFourSimplex (LocalEquation4 evalBlock3 quadOf stateOf mapQuad
  conjMap4 eq_conjMap4_iff paths_conjMap4_iff)
open IntegrableSystems.Simplex.TGL2Algebraic (Generically NearAt RationalAt pairEquiv
  pairEquiv_apply)

/-! ### Generic 4-simplex discrepancy propagation (`RationalLocal4`) -/

section RationalLocal4

variable {σ K X : Type*} [Field K]

/-- A 4-simplex analogue of `TGL2Algebraic.RationalLocal`: a notion of rational dependence
preserved by a quadruple map `R` on its open domain `D` and separating distinct labels. -/
structure RationalLocal4 (σ K : Type*) {X : Type*} [Field K] (R : Quadruple X → Quadruple X)
    (D : Quadruple X → Prop) where
  Rat : (σ → K) → ((σ → K) → X) → Prop
  map : ∀ {p : σ → K} {f₁ f₂ f₃ f₄ : (σ → K) → X},
    Rat p f₁ → Rat p f₂ → Rat p f₃ → Rat p f₄ → D (f₁ p, f₂ p, f₃ p, f₄ p) →
    Rat p (fun x ↦ (R (f₁ x, f₂ x, f₃ x, f₄ x)).1) ∧
    Rat p (fun x ↦ (R (f₁ x, f₂ x, f₃ x, f₄ x)).2.1) ∧
    Rat p (fun x ↦ (R (f₁ x, f₂ x, f₃ x, f₄ x)).2.2.1) ∧
    Rat p (fun x ↦ (R (f₁ x, f₂ x, f₃ x, f₄ x)).2.2.2)
  domain : ∀ {p : σ → K} {f₁ f₂ f₃ f₄ : (σ → K) → X},
    Rat p f₁ → Rat p f₂ → Rat p f₃ → Rat p f₄ → D (f₁ p, f₂ p, f₃ p, f₄ p) →
    NearAt p fun x ↦ D (f₁ x, f₂ x, f₃ x, f₄ x)
  separated : ∀ {p : σ → K} {f g : (σ → K) → X}, Rat p f → Rat p g → f p ≠ g p →
    NearAt p fun x ↦ f x ≠ g x

namespace RationalLocal4

variable {R : Quadruple X → Quadruple X} {D : Quadruple X → Prop}
  (H : RationalLocal4 σ K R D) {p : σ → K} {S : (σ → K) → FourSimplex.State X}

def RatState (H : RationalLocal4 σ K R D) (p : σ → K) (S : (σ → K) → FourSimplex.State X) :
    Prop :=
  ∀ k, H.Rat p fun x ↦ S x k

theorem ratState_onQuadruple (hS : H.RatState p S) (i j k l : Fin 10)
    (hdom : D (readQuadruple (S p) i j k l)) :
    H.RatState p fun x ↦ onQuadruple R i j k l (S x) := by
  obtain ⟨hu, hv, hw, hr⟩ := H.map (hS i) (hS j) (hS k) (hS l) hdom
  intro m
  by_cases hml : m = l
  · subst hml; simpa [onQuadruple, readQuadruple] using hr
  · by_cases hmk : m = k
    · subst hmk; simpa [onQuadruple, readQuadruple, Function.update_apply, hml] using hw
    · by_cases hmj : m = j
      · subst hmj; simpa [onQuadruple, readQuadruple, Function.update_apply, hml, hmk] using hv
      · by_cases hmi : m = i
        · subst hmi
          simpa [onQuadruple, readQuadruple, Function.update_apply, hml, hmk, hmj] using hu
        · simpa [onQuadruple, readQuadruple, Function.update_apply, hml, hmk, hmj, hmi] using hS m

theorem nearAt_pathsRegular (hS : H.RatState p S) (hdom : PathsRegular R D (S p)) :
    NearAt p fun x ↦ PathsRegular R D (S x) := by
  obtain ⟨a1, a2, a3, a4, a5, b1, b2, b3, b4, b5⟩ := hdom
  have l1 := H.ratState_onQuadruple hS 0 1 2 3 a1
  have l2 := H.ratState_onQuadruple l1 0 4 5 6 a2
  have l3 := H.ratState_onQuadruple l2 1 4 7 8 a3
  have l4 := H.ratState_onQuadruple l3 2 5 7 9 a4
  have r1 := H.ratState_onQuadruple hS 3 6 8 9 b1
  have r2 := H.ratState_onQuadruple r1 2 5 7 9 b2
  have r3 := H.ratState_onQuadruple r2 1 4 7 8 b3
  have r4 := H.ratState_onQuadruple r3 0 4 5 6 b4
  have hl := (H.domain (hS 0) (hS 1) (hS 2) (hS 3) a1).and
    ((H.domain (l1 0) (l1 4) (l1 5) (l1 6) a2).and
    ((H.domain (l2 1) (l2 4) (l2 7) (l2 8) a3).and
    ((H.domain (l3 2) (l3 5) (l3 7) (l3 9) a4).and
      (H.domain (l4 3) (l4 6) (l4 8) (l4 9) a5))))
  have hr := (H.domain (hS 3) (hS 6) (hS 8) (hS 9) b1).and
    ((H.domain (r1 2) (r1 5) (r1 7) (r1 9) b2).and
    ((H.domain (r2 1) (r2 4) (r2 7) (r2 8) b3).and
    ((H.domain (r3 0) (r3 4) (r3 5) (r3 6) b4).and
      (H.domain (r4 0) (r4 1) (r4 2) (r4 3) b5))))
  exact (hl.and hr).mono fun x ⟨⟨c1, c2, c3, c4, c5⟩, d1, d2, d3, d4, d5⟩ ↦
    ⟨c1, c2, c3, c4, c5, d1, d2, d3, d4, d5⟩

theorem ratState_leftPath (hS : H.RatState p S) (hdom : PathsRegular R D (S p)) :
    H.RatState p fun x ↦ FourSimplex.leftPath R (S x) :=
  H.ratState_onQuadruple (H.ratState_onQuadruple (H.ratState_onQuadruple
    (H.ratState_onQuadruple (H.ratState_onQuadruple hS 0 1 2 3 hdom.1)
      0 4 5 6 hdom.2.1) 1 4 7 8 hdom.2.2.1) 2 5 7 9 hdom.2.2.2.1) 3 6 8 9 hdom.2.2.2.2.1

theorem ratState_rightPath (hS : H.RatState p S) (hdom : PathsRegular R D (S p)) :
    H.RatState p fun x ↦ FourSimplex.rightPath R (S x) :=
  H.ratState_onQuadruple (H.ratState_onQuadruple (H.ratState_onQuadruple
    (H.ratState_onQuadruple (H.ratState_onQuadruple hS 3 6 8 9 hdom.2.2.2.2.2.1)
      2 5 7 9 hdom.2.2.2.2.2.2.1) 1 4 7 8 hdom.2.2.2.2.2.2.2.1)
      0 4 5 6 hdom.2.2.2.2.2.2.2.2.1) 0 1 2 3 hdom.2.2.2.2.2.2.2.2.2

theorem nearAt_discrepancy (hS : H.RatState p S) (hdom : PathsRegular R D (S p))
    (hne : FourSimplex.leftPath R (S p) ≠ FourSimplex.rightPath R (S p)) :
    NearAt p fun x ↦ PathsRegular R D (S x) ∧
      FourSimplex.leftPath R (S x) ≠ FourSimplex.rightPath R (S x) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  refine ((H.nearAt_pathsRegular hS hdom).and
    (H.separated (H.ratState_leftPath hS hdom k) (H.ratState_rightPath hS hdom k) hk)).mono
    fun x hx ↦ ⟨hx.1, fun he ↦ hx.2 (congrFun he k)⟩

end RationalLocal4

end RationalLocal4

/-! ### Polynomial family and generic local uniqueness -/

section Generic

variable (K : Type*) [Field K]

/-- The affine-linear polynomial `3 × 3` family `[[1, 0, 0], [c, d, 0], [0, 0, c + 1]]` on `𝔸²`. -/
noncomputable def polyBlock : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 2) K) :=
  !![1, 0, 0; X 0, X 1, 0; 0, 0, X 0 + 1]

variable {K}

theorem polyBlock_det_ne_zero : (polyBlock K).det ≠ 0 := by
  intro h
  have he := congrArg (eval (![0, 1] : Fin 2 → K)) h
  simp [polyBlock, Matrix.det_fin_three] at he

theorem evalBlock3_polyBlock (v : Fin 2 → K) :
    evalBlock3 (polyBlock K) v = block (pairEquiv K v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evalBlock3, polyBlock, block]

variable (K)

/-- The explicit local map on labels `Fin 2 → K`. -/
def polyMap : Quadruple (Fin 2 → K) → Quadruple (Fin 2 → K) :=
  conjMap4 (pairEquiv K) localMap

/-- The guard polynomial on input coordinate space `𝔸⁸`. -/
noncomputable def guardPoly : MvPolynomial (Fin 4 × Fin 2) K :=
  guard ((X (0, 0), X (0, 1)), (X (1, 0), X (1, 1)), (X (2, 0), X (2, 1)), (X (3, 0), X (3, 1)))

variable {K}

theorem eval_guardPoly (x : Fin 4 × Fin 2 → K) :
    eval x (guardPoly K) = guard (coordQuad x) := by
  simp [guardPoly, coordQuad, labelOf, guard, vcPoly, evPoly, reNumPoly, wcNumPoly]

theorem guardPoly_ne_zero [CharZero K] : guardPoly K ≠ 0 := by
  intro h
  have he := congrArg (eval (fun _ : Fin 4 × Fin 2 ↦ (1 : K))) h
  rw [eval_guardPoly, map_zero] at he
  simp only [coordQuad, labelOf, guard, vcPoly, evPoly, reNumPoly, wcNumPoly] at he
  norm_num at he

theorem generically_domain [CharZero K] :
    Generically fun x : Fin 4 × Fin 2 → K ↦ Domain (coordQuad x) :=
  ⟨guardPoly K, guardPoly_ne_zero, fun x hx ↦ by rwa [eval_guardPoly] at hx⟩

/-- **Generic unique output.** Over every field of characteristic zero and for generic input,
all four input blocks are invertible, the local tetrahedron equation holds iff the output is
`localMap`, and all four output blocks are invertible. -/
theorem generically_local_iff [CharZero K] :
    Generically fun x : Fin 4 × Fin 2 → K ↦
      ((block (coordQuad x).1).det ≠ 0 ∧ (block (coordQuad x).2.1).det ≠ 0 ∧
        (block (coordQuad x).2.2.1).det ≠ 0 ∧ (block (coordQuad x).2.2.2).det ≠ 0) ∧
      (∀ q' : Quadruple (Label K),
        LocalEquation4 block (coordQuad x) q' ↔ q' = localMap (coordQuad x)) ∧
      ((block (localMap (coordQuad x)).1).det ≠ 0 ∧
        (block (localMap (coordQuad x)).2.1).det ≠ 0 ∧
        (block (localMap (coordQuad x)).2.2.1).det ≠ 0 ∧
        (block (localMap (coordQuad x)).2.2.2).det ≠ 0) :=
  generically_domain.mono fun _ hd ↦
    ⟨det_ne_zero_of_domain _ hd, local_iff _ hd, localMap_det_ne_zero _ hd⟩

end Generic

/-! ### Explicit all-ones 4-simplex discrepancy witness -/

section Witness

variable (K : Type*) [Field K]

/-- The all-ones witness state `fun _ ↦ (1, 1)`. -/
def witness : FourSimplex.State (Label K) := fun _ ↦ (1, 1)

def left1 : FourSimplex.State (Label K) :=
  ![(1, 1), (2, 5 / 7), (7 / 5, 7 / 5), (2 / 3, 2 / 3), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1),
    (1, 1)]

def left2 : FourSimplex.State (Label K) :=
  ![(1, 1), (2, 5 / 7), (7 / 5, 7 / 5), (2 / 3, 2 / 3), (2, 5 / 7), (7 / 5, 7 / 5), (2 / 3, 2 / 3),
    (1, 1), (1, 1), (1, 1)]

def left3 : FourSimplex.State (Label K) :=
  ![(1, 1), (2, 5 / 7), (7 / 5, 7 / 5), (2 / 3, 2 / 3), (4, 10 / 21), (7 / 5, 7 / 5),
    (2 / 3, 2 / 3), (3 / 2, 3 / 2), (3 / 5, 3 / 5), (1, 1)]

def left4 : FourSimplex.State (Label K) :=
  ![(1, 1), (2, 5 / 7), (7 / 5, 7 / 5), (2 / 3, 2 / 3), (4, 10 / 21), (21 / 5, 399 / 460),
    (2 / 3, 2 / 3), (46 / 19, 46 / 19), (3 / 5, 3 / 5), (6 / 13, 6 / 13)]

def left5 : FourSimplex.State (Label K) :=
  ![(1, 1), (2, 5 / 7), (7 / 5, 7 / 5), (2 / 3, 2 / 3), (4, 10 / 21), (21 / 5, 399 / 460),
    (4 / 5, 334 / 533), (46 / 19, 46 / 19), (533 / 835, 533 / 835), (50 / 117, 50 / 117)]

def right1 : FourSimplex.State (Label K) :=
  ![(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (2, 5 / 7), (1, 1), (7 / 5, 7 / 5),
    (2 / 3, 2 / 3)]

def right2 : FourSimplex.State (Label K) :=
  ![(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (2, 13 / 17), (2, 5 / 7), (17 / 13, 17 / 13),
    (7 / 5, 7 / 5), (4 / 9, 4 / 9)]

def right3 : FourSimplex.State (Label K) :=
  ![(1, 1), (1, 1), (1, 1), (1, 1), (34 / 13, 2363 / 3833), (2, 13 / 17), (2, 5 / 7),
    (3833 / 1807, 3833 / 1807), (182 / 235, 182 / 235), (4 / 9, 4 / 9)]

def right4 : FourSimplex.State (Label K) :=
  ![(1, 1), (1, 1), (1, 1), (1, 1), (4, 1 / 2), (4, 3614 / 3833), (4 / 5, 47 / 91),
    (3833 / 1807, 3833 / 1807), (182 / 235, 182 / 235), (4 / 9, 4 / 9)]

def right5 : FourSimplex.State (Label K) :=
  ![(1, 1), (2, 5 / 7), (7 / 5, 7 / 5), (2 / 3, 2 / 3), (4, 1 / 2), (4, 3614 / 3833),
    (4 / 5, 47 / 91), (3833 / 1807, 3833 / 1807), (182 / 235, 182 / 235), (4 / 9, 4 / 9)]

variable [CharZero K]

local macro "local_eval" : tactic =>
  `(tactic| (simp only [localMap, Domain, guard, vcPoly, evPoly, reNumPoly, wcNumPoly,
    Prod.mk.injEq]; norm_num))

private theorem l_call1 :
    localMap (K := K) ((1, 1), (1, 1), (1, 1), (1, 1)) =
      ((1, 1), (2, 5 / 7), (7 / 5, 7 / 5), (2 / 3, 2 / 3)) := by local_eval

private theorem l_call3 :
    localMap (K := K) ((2, 5 / 7), (2, 5 / 7), (1, 1), (1, 1)) =
      ((2, 5 / 7), (4, 10 / 21), (3 / 2, 3 / 2), (3 / 5, 3 / 5)) := by local_eval

private theorem l_call4 :
    localMap (K := K) ((7 / 5, 7 / 5), (7 / 5, 7 / 5), (3 / 2, 3 / 2), (1, 1)) =
      ((7 / 5, 7 / 5), (21 / 5, 399 / 460), (46 / 19, 46 / 19), (6 / 13, 6 / 13)) := by local_eval

private theorem l_call5 :
    localMap (K := K) ((2 / 3, 2 / 3), (2 / 3, 2 / 3), (3 / 5, 3 / 5), (6 / 13, 6 / 13)) =
      ((2 / 3, 2 / 3), (4 / 5, 334 / 533), (533 / 835, 533 / 835), (50 / 117, 50 / 117)) := by
  local_eval

private theorem r_call2 :
    localMap (K := K) ((1, 1), (1, 1), (1, 1), (2 / 3, 2 / 3)) =
      ((1, 1), (2, 13 / 17), (17 / 13, 17 / 13), (4 / 9, 4 / 9)) := by local_eval

private theorem r_call3 :
    localMap (K := K) ((1, 1), (1, 1), (17 / 13, 17 / 13), (7 / 5, 7 / 5)) =
      ((1, 1), (34 / 13, 2363 / 3833), (3833 / 1807, 3833 / 1807), (182 / 235, 182 / 235)) := by
  local_eval

private theorem r_call4 :
    localMap (K := K) ((1, 1), (34 / 13, 2363 / 3833), (2, 13 / 17), (2, 5 / 7)) =
      ((1, 1), (4, 1 / 2), (4, 3614 / 3833), (4 / 5, 47 / 91)) := by local_eval

private theorem step_l1 : stepA (localMap (K := K)) (witness K) = left1 K := by
  funext i; fin_cases i <;>
    simp [stepA, onQuadruple, readQuadruple, witness, left1, l_call1]

private theorem step_l2 : stepB (localMap (K := K)) (left1 K) = left2 K := by
  funext i; fin_cases i <;>
    simp [stepB, onQuadruple, readQuadruple, left1, left2, l_call1]

private theorem step_l3 : stepC (localMap (K := K)) (left2 K) = left3 K := by
  funext i; fin_cases i <;>
    simp [stepC, onQuadruple, readQuadruple, left2, left3, l_call3]

private theorem step_l4 : stepD (localMap (K := K)) (left3 K) = left4 K := by
  funext i; fin_cases i <;>
    simp [stepD, onQuadruple, readQuadruple, left3, left4, l_call4]

private theorem step_l5 : stepE (localMap (K := K)) (left4 K) = left5 K := by
  funext i; fin_cases i <;>
    simp [stepE, onQuadruple, readQuadruple, left4, left5, l_call5]

private theorem step_r1 : stepE (localMap (K := K)) (witness K) = right1 K := by
  funext i; fin_cases i <;>
    simp [stepE, onQuadruple, readQuadruple, witness, right1, l_call1]

private theorem step_r2 : stepD (localMap (K := K)) (right1 K) = right2 K := by
  funext i; fin_cases i <;>
    simp [stepD, onQuadruple, readQuadruple, right1, right2, r_call2]

private theorem step_r3 : stepC (localMap (K := K)) (right2 K) = right3 K := by
  funext i; fin_cases i <;>
    simp [stepC, onQuadruple, readQuadruple, right2, right3, r_call3]

private theorem step_r4 : stepB (localMap (K := K)) (right3 K) = right4 K := by
  funext i; fin_cases i <;>
    simp [stepB, onQuadruple, readQuadruple, right3, right4, r_call4]

private theorem step_r5 : stepA (localMap (K := K)) (right4 K) = right5 K := by
  funext i; fin_cases i <;>
    simp [stepA, onQuadruple, readQuadruple, right4, right5, l_call1]

theorem leftPath_witness : FourSimplex.leftPath (localMap (K := K)) (witness K) = left5 K := by
  simp only [FourSimplex.leftPath, step_l1, step_l2, step_l3, step_l4, step_l5]

theorem rightPath_witness : FourSimplex.rightPath (localMap (K := K)) (witness K) = right5 K := by
  simp only [FourSimplex.rightPath, step_r1, step_r2, step_r3, step_r4, step_r5]

/-- All ten local steps along the two 4-simplex paths at `witness` lie in `Domain`. -/
theorem pathsRegular_witness : PathsRegular (localMap (K := K)) Domain (witness K) := by
  simp only [PathsRegular, step_l1, step_l2, step_l3, step_l4, step_r1, step_r2, step_r3, step_r4]
  simp only [readQuadruple, witness, left1, left2, left3, left4, right1, right2, right3, right4,
    Matrix.cons_val]
  refine ⟨by local_eval, by local_eval, by local_eval, by local_eval, by local_eval,
    by local_eval, by local_eval, by local_eval, by local_eval, by local_eval⟩

/-- The two 4-simplex paths at `witness` end at different states (slot 5 has first coordinate
`21 / 5 ≠ 4`). -/
theorem leftPath_ne_rightPath :
    FourSimplex.leftPath (localMap (K := K)) (witness K) ≠
      FourSimplex.rightPath (localMap (K := K)) (witness K) := by
  rw [leftPath_witness, rightPath_witness]
  intro h
  have h5 := congrArg Prod.fst (congrFun h 5)
  simp only [left5, right5, Matrix.cons_val] at h5
  norm_num at h5

/-- The rational local structure for `localMap` on `Label K = K × K`. -/
def rationalLocal4 {σ : Type*} : RationalLocal4 σ K (localMap (K := K)) Domain where
  Rat p f := RationalAt p (fun x ↦ (f x).1) ∧ RationalAt p (fun x ↦ (f x).2)
  map {p f₁ f₂ f₃ f₄} h1 h2 h3 h4 hdom := by
    obtain ⟨hxd, hyd, hzd, htd, hx1, hy1, hz1, ht1, hzc, hev, hre, hwc⟩ := domain_factors hdom
    obtain ⟨h1c, h1d⟩ := h1; obtain ⟨h2c, h2d⟩ := h2
    obtain ⟨h3c, h3d⟩ := h3; obtain ⟨h4c, h4d⟩ := h4
    have hvc : RationalAt p fun x ↦ vcPoly (f₁ x, f₂ x, f₃ x, f₄ x) := by
      simp only [vcPoly]; rational_at
    have hevR : RationalAt p fun x ↦ evPoly (f₁ x, f₂ x, f₃ x, f₄ x) := by
      simp only [evPoly]; rational_at
    have hreR : RationalAt p fun x ↦ reNumPoly (f₁ x, f₂ x, f₃ x, f₄ x) := by
      simp only [reNumPoly]; rational_at
    have hwcR : RationalAt p fun x ↦ wcNumPoly (f₁ x, f₂ x, f₃ x, f₄ x) := by
      simp only [wcNumPoly]; rational_at
    refine ⟨⟨h1c, h1d⟩, ⟨hvc, ?_⟩, ⟨hwcR.div hreR hre, ?_⟩, ?_, ?_⟩
    · exact ((h1d.mul h3c).mul hreR).div hwcR hwc
    · exact ((h2d.mul h3d).mul hwcR).div ((h1d.mul h3c).mul hreR)
        (mul_ne_zero (mul_ne_zero hxd hzc) hre)
    · exact (h4c.mul (h1c.add (RationalAt.const p 1))).div hevR hev
    · exact (h4d.mul (h2c.add (RationalAt.const p 1))).div hevR hev
  domain {p f₁ f₂ f₃ f₄} h1 h2 h3 h4 hdom := by
    obtain ⟨h1c, h1d⟩ := h1; obtain ⟨h2c, h2d⟩ := h2
    obtain ⟨h3c, h3d⟩ := h3; obtain ⟨h4c, h4d⟩ := h4
    have hgR : RationalAt p fun x ↦ guard (f₁ x, f₂ x, f₃ x, f₄ x) := by
      simp only [guard, vcPoly, evPoly, reNumPoly, wcNumPoly]; rational_at
    exact hgR.nearAt_ne_zero hdom
  separated {p f g} hf hg hne := by
    by_cases h1 : (f p).1 = (g p).1
    · have h2 : (f p).2 ≠ (g p).2 := fun h2 ↦ hne (Prod.ext h1 h2)
      exact (hf.2.nearAt_ne hg.2 h2).mono fun x hx he ↦ hx (congrArg Prod.snd he)
    · exact (hf.1.nearAt_ne hg.1 h1).mono fun x hx he ↦ hx (congrArg Prod.fst he)

/-- The 10-label state with coordinates `x : Fin 10 × Fin 2 → K`. -/
def coordState (x : Fin 10 × Fin 2 → K) : FourSimplex.State (Label K) := labelOf x

/-- **Generic 4-simplex discrepancy.** Over every field of characteristic zero, on a nonempty
principal open set of `𝔸²⁰`, all ten local calls lie in `Domain` and the two 4-simplex paths
differ. -/
theorem generically_discrepancy :
    Generically fun x : Fin 10 × Fin 2 → K ↦
      PathsRegular (localMap (K := K)) Domain (coordState K x) ∧
        FourSimplex.leftPath (localMap (K := K)) (coordState K x) ≠
          FourSimplex.rightPath (localMap (K := K)) (coordState K x) := by
  let p : Fin 10 × Fin 2 → K := fun _ ↦ 1
  have hp : coordState K p = witness K := by funext i; rfl
  have hS : (rationalLocal4 (K := K)).RatState p (coordState K) := fun k ↦
    ⟨RationalAt.coord p (k, 0), RationalAt.coord p (k, 1)⟩
  have hdom : PathsRegular (localMap (K := K)) Domain (coordState K p) := by
    rw [hp]; exact pathsRegular_witness K
  have hne : FourSimplex.leftPath (localMap (K := K)) (coordState K p) ≠
      FourSimplex.rightPath (localMap (K := K)) (coordState K p) := by
    rw [hp]; exact leftPath_ne_rightPath K
  exact ((rationalLocal4 (K := K)).nearAt_discrepancy hS hdom hne).generically

theorem not_generically_fourSimplex :
    ¬ Generically fun x : Fin 10 × Fin 2 → K ↦
      FourSimplex.leftPath (localMap (K := K)) (coordState K x) =
        FourSimplex.rightPath (localMap (K := K)) (coordState K x) :=
  Generically.not_of_not ((generically_discrepancy K).mono fun _ hx ↦ hx.2)

/-- The one-sided algebraic `N = 4` refactorization claim for polynomial `3 × 3` families on `𝔸ⁿ`:
generic unique output implies the generic functional 4-simplex equation. -/
def FourSimplexOneSidedClaim (n : ℕ) : Prop :=
  ∀ (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin n) K))
    (R : Quadruple (Fin n → K) → Quadruple (Fin n → K)),
    A.det ≠ 0 →
    (Generically fun x : Fin 4 × Fin n → K ↦
      ∀ q' : Quadruple (Fin n → K),
        LocalEquation4 (evalBlock3 A) (quadOf x) q' ↔ q' = R (quadOf x)) →
    Generically fun x : Fin 10 × Fin n → K ↦
      FourSimplex.leftPath R (stateOf x) = FourSimplex.rightPath R (stateOf x)

omit [Field K] [CharZero K] in
private theorem stateOf_eq (x : Fin 10 × Fin 2 → K) :
    stateOf x = (pairEquiv K).symm ∘ coordState K x := by
  funext k i; fin_cases i <;> rfl

/-- **Coupled one-sided `N = 4` counterexample.** Over every field of characteristic zero, the
affine-linear `3 × 3` family `[[1, 0, 0], [c, d, 0], [0, 0, c + 1]]` on `𝔸²` has nonzero
determinant, generically unique local output (`polyMap K`), genuinely couples all four labels
(`genuine_four_label_coupling`), and fails the functional 4-simplex equation generically, refuting
`FourSimplexOneSidedClaim K 2`. -/
theorem not_fourSimplexOneSidedClaim_two : ¬ FourSimplexOneSidedClaim K 2 := by
  intro h
  have key : ∀ q q' : Quadruple (Fin 2 → K), LocalEquation4 (evalBlock3 (polyBlock K)) q q' ↔
      LocalEquation4 block (mapQuad (pairEquiv K) q) (mapQuad (pairEquiv K) q') := by
    intro q q'
    simp only [LocalEquation4, TrackT.LocalTetrahedron3x3.LocalEquation, evalBlock3_polyBlock,
      mapQuad]
  have hloc : Generically fun x : Fin 4 × Fin 2 → K ↦
      ∀ q' : Quadruple (Fin 2 → K),
        LocalEquation4 (evalBlock3 (polyBlock K)) (quadOf x) q' ↔
          q' = polyMap K (quadOf x) :=
    generically_local_iff.mono fun x hx q' ↦ by
      rw [key, polyMap, eq_conjMap4_iff]
      exact hx.2.1 _
  refine not_generically_fourSimplex K ((h (polyBlock K) (polyMap K) polyBlock_det_ne_zero hloc).mono
    fun x hx ↦ ?_)
  rw [stateOf_eq K x] at hx
  exact (paths_conjMap4_iff (pairEquiv K) _ (coordState K x)).mp hx

end Witness

end IntegrableSystems.Simplex.SGaugeN4.CoupledOneSided
