module

public import IntegrableSystems.Simplex.GaugeClass7.TriTetrahedron
public import IntegrableSystems.Simplex.GaugeClass7.LowerCounterexample

/-!
# S-RIGID ('only if') is false: a birational tetrahedron family on the affine plane, rigid on
# neither side

S-RIGID (`atlas/data/conjectures.json`): for a shared `2 × 2` family on an irreducible label variety
with birational local map `R`, `R` satisfies the tetrahedron equation generically if and only if the
family is generically right-rigid or generically left-rigid. The curve case is
`GaugeClass3.sRigid_curves` (label variety `𝔸¹`, polynomial families). `SRigidOnlyIf K n` is the
'only if' direction in the same form, for polynomial families on `𝔸ⁿ` (an irreducible label
variety).

`sRigid_counterexample`: over every field of characteristic zero and for every `g ≠ 0, −1`, the
polynomial family `polyBlock g = [[1 + g t − (1 + g) t d, 0], [t d, d]]` on `𝔸²`

* has nonzero determinant;
* has, for generic input, exactly one output `polyMap g`, and for generic output exactly one input
  `polyInvMap g` (birational local map);
* satisfies the tetrahedron equation at a generic state;
* is neither generically right-rigid nor generically left-rigid.

`not_sRigidOnlyIf_two`: hence `SRigidOnlyIf K 2` is false in characteristic zero.

The image of the family is the irreducible surface `X_g = {[[a, 0], [c, d]] : a d = d + g c −
(1 + g) c d}`: every block lies on it (`block_surface`, `chartPt`), and every point with `d ≠ 0` is a
block (`block_of_surface`). The label variety of the statement is `𝔸²` itself (the polynomial
parametrization), not the surface `X_g`; irreducibility of the defining polynomial of `X_g` is not
formalized. The non-rigidity relations are those of `LowerCounterexample.lean`, written in the
chart: `M · diag(2 / (2 + g t), 2)` and `diag(2, β) · M` with `β = 2 − (1 + g t) / ((1 + g) t d)`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass7.Tri

open MvPolynomial Matrix
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.GaugeClass IntegrableSystems.Simplex.GaugeClass3
open IntegrableSystems.Simplex.TGL2Algebraic (Generically evalBlock tripleOf stateOf pairEquiv
  pairEquiv_apply)

variable {K : Type*} [Field K] (g : K)

/-- The chart lands on the surface `X_g` of `LowerCounterexample.lean`. -/
def chartPt (l : Label K) : LowerPt g :=
  ⟨(1 + g * l.1 - (1 + g) * l.1 * l.2, l.1 * l.2, l.2), by ring⟩

theorem lowerBlk_chartPt (l : Label K) : lowerBlk (chartPt g l) = block g l := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-! ### Non-rigidity in the chart -/

section Rigidity

variable [CharZero K]

/-- `M · diag(2 / (2 + g t), 2)` is again a block: the family is not right-rigid at `p`. -/
theorem not_rightRigidAt_poly (p : Fin 2 → K) (hp : 2 + g * p 0 ≠ 0) :
    ¬ RightRigidAt (evalBlock (polyBlock g)) p := by
  intro h
  let y : Fin 2 → K := ![p 0 / (2 + g * p 0), 2 * p 1]
  have hy : evalBlock (polyBlock g) y = evalBlock (polyBlock g) p *
      dg ((Units.mk0 (2 / (2 + g * p 0)) (div_ne_zero two_ne_zero hp) : Kˣ) : K)
        ((Units.mk0 2 two_ne_zero : Kˣ) : K) := by
    rw [evalBlock_polyBlock, evalBlock_polyBlock]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [block, dg, Matrix.mul_apply, Fin.sum_univ_succ, y] <;> field_simp
    ring
  have h2 := congrArg Units.val (h y _ _ hy).2
  simp only [Units.val_mk0, Units.val_one] at h2
  norm_num at h2

/-- `diag(2, β) · M` with `β = (2 (1 + g) t d − 1 − g t) / ((1 + g) t d)` is again a block: the
family is not left-rigid at `p`. -/
theorem not_leftRigidAt_poly (p : Fin 2 → K) (h1 : (1 + g) * p 0 * p 1 ≠ 0)
    (h2 : 2 * (1 + g) * p 0 * p 1 - 1 - g * p 0 ≠ 0) :
    ¬ LeftRigidAt (evalBlock (polyBlock g)) p := by
  intro h
  set β := (2 * (1 + g) * p 0 * p 1 - 1 - g * p 0) / ((1 + g) * p 0 * p 1) with hβ
  have hβ0 : β ≠ 0 := div_ne_zero h2 h1
  let y : Fin 2 → K := ![p 0, β * p 1]
  have hy : evalBlock (polyBlock g) y =
      dg ((Units.mk0 2 two_ne_zero : Kˣ) : K) ((Units.mk0 β hβ0 : Kˣ) : K) *
        evalBlock (polyBlock g) p := by
    have hα : 1 + g * p 0 - (1 + g) * p 0 * (β * p 1) =
        2 * (1 + g * p 0 - (1 + g) * p 0 * p 1) := by
      have hb : β * ((1 + g) * p 0 * p 1) = 2 * (1 + g) * p 0 * p 1 - 1 - g * p 0 := by
        rw [hβ]; exact div_mul_cancel₀ _ h1
      linear_combination -hb
    rw [evalBlock_polyBlock, evalBlock_polyBlock, pairEquiv_apply, pairEquiv_apply]
    simp only [y, block, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hα]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dg, Matrix.mul_apply, Fin.sum_univ_succ]
    ring
  have h2' := congrArg Units.val (h y _ _ hy).1
  simp only [Units.val_mk0, Units.val_one] at h2'
  norm_num at h2'

/-- The family is not generically right-rigid. -/
theorem not_genericallyRightRigid : ¬ GenericallyRightRigid (polyBlock g) := by
  refine TGL2Algebraic.Generically.not_of_not ⟨C 2 + C g * X 0, ?_, fun p hp ↦ ?_⟩
  · intro h0
    have he := congrArg (eval (0 : Fin 2 → K)) h0
    simp only [map_add, map_mul, eval_C, eval_X, Pi.zero_apply, mul_zero, add_zero,
      map_zero] at he
    norm_num at he
  · exact not_rightRigidAt_poly g p (by simpa using hp)

/-- The family is not generically left-rigid. -/
theorem not_genericallyLeftRigid (hg1 : 1 + g ≠ 0) : ¬ GenericallyLeftRigid (polyBlock g) := by
  refine TGL2Algebraic.Generically.not_of_not
    ⟨(C (1 + g) * X 0 * X 1) * (C (2 * (1 + g)) * X 0 * X 1 - 1 - C g * X 0), ?_,
      fun p hp ↦ ?_⟩
  · intro h0
    have he := congrArg (eval (fun _ ↦ (1 : K))) h0
    simp only [map_mul, map_sub, eval_C, eval_X, map_one, map_zero, mul_one] at he
    have : (1 + g) * (1 + g) = 0 := by linear_combination he
    exact mul_ne_zero hg1 hg1 this
  · simp only [map_mul, map_sub, eval_C, eval_X, map_one, ne_eq, mul_eq_zero, not_or] at hp
    refine not_leftRigidAt_poly g p ?_ ?_
    · exact mul_ne_zero (mul_ne_zero hp.1.1.1 hp.1.1.2) hp.1.2
    · intro h0
      apply hp.2
      linear_combination h0

end Rigidity

/-! ### The counterexample -/

variable (K) in
/-- The 'only if' direction of S-RIGID for polynomial families on affine `n`-space: a family with
nonzero determinant whose local map is birational (generically one output `R` for each input and
one input `R'` for each output) and satisfies the tetrahedron equation generically is generically
right-rigid or generically left-rigid. A candidate statement; false for `n = 2` in characteristic
zero. -/
def SRigidOnlyIf (n : ℕ) : Prop :=
  ∀ (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) K))
    (R R' : Triple (Fin n → K) → Triple (Fin n → K)),
    A.det ≠ 0 →
    (Generically fun x : Fin 3 × Fin n → K ↦
      ∀ q', LocalEquation (evalBlock A) (tripleOf x) q' ↔ q' = R (tripleOf x)) →
    (Generically fun x : Fin 3 × Fin n → K ↦
      ∀ q, LocalEquation (evalBlock A) q (tripleOf x) ↔ q = R' (tripleOf x)) →
    (Generically fun x : Fin 6 × Fin n → K ↦ leftPath R (stateOf x) = rightPath R (stateOf x)) →
    GenericallyRightRigid A ∨ GenericallyLeftRigid A

variable [CharZero K]

/-- **Counterexample to S-RIGID ('only if').** Over every field of characteristic zero and for
`g ≠ 0`, `1 + g ≠ 0`, the polynomial family `[[1 + g t − (1 + g) t d, 0], [t d, d]]` on `𝔸²`
(image: the irreducible surface `a d = d + g c − (1 + g) c d`) has nonzero determinant, a
birational local map `polyMap g` with inverse `polyInvMap g`, satisfies the tetrahedron equation
at a generic state, and is generically rigid on neither side. -/
theorem sRigid_counterexample (hg : g ≠ 0) (hg1 : 1 + g ≠ 0) :
    (polyBlock g).det ≠ 0 ∧
    (Generically fun x : Fin 3 × Fin 2 → K ↦
      ∀ q', LocalEquation (evalBlock (polyBlock g)) (tripleOf x) q' ↔
        q' = polyMap g (tripleOf x)) ∧
    (Generically fun x : Fin 3 × Fin 2 → K ↦
      ∀ q, LocalEquation (evalBlock (polyBlock g)) q (tripleOf x) ↔
        q = polyInvMap g (tripleOf x)) ∧
    (Generically fun x : Fin 6 × Fin 2 → K ↦
      leftPath (polyMap g) (stateOf x) = rightPath (polyMap g) (stateOf x)) ∧
    ¬ GenericallyRightRigid (polyBlock g) ∧ ¬ GenericallyLeftRigid (polyBlock g) :=
  ⟨polyBlock_det_ne_zero g, generically_poly_local_iff g hg hg1,
    generically_poly_inverse_local_iff g hg1,
    (generically_tetrahedron g hg hg1).mono fun _ hx ↦ hx.2,
    not_genericallyRightRigid g, not_genericallyLeftRigid g hg1⟩

/-- **S-RIGID ('only if') is false on the affine plane** in characteristic zero (`g = 1`). -/
theorem not_sRigidOnlyIf_two : ¬ SRigidOnlyIf K 2 := by
  intro h
  have hg1 : (1 : K) + 1 ≠ 0 := by norm_num
  obtain ⟨hA, hloc, hinv, hT, hR, hL⟩ := sRigid_counterexample (1 : K) one_ne_zero hg1
  rcases h _ _ _ hA hloc hinv hT with h' | h'
  exacts [hR h', hL h']

end IntegrableSystems.Simplex.GaugeClass7.Tri
