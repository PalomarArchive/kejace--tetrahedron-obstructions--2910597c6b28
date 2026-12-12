module

public import IntegrableSystems.Simplex.TGL2Birational.Generic
public import IntegrableSystems.Simplex.GaugeFourSimplex.Family

/-!
# The family `[[b + c, b, 0], [c, d, 0], [0, 0, 1]]`: generic uniqueness in both directions

Over a field of characteristic zero, with `Generically` as in `TGL2Algebraic/Generic.lean`:

* `generically_local_iff`: for generic input `(x, y, z, t) ∈ K¹²`, all four blocks are
  invertible and the local tetrahedron equation has exactly one solution among all candidate
  outputs, namely `localMap (x, y, z, t)`, whose blocks are again invertible.
* `generically_inverse_local_iff`: the same for generic output and the input `invMap`.

Both follow from the three-label statements of `TGL2Birational/Generic.lean`, pulled back
along a coordinate inclusion (`generically_comap`), and the nonvanishing of the fourth
determinant.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeFourSimplex

open MvPolynomial
open IntegrableSystems.Simplex.TGL2Algebraic (Generically)
open IntegrableSystems.Simplex.TGL2Birational (Label labelOf coordTriple blockDet)

variable {K : Type*} [Field K]

/-- A generic property pulls back along an injective map of coordinates. -/
theorem generically_comap {σ τ : Type*} {P : (σ → K) → Prop} (f : σ → τ)
    (hf : Function.Injective f) (h : Generically P) : Generically fun x : τ → K ↦ P (x ∘ f) := by
  obtain ⟨D, hD, H⟩ := h
  refine ⟨rename f D, fun h0 ↦ hD (rename_injective f hf (by rw [h0, map_zero])),
    fun x hx ↦ H _ ?_⟩
  rwa [eval_rename] at hx

/-- The determinant of the block of label `k`, as a polynomial in the coordinates. -/
noncomputable def detPoly {ι : Type*} (k : ι) : MvPolynomial (ι × Fin 3) K :=
  (X (k, 0) + X (k, 1)) * X (k, 2) - X (k, 0) * X (k, 1)

theorem eval_detPoly {ι : Type*} (x : ι × Fin 3 → K) (k : ι) :
    eval x (detPoly k) = blockDet (labelOf x k) := by
  simp [detPoly, blockDet, labelOf]

/-- The determinant of a block is generically nonzero: its value at the label `(1, 0, 1)` is
`1`. -/
theorem generically_det {ι : Type*} (k : ι) :
    Generically fun x : ι × Fin 3 → K ↦ blockDet (labelOf x k) ≠ 0 := by
  refine ⟨detPoly k, fun h ↦ ?_, fun x hx ↦ by rwa [eval_detPoly] at hx⟩
  have he := congrArg (eval fun p : ι × Fin 3 ↦ if p.2 = 1 then (0 : K) else 1) h
  simp [detPoly] at he

/-- The three-label domain is generic. -/
theorem generically_domain3 [CharZero K] :
    Generically fun y : Fin 3 × Fin 3 → K ↦ TGL2Birational.Domain (coordTriple y) :=
  ⟨TGL2Birational.guardPoly, TGL2Birational.guardPoly_ne_zero, fun y hy ↦ by
    show (TGL2Birational.reverse (coordTriple y)).guard ≠ 0
    rw [← TGL2Birational.eval_guardPoly]; exact hy⟩

/-- The three-label inverse domain is generic. -/
theorem generically_invDomain3 [CharZero K] :
    Generically fun y : Fin 3 × Fin 3 → K ↦ TGL2Birational.InvDomain (coordTriple y) :=
  ⟨TGL2Birational.invGuardPoly, TGL2Birational.invGuardPoly_ne_zero, fun y hy ↦ by
    show (TGL2Birational.forward (coordTriple y)).tr.guard ≠ 0
    rw [← TGL2Birational.eval_invGuardPoly]; exact hy⟩

/-- The quadruple with coordinates `x`. -/
def coordQuad (x : Fin 4 × Fin 3 → K) : Quadruple (Label K) :=
  (labelOf x 0, labelOf x 1, labelOf x 2, labelOf x 3)

/-- The first three of four labels. -/
def first3 : Fin 3 → Fin 4 := ![0, 1, 2]

theorem first3_injective : Function.Injective first3 := by decide

/-- The domain of the four-label local map is generic. -/
theorem generically_domain [CharZero K] :
    Generically fun x : Fin 4 × Fin 3 → K ↦ Domain (coordQuad x) :=
  ((generically_comap _ (first3_injective.prodMap Function.injective_id)
    generically_domain3).and (generically_det 3)).mono fun _ hx ↦ ⟨hx.1, hx.2⟩

/-- The domain of the four-label inverse local map is generic. -/
theorem generically_invDomain [CharZero K] :
    Generically fun x : Fin 4 × Fin 3 → K ↦ InvDomain (coordQuad x) :=
  ((generically_comap _ (first3_injective.prodMap Function.injective_id)
    generically_invDomain3).and (generically_det 3)).mono fun _ hx ↦ ⟨hx.1, hx.2⟩

/-- **Generic uniqueness of the output.** Over a field of characteristic zero and for generic
input, the four input blocks are invertible, the local tetrahedron equation holds exactly for
the output `localMap` among all candidate outputs, and the four output blocks are invertible. -/
theorem generically_local_iff [CharZero K] :
    Generically fun x : Fin 4 × Fin 3 → K ↦
      ((block3 (coordQuad x).1).det ≠ 0 ∧ (block3 (coordQuad x).2.1).det ≠ 0 ∧
        (block3 (coordQuad x).2.2.1).det ≠ 0 ∧ (block3 (coordQuad x).2.2.2).det ≠ 0) ∧
      (∀ q' : Quadruple (Label K),
        LocalEquation4 block3 (coordQuad x) q' ↔ q' = localMap (coordQuad x)) ∧
      ((block3 (localMap (coordQuad x)).1).det ≠ 0 ∧
        (block3 (localMap (coordQuad x)).2.1).det ≠ 0 ∧
        (block3 (localMap (coordQuad x)).2.2.1).det ≠ 0 ∧
        (block3 (localMap (coordQuad x)).2.2.2).det ≠ 0) :=
  generically_domain.mono fun _ hd ↦
    ⟨det_ne_zero_of_domain _ hd, local_iff _ hd, localMap_det_ne_zero _ hd⟩

/-- **Generic uniqueness of the input.** Over a field of characteristic zero and for generic
output, the four output blocks are invertible, the local tetrahedron equation holds exactly for
the input `invMap` among all candidate inputs, and the four input blocks are invertible. -/
theorem generically_inverse_local_iff [CharZero K] :
    Generically fun x : Fin 4 × Fin 3 → K ↦
      ((block3 (coordQuad x).1).det ≠ 0 ∧ (block3 (coordQuad x).2.1).det ≠ 0 ∧
        (block3 (coordQuad x).2.2.1).det ≠ 0 ∧ (block3 (coordQuad x).2.2.2).det ≠ 0) ∧
      (∀ q : Quadruple (Label K),
        LocalEquation4 block3 q (coordQuad x) ↔ q = invMap (coordQuad x)) ∧
      ((block3 (invMap (coordQuad x)).1).det ≠ 0 ∧
        (block3 (invMap (coordQuad x)).2.1).det ≠ 0 ∧
        (block3 (invMap (coordQuad x)).2.2.1).det ≠ 0 ∧
        (block3 (invMap (coordQuad x)).2.2.2).det ≠ 0) :=
  generically_invDomain.mono fun _ hd ↦
    ⟨det_ne_zero_of_invDomain _ hd, inverse_local_iff _ hd, invMap_det_ne_zero _ hd⟩

end IntegrableSystems.Simplex.GaugeFourSimplex
