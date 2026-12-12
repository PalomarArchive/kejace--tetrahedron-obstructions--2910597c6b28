module

public import IntegrableSystems.Simplex.TGL2Algebraic.Generic
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Families of local maps with parameters: one witness for generic parameters

A family of local maps `F a` on labels `Lab`, depending on a parameter `a : Par`, is turned into one
local map `attachMap F` on labels `Par × Lab` that carry the parameter along: a call reads the
parameter of its first input and attaches it to its three outputs. On states all of whose labels
carry the same parameter, the two tetrahedron paths of `attachMap F` are those of `F a` with the
parameter attached (`leftPath_attach`, `rightPath_attach`, `pathsDomain_attach`).

So a rational witness for `attachMap F`, with the parameter among the coordinates, gives a
discrepancy at a generic point of the joint space of parameters and states
(`TGL2Algebraic.RationalLocal.nearAt_discrepancy`). `Generically.slice` turns a generic statement
on a product `K^(P ⊕ L)` into one that holds, for every parameter value outside the zero set of a
nonzero polynomial `c` in the parameters, at a generic point of `K^L`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass8

open MvPolynomial
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.TGL2Algebraic

section Attach

variable {Par Lab : Type*}

/-- The local map on parameter-carrying labels: the parameter of the first input is used and
attached to the three outputs. -/
def attachMap (F : Par → Triple Lab → Triple Lab) (q : Triple (Par × Lab)) : Triple (Par × Lab) :=
  ((q.1.1, (F q.1.1 (q.1.2, q.2.1.2, q.2.2.2)).1),
    (q.1.1, (F q.1.1 (q.1.2, q.2.1.2, q.2.2.2)).2.1),
    (q.1.1, (F q.1.1 (q.1.2, q.2.1.2, q.2.2.2)).2.2))

/-- The domain on parameter-carrying labels: the parameter of the first input is used. -/
def attachDom (D : Par → Triple Lab → Prop) (q : Triple (Par × Lab)) : Prop :=
  D q.1.1 (q.1.2, q.2.1.2, q.2.2.2)

/-- Attach the parameter `a` to every label of a state. -/
def attach (a : Par) (s : State Lab) : State (Par × Lab) := fun k ↦ (a, s k)

variable (F : Par → Triple Lab → Triple Lab) (D : Par → Triple Lab → Prop) (a : Par)

theorem onTriple_attach (i j k : Fin 6) (s : State Lab) :
    onTriple (attachMap F) i j k (attach a s) = attach a (onTriple (F a) i j k s) := by
  funext m
  simp only [onTriple, readTriple, attach, attachMap, Function.update_apply]
  split_ifs <;> rfl

theorem leftPath_attach (s : State Lab) :
    leftPath (attachMap F) (attach a s) = attach a (leftPath (F a) s) := by
  simp only [leftPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple_attach]

theorem rightPath_attach (s : State Lab) :
    rightPath (attachMap F) (attach a s) = attach a (rightPath (F a) s) := by
  simp only [rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple_attach]

theorem attach_injective : Function.Injective (attach (Lab := Lab) a) := by
  intro s t h
  funext k
  exact congrArg Prod.snd (congrFun h k)

theorem pathsDomain_attach (s : State Lab) :
    PathsDomain (attachMap F) (attachDom D) (attach a s) ↔ PathsDomain (F a) (D a) s := by
  simp only [PathsDomain, leftInputs, rightInputs, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
    onTriple_attach]
  refine forall_congr' fun i ↦ ?_
  fin_cases i <;> rfl

end Attach

section Slice

variable {K : Type*} [Field K] {P L : Type*}

/-- Evaluation of a polynomial on `P ⊕ L` in two stages: first the `P`-coordinates, giving a
polynomial on `L` with coefficients specialized at `p`, then the `L`-coordinates. -/
theorem eval_map_sumRingEquiv (D : MvPolynomial (L ⊕ P) K) (p : P → K) (x : L → K) :
    eval x (map (eval p) (sumRingEquiv K L P D)) = eval (Sum.elim x p) D := by
  induction D using MvPolynomial.induction_on with
  | C a => simp [sumRingEquiv_C]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    rcases i with i | i
    · simp [hf, sumRingEquiv_X_inl]
    · simp [hf, sumRingEquiv_X_inr]

/-- **Slicing a generic statement.** If `Q` holds at a generic point of `K^(P ⊕ L)`, there is a
nonzero polynomial `c` in the `P`-coordinates such that for every `p` with `c(p) ≠ 0`, `Q p`
holds at a generic point of `K^L`. -/
theorem Generically.slice {Q : (P → K) → (L → K) → Prop}
    (h : Generically fun y : L ⊕ P → K ↦ Q (y ∘ Sum.inr) (y ∘ Sum.inl)) :
    ∃ c : MvPolynomial P K, c ≠ 0 ∧ ∀ p, eval p c ≠ 0 → Generically (Q p) := by
  obtain ⟨D, hD, H⟩ := h
  have hD' : sumRingEquiv K L P D ≠ 0 := fun h0 ↦
    hD ((sumRingEquiv K L P).injective (by rw [h0, map_zero]))
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hD'
  refine ⟨(sumRingEquiv K L P D).coeff m, hm, fun p hp ↦ ?_⟩
  refine ⟨map (eval p) (sumRingEquiv K L P D), ?_, fun x hx ↦ ?_⟩
  · intro h0
    have := congrArg (fun q : MvPolynomial L K ↦ q.coeff m) h0
    rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at this
    exact hp this
  · rw [eval_map_sumRingEquiv] at hx
    exact H _ hx

omit [Field K] in
/-- A nonzero polynomial in one variable, written on `Unit`, has finitely many zeros. -/
theorem finite_zeros_unit [Field K] {c : MvPolynomial Unit K} (hc : c ≠ 0) :
    {g : K | eval (fun _ ↦ g) c = 0}.Finite := by
  set f : Polynomial K := MvPolynomial.uniqueAlgEquiv K Unit c with hf
  have hf0 : f ≠ 0 := fun h0 ↦ hc ((MvPolynomial.uniqueAlgEquiv K Unit).injective
    (by rw [← hf, h0, map_zero]))
  refine (Polynomial.finite_setOfPred_isRoot hf0).subset fun g hg ↦ ?_
  simp only [Set.mem_ofPred_eq] at hg ⊢
  rw [Polynomial.IsRoot, Polynomial.eval, hf, MvPolynomial.eval₂_const_uniqueAlgEquiv]
  rw [← hg]
  rfl

end Slice

end IntegrableSystems.Simplex.GaugeClass8
