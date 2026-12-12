module

public import IntegrableSystems.Simplex.TGL2BirCurveClass.UniqueRational
public import IntegrableSystems.Simplex.TGL2BirCurveGeneric.ClassificationLocal

/-!
# The local equation of a curve family as a polynomial system over a one-parameter slice

Let `A(t) = [[a(t), b(t)], [c(t), d(t)]]` (`curveBlock a b c d`) with `a, b, c, d ∈ K[t]`. Feed the
local equation `A₁₂(u) A₁₃(v) A₂₃(w) = A₂₃(z) A₁₃(y) A₁₂(x)` an input triple `P(y₀)` given by three
polynomials `P = (P₀, P₁, P₂)` in a parameter `y₀` (for example `(x, y₀, z)` or `(y₀, y, z)` with
the other two labels fixed). Its nine entries, as polynomials in the unknowns `(u, v, w)` with
coefficients in `K[y]`, form the system `localSystem a b c d P`, and
`isSol_localSystem_iff` identifies its solutions at `y₀` with the outputs of the local equation
at the input `P(y₀)`.

* `exists_rational_output`: over an algebraically closed field of characteristic zero, if the
  output is unique at every input `P(y₀)` with `y₀` in an infinite set `S`, then each output
  coordinate is a rational function of `y₀` on `S` (outside the roots of a nonzero polynomial).
  This is `exists_rational_of_unique` (`UniqueRational.lean`) for `localSystem`.
* `generically_slice`, `generically_slice_mid`, `generically_slice_first`: a property that holds
  for generic `(x, y, z) ∈ K³` holds, for generic values of two of the labels, at all but
  finitely many values of the third.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TGL2BirCurveClass

open Polynomial
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2BirCurveGeneric.Classification (curveBlock)
open IntegrableSystems.Simplex.TGL2Algebraic (Generically)

variable {K : Type*} [Field K]

section Emb

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (M : Matrix (Fin 2) (Fin 2) R)

theorem map_emb12 : (emb12 M).map f = emb12 (M.map f) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb12]

theorem map_emb13 : (emb13 M).map f = emb13 (M.map f) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb13]

theorem map_emb23 : (emb23 M).map f = emb23 (M.map f) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [emb23]

end Emb

/-- The polynomial `a` evaluated at the unknown `V_i`. -/
noncomputable def atVar (a : K[X]) (i : Fin 3) : MvPolynomial (Fin 3) K[X] :=
  a.eval₂ (MvPolynomial.C.comp Polynomial.C) (MvPolynomial.X i)

/-- Specialize the parameter to `y₀` and the unknowns to `p`. -/
noncomputable def evalAt (y₀ : K) (p : Fin 3 → K) : MvPolynomial (Fin 3) K[X] →+* K :=
  (MvPolynomial.eval p).comp (spec y₀)

theorem evalAt_atVar (y₀ : K) (p : Fin 3 → K) (a : K[X]) (i : Fin 3) :
    evalAt y₀ p (atVar a i) = a.eval (p i) := by
  rw [atVar, Polynomial.hom_eval₂]
  have h1 : (evalAt y₀ p).comp (MvPolynomial.C.comp Polynomial.C) = RingHom.id K := by
    ext r
    simp [evalAt]
  rw [h1, eval₂_id]
  simp [evalAt]

theorem evalAt_C (y₀ : K) (p : Fin 3 → K) (P : K[X]) :
    evalAt y₀ p (MvPolynomial.C P) = P.eval y₀ := by
  simp [evalAt]

/-- The block at the unknown `V_i`. -/
noncomputable def blockVar (a b c d : K[X]) (i : Fin 3) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3) K[X]) :=
  !![atVar a i, atVar b i; atVar c i, atVar d i]

/-- The block at the input label `P(y)`. -/
noncomputable def blockIn (a b c d P : K[X]) : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3) K[X]) :=
  !![MvPolynomial.C (a.comp P), MvPolynomial.C (b.comp P);
    MvPolynomial.C (c.comp P), MvPolynomial.C (d.comp P)]

theorem map_blockVar (a b c d : K[X]) (i : Fin 3) (y₀ : K) (p : Fin 3 → K) :
    (blockVar a b c d i).map (evalAt y₀ p) = curveBlock a b c d (p i) := by
  ext r s
  fin_cases r <;> fin_cases s <;> simp [blockVar, curveBlock, evalAt_atVar]

theorem map_blockIn (a b c d P : K[X]) (y₀ : K) (p : Fin 3 → K) :
    (blockIn a b c d P).map (evalAt y₀ p) = curveBlock a b c d (P.eval y₀) := by
  ext r s
  fin_cases r <;> fin_cases s <;> simp [blockIn, curveBlock, evalAt_C, eval_comp]

/-- The difference of the two sides of the local equation, with unknown output. -/
noncomputable def localMatrix (a b c d : K[X]) (P : Fin 3 → K[X]) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) K[X]) :=
  emb12 (blockVar a b c d 0) * emb13 (blockVar a b c d 1) * emb23 (blockVar a b c d 2) -
    emb23 (blockIn a b c d (P 2)) * emb13 (blockIn a b c d (P 1)) * emb12 (blockIn a b c d (P 0))

/-- The nine entries of the local equation as polynomials in the output over `K[y]`. -/
noncomputable def localSystem (a b c d : K[X]) (P : Fin 3 → K[X]) :
    Set (MvPolynomial (Fin 3) K[X]) :=
  Set.range fun ij : Fin 3 × Fin 3 ↦ localMatrix a b c d P ij.1 ij.2

/-- The input triple `P(y₀)`. -/
def inTriple (P : Fin 3 → K[X]) (y₀ : K) : Triple K :=
  ((P 0).eval y₀, (P 1).eval y₀, (P 2).eval y₀)

/-- The coordinates of a triple. -/
def outCoord (q : Triple K) : Fin 3 → K := ![q.1, q.2.1, q.2.2]

theorem isSol_localSystem_iff (a b c d : K[X]) (P : Fin 3 → K[X]) (y₀ : K) (p : Fin 3 → K) :
    IsSol (localSystem a b c d P) y₀ p ↔
      LocalEquation (curveBlock a b c d) (inTriple P y₀) (p 0, p 1, p 2) := by
  have hmap : (evalAt y₀ p).mapMatrix (localMatrix a b c d P) =
      emb12 (curveBlock a b c d (p 0)) * emb13 (curveBlock a b c d (p 1)) *
          emb23 (curveBlock a b c d (p 2)) -
        emb23 (curveBlock a b c d ((P 2).eval y₀)) * emb13 (curveBlock a b c d ((P 1).eval y₀)) *
          emb12 (curveBlock a b c d ((P 0).eval y₀)) := by
    simp only [localMatrix, map_sub, map_mul, RingHom.mapMatrix_apply, map_emb12, map_emb13,
      map_emb23, map_blockVar, map_blockIn]
  constructor
  · intro h
    have h0 : (evalAt y₀ p).mapMatrix (localMatrix a b c d P) = 0 := by
      ext i j
      exact h _ ⟨(i, j), rfl⟩
    rw [hmap, sub_eq_zero] at h0
    exact h0
  · rintro h f ⟨⟨i, j⟩, rfl⟩
    have h0 : (evalAt y₀ p).mapMatrix (localMatrix a b c d P) = 0 := by
      rw [hmap]
      exact sub_eq_zero.mpr h
    exact congrFun (congrFun h0 i) j

/-- The output is unique at the input `q`. -/
def UniqueAt (A : K → Matrix (Fin 2) (Fin 2) K) (R : Triple K → Triple K) (q : Triple K) : Prop :=
  ∀ q', LocalEquation A q q' ↔ q' = R q

/-- **Unique outputs along a slice are rational.** Over an algebraically closed field of
characteristic zero, if the output of the local equation is unique at the inputs `P(y)` for
`y` in an infinite set `S`, then every output coordinate is a rational function of `y` on `S`
outside the roots of a nonzero polynomial `D`. -/
theorem exists_rational_output [IsAlgClosed K] [CharZero K] (a b c d : K[X]) (P : Fin 3 → K[X])
    (R : Triple K → Triple K) (S : Set K) (hS : S.Infinite)
    (h : ∀ y ∈ S, UniqueAt (curveBlock a b c d) R (inTriple P y)) (j : Fin 3) :
    ∃ N D : K[X], D ≠ 0 ∧
      ∀ y ∈ S, D.eval y ≠ 0 → outCoord (R (inTriple P y)) j * D.eval y = N.eval y := by
  obtain ⟨N, D, hD, H⟩ := exists_rational_of_unique (localSystem a b c d P) S hS
    (fun y ↦ outCoord (R (inTriple P y))) fun y hy p ↦ by
      rw [isSol_localSystem_iff, h y hy]
      constructor
      · intro e
        rw [← e]
        funext i
        fin_cases i <;> rfl
      · intro e
        rw [e]
        rfl
  exact ⟨N j, D, hD, fun y hy hy0 ↦ H y hy hy0 j⟩

section Slices

/-- **Slices of a generic property.** If `Pr` holds for generic points of `K³`, then for
generic `pt ∈ K²` it holds at `(t, pt) ∘ k` for all but finitely many `t`. -/
theorem generically_slice {Pr : (Fin 3 → K) → Prop} (h : Generically Pr) (k : Fin 3 → Fin 3)
    (hk : Function.Injective k) :
    Generically fun pt : Fin 2 → K ↦ {t : K | ¬ Pr ((Fin.cons t pt : Fin 3 → K) ∘ k)}.Finite := by
  classical
  obtain ⟨D, hD, H⟩ := h
  set D' : MvPolynomial (Fin 3) K := MvPolynomial.rename k D
  have hD' : D' ≠ 0 := fun h0 ↦ hD (MvPolynomial.rename_injective k hk (by rw [map_zero]; exact h0))
  set Q := MvPolynomial.finSuccEquiv K 2 D'
  have hQ : Q ≠ 0 := by
    intro h0
    exact hD' ((MvPolynomial.finSuccEquiv K 2).injective (by rw [map_zero]; exact h0))
  refine ⟨Q.leadingCoeff, leadingCoeff_ne_zero.mpr hQ, fun pt hpt ↦ ?_⟩
  set Qp := Q.map (MvPolynomial.eval pt)
  have hQp : Qp ≠ 0 := by
    intro h0
    have e := congrArg (fun r ↦ r.coeff Q.natDegree) h0
    simp only [Qp, Polynomial.coeff_map, coeff_zero] at e
    exact hpt e
  refine (Qp.roots.toFinset.finite_toSet).subset fun t ht ↦ ?_
  have hne : MvPolynomial.eval ((Fin.cons t pt : Fin 3 → K) ∘ k) D = 0 := by
    by_contra hne
    exact ht (H _ hne)
  rw [← MvPolynomial.eval_rename, MvPolynomial.eval_eq_eval_mv_eval'] at hne
  simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hQp, IsRoot.def]
  exact hne

/-- The middle slice: generic outer labels, all but finitely many middle labels. -/
theorem generically_slice_mid {Pr : Triple K → Prop}
    (h : Generically fun q : Fin 3 → K ↦ Pr (q 0, q 1, q 2)) :
    Generically fun pt : Fin 2 → K ↦ {y : K | ¬ Pr (pt 0, y, pt 1)}.Finite := by
  have hk : Function.Injective (![1, 0, 2] : Fin 3 → Fin 3) := by decide
  refine (generically_slice h _ hk).mono fun pt hpt ↦ ?_
  convert hpt using 3
  rfl

/-- The first slice: generic labels `(y, z)`, all but finitely many first labels. -/
theorem generically_slice_first {Pr : Triple K → Prop}
    (h : Generically fun q : Fin 3 → K ↦ Pr (q 0, q 1, q 2)) :
    Generically fun pt : Fin 2 → K ↦ {x : K | ¬ Pr (x, pt 0, pt 1)}.Finite := by
  refine (generically_slice h id Function.injective_id).mono fun pt hpt ↦ ?_
  convert hpt using 3
  rfl

end Slices

theorem inTriple_mid (x z y : K) :
    inTriple ![Polynomial.C x, Polynomial.X, Polynomial.C z] y = (x, y, z) := by
  simp [inTriple]

theorem inTriple_first (y z x : K) :
    inTriple ![Polynomial.X, Polynomial.C y, Polynomial.C z] x = (x, y, z) := by
  simp [inTriple]

end IntegrableSystems.Simplex.TGL2BirCurveClass
