module

public import IntegrableSystems.Simplex.TGL2Birational.Witness
public import IntegrableSystems.Simplex.GaugeFourSimplex.Generic

/-!
# The family `[[b + c, b, 0], [c, d, 0], [0, 0, 1]]` fails the 4-simplex equation generically

The local map `localMap = suspend TGL2Birational.localMap` is the suspension of the birational
tetrahedron-type map of `TGL2Birational`. By `fourSimplex_iff` (`Suspension.lean`) its
4-simplex equation at a state holds exactly when the tetrahedron equation of the three-label
map holds at the labels on the slots `0, 1, 2, 4, 5, 7`.

* `witness`: the ten labels; slots `0, 1, 2, 4, 5, 7` carry the tetrahedron witness of
  `TGL2Birational/Witness.lean`, slots `3, 6, 8` the labels `(-1, 1, -2), (-1, -1, 1),
  (-2, 1, 1)`, slot `9` the label `(1, 0, 1)`.
* `pathsRegular_witness`: all ten local steps of the two 4-simplex paths lie in `Domain`.
* `leftPath_ne_rightPath`: the two 4-simplex paths end at different states (the label of slot
  0 is `(2, -2, -8/5)` on the left path and `(2/3, -2/3, -8/15)` on the right path).
* `generically_discrepancy`: for a generic state in `K³⁰` all ten local steps lie in `Domain`
  and the two paths end at different states. This is proved from the generic tetrahedron
  discrepancy of `TGL2Birational`, pulled back along the slot inclusion, and does not need
  a 4-simplex version of `RationalLocal`.
* `not_generically_fourSimplex`: the 4-simplex equation does not hold generically.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeFourSimplex

open MvPolynomial
open IntegrableSystems.Simplex.FourSimplex (PathsRegular)
open IntegrableSystems.Simplex.TGL2Algebraic (Generically)
open IntegrableSystems.Simplex.TGL2Birational (Label labelOf coordTriple blockDet Entries)

variable (K : Type*) [Field K]

/-- The three labels on the slots `3, 6, 8` of the witness. -/
def restTriple : Triple (Label K) := ((-1, 1, -2), (-1, -1, 1), (-2, 1, 1))

/-- The four labels on the slots `3, 6, 8, 9` of the witness. -/
def restLabels : Fin 4 → Label K :=
  ![(restTriple K).1, (restTriple K).2.1, (restTriple K).2.2, (1, 0, 1)]

/-- The witness state of the 4-simplex equation. -/
def witness : FourSimplex.State (Label K) := embed (TGL2Birational.witness K) (restLabels K)

theorem blockDet_ne_zero_of {l : Label K} (h : (TGL2Birational.block l).det ≠ 0) :
    blockDet l ≠ 0 := by
  rwa [TGL2Birational.block_det] at h

variable [CharZero K]

theorem domain_restTriple : TGL2Birational.Domain (restTriple K) := by
  simp only [restTriple, TGL2Birational.Domain, TGL2Birational.reverse, Entries.guard,
    Entries.Q, Entries.N, Entries.G, Entries.S, Entries.P, Entries.E, Entries.Δ, Entries.det]
  norm_num

/-- All ten local steps of the two 4-simplex paths of the witness lie in `Domain`. -/
theorem pathsRegular_witness : PathsRegular (localMap (K := K)) Domain (witness K) := by
  have hd := domain_restTriple K
  obtain ⟨d0, d1, d2⟩ := TGL2Birational.det_ne_zero_of_domain _ hd
  obtain ⟨d0', d1', d2'⟩ := TGL2Birational.localMap_det_ne_zero _ hd
  exact pathsRegular_of _ _ _ _ _ (TGL2Birational.pathsDomain_witness K) hd
    (blockDet_ne_zero_of K d0) (blockDet_ne_zero_of K d1) (blockDet_ne_zero_of K d2)
    (by simp [restLabels, blockDet]) (blockDet_ne_zero_of K d0') (blockDet_ne_zero_of K d1')
    (blockDet_ne_zero_of K d2')

/-- The two 4-simplex paths of the witness end at different states. -/
theorem leftPath_ne_rightPath :
    FourSimplex.leftPath (localMap (K := K)) (witness K) ≠
      FourSimplex.rightPath (localMap (K := K)) (witness K) := fun h ↦
  TGL2Birational.leftPath_ne_rightPath K ((fourSimplex_iff _ _ _).mp h)

/-- The explicit local map of the family is not a 4-simplex map. -/
theorem not_fourSimplexMap :
    ¬ ∀ x : FourSimplex.State (Label K),
      FourSimplex.leftPath (localMap (K := K)) x = FourSimplex.rightPath (localMap (K := K)) x :=
  fun h ↦ leftPath_ne_rightPath K (h (witness K))

/-- The state with coordinates `x`. -/
def coordState (x : Fin 10 × Fin 3 → K) : FourSimplex.State (Label K) := labelOf x

/-- The six slots `0, 1, 2, 4, 5, 7` that carry the tetrahedron state. -/
def slots6 : Fin 6 → Fin 10 := ![0, 1, 2, 4, 5, 7]

/-- The three slots `3, 6, 8` acted on by the fifth support. -/
def slots3 : Fin 3 → Fin 10 := ![3, 6, 8]

theorem slots6_injective : Function.Injective slots6 := by decide

theorem slots3_injective : Function.Injective slots3 := by decide

omit [Field K] [CharZero K] in
theorem coordState_eq (x : Fin 10 × Fin 3 → K) :
    coordState K x =
      embed (TGL2Birational.coordState (x ∘ Prod.map slots6 id)) (restrictE (coordState K x)) := by
  funext i
  fin_cases i <;> rfl

/-- **Generic 4-simplex discrepancy.** For a generic state of the family
`[[b + c, b, 0], [c, d, 0], [0, 0, 1]]`, all ten local steps of the two 4-simplex paths lie in
the domain of local uniqueness, and the two paths end at different states. -/
theorem generically_discrepancy :
    Generically fun x : Fin 10 × Fin 3 → K ↦
      PathsRegular (localMap (K := K)) Domain (coordState K x) ∧
        FourSimplex.leftPath (localMap (K := K)) (coordState K x) ≠
          FourSimplex.rightPath (localMap (K := K)) (coordState K x) := by
  have h3 := generically_comap _ (slots6_injective.prodMap Function.injective_id)
    (TGL2Birational.generically_discrepancy K)
  have hE := generically_comap _ (slots3_injective.prodMap Function.injective_id)
    (generically_domain3 (K := K))
  refine ((h3.and hE).and (generically_det (9 : Fin 10))).mono fun x hx ↦ ?_
  obtain ⟨⟨⟨hp, hne⟩, he⟩, h9⟩ := hx
  obtain ⟨d0, d1, d2⟩ := TGL2Birational.det_ne_zero_of_domain _ he
  obtain ⟨d0', d1', d2'⟩ := TGL2Birational.localMap_det_ne_zero _ he
  rw [coordState_eq K x]
  exact ⟨pathsRegular_of _ _ _ _ _ hp he (blockDet_ne_zero_of K d0) (blockDet_ne_zero_of K d1)
      (blockDet_ne_zero_of K d2) h9 (blockDet_ne_zero_of K d0') (blockDet_ne_zero_of K d1')
      (blockDet_ne_zero_of K d2'),
    fun h ↦ hne ((fourSimplex_iff _ _ _).mp h)⟩

/-- The functional 4-simplex equation is not a generic identity for the local map of the
family `[[b + c, b, 0], [c, d, 0], [0, 0, 1]]`. -/
theorem not_generically_fourSimplex :
    ¬ Generically fun x : Fin 10 × Fin 3 → K ↦
      FourSimplex.leftPath (localMap (K := K)) (coordState K x) =
        FourSimplex.rightPath (localMap (K := K)) (coordState K x) :=
  TGL2Algebraic.Generically.not_of_not ((generically_discrepancy K).mono fun _ hx ↦ hx.2)

end IntegrableSystems.Simplex.GaugeFourSimplex
