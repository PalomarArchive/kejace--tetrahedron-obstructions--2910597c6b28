module

public import IntegrableSystems.Simplex.NSimplex.Relabel
public import IntegrableSystems.Simplex.FourSimplexRefactorization
public import Mathlib.Data.Fintype.Prod

/-!
# The case `N = 4`: the functional 4-simplex equation

The ten edges of the complete graph on `0, …, 4`, in lexicographic order, are the ten factor
labels of `FourSimplexRefactorization.lean` (`rk4`). The five vertex stars are the supports
`(1234)`, `(1567)`, `(2589)`, `(368,10)`, `(479,10)` of `FourSimplex.lean` (Konstantinou-Rizos,
arXiv:2303.13333, eq. (3)), in the same order, and the left/right N-simplex paths are its paths
A–E and E–A (`leftPath_lift4`, `rightPath_lift4`). Hence the general N-simplex equation at
`N = 4` is the functional 4-simplex equation (`isNSimplexMap_lift4_iff`), and the general
recovery theorem implies `FourSimplex.Refactorization.fourSimplex_of_refactorization` with
exactly its hypotheses (`fourSimplex_of_refactorization_of_nSimplex`).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.NSimplex

variable {X : Type*}

/-- Lexicographic rank of an edge of `K₅`. -/
def rk4 (e : Edge 4) : Fin 10 :=
  (![![0, 0, 1, 2, 3], ![0, 0, 4, 5, 6], ![0, 0, 0, 7, 8], ![0, 0, 0, 0, 9], ![0, 0, 0, 0, 0]] :
    Fin 5 → Fin 5 → Fin 10) e.1.1 e.1.2

/-- The edge of `K₅` with a given lexicographic rank. -/
def unrk4 : Fin 10 → Edge 4 :=
  ![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩, ⟨(0, 4), by decide⟩,
    ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(1, 4), by decide⟩, ⟨(2, 3), by decide⟩,
    ⟨(2, 4), by decide⟩, ⟨(3, 4), by decide⟩]

/-- The ranks of the vertex stars: the five supports A–E of `FourSimplex.lean`. -/
def star4 : Fin 5 → Fin 4 → Fin 10 :=
  ![![0, 1, 2, 3], ![0, 4, 5, 6], ![1, 4, 7, 8], ![2, 5, 7, 9], ![3, 6, 8, 9]]

theorem rk4_unrk4 : ∀ i, rk4 (unrk4 i) = i := by decide

theorem unrk4_rk4 : ∀ e, unrk4 (rk4 e) = e := by decide

theorem rk4_starEdge : ∀ v m, rk4 (starEdge v m) = star4 v m := by decide

theorem rk4_ne_of_not_incident : ∀ v e, ¬ Incident v e → ∀ m, rk4 e ≠ star4 v m := by decide

theorem allEdges_map_rk4 : (allEdges 4).map rk4 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide

theorem disjointEdges_rk4 : ∀ e f : Edge 4, EdgeDisjoint e f →
    FourSimplex.Refactorization.DisjointEdges (rk4 e) (rk4 f) := by
  decide

/-- A quadruple map as a map of `Fin 4`-tuples. -/
def lift4 (R : Quadruple X → Quadruple X) (q : Fin 4 → X) : Fin 4 → X :=
  ![(R (q 0, q 1, q 2, q 3)).1, (R (q 0, q 1, q 2, q 3)).2.1, (R (q 0, q 1, q 2, q 3)).2.2.1,
    (R (q 0, q 1, q 2, q 3)).2.2.2]

theorem step_lift4 (R : Quadruple X → Quadruple X) (v : Fin 5) (i j k l : Fin 10)
    (hi : star4 v 0 = i) (hj : star4 v 1 = j) (hk : star4 v 2 = k) (hl : star4 v 3 = l)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (y : Fin 10 → X) :
    step (lift4 R) v (y ∘ rk4) = onQuadruple R i j k l y ∘ rk4 := by
  have hr := onQuadruple_read R i j k l y hij hik hil hjk hjl hkl
  have c₀ : onQuadruple R i j k l y i = (R (y i, y j, y k, y l)).1 := congrArg Prod.fst hr
  have c₁ : onQuadruple R i j k l y j = (R (y i, y j, y k, y l)).2.1 :=
    congrArg (fun t ↦ t.2.1) hr
  have c₂ : onQuadruple R i j k l y k = (R (y i, y j, y k, y l)).2.2.1 :=
    congrArg (fun t ↦ t.2.2.1) hr
  have c₃ : onQuadruple R i j k l y l = (R (y i, y j, y k, y l)).2.2.2 :=
    congrArg (fun t ↦ t.2.2.2) hr
  refine step_comp rk4 (lift4 R) v (onQuadruple R i j k l) y (fun m ↦ ?_) (fun e he ↦ ?_)
  · simp only [rk4_starEdge]
    fin_cases m <;> simp [lift4, hi, hj, hk, hl, c₀, c₁, c₂, c₃]
  · have h := rk4_ne_of_not_incident v e he
    exact onQuadruple_of_ne R i j k l (rk4 e) y (hi ▸ h 0) (hj ▸ h 1) (hk ▸ h 2) (hl ▸ h 3)

section Paths

variable (R : Quadruple X → Quadruple X)

theorem step_lift4_A (z : Fin 10 → X) :
    step (lift4 R) 0 (z ∘ rk4) = FourSimplex.stepA R z ∘ rk4 :=
  step_lift4 R 0 0 1 2 3 rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) z

theorem step_lift4_B (z : Fin 10 → X) :
    step (lift4 R) 1 (z ∘ rk4) = FourSimplex.stepB R z ∘ rk4 :=
  step_lift4 R 1 0 4 5 6 rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) z

theorem step_lift4_C (z : Fin 10 → X) :
    step (lift4 R) 2 (z ∘ rk4) = FourSimplex.stepC R z ∘ rk4 :=
  step_lift4 R 2 1 4 7 8 rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) z

theorem step_lift4_D (z : Fin 10 → X) :
    step (lift4 R) 3 (z ∘ rk4) = FourSimplex.stepD R z ∘ rk4 :=
  step_lift4 R 3 2 5 7 9 rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) z

theorem step_lift4_E (z : Fin 10 → X) :
    step (lift4 R) 4 (z ∘ rk4) = FourSimplex.stepE R z ∘ rk4 :=
  step_lift4 R 4 3 6 8 9 rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) z

theorem finRange_five : List.finRange (4 + 1) = [0, 1, 2, 3, 4] := by decide

theorem finRange_five_reverse : (List.finRange (4 + 1)).reverse = [4, 3, 2, 1, 0] := by decide

theorem leftPath_lift4 (y : Fin 10 → X) :
    leftPath (lift4 R) (y ∘ rk4) = FourSimplex.leftPath R y ∘ rk4 := by
  simp only [NSimplex.leftPath, run, finRange_five, List.foldl, step_lift4_A, step_lift4_B,
    step_lift4_C, step_lift4_D, step_lift4_E]
  rfl

theorem rightPath_lift4 (y : Fin 10 → X) :
    rightPath (lift4 R) (y ∘ rk4) = FourSimplex.rightPath R y ∘ rk4 := by
  simp only [NSimplex.rightPath, run, finRange_five_reverse, List.foldl, step_lift4_A,
    step_lift4_B, step_lift4_C, step_lift4_D, step_lift4_E]
  rfl

end Paths

/-- At `N = 4` the functional N-simplex equation is the functional 4-simplex equation of
`FourSimplex.lean`. -/
theorem isNSimplexMap_lift4_iff (R : Quadruple X → Quadruple X) :
    IsNSimplexMap (lift4 R) ↔
      ∀ x : FourSimplex.State X, FourSimplex.leftPath R x = FourSimplex.rightPath R x :=
  isNSimplexMap_iff_of_relabel rk4_unrk4 unrk4_rk4 (lift4 R) _ _ (leftPath_lift4 R)
    (rightPath_lift4 R)

section Recovery

variable {M : Type*} [Monoid M]

theorem canonicalProduct_rk4 (L : Fin 10 → X → M) (y : Fin 10 → X) :
    canonicalProduct (fun e ↦ L (rk4 e)) (y ∘ rk4) =
      FourSimplex.Refactorization.canonicalProduct L y := by
  have h : ((allEdges 4).map fun e ↦ L (rk4 e) ((y ∘ rk4) e)) =
      ((allEdges 4).map rk4).map fun i ↦ L i (y i) := by
    rw [List.map_map]
    rfl
  simp only [canonicalProduct, word, h, allEdges_map_rk4]
  rfl

theorem localRefactorization_rk4_iff (L : Fin 10 → X → M) (R : Quadruple X → Quadruple X)
    (v : Fin 5) (q : Fin 4 → X) :
    LocalRefactorization (fun e ↦ L (rk4 e)) (lift4 R) v q ↔
      FourSimplex.Refactorization.LocalRefactorization L R (star4 v 0) (star4 v 1) (star4 v 2)
        (star4 v 3) (q 0, q 1, q 2, q 3) := by
  simp [LocalRefactorization, FourSimplex.Refactorization.LocalRefactorization, List.ofFn_succ,
    rk4_starEdge, lift4, mul_assoc]

theorem readStar_rk4 (v : Fin 5) (y : Fin 10 → X) :
    readStar v (y ∘ rk4) = fun m ↦ y (star4 v m) :=
  funext fun m ↦ by simp only [readStar, Function.comp_apply, rk4_starEdge]

/-- The ten-factor refactorization principle (`FourSimplexRefactorization`) follows from the
general N-simplex recovery theorem at `N = 4`, with exactly the original hypotheses. -/
theorem fourSimplex_of_refactorization_of_nSimplex {L : Fin 10 → X → M}
    {R : Quadruple X → Quadruple X} {domain : Quadruple X → Prop}
    (hc : FourSimplex.Refactorization.DisjointCommute L)
    (hf : FourSimplex.Refactorization.Refactorizes L R domain)
    (U : Set (FourSimplex.State X))
    (hU : Set.InjOn (FourSimplex.Refactorization.canonicalProduct L) U)
    (x : FourSimplex.State X) (hx : FourSimplex.PathsRegular R domain x)
    (hleft : FourSimplex.leftPath R x ∈ U) (hright : FourSimplex.rightPath R x ∈ U) :
    FourSimplex.leftPath R x = FourSimplex.rightPath R x := by
  have hc' : DisjointCommute fun e ↦ L (rk4 e) :=
    fun e f hef a b ↦ hc _ _ (disjointEdges_rk4 e f hef) a b
  have hf' : Refactorizes (fun e ↦ L (rk4 e)) (lift4 R) fun q ↦ domain (q 0, q 1, q 2, q 3) := by
    intro v q hq
    rw [localRefactorization_rk4_iff]
    fin_cases v
    exacts [hf.atA _ hq, hf.atB _ hq, hf.atC _ hq, hf.atD _ hq, hf.atE _ hq]
  have hpd : PathsDomain (lift4 R) (fun q ↦ domain (q 0, q 1, q 2, q 3)) (x ∘ rk4) := by
    obtain ⟨a₁, a₂, a₃, a₄, a₅, b₁, b₂, b₃, b₄, b₅⟩ := hx
    refine ⟨?_, ?_⟩
    · simp only [finRange_five, RunDomain, step_lift4_A, step_lift4_B, step_lift4_C,
        step_lift4_D, readStar_rk4, and_true]
      exact ⟨a₁, a₂, a₃, a₄, a₅⟩
    · simp only [finRange_five_reverse, RunDomain, step_lift4_B, step_lift4_C, step_lift4_D,
        step_lift4_E, readStar_rk4, and_true]
      exact ⟨b₁, b₂, b₃, b₄, b₅⟩
  have key := nSimplex_of_refactorization hc' hf' _
    (injOn_image_comp (canonicalProduct_rk4 L) hU) (x ∘ rk4) hpd
    (by rw [leftPath_lift4]; exact ⟨_, hleft, rfl⟩)
    (by rw [rightPath_lift4]; exact ⟨_, hright, rfl⟩)
  rw [leftPath_lift4, rightPath_lift4] at key
  exact eq_of_comp_eq rk4_unrk4 key

end Recovery

end IntegrableSystems.Simplex.NSimplex
