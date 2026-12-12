module

public import IntegrableSystems.Simplex.NSimplex.Relabel
public import IntegrableSystems.Simplex.GroupTetrahedronMaps

/-!
# The case `N = 3`: the functional tetrahedron equation

The six edges of the complete graph on `0, 1, 2, 3`, in lexicographic order, are the six plane
labels `(12,13,23,14,24,34)` of `RefactorizationPrinciple.lean` (`rk3`). The four vertex stars
are its four triangles `(0,1,2)`, `(0,3,4)`, `(1,3,5)`, `(2,4,5)`, in the same order, and the
left/right N-simplex paths are its left/right four-flip paths (`leftPath_lift3`,
`rightPath_lift3`). Hence the general N-simplex equation at `N = 3` is the tetrahedron equation
(`isNSimplexMap_lift3_iff`), and the general recovery theorem implies the six-factor theorem
`RefactorizationPrinciple.tetrahedron_of_refactorization` with exactly its hypotheses
(`tetrahedron_of_refactorization_of_nSimplex`).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.NSimplex

variable {X : Type*}

/-- Lexicographic rank of an edge of `K₄`. -/
def rk3 (e : Edge 3) : Fin 6 :=
  (![![0, 0, 1, 2], ![0, 0, 3, 4], ![0, 0, 0, 5], ![0, 0, 0, 0]] : Fin 4 → Fin 4 → Fin 6)
    e.1.1 e.1.2

/-- The edge of `K₄` with a given lexicographic rank. -/
def unrk3 : Fin 6 → Edge 3 :=
  ![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩, ⟨(1, 2), by decide⟩,
    ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩]

/-- The ranks of the vertex stars: the four triangles of `RefactorizationPrinciple`. -/
def star3 : Fin 4 → Fin 3 → Fin 6 := ![![0, 1, 2], ![0, 3, 4], ![1, 3, 5], ![2, 4, 5]]

theorem rk3_unrk3 : ∀ i, rk3 (unrk3 i) = i := by decide

theorem unrk3_rk3 : ∀ e, unrk3 (rk3 e) = e := by decide

theorem rk3_starEdge : ∀ v m, rk3 (starEdge v m) = star3 v m := by decide

theorem rk3_ne_of_not_incident : ∀ v e, ¬ Incident v e → ∀ m, rk3 e ≠ star3 v m := by decide

theorem allEdges_map_rk3 : (allEdges 3).map rk3 = [0, 1, 2, 3, 4, 5] := by decide

theorem rk3_of_disjoint : ∀ e f : Edge 3, EdgeDisjoint e f →
    (rk3 e = 0 ∧ rk3 f = 5) ∨ (rk3 e = 5 ∧ rk3 f = 0) ∨ (rk3 e = 1 ∧ rk3 f = 4) ∨
      (rk3 e = 4 ∧ rk3 f = 1) ∨ (rk3 e = 2 ∧ rk3 f = 3) ∨ (rk3 e = 3 ∧ rk3 f = 2) := by
  decide

/-- A triple map as a map of `Fin 3`-tuples. -/
def lift3 (R : Triple X → Triple X) (q : Fin 3 → X) : Fin 3 → X :=
  ![(R (q 0, q 1, q 2)).1, (R (q 0, q 1, q 2)).2.1, (R (q 0, q 1, q 2)).2.2]

theorem step_lift3 (R : Triple X → Triple X) (v : Fin 4) (i j k : Fin 6)
    (hi : star3 v 0 = i) (hj : star3 v 1 = j) (hk : star3 v 2 = k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (y : Fin 6 → X) :
    step (lift3 R) v (y ∘ rk3) = onTriple R i j k y ∘ rk3 := by
  have hr := onTriple_read R i j k y hij hik hjk
  have c₀ : onTriple R i j k y i = (R (y i, y j, y k)).1 := congrArg Prod.fst hr
  have c₁ : onTriple R i j k y j = (R (y i, y j, y k)).2.1 :=
    congrArg (fun t ↦ t.2.1) hr
  have c₂ : onTriple R i j k y k = (R (y i, y j, y k)).2.2 :=
    congrArg (fun t ↦ t.2.2) hr
  refine step_comp rk3 (lift3 R) v (onTriple R i j k) y (fun m ↦ ?_) (fun e he ↦ ?_)
  · simp only [rk3_starEdge]
    fin_cases m <;> simp [lift3, hi, hj, hk, c₀, c₁, c₂]
  · have h := rk3_ne_of_not_incident v e he
    exact onTriple_of_ne R i j k (rk3 e) y (hi ▸ h 0) (hj ▸ h 1) (hk ▸ h 2)

section Paths

open RefactorizationPrinciple in
theorem leftPath_lift3 (R : Triple X → Triple X) (y : Fin 6 → X) :
    leftPath (lift3 R) (y ∘ rk3) = RefactorizationPrinciple.leftPath R y ∘ rk3 := by
  have h₀ : ∀ z : Fin 6 → X, step (lift3 R) 0 (z ∘ rk3) = step₁₂₃ R z ∘ rk3 := fun z ↦
    step_lift3 R 0 0 1 2 rfl rfl rfl (by decide) (by decide) (by decide) z
  have h₁ : ∀ z : Fin 6 → X, step (lift3 R) 1 (z ∘ rk3) = step₁₂₄ R z ∘ rk3 := fun z ↦
    step_lift3 R 1 0 3 4 rfl rfl rfl (by decide) (by decide) (by decide) z
  have h₂ : ∀ z : Fin 6 → X, step (lift3 R) 2 (z ∘ rk3) = step₁₃₄ R z ∘ rk3 := fun z ↦
    step_lift3 R 2 1 3 5 rfl rfl rfl (by decide) (by decide) (by decide) z
  have h₃ : ∀ z : Fin 6 → X, step (lift3 R) 3 (z ∘ rk3) = step₂₃₄ R z ∘ rk3 := fun z ↦
    step_lift3 R 3 2 4 5 rfl rfl rfl (by decide) (by decide) (by decide) z
  have hl : List.finRange 4 = [0, 1, 2, 3] := by decide
  simp only [NSimplex.leftPath, run, hl, List.foldl, h₀, h₁, h₂, h₃]
  rfl

open RefactorizationPrinciple in
theorem rightPath_lift3 (R : Triple X → Triple X) (y : Fin 6 → X) :
    rightPath (lift3 R) (y ∘ rk3) = RefactorizationPrinciple.rightPath R y ∘ rk3 := by
  have h₀ : ∀ z : Fin 6 → X, step (lift3 R) 0 (z ∘ rk3) = step₁₂₃ R z ∘ rk3 := fun z ↦
    step_lift3 R 0 0 1 2 rfl rfl rfl (by decide) (by decide) (by decide) z
  have h₁ : ∀ z : Fin 6 → X, step (lift3 R) 1 (z ∘ rk3) = step₁₂₄ R z ∘ rk3 := fun z ↦
    step_lift3 R 1 0 3 4 rfl rfl rfl (by decide) (by decide) (by decide) z
  have h₂ : ∀ z : Fin 6 → X, step (lift3 R) 2 (z ∘ rk3) = step₁₃₄ R z ∘ rk3 := fun z ↦
    step_lift3 R 2 1 3 5 rfl rfl rfl (by decide) (by decide) (by decide) z
  have h₃ : ∀ z : Fin 6 → X, step (lift3 R) 3 (z ∘ rk3) = step₂₃₄ R z ∘ rk3 := fun z ↦
    step_lift3 R 3 2 4 5 rfl rfl rfl (by decide) (by decide) (by decide) z
  have hl : (List.finRange 4).reverse = [3, 2, 1, 0] := by decide
  simp only [NSimplex.rightPath, run, hl, List.foldl, h₀, h₁, h₂, h₃]
  rfl

end Paths

/-- At `N = 3` the functional N-simplex equation is the functional tetrahedron equation. -/
theorem isNSimplexMap_lift3_iff (R : Triple X → Triple X) :
    IsNSimplexMap (lift3 R) ↔ GroupTetrahedronMaps.IsTetrahedronMap R :=
  isNSimplexMap_iff_of_relabel rk3_unrk3 unrk3_rk3 (lift3 R) _ _ (leftPath_lift3 R)
    (rightPath_lift3 R)

section Recovery

variable {M : Type*} [Monoid M]

theorem canonicalProduct_rk3 (L : Fin 6 → X → M) (y : Fin 6 → X) :
    canonicalProduct (fun e ↦ L (rk3 e)) (y ∘ rk3) = RefactorizationPrinciple.canonicalProduct L y := by
  have h : ((allEdges 3).map fun e ↦ L (rk3 e) ((y ∘ rk3) e)) =
      ((allEdges 3).map rk3).map fun i ↦ L i (y i) := by
    rw [List.map_map]
    rfl
  simp only [canonicalProduct, word, h, allEdges_map_rk3, RefactorizationPrinciple.canonicalProduct,
    RefactorizationPrinciple.word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]

theorem localRefactorization_rk3_iff (L : Fin 6 → X → M) (R : Triple X → Triple X) (v : Fin 4)
    (q : Fin 3 → X) :
    LocalRefactorization (fun e ↦ L (rk3 e)) (lift3 R) v q ↔
      RefactorizationPrinciple.LocalRefactorization L R (star3 v 0) (star3 v 1) (star3 v 2)
        (q 0, q 1, q 2) := by
  simp [LocalRefactorization, RefactorizationPrinciple.LocalRefactorization, List.ofFn_succ,
    rk3_starEdge, lift3, mul_assoc]

theorem readStar_rk3 (v : Fin 4) (y : Fin 6 → X) :
    readStar v (y ∘ rk3) = fun m ↦ y (star3 v m) :=
  funext fun m ↦ by simp only [readStar, Function.comp_apply, rk3_starEdge]

open RefactorizationPrinciple in
/-- The six-factor refactorization principle (`RefactorizationPrinciple`) follows from the
general N-simplex recovery theorem at `N = 3`, with exactly the original hypotheses. -/
theorem tetrahedron_of_refactorization_of_nSimplex {L : Fin 6 → X → M}
    {R : Triple X → Triple X} {domain : Triple X → Prop}
    (hc : RefactorizationPrinciple.DisjointCommute L)
    (hf : RefactorizationPrinciple.Refactorizes L R domain)
    (U : Set (RefactorizationPrinciple.State X))
    (hU : Set.InjOn (RefactorizationPrinciple.canonicalProduct L) U)
    (x : RefactorizationPrinciple.State X) (hx : RefactorizationPrinciple.PathsDomain R domain x)
    (hleft : RefactorizationPrinciple.leftPath R x ∈ U)
    (hright : RefactorizationPrinciple.rightPath R x ∈ U) :
    RefactorizationPrinciple.leftPath R x = RefactorizationPrinciple.rightPath R x := by
  have hc' : DisjointCommute fun e ↦ L (rk3 e) := by
    intro e f hef a b
    rcases rk3_of_disjoint e f hef with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ |
        ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp only [h₁, h₂]
    exacts [hc.plane12_34 a b, (hc.plane12_34 b a).symm, hc.plane13_24 a b,
      (hc.plane13_24 b a).symm, hc.plane23_14 a b, (hc.plane23_14 b a).symm]
  have hf' : Refactorizes (fun e ↦ L (rk3 e)) (lift3 R) fun q ↦ domain (q 0, q 1, q 2) := by
    intro v q hq
    rw [localRefactorization_rk3_iff]
    fin_cases v
    exacts [hf.face123 _ hq, hf.face124 _ hq, hf.face134 _ hq, hf.face234 _ hq]
  have h₀ : ∀ z : Fin 6 → X, step (lift3 R) 0 (z ∘ rk3) = step₁₂₃ R z ∘ rk3 := fun z ↦
    step_lift3 R 0 0 1 2 rfl rfl rfl (by decide) (by decide) (by decide) z
  have h₁ : ∀ z : Fin 6 → X, step (lift3 R) 1 (z ∘ rk3) = step₁₂₄ R z ∘ rk3 := fun z ↦
    step_lift3 R 1 0 3 4 rfl rfl rfl (by decide) (by decide) (by decide) z
  have h₂ : ∀ z : Fin 6 → X, step (lift3 R) 2 (z ∘ rk3) = step₁₃₄ R z ∘ rk3 := fun z ↦
    step_lift3 R 2 1 3 5 rfl rfl rfl (by decide) (by decide) (by decide) z
  have h₃ : ∀ z : Fin 6 → X, step (lift3 R) 3 (z ∘ rk3) = step₂₃₄ R z ∘ rk3 := fun z ↦
    step_lift3 R 3 2 4 5 rfl rfl rfl (by decide) (by decide) (by decide) z
  have hl : List.finRange 4 = [0, 1, 2, 3] := by decide
  have hr : (List.finRange 4).reverse = [3, 2, 1, 0] := by decide
  have hpd : PathsDomain (lift3 R) (fun q ↦ domain (q 0, q 1, q 2)) (x ∘ rk3) := by
    have hL := fun i ↦ (hx i).1
    have hR := fun i ↦ (hx i).2
    simp only [leftInputs, rightInputs] at hL hR
    refine ⟨?_, ?_⟩
    · simp only [hl, RunDomain, h₀, h₁, h₂, readStar_rk3, and_true]
      exact ⟨hL 0, hL 1, hL 2, hL 3⟩
    · simp only [hr, RunDomain, h₁, h₂, h₃, readStar_rk3, and_true]
      exact ⟨hR 0, hR 1, hR 2, hR 3⟩
  have key := nSimplex_of_refactorization hc' hf' _
    (injOn_image_comp (canonicalProduct_rk3 L) hU) (x ∘ rk3) hpd
    (by rw [leftPath_lift3]; exact ⟨_, hleft, rfl⟩)
    (by rw [rightPath_lift3]; exact ⟨_, hright, rfl⟩)
  rw [leftPath_lift3, rightPath_lift3] at key
  exact eq_of_comp_eq rk3_unrk3 key

end Recovery

end IntegrableSystems.Simplex.NSimplex
