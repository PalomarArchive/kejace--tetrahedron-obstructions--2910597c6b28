module

public import IntegrableSystems.Simplex.RefactorizationPrinciple
public import IntegrableSystems.Simplex.GroupTetrahedronMaps
public import Mathlib.Algebra.Group.End

/-!
# Unique local solutions and the tetrahedron equation (Track T, queue item T2; Novel)

The folklore claim (Chirkov–Konstantinou-Rizos, arXiv:2403.17070, §1): if the local tetrahedron
equation (a three-factor refactorization) has a unique solution `R q` for every input `q`, then `R`
is a tetrahedron map. This file states the claim as named propositions (`FolkloreClaim`,
`FolkloreClaimChart`, `FolkloreClaimLax`), refutes the abstract-monoid readings with a truncated-word
transformation monoid (`Function.End (Word X)`, which is not a group), and records the six-factor
injectivity version (`tetrahedron_of_uniqueLocal_of_injective`).

Scope: the refutation covers the abstract-monoid reading only; the group reading and the
`2 × 2` Lax-matrix reading `FolkloreClaimLax` stay open. A tetrahedron map is a simplex-ladder
object, not a lattice equation, and nothing here is a statement about BHCC.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.LocalUniqueness

open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps

/-! ## Unique local solutions and the folklore claims -/

section Claims

variable {X M : Type*} [Monoid M]

/-- Track T2 (Novel): the local three-factor relation on face `(i,j,k)` with input `q` and a given
output `q'`: `L_k(q₃) L_j(q₂) L_i(q₁) = L_i(q'₁) L_j(q'₂) L_k(q'₃)`. -/
def LocalRelation (L : Fin 6 → X → M) (i j k : Fin 6) (q q' : Triple X) : Prop :=
  L k q.2.2 * L j q.2.1 * L i q.1 = L i q'.1 * L j q'.2.1 * L k q'.2.2

/-- Track T2 (Novel): the library local refactorization is the local relation at output `R q`. -/
theorem localRefactorization_iff (L : Fin 6 → X → M) (R : Triple X → Triple X)
    (i j k : Fin 6) (q : Triple X) :
    LocalRefactorization L R i j k q ↔ LocalRelation L i j k q (R q) :=
  Iff.rfl

/-- Track T2 (Novel): `R` refactorizes all four faces for every input, and on each face `R q` is the
only solution of the local relation. -/
structure UniqueLocalSolution (L : Fin 6 → X → M) (R : Triple X → Triple X) : Prop where
  refactorizes : Refactorizes L R (fun _ ↦ True)
  unique123 : ∀ q q', LocalRelation L 0 1 2 q q' → q' = R q
  unique124 : ∀ q q', LocalRelation L 0 3 4 q q' → q' = R q
  unique134 : ∀ q q', LocalRelation L 1 3 5 q q' → q' = R q
  unique234 : ∀ q q', LocalRelation L 2 4 5 q q' → q' = R q

variable (X M) in
/-- Track T2 (Novel): the folklore claim, abstract-monoid reading: disjoint commutation and unique
local solutions in the monoid `M` force a tetrahedron map. A candidate reading, not a theorem
(it is refuted below for `M = Function.End (Word X)`). -/
def FolkloreClaim : Prop :=
  ∀ (L : Fin 6 → X → M) (R : Triple X → Triple X),
    DisjointCommute L → UniqueLocalSolution L R → IsTetrahedronMap R

variable (X M) in
/-- Track T2 (Novel): the chart form of the folklore claim (uniqueness only on a domain `D`).
A candidate reading, not a theorem (refuted below). -/
def FolkloreClaimChart : Prop :=
  ∀ (L : Fin 6 → X → M) (R : Triple X → Triple X) (D : Triple X → Prop),
    DisjointCommute L → Refactorizes L R D →
    (∀ q, D q → ∀ q', LocalRelation L 0 1 2 q q' → q' = R q) →
    (∀ q, D q → ∀ q', LocalRelation L 0 3 4 q q' → q' = R q) →
    (∀ q, D q → ∀ q', LocalRelation L 1 3 5 q q' → q' = R q) →
    (∀ q, D q → ∀ q', LocalRelation L 2 4 5 q q' → q' = R q) →
    ∀ x, PathsDomain R D x → leftPath R x = rightPath R x

end Claims

/-! ## The free truncated Lax family -/

section Free

variable {X : Type*}

variable (X) in
/-- Track T2 (Novel): truncated words; letters are `(plane, parameter)`, `none` is the dead state. -/
abbrev Word := Option (List (Fin 6 × X))

/-- Track T2 (Novel): two letters of `w` lie on disjoint planes (plane indices summing to `5`). -/
def HasDisjointPair (w : List (Fin 6 × X)) : Bool :=
  w.any fun l ↦ w.any fun l' ↦ decide (l.1.val + l'.1.val = 5)

/-- Track T2 (Novel): rewrite a decreasing face word `[(k,c),(j,b),(i,a)]` (with `(i,j,k)` one of
the four faces) to the increasing word of `R (a,b,c)`; every other list is fixed. -/
def fixFace (R : Triple X → Triple X) : List (Fin 6 × X) → List (Fin 6 × X)
  | [(k, c), (j, b), (i, a)] =>
    if (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 3 ∧ k = 4) ∨ (i = 1 ∧ j = 3 ∧ k = 5) ∨
        (i = 2 ∧ j = 4 ∧ k = 5) then
      [(i, (R (a, b, c)).1), (j, (R (a, b, c)).2.1), (k, (R (a, b, c)).2.2)]
    else [(k, c), (j, b), (i, a)]
  | w => w

/-- Track T2 (Novel): the action of one letter on truncated words: prepend, rewrite face words, and
kill words of length four or containing a disjoint pair. -/
def act (R : Triple X → Triple X) (l : Fin 6 × X) : Word X → Word X
  | none => none
  | some w =>
    if (l :: w).length ≤ 3 ∧ HasDisjointPair (l :: w) = false then some (fixFace R (l :: w))
    else none

/-- Track T2 (Novel): the free truncated Lax family in the (non-group) monoid
`Function.End (Word X)`. -/
def freeLax (R : Triple X → Triple X) (p : Fin 6) (x : X) : Function.End (Word X) :=
  act R (p, x)

variable (R : Triple X → Triple X)

/-- Track T2 (Novel): `fixFace` preserves length. -/
theorem length_fixFace (w : List (Fin 6 × X)) : (fixFace R w).length = w.length := by
  rcases w with _ | ⟨⟨k, c⟩, _ | ⟨⟨j, b⟩, _ | ⟨⟨i, a⟩, _ | ⟨_, _⟩⟩⟩⟩ <;> simp [fixFace]
  split_ifs <;> rfl

/-- Track T2 (Novel): `fixFace` fixes every list whose length is not `3`. -/
theorem fixFace_of_length_ne (w : List (Fin 6 × X)) (hw : w.length ≠ 3) : fixFace R w = w := by
  rcases w with _ | ⟨⟨k, c⟩, _ | ⟨⟨j, b⟩, _ | ⟨⟨i, a⟩, _ | ⟨_, _⟩⟩⟩⟩ <;> simp_all [fixFace]

private theorem end_mul_apply {α : Type*} (f g : Function.End α) (s : α) : (f * g) s = f (g s) :=
  rfl

private theorem act_some (l : Fin 6 × X) (w : List (Fin 6 × X)) :
    act R l (some w) =
      if (l :: w).length ≤ 3 ∧ HasDisjointPair (l :: w) = false then some (fixFace R (l :: w))
      else none :=
  rfl

private theorem act_some_cases (l : Fin 6 × X) (w : List (Fin 6 × X)) :
    act R l (some w) = none ∨
      ∃ w', act R l (some w) = some w' ∧ w'.length = w.length + 1 ∧ w'.length ≤ 3 := by
  rw [act_some]
  split_ifs with h
  · exact Or.inr ⟨_, rfl, by simp [length_fixFace], by simpa [length_fixFace] using h.1⟩
  · exact Or.inl rfl

private theorem act_none (l : Fin 6 × X) : act R l none = none := rfl

private theorem act_act_disjoint (l l' : Fin 6 × X) (hl : l.1.val + l'.1.val = 5) (s : Word X) :
    act R l (act R l' s) = none := by
  rcases s with _ | w
  · rfl
  rcases act_some_cases R l' w with h | ⟨w', h, hlen, hle⟩
  · rw [h]; rfl
  rw [h, act_some]
  split_ifs with hc'
  swap
  · rfl
  exfalso
  obtain ⟨h3, hd⟩ := hc'
  have hw' : w'.length ≠ 3 := by
    intro h'; simp [h'] at h3
  have hfix : w' = l' :: w := by
    rw [act_some] at h
    split_ifs at h with hc
    · cases h
      exact fixFace_of_length_ne R _ (by simpa [length_fixFace] using hw')
  subst hfix
  have : HasDisjointPair (l :: l' :: w) = true := by
    simp only [HasDisjointPair, List.any_eq_true]
    exact ⟨l, by simp, l', by simp, by simpa using hl⟩
  rw [this] at hd
  exact Bool.noConfusion hd

/-- Track T2 (Novel): disjoint factors of the free truncated Lax family commute (both products are
the constant dead map). -/
theorem freeLax_disjointCommute : DisjointCommute (freeLax R) := by
  have key : ∀ (p p' : Fin 6) (a b : X), p.val + p'.val = 5 →
      Commute (freeLax R p a) (freeLax R p' b) := by
    intro p p' a b h
    show freeLax R p a * freeLax R p' b = freeLax R p' b * freeLax R p a
    funext s
    rw [end_mul_apply, end_mul_apply]
    simp only [freeLax]
    rw [act_act_disjoint R _ _ h, act_act_disjoint R _ _ (by simpa [add_comm] using h)]
  exact ⟨fun a f ↦ key 0 5 a f rfl, fun b e ↦ key 1 4 b e rfl, fun c d ↦ key 2 3 c d rfl⟩

private theorem act3_of_ne_nil (l₁ l₂ l₃ : Fin 6 × X) (w : List (Fin 6 × X)) (hw : w ≠ []) :
    act R l₁ (act R l₂ (act R l₃ (some w))) = none := by
  have hpos : 1 ≤ w.length := List.length_pos_iff.mpr hw
  rcases act_some_cases R l₃ w with h | ⟨w₁, h, hlen₁, -⟩
  · rw [h]; rfl
  rw [h]
  rcases act_some_cases R l₂ w₁ with h | ⟨w₂, h, hlen₂, -⟩
  · rw [h]; rfl
  rw [h]
  rcases act_some_cases R l₁ w₂ with h | ⟨w₃, h, hlen₃, hle₃⟩
  · exact h
  omega

/-- Track T2 (Novel): the four coordinate faces `(0,1,2)`, `(0,3,4)`, `(1,3,5)`, `(2,4,5)`. -/
def IsFace (i j k : Fin 6) : Prop :=
  (i, j, k) = (0, 1, 2) ∨ (i, j, k) = (0, 3, 4) ∨ (i, j, k) = (1, 3, 5) ∨ (i, j, k) = (2, 4, 5)

private theorem lhs_face {i j k : Fin 6} (hf : IsFace i j k) (q : Triple X) :
    (freeLax R k q.2.2 * freeLax R j q.2.1 * freeLax R i q.1) (some []) =
      some [(i, (R q).1), (j, (R q).2.1), (k, (R q).2.2)] := by
  rw [end_mul_apply, end_mul_apply]
  rcases hf with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl, rfl⟩ := h <;> simp [freeLax, act_some, HasDisjointPair, fixFace]

private theorem rhs_face {i j k : Fin 6} (hf : IsFace i j k) (q' : Triple X) :
    (freeLax R i q'.1 * freeLax R j q'.2.1 * freeLax R k q'.2.2) (some []) =
      some [(i, q'.1), (j, q'.2.1), (k, q'.2.2)] := by
  rw [end_mul_apply, end_mul_apply]
  rcases hf with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl, rfl⟩ := h <;> simp [freeLax, act_some, HasDisjointPair, fixFace]

private theorem localRelation_face {i j k : Fin 6} (hf : IsFace i j k) (q : Triple X) :
    LocalRelation (freeLax R) i j k q (R q) := by
  show freeLax R k q.2.2 * freeLax R j q.2.1 * freeLax R i q.1 =
    freeLax R i (R q).1 * freeLax R j (R q).2.1 * freeLax R k (R q).2.2
  funext s
  rcases s with _ | _ | ⟨l, w⟩
  · rfl
  · exact (lhs_face R hf q).trans (rhs_face R hf (R q)).symm
  · rw [end_mul_apply, end_mul_apply, end_mul_apply, end_mul_apply]
    simp only [freeLax]
    rw [act3_of_ne_nil R _ _ _ _ (List.cons_ne_nil l w),
      act3_of_ne_nil R _ _ _ _ (List.cons_ne_nil l w)]

/-- Track T2 (Novel): the free truncated Lax family refactorizes all four faces for every input. -/
theorem freeLax_refactorizes : Refactorizes (freeLax R) R (fun _ ↦ True) :=
  ⟨fun q _ ↦ localRelation_face R (Or.inl rfl) q,
    fun q _ ↦ localRelation_face R (Or.inr (Or.inl rfl)) q,
    fun q _ ↦ localRelation_face R (Or.inr (Or.inr (Or.inl rfl))) q,
    fun q _ ↦ localRelation_face R (Or.inr (Or.inr (Or.inr rfl))) q⟩

/-- Track T2 (Novel): on every face, `R q` is the only solution of the local relation for the free
truncated Lax family (evaluate both sides at the empty word). -/
theorem freeLax_unique {i j k : Fin 6} (hf : IsFace i j k) (q q' : Triple X)
    (h : LocalRelation (freeLax R) i j k q q') : q' = R q := by
  have h' := congrFun h (some [])
  rw [lhs_face R hf q, rhs_face R hf q'] at h'
  obtain ⟨q₁, q₂, q₃⟩ := q'
  simp only [Option.some.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at h'
  obtain ⟨h₁, h₂, h₃⟩ := h'
  rw [← h₁, ← h₂, ← h₃]

/-- Track T2 (Novel): every map `R : X³ → X³` has a unique-local-solution representation with
commuting disjoint factors, in the transformation monoid `Function.End (Word X)` (not a group). -/
theorem uniqueLocalSolution_freeLax :
    DisjointCommute (freeLax R) ∧ UniqueLocalSolution (freeLax R) R :=
  ⟨freeLax_disjointCommute R,
    { refactorizes := freeLax_refactorizes R
      unique123 := freeLax_unique R (Or.inl rfl)
      unique124 := freeLax_unique R (Or.inr (Or.inl rfl))
      unique134 := freeLax_unique R (Or.inr (Or.inr (Or.inl rfl)))
      unique234 := freeLax_unique R (Or.inr (Or.inr (Or.inr rfl))) }⟩

end Free

/-! ## The abstract claim is false -/

section Refutation

/-- Track T2 (Novel): the coordinate swap `(a,b,c) ↦ (c,b,a)`. -/
def swap13 {X : Type*} (q : Triple X) : Triple X := (q.2.2, q.2.1, q.1)

/-- Track T2 (Novel): `swap13` on `Bool` is not a tetrahedron map (state `(0,0,0,0,0,1)`, coordinate
`0`). -/
theorem swap13_not_tetrahedron : ¬ IsTetrahedronMap (swap13 (X := Bool)) := by
  intro h
  have h0 := congrFun (h ![false, false, false, false, false, true]) 0
  revert h0
  decide

/-- Track T2 (Novel): for any type `X` carrying a non-tetrahedron map, the abstract-monoid folklore
claim fails in `Function.End (Word X)` (a transformation monoid, not a group). -/
theorem not_folkloreClaim_of_not_tetrahedron {X : Type*} {R : Triple X → Triple X}
    (hR : ¬ IsTetrahedronMap R) : ¬ FolkloreClaim X (Function.End (Word X)) := fun h ↦
  hR (h (freeLax R) R (uniqueLocalSolution_freeLax R).1 (uniqueLocalSolution_freeLax R).2)

/-- Track T2 (Novel): the abstract-monoid folklore claim fails for `X = Bool`. -/
theorem not_folkloreClaim : ¬ FolkloreClaim Bool (Function.End (Word Bool)) :=
  not_folkloreClaim_of_not_tetrahedron swap13_not_tetrahedron

/-- Track T2 (Novel): an explicit monoid family with commuting disjoint factors and unique local
solutions whose map is not a tetrahedron map. -/
theorem exists_uniqueLocal_not_tetrahedron :
    ∃ (L : Fin 6 → Bool → Function.End (Word Bool)) (R : Triple Bool → Triple Bool),
      DisjointCommute L ∧ UniqueLocalSolution L R ∧ ¬ IsTetrahedronMap R :=
  ⟨freeLax swap13, swap13, (uniqueLocalSolution_freeLax swap13).1,
    (uniqueLocalSolution_freeLax swap13).2, swap13_not_tetrahedron⟩

/-- Track T2 (Novel): the chart form of the folklore claim also fails for `X = Bool` in
`Function.End (Word Bool)` (take the domain of every triple). -/
theorem not_folkloreClaimChart : ¬ FolkloreClaimChart Bool (Function.End (Word Bool)) := by
  intro h
  have hU := (uniqueLocalSolution_freeLax (swap13 (X := Bool))).2
  exact swap13_not_tetrahedron fun x ↦
    h (freeLax swap13) swap13 (fun _ ↦ True) (uniqueLocalSolution_freeLax swap13).1
      hU.refactorizes (fun q _ ↦ hU.unique123 q) (fun q _ ↦ hU.unique124 q)
      (fun q _ ↦ hU.unique134 q) (fun q _ ↦ hU.unique234 q) x (fun _ ↦ ⟨trivial, trivial⟩)

end Refutation

/-! ## The Lax-matrix claim (open) -/

variable (K X : Type*) [Ring K] in
/-- Track T2 (Novel): the folklore claim in the literature's setting: one `2 × 2` Lax matrix `A`,
the local Yang–Baxter equation in `3 × 3` matrices, unique solution everywhere. Open; no theorem
about it is proved here. -/
def FolkloreClaimLax : Prop :=
  ∀ (A : X → Matrix (Fin 2) (Fin 2) K) (R : Triple X → Triple X),
    (∀ q q' : Triple X,
      emb12 (A q'.1) * emb13 (A q'.2.1) * emb23 (A q'.2.2) =
          emb23 (A q.2.2) * emb13 (A q.2.1) * emb12 (A q.1) ↔ q' = R q) →
    IsTetrahedronMap R

/-! ## Six-factor injectivity suffices -/

/-- Track T2 (Novel; analogue of Konstantinou-Rizos, arXiv:2202.10491, Theorem 3.3): disjoint
commutation, unique local solutions (only the refactorization part is used) and injectivity of the
canonical six-factor product give a tetrahedron map. -/
theorem tetrahedron_of_uniqueLocal_of_injective {X M : Type*} [Monoid M]
    {L : Fin 6 → X → M} {R : Triple X → Triple X} (hc : DisjointCommute L)
    (hu : UniqueLocalSolution L R) (hinj : Function.Injective (canonicalProduct L)) :
    IsTetrahedronMap R := fun x ↦
  tetrahedron_of_injective hc hu.refactorizes hinj x (fun _ ↦ ⟨trivial, trivial⟩)

end IntegrableSystems.Simplex.LocalUniqueness
