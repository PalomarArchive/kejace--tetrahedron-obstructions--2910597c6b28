module

public import IntegrableSystems.Simplex.GaugeClass8.BRGeneric
public import IntegrableSystems.Simplex.GaugeClass8.ParamPaths

/-!
# The family `bR` fails the tetrahedron equation for generic `g`

The parameter `g` is treated as one more coordinate (`ParamPaths.lean`): the local maps
`localMap g` form one local map `attachMap localMap` on labels `(g, w, m)`, which is rational on
its domain (`rationalLocalP`). At the witness `g = 2` with the state

    (3/2, -2/3), (2, -1/4), (-1, -1/2), (2, -2), (3/4, 4/3), (2/3, -1/2)

all eight local calls lie in the domain and the two paths differ in slot 0: `(-6/11, 2)` on the
left, `(-11/20, 2)` on the right (every intermediate state is checked by `norm_num`; found by
`scripts/cas/gauge_class8/numwit_br.py descend 2 300 1 40`). Hence the discrepancy holds at a
generic point of the joint space of `g` and states
(`TGL2Algebraic.RationalLocal.nearAt_discrepancy`), and slicing (`Generically.slice`) gives:

* `exists_generic_discrepancy`: there is a nonzero polynomial `c(g)` such that for every `g` with
  `c(g) ≠ 0`, at a generic state all eight calls lie in the domain and the paths differ.

The kernel statement leaves the finitely many roots of `c` open.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass8.BR

open MvPolynomial
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic
open IntegrableSystems.Simplex.TGL2BirSurface (labelOf coordState)

variable {σ K : Type*} [Field K]

/-! ### Rational dependence with a varying parameter -/

theorem rationalEntriesAt_reverseP {p : σ → K} {g : (σ → K) → K} (hg : RationalAt p g)
    {w1 m1 w2 m2 w3 m3 : (σ → K) → K}
    (hw1 : RationalAt p w1) (hm1 : RationalAt p m1) (hw2 : RationalAt p w2)
    (hm2 : RationalAt p m2) (hw3 : RationalAt p w3) (hm3 : RationalAt p m3) :
    RationalEntriesAt p fun x ↦ reverse (g x) ((w1 x, m1 x), (w2 x, m2 x), (w3 x, m3 x)) := by
  simp only [RationalEntriesAt, reverse, aOf, cOf, dOf]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> rational_at

theorem rationalAt_solveP {p : σ → K} {g : (σ → K) → K} (hg : RationalAt p g) (hg0 : g p ≠ 0)
    {M : (σ → K) → Entries K} (hM : RationalEntriesAt p M) :
    RationalAt p (fun x ↦ (M x).guard (g x)) ∧
    ((M p).guard (g p) ≠ 0 →
      (RationalAt p (fun x ↦ (solve (g x) (M x)).1.1) ∧
        RationalAt p (fun x ↦ (solve (g x) (M x)).1.2)) ∧
      (RationalAt p (fun x ↦ (solve (g x) (M x)).2.1.1) ∧
        RationalAt p (fun x ↦ (solve (g x) (M x)).2.1.2)) ∧
      (RationalAt p (fun x ↦ (solve (g x) (M x)).2.2.1) ∧
        RationalAt p (fun x ↦ (solve (g x) (M x)).2.2.2))) := by
  obtain ⟨⟨h11, h21, h22⟩, h31, h32, h33⟩ := hM
  have hT : RationalAt p fun x ↦ (M x).T := by
    simp only [Entries.T]
    rational_at
  have hU : RationalAt p fun x ↦ (M x).U (g x) := by
    simp only [Entries.U]
    rational_at
  have hV : RationalAt p fun x ↦ (M x).V (g x) := by
    simp only [Entries.V, Entries.U, Entries.T]
    rational_at
  have hguard : RationalAt p fun x ↦ (M x).guard (g x) := by
    simp only [Entries.guard]
    exact (((((h21.mul h31).mul h32).mul hT).mul hU).mul hV).mul ((h11.mul h22).mul h33)
  refine ⟨hguard, fun h0 ↦ ?_⟩
  simp only [Entries.guard, mul_ne_zero_iff] at h0
  obtain ⟨⟨⟨⟨⟨⟨e21, e31⟩, e32⟩, eT⟩, eU⟩, eV⟩, ⟨e11, e22⟩, -⟩ := h0
  simp only [solve]
  exact ⟨⟨((((h21.pow 2).mul h22).mul h31).mul hT).div hV eV,
      h11.neg.div (hg.mul h21) (mul_ne_zero hg0 e21)⟩,
    ⟨(((h11.mul h22).mul (h31.pow 3)).mul hT).div hV eV,
      hV.div (((h11.mul h22).mul (h31.pow 2)).mul hT)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero e11 e22) (pow_ne_zero 2 e31)) eT)⟩,
    (hT.mul hV).neg.div (((h21.mul h31).mul (h32.pow 2)).mul hU)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero e21 e31) (pow_ne_zero 2 e32)) eU),
    h32.div hT eT⟩

/-- The domain with the parameter: `g ≠ 0` and the guard does not vanish. -/
def DomP (g : K) (q : Triple (Label K)) : Prop := g ≠ 0 ∧ Domain g q

variable (σ K) in
/-- Rational dependence of a parameter-carrying label `(g, (w, m))`: all three coordinates are
rational. The local map `attachMap localMap` preserves it on its domain. -/
def rationalLocalP :
    RationalLocal σ K (attachMap (localMap (K := K))) (attachDom (DomP (K := K))) where
  Rat p f := RationalAt p (fun x ↦ (f x).1) ∧ RationalAt p (fun x ↦ (f x).2.1) ∧
    RationalAt p (fun x ↦ (f x).2.2)
  map h₁ h₂ h₃ hdom := by
    obtain ⟨hg0, hd⟩ := hdom
    obtain ⟨⟨r1, r2⟩, ⟨r3, r4⟩, r5, r6⟩ :=
      (rationalAt_solveP h₁.1 hg0 (rationalEntriesAt_reverseP h₁.1 h₁.2.1 h₁.2.2 h₂.2.1 h₂.2.2
        h₃.2.1 h₃.2.2)).2 hd
    exact ⟨⟨h₁.1, r1, r2⟩, ⟨h₁.1, r3, r4⟩, h₁.1, r5, r6⟩
  domain h₁ h₂ h₃ hdom := by
    obtain ⟨hg0, hd⟩ := hdom
    exact (h₁.1.nearAt_ne_zero hg0).and
      ((rationalAt_solveP h₁.1 hg0 (rationalEntriesAt_reverseP h₁.1 h₁.2.1 h₁.2.2 h₂.2.1 h₂.2.2
        h₃.2.1 h₃.2.2)).1.nearAt_ne_zero hd)
  separated := by
    intro p f f' hf hf' hne
    by_cases h0 : (f p).1 = (f' p).1
    · by_cases h1 : (f p).2.1 = (f' p).2.1
      · have h2 : (f p).2.2 ≠ (f' p).2.2 := fun h2 ↦ hne (Prod.ext h0 (Prod.ext h1 h2))
        exact (hf.2.2.nearAt_ne hf'.2.2 h2).mono fun x hx he ↦
          hx (congrArg (fun t : K × Label K ↦ t.2.2) he)
      · exact (hf.2.1.nearAt_ne hf'.2.1 h1).mono fun x hx he ↦
          hx (congrArg (fun t : K × Label K ↦ t.2.1) he)
    · exact (hf.1.nearAt_ne hf'.1 h0).mono fun x hx he ↦ hx (congrArg Prod.fst he)

/-! ### The witness at `g = 2` -/

section Witness

variable (K)

/-- The witness state, labels `(w, m)` in the plane order `(12,13,23,14,24,34)`. -/
def witness : State (Label K) :=
  ![(3 / 2, -2 / 3), (2, -1 / 4), (-1, -1 / 2), (2, -2), (3 / 4, 4 / 3), (2 / 3, -1 / 2)]

def left1 : State (Label K) :=
  ![(-9 / 14, 1 / 3), (-27 / 14, 7 / 9), (35 / 6, -1 / 2), (2, -2), (3 / 4, 4 / 3),
    (2 / 3, -1 / 2)]

def left2 : State (Label K) :=
  ![(-6 / 11, 2), (-27 / 14, 7 / 9), (35 / 6, -1 / 2), (3 / 154, -11 / 3), (-297 / 14, 2 / 9),
    (2 / 3, -1 / 2)]

def left3 : State (Label K) :=
  ![(-6 / 11, 2), (-9 / 22, 11 / 9), (35 / 6, -1 / 2), (2 / 9, 3 / 2), (-297 / 14, 2 / 9),
    (-162 / 77, 11 / 18)]

def left4 : State (Label K) :=
  ![(-6 / 11, 2), (-9 / 22, 11 / 9), (11 / 4, -2 / 3), (2 / 9, 3 / 2), (-45, 1 / 6),
    (-3 / 50, -5)]

def right1 : State (Label K) :=
  ![(3 / 2, -2 / 3), (2, -1 / 4), (1 / 44, -4), (2, -2), (-4 / 33, -11 / 4), (-11 / 20, 2)]

def right2 : State (Label K) :=
  ![(3 / 2, -2 / 3), (121 / 135, 10 / 11), (1 / 44, -4), (121 / 135, 27 / 22),
    (-4 / 33, -11 / 4), (-27 / 10, -5)]

def right3 : State (Label K) :=
  ![(3025 / 1134, 54 / 55), (121 / 135, 10 / 11), (1 / 44, -4), (20 / 63, 21 / 20),
    (-175 / 3, 9 / 10), (-27 / 10, -5)]

def right4 : State (Label K) :=
  ![(-11 / 20, 2), (-33 / 56, 40 / 33), (22 / 567, -10 / 11), (20 / 63, 21 / 20),
    (-175 / 3, 9 / 10), (-27 / 10, -5)]

variable [CharZero K]

/-- Evaluate the local map at `g = 2` or its domain at explicit rational labels. -/
local macro "local_eval" : tactic =>
  `(tactic| (simp only [localMap, solve, reverse, aOf, cOf, dOf, DomP, Domain, Entries.guard,
    Entries.T, Entries.U, Entries.V, Prod.mk.injEq]; norm_num))

theorem local_left1 :
    localMap (2 : K) ((3 / 2, -2 / 3), (2, -1 / 4), (-1, -1 / 2)) =
      ((-9 / 14, 1 / 3), (-27 / 14, 7 / 9), (35 / 6, -1 / 2)) := by local_eval

theorem local_left2 :
    localMap (2 : K) ((-9 / 14, 1 / 3), (2, -2), (3 / 4, 4 / 3)) =
      ((-6 / 11, 2), (3 / 154, -11 / 3), (-297 / 14, 2 / 9)) := by local_eval

theorem local_left3 :
    localMap (2 : K) ((-27 / 14, 7 / 9), (3 / 154, -11 / 3), (2 / 3, -1 / 2)) =
      ((-9 / 22, 11 / 9), (2 / 9, 3 / 2), (-162 / 77, 11 / 18)) := by local_eval

theorem local_left4 :
    localMap (2 : K) ((35 / 6, -1 / 2), (-297 / 14, 2 / 9), (-162 / 77, 11 / 18)) =
      ((11 / 4, -2 / 3), (-45, 1 / 6), (-3 / 50, -5)) := by local_eval

theorem local_right1 :
    localMap (2 : K) ((-1, -1 / 2), (3 / 4, 4 / 3), (2 / 3, -1 / 2)) =
      ((1 / 44, -4), (-4 / 33, -11 / 4), (-11 / 20, 2)) := by local_eval

theorem local_right2 :
    localMap (2 : K) ((2, -1 / 4), (2, -2), (-11 / 20, 2)) =
      ((121 / 135, 10 / 11), (121 / 135, 27 / 22), (-27 / 10, -5)) := by local_eval

theorem local_right3 :
    localMap (2 : K) ((3 / 2, -2 / 3), (121 / 135, 27 / 22), (-4 / 33, -11 / 4)) =
      ((3025 / 1134, 54 / 55), (20 / 63, 21 / 20), (-175 / 3, 9 / 10)) := by local_eval

theorem local_right4 :
    localMap (2 : K) ((3025 / 1134, 54 / 55), (121 / 135, 10 / 11), (1 / 44, -4)) =
      ((-11 / 20, 2), (-33 / 56, 40 / 33), (22 / 567, -10 / 11)) := by local_eval

theorem domain_left1 : DomP (2 : K) ((3 / 2, -2 / 3), (2, -1 / 4), (-1, -1 / 2)) := by
  local_eval
theorem domain_left2 : DomP (2 : K) ((-9 / 14, 1 / 3), (2, -2), (3 / 4, 4 / 3)) := by
  local_eval
theorem domain_left3 :
    DomP (2 : K) ((-27 / 14, 7 / 9), (3 / 154, -11 / 3), (2 / 3, -1 / 2)) := by local_eval
theorem domain_left4 :
    DomP (2 : K) ((35 / 6, -1 / 2), (-297 / 14, 2 / 9), (-162 / 77, 11 / 18)) := by local_eval
theorem domain_right1 : DomP (2 : K) ((-1, -1 / 2), (3 / 4, 4 / 3), (2 / 3, -1 / 2)) := by
  local_eval
theorem domain_right2 : DomP (2 : K) ((2, -1 / 4), (2, -2), (-11 / 20, 2)) := by local_eval
theorem domain_right3 :
    DomP (2 : K) ((3 / 2, -2 / 3), (121 / 135, 27 / 22), (-4 / 33, -11 / 4)) := by local_eval
theorem domain_right4 :
    DomP (2 : K) ((3025 / 1134, 54 / 55), (121 / 135, 10 / 11), (1 / 44, -4)) := by local_eval

theorem step_left1 : step₁₂₃ (localMap (2 : K)) (witness K) = left1 K := by
  rw [step₁₂₃, onTriple_eq _ 0 1 2 _ _ _ _ (local_left1 K)]
  funext i
  fin_cases i <;> rfl

theorem step_left2 : step₁₂₄ (localMap (2 : K)) (left1 K) = left2 K := by
  rw [step₁₂₄, onTriple_eq _ 0 3 4 _ _ _ _ (local_left2 K)]
  funext i
  fin_cases i <;> rfl

theorem step_left3 : step₁₃₄ (localMap (2 : K)) (left2 K) = left3 K := by
  rw [step₁₃₄, onTriple_eq _ 1 3 5 _ _ _ _ (local_left3 K)]
  funext i
  fin_cases i <;> rfl

theorem step_left4 : step₂₃₄ (localMap (2 : K)) (left3 K) = left4 K := by
  rw [step₂₃₄, onTriple_eq _ 2 4 5 _ _ _ _ (local_left4 K)]
  funext i
  fin_cases i <;> rfl

theorem step_right1 : step₂₃₄ (localMap (2 : K)) (witness K) = right1 K := by
  rw [step₂₃₄, onTriple_eq _ 2 4 5 _ _ _ _ (local_right1 K)]
  funext i
  fin_cases i <;> rfl

theorem step_right2 : step₁₃₄ (localMap (2 : K)) (right1 K) = right2 K := by
  rw [step₁₃₄, onTriple_eq _ 1 3 5 _ _ _ _ (local_right2 K)]
  funext i
  fin_cases i <;> rfl

theorem step_right3 : step₁₂₄ (localMap (2 : K)) (right2 K) = right3 K := by
  rw [step₁₂₄, onTriple_eq _ 0 3 4 _ _ _ _ (local_right3 K)]
  funext i
  fin_cases i <;> rfl

theorem step_right4 : step₁₂₃ (localMap (2 : K)) (right3 K) = right4 K := by
  rw [step₁₂₃, onTriple_eq _ 0 1 2 _ _ _ _ (local_right4 K)]
  funext i
  fin_cases i <;> rfl

theorem pathsDomain_witness : PathsDomain (localMap (2 : K)) (DomP 2) (witness K) := by
  rw [pathsDomain_iff, step_left1, step_left2, step_left3, step_right1, step_right2,
    step_right3]
  exact ⟨⟨domain_left1 K, domain_left2 K, domain_left3 K, domain_left4 K⟩,
    domain_right1 K, domain_right2 K, domain_right3 K, domain_right4 K⟩

/-- The label of slot 0 is `(-6/11, 2)` on the left path and `(-11/20, 2)` on the right path. -/
theorem leftPath_ne_rightPath :
    leftPath (localMap (2 : K)) (witness K) ≠ rightPath (localMap (2 : K)) (witness K) := by
  rw [leftPath, rightPath, step_left1, step_left2, step_left3, step_left4, step_right1,
    step_right2, step_right3, step_right4]
  intro h
  have he : (-6 / 11 : K) = -11 / 20 := congrArg (fun s : State (Label K) ↦ (s 0).1) h
  norm_num at he

end Witness

/-! ### Generic parameter -/

/-- The state with parameter coordinate `y (inr ())` and label coordinates `y ∘ inl`. -/
def paramState (y : (Fin 6 × Fin 2) ⊕ Unit → K) : State (K × Label K) :=
  attach (y (Sum.inr ())) (coordState (y ∘ Sum.inl))

theorem ratState_paramState (p : (Fin 6 × Fin 2) ⊕ Unit → K) :
    (rationalLocalP ((Fin 6 × Fin 2) ⊕ Unit) K).RatState p paramState :=
  fun k ↦ ⟨RationalAt.coord p (Sum.inr ()), RationalAt.coord p (Sum.inl (k, 0)),
    RationalAt.coord p (Sum.inl (k, 1))⟩

variable (K) in
/-- The witness point: `g = 2` and the witness state. -/
def witnessPoint : (Fin 6 × Fin 2) ⊕ Unit → K :=
  Sum.elim (fun i ↦ if i.2 = 0 then (witness K i.1).1 else (witness K i.1).2) fun _ ↦ 2

theorem paramState_witnessPoint : paramState (witnessPoint K) = attach 2 (witness K) := by
  funext k
  simp [paramState, attach, witnessPoint, coordState, labelOf]

/-- The discrepancy at parameter `g` and state coordinates `x`. -/
def Disc (g : K) (x : Fin 6 × Fin 2 → K) : Prop :=
  PathsDomain (localMap g) (DomP g) (coordState x) ∧
    leftPath (localMap g) (coordState x) ≠ rightPath (localMap g) (coordState x)

variable [CharZero K]

theorem nearAt_discrepancyP :
    NearAt (witnessPoint K) fun y ↦
      PathsDomain (attachMap (localMap (K := K))) (attachDom DomP) (paramState y) ∧
        leftPath (attachMap (localMap (K := K))) (paramState y) ≠
          rightPath (attachMap (localMap (K := K))) (paramState y) := by
  refine (rationalLocalP ((Fin 6 × Fin 2) ⊕ Unit) K).nearAt_discrepancy
    (ratState_paramState _) ?_ ?_
  · rw [paramState_witnessPoint, pathsDomain_attach]
    exact pathsDomain_witness K
  · rw [paramState_witnessPoint, leftPath_attach, rightPath_attach]
    exact fun h ↦ leftPath_ne_rightPath K (attach_injective _ h)

/-- **bR fails the tetrahedron equation for generic `g`.** There is a nonzero polynomial `c`
in `g` such that for every `g` with `c(g) ≠ 0` (then `g ≠ 0`), at a generic state all eight
local calls of the two paths lie in the domain of local uniqueness and the two paths end at
different states. -/
theorem exists_generic_discrepancy :
    ∃ c : MvPolynomial Unit K, c ≠ 0 ∧ ∀ g : K, eval (fun _ ↦ g) c ≠ 0 →
      Generically (Disc g) := by
  have h : Generically fun y : (Fin 6 × Fin 2) ⊕ Unit → K ↦
      Disc ((y ∘ Sum.inr) ()) (y ∘ Sum.inl) := by
    refine (nearAt_discrepancyP (K := K)).generically.mono fun y hy ↦ ?_
    simp only [paramState] at hy
    rw [pathsDomain_attach, leftPath_attach, rightPath_attach] at hy
    exact ⟨hy.1, fun h ↦ hy.2 (congrArg (attach _) h)⟩
  obtain ⟨c, hc, H⟩ := Generically.slice (Q := fun (p : Unit → K) x ↦ Disc (p ()) x) h
  exact ⟨c, hc, fun g hg ↦ H (fun _ ↦ g) hg⟩

/-- **bR fails the tetrahedron equation for all but finitely many `g`**: the set of parameters
at which the generic discrepancy fails is finite. -/
theorem finite_not_generically_discrepancy : {g : K | ¬ Generically (Disc g)}.Finite := by
  obtain ⟨c, hc, H⟩ := exists_generic_discrepancy (K := K)
  exact (finite_zeros_unit hc).subset fun g hg ↦ by_contra fun h ↦ hg (H g h)

/-- For every `g` off the zero set of `c`, the tetrahedron equation is not a generic identity
for `localMap g`. -/
theorem exists_not_generically_tetrahedron :
    ∃ c : MvPolynomial Unit K, c ≠ 0 ∧ ∀ g : K, eval (fun _ ↦ g) c ≠ 0 →
      ¬ Generically fun x : Fin 6 × Fin 2 → K ↦
        leftPath (localMap g) (coordState x) = rightPath (localMap g) (coordState x) := by
  obtain ⟨c, hc, H⟩ := exists_generic_discrepancy (K := K)
  exact ⟨c, hc, fun g hg ↦ Generically.not_of_not ((H g hg).mono fun _ hx ↦ hx.2)⟩

end IntegrableSystems.Simplex.GaugeClass8.BR
