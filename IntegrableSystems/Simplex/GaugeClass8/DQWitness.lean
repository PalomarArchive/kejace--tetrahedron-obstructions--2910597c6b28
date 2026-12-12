module

public import IntegrableSystems.Simplex.GaugeClass8.DQGeneric
public import IntegrableSystems.Simplex.GaugeClass8.ParamPaths

/-!
# The family `dQ` fails the tetrahedron equation for generic `(g, e)`

The parameters `(g, e)` are treated as two more coordinates (`ParamPaths.lean`): the local maps
`localMap g e` form one local map `attachMap localMapP` on labels `((g, e), (w, n))`, which is
rational on its domain (`rationalLocalP`). At the witness `(g, e) = (2, 3)` with the state

    (-1/2, 3), (-3, 1/2), (-1, -3), (-3, -1/2), (-2, -1), (-1/2, -3)

all eight local calls lie in the domain and the two paths differ in slot 0: `(-18, 2)` on the
left, `(228, 2)` on the right (every intermediate state is checked by `norm_num`; found by
`scripts/cas/gauge_class8/numwit_dq.py 2 3 250000 7`, Lean text printed by
`scripts/cas/gauge_class8/emit_numwit_dq.py`). Hence the discrepancy holds at a generic point of
the joint space of parameters and states (`TGL2Algebraic.RationalLocal.nearAt_discrepancy`), and
slicing (`Generically.slice`) gives:

* `exists_generic_discrepancy`: there is a nonzero polynomial `c(g, e)` such that for all
  `(g, e)` with `c(g, e) ≠ 0`, at a generic state all eight calls lie in the domain and the paths
  differ.

The kernel statement leaves the zero set of `c` (a proper closed subset of the parameter plane)
open.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass8.DQ

open MvPolynomial
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic
open IntegrableSystems.Simplex.TGL2BirSurface (labelOf coordState)

variable {σ K : Type*} [Field K]

/-! ### Rational dependence with varying parameters -/

theorem rationalEntriesAt_reverseP {p : σ → K} {g e : (σ → K) → K} (hg : RationalAt p g)
    (he : RationalAt p e) {w1 n1 w2 n2 w3 n3 : (σ → K) → K}
    (hw1 : RationalAt p w1) (hn1 : RationalAt p n1) (hw2 : RationalAt p w2)
    (hn2 : RationalAt p n2) (hw3 : RationalAt p w3) (hn3 : RationalAt p n3) :
    RationalEntriesAt p fun x ↦
      reverse (g x) (e x) ((w1 x, n1 x), (w2 x, n2 x), (w3 x, n3 x)) := by
  simp only [RationalEntriesAt, reverse]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> rational_at

theorem rationalAt_solveP {p : σ → K} {g e : (σ → K) → K} (hg : RationalAt p g)
    (he : RationalAt p e) (hg0 : g p ≠ 0) (he0 : e p ≠ 0)
    {M : (σ → K) → Entries K} (hM : RationalEntriesAt p M) :
    RationalAt p (fun x ↦ (M x).guard (g x) (e x)) ∧
    ((M p).guard (g p) (e p) ≠ 0 →
      (RationalAt p (fun x ↦ (solve (g x) (e x) (M x)).1.1) ∧
        RationalAt p (fun x ↦ (solve (g x) (e x) (M x)).1.2)) ∧
      (RationalAt p (fun x ↦ (solve (g x) (e x) (M x)).2.1.1) ∧
        RationalAt p (fun x ↦ (solve (g x) (e x) (M x)).2.1.2)) ∧
      (RationalAt p (fun x ↦ (solve (g x) (e x) (M x)).2.2.1) ∧
        RationalAt p (fun x ↦ (solve (g x) (e x) (M x)).2.2.2))) := by
  obtain ⟨⟨h11, h12, h13⟩, h21, h22, h31⟩ := hM
  have hT : RationalAt p fun x ↦ (M x).T (e x) := by
    simp only [Entries.T]
    rational_at
  have hN3 : RationalAt p fun x ↦ (M x).N3 (g x) (e x) := by
    simp only [Entries.N3]
    rational_at
  have hD1 : RationalAt p fun x ↦ (M x).D1 (g x) (e x) := by
    simp only [Entries.D1]
    rational_at
  have hD2 : RationalAt p fun x ↦ (M x).D2 (g x) (e x) := by
    simp only [Entries.D2]
    rational_at
  have hD3 : RationalAt p fun x ↦ (M x).D3 (g x) (e x) := by
    simp only [Entries.D3]
    rational_at
  have hU : RationalAt p fun x ↦ (M x).U := by
    simp only [Entries.U]
    rational_at
  have hguard : RationalAt p fun x ↦ (M x).guard (g x) (e x) := by
    simp only [Entries.guard]
    exact (((((h21.mul hT).mul hD1).mul hD2).mul hD3)).mul ((h13.mul h22).mul h31)
  refine ⟨hguard, fun h0 ↦ ?_⟩
  simp only [Entries.guard, mul_ne_zero_iff] at h0
  obtain ⟨⟨⟨⟨⟨e21, eT⟩, eD1⟩, eD2⟩, eD3⟩, -, e31⟩ := h0
  simp only [solve]
  exact ⟨⟨(((hg.mul h31).mul hT).sub hD2).div ((hg.mul h31).mul hT)
        (mul_ne_zero (mul_ne_zero hg0 e31) eT),
      (hg.mul h11).div h21 e21⟩,
    ⟨(h31.add he).div he he0, ((he.mul h21).mul hT).neg.div hD2 eD2⟩,
    (he.mul hN3).div hD1 eD1,
    (hU.mul hD1).div (he.mul hD3) (mul_ne_zero he0 eD3)⟩

/-- The local map with the parameter pair `a = (g, e)`. -/
abbrev localMapP (a : K × K) : Triple (Label K) → Triple (Label K) := localMap a.1 a.2

/-- The domain with the parameters: `g ≠ 0`, `e ≠ 0` and the guard does not vanish. -/
def DomP (a : K × K) (q : Triple (Label K)) : Prop := a.1 ≠ 0 ∧ a.2 ≠ 0 ∧ Domain a.1 a.2 q

variable (σ K) in
/-- Rational dependence of a parameter-carrying label `((g, e), (w, n))`: all four coordinates
are rational. The local map `attachMap localMapP` preserves it on its domain. -/
def rationalLocalP :
    RationalLocal σ K (attachMap (localMapP (K := K))) (attachDom (DomP (K := K))) where
  Rat p f := RationalAt p (fun x ↦ (f x).1.1) ∧ RationalAt p (fun x ↦ (f x).1.2) ∧
    RationalAt p (fun x ↦ (f x).2.1) ∧ RationalAt p (fun x ↦ (f x).2.2)
  map h₁ h₂ h₃ hdom := by
    obtain ⟨hg0, he0, hd⟩ := hdom
    obtain ⟨⟨r1, r2⟩, ⟨r3, r4⟩, r5, r6⟩ :=
      (rationalAt_solveP h₁.1 h₁.2.1 hg0 he0 (rationalEntriesAt_reverseP h₁.1 h₁.2.1
        h₁.2.2.1 h₁.2.2.2 h₂.2.2.1 h₂.2.2.2 h₃.2.2.1 h₃.2.2.2)).2 hd
    exact ⟨⟨h₁.1, h₁.2.1, r1, r2⟩, ⟨h₁.1, h₁.2.1, r3, r4⟩, h₁.1, h₁.2.1, r5, r6⟩
  domain h₁ h₂ h₃ hdom := by
    obtain ⟨hg0, he0, hd⟩ := hdom
    exact (h₁.1.nearAt_ne_zero hg0).and ((h₁.2.1.nearAt_ne_zero he0).and
      ((rationalAt_solveP h₁.1 h₁.2.1 hg0 he0 (rationalEntriesAt_reverseP h₁.1 h₁.2.1
        h₁.2.2.1 h₁.2.2.2 h₂.2.2.1 h₂.2.2.2 h₃.2.2.1 h₃.2.2.2)).1.nearAt_ne_zero hd))
  separated := by
    intro p f f' hf hf' hne
    by_cases h0 : (f p).1.1 = (f' p).1.1
    · by_cases h0' : (f p).1.2 = (f' p).1.2
      · by_cases h1 : (f p).2.1 = (f' p).2.1
        · have h2 : (f p).2.2 ≠ (f' p).2.2 := fun h2 ↦
            hne (Prod.ext (Prod.ext h0 h0') (Prod.ext h1 h2))
          exact (hf.2.2.2.nearAt_ne hf'.2.2.2 h2).mono fun x hx he ↦
            hx (congrArg (fun t : (K × K) × Label K ↦ t.2.2) he)
        · exact (hf.2.2.1.nearAt_ne hf'.2.2.1 h1).mono fun x hx he ↦
            hx (congrArg (fun t : (K × K) × Label K ↦ t.2.1) he)
      · exact (hf.2.1.nearAt_ne hf'.2.1 h0').mono fun x hx he ↦
          hx (congrArg (fun t : (K × K) × Label K ↦ t.1.2) he)
    · exact (hf.1.nearAt_ne hf'.1 h0).mono fun x hx he ↦
        hx (congrArg (fun t : (K × K) × Label K ↦ t.1.1) he)

/-! ### The witness at `(g, e) = (2, 3)` -/

section Witness

variable (K)

/-- The witness state, labels `(w, n)` in the plane order `(12,13,23,14,24,34)`. -/
def witness : State (Label K) :=
  ![(-1 / 2, 3), (-3, 1 / 2), (-1, -3), (-3, -1 / 2), (-2, -1), (-1 / 2, -3)]

def left1 : State (Label K) :=
  ![(-13 / 5, 1), (2, -5 / 2), (43 / 18, 1), (-3, -1 / 2), (-2, -1), (-1 / 2, -3)]

def left2 : State (Label K) :=
  ![(-18, 2), (2, -5 / 2), (43 / 18, 1), (23 / 5, 1 / 19), (5 / 2, 72 / 185), (-1 / 2, -3)]

def left3 : State (Label K) :=
  ![(-18, 2), (-19 / 20, -4 / 19), (43 / 18, 1), (1 / 2, 30 / 13), (5 / 2, 72 / 185), (55, 1 / 19)]

def left4 : State (Label K) :=
  ![(-18, 2), (-19 / 20, -4 / 19), (197 / 20, 76 / 555), (1 / 2, 30 / 13), (26, 30 / 1121),
    (-409 / 341, -31 / 44)]

def right1 : State (Label K) :=
  ![(-1 / 2, 3), (-3, 1 / 2), (-47 / 4, -4 / 3), (-3, -1 / 2), (2, 18 / 17), (25 / 19, 19 / 22)]

def right2 : State (Label K) :=
  ![(-1 / 2, 3), (-167 / 22, 22 / 3), (-47 / 4, -4 / 3), (11 / 19, -19 / 126), (2, 18 / 17),
    (167 / 137, 137 / 170)]

def right3 : State (Label K) :=
  ![(144 / 17, 34 / 63), (-167 / 22, 22 / 3), (-47 / 4, -4 / 3), (1 / 2, 18 / 127),
    (44 / 59, 118 / 225), (167 / 137, 137 / 170)]

def right4 : State (Label K) :=
  ![(228, 2), (-123 / 4, 4 / 227), (41 / 14, 10 / 39), (1 / 2, 18 / 127), (44 / 59, 118 / 225),
    (167 / 137, 137 / 170)]

variable [CharZero K]

/-- Evaluate the local map at `(g, e) = (2, 3)` or its domain at explicit rational labels. -/
local macro "local_eval" : tactic =>
  `(tactic| (simp only [localMap, solve, reverse, DomP, Domain, Entries.guard, Entries.T,
    Entries.N3, Entries.D1, Entries.D2, Entries.D3, Entries.U, Prod.mk.injEq]; norm_num))

theorem local_left1 :
    localMap (2 : K) 3
      ((-1 / 2, 3), (-3, 1 / 2), (-1, -3)) =
      ((-13 / 5, 1), (2, -5 / 2), (43 / 18, 1)) := by
  local_eval

theorem local_left2 :
    localMap (2 : K) 3
      ((-13 / 5, 1), (-3, -1 / 2), (-2, -1)) =
      ((-18, 2), (23 / 5, 1 / 19), (5 / 2, 72 / 185)) := by
  local_eval

theorem local_left3 :
    localMap (2 : K) 3
      ((2, -5 / 2), (23 / 5, 1 / 19), (-1 / 2, -3)) =
      ((-19 / 20, -4 / 19), (1 / 2, 30 / 13), (55, 1 / 19)) := by
  local_eval

theorem local_left4 :
    localMap (2 : K) 3
      ((43 / 18, 1), (5 / 2, 72 / 185), (55, 1 / 19)) =
      ((197 / 20, 76 / 555), (26, 30 / 1121), (-409 / 341, -31 / 44)) := by
  local_eval

theorem local_right1 :
    localMap (2 : K) 3
      ((-1, -3), (-2, -1), (-1 / 2, -3)) =
      ((-47 / 4, -4 / 3), (2, 18 / 17), (25 / 19, 19 / 22)) := by
  local_eval

theorem local_right2 :
    localMap (2 : K) 3
      ((-3, 1 / 2), (-3, -1 / 2), (25 / 19, 19 / 22)) =
      ((-167 / 22, 22 / 3), (11 / 19, -19 / 126), (167 / 137, 137 / 170)) := by
  local_eval

theorem local_right3 :
    localMap (2 : K) 3
      ((-1 / 2, 3), (11 / 19, -19 / 126), (2, 18 / 17)) =
      ((144 / 17, 34 / 63), (1 / 2, 18 / 127), (44 / 59, 118 / 225)) := by
  local_eval

theorem local_right4 :
    localMap (2 : K) 3
      ((144 / 17, 34 / 63), (-167 / 22, 22 / 3), (-47 / 4, -4 / 3)) =
      ((228, 2), (-123 / 4, 4 / 227), (41 / 14, 10 / 39)) := by
  local_eval

theorem domain_left1 :
    DomP ((2 : K), 3)
      ((-1 / 2, 3), (-3, 1 / 2), (-1, -3)) := by
  local_eval

theorem domain_left2 :
    DomP ((2 : K), 3)
      ((-13 / 5, 1), (-3, -1 / 2), (-2, -1)) := by
  local_eval

theorem domain_left3 :
    DomP ((2 : K), 3)
      ((2, -5 / 2), (23 / 5, 1 / 19), (-1 / 2, -3)) := by
  local_eval

theorem domain_left4 :
    DomP ((2 : K), 3)
      ((43 / 18, 1), (5 / 2, 72 / 185), (55, 1 / 19)) := by
  local_eval

theorem domain_right1 :
    DomP ((2 : K), 3)
      ((-1, -3), (-2, -1), (-1 / 2, -3)) := by
  local_eval

theorem domain_right2 :
    DomP ((2 : K), 3)
      ((-3, 1 / 2), (-3, -1 / 2), (25 / 19, 19 / 22)) := by
  local_eval

theorem domain_right3 :
    DomP ((2 : K), 3)
      ((-1 / 2, 3), (11 / 19, -19 / 126), (2, 18 / 17)) := by
  local_eval

theorem domain_right4 :
    DomP ((2 : K), 3)
      ((144 / 17, 34 / 63), (-167 / 22, 22 / 3), (-47 / 4, -4 / 3)) := by
  local_eval

theorem step_left1 : step₁₂₃ (localMap (2 : K) 3) (witness K) = left1 K := by
  rw [step₁₂₃, onTriple_eq _ 0 1 2 _ _ _ _ (local_left1 K)]
  funext i
  fin_cases i <;> rfl

theorem step_left2 : step₁₂₄ (localMap (2 : K) 3) (left1 K) = left2 K := by
  rw [step₁₂₄, onTriple_eq _ 0 3 4 _ _ _ _ (local_left2 K)]
  funext i
  fin_cases i <;> rfl

theorem step_left3 : step₁₃₄ (localMap (2 : K) 3) (left2 K) = left3 K := by
  rw [step₁₃₄, onTriple_eq _ 1 3 5 _ _ _ _ (local_left3 K)]
  funext i
  fin_cases i <;> rfl

theorem step_left4 : step₂₃₄ (localMap (2 : K) 3) (left3 K) = left4 K := by
  rw [step₂₃₄, onTriple_eq _ 2 4 5 _ _ _ _ (local_left4 K)]
  funext i
  fin_cases i <;> rfl

theorem step_right1 : step₂₃₄ (localMap (2 : K) 3) (witness K) = right1 K := by
  rw [step₂₃₄, onTriple_eq _ 2 4 5 _ _ _ _ (local_right1 K)]
  funext i
  fin_cases i <;> rfl

theorem step_right2 : step₁₃₄ (localMap (2 : K) 3) (right1 K) = right2 K := by
  rw [step₁₃₄, onTriple_eq _ 1 3 5 _ _ _ _ (local_right2 K)]
  funext i
  fin_cases i <;> rfl

theorem step_right3 : step₁₂₄ (localMap (2 : K) 3) (right2 K) = right3 K := by
  rw [step₁₂₄, onTriple_eq _ 0 3 4 _ _ _ _ (local_right3 K)]
  funext i
  fin_cases i <;> rfl

theorem step_right4 : step₁₂₃ (localMap (2 : K) 3) (right3 K) = right4 K := by
  rw [step₁₂₃, onTriple_eq _ 0 1 2 _ _ _ _ (local_right4 K)]
  funext i
  fin_cases i <;> rfl

theorem pathsDomain_witness :
    PathsDomain (localMap (2 : K) 3) (DomP ((2 : K), 3)) (witness K) := by
  rw [pathsDomain_iff, step_left1, step_left2, step_left3, step_right1, step_right2,
    step_right3]
  exact ⟨⟨domain_left1 K, domain_left2 K, domain_left3 K, domain_left4 K⟩,
    domain_right1 K, domain_right2 K, domain_right3 K, domain_right4 K⟩

/-- The label of slot 0 is `(-18, 2)` on the left path and `(228, 2)` on the right path. -/
theorem leftPath_ne_rightPath :
    leftPath (localMap (2 : K) 3) (witness K) ≠ rightPath (localMap (2 : K) 3) (witness K) := by
  rw [leftPath, rightPath, step_left1, step_left2, step_left3, step_left4, step_right1,
    step_right2, step_right3, step_right4]
  intro h
  have he : (-18 : K) = 228 := congrArg (fun s : State (Label K) ↦ (s 0).1) h
  norm_num at he

end Witness

/-! ### Generic parameters -/

/-- The state with parameter coordinates `y (inr 0)`, `y (inr 1)` and label coordinates
`y ∘ inl`. -/
def paramState (y : (Fin 6 × Fin 2) ⊕ Fin 2 → K) : State ((K × K) × Label K) :=
  attach (y (Sum.inr 0), y (Sum.inr 1)) (coordState (y ∘ Sum.inl))

theorem ratState_paramState (p : (Fin 6 × Fin 2) ⊕ Fin 2 → K) :
    (rationalLocalP ((Fin 6 × Fin 2) ⊕ Fin 2) K).RatState p paramState :=
  fun k ↦ ⟨RationalAt.coord p (Sum.inr 0), RationalAt.coord p (Sum.inr 1),
    RationalAt.coord p (Sum.inl (k, 0)), RationalAt.coord p (Sum.inl (k, 1))⟩

variable (K) in
/-- The witness point: `(g, e) = (2, 3)` and the witness state. -/
def witnessPoint : (Fin 6 × Fin 2) ⊕ Fin 2 → K :=
  Sum.elim (fun i ↦ if i.2 = 0 then (witness K i.1).1 else (witness K i.1).2) ![2, 3]

theorem paramState_witnessPoint :
    paramState (witnessPoint K) = attach ((2 : K), 3) (witness K) := by
  funext k
  simp [paramState, attach, witnessPoint, coordState, labelOf]

/-- The discrepancy at parameters `(g, e)` and state coordinates `x`. -/
def Disc (g e : K) (x : Fin 6 × Fin 2 → K) : Prop :=
  PathsDomain (localMap g e) (DomP (g, e)) (coordState x) ∧
    leftPath (localMap g e) (coordState x) ≠ rightPath (localMap g e) (coordState x)

variable [CharZero K]

theorem nearAt_discrepancyP :
    NearAt (witnessPoint K) fun y ↦
      PathsDomain (attachMap (localMapP (K := K))) (attachDom DomP) (paramState y) ∧
        leftPath (attachMap (localMapP (K := K))) (paramState y) ≠
          rightPath (attachMap (localMapP (K := K))) (paramState y) := by
  refine (rationalLocalP ((Fin 6 × Fin 2) ⊕ Fin 2) K).nearAt_discrepancy
    (ratState_paramState _) ?_ ?_
  · rw [paramState_witnessPoint, pathsDomain_attach]
    exact pathsDomain_witness K
  · rw [paramState_witnessPoint, leftPath_attach, rightPath_attach]
    exact fun h ↦ leftPath_ne_rightPath K (attach_injective _ h)

/-- **dQ fails the tetrahedron equation for generic `(g, e)`.** There is a nonzero polynomial `c`
in `(g, e)` such that for all `(g, e)` with `c(g, e) ≠ 0` (then `g ≠ 0` and `e ≠ 0`), at a
generic state all eight local calls of the two paths lie in the domain of local uniqueness and
the two paths end at different states. -/
theorem exists_generic_discrepancy :
    ∃ c : MvPolynomial (Fin 2) K, c ≠ 0 ∧ ∀ g e : K, eval ![g, e] c ≠ 0 →
      Generically (Disc g e) := by
  have h : Generically fun y : (Fin 6 × Fin 2) ⊕ Fin 2 → K ↦
      Disc ((y ∘ Sum.inr) 0) ((y ∘ Sum.inr) 1) (y ∘ Sum.inl) := by
    refine (nearAt_discrepancyP (K := K)).generically.mono fun y hy ↦ ?_
    simp only [paramState] at hy
    rw [pathsDomain_attach, leftPath_attach, rightPath_attach] at hy
    exact ⟨hy.1, fun h ↦ hy.2 (congrArg (attach _) h)⟩
  obtain ⟨c, hc, H⟩ :=
    Generically.slice (Q := fun (p : Fin 2 → K) x ↦ Disc (p 0) (p 1) x) h
  exact ⟨c, hc, fun g e hge ↦ H ![g, e] hge⟩

/-- For all `(g, e)` off the zero set of `c`, the tetrahedron equation is not a generic identity
for `localMap g e`. -/
theorem exists_not_generically_tetrahedron :
    ∃ c : MvPolynomial (Fin 2) K, c ≠ 0 ∧ ∀ g e : K, eval ![g, e] c ≠ 0 →
      ¬ Generically fun x : Fin 6 × Fin 2 → K ↦
        leftPath (localMap g e) (coordState x) = rightPath (localMap g e) (coordState x) := by
  obtain ⟨c, hc, H⟩ := exists_generic_discrepancy (K := K)
  exact ⟨c, hc, fun g e hge ↦ Generically.not_of_not ((H g e hge).mono fun _ hx ↦ hx.2)⟩

end IntegrableSystems.Simplex.GaugeClass8.DQ
