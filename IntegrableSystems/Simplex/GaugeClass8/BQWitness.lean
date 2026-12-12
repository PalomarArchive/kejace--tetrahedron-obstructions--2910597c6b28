module

public import IntegrableSystems.Simplex.GaugeClass8.BQGeneric
public import IntegrableSystems.Simplex.GaugeClass8.ParamPaths

/-!
# The family `bQ` fails the tetrahedron equation for generic `(g, e)`

The parameters `(g, e)` are treated as two more coordinates (`ParamPaths.lean`): the local maps
`localMap g e` form one local map `attachMap fun p ↦ localMap p.1 p.2` on labels `((g, e), (t, d))`,
which is rational on its domain (`rationalLocalP`). At the witness `(g, e) = (1, 1)`, off the curve
`e = -1 - g`, with the state

    (-1, 1), (-1, 1), (-1/2, -1), (1, -1/2), (1/2, 2), (-2, -1)

all eight local calls lie in the domain and the two paths differ in slot 0: `(9/7, -10/9)` on the
left, `(7/9, -10/7)` on the right (every intermediate state is checked by `norm_num`; found by
`scripts/cas/gauge_class8/numwit_bq.py 1 1 30000 1`). Hence the discrepancy holds at a generic
point of the joint space of `(g, e)` and states (`TGL2Algebraic.RationalLocal.nearAt_discrepancy`),
and slicing (`Generically.slice`) gives:

* `exists_generic_discrepancy`: there is a nonzero polynomial `c(g, e)` such that for every
  `(g, e)` with `c(g, e) ≠ 0`, at a generic state all eight calls lie in the domain and the paths
  differ.

On the curve `e = -1 - g` the block is that of the family `X_g`, which satisfies the tetrahedron
equation (`GaugeClass7/Tri*.lean`, in its own modules; the two local maps are not identified
here). So the exceptional set cannot be empty, and the kernel statement leaves the zero set of
`c` open.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass8.BQ

open MvPolynomial
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.TGL2Algebraic
open IntegrableSystems.Simplex.TGL2BirSurface (labelOf coordState)

variable {σ K : Type*} [Field K]

/-! ### Rational dependence with varying parameters -/

theorem rationalEntriesAt_reverseP {p : σ → K} {g e : (σ → K) → K} (hg : RationalAt p g)
    (he : RationalAt p e) {t1 d1 t2 d2 t3 d3 : (σ → K) → K}
    (ht1 : RationalAt p t1) (hd1 : RationalAt p d1) (ht2 : RationalAt p t2)
    (hd2 : RationalAt p d2) (ht3 : RationalAt p t3) (hd3 : RationalAt p d3) :
    RationalEntriesAt p fun x ↦
      reverse (g x) (e x) ((t1 x, d1 x), (t2 x, d2 x), (t3 x, d3 x)) := by
  simp only [RationalEntriesAt, reverse]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> rational_at

theorem rationalAt_solveP {p : σ → K} {g e : (σ → K) → K} (hg : RationalAt p g)
    (he : RationalAt p e) (hg0 : g p ≠ 0) {M : (σ → K) → Entries K}
    (hM : RationalEntriesAt p M) :
    RationalAt p (fun x ↦ (M x).guard (g x) (e x)) ∧
    ((M p).guard (g p) (e p) ≠ 0 →
      (RationalAt p (fun x ↦ (solve (g x) (e x) (M x)).1.1) ∧
        RationalAt p (fun x ↦ (solve (g x) (e x) (M x)).1.2)) ∧
      (RationalAt p (fun x ↦ (solve (g x) (e x) (M x)).2.1.1) ∧
        RationalAt p (fun x ↦ (solve (g x) (e x) (M x)).2.1.2)) ∧
      (RationalAt p (fun x ↦ (solve (g x) (e x) (M x)).2.2.1) ∧
        RationalAt p (fun x ↦ (solve (g x) (e x) (M x)).2.2.2))) := by
  obtain ⟨⟨h11, h21, h22⟩, h31, h32, h33⟩ := hM
  have hU : RationalAt p fun x ↦ (M x).U (e x) := by
    simp only [Entries.U]
    rational_at
  have hN : RationalAt p fun x ↦ (M x).N (g x) (e x) := by
    simp only [Entries.N]
    rational_at
  have hV : RationalAt p fun x ↦ (M x).V (g x) (e x) := by
    simp only [Entries.V, Entries.U, Entries.N]
    rational_at
  have hY : RationalAt p fun x ↦ (M x).Y (g x) (e x) := by
    simp only [Entries.Y, Entries.U, Entries.N]
    rational_at
  have hguard : RationalAt p fun x ↦ (M x).guard (g x) (e x) := by
    simp only [Entries.guard]
    exact (((hU.mul hN).mul hV).mul hY).mul ((h11.mul h22).mul h33)
  refine ⟨hguard, fun h0 ↦ ?_⟩
  simp only [Entries.guard, mul_ne_zero_iff] at h0
  obtain ⟨⟨⟨⟨eU, eN⟩, eV⟩, eY⟩, ⟨-, e22⟩, e33⟩ := h0
  simp only [solve]
  exact ⟨⟨(h21.mul hV).div ((hg.mul h22).mul hY) (mul_ne_zero (mul_ne_zero hg0 e22) eY),
      (((hg.mul h22).mul h33).mul hU).div hV eV⟩,
    ⟨(h31.mul hN).div ((hg.mul h33).mul hU) (mul_ne_zero (mul_ne_zero hg0 e33) eU),
      ((hg.mul h33).mul hU).div hN eN⟩,
    h32.div h33 e33, hN.div (hg.mul hU) (mul_ne_zero hg0 eU)⟩

/-- The domain with the parameters `p = (g, e)`: `g ≠ 0` and the guard does not vanish. -/
def DomP (p : K × K) (q : Triple (Label K)) : Prop := p.1 ≠ 0 ∧ Domain p.1 p.2 q

variable (σ K) in
/-- Rational dependence of a parameter-carrying label `((g, e), (t, d))`: all four coordinates
are rational. The local map `attachMap fun p ↦ localMap p.1 p.2` preserves it on its domain. -/
def rationalLocalP :
    RationalLocal σ K (attachMap (fun p : K × K ↦ localMap p.1 p.2))
      (attachDom (DomP (K := K))) where
  Rat p f := (RationalAt p (fun x ↦ (f x).1.1) ∧ RationalAt p (fun x ↦ (f x).1.2)) ∧
    RationalAt p (fun x ↦ (f x).2.1) ∧ RationalAt p (fun x ↦ (f x).2.2)
  map h₁ h₂ h₃ hdom := by
    obtain ⟨hg0, hd⟩ := hdom
    obtain ⟨⟨r1, r2⟩, ⟨r3, r4⟩, r5, r6⟩ :=
      (rationalAt_solveP h₁.1.1 h₁.1.2 hg0 (rationalEntriesAt_reverseP h₁.1.1 h₁.1.2 h₁.2.1
        h₁.2.2 h₂.2.1 h₂.2.2 h₃.2.1 h₃.2.2)).2 hd
    exact ⟨⟨h₁.1, r1, r2⟩, ⟨h₁.1, r3, r4⟩, h₁.1, r5, r6⟩
  domain h₁ h₂ h₃ hdom := by
    obtain ⟨hg0, hd⟩ := hdom
    exact (h₁.1.1.nearAt_ne_zero hg0).and
      ((rationalAt_solveP h₁.1.1 h₁.1.2 hg0 (rationalEntriesAt_reverseP h₁.1.1 h₁.1.2 h₁.2.1
        h₁.2.2 h₂.2.1 h₂.2.2 h₃.2.1 h₃.2.2)).1.nearAt_ne_zero hd)
  separated := by
    intro p f f' hf hf' hne
    by_cases hg : (f p).1.1 = (f' p).1.1
    · by_cases he : (f p).1.2 = (f' p).1.2
      · by_cases h1 : (f p).2.1 = (f' p).2.1
        · have h2 : (f p).2.2 ≠ (f' p).2.2 := fun h2 ↦
            hne (Prod.ext (Prod.ext hg he) (Prod.ext h1 h2))
          exact (hf.2.2.nearAt_ne hf'.2.2 h2).mono fun x hx h ↦
            hx (congrArg (fun t : (K × K) × Label K ↦ t.2.2) h)
        · exact (hf.2.1.nearAt_ne hf'.2.1 h1).mono fun x hx h ↦
            hx (congrArg (fun t : (K × K) × Label K ↦ t.2.1) h)
      · exact (hf.1.2.nearAt_ne hf'.1.2 he).mono fun x hx h ↦
          hx (congrArg (fun t : (K × K) × Label K ↦ t.1.2) h)
    · exact (hf.1.1.nearAt_ne hf'.1.1 hg).mono fun x hx h ↦
        hx (congrArg (fun t : (K × K) × Label K ↦ t.1.1) h)

/-! ### The witness at `(g, e) = (1, 1)` -/

section Witness

variable (K)

/-- The witness state, labels `(t, d)` in the plane order `(12,13,23,14,24,34)`. -/
def witness : State (Label K) :=
  ![(-1, 1), (-1, 1), (-1 / 2, -1), (1, -1 / 2), (1 / 2, 2), (-2, -1)]

def left1 : State (Label K) :=
  ![(1 / 7, -4), (9 / 4, -2 / 3), (-1 / 2, 3 / 2), (1, -1 / 2), (1 / 2, 2), (-2, -1)]

def left2 : State (Label K) :=
  ![(9 / 7, -10 / 9), (9 / 4, -2 / 3), (-1 / 2, 3 / 2), (8 / 7, -1), (4, 1), (-2, -1)]

def left3 : State (Label K) :=
  ![(9 / 7, -10 / 9), (9 / 4, -2 / 3), (-1 / 2, 3 / 2), (1, -1), (4, 1), (-4 / 3, -1)]

def left4 : State (Label K) :=
  ![(9 / 7, -10 / 9), (9 / 4, -2 / 3), (-5 / 2, 3 / 10), (1, -1), (0, 1 / 3), (-2, -3)]

def right1 : State (Label K) :=
  ![(-1, 1), (-1, 1), (1, 1 / 2), (1, -1 / 2), (0, 1 / 2), (1, -4)]

def right2 : State (Label K) :=
  ![(-1, 1), (-8, -1 / 2), (1, 1 / 2), (-5 / 2, -4 / 5), (0, 1 / 2), (-2, -5 / 2)]

def right3 : State (Label K) :=
  ![(-2 / 3, 1), (-8, -1 / 2), (1, 1 / 2), (3 / 2, -2 / 3), (0, 3 / 5), (-2, -5 / 2)]

def right4 : State (Label K) :=
  ![(7 / 9, -10 / 7), (3 / 2, -2 / 3), (-2, 3 / 8), (3 / 2, -2 / 3), (0, 3 / 5), (-2, -5 / 2)]

variable [CharZero K]

/-- Evaluate the local map at `(g, e) = (1, 1)` or its domain at explicit rational labels. -/
local macro "local_eval" : tactic =>
  `(tactic| (simp only [localMap, solve, reverse, DomP, Domain, Entries.guard, Entries.U,
    Entries.N, Entries.V, Entries.Y, Prod.mk.injEq]; norm_num))

theorem local_left1 :
    localMap (1 : K) 1 ((-1, 1), (-1, 1), (-1 / 2, -1)) =
      ((1 / 7, -4), (9 / 4, -2 / 3), (-1 / 2, 3 / 2)) := by local_eval

theorem local_left2 :
    localMap (1 : K) 1 ((1 / 7, -4), (1, -1 / 2), (1 / 2, 2)) =
      ((9 / 7, -10 / 9), (8 / 7, -1), (4, 1)) := by local_eval

theorem local_left3 :
    localMap (1 : K) 1 ((9 / 4, -2 / 3), (8 / 7, -1), (-2, -1)) =
      ((9 / 4, -2 / 3), (1, -1), (-4 / 3, -1)) := by local_eval

theorem local_left4 :
    localMap (1 : K) 1 ((-1 / 2, 3 / 2), (4, 1), (-4 / 3, -1)) =
      ((-5 / 2, 3 / 10), (0, 1 / 3), (-2, -3)) := by local_eval

theorem local_right1 :
    localMap (1 : K) 1 ((-1 / 2, -1), (1 / 2, 2), (-2, -1)) =
      ((1, 1 / 2), (0, 1 / 2), (1, -4)) := by local_eval

theorem local_right2 :
    localMap (1 : K) 1 ((-1, 1), (1, -1 / 2), (1, -4)) =
      ((-8, -1 / 2), (-5 / 2, -4 / 5), (-2, -5 / 2)) := by local_eval

theorem local_right3 :
    localMap (1 : K) 1 ((-1, 1), (-5 / 2, -4 / 5), (0, 1 / 2)) =
      ((-2 / 3, 1), (3 / 2, -2 / 3), (0, 3 / 5)) := by local_eval

theorem local_right4 :
    localMap (1 : K) 1 ((-2 / 3, 1), (-8, -1 / 2), (1, 1 / 2)) =
      ((7 / 9, -10 / 7), (3 / 2, -2 / 3), (-2, 3 / 8)) := by local_eval

theorem domain_left1 : DomP ((1 : K), 1) ((-1, 1), (-1, 1), (-1 / 2, -1)) := by local_eval
theorem domain_left2 : DomP ((1 : K), 1) ((1 / 7, -4), (1, -1 / 2), (1 / 2, 2)) := by local_eval
theorem domain_left3 : DomP ((1 : K), 1) ((9 / 4, -2 / 3), (8 / 7, -1), (-2, -1)) := by
  local_eval
theorem domain_left4 : DomP ((1 : K), 1) ((-1 / 2, 3 / 2), (4, 1), (-4 / 3, -1)) := by
  local_eval
theorem domain_right1 : DomP ((1 : K), 1) ((-1 / 2, -1), (1 / 2, 2), (-2, -1)) := by local_eval
theorem domain_right2 : DomP ((1 : K), 1) ((-1, 1), (1, -1 / 2), (1, -4)) := by local_eval
theorem domain_right3 : DomP ((1 : K), 1) ((-1, 1), (-5 / 2, -4 / 5), (0, 1 / 2)) := by
  local_eval
theorem domain_right4 : DomP ((1 : K), 1) ((-2 / 3, 1), (-8, -1 / 2), (1, 1 / 2)) := by
  local_eval

theorem step_left1 : step₁₂₃ (localMap (1 : K) 1) (witness K) = left1 K := by
  rw [step₁₂₃, onTriple_eq _ 0 1 2 _ _ _ _ (local_left1 K)]
  funext i
  fin_cases i <;> rfl

theorem step_left2 : step₁₂₄ (localMap (1 : K) 1) (left1 K) = left2 K := by
  rw [step₁₂₄, onTriple_eq _ 0 3 4 _ _ _ _ (local_left2 K)]
  funext i
  fin_cases i <;> rfl

theorem step_left3 : step₁₃₄ (localMap (1 : K) 1) (left2 K) = left3 K := by
  rw [step₁₃₄, onTriple_eq _ 1 3 5 _ _ _ _ (local_left3 K)]
  funext i
  fin_cases i <;> rfl

theorem step_left4 : step₂₃₄ (localMap (1 : K) 1) (left3 K) = left4 K := by
  rw [step₂₃₄, onTriple_eq _ 2 4 5 _ _ _ _ (local_left4 K)]
  funext i
  fin_cases i <;> rfl

theorem step_right1 : step₂₃₄ (localMap (1 : K) 1) (witness K) = right1 K := by
  rw [step₂₃₄, onTriple_eq _ 2 4 5 _ _ _ _ (local_right1 K)]
  funext i
  fin_cases i <;> rfl

theorem step_right2 : step₁₃₄ (localMap (1 : K) 1) (right1 K) = right2 K := by
  rw [step₁₃₄, onTriple_eq _ 1 3 5 _ _ _ _ (local_right2 K)]
  funext i
  fin_cases i <;> rfl

theorem step_right3 : step₁₂₄ (localMap (1 : K) 1) (right2 K) = right3 K := by
  rw [step₁₂₄, onTriple_eq _ 0 3 4 _ _ _ _ (local_right3 K)]
  funext i
  fin_cases i <;> rfl

theorem step_right4 : step₁₂₃ (localMap (1 : K) 1) (right3 K) = right4 K := by
  rw [step₁₂₃, onTriple_eq _ 0 1 2 _ _ _ _ (local_right4 K)]
  funext i
  fin_cases i <;> rfl

theorem pathsDomain_witness :
    PathsDomain (localMap (1 : K) 1) (DomP ((1 : K), 1)) (witness K) := by
  rw [pathsDomain_iff, step_left1, step_left2, step_left3, step_right1, step_right2,
    step_right3]
  exact ⟨⟨domain_left1 K, domain_left2 K, domain_left3 K, domain_left4 K⟩,
    domain_right1 K, domain_right2 K, domain_right3 K, domain_right4 K⟩

/-- The label of slot 0 is `(9/7, -10/9)` on the left path and `(7/9, -10/7)` on the right
path. -/
theorem leftPath_ne_rightPath :
    leftPath (localMap (1 : K) 1) (witness K) ≠ rightPath (localMap (1 : K) 1) (witness K) := by
  rw [leftPath, rightPath, step_left1, step_left2, step_left3, step_left4, step_right1,
    step_right2, step_right3, step_right4]
  intro h
  have he : (9 / 7 : K) = 7 / 9 := congrArg (fun s : State (Label K) ↦ (s 0).1) h
  norm_num at he

end Witness

/-! ### Generic parameters -/

/-- The state with parameter coordinates `y (inr 0)`, `y (inr 1)` and label coordinates
`y ∘ inl`. -/
def paramState (y : (Fin 6 × Fin 2) ⊕ Fin 2 → K) : State ((K × K) × Label K) :=
  attach (y (Sum.inr 0), y (Sum.inr 1)) (coordState (y ∘ Sum.inl))

theorem ratState_paramState (p : (Fin 6 × Fin 2) ⊕ Fin 2 → K) :
    (rationalLocalP ((Fin 6 × Fin 2) ⊕ Fin 2) K).RatState p paramState :=
  fun k ↦ ⟨⟨RationalAt.coord p (Sum.inr 0), RationalAt.coord p (Sum.inr 1)⟩,
    RationalAt.coord p (Sum.inl (k, 0)), RationalAt.coord p (Sum.inl (k, 1))⟩

variable (K) in
/-- The witness point: `(g, e) = (1, 1)` and the witness state. -/
def witnessPoint : (Fin 6 × Fin 2) ⊕ Fin 2 → K :=
  Sum.elim (fun i ↦ if i.2 = 0 then (witness K i.1).1 else (witness K i.1).2) fun _ ↦ 1

theorem paramState_witnessPoint : paramState (witnessPoint K) = attach (1, 1) (witness K) := by
  funext k
  simp [paramState, attach, witnessPoint, coordState, labelOf]

/-- The discrepancy at parameters `(g, e)` and state coordinates `x`. -/
def Disc (g e : K) (x : Fin 6 × Fin 2 → K) : Prop :=
  PathsDomain (localMap g e) (DomP (g, e)) (coordState x) ∧
    leftPath (localMap g e) (coordState x) ≠ rightPath (localMap g e) (coordState x)

variable [CharZero K]

theorem nearAt_discrepancyP :
    NearAt (witnessPoint K) fun y ↦
      PathsDomain (attachMap (fun p : K × K ↦ localMap p.1 p.2)) (attachDom DomP)
          (paramState y) ∧
        leftPath (attachMap (fun p : K × K ↦ localMap p.1 p.2)) (paramState y) ≠
          rightPath (attachMap (fun p : K × K ↦ localMap p.1 p.2)) (paramState y) := by
  refine (rationalLocalP ((Fin 6 × Fin 2) ⊕ Fin 2) K).nearAt_discrepancy
    (ratState_paramState _) ?_ ?_
  · rw [paramState_witnessPoint, pathsDomain_attach]
    exact pathsDomain_witness K
  · rw [paramState_witnessPoint, leftPath_attach, rightPath_attach]
    exact fun h ↦ leftPath_ne_rightPath K (attach_injective _ h)

/-- **bQ fails the tetrahedron equation for generic `(g, e)`.** There is a nonzero polynomial
`c` in `(g, e)` such that for every `(g, e)` with `c(g, e) ≠ 0` (then `g ≠ 0`), at a generic
state all eight local calls of the two paths lie in the domain of local uniqueness and the two
paths end at different states. -/
theorem exists_generic_discrepancy :
    ∃ c : MvPolynomial (Fin 2) K, c ≠ 0 ∧ ∀ g e : K, eval ![g, e] c ≠ 0 →
      Generically (Disc g e) := by
  have h : Generically fun y : (Fin 6 × Fin 2) ⊕ Fin 2 → K ↦
      Disc ((y ∘ Sum.inr) 0) ((y ∘ Sum.inr) 1) (y ∘ Sum.inl) := by
    refine (nearAt_discrepancyP (K := K)).generically.mono fun y hy ↦ ?_
    simp only [paramState] at hy
    rw [pathsDomain_attach, leftPath_attach, rightPath_attach] at hy
    exact ⟨hy.1, fun h ↦ hy.2 (congrArg (attach _) h)⟩
  obtain ⟨c, hc, H⟩ := Generically.slice (Q := fun (p : Fin 2 → K) x ↦ Disc (p 0) (p 1) x) h
  exact ⟨c, hc, fun g e hge ↦ H ![g, e] hge⟩

/-- For every `(g, e)` off the zero set of `c`, the tetrahedron equation is not a generic
identity for `localMap g e`. -/
theorem exists_not_generically_tetrahedron :
    ∃ c : MvPolynomial (Fin 2) K, c ≠ 0 ∧ ∀ g e : K, eval ![g, e] c ≠ 0 →
      ¬ Generically fun x : Fin 6 × Fin 2 → K ↦
        leftPath (localMap g e) (coordState x) = rightPath (localMap g e) (coordState x) := by
  obtain ⟨c, hc, H⟩ := exists_generic_discrepancy (K := K)
  exact ⟨c, hc, fun g e hge ↦ Generically.not_of_not ((H g e hge).mono fun _ hx ↦ hx.2)⟩

end IntegrableSystems.Simplex.GaugeClass8.BQ
