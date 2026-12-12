module

public import IntegrableSystems.Simplex.GaugeClass2.StarGauge
public import IntegrableSystems.Simplex.TrackT.GraphLaxRecovery

/-!
# The gauge-rigid coordinate criterion

Let `A : X → M₂(K)` be an invertible shared family whose local map `R` satisfies the original
local iff. The two tetrahedron endpoints have the same six-factor product. A *gauge lemma*
`GaugeLemma C Rel` (`StarGauge.lean`) turns equal products into a gauge relation `Rel` between the
two label tuples, either the full `Gauge6` relation on `Omega6` or one of its projections to the
data of a vertex star. The family is *gauge rigid* for an `R`-invariant `φ : X → Y`, the relation
`Rel` and a region `S` (`GaugeRigid A φ Rel S`) if two label tuples of the family with the same
`φ`-values that are related by `Rel` have equal blocks on `S`.

* `tetrahedron_of_gaugeRigid`: gauge lemma + `C` on every left endpoint + `R`-invariance of `φ` +
  gauge rigidity on `S ∈ {all, first star, last star}` give the tetrahedron equation. On the
  first or last star the original local iff recovers the opposite face
  (`paths_eq_of_first_star`, `paths_eq_of_last_star`).

Gauge-rigid coordinates (each states that the relating gauge element acts trivially on the
region):

* `gaugeRigid_diag`: `φ` = diagonal pair, full gauge relation, all slots, nonzero diagonals;
* `gaugeRigid_lower_last`: `c` determines the block, `d ≠ 0`, bottom rows of the last star;
* `gaugeRigid_lower_first`: `c` determines the block, `a ≠ 0`, left columns of the first star;
* `gaugeRigid_ratio_first`: `b / det` determines the block, `d ≠ 0`, inverse rows, first star;
* `gaugeRigid_ratio_last`: `b / det` determines the block, `a ≠ 0`, inverse columns, last star;
* `gaugeRigid_pair_first`: `(c, b / det)` determines the block, `a, d ≠ 0`, first star.

Recovered theorems (same hypotheses as the originals):
`GaugeClass.tetrahedron_of_diagonal_invariant` (`tetrahedron_of_diagonal_invariant'`),
`TGL2Finite.tetrahedron_of_diagonal_preserving` in triangular form (`…_tri'`), the five star
recovery theorems of `TGL2BirCurve.StarRecovery` (`tetrahedron_of_pair_graph'`,
`tetrahedron_of_lower_graph_first'`, `…_last'`, `tetrahedron_of_upper_ratio_first'`, `…_last'`),
and the one-coordinate conditions of `TrackT.GraphLaxRecovery`
(`tetrahedron_of_lower_coordinate'`, `tetrahedron_of_lower_graph'`, `tetrahedron_of_upper_graph'`).

`act6_fix_lastStar` and `faceGauge_fixes_lastStar` show what `act6` alone gives: a gauge element
that fixes the last star (with `d₃, d₄ ≠ 0`) has `q = 1` and `p₃ = 1`, and every element of the
face-`012` torus `(p₀, p₁, p₂)` fixes it. So triviality on all six slots is not a property of
`act6`; it comes from the local iff (`eq_one_of_endpoint_gauge_fixes_lastStar`).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass2

open Matrix GroupTetrahedronMaps RefactorizationPrinciple TrackT.LaxEmbeddingBridge
open TrackT.InvertibleLaxEmbedding TrackT.LaxOutputSeparation GaugeClass

variable {K X : Type*} [Field K]

/-! ### Star principles at one state -/

section Paths

variable (A : X → Matrix (Fin 2) (Fin 2) K) (R : Triple X → Triple X)
  (hdet : ∀ x, (A x).det ≠ 0) (h : ∀ q q', LocalEquation A q q' ↔ q' = R q)

include hdet h

/-- Equal labels on the last vertex star of the two endpoints force equal endpoints. -/
theorem paths_eq_of_last_star (s : State X)
    (hm3 : A (leftPath R s 3) = A (rightPath R s 3))
    (hm4 : A (leftPath R s 4) = A (rightPath R s 4))
    (hm5 : A (leftPath R s 5) = A (rightPath R s 5)) : leftPath R s = rightPath R s := by
  have hp := canonicalProduct_paths_of_local A R (fun _ ↦ True)
    (fun q _ ↦ (h q (R q)).mpr rfl) s (fun _ ↦ ⟨trivial, trivial⟩)
  obtain ⟨h3, h4, h5⟩ :
      leftPath R s 3 = rightPath R s 3 ∧ leftPath R s 4 = rightPath R s 4 ∧
        leftPath R s 5 = rightPath R s 5 :=
    ⟨eq_of_output_of_matrix_eq A R h _ _ (outputLabel_leftPath R s 3) hm3,
      eq_of_output_of_matrix_eq A R h _ _ (outputLabel_leftPath R s 4) hm4,
      eq_of_output_of_matrix_eq A R h _ _ (outputLabel_leftPath R s 5) hm5⟩
  have he := face_product_eq_of_last_star (factor A) _ _
    (congrArg (factor A 3) h3) (congrArg (factor A 4) h4) (congrArg (factor A 5) h5)
    (factor_isUnit_of_det A _ _ (hdet _)) (factor_isUnit_of_det A _ _ (hdet _))
    (factor_isUnit_of_det A _ _ (hdet _)) hp
  let q := readTriple (step₁₂₄ R (step₁₃₄ R (step₂₃₄ R s))) 0 1 2
  have hq : readTriple (rightPath R s) 0 1 2 = R q := by
    simp [q, rightPath, step₁₂₃, onTriple, readTriple]
  have hl : LocalUniqueness.LocalRelation (factor A) 0 1 2 q
      (readTriple (leftPath R s) 0 1 2) := by
    simpa only [LocalUniqueness.LocalRelation, LocalRefactorization, ← hq,
      readTriple, mul_assoc, ← he] using
      (uniqueLocalSolution_of_local_iff A R h).refactorizes.face123 q trivial
  have ht := ((uniqueLocalSolution_of_local_iff A R h).unique123 q _ hl).trans hq.symm
  funext i
  fin_cases i
  · simpa [readTriple] using congrArg (fun q : Triple X ↦ q.1) ht
  · exact congrArg (fun q : Triple X ↦ q.2.1) ht
  · exact congrArg (fun q : Triple X ↦ q.2.2) ht
  · exact h3
  · exact h4
  · exact h5

/-- Equal labels on the first vertex star of the two endpoints force equal endpoints. -/
theorem paths_eq_of_first_star (s : State X)
    (hm0 : A (leftPath R s 0) = A (rightPath R s 0))
    (hm1 : A (leftPath R s 1) = A (rightPath R s 1))
    (hm3 : A (leftPath R s 3) = A (rightPath R s 3)) : leftPath R s = rightPath R s := by
  have hp := canonicalProduct_paths_of_local A R (fun _ ↦ True)
    (fun q _ ↦ (h q (R q)).mpr rfl) s (fun _ ↦ ⟨trivial, trivial⟩)
  apply state_eq_of_star_of_output (factor A) R (disjointCommute A)
    (uniqueLocalSolution_of_local_iff A R h)
    (fun i x ↦ factor_isUnit_of_det A i x (hdet x)) _ _
    (eq_of_output_of_matrix_eq A R h _ _ (outputLabel_leftPath R s 0) hm0)
    (eq_of_output_of_matrix_eq A R h _ _ (outputLabel_leftPath R s 1) hm1)
    (eq_of_output_of_matrix_eq A R h _ _ (outputLabel_leftPath R s 3) hm3) hp
    (readTriple (step₁₃₄ R (step₁₂₄ R (step₁₂₃ R s))) 2 4 5)
  simp [leftPath, step₂₃₄, onTriple, readTriple]

/-- Equal labels on a region of the two endpoints force equal endpoints. -/
theorem paths_eq_of_region (S : Star) (s : State X)
    (hm : ∀ i, S.Mem i → A (leftPath R s i) = A (rightPath R s i)) :
    leftPath R s = rightPath R s := by
  cases S with
  | all =>
    funext i
    exact eq_of_output_of_matrix_eq A R h _ _ (outputLabel_leftPath R s i) (hm i trivial)
  | first =>
    exact paths_eq_of_first_star A R hdet h s (hm 0 (Or.inl rfl))
      (hm 1 (Or.inr (Or.inl rfl))) (hm 3 (Or.inr (Or.inr rfl)))
  | last =>
    exact paths_eq_of_last_star A R hdet h s (hm 3 (Or.inl rfl))
      (hm 4 (Or.inr (Or.inl rfl))) (hm 5 (Or.inr (Or.inr rfl)))

end Paths

/-! ### The criterion -/

/-- Gauge rigidity of a family: label tuples with the same `φ`-values that are related by
`Rel` have equal blocks on the region `S`. -/
def GaugeRigid {Y : Type*} (A : X → Matrix (Fin 2) (Fin 2) K) (φ : X → Y)
    (Rel : Blocks K → Blocks K → Prop) (S : Star) : Prop :=
  ∀ s t : State X, (∀ i, φ (t i) = φ (s i)) → Rel (labels A s) (labels A t) →
    ∀ i, S.Mem i → A (s i) = A (t i)

/-- **Gauge-rigid coordinate criterion.** A gauge lemma whose open condition holds at every
left endpoint, an `R`-invariant `φ`, and gauge rigidity of the family give the tetrahedron
equation. -/
theorem tetrahedron_of_gaugeRigid {Y : Type*} (A : X → Matrix (Fin 2) (Fin 2) K)
    (R : Triple X → Triple X) (hdet : ∀ x, (A x).det ≠ 0)
    (h : ∀ q q', LocalEquation A q q' ↔ q' = R q)
    (C : Blocks K → Prop) (Rel : Blocks K → Blocks K → Prop) (hG : GaugeLemma C Rel)
    (hC : ∀ s : State X, C (labels A (leftPath R s)))
    (φ : X → Y) (hφ : ∀ q, φ (R q).1 = φ q.1 ∧ φ (R q).2.1 = φ q.2.1 ∧ φ (R q).2.2 = φ q.2.2)
    (S : Star) (hrig : GaugeRigid A φ Rel S) : IsTetrahedronMap R := by
  intro s
  have hp := canonicalProduct_paths_of_local A R (fun _ ↦ True)
    (fun q _ ↦ (h q (R q)).mpr rfl) s (fun _ ↦ ⟨trivial, trivial⟩)
  have hrel : Rel (labels A (leftPath R s)) (labels A (rightPath R s)) :=
    hG _ _ (fun _ ↦ hdet _) (fun _ ↦ hdet _) (hC s) hp.symm
  have hφs (i : Fin 6) : φ (rightPath R s i) = φ (leftPath R s i) :=
    (TGL2Finite.rightPath_invariant φ R hφ s i).trans
      (TGL2Finite.leftPath_invariant φ R hφ s i).symm
  exact paths_eq_of_region A R hdet h S s (hrig _ _ hφs hrel)

/-- The criterion without an invariant: the family alone is gauge rigid. -/
theorem tetrahedron_of_gaugeRigid_family (A : X → Matrix (Fin 2) (Fin 2) K)
    (R : Triple X → Triple X) (hdet : ∀ x, (A x).det ≠ 0)
    (h : ∀ q q', LocalEquation A q q' ↔ q' = R q)
    (C : Blocks K → Prop) (Rel : Blocks K → Blocks K → Prop) (hG : GaugeLemma C Rel)
    (hC : ∀ s : State X, C (labels A (leftPath R s))) (S : Star)
    (hrig : GaugeRigid A (fun _ ↦ ()) Rel S) : IsTetrahedronMap R :=
  tetrahedron_of_gaugeRigid A R hdet h C Rel hG hC (fun _ ↦ ()) (fun _ ↦ ⟨rfl, rfl, rfl⟩) S hrig

/-! ### Gauge-rigid coordinates -/

section Rigid

variable (A : X → Matrix (Fin 2) (Fin 2) K)

private theorem eq_one_of_mul_eq {x u : K} (hx : x ≠ 0) (h : x * u = x) : u = 1 :=
  mul_left_cancel₀ hx (h.trans (mul_one x).symm)

private theorem eq_one_of_eq_mul {x u : K} (hx : x ≠ 0) (h : x = x * u) : u = 1 :=
  eq_one_of_mul_eq hx h.symm

private theorem one_of_eq_inv_mul {x u : K} (hx : x ≠ 0) (h : x = u⁻¹ * x) : u = 1 := by
  have h' : u⁻¹ = 1 := mul_right_cancel₀ hx (h.symm.trans (one_mul x).symm)
  exact inv_eq_one.mp h'

private theorem one_of_eq_div {x u : K} (hx : x ≠ 0) (h : x = x / u) : u = 1 := by
  have h' : u⁻¹ = 1 := by
    have : x * u⁻¹ = x * 1 := by rw [mul_one, ← div_eq_mul_inv]; exact h.symm
    exact mul_left_cancel₀ hx this
  exact inv_eq_one.mp h'

private theorem one_of_eq_div_inv {x u : K} (hx : x ≠ 0) (h : x = x / u⁻¹) : u = 1 := by
  rw [div_inv_eq_mul] at h
  exact eq_one_of_eq_mul hx h

/-- Diagonal pairs: a gauge element preserving the diagonal pairs of six blocks with nonzero
diagonal entries is trivial. -/
theorem gaugeRigid_diag (ha : ∀ x, A x 0 0 ≠ 0) (hd : ∀ x, A x 1 1 ≠ 0) :
    GaugeRigid A (fun x ↦ (A x 0 0, A x 1 1)) FullRel .all := by
  rintro s t hφ ⟨g, hg⟩ i -
  have h1 : g = 1 := eq_one_of_act6_diag (s := labels A s) (fun _ ↦ ha _) (fun _ ↦ hd _)
    (fun k ↦ by rw [← hg]; exact congrArg Prod.fst (hφ k))
    (fun k ↦ by rw [← hg]; exact congrArg Prod.snd (hφ k))
  subst h1
  rw [act6_one] at hg
  exact (congrFun hg i).symm

/-- Lower-left entries on the last star: if `c` determines the block and `d ≠ 0`, a gauge
relation between bottom rows of the last star of two label tuples is trivial there. -/
theorem gaugeRigid_lower_last (hd : ∀ x, A x 1 1 ≠ 0)
    (hgraph : ∀ x y, A x 1 0 = A y 1 0 → A x = A y) :
    GaugeRigid A (fun _ ↦ ()) (RowRel .last 1) .last := by
  rintro s t - ⟨g, hg⟩
  have h30 := hg 3 (Or.inl rfl) 0
  have h31 := hg 3 (Or.inl rfl) 1
  have h40 := hg 4 (Or.inr (Or.inl rfl)) 0
  have h41 := hg 4 (Or.inr (Or.inl rfl)) 1
  have h50 := hg 5 (Or.inr (Or.inr rfl)) 0
  simp only [act6_apply, lsc, rsc, labels] at h30 h31 h40 h41 h50
  simp at h30 h31 h40 h41 h50
  have e3 : A (s 3) = A (t 3) := hgraph _ _ h30.symm
  have u3 : (g.1 3 : K) = 1 := by
    rw [e3] at h31
    exact eq_one_of_eq_mul (hd _) h31
  rw [u3, inv_one, one_mul] at h40 h41
  have e4 : A (s 4) = A (t 4) := hgraph _ _ h40.symm
  have u4 : (g.2 3 : K) = 1 := by
    rw [e4] at h41
    exact eq_one_of_eq_mul (hd _) h41
  rw [u4, inv_one, one_mul] at h50
  have e5 : A (s 5) = A (t 5) := hgraph _ _ h50.symm
  rintro i (rfl | rfl | rfl)
  exacts [e3, e4, e5]

/-- Lower-left entries on the first star: if `c` determines the block and `a ≠ 0`. -/
theorem gaugeRigid_lower_first (ha : ∀ x, A x 0 0 ≠ 0)
    (hgraph : ∀ x y, A x 1 0 = A y 1 0 → A x = A y) :
    GaugeRigid A (fun _ ↦ ()) (ColRel .first 0) .first := by
  rintro s t - ⟨g, hg⟩
  have h31 := hg 3 (Or.inr (Or.inr rfl)) 1
  have h30 := hg 3 (Or.inr (Or.inr rfl)) 0
  have h11 := hg 1 (Or.inr (Or.inl rfl)) 1
  have h10 := hg 1 (Or.inr (Or.inl rfl)) 0
  have h01 := hg 0 (Or.inl rfl) 1
  simp only [act6_apply, lsc, rsc, labels] at h31 h30 h11 h10 h01
  simp at h31 h30 h11 h10 h01
  have e3 : A (s 3) = A (t 3) := hgraph _ _ h31.symm
  have u3 : (g.2 0 : K) = 1 := by
    rw [e3] at h30
    exact one_of_eq_inv_mul (ha _) h30
  simp only [u3, mul_one] at h11 h10
  have e1 : A (s 1) = A (t 1) := hgraph _ _ h11.symm
  have u1 : (g.1 0 : K) = 1 := by
    rw [e1] at h10
    exact one_of_eq_inv_mul (ha _) h10
  simp only [u1, mul_one] at h01
  have e0 : A (s 0) = A (t 0) := hgraph _ _ h01.symm
  rintro i (rfl | rfl | rfl)
  exacts [e0, e1, e3]

/-- Ratios `b / det` on the first star: if `b / det` determines the block and `d ≠ 0`. -/
theorem gaugeRigid_ratio_first (hdet : ∀ x, (A x).det ≠ 0) (hd : ∀ x, A x 1 1 ≠ 0)
    (hgraph : ∀ x y, bt (A x) = bt (A y) → A x = A y) :
    GaugeRigid A (fun _ ↦ ()) FirstInvRel .first := by
  rintro s t - ⟨g, hg⟩
  obtain ⟨d3, b3⟩ := hg 3 (Or.inr (Or.inr rfl))
  obtain ⟨d1, b1⟩ := hg 1 (Or.inr (Or.inl rfl))
  obtain ⟨-, b0⟩ := hg 0 (Or.inl rfl)
  simp only [dl_act6, bt_act6, lsc, rsc, labels] at d3 b3 d1 b1 b0
  simp at d3 b3 d1 b1 b0
  have hδ : ∀ x, dl (A x) ≠ 0 := fun x ↦ (dl_ne_zero_iff (hdet x)).mpr (hd x)
  have e3 : A (s 3) = A (t 3) := hgraph _ _ b3.symm
  have u3 : (g.2 0 : K) = 1 := by
    rw [e3] at d3
    exact eq_one_of_eq_mul (hδ _) d3
  simp only [u3, mul_one, div_one] at b1 d1
  have e1 : A (s 1) = A (t 1) := hgraph _ _ b1.symm
  have u1 : (g.1 0 : K) = 1 := by
    rw [e1] at d1
    exact one_of_eq_div_inv (hδ _) d1
  simp only [u1, div_one] at b0
  have e0 : A (s 0) = A (t 0) := hgraph _ _ b0.symm
  rintro i (rfl | rfl | rfl)
  exacts [e0, e1, e3]

/-- Ratios `b / det` on the last star: if `b / det` determines the block and `a ≠ 0`. -/
theorem gaugeRigid_ratio_last (hdet : ∀ x, (A x).det ≠ 0) (ha : ∀ x, A x 0 0 ≠ 0)
    (hgraph : ∀ x y, bt (A x) = bt (A y) → A x = A y) :
    GaugeRigid A (fun _ ↦ ()) LastInvRel .last := by
  rintro s t - ⟨g, hg⟩
  obtain ⟨a3, b3⟩ := hg 3 (Or.inl rfl)
  obtain ⟨a4, b4⟩ := hg 4 (Or.inr (Or.inl rfl))
  obtain ⟨-, b5⟩ := hg 5 (Or.inr (Or.inr rfl))
  simp only [al_act6, bt_act6, lsc, rsc, labels] at a3 b3 a4 b4 b5
  simp at a3 b3 a4 b4 b5
  have hα : ∀ x, al (A x) ≠ 0 := fun x ↦ (al_ne_zero_iff (hdet x)).mpr (ha x)
  have e3 : A (s 3) = A (t 3) := hgraph _ _ b3.symm
  have u3 : (g.1 3 : K) = 1 := by
    rw [e3] at a3
    exact one_of_eq_div (hα _) a3
  simp only [u3, mul_one, inv_one, one_mul] at b4 a4
  have e4 : A (s 4) = A (t 4) := hgraph _ _ b4.symm
  have u4 : (g.2 3 : K) = 1 := by
    rw [e4] at a4
    exact one_of_eq_div (hα _) a4
  simp only [u4, mul_one] at b5
  have e5 : A (s 5) = A (t 5) := hgraph _ _ b5.symm
  rintro i (rfl | rfl | rfl)
  exacts [e3, e4, e5]

/-- The pair `(c, b / det)` on the first star: if the pair determines the block and `a, d ≠ 0`.
The two gauge elements (from column `0` of the product and row `0` of its inverse) may differ;
both become trivial on the star. -/
theorem gaugeRigid_pair_first (hdet : ∀ x, (A x).det ≠ 0) (ha : ∀ x, A x 0 0 ≠ 0)
    (hd : ∀ x, A x 1 1 ≠ 0) (hpair : ∀ x y, A x 1 0 = A y 1 0 → bt (A x) = bt (A y) → A x = A y) :
    GaugeRigid A (fun _ ↦ ()) (fun s s' ↦ ColRel .first 0 s s' ∧ FirstInvRel s s') .first := by
  rintro s t - ⟨⟨g, hg⟩, ⟨g', hg'⟩⟩
  have h31 := hg 3 (Or.inr (Or.inr rfl)) 1
  have h30 := hg 3 (Or.inr (Or.inr rfl)) 0
  have h11 := hg 1 (Or.inr (Or.inl rfl)) 1
  have h10 := hg 1 (Or.inr (Or.inl rfl)) 0
  have h01 := hg 0 (Or.inl rfl) 1
  simp only [act6_apply, lsc, rsc, labels] at h31 h30 h11 h10 h01
  simp at h31 h30 h11 h10 h01
  obtain ⟨d3, b3⟩ := hg' 3 (Or.inr (Or.inr rfl))
  obtain ⟨d1, b1⟩ := hg' 1 (Or.inr (Or.inl rfl))
  obtain ⟨-, b0⟩ := hg' 0 (Or.inl rfl)
  simp only [dl_act6, bt_act6, lsc, rsc, labels] at d3 b3 d1 b1 b0
  simp at d3 b3 d1 b1 b0
  have hδ : ∀ x, dl (A x) ≠ 0 := fun x ↦ (dl_ne_zero_iff (hdet x)).mpr (hd x)
  have e3 : A (s 3) = A (t 3) := hpair _ _ h31.symm b3.symm
  have u3 : (g.2 0 : K) = 1 := by
    rw [e3] at h30
    exact one_of_eq_inv_mul (ha _) h30
  have u3' : (g'.2 0 : K) = 1 := by
    rw [e3] at d3
    exact eq_one_of_eq_mul (hδ _) d3
  simp only [u3, mul_one] at h11 h10
  simp only [u3', mul_one, div_one] at b1 d1
  have e1 : A (s 1) = A (t 1) := hpair _ _ h11.symm b1.symm
  have u1 : (g.1 0 : K) = 1 := by
    rw [e1] at h10
    exact one_of_eq_inv_mul (ha _) h10
  have u1' : (g'.1 0 : K) = 1 := by
    rw [e1] at d1
    exact one_of_eq_div_inv (hδ _) d1
  simp only [u1, mul_one] at h01
  simp only [u1', div_one] at b0
  have e0 : A (s 0) = A (t 0) := hpair _ _ h01.symm b0.symm
  rintro i (rfl | rfl | rfl)
  exacts [e0, e1, e3]

end Rigid

/-! ### Recovered theorems -/

section Recovered

variable (A : X → Matrix (Fin 2) (Fin 2) K) (hdet : ∀ x, (A x).det ≠ 0)
  (R : Triple X → Triple X) (h : ∀ q q', LocalEquation A q q' ↔ q' = R q)

include hdet h

/-- `GaugeClass.tetrahedron_of_diagonal_invariant` from the criterion. -/
theorem tetrahedron_of_diagonal_invariant' (ha : ∀ x, A x 0 0 ≠ 0) (hd : ∀ x, A x 1 1 ≠ 0)
    (hdiag : ∀ q, (A (R q).1 0 0, A (R q).1 1 1) = (A q.1 0 0, A q.1 1 1) ∧
      (A (R q).2.1 0 0, A (R q).2.1 1 1) = (A q.2.1 0 0, A q.2.1 1 1) ∧
      (A (R q).2.2 0 0, A (R q).2.2 1 1) = (A q.2.2 0 0, A q.2.2 1 1)) :
    IsTetrahedronMap R :=
  tetrahedron_of_gaugeRigid A R hdet h Omega6 FullRel gaugeLemma_full
    (fun _ ↦ ⟨fun _ ↦ hdet _, ha _, hd _, ha _, hd _, ha _, hd _⟩)
    (fun x ↦ (A x 0 0, A x 1 1)) hdiag .all (gaugeRigid_diag A ha hd)

/-- `TGL2BirCurve.tetrahedron_of_lower_graph_last` from the criterion. -/
theorem tetrahedron_of_lower_graph_last' (hd : ∀ x, A x 1 1 ≠ 0)
    (hgraph : ∀ x y, A x 1 0 = A y 1 0 → A x = A y) : IsTetrahedronMap R :=
  tetrahedron_of_gaugeRigid_family A R hdet h _ _ gaugeLemma_lastRow
    (fun _ ↦ ⟨hd _, hd _⟩) .last (gaugeRigid_lower_last A hd hgraph)

/-- `TGL2BirCurve.tetrahedron_of_lower_graph_first` from the criterion. -/
theorem tetrahedron_of_lower_graph_first' (ha : ∀ x, A x 0 0 ≠ 0)
    (hgraph : ∀ x y, A x 1 0 = A y 1 0 → A x = A y) : IsTetrahedronMap R :=
  tetrahedron_of_gaugeRigid_family A R hdet h _ _ gaugeLemma_firstCol
    (fun _ ↦ ⟨ha _, ha _⟩) .first (gaugeRigid_lower_first A ha hgraph)

/-- `TGL2BirCurve.tetrahedron_of_upper_ratio_first` from the criterion. -/
theorem tetrahedron_of_upper_ratio_first' (hd : ∀ x, A x 1 1 ≠ 0)
    (hgraph : ∀ x y, TGL2BirCurve.beta A x = TGL2BirCurve.beta A y → A x = A y) :
    IsTetrahedronMap R :=
  tetrahedron_of_gaugeRigid_family A R hdet h _ _ gaugeLemma_firstInv
    (fun _ ↦ ⟨hd _, hd _⟩) .first (gaugeRigid_ratio_first A hdet hd hgraph)

/-- `TGL2BirCurve.tetrahedron_of_upper_ratio_last` from the criterion. -/
theorem tetrahedron_of_upper_ratio_last' (ha : ∀ x, A x 0 0 ≠ 0)
    (hgraph : ∀ x y, TGL2BirCurve.beta A x = TGL2BirCurve.beta A y → A x = A y) :
    IsTetrahedronMap R :=
  tetrahedron_of_gaugeRigid_family A R hdet h _ _ gaugeLemma_lastInv
    (fun _ ↦ ⟨ha _, ha _⟩) .last (gaugeRigid_ratio_last A hdet ha hgraph)

/-- `TGL2BirCurve.tetrahedron_of_pair_graph` from the criterion. -/
theorem tetrahedron_of_pair_graph' (ha : ∀ x, A x 0 0 ≠ 0) (hd : ∀ x, A x 1 1 ≠ 0)
    (hpair : ∀ x y, A x 1 0 = A y 1 0 → TGL2BirCurve.beta A x = TGL2BirCurve.beta A y →
      A x = A y) : IsTetrahedronMap R :=
  tetrahedron_of_gaugeRigid_family A R hdet h _ _ (gaugeLemma_firstCol.and gaugeLemma_firstInv)
    (fun _ ↦ ⟨⟨ha _, ha _⟩, ⟨hd _, hd _⟩⟩) .first (gaugeRigid_pair_first A hdet ha hd hpair)

/-- `TrackT.GraphLaxRecovery.tetrahedron_of_lower_coordinate` (constant nonzero lower-right
entry, lower-left coordinate determines the block) from the criterion. -/
theorem tetrahedron_of_lower_coordinate' (d : K) (hd : d ≠ 0) (hconst : ∀ x, A x 1 1 = d)
    (hgraph : ∀ x y, A x 1 0 = A y 1 0 → A x = A y) : IsTetrahedronMap R :=
  tetrahedron_of_lower_graph_last' A hdet R h (fun x ↦ (hconst x).symm ▸ hd) hgraph

end Recovered

/-- `TGL2Finite.tetrahedron_of_diagonal_preserving` (triangular blocks) from the criterion. -/
theorem tetrahedron_of_diagonal_preserving_tri' (a b d : X → K) (ha : ∀ x, a x ≠ 0)
    (hd : ∀ x, d x ≠ 0) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation (fun x ↦ TGL2Finite.tri (a x) (b x) (d x)) q q' ↔ q' = R q)
    (hdiag : ∀ q, (a (R q).1, d (R q).1) = (a q.1, d q.1) ∧
      (a (R q).2.1, d (R q).2.1) = (a q.2.1, d q.2.1) ∧
      (a (R q).2.2, d (R q).2.2) = (a q.2.2, d q.2.2)) : IsTetrahedronMap R :=
  tetrahedron_of_diagonal_invariant' _ (fun x ↦ by
      simp [TGL2Finite.tri, Matrix.det_fin_two, ha x, hd x]) R h
    (fun x ↦ by simpa [TGL2Finite.tri] using ha x) (fun x ↦ by simpa [TGL2Finite.tri] using hd x)
    (by simpa [TGL2Finite.tri] using hdiag)

/-- `TrackT.GraphLaxRecovery.tetrahedron_of_lower_graph` (the constant-determinant family
`[[κ + bc, b], [c, 1]]`, `c` determines `b`) from the criterion. -/
theorem tetrahedron_of_lower_graph' (κ : K) (hκ : κ ≠ 0) (b c : X → K)
    (hgraph : ∀ x y, c x = c y → b x = b y) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation (fun x ↦ TrackT.RegularConstantDeterminantLax.matrix κ (b x) (c x))
      q q' ↔ q' = R q) : IsTetrahedronMap R :=
  tetrahedron_of_lower_graph_last' _
    (fun x ↦ (TrackT.RegularConstantDeterminantLax.det_matrix κ (b x) (c x)).trans_ne hκ) R h
    (fun _ ↦ by simp [TrackT.RegularConstantDeterminantLax.matrix])
    (fun x y he ↦ by
      have hc : c x = c y := by simpa [TrackT.RegularConstantDeterminantLax.matrix] using he
      rw [hc, hgraph x y hc])

/-- `TrackT.GraphLaxRecovery.tetrahedron_of_upper_graph` (the constant-determinant family,
`b` determines `c`) from the criterion. -/
theorem tetrahedron_of_upper_graph' (κ : K) (hκ : κ ≠ 0) (b c : X → K)
    (hgraph : ∀ x y, b x = b y → c x = c y) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation (fun x ↦ TrackT.RegularConstantDeterminantLax.matrix κ (b x) (c x))
      q q' ↔ q' = R q) : IsTetrahedronMap R :=
  tetrahedron_of_upper_ratio_first' _
    (fun x ↦ (TrackT.RegularConstantDeterminantLax.det_matrix κ (b x) (c x)).trans_ne hκ) R h
    (fun _ ↦ by simp [TrackT.RegularConstantDeterminantLax.matrix])
    (fun x y he ↦ by
      have hb : b x = b y := by
        simpa [TGL2BirCurve.beta, TrackT.RegularConstantDeterminantLax.det_matrix,
          TrackT.RegularConstantDeterminantLax.matrix, hκ] using he
      rw [hb, hgraph x y hb])

/-! ### What `act6` alone gives on a star -/

/-- An invertible block has a nonzero first row. -/
theorem row0_ne_zero {M : Matrix (Fin 2) (Fin 2) K} (h : M.det ≠ 0) : M 0 0 ≠ 0 ∨ M 0 1 ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  rw [Matrix.det_fin_two, hc.1, hc.2]
  ring

/-- A gauge element fixing the last star of a tuple of invertible blocks with `d₃, d₄ ≠ 0` has
`q = 1` and `p₃ = 1`. -/
theorem act6_fix_lastStar {s : Blocks K} (hs : ∀ i, (s i).det ≠ 0) (h3 : s 3 1 1 ≠ 0)
    (h4 : s 4 1 1 ≠ 0) {g : Gauge6 K} (hfix : ∀ i, Star.last.Mem i → act6 g s i = s i) :
    g.2 = 1 ∧ g.1 3 = 1 := by
  have f (i : Fin 6) (hi : Star.last.Mem i) (r c : Fin 2) := congrFun (congrFun (hfix i hi) r) c
  have k311 := f 3 (Or.inl rfl) 1 1
  have k300 := f 3 (Or.inl rfl) 0 0
  have k301 := f 3 (Or.inl rfl) 0 1
  have k411 := f 4 (Or.inr (Or.inl rfl)) 1 1
  have k400 := f 4 (Or.inr (Or.inl rfl)) 0 0
  have k401 := f 4 (Or.inr (Or.inl rfl)) 0 1
  have k500 := f 5 (Or.inr (Or.inr rfl)) 0 0
  have k501 := f 5 (Or.inr (Or.inr rfl)) 0 1
  simp only [act6_apply, lsc, rsc] at k311 k300 k301 k411 k400 k401 k500 k501
  simp at k311 k300 k301 k411 k400 k401 k500 k501
  have p3 : (g.1 3 : K) = 1 := eq_one_of_mul_eq' h3 k311
  rw [p3, mul_one] at k301
  rw [p3, inv_one, one_mul] at k411
  have q3 : (g.2 3 : K) = 1 := eq_one_of_mul_eq' h4 k411
  rw [q3, mul_one] at k401
  have inv1 : ∀ {u : Kˣ} {x y : K}, (x ≠ 0 ∨ y ≠ 0) → (u : K)⁻¹ * x = x → (u : K)⁻¹ * y = y →
      (u : K) = 1 := by
    intro u x y hxy hx hy
    have hu : ((u : K))⁻¹ = 1 := by
      rcases hxy with h | h
      · exact mul_right_cancel₀ h (hx.trans (one_mul x).symm)
      · exact mul_right_cancel₀ h (hy.trans (one_mul y).symm)
    simpa using hu
  have q0 := inv1 (row0_ne_zero (hs 3)) k300 k301
  have q1 := inv1 (row0_ne_zero (hs 4)) k400 k401
  have q2 := inv1 (row0_ne_zero (hs 5)) k500 k501
  refine ⟨?_, Units.ext p3⟩
  funext r
  fin_cases r
  exacts [Units.ext q0, Units.ext q1, Units.ext q2, Units.ext q3]
where
  eq_one_of_mul_eq' {x u : K} (hx : x ≠ 0) (h : x * u = x) : u = 1 :=
    mul_left_cancel₀ hx (h.trans (mul_one x).symm)

/-- Every element of the face-`012` torus `(p₀, p₁, p₂)` fixes the last star. -/
theorem faceGauge_fixes_lastStar (u : Fin 3 → Kˣ) (s : Blocks K) (i : Fin 6)
    (hi : Star.last.Mem i) : act6 ((![u 0, u 1, u 2, 1], 1) : Gauge6 K) s i = s i := by
  ext r c
  rw [act6_apply]
  rcases hi with rfl | rfl | rfl <;> fin_cases r <;> fin_cases c <;> simp [lsc, rsc]

/-- With the original local iff, the endpoint gauge element is trivial as soon as it fixes the
last star of the left endpoint. -/
theorem eq_one_of_endpoint_gauge_fixes_lastStar (A : X → Matrix (Fin 2) (Fin 2) K)
    (R : Triple X → Triple X) (hdet : ∀ x, (A x).det ≠ 0)
    (h : ∀ q q', LocalEquation A q q' ↔ q' = R q) (s : State X) (g : Gauge6 K)
    (hg : labels A (rightPath R s) = act6 g (labels A (leftPath R s)))
    (hfix : ∀ i, Star.last.Mem i → act6 g (labels A (leftPath R s)) i = labels A (leftPath R s) i) :
    g = 1 := by
  refine (leftPath_eq_rightPath_iff A R h hdet s g hg).mp
    (paths_eq_of_region A R hdet h .last s fun i hi ↦ ?_)
  have := congrFun hg i
  rw [hfix i hi] at this
  exact this.symm

/-- The same for the first star. -/
theorem eq_one_of_endpoint_gauge_fixes_firstStar (A : X → Matrix (Fin 2) (Fin 2) K)
    (R : Triple X → Triple X) (hdet : ∀ x, (A x).det ≠ 0)
    (h : ∀ q q', LocalEquation A q q' ↔ q' = R q) (s : State X) (g : Gauge6 K)
    (hg : labels A (rightPath R s) = act6 g (labels A (leftPath R s)))
    (hfix : ∀ i, Star.first.Mem i →
      act6 g (labels A (leftPath R s)) i = labels A (leftPath R s) i) :
    g = 1 := by
  refine (leftPath_eq_rightPath_iff A R h hdet s g hg).mp
    (paths_eq_of_region A R hdet h .first s fun i hi ↦ ?_)
  have := congrFun hg i
  rw [hfix i hi] at this
  exact this.symm

end IntegrableSystems.Simplex.GaugeClass2
