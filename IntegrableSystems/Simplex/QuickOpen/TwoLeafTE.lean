module

public import IntegrableSystems.Simplex.QuickOpen.TwoLeafRigid

/-!
# The two-leaf family satisfies the tetrahedron equation

Notation of `TwoLeaf` and `TwoLeafRigid`. Assume `2 ≠ 0` and `3 ≠ 0` in `K`.

The two-leaf family is rigid on neither side, so the rigidity criterion
`GaugeClass3.paths_eq_of_rightRigidAt` does not apply to it. Its proof uses rigidity only for the
six pairs (left endpoint label, right endpoint label), slot by slot:

* `eq_one_of_right_pairs`, `eq_one_of_left_pairs`: for every family `A`, a gauge element `g` with
  `labels A t = act6 g (labels A s)` is trivial if, for each slot `i`, every right (or left)
  relation from `A (s i)` to `A (t i)` is trivial.

For the two-leaf family, `localMap` keeps the leaf of each slot (`leaf_onTriple`,
`leaf_leftPath`, `leaf_rightPath`). So the two endpoints have the same leaf in each slot, and a
relation between two labels of the same leaf is trivial (`rightRigid_of_leaf`).

**Result** (`tetrahedron_of_pathsDomain`). At every state `s` of six labels such that

* the eight inputs of the two paths lie in `Domain` (`PathsDomain localMap Domain s`), and
* the entry `a` of the block at the slots `1`, `3`, `4` of the left endpoint is not zero,

the two paths agree: `leftPath localMap s = rightPath localMap s`. The second hypothesis is
`Omega6` at the left endpoint (`omega6_labels_iff`); the other parts of `Omega6` hold for every
label of the two-leaf family.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.QuickOpen.TwoLeaf

open Matrix
open IntegrableSystems.Simplex.RefactorizationPrinciple
open IntegrableSystems.Simplex.GroupTetrahedronMaps
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge
open IntegrableSystems.Simplex.GaugeClass
open IntegrableSystems.Simplex.GaugeClass3 (exists_endpoint_gauge paths_eq_of_gauge_one)

variable {K : Type*} [Field K]

/-! ### Rigidity for pairs of labels -/

section Pairs

variable {Y : Type*} {A : Y → Matrix (Fin 2) (Fin 2) K}

private theorem gauge_eq_one {p q : Fin 4 → Kˣ} (hp : ∀ r, p r = 1) (hq : ∀ r, q r = 1) :
    ((p, q) : Gauge6 K) = 1 := by
  have h1 : p = 1 := funext hp
  have h2 : q = 1 := funext hq
  rw [h1, h2]
  rfl

/-- A gauge element relating two label tuples is trivial if, in each slot, every right relation
from the source label to the target label is trivial. -/
theorem eq_one_of_right_pairs {s t : State Y}
    (hR : ∀ (i : Fin 6) (α β : Kˣ), A (t i) = A (s i) * dg (α : K) (β : K) → α = 1 ∧ β = 1)
    {g : Gauge6 K} (hg : labels A t = act6 g (labels A s)) : g = 1 := by
  obtain ⟨p, q⟩ := g
  have h0 : A (t 0) = A (s 0) * dg (p 0 : K) (p 1 : K) := congrFun hg 0
  obtain ⟨e0, e1⟩ := hR 0 _ _ h0
  have h1 : A (t 1) = dg (((p 0)⁻¹ : Kˣ) : K) 1 * A (s 1) * dg (q 0 : K) (p 2 : K) :=
    congrFun hg 1
  rw [e0, inv_one, Units.val_one, dg_one_one, one_mul] at h1
  obtain ⟨f0, e2⟩ := hR 1 _ _ h1
  have h2 : A (t 2) = dg (((p 1)⁻¹ : Kˣ) : K) (((p 2)⁻¹ : Kˣ) : K) * A (s 2) *
      dg (q 1 : K) (q 2 : K) := congrFun hg 2
  rw [e1, e2, inv_one, Units.val_one, dg_one_one, one_mul] at h2
  obtain ⟨f1, f2⟩ := hR 2 _ _ h2
  have h3 : A (t 3) = dg (((q 0)⁻¹ : Kˣ) : K) 1 * A (s 3) * dg 1 (p 3 : K) := congrFun hg 3
  rw [f0, inv_one, Units.val_one, dg_one_one, one_mul] at h3
  obtain ⟨-, e3⟩ := hR 3 1 (p 3) (by rw [Units.val_one]; exact h3)
  have h4 : A (t 4) = dg (((q 1)⁻¹ : Kˣ) : K) (((p 3)⁻¹ : Kˣ) : K) * A (s 4) *
      dg 1 (q 3 : K) := congrFun hg 4
  rw [f1, e3, inv_one, Units.val_one, dg_one_one, one_mul] at h4
  obtain ⟨-, f3⟩ := hR 4 1 (q 3) (by rw [Units.val_one]; exact h4)
  refine gauge_eq_one (fun r ↦ ?_) (fun r ↦ ?_) <;> fin_cases r
  exacts [e0, e1, e2, e3, f0, f1, f2, f3]

/-- A gauge element relating two label tuples is trivial if, in each slot, every left relation
from the source label to the target label is trivial. -/
theorem eq_one_of_left_pairs {s t : State Y}
    (hL : ∀ (i : Fin 6) (α β : Kˣ), A (t i) = dg (α : K) (β : K) * A (s i) → α = 1 ∧ β = 1)
    {g : Gauge6 K} (hg : labels A t = act6 g (labels A s)) : g = 1 := by
  obtain ⟨p, q⟩ := g
  have h5 : A (t 5) = dg (((q 2)⁻¹ : Kˣ) : K) (((q 3)⁻¹ : Kˣ) : K) * A (s 5) := congrFun hg 5
  obtain ⟨a2, a3⟩ := hL 5 _ _ h5
  have f2 : q 2 = 1 := inv_eq_one.mp a2
  have f3 : q 3 = 1 := inv_eq_one.mp a3
  have h4 : A (t 4) = dg (((q 1)⁻¹ : Kˣ) : K) (((p 3)⁻¹ : Kˣ) : K) * A (s 4) *
      dg 1 (q 3 : K) := congrFun hg 4
  rw [f3, Units.val_one, dg_one_one, mul_one] at h4
  obtain ⟨a1, b3⟩ := hL 4 _ _ h4
  have f1 : q 1 = 1 := inv_eq_one.mp a1
  have e3 : p 3 = 1 := inv_eq_one.mp b3
  have h3 : A (t 3) = dg (((q 0)⁻¹ : Kˣ) : K) 1 * A (s 3) * dg 1 (p 3 : K) := congrFun hg 3
  rw [e3, Units.val_one, dg_one_one, mul_one] at h3
  obtain ⟨a0, -⟩ := hL 3 (q 0)⁻¹ 1 (by rw [Units.val_one]; exact h3)
  have f0 : q 0 = 1 := inv_eq_one.mp a0
  have h2 : A (t 2) = dg (((p 1)⁻¹ : Kˣ) : K) (((p 2)⁻¹ : Kˣ) : K) * A (s 2) *
      dg (q 1 : K) (q 2 : K) := congrFun hg 2
  rw [f1, f2, Units.val_one, dg_one_one, mul_one] at h2
  obtain ⟨b1, b2⟩ := hL 2 _ _ h2
  have e1 : p 1 = 1 := inv_eq_one.mp b1
  have e2 : p 2 = 1 := inv_eq_one.mp b2
  have h1 : A (t 1) = dg (((p 0)⁻¹ : Kˣ) : K) 1 * A (s 1) * dg (q 0 : K) (p 2 : K) :=
    congrFun hg 1
  rw [f0, e2, Units.val_one, dg_one_one, mul_one] at h1
  obtain ⟨b0, -⟩ := hL 1 (p 0)⁻¹ 1 (by rw [Units.val_one]; exact h1)
  have e0 : p 0 = 1 := inv_eq_one.mp b0
  refine gauge_eq_one (fun r ↦ ?_) (fun r ↦ ?_) <;> fin_cases r
  exacts [e0, e1, e2, e3, f0, f1, f2, f3]

end Pairs

/-! ### The leaves along the two paths -/

/-- A supported update by `localMap` keeps the leaf of every slot. -/
theorem leaf_onTriple (i j k m : Fin 6) (x : State (Lab K)) :
    (onTriple localMap i j k x m).1 = (x m).1 := by
  simp only [onTriple, Function.update_apply]
  split_ifs with h1 h2 h3
  · subst h1; rfl
  · subst h2; rfl
  · subst h3; rfl
  · rfl

/-- The left endpoint has the leaves of the initial state. -/
theorem leaf_leftPath (s : State (Lab K)) (m : Fin 6) :
    (leftPath localMap s m).1 = (s m).1 := by
  simp only [leftPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, leaf_onTriple]

/-- The right endpoint has the leaves of the initial state. -/
theorem leaf_rightPath (s : State (Lab K)) (m : Fin 6) :
    (rightPath localMap s m).1 = (s m).1 := by
  simp only [rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, leaf_onTriple]

/-! ### The tetrahedron equation -/

/-- `Omega6` for six labels of the two-leaf family: the entry `a` at the slots `1`, `3`, `4` is not
zero. -/
theorem omega6_labels_iff (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (t : State (Lab K)) :
    Omega6 (labels blk t) ↔ blk (t 1) 0 0 ≠ 0 ∧ blk (t 3) 0 0 ≠ 0 ∧ blk (t 4) 0 0 ≠ 0 := by
  constructor
  · intro h
    exact ⟨h.d1₀, h.d3₀, h.d4₀⟩
  · rintro ⟨h1, h3', h4⟩
    refine ⟨fun i ↦ blk_det_ne_zero h2 h3 _, h1, ?_, h3', ?_, h4, ?_⟩
    all_goals
      show blk _ 1 1 ≠ 0
      rw [blk_one_one]
      exact del_ne_zero h2 _

/-- The tetrahedron equation at one state, with `Omega6` at the left endpoint. -/
theorem tetrahedron_of_pathsDomain_omega (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (s : State (Lab K)) (hs : PathsDomain localMap Domain s)
    (hΩ : Omega6 (labels blk (leftPath localMap s))) :
    leftPath localMap s = rightPath localMap s := by
  have hD : ∀ q, Domain q → ∀ q', LocalEquation blk q q' ↔ q' = localMap q :=
    fun q hq q' ↦ local_iff h2 h3 q hq q'
  obtain ⟨g, hg⟩ := exists_endpoint_gauge blk localMap Domain hD s hs hΩ
    (fun i ↦ blk_det_ne_zero h2 h3 _)
  refine paths_eq_of_gauge_one blk localMap Domain hD s hs hg
    (eq_one_of_right_pairs (fun i α β h ↦ rightRigid_of_leaf h2 h3 ?_ h) hg)
  rw [leaf_rightPath, leaf_leftPath]

/-- **The tetrahedron equation at one state.** If the eight inputs of the two paths lie in `Domain`
and the entry `a` at the slots `1`, `3`, `4` of the left endpoint is not zero, then the two paths
of `localMap` agree. -/
theorem tetrahedron_of_pathsDomain (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (s : State (Lab K)) (hs : PathsDomain localMap Domain s)
    (ha : blk (leftPath localMap s 1) 0 0 ≠ 0 ∧ blk (leftPath localMap s 3) 0 0 ≠ 0 ∧
      blk (leftPath localMap s 4) 0 0 ≠ 0) :
    leftPath localMap s = rightPath localMap s :=
  tetrahedron_of_pathsDomain_omega h2 h3 s hs ((omega6_labels_iff h2 h3 _).mpr ha)

end IntegrableSystems.Simplex.QuickOpen.TwoLeaf

#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.eq_one_of_right_pairs
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.eq_one_of_left_pairs
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.tetrahedron_of_pathsDomain_omega
#print axioms IntegrableSystems.Simplex.QuickOpen.TwoLeaf.tetrahedron_of_pathsDomain
