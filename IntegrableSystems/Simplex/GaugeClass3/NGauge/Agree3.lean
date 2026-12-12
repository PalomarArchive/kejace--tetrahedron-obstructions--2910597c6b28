module

public import IntegrableSystems.Simplex.GaugeClass3.NGauge.Abstract
public import IntegrableSystems.Simplex.NSimplex.Tetrahedron
public import IntegrableSystems.Simplex.GaugeClass.Tetrahedron
public import IntegrableSystems.Simplex.SClassDimTest.OneSidedRigid

/-!
# The abstract gauge criterion at `N = 3` is the `GaugeClass` criterion

At `N = 3` the edges of `K₄` are the six planes of `RefactorizationPrinciple` (`NSimplex.rk3`),
the blocks are `2 × 2` matrices embedded as plane factors (`iota3`), and the eight-torus
`GaugeClass.Gauge6` acts by `GaugeClass.act6` transported along `rk3` (`act3`). This file shows
that these data are an instance of the abstract framework of `Abstract.lean`:

* `gaugeAction3`: a `GaugeAction` (product invariance is `GaugeClass.prod6_act6`);
* `gaugeLemma3`: the abstract gauge lemma holds on `Omega6` (`GaugeClass.exists_act6_of_prod6_eq`);
* `freeAt3`: freeness on invertible blocks (`GaugeClass.act6_injective`);
* `localIff3`: the original local iff of a shared family gives the N-simplex local iff of
  `NSimplex.lift3 R`.

`isTetrahedronMap_iff_gauge_trivial'` is then the abstract global criterion
(`isNSimplexMap_iff_gauge_trivial`) at `N = 3`, translated by `NSimplex.isNSimplexMap_lift3_iff`:
it has exactly the hypotheses of `GaugeClass.isTetrahedronMap_iff_gauge_trivial` (with the
`Omega6` condition read on the relabelled left endpoint).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass3.NGauge

open IntegrableSystems.Simplex.NSimplex
open IntegrableSystems.Simplex.GaugeClass
open IntegrableSystems.Simplex.TrackT.LaxEmbeddingBridge (factor LocalEquation localRelation_iff)

variable {K : Type*} [Field K]

/-- The plane-factor embedding at `N = 3`. -/
def iota3 (e : Edge 3) (B : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 4) (Fin 4) K :=
  factor (X := Matrix (Fin 2) (Fin 2) K) id (rk3 e) B

/-- An edge-indexed tuple of blocks as a `GaugeClass` six-tuple. -/
def toBlocks (s : Edge 3 → Matrix (Fin 2) (Fin 2) K) : Blocks K := fun i ↦ s (unrk3 i)

omit [Field K] in
theorem toBlocks_comp (b : Blocks K) : toBlocks (b ∘ rk3) = b :=
  funext fun i ↦ by simp [toBlocks, rk3_unrk3]

omit [Field K] in
theorem comp_toBlocks (s : Edge 3 → Matrix (Fin 2) (Fin 2) K) : toBlocks s ∘ rk3 = s :=
  funext fun e ↦ by simp [toBlocks, unrk3_rk3]

theorem tupleProduct_iota3 (s : Edge 3 → Matrix (Fin 2) (Fin 2) K) :
    tupleProduct iota3 s = prod6 (toBlocks s) := by
  conv_lhs => rw [← comp_toBlocks s]
  exact canonicalProduct_rk3 (factor (X := Matrix (Fin 2) (Fin 2) K) id) (toBlocks s)

/-- `GaugeClass.act6` transported to edge-indexed tuples. -/
def act3 (g : Gauge6 K) (s : Edge 3 → Matrix (Fin 2) (Fin 2) K) :
    Edge 3 → Matrix (Fin 2) (Fin 2) K :=
  act6 g (toBlocks s) ∘ rk3

variable (K) in
/-- **The `N = 3` gauge torus as an abstract gauge action.** -/
def gaugeAction3 : GaugeAction 3 (Matrix (Fin 2) (Fin 2) K) (Matrix (Fin 4) (Fin 4) K)
    (Gauge6 K) iota3 where
  act := act3
  act_one s := by simp only [act3, act6_one, comp_toBlocks]
  act_mul g h s := by simp only [act3, toBlocks_comp, act6_act6]
  prod_act g s := by rw [tupleProduct_iota3, tupleProduct_iota3, act3, toBlocks_comp, prod6_act6]

/-- **The `N = 3` gauge lemma in abstract form**, on `Omega6`. -/
theorem gaugeLemma3 :
    GaugeLemmaOn (gaugeAction3 K) (fun s ↦ Omega6 (toBlocks s))
      (fun t ↦ ∀ i, (toBlocks t i).det ≠ 0) := by
  intro s t hs ht hp
  rw [tupleProduct_iota3, tupleProduct_iota3] at hp
  obtain ⟨g, hg⟩ := exists_act6_of_prod6_eq hs ht hp
  refine ⟨g, ?_⟩
  show t = act6 g (toBlocks s) ∘ rk3
  rw [← hg, comp_toBlocks]

/-- Freeness at tuples of invertible blocks. -/
theorem freeAt3 {s : Edge 3 → Matrix (Fin 2) (Fin 2) K} (hs : ∀ i, (toBlocks s i).det ≠ 0) :
    FreeAt (gaugeAction3 K) s := by
  intro g hg
  have h : act6 g (toBlocks s) = act6 1 (toBlocks s) := by
    have := congrArg toBlocks hg
    simp only [gaugeAction3, act3, toBlocks_comp] at this
    rw [this, act6_one]
  exact act6_injective hs h

variable {X : Type*}

theorem factor_id_apply (A : X → Matrix (Fin 2) (Fin 2) K) (i : Fin 6) (a : X) :
    factor (X := Matrix (Fin 2) (Fin 2) K) id i (A a) = factor A i a := by
  fin_cases i <;> rfl

/-- The original local iff of a shared family gives the N-simplex local iff at `N = 3`. -/
theorem localIff3 (A : X → Matrix (Fin 2) (Fin 2) K) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation A q q' ↔ q' = R q) :
    LocalIff (factorOf iota3 fun _ ↦ A) (lift3 R) := by
  intro v q q'
  have key : (List.ofFn fun k ↦ factorOf iota3 (fun _ ↦ A) (starEdge v k) (q k)).reverse.prod =
      (List.ofFn fun k ↦ factorOf iota3 (fun _ ↦ A) (starEdge v k) (q' k)).prod ↔
      LocalEquation A (q 0, q 1, q 2) (q' 0, q' 1, q' 2) := by
    have e := localRelation_iff A v (q 0, q 1, q 2) (q' 0, q' 1, q' 2)
    rw [← e]
    simp only [factorOf, iota3, factor_id_apply, rk3_starEdge, List.ofFn_succ, List.ofFn_zero,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.prod_cons,
      List.prod_nil, mul_one, LocalUniqueness.LocalRelation]
    fin_cases v <;> simp [star3, TrackT.LaxEmbeddingBridge.facePlanes, mul_assoc]
  rw [key, h]
  constructor
  · intro hq
    funext k
    fin_cases k <;> simp [lift3, ← hq]
  · rintro rfl
    simp [lift3]

/-- **Agreement at `N = 3`.** The abstract global gauge criterion, applied to `gaugeAction3`,
`gaugeLemma3` and `localIff3` and translated by `NSimplex.isNSimplexMap_lift3_iff`, gives the
`GaugeClass` criterion: under the original local iff, invertible blocks and `Omega6` at every
left endpoint, `R` is a tetrahedron map iff every endpoint gauge element is trivial. -/
theorem isTetrahedronMap_iff_gauge_trivial' (A : X → Matrix (Fin 2) (Fin 2) K)
    (R : Triple X → Triple X) (h : ∀ q q', LocalEquation A q q' ↔ q' = R q)
    (hdet : ∀ a, (A a).det ≠ 0)
    (hΩ : ∀ x : State 3 X, Omega6 (toBlocks (blockLabels (fun _ ↦ A) (leftPath (lift3 R) x)))) :
    GroupTetrahedronMaps.IsTetrahedronMap R ↔ ∀ (x : State 3 X) (g : Gauge6 K),
      blockLabels (fun _ ↦ A) (rightPath (lift3 R) x) =
        act3 g (blockLabels (fun _ ↦ A) (leftPath (lift3 R) x)) → g = 1 := by
  rw [← isNSimplexMap_lift3_iff]
  have hc : DisjointCommute (factorOf iota3 fun _ ↦ A) := by
    have hc' := TrackT.LaxEmbeddingBridge.disjointCommute A
    intro e f hef a b
    simp only [factorOf, iota3, factor_id_apply]
    rcases rk3_of_disjoint e f hef with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ |
        ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp only [h₁, h₂]
    exacts [hc'.plane12_34 a b, (hc'.plane12_34 b a).symm, hc'.plane13_24 a b,
      (hc'.plane13_24 b a).symm, hc'.plane23_14 a b, (hc'.plane23_14 b a).symm]
  exact isNSimplexMap_iff_gauge_trivial (gaugeAction3 K) gaugeLemma3 hc (localIff3 A R h) hΩ
    (fun _ _ ↦ hdet _) (fun x ↦ freeAt3 fun _ ↦ hdet _)

/-- The one-sided rigidity of `SClassDimTest.OneSidedRigid` is abstract gauge rigidity at
`N = 3` (right-rigid case). -/
theorem gaugeRigid3_of_rightRigid {A : X → Matrix (Fin 2) (Fin 2) K}
    (hR : SClassDimTest.RightRigid A) : GaugeRigid (gaugeAction3 K) fun _ ↦ A := by
  intro x y g hg
  have := congrArg toBlocks hg
  simp only [gaugeAction3, act3, toBlocks_comp] at this
  exact SClassDimTest.eq_one_of_rightRigid (s := x ∘ unrk3) (t := y ∘ unrk3) hR this

/-- The left-rigid case. -/
theorem gaugeRigid3_of_leftRigid {A : X → Matrix (Fin 2) (Fin 2) K}
    (hL : SClassDimTest.LeftRigid A) : GaugeRigid (gaugeAction3 K) fun _ ↦ A := by
  intro x y g hg
  have := congrArg toBlocks hg
  simp only [gaugeAction3, act3, toBlocks_comp] at this
  exact SClassDimTest.eq_one_of_leftRigid (s := x ∘ unrk3) (t := y ∘ unrk3) hL this

end IntegrableSystems.Simplex.GaugeClass3.NGauge
