module

public import IntegrableSystems.Simplex.GaugeClass.SixFactor
public import IntegrableSystems.Simplex.TrackT.LaxOutputSeparation
public import IntegrableSystems.Simplex.TGL2Finite.DiagonalPreserving

/-!
# Tetrahedron endpoints differ by a gauge element

Consequences of the six-factor gauge description (`SixFactor.lean`) for the functional
tetrahedron equation.

* `endpoints_gauge`: for any shared family `A : X → M₂(K)` and any map `R` solving the original
  local equation on a domain containing the eight actual local inputs, the matrix labels of the
  two tetrahedron endpoints are related by exactly one element of `Gauge6 K`, as soon as the
  right endpoint has invertible blocks and the left endpoint lies in `Omega6`. No uniqueness of
  local solutions is used.
* `fullModel_endpoints_gauge` and `fullModel_classes`: in the full model `X = M₂(K)` (with any
  choice function `R` of local solutions), the two endpoints have the same `Gauge6` class: the
  map induced on gauge classes satisfies the tetrahedron equation (KKS, §2.1).
* `leftPath_eq_rightPath_iff`: with the original local iff, the two paths agree at a state iff
  the relating gauge element is trivial. `isTetrahedronMap_iff_gauge_trivial` is the global form.
* `injOn_iff_meets_orbits_once`: on a set of states in `Omega6`, injectivity of the canonical
  product is the statement that the family meets each `Gauge6` orbit at most once there; with
  `tetrahedron_of_meets_orbits_once` this is the refactorization principle in gauge form.
* `eq_one_of_act6_diag` and `tetrahedron_of_diagonal_invariant`: a gauge element that fixes all
  twelve diagonal entries of six blocks with nonzero diagonals is trivial. Hence any shared
  family with nonzero diagonal entries and invertible blocks whose local map preserves the
  diagonal pairs is a tetrahedron map. The triangular theorem
  `TGL2Finite.tetrahedron_of_diagonal_preserving` is recovered as
  `tetrahedron_of_diagonal_preserving_tri`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass

open Matrix GroupTetrahedronMaps RefactorizationPrinciple TrackT.LaxEmbeddingBridge
open TrackT.LaxOutputSeparation

variable {K X : Type*} [Field K]

/-! ### The gauge action is a group action -/

theorem act6_one (s : Blocks K) : act6 1 s = s := by
  funext k
  fin_cases k <;> simp [act6, dg_one_one]

private theorem sandwich (a b c d a' b' c' d' : K) (M : Matrix (Fin 2) (Fin 2) K) :
    dg a' b' * (dg a b * M * dg c d) * dg c' d' = dg (a' * a) (b' * b) * M * dg (c * c') (d * d') := by
  simp only [← dg_mul_dg, mul_assoc]

theorem act6_act6 (g h : Gauge6 K) (s : Blocks K) : act6 g (act6 h s) = act6 (g * h) s := by
  obtain ⟨p, q⟩ := g
  obtain ⟨p', q'⟩ := h
  funext k
  fin_cases k
  · show s 0 * dg (p' 0 : K) (p' 1 : K) * dg (p 0 : K) (p 1 : K) =
      s 0 * dg ((p 0 * p' 0 : Kˣ) : K) ((p 1 * p' 1 : Kˣ) : K)
    rw [mul_assoc, dg_mul_dg]
    simp [mul_comm]
  · show dg (((p 0)⁻¹ : Kˣ) : K) 1 * (dg (((p' 0)⁻¹ : Kˣ) : K) 1 * s 1 *
        dg (q' 0 : K) (p' 2 : K)) * dg (q 0 : K) (p 2 : K) =
      dg (((p 0 * p' 0)⁻¹ : Kˣ) : K) 1 * s 1 * dg ((q 0 * q' 0 : Kˣ) : K) ((p 2 * p' 2 : Kˣ) : K)
    rw [sandwich]
    simp [mul_comm]
  · show dg (((p 1)⁻¹ : Kˣ) : K) (((p 2)⁻¹ : Kˣ) : K) * (dg (((p' 1)⁻¹ : Kˣ) : K)
        (((p' 2)⁻¹ : Kˣ) : K) * s 2 * dg (q' 1 : K) (q' 2 : K)) * dg (q 1 : K) (q 2 : K) =
      dg (((p 1 * p' 1)⁻¹ : Kˣ) : K) (((p 2 * p' 2)⁻¹ : Kˣ) : K) * s 2 *
        dg ((q 1 * q' 1 : Kˣ) : K) ((q 2 * q' 2 : Kˣ) : K)
    rw [sandwich]
    simp [mul_comm]
  · show dg (((q 0)⁻¹ : Kˣ) : K) 1 * (dg (((q' 0)⁻¹ : Kˣ) : K) 1 * s 3 *
        dg 1 (p' 3 : K)) * dg 1 (p 3 : K) =
      dg (((q 0 * q' 0)⁻¹ : Kˣ) : K) 1 * s 3 * dg 1 ((p 3 * p' 3 : Kˣ) : K)
    rw [sandwich]
    simp [mul_comm]
  · show dg (((q 1)⁻¹ : Kˣ) : K) (((p 3)⁻¹ : Kˣ) : K) * (dg (((q' 1)⁻¹ : Kˣ) : K)
        (((p' 3)⁻¹ : Kˣ) : K) * s 4 * dg 1 (q' 3 : K)) * dg 1 (q 3 : K) =
      dg (((q 1 * q' 1)⁻¹ : Kˣ) : K) (((p 3 * p' 3)⁻¹ : Kˣ) : K) * s 4 *
        dg 1 ((q 3 * q' 3 : Kˣ) : K)
    rw [sandwich]
    simp [mul_comm]
  · show dg (((q 2)⁻¹ : Kˣ) : K) (((q 3)⁻¹ : Kˣ) : K) * (dg (((q' 2)⁻¹ : Kˣ) : K)
        (((q' 3)⁻¹ : Kˣ) : K) * s 5) =
      dg (((q 2 * q' 2)⁻¹ : Kˣ) : K) (((q 3 * q' 3)⁻¹ : Kˣ) : K) * s 5
    rw [← mul_assoc, dg_mul_dg]
    simp [mul_comm]

/-- Same `Gauge6` orbit. -/
def GaugeEquiv (s t : Blocks K) : Prop := ∃ g : Gauge6 K, t = act6 g s

theorem gaugeEquiv_equivalence : Equivalence (GaugeEquiv (K := K)) where
  refl s := ⟨1, (act6_one s).symm⟩
  symm := fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [hg, act6_act6, inv_mul_cancel, act6_one]⟩
  trans := fun ⟨g, hg⟩ ⟨h, hh⟩ ↦ ⟨h * g, by rw [hh, hg, act6_act6]⟩

/-- The setoid of `Gauge6` orbits on six-tuples of blocks. -/
def gaugeSetoid (K : Type*) [Field K] : Setoid (Blocks K) :=
  ⟨GaugeEquiv, gaugeEquiv_equivalence⟩

/-- Gauge classes of six-tuples of blocks. -/
abbrev GaugeClass6 (K : Type*) [Field K] := Quotient (gaugeSetoid K)

/-! ### The endpoint gauge relation -/

/-- The six matrix labels of a state. -/
def labels (A : X → Matrix (Fin 2) (Fin 2) K) (t : State X) : Blocks K := fun i ↦ A (t i)

/-- For any shared family and any local solution map on a domain containing the eight actual
inputs, the two tetrahedron endpoints have equal six-factor products, so on `Omega6` their
labels differ by exactly one gauge element. -/
theorem endpoints_gauge (A : X → Matrix (Fin 2) (Fin 2) K) (R : Triple X → Triple X)
    (D : Triple X → Prop) (h : ∀ q, D q → LocalEquation A q (R q)) (s : State X)
    (hs : PathsDomain R D s) (hΩ : Omega6 (labels A (leftPath R s)))
    (hdet : ∀ i, (A (rightPath R s i)).det ≠ 0) :
    ∃! g : Gauge6 K, labels A (rightPath R s) = act6 g (labels A (leftPath R s)) := by
  have hp := canonicalProduct_paths_of_local A R D h s hs
  rw [canonicalProduct_factor, canonicalProduct_factor] at hp
  exact existsUnique_act6_of_prod6_eq hΩ hdet hp.symm

/-- The full model: blocks are arbitrary `2 × 2` matrices and `R` is any choice of local
solutions on a domain. The two endpoints lie in one `Gauge6` orbit. -/
theorem fullModel_endpoints_gauge (R : Triple (Matrix (Fin 2) (Fin 2) K) →
      Triple (Matrix (Fin 2) (Fin 2) K))
    (D : Triple (Matrix (Fin 2) (Fin 2) K) → Prop) (h : ∀ q, D q → LocalEquation id q (R q))
    (s : State (Matrix (Fin 2) (Fin 2) K)) (hs : PathsDomain R D s)
    (hΩ : Omega6 (leftPath R s)) (hdet : ∀ i, (rightPath R s i).det ≠ 0) :
    ∃! g : Gauge6 K, rightPath R s = act6 g (leftPath R s) :=
  endpoints_gauge id R D h s hs hΩ hdet

/-- The tetrahedron equation on gauge classes in the full model. -/
theorem fullModel_classes (R : Triple (Matrix (Fin 2) (Fin 2) K) →
      Triple (Matrix (Fin 2) (Fin 2) K))
    (D : Triple (Matrix (Fin 2) (Fin 2) K) → Prop) (h : ∀ q, D q → LocalEquation id q (R q))
    (s : State (Matrix (Fin 2) (Fin 2) K)) (hs : PathsDomain R D s)
    (hΩ : Omega6 (leftPath R s)) (hdet : ∀ i, (rightPath R s i).det ≠ 0) :
    (Quotient.mk (gaugeSetoid K) (leftPath R s) : GaugeClass6 K) =
      Quotient.mk (gaugeSetoid K) (rightPath R s) := by
  obtain ⟨g, hg, -⟩ := fullModel_endpoints_gauge R D h s hs hΩ hdet
  exact Quotient.sound ⟨g, hg⟩

/-! ### The criterion -/

/-- With the original local iff and invertible blocks, the two paths agree at a state iff the
gauge element relating their labels is trivial. -/
theorem leftPath_eq_rightPath_iff (A : X → Matrix (Fin 2) (Fin 2) K) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation A q q' ↔ q' = R q) (hdet : ∀ x, (A x).det ≠ 0)
    (s : State X) (g : Gauge6 K)
    (hg : labels A (rightPath R s) = act6 g (labels A (leftPath R s))) :
    leftPath R s = rightPath R s ↔ g = 1 := by
  constructor
  · intro he
    rw [← he] at hg
    exact act6_injective (fun i ↦ hdet _) ((act6_one _).trans hg).symm
  · rintro rfl
    rw [act6_one] at hg
    funext i
    exact eq_of_output_of_matrix_eq A R h _ _ (outputLabel_leftPath R s i)
      (congrFun hg i).symm

/-- Global form of the criterion: if every left endpoint lies in `Omega6`, then `R` is a
tetrahedron map iff every endpoint gauge element is trivial. -/
theorem isTetrahedronMap_iff_gauge_trivial (A : X → Matrix (Fin 2) (Fin 2) K)
    (R : Triple X → Triple X) (h : ∀ q q', LocalEquation A q q' ↔ q' = R q)
    (hdet : ∀ x, (A x).det ≠ 0) (hΩ : ∀ s, Omega6 (labels A (leftPath R s))) :
    IsTetrahedronMap R ↔ ∀ s (g : Gauge6 K),
      labels A (rightPath R s) = act6 g (labels A (leftPath R s)) → g = 1 := by
  constructor
  · intro hT s g hg
    exact (leftPath_eq_rightPath_iff A R h hdet s g hg).mp (hT s)
  · intro hg s
    obtain ⟨g, hgs, -⟩ := endpoints_gauge A R (fun _ ↦ True) (fun q _ ↦ (h q (R q)).mpr rfl) s
      (fun _ ↦ ⟨trivial, trivial⟩) (hΩ s) (fun _ ↦ hdet _)
    exact (leftPath_eq_rightPath_iff A R h hdet s g hgs).mpr (hg s g hgs)

/-- On a set of states whose labels lie in `Omega6`, injectivity of the canonical product says
exactly that the family meets each gauge orbit at most once there. -/
theorem injOn_iff_meets_orbits_once (A : X → Matrix (Fin 2) (Fin 2) K)
    (hdet : ∀ x, (A x).det ≠ 0) (U : Set (State X)) (hU : ∀ t ∈ U, Omega6 (labels A t)) :
    Set.InjOn (canonicalProduct (factor A)) U ↔
      ∀ t ∈ U, ∀ t' ∈ U, ∀ g : Gauge6 K, labels A t' = act6 g (labels A t) → t' = t := by
  constructor
  · intro hinj t ht t' ht' g hg
    apply hinj ht' ht
    rw [canonicalProduct_factor, canonicalProduct_factor]
    change prod6 (labels A t') = prod6 (labels A t)
    rw [hg, prod6_act6]
  · intro honce t ht t' ht' hp
    rw [canonicalProduct_factor, canonicalProduct_factor] at hp
    obtain ⟨g, hg⟩ := exists_act6_of_prod6_eq (s := labels A t') (s' := labels A t)
      (hU t' ht') (fun _ ↦ hdet _) hp
    exact honce t' ht' t ht g hg

/-- The refactorization principle in gauge form: if both endpoints of every state lie in a set
of `Omega6` states on which the family meets each gauge orbit at most once, `R` is a tetrahedron
map. Only local existence is used. -/
theorem tetrahedron_of_meets_orbits_once (A : X → Matrix (Fin 2) (Fin 2) K)
    (R : Triple X → Triple X) (h : ∀ q, LocalEquation A q (R q))
    (hdet : ∀ x, (A x).det ≠ 0) (U : Set (State X)) (hU : ∀ t ∈ U, Omega6 (labels A t))
    (honce : ∀ t ∈ U, ∀ t' ∈ U, ∀ g : Gauge6 K, labels A t' = act6 g (labels A t) → t' = t)
    (hl : ∀ s, leftPath R s ∈ U) (hr : ∀ s, rightPath R s ∈ U) : IsTetrahedronMap R := by
  intro s
  exact tetrahedron_of_local_of_injOn A R (fun _ ↦ True) (fun q _ ↦ h q)
    U ((injOn_iff_meets_orbits_once A hdet U hU).mpr honce) s (fun _ ↦ ⟨trivial, trivial⟩)
    (hl s) (hr s)

/-! ### Diagonal rigidity -/

/-- A gauge element that preserves the twelve diagonal entries of six blocks with nonzero
diagonal entries is trivial. -/
theorem eq_one_of_act6_diag {s : Blocks K} (hs0 : ∀ i, s i 0 0 ≠ 0) (hs1 : ∀ i, s i 1 1 ≠ 0)
    {g : Gauge6 K} (h0 : ∀ i, act6 g s i 0 0 = s i 0 0) (h1 : ∀ i, act6 g s i 1 1 = s i 1 1) :
    g = 1 := by
  obtain ⟨p, q⟩ := g
  have k : ∀ {a x : K}, x ≠ 0 → x * a = x → a = 1 := fun hx he ↦ by
    have := mul_left_cancel₀ hx (he.trans (mul_one _).symm); exact this
  have a00 : s 0 0 0 * (p 0 : K) = s 0 0 0 := by simpa [act6] using h0 0
  have a01 : s 0 1 1 * (p 1 : K) = s 0 1 1 := by simpa [act6] using h1 0
  have ep0 : (p 0 : K) = 1 := k (hs0 0) a00
  have ep1 : (p 1 : K) = 1 := k (hs1 0) a01
  have a10 : s 1 0 0 * (q 0 : K) = s 1 0 0 := by simpa [act6, ep0] using h0 1
  have a11 : s 1 1 1 * (p 2 : K) = s 1 1 1 := by simpa [act6] using h1 1
  have eq0 : (q 0 : K) = 1 := k (hs0 1) a10
  have ep2 : (p 2 : K) = 1 := k (hs1 1) a11
  have a20 : s 2 0 0 * (q 1 : K) = s 2 0 0 := by simpa [act6, ep1] using h0 2
  have a21 : s 2 1 1 * (q 2 : K) = s 2 1 1 := by simpa [act6, ep2] using h1 2
  have eq1 : (q 1 : K) = 1 := k (hs0 2) a20
  have eq2 : (q 2 : K) = 1 := k (hs1 2) a21
  have a31 : s 3 1 1 * (p 3 : K) = s 3 1 1 := by simpa [act6] using h1 3
  have ep3 : (p 3 : K) = 1 := k (hs1 3) a31
  have a41 : s 4 1 1 * (q 3 : K) = s 4 1 1 := by simpa [act6, ep3] using h1 4
  have eq3 : (q 3 : K) = 1 := k (hs1 4) a41
  have hp : p = 1 := by
    funext r; fin_cases r <;> exact Units.ext (by assumption)
  have hq : q = 1 := by
    funext r; fin_cases r <;> exact Units.ext (by assumption)
  rw [hp, hq]
  rfl

/-- A shared family with invertible blocks and nonzero diagonal entries, whose local map
satisfies the original local iff and preserves the diagonal pair `(A₀₀, A₁₁)` of each of the
three blocks, is a tetrahedron map. The blocks are arbitrary `2 × 2` matrices. -/
theorem tetrahedron_of_diagonal_invariant (A : X → Matrix (Fin 2) (Fin 2) K)
    (hdet : ∀ x, (A x).det ≠ 0) (ha : ∀ x, A x 0 0 ≠ 0) (hd : ∀ x, A x 1 1 ≠ 0)
    (R : Triple X → Triple X) (h : ∀ q q', LocalEquation A q q' ↔ q' = R q)
    (hdiag : ∀ q, (A (R q).1 0 0, A (R q).1 1 1) = (A q.1 0 0, A q.1 1 1) ∧
      (A (R q).2.1 0 0, A (R q).2.1 1 1) = (A q.2.1 0 0, A q.2.1 1 1) ∧
      (A (R q).2.2 0 0, A (R q).2.2 1 1) = (A q.2.2 0 0, A q.2.2 1 1)) :
    IsTetrahedronMap R := by
  intro s
  have hΩ : Omega6 (labels A (leftPath R s)) :=
    ⟨fun _ ↦ hdet _, ha _, hd _, ha _, hd _, ha _, hd _⟩
  obtain ⟨g, hg, -⟩ := endpoints_gauge A R (fun _ ↦ True) (fun q _ ↦ (h q (R q)).mpr rfl) s
    (fun _ ↦ ⟨trivial, trivial⟩) hΩ (fun _ ↦ hdet _)
  have hlr (i : Fin 6) : (A (leftPath R s i) 0 0, A (leftPath R s i) 1 1) =
      (A (rightPath R s i) 0 0, A (rightPath R s i) 1 1) :=
    (TGL2Finite.leftPath_invariant (fun x ↦ (A x 0 0, A x 1 1)) R hdiag s i).trans
      (TGL2Finite.rightPath_invariant (fun x ↦ (A x 0 0, A x 1 1)) R hdiag s i).symm
  refine (leftPath_eq_rightPath_iff A R h hdet s g hg).mpr
    (eq_one_of_act6_diag (s := labels A (leftPath R s)) (fun _ ↦ ha _) (fun _ ↦ hd _) ?_ ?_)
  · intro i
    rw [← hg]
    exact (congrArg Prod.fst (hlr i)).symm
  · intro i
    rw [← hg]
    exact (congrArg Prod.snd (hlr i)).symm

/-- The triangular diagonal-preserving theorem of `TGL2Finite.DiagonalPreserving`, recovered
from the gauge description. -/
theorem tetrahedron_of_diagonal_preserving_tri (a b d : X → K) (ha : ∀ x, a x ≠ 0)
    (hd : ∀ x, d x ≠ 0) (R : Triple X → Triple X)
    (h : ∀ q q', LocalEquation (fun x ↦ TGL2Finite.tri (a x) (b x) (d x)) q q' ↔ q' = R q)
    (hdiag : ∀ q, (a (R q).1, d (R q).1) = (a q.1, d q.1) ∧
      (a (R q).2.1, d (R q).2.1) = (a q.2.1, d q.2.1) ∧
      (a (R q).2.2, d (R q).2.2) = (a q.2.2, d q.2.2)) : IsTetrahedronMap R :=
  tetrahedron_of_diagonal_invariant _ (fun x ↦ by
      simp [TGL2Finite.tri, Matrix.det_fin_two, ha x, hd x])
    (fun x ↦ by simpa [TGL2Finite.tri] using ha x) (fun x ↦ by simpa [TGL2Finite.tri] using hd x)
    R h (by simpa [TGL2Finite.tri] using hdiag)

end IntegrableSystems.Simplex.GaugeClass
