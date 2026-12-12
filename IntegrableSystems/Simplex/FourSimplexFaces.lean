module

public import IntegrableSystems.Simplex.FourSimplexKernel
public import IntegrableSystems.Cube.Basic
public import IntegrableSystems.Geometry.SingleSite

/-!
# Four-simplex maps as fields on the three-faces of a five-cube

The ten factors are the unordered pairs of five coordinate directions. Each pair
has four choices of fixed bits, giving the forty genuine three-faces of the
five-cube. A quadruple map relates four incoming to four outgoing three-faces
on each four-dimensional facet. The incoming ten faces have fixed bits `(0,1)`;
the outgoing ten have `(1,0)`. The two halves evolve through `(0,0)` and `(1,1)`.

This is a face-field initial-value problem. A local map evolves four field values
together; arbitrary single-field solvability and scalar vertex BHCC do not follow.
The independent fields here are not Maillet--Nijhoff's compatible vertex-spin
encodings of facets.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.FourSimplex.Faces

variable {X : Type*}

/-- The smaller coordinate in the source's lexicographically ordered ten pairs. -/
def first : Fin 10 → Fin 5 := ![0, 0, 0, 0, 1, 1, 1, 2, 2, 3]

/-- The larger coordinate, after deleting the smaller one. -/
def secondLocal : Fin 10 → Fin 4 := ![0, 1, 2, 3, 1, 2, 3, 2, 3, 3]

/-- The larger coordinate of a pair. -/
def second : Fin 10 → Fin 5 := ![1, 2, 3, 4, 2, 3, 4, 3, 4, 4]

theorem first_lt_second : ∀ e, first e < second e := by decide

/-- No coordinate pair is repeated or omitted by the source's ten-factor numbering. -/
def directionPair (e : Fin 10) : {p : Fin 5 × Fin 5 // p.1 < p.2} :=
  ⟨(first e, second e), first_lt_second e⟩

theorem directionPair_bijective : Function.Bijective directionPair := by decide

/-- Pair of fixed directions, followed by their two fixed bits. -/
abbrev Site := Fin 10 × Bool × Bool

/-- Fields on all forty three-faces of the five-cube. -/
abbrev Field (X : Type*) := Configuration Site X

/-- Actual insertion of the two fixed coordinates of a three-face. -/
def vertex (s : Site) (v : Cube.Vertex 3) : Cube.Vertex 5 :=
  Fin.insertNth (first s.1) s.2.1 (Fin.insertNth (secondLocal s.1) s.2.2 v)

theorem vertex_injective : ∀ s, Function.Injective (vertex s) := by decide

/-- The image is exactly the three-face cut out by its two fixed coordinates. -/
theorem mem_range_vertex_iff : ∀ s v,
    v ∈ Set.range (vertex s) ↔ v (first s.1) = s.2.1 ∧ v (second s.1) = s.2.2 := by
  decide

theorem card_sites : Fintype.card Site = 40 := by decide

/-- Every four-facet uses precisely the four pairs incident to its fixed direction. -/
theorem support_incident : ∀ s i,
    first (support s i) = s ∨ second (support s i) = s := by decide

theorem support_exhausts_incident : ∀ s e,
    (∃ i, support s i = e) ↔ first e = s ∨ second e = s := by decide

/-- Incoming three-facet of the four-facet with coordinate `s` fixed to `b`. -/
def inputSite (s : Fin 5) (b : Bool) (i : Fin 4) : Site :=
  let e := support s i
  if first e = s then (e, b, true) else (e, false, b)

/-- Outgoing three-facet, opposite the corresponding incoming one. -/
def outputSite (s : Fin 5) (b : Bool) (i : Fin 4) : Site :=
  let e := support s i
  if first e = s then (e, b, false) else (e, true, b)

/-- All eight local sites lie in the stated genuine four-facet. -/
theorem local_incidence : ∀ s b i v,
    vertex (inputSite s b i) v s = b ∧ vertex (outputSite s b i) v s = b := by decide

/-- The eight listed three-faces exhaust those incident to the four-facet. -/
theorem local_sites_iff : ∀ s b t,
    ((∃ i, inputSite s b i = t) ∨ (∃ i, outputSite s b i = t)) ↔
      (first t.1 = s ∧ t.2.1 = b) ∨ (second t.1 = s ∧ t.2.2 = b) := by decide

def inputs (f : Field X) (s : Fin 5) (b : Bool) : Quadruple X :=
  (f (inputSite s b 0), f (inputSite s b 1),
    f (inputSite s b 2), f (inputSite s b 3))

def outputs (f : Field X) (s : Fin 5) (b : Bool) : Quadruple X :=
  (f (outputSite s b 0), f (outputSite s b 1),
    f (outputSite s b 2), f (outputSite s b 3))

/-- The actual local quadruple graph on each of the ten four-facets. -/
def Relations (F : MapFamily X) (f : Field X) : Prop :=
  ∀ s b, outputs f s b = F s (inputs f s b)

/-- Exactly the ten prescribed mixed three-faces. -/
def Matches (x : State X) (f : Field X) : Prop := ∀ e, f (e, false, true) = x e

/-- The opposite mixed three-faces give the output boundary. -/
def finalBoundary (f : Field X) : State X := fun e ↦ f (e, true, false)

/-- The low half is traversed upwards in direction order, the high half downwards. -/
def order (b : Bool) (k : Fin 5) : Fin 5 := if b then ![4, 3, 2, 1, 0] k else k

theorem order_involutive (b : Bool) : Function.Involutive (order b) := by
  cases b <;> intro k <;> fin_cases k <;> rfl

/-- The ten exposed three-faces after `k` four-facet moves on the selected half. -/
def sliceSite (b : Bool) (k : Fin 6) (e : Fin 10) : Site :=
  (e, decide ((order b (second e)).val < k.val),
    !decide ((order b (first e)).val < k.val))

theorem sliceSite_zero : ∀ b e, sliceSite b 0 e = (e, false, true) := by decide

theorem sliceSite_last : ∀ b e, sliceSite b 5 e = (e, true, false) := by decide

theorem sliceSite_input : ∀ b k i,
    sliceSite b k.castSucc (support (order b k) i) = inputSite (order b k) b i := by
  decide

theorem sliceSite_output : ∀ b k i,
    sliceSite b k.succ (support (order b k) i) = outputSite (order b k) b i := by
  decide

theorem sliceSite_outside : ∀ b k e,
    (∀ i, e ≠ support (order b k) i) → sliceSite b k.succ e = sliceSite b k.castSucc e := by
  decide

/-- Both half-boundaries together encounter every three-face, including both interiors. -/
theorem slices_cover : ∀ s : Site, ∃ b k e, sliceSite b k e = s := by decide

def slice (f : Field X) (b : Bool) (k : Fin 6) : State X := fun e ↦ f (sliceSite b k e)

@[simp]
theorem slice_zero (f : Field X) (b : Bool) : slice f b 0 = fun e ↦ f (e, false, true) := by
  funext e
  simp [slice, sliceSite_zero]

@[simp]
theorem slice_last (f : Field X) (b : Bool) : slice f b 5 = finalBoundary f := by
  funext e
  simp [slice, sliceSite_last, finalBoundary]

/-- Local facet relations imply the supported evolution because every other exposed
three-face is literally the same geometric face before and after the move. -/
theorem local_relation_iff_step (F : MapFamily X) (f : Field X) (b : Bool) (k : Fin 5) :
    outputs f (order b k) b = F (order b k) (inputs f (order b k) b) ↔
      slice f b k.succ = familyStep F (order b k) (slice f b k.castSucc) := by
  rw [eq_familyStep_iff]
  have hi : readSupport (order b k) (slice f b k.castSucc) = inputs f (order b k) b := by
    simp [readSupport, readQuadruple, slice, sliceSite_input, inputs]
  have ho : readSupport (order b k) (slice f b k.succ) = outputs f (order b k) b := by
    simp [readSupport, readQuadruple, slice, sliceSite_output, outputs]
  rw [hi, ho]
  exact ⟨fun h ↦ ⟨h, fun e he ↦ congrArg f (sliceSite_outside b k e he)⟩, And.left⟩

/-- The actual five-step computation, retaining every intermediate boundary. -/
def trace (F : MapFamily X) (b : Bool) (x : State X) : Fin 6 → State X :=
  let t₁ := familyStep F (order b 0) x
  let t₂ := familyStep F (order b 1) t₁
  let t₃ := familyStep F (order b 2) t₂
  let t₄ := familyStep F (order b 3) t₃
  ![x, t₁, t₂, t₃, t₄, familyStep F (order b 4) t₄]

@[simp]
theorem trace_zero (F : MapFamily X) (b : Bool) (x : State X) : trace F b x 0 = x := rfl

theorem trace_succ (F : MapFamily X) (b : Bool) (x : State X) (k : Fin 5) :
    trace F b x k.succ = familyStep F (order b k) (trace F b x k.castSucc) := by
  fin_cases k <;> rfl

@[simp]
theorem trace_false_last (F : MapFamily X) (x : State X) :
    trace F false x 5 = familyLeftPath F x := rfl

@[simp]
theorem trace_true_last (F : MapFamily X) (x : State X) :
    trace F true x 5 = familyRightPath F x := rfl

/-- Initial data and all local relations determine every exposed half-boundary. -/
theorem slices_eq_trace (F : MapFamily X) (x : State X) (f : Field X)
    (hx : Matches x f) (hf : Relations F f) (b : Bool) (k : Fin 6) :
    slice f b k = trace F b x k := by
  induction k using Fin.induction with
  | zero => simpa [Matches] using funext hx
  | succ k ih =>
    rw [trace_succ, ← ih]
    exact (local_relation_iff_step F f b k).mp (hf (order b k) b)

/-- Conversely the geometric slice equations supply every one of the ten local relations. -/
theorem relations_of_slices (F : MapFamily X) (x : State X) (f : Field X)
    (h : ∀ b k, slice f b k = trace F b x k) : Relations F f := by
  intro s b
  have hs := (local_relation_iff_step F f b (order b s)).mpr (by
    rw [h, h, trace_succ])
  simpa only [order_involutive b s] using hs

/-- Any actual completed face field forces equality of the two computation paths. -/
theorem paths_eq_of_relations (F : MapFamily X) (x : State X) (f : Field X)
    (hx : Matches x f) (hf : Relations F f) : familyLeftPath F x = familyRightPath F x := by
  have h₀ := slices_eq_trace F x f hx hf false 5
  have h₁ := slices_eq_trace F x f hx hf true 5
  simp only [slice_last, trace_false_last, trace_true_last] at h₀ h₁
  exact h₀.symm.trans h₁

/-- No two different forty-face fields can satisfy the same initial data and local relations. -/
theorem field_unique (F : MapFamily X) (x : State X) (f g : Field X)
    (hxf : Matches x f) (hf : Relations F f) (hxg : Matches x g) (hg : Relations F g) :
    f = g := by
  funext s
  obtain ⟨b, k, e, rfl⟩ := slices_cover s
  exact congrFun ((slices_eq_trace F x f hxf hf b k).trans
    (slices_eq_trace F x g hxg hg b k).symm) e

/-- The low interior is first exposed just after its smaller direction is processed. -/
def lowCut (e : Fin 10) : Fin 6 := ⟨(first e).val + 1, by omega⟩

/-- The high interior is first exposed just after its larger direction is processed. -/
def highCut (e : Fin 10) : Fin 6 := ⟨5 - (second e).val, by
  have h := first_lt_second e
  omega⟩

/-- Assemble initial, low-interior, high-interior and final values on actual three-faces. -/
def assemble (x lo hi y : State X) : Field X
  | (e, false, false) => lo e
  | (e, false, true) => x e
  | (e, true, false) => y e
  | (e, true, true) => hi e

/-- Explicit values for all thirty initially unprescribed three-faces. -/
def candidate (F : MapFamily X) (x : State X) : Field X :=
  assemble x (fun e ↦ trace F false x (lowCut e) e)
    (fun e ↦ trace F true x (highCut e) e) (familyLeftPath F x)

theorem candidate_matches (F : MapFamily X) (x : State X) : Matches x (candidate F x) := by
  intro e
  rfl

/-- The constructed field has both actual computation traces whenever their final
boundaries agree. The proof checks incidence and unchanged coordinates, not map formulas. -/
theorem candidate_slices (F : MapFamily X) (x : State X)
    (h : familyLeftPath F x = familyRightPath F x) (b : Bool) (k : Fin 6) :
    slice (candidate F x) b k = trace F b x k := by
  cases b
  · fin_cases k <;> funext e <;> fin_cases e <;>
      simp [candidate, assemble, slice, sliceSite, order, first, second,
        lowCut, trace, familyLeftPath, familyStep, onQuadruple, support]
  · simp only [candidate]
    rw [h]
    fin_cases k <;> funext e <;> fin_cases e <;>
      simp [assemble, slice, sliceSite, order, first, second, highCut,
        trace, familyRightPath, familyStep, onQuadruple, support]

/-- Completion concerns ten prescribed face values and all ten genuine four-facet relations. -/
def Completion (F : MapFamily X) (x : State X) (f : Field X) : Prop :=
  Matches x f ∧ Relations F f

/-- A forty-face field exists exactly when the two induced output boundaries agree. -/
theorem completion_exists_iff (F : MapFamily X) (x : State X) :
    (∃ f, Completion F x f) ↔ familyLeftPath F x = familyRightPath F x := by
  constructor
  · rintro ⟨f, hx, hf⟩
    exact paths_eq_of_relations F x f hx hf
  · intro h
    exact ⟨candidate F x, candidate_matches F x,
      relations_of_slices F x _ (candidate_slices F x h)⟩

/-- The full face-field initial-value problem has exactly one solution iff the
functional four-simplex equation holds at its prescribed ten inputs. -/
theorem completion_unique_iff (F : MapFamily X) (x : State X) :
    (∃! f, Completion F x f) ↔ familyLeftPath F x = familyRightPath F x := by
  constructor
  · intro h
    exact (completion_exists_iff F x).mp h.exists
  · intro h
    obtain ⟨f, hf⟩ := (completion_exists_iff F x).mpr h
    exact ⟨f, hf, fun g hg ↦ field_unique F x g f hg.1 hg.2 hf.1 hf.2⟩

/-- Each actual local input must belong to its own map domain. -/
def Domains (D : Fin 5 → Quadruple X → Prop) (f : Field X) : Prop :=
  ∀ s b, D s (inputs f s b)

/-- The admissible face-field problem retains all ten local domain conditions. -/
def RegularCompletion (F : MapFamily X) (D : Fin 5 → Quadruple X → Prop)
    (x : State X) (f : Field X) : Prop := Completion F x f ∧ Domains D f

/-- Domain conditions along both actual geometric traversals. -/
def TraceRegular (F : MapFamily X) (D : Fin 5 → Quadruple X → Prop) (x : State X) : Prop :=
  ∀ b (k : Fin 5), D (order b k) (readSupport (order b k) (trace F b x k.castSucc))

theorem traceRegular_iff (F : MapFamily X) (D : Fin 5 → Quadruple X → Prop) (x : State X) :
    TraceRegular F D x ↔ FamilyPathsRegular F D x := by
  constructor
  · intro h
    exact ⟨h false 0, h false 1, h false 2, h false 3, h false 4,
      h true 0, h true 1, h true 2, h true 3, h true 4⟩
  · rintro ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ b k
    cases b <;> fin_cases k
    all_goals assumption

theorem inputs_eq_read_trace (F : MapFamily X) (x : State X) (f : Field X)
    (hx : Matches x f) (hf : Relations F f) (b : Bool) (k : Fin 5) :
    inputs f (order b k) b = readSupport (order b k) (trace F b x k.castSucc) := by
  rw [← slices_eq_trace F x f hx hf b k.castSucc]
  simp [readSupport, readQuadruple, slice, sliceSite_input, inputs]

/-- Local domain tests are precisely the existing path tests, for every actual completion. -/
theorem domains_iff_pathsRegular (F : MapFamily X) (D : Fin 5 → Quadruple X → Prop)
    (x : State X) (f : Field X) (hx : Matches x f) (hf : Relations F f) :
    Domains D f ↔ FamilyPathsRegular F D x := by
  rw [← traceRegular_iff]
  constructor
  · intro h b k
    rw [← inputs_eq_read_trace F x f hx hf b k]
    exact h (order b k) b
  · intro h s b
    have hh := h b (order b s)
    rw [← inputs_eq_read_trace F x f hx hf b (order b s)] at hh
    simpa only [order_involutive b s] using hh

/-- Exact domain-aware existence and uniqueness; no off-domain map evaluation is certified. -/
theorem regular_completion_unique_iff (F : MapFamily X)
    (D : Fin 5 → Quadruple X → Prop) (x : State X) :
    (∃! f, RegularCompletion F D x f) ↔
      FamilyPathsRegular F D x ∧ familyLeftPath F x = familyRightPath F x := by
  constructor
  · rintro ⟨f, ⟨hf, hd⟩, _⟩
    exact ⟨(domains_iff_pathsRegular F D x f hf.1 hf.2).mp hd,
      paths_eq_of_relations F x f hf.1 hf.2⟩
  · rintro ⟨hd, he⟩
    obtain ⟨f, hf, hu⟩ := (completion_unique_iff F x).mpr he
    exact ⟨f, ⟨hf, (domains_iff_pathsRegular F D x f hf.1 hf.2).mpr hd⟩,
      fun g hg ↦ hu g hg.1⟩

section Finite

variable [Fintype X] [DecidableEq X]

/-- Equality of the actual deterministic operator columns is equivalent to unique
completion of the compatible geometric three-face field at that input. -/
theorem kernel_column_eq_iff_unique_completion (F : MapFamily X) (x : State X) :
    (fun y ↦ leftKernelProduct F y x) = (fun y ↦ rightKernelProduct F y x) ↔
      ∃! f, Completion F x f := by
  rw [kernel_column_eq_iff, completion_unique_iff]

/-- On the exact local chart, the deterministic column identity certifies a regular
face completion, without extending the operator identity to other columns. -/
theorem regular_completion_iff_kernel_column (F : MapFamily X)
    (D : Fin 5 → Quadruple X → Prop) (x : State X) :
    (∃! f, RegularCompletion F D x f) ↔ FamilyPathsRegular F D x ∧
      (fun y ↦ leftKernelProduct F y x) = (fun y ↦ rightKernelProduct F y x) := by
  rw [regular_completion_unique_iff, kernel_column_eq_iff]

end Finite

/-- Eight local three-facet roles: four inputs and four outputs. -/
abbrev LocalSite := Fin 4 × Bool

def localRead (f : Configuration LocalSite X) (b : Bool) : Quadruple X :=
  (f (0, b), f (1, b), f (2, b), f (3, b))

def LocalGraph (R : Quadruple X → Quadruple X) (f : Configuration LocalSite X) : Prop :=
  localRead f true = R (localRead f false)

/-- Restriction of a geometric field to the eight roles of one actual four-facet. -/
def localField (f : Field X) (s : Fin 5) (b : Bool) : Configuration LocalSite X :=
  fun t ↦ if t.2 then f (outputSite s b t.1) else f (inputSite s b t.1)

theorem localGraph_localField (R : Quadruple X → Quadruple X) (f : Field X)
    (s : Fin 5) (b : Bool) : LocalGraph R (localField f s b) ↔
      outputs f s b = R (inputs f s b) := Iff.rfl

/-- Every quadruple graph over a nontrivial field alphabet has seven-site data with
no completion: an already prescribed output contradicts the fixed four inputs,
while a different output is missing. This applies even to reversible maps. -/
theorem localGraph_not_singleSite_solvable [Nontrivial X] (R : Quadruple X → Quadruple X) :
    ∃ a : Configuration (SingleSite.InputSite ((1, true) : LocalSite)) X,
      ∀ y, ¬ LocalGraph R (SingleSite.fill a y) := by
  classical
  obtain ⟨z, _, _⟩ := exists_pair_ne X
  obtain ⟨w, hw⟩ := exists_ne (R (z, z, z, z)).1
  let a : Configuration (SingleSite.InputSite ((1, true) : LocalSite)) X :=
    fun t ↦ if t.val = (0, true) then w else z
  refine ⟨a, ?_⟩
  intro y h
  have he := congrArg Prod.fst h
  apply hw
  simpa [LocalGraph, localRead, SingleSite.fill, a] using he

/-- Reflect exactly the odd-numbered global coordinates. -/
def flipBit (i : ℕ) (b : Bool) : Bool := if i % 2 = 1 then !b else b

def reflectVertex (v : Cube.Vertex 5) : Cube.Vertex 5 := fun i ↦ flipBit i.val (v i)

/-- The same global reflection on the labels of three-faces. -/
def reflectSite (t : Site) : Site :=
  (t.1, flipBit (first t.1).val t.2.1, flipBit (second t.1).val t.2.2)

theorem reflectSite_involutive : Function.Involutive reflectSite := by
  have h : ∀ t, reflectSite (reflectSite t) = t := by decide
  exact h

/-- A single global reflection converts incoming faces to the uniform local pattern
`false,true,false,true`, using actual cube insertions and the reflected outer bit. -/
theorem reflected_input_range (s : Fin 5) (b : Bool) (i : Fin 4) :
    Set.range (fun v ↦ reflectVertex (vertex (inputSite s b i) v)) =
      Set.range (fun v : Cube.Vertex 3 ↦
        Fin.insertNth s (flipBit s.val b) (Fin.insertNth i (decide (i.val % 2 = 1)) v)) := by
  have h : ∀ s b i v,
      (v ∈ Set.range (fun w ↦ reflectVertex (vertex (inputSite s b i) w))) ↔
      (v ∈ Set.range (fun w : Cube.Vertex 3 ↦
        Fin.insertNth s (flipBit s.val b) (Fin.insertNth i (decide (i.val % 2 = 1)) w))) := by
    decide
  ext v
  exact h s b i v

/-- The same reflection gives the complementary outgoing three-facets. -/
theorem reflected_output_range (s : Fin 5) (b : Bool) (i : Fin 4) :
    Set.range (fun v ↦ reflectVertex (vertex (outputSite s b i) v)) =
      Set.range (fun v : Cube.Vertex 3 ↦
        Fin.insertNth s (flipBit s.val b) (Fin.insertNth i (!decide (i.val % 2 = 1)) v)) := by
  have h : ∀ s b i v,
      (v ∈ Set.range (fun w ↦ reflectVertex (vertex (outputSite s b i) w))) ↔
      (v ∈ Set.range (fun w : Cube.Vertex 3 ↦
        Fin.insertNth s (flipBit s.val b) (Fin.insertNth i (!decide (i.val % 2 = 1)) w))) := by
    decide
  ext v
  exact h s b i v

end IntegrableSystems.Simplex.FourSimplex.Faces
