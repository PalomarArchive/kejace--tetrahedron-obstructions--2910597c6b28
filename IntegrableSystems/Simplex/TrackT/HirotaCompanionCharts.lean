module

public import IntegrableSystems.Simplex.TrackT.EntwiningCompanions
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Hirota maps on explicit nonzero charts

The six formulas transcribe Kassotakis, arXiv:2410.06888, §4, equation `hirotaq`
and its following displays, preserving the order of multiplication over a division ring.
The results below specialize to a commutative field. The chart predicates concern triples;
they are not a common one-coordinate carrier for the total companion construction.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.HirotaCompanionCharts

open RefactorizationPrinciple

section Formulas

variable {K : Type*} [DivisionRing K]

/-- The original map, with the source's left division. -/
def original (q : Triple K) : Triple K :=
  ((q.1 + q.2.2)⁻¹ * q.1 * q.2.1, q.1 + q.2.2,
    (q.1 + q.2.2)⁻¹ * q.2.2 * q.2.1)

/-- The source inverse of the original map. -/
def originalInverse (q : Triple K) : Triple K :=
  (q.2.1 * q.1 * (q.1 + q.2.2)⁻¹, q.1 + q.2.2,
    q.2.1 * q.2.2 * (q.1 + q.2.2)⁻¹)

/-- The source first companion. -/
def first (q : Triple K) : Triple K :=
  (q.2.2 * q.1 * (q.2.1 - q.1)⁻¹,
    q.2.2 * q.2.1 * (q.2.1 - q.1)⁻¹, q.2.1 - q.1)

/-- The source inverse of the first companion. -/
def firstInverse (q : Triple K) : Triple K :=
  ((q.2.1 - q.1)⁻¹ * q.1 * q.2.2,
    (q.2.1 - q.1)⁻¹ * q.2.1 * q.2.2, q.2.1 - q.1)

/-- The source third companion. -/
def third (q : Triple K) : Triple K :=
  (q.2.1 - q.2.2, q.1 * q.2.1 * (q.2.1 - q.2.2)⁻¹,
    q.1 * q.2.2 * (q.2.1 - q.2.2)⁻¹)

/-- The source inverse of the third companion. -/
def thirdInverse (q : Triple K) : Triple K :=
  (q.2.1 - q.2.2, (q.2.1 - q.2.2)⁻¹ * q.2.1 * q.1,
    (q.2.1 - q.2.2)⁻¹ * q.2.2 * q.1)

/-- An explicit nonzero chart for the original map and its inverse. -/
def OriginalChart (q : Triple K) : Prop :=
  q.1 ≠ 0 ∧ q.2.1 ≠ 0 ∧ q.2.2 ≠ 0 ∧ q.1 + q.2.2 ≠ 0

/-- An explicit nonzero chart for the first companion and its inverse. -/
def FirstChart (q : Triple K) : Prop :=
  q.1 ≠ 0 ∧ q.2.1 ≠ 0 ∧ q.2.2 ≠ 0 ∧ q.2.1 - q.1 ≠ 0

/-- An explicit nonzero chart for the third companion and its inverse. -/
def ThirdChart (q : Triple K) : Prop :=
  q.1 ≠ 0 ∧ q.2.1 ≠ 0 ∧ q.2.2 ≠ 0 ∧ q.2.1 - q.2.2 ≠ 0

/-- The original map's graph, including its domain condition. -/
def OriginalGraph (q o : Triple K) : Prop := OriginalChart q ∧ original q = o

/-- The first companion's graph, including its domain condition. -/
def FirstGraph (q o : Triple K) : Prop := FirstChart q ∧ first q = o

/-- The third companion's graph, including its domain condition. -/
def ThirdGraph (q o : Triple K) : Prop := ThirdChart q ∧ third q = o

end Formulas

section Field

variable {K : Type*} [Field K]

/-- In a commutative field the two literal original formulas coincide. -/
theorem originalInverse_eq (q : Triple K) : originalInverse q = original q := by
  simp [originalInverse, original, mul_comm, mul_left_comm, mul_assoc]

/-- In a commutative field the two literal first-companion formulas coincide. -/
theorem firstInverse_eq (q : Triple K) : firstInverse q = first q := by
  simp [firstInverse, first, mul_comm, mul_left_comm, mul_assoc]

/-- In a commutative field the two literal third-companion formulas coincide. -/
theorem thirdInverse_eq (q : Triple K) : thirdInverse q = third q := by
  simp [thirdInverse, third, mul_comm, mul_assoc]

/-- The reverse original denominator is the middle input. -/
theorem original_sum (q : Triple K) (h : q.1 + q.2.2 ≠ 0) :
    (original q).1 + (original q).2.2 = q.2.1 := by
  dsimp [original]
  field_simp

/-- The reverse first-companion denominator is the third input. -/
theorem first_difference (q : Triple K) (h : q.2.1 - q.1 ≠ 0) :
    (first q).2.1 - (first q).1 = q.2.2 := by
  dsimp [first]
  field_simp

/-- The reverse third-companion denominator is the first input. -/
theorem third_difference (q : Triple K) (h : q.2.1 - q.2.2 ≠ 0) :
    (third q).2.1 - (third q).2.2 = q.1 := by
  dsimp [third]
  field_simp

/-- The inverse formula has the same reverse original denominator over a field. -/
theorem originalInverse_sum (q : Triple K) (h : q.1 + q.2.2 ≠ 0) :
    (originalInverse q).1 + (originalInverse q).2.2 = q.2.1 := by
  rw [originalInverse_eq]
  exact original_sum q h

/-- The inverse first formula has the same reverse denominator over a field. -/
theorem firstInverse_difference (q : Triple K) (h : q.2.1 - q.1 ≠ 0) :
    (firstInverse q).2.1 - (firstInverse q).1 = q.2.2 := by
  rw [firstInverse_eq]
  exact first_difference q h

/-- The inverse third formula has the same reverse denominator over a field. -/
theorem thirdInverse_difference (q : Triple K) (h : q.2.1 - q.2.2 ≠ 0) :
    (thirdInverse q).2.1 - (thirdInverse q).2.2 = q.1 := by
  rw [thirdInverse_eq]
  exact third_difference q h

/-- The original map preserves the stated triple chart. -/
theorem original_preserves (q : Triple K) (h : OriginalChart q) :
    OriginalChart (original q) := by
  rcases h with ⟨hx, hy, hz, hs⟩
  exact ⟨mul_ne_zero (mul_ne_zero (inv_ne_zero hs) hx) hy, hs,
    mul_ne_zero (mul_ne_zero (inv_ne_zero hs) hz) hy, by rw [original_sum q hs]; exact hy⟩

/-- The first companion preserves the stated triple chart. -/
theorem first_preserves (q : Triple K) (h : FirstChart q) : FirstChart (first q) := by
  rcases h with ⟨hx, hy, hz, hs⟩
  exact ⟨mul_ne_zero (mul_ne_zero hz hx) (inv_ne_zero hs),
    mul_ne_zero (mul_ne_zero hz hy) (inv_ne_zero hs), hs,
    by rw [first_difference q hs]; exact hz⟩

/-- The third companion preserves the stated triple chart. -/
theorem third_preserves (q : Triple K) (h : ThirdChart q) : ThirdChart (third q) := by
  rcases h with ⟨hx, hy, hz, hs⟩
  exact ⟨hs, mul_ne_zero (mul_ne_zero hx hy) (inv_ne_zero hs),
    mul_ne_zero (mul_ne_zero hx hz) (inv_ne_zero hs),
    by rw [third_difference q hs]; exact hx⟩

/-- The displayed original inverse preserves the same chart. -/
theorem originalInverse_preserves (q : Triple K) (h : OriginalChart q) :
    OriginalChart (originalInverse q) := by
  rw [originalInverse_eq]
  exact original_preserves q h

/-- The displayed first-companion inverse preserves the same chart. -/
theorem firstInverse_preserves (q : Triple K) (h : FirstChart q) :
    FirstChart (firstInverse q) := by
  rw [firstInverse_eq]
  exact first_preserves q h

/-- The displayed third-companion inverse preserves the same chart. -/
theorem thirdInverse_preserves (q : Triple K) (h : ThirdChart q) :
    ThirdChart (thirdInverse q) := by
  rw [thirdInverse_eq]
  exact third_preserves q h

private theorem original_twice (q : Triple K) (h : OriginalChart q) :
    original (original q) = q := by
  rcases h with ⟨hx, hy, hz, hs⟩
  have hm := original_sum q hs
  dsimp [original] at hm
  ext <;> simp only [original] <;> rw [hm] <;> field_simp

private theorem first_twice (q : Triple K) (h : FirstChart q) :
    first (first q) = q := by
  rcases h with ⟨hx, hy, hz, hs⟩
  have hm := first_difference q hs
  dsimp [first] at hm
  ext <;> simp only [first] <;> rw [hm] <;> field_simp

private theorem third_twice (q : Triple K) (h : ThirdChart q) :
    third (third q) = q := by
  rcases h with ⟨hx, hy, hz, hs⟩
  have hm := third_difference q hs
  dsimp [third] at hm
  ext <;> simp only [third] <;> rw [hm] <;> field_simp

/-- The original inverse undoes the original map on its chart. -/
theorem original_inverse_left (q : Triple K) (h : OriginalChart q) :
    originalInverse (original q) = q := by
  rw [originalInverse_eq]
  exact original_twice q h

/-- The original map undoes its displayed inverse on the same chart. -/
theorem original_inverse_right (q : Triple K) (h : OriginalChart q) :
    original (originalInverse q) = q := by
  rw [originalInverse_eq]
  exact original_twice q h

/-- The first-companion inverse undoes the first companion on its chart. -/
theorem first_inverse_left (q : Triple K) (h : FirstChart q) :
    firstInverse (first q) = q := by
  rw [firstInverse_eq]
  exact first_twice q h

/-- The first companion undoes its displayed inverse on the same chart. -/
theorem first_inverse_right (q : Triple K) (h : FirstChart q) :
    first (firstInverse q) = q := by
  rw [firstInverse_eq]
  exact first_twice q h

/-- The third-companion inverse undoes the third companion on its chart. -/
theorem third_inverse_left (q : Triple K) (h : ThirdChart q) :
    thirdInverse (third q) = q := by
  rw [thirdInverse_eq]
  exact third_twice q h

/-- The third companion undoes its displayed inverse on the same chart. -/
theorem third_inverse_right (q : Triple K) (h : ThirdChart q) :
    third (thirdInverse q) = q := by
  rw [thirdInverse_eq]
  exact third_twice q h

/-- The inverse graph equivalence retains the domain condition on both sides. -/
theorem original_graph_inverse (q o : Triple K) :
    OriginalGraph q o ↔ OriginalChart o ∧ originalInverse o = q := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨original_preserves q h, original_inverse_left q h⟩
  · rintro ⟨h, rfl⟩
    exact ⟨originalInverse_preserves o h, original_inverse_right o h⟩

/-- The first inverse graph equivalence retains both domain conditions. -/
theorem first_graph_inverse (q o : Triple K) :
    FirstGraph q o ↔ FirstChart o ∧ firstInverse o = q := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨first_preserves q h, first_inverse_left q h⟩
  · rintro ⟨h, rfl⟩
    exact ⟨firstInverse_preserves o h, first_inverse_right o h⟩

/-- The third inverse graph equivalence retains both domain conditions. -/
theorem third_graph_inverse (q o : Triple K) :
    ThirdGraph q o ↔ ThirdChart o ∧ thirdInverse o = q := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨third_preserves q h, third_inverse_left q h⟩
  · rintro ⟨h, rfl⟩
    exact ⟨thirdInverse_preserves o h, third_inverse_right o h⟩

private theorem first_exchange (q : Triple K) (h : OriginalChart q) :
    FirstGraph ((original q).1, q.2.1, q.2.2)
      (q.1, (original q).2.1, (original q).2.2) := by
  have ho := original_preserves q h
  have hg : q.2.1 - (original q).1 = (original q).2.2 := by
    rw [← original_sum q h.2.2.2]
    ring
  refine ⟨⟨ho.1, h.2.1, h.2.2.1, ?_⟩, ?_⟩
  · exact hg ▸ ho.2.2.1
  · ext <;> simp only [first] <;> rw [hg]
    · dsimp [original]
      rcases h with ⟨hx, hy, hz, hs⟩
      field_simp
    · dsimp [original]
      rcases h with ⟨hx, hy, hz, hs⟩
      field_simp

private theorem original_from_first (q : Triple K) (h : FirstChart q) :
    OriginalGraph ((first q).1, q.2.1, q.2.2)
      (q.1, (first q).2.1, (first q).2.2) := by
  have ho := first_preserves q h
  have hg : (first q).1 + q.2.2 = (first q).2.1 := by
    rw [← first_difference q h.2.2.2]
    ring
  refine ⟨⟨ho.1, h.2.1, h.2.2.1, ?_⟩, ?_⟩
  · exact hg ▸ ho.2.1
  · ext <;> simp only [original] <;> rw [hg]
    · dsimp [first]
      rcases h with ⟨hx, hy, hz, hs⟩
      field_simp
    · dsimp [first]
      rcases h with ⟨hx, hy, hz, hs⟩
      field_simp

private theorem third_exchange (q : Triple K) (h : OriginalChart q) :
    ThirdGraph (q.1, q.2.1, (original q).2.2)
      ((original q).1, (original q).2.1, q.2.2) := by
  have ho := original_preserves q h
  have hg : q.2.1 - (original q).2.2 = (original q).1 := by
    rw [← original_sum q h.2.2.2]
    ring
  refine ⟨⟨h.1, h.2.1, ho.2.2.1, ?_⟩, ?_⟩
  · exact hg ▸ ho.1
  · ext <;> simp only [third] <;> rw [hg]
    · dsimp [original]
      rcases h with ⟨hx, hy, hz, hs⟩
      field_simp
    · dsimp [original]
      rcases h with ⟨hx, hy, hz, hs⟩
      field_simp

private theorem original_from_third (q : Triple K) (h : ThirdChart q) :
    OriginalGraph (q.1, q.2.1, (third q).2.2)
      ((third q).1, (third q).2.1, q.2.2) := by
  have ho := third_preserves q h
  have hg : q.1 + (third q).2.2 = (third q).2.1 := by
    rw [← third_difference q h.2.2.2]
    ring
  refine ⟨⟨h.1, h.2.1, ho.2.2.1, ?_⟩, ?_⟩
  · exact hg ▸ ho.2.1
  · ext <;> simp only [original] <;> rw [hg]
    · dsimp [third]
      rcases h with ⟨hx, hy, hz, hs⟩
      field_simp
    · dsimp [third]
      rcases h with ⟨hx, hy, hz, hs⟩
      field_simp

/-- Exchanging the first input/output coordinate gives exactly the partial first graph. -/
theorem first_graph_iff (x y z u v w : K) :
    OriginalGraph (x, y, z) (u, v, w) ↔ FirstGraph (u, y, z) (x, v, w) := by
  constructor
  · rintro ⟨h, he⟩
    have hr := first_exchange (x, y, z) h
    rw [he] at hr
    exact hr
  · rintro ⟨h, he⟩
    have hr := original_from_first (u, y, z) h
    rw [he] at hr
    exact hr

/-- Exchanging the third input/output coordinate gives exactly the partial third graph. -/
theorem third_graph_iff (x y z u v w : K) :
    OriginalGraph (x, y, z) (u, v, w) ↔ ThirdGraph (x, y, w) (u, v, z) := by
  constructor
  · rintro ⟨h, he⟩
    have hr := third_exchange (x, y, z) h
    rw [he] at hr
    exact hr
  · rintro ⟨h, he⟩
    have hr := original_from_third (x, y, w) h
    rw [he] at hr
    exact hr

/-- No nonempty coordinate subset has its entire cube in the first-companion chart. -/
theorem no_nonempty_first_chart_cube (S : Set K) (hS : S.Nonempty) :
    ¬ ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, FirstChart (x, y, z) := by
  intro h
  obtain ⟨a, ha⟩ := hS
  have hg := (h a ha a ha a ha).2.2.2
  exact hg (sub_self a)

end Field

/-- A rational point belongs to all three partial graphs. -/
theorem rational_regular_control :
    OriginalGraph ((1 : ℚ), 2, 1) (1, 2, 1) ∧
      FirstGraph ((1 : ℚ), 2, 1) (1, 2, 1) ∧
      ThirdGraph ((1 : ℚ), 2, 1) (1, 2, 1) := by
  norm_num [OriginalGraph, OriginalChart, original, FirstGraph, FirstChart, first,
    ThirdGraph, ThirdChart, third]

/-- Even forward second-coordinate recovery fails on the regular rational graph.
The two regular original inputs have the same exchanged input but different outputs. -/
theorem no_regular_second_recovery :
    ¬ ∃ F : Triple ℚ → Triple ℚ,
      ∀ x y z u v w, OriginalGraph (x, y, z) (u, v, w) →
        F (x, v, z) = (u, y, w) := by
  rintro ⟨F, hF⟩
  have h1 := hF 1 1 1 (1 / 2) 2 (1 / 2) (by
    norm_num [OriginalGraph, OriginalChart, original])
  have h2 := hF 1 2 1 1 2 1 rational_regular_control.1
  have he := congrArg Prod.fst (h1.symm.trans h2)
  norm_num at he

end IntegrableSystems.Simplex.TrackT.HirotaCompanionCharts
