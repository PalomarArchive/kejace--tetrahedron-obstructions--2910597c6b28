module

public import IntegrableSystems.Simplex.TetrahedronPolytopes.SmallLatticeSupport

/-!
# Saturation and primitive differences

Saturation includes every lattice point of the real convex hull. The
primitivity theorem below has an explicit no-collinear-triple hypothesis;
establishing that hypothesis from unit mixed volumes remains a separate step.
-/

@[expose] public section

noncomputable section
namespace IntegrableSystems.Simplex.TetrahedronPolytopes

/-- The finite support contains every lattice point in its convex hull. -/
def LatticeSaturated (L : Finset Z3) : Prop :=
  ∀ p : Z3, embed p ∈ hull L → p ∈ L

/-- There are no three distinct collinear lattice points in the support. -/
def NoThreeCollinear (L : Finset Z3) : Prop :=
  ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ L, p ≠ q → p ≠ r → q ≠ r →
    ¬Collinear ℝ ({embed p, embed q, embed r} : Set R3)

/-- A vector is primitive when its only natural scalar factor is one.
In particular the zero vector does not satisfy this predicate. -/
def PrimitiveLatticeVector (u : Z3) : Prop :=
  ∀ (m : ℕ) (v : Z3), u = m • v → m = 1

theorem latticeSaturated_iff (L : Finset Z3) :
    LatticeSaturated L ↔ ∀ p : Z3, p ∈ L ↔ embed p ∈ hull L := by
  constructor
  · intro h p
    exact ⟨fun hp => subset_convexHull ℝ _ ⟨p, hp, rfl⟩, h p⟩
  · intro h p hp
    exact (h p).mpr hp

/-- A proper integral fraction of a nonzero lattice segment is strictly
between its endpoints, so saturation would supply a third collinear point. -/
theorem primitive_difference_of_saturated_no_three_collinear
    {L : Finset Z3} (hsat : LatticeSaturated L) (hthree : NoThreeCollinear L)
    {p q : Z3} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    PrimitiveLatticeVector (q - p) := by
  intro m v hm
  by_cases hmone : m = 1
  · exact hmone
  have hmzero : m ≠ 0 := by
    intro hmzero
    simp only [hmzero, zero_smul, sub_eq_zero] at hm
    exact hpq hm.symm
  have hmR : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hmq : q = p + m • v := by
    rw [sub_eq_iff_eq_add] at hm
    simpa only [add_comm] using hm
  have hopen : embed (p + v) ∈ openSegment ℝ (embed p) (embed q) := by
    refine ⟨((m : ℝ) - 1) / m, 1 / (m : ℝ),
      div_pos (by linarith) (by linarith), div_pos zero_lt_one (by linarith), ?_, ?_⟩
    · field_simp
      ring
    · rw [hmq]
      ext i
      simp [embed, nsmul_eq_mul]
      field_simp
      ring
  have hrp : p + v ≠ p := by
    intro hrp
    rw [hrp] at hopen
    exact hpq (embed_injective (left_mem_openSegment_iff.mp hopen))
  have hrq : p + v ≠ q := by
    intro hrq
    rw [hrq] at hopen
    exact hpq (embed_injective (right_mem_openSegment_iff.mp hopen))
  have hrseg := openSegment_subset_segment ℝ (embed p) (embed q) hopen
  have hrHull : embed (p + v) ∈ hull L := by
    exact segment_subset_convexHull (𝕜 := ℝ) (s := embed '' (L : Set Z3))
      ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ hrseg
  have hr : p + v ∈ L := hsat _ hrHull
  apply False.elim
  apply hthree (p + v) hr p hp q hq hrp hrq hpq
  apply collinear_insert_of_mem_affineSpan_pair
  apply convexHull_subset_affineSpan
  rwa [convexHull_pair]

end IntegrableSystems.Simplex.TetrahedronPolytopes
