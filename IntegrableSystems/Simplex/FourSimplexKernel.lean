module

public import IntegrableSystems.Algebra.GraphKernel
public import IntegrableSystems.Simplex.FourSimplex
public import Mathlib.Data.Fintype.Pi

/-!
# Five-map four-simplex paths and their deterministic kernels

The ordered supports are the existing `(1234)`, `(1567)`, `(2589)`, `(368,10)`, and
`(479,10)` supports, with a possibly different quadruple map on each support. Constant
families recover the previous common-map paths and their actual local-domain tests.

Outputs index matrix rows and inputs index columns. Consequently the path applying
`A,B,C,D,E` has matrix product `K_E * K_D * K_C * K_B * K_A`. A global functional
four-simplex identity is equivalent to equality of these deterministic graph-kernel
products. An identity valid only on a domain yields equality only of the corresponding
columns. This supplies the graph-kernel contract in the Maillet–Nijhoff foundations
review; it neither asserts such an identity for arbitrary maps nor reconstructs maps
from general statistical weights, and it does not assert cube consistency.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.FourSimplex

variable {X : Type*}

/-- Five independently specified local maps, indexed by A, B, C, D, E. -/
abbrev MapFamily (X : Type*) := Fin 5 → Quadruple X → Quadruple X

/-- The source's five ordered supports, in zero-based coordinates. -/
def support : Fin 5 → Fin 4 → Fin 10 :=
  ![![0, 1, 2, 3], ![0, 4, 5, 6], ![1, 4, 7, 8], ![2, 5, 7, 9], ![3, 6, 8, 9]]

theorem support_injective (s : Fin 5) : Function.Injective (support s) := by
  have h : ∀ s, Function.Injective (support s) := by decide
  exact h s

/-- The local input read in its specified support order. -/
def readSupport (s : Fin 5) (x : State X) : Quadruple X :=
  readQuadruple x (support s 0) (support s 1) (support s 2) (support s 3)

/-- The member of the family placed on its corresponding four coordinates. -/
def familyStep (F : MapFamily X) (s : Fin 5) : State X → State X :=
  onQuadruple (F s) (support s 0) (support s 1) (support s 2) (support s 3)

/-- Every coordinate outside the selected support is preserved. -/
theorem familyStep_of_outside (F : MapFamily X) (s : Fin 5) (x : State X) (m : Fin 10)
    (hm : ∀ i, m ≠ support s i) : familyStep F s x m = x m :=
  onQuadruple_of_ne (F s) _ _ _ _ m x (hm 0) (hm 1) (hm 2) (hm 3)

/-- Reading back the support gives the actual local quadruple map. -/
theorem familyStep_read (F : MapFamily X) (s : Fin 5) (x : State X) :
    readSupport s (familyStep F s x) = F s (readSupport s x) := by
  apply onQuadruple_read
  all_goals exact (support_injective s).ne (by decide)

/-- Ordered quadruples agree exactly when all four supported coordinates agree. -/
theorem readSupport_eq_iff (s : Fin 5) (x y : State X) :
    readSupport s x = readSupport s y ↔ ∀ i, x (support s i) = y (support s i) := by
  simp only [readSupport, readQuadruple, Prod.mk.injEq]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i <;> assumption
  · intro h
    exact ⟨h 0, h 1, h 2, h 3⟩

/-- The global graph is exactly the local quadruple graph together with equality of
every outside coordinate. -/
theorem eq_familyStep_iff (F : MapFamily X) (s : Fin 5) (x y : State X) :
    y = familyStep F s x ↔
      readSupport s y = F s (readSupport s x) ∧
        ∀ m, (∀ i, m ≠ support s i) → y m = x m := by
  constructor
  · rintro rfl
    exact ⟨familyStep_read F s x, fun m hm ↦ familyStep_of_outside F s x m hm⟩
  · rintro ⟨hread, hout⟩
    funext m
    by_cases hm : ∃ i, m = support s i
    · obtain ⟨i, rfl⟩ := hm
      exact (readSupport_eq_iff s y (familyStep F s x)).mp
        (hread.trans (familyStep_read F s x).symm) i
    · have hm' : ∀ i, m ≠ support s i := by simpa only [not_exists] using hm
      exact (hout m hm').trans (familyStep_of_outside F s x m hm').symm

/-- Apply A, B, C, D, E, each with its own local map. -/
def familyLeftPath (F : MapFamily X) (x : State X) : State X :=
  familyStep F 4 (familyStep F 3 (familyStep F 2 (familyStep F 1 (familyStep F 0 x))))

/-- Apply E, D, C, B, A, with the same family on the same supports. -/
def familyRightPath (F : MapFamily X) (x : State X) : State X :=
  familyStep F 0 (familyStep F 1 (familyStep F 2 (familyStep F 3 (familyStep F 4 x))))

@[simp]
theorem familyLeftPath_const (R : Quadruple X → Quadruple X) :
    familyLeftPath (fun _ ↦ R) = leftPath R := rfl

@[simp]
theorem familyRightPath_const (R : Quadruple X → Quadruple X) :
    familyRightPath (fun _ ↦ R) = rightPath R := rfl

/-- All ten actual local inputs on the two paths satisfy their respective local domains. -/
def FamilyPathsRegular (F : MapFamily X) (domain : Fin 5 → Quadruple X → Prop)
    (x : State X) : Prop :=
  domain 0 (readSupport 0 x) ∧
  domain 1 (readSupport 1 (familyStep F 0 x)) ∧
  domain 2 (readSupport 2 (familyStep F 1 (familyStep F 0 x))) ∧
  domain 3 (readSupport 3 (familyStep F 2 (familyStep F 1 (familyStep F 0 x)))) ∧
  domain 4 (readSupport 4 (familyStep F 3
    (familyStep F 2 (familyStep F 1 (familyStep F 0 x))))) ∧
  domain 4 (readSupport 4 x) ∧
  domain 3 (readSupport 3 (familyStep F 4 x)) ∧
  domain 2 (readSupport 2 (familyStep F 3 (familyStep F 4 x))) ∧
  domain 1 (readSupport 1 (familyStep F 2 (familyStep F 3 (familyStep F 4 x)))) ∧
  domain 0 (readSupport 0 (familyStep F 1
    (familyStep F 2 (familyStep F 3 (familyStep F 4 x)))))

@[simp]
theorem familyPathsRegular_const (R : Quadruple X → Quadruple X)
    (domain : Quadruple X → Prop) (x : State X) :
    FamilyPathsRegular (fun _ ↦ R) (fun _ ↦ domain) x ↔ PathsRegular R domain x := Iff.rfl

section Finite

variable [Fintype X] [DecidableEq X]

/-- Deterministic operator supported on the selected four factors. -/
def familyKernel (F : MapFamily X) (s : Fin 5) : Matrix (State X) (State X) ℕ :=
  GraphKernel.kernel (familyStep F s)

omit [Fintype X] in
/-- The supported operator entry has the actual local graph indicator and exact outside
coordinate constraints. -/
theorem familyKernel_eq_indicator (F : MapFamily X) (s : Fin 5) (x y : State X) :
    familyKernel F s y x =
      if readSupport s y = F s (readSupport s x) ∧
        ∀ m, (∀ i, m ≠ support s i) → y m = x m then 1 else 0 := by
  simp only [familyKernel, GraphKernel.kernel, eq_familyStep_iff]

omit [Fintype X] in
/-- A nonzero graph-kernel entry requires equality of all coordinates outside the support. -/
theorem familyKernel_eq_zero_of_outside (F : MapFamily X) (s : Fin 5) (x y : State X)
    (m : Fin 10) (hm : ∀ i, m ≠ support s i) (hne : y m ≠ x m) :
    familyKernel F s y x = 0 := by
  have h : y ≠ familyStep F s x := by
    intro he
    apply hne
    rw [he, familyStep_of_outside F s x m hm]
  simp [familyKernel, GraphKernel.kernel, h]

/-- Matrix product for applying A, B, C, D, E: the first map is rightmost. -/
def leftKernelProduct (F : MapFamily X) : Matrix (State X) (State X) ℕ :=
  familyKernel F 4 * familyKernel F 3 * familyKernel F 2 * familyKernel F 1 *
    familyKernel F 0

/-- Matrix product for applying E, D, C, B, A. -/
def rightKernelProduct (F : MapFamily X) : Matrix (State X) (State X) ℕ :=
  familyKernel F 0 * familyKernel F 1 * familyKernel F 2 * familyKernel F 3 *
    familyKernel F 4

/-- The actual five-factor matrix product is the graph kernel of the forward path. -/
theorem leftKernelProduct_eq_kernel (F : MapFamily X) :
    leftKernelProduct F = GraphKernel.kernel (familyLeftPath F) := by
  simp only [leftKernelProduct, familyKernel, GraphKernel.kernel_comp]
  rfl

/-- The actual reversed matrix product is the graph kernel of the reversed path. -/
theorem rightKernelProduct_eq_kernel (F : MapFamily X) :
    rightKernelProduct F = GraphKernel.kernel (familyRightPath F) := by
  simp only [rightKernelProduct, familyKernel, GraphKernel.kernel_comp]
  rfl

/-- For deterministic graph kernels, the full operator identity is exactly the global
functional four-simplex identity. -/
theorem kernel_products_eq_iff (F : MapFamily X) :
    leftKernelProduct F = rightKernelProduct F ↔ familyLeftPath F = familyRightPath F := by
  rw [leftKernelProduct_eq_kernel, rightKernelProduct_eq_kernel, GraphKernel.kernel_eq_iff]

/-- A globally valid five-map identity yields the operator four-simplex identity. -/
theorem kernel_products_eq_of_paths (F : MapFamily X)
    (h : ∀ x, familyLeftPath F x = familyRightPath F x) :
    leftKernelProduct F = rightKernelProduct F :=
  (kernel_products_eq_iff F).mpr (funext h)

/-- A single column agrees exactly when the two actual paths agree at its input. -/
theorem kernel_column_eq_iff (F : MapFamily X) (x : State X) :
    (fun y ↦ leftKernelProduct F y x) = (fun y ↦ rightKernelProduct F y x) ↔
      familyLeftPath F x = familyRightPath F x := by
  rw [leftKernelProduct_eq_kernel, rightKernelProduct_eq_kernel, GraphKernel.column_eq_iff]

/-- Domain-restricted functional equality gives precisely the admitted operator columns. -/
theorem kernel_columns_eqOn_iff (F : MapFamily X) (D : Set (State X)) :
    (∀ x ∈ D, (fun y ↦ leftKernelProduct F y x) = (fun y ↦ rightKernelProduct F y x)) ↔
      Set.EqOn (familyLeftPath F) (familyRightPath F) D := by
  simp only [kernel_column_eq_iff, Set.EqOn]

/-- An identity on the genuine local-domain chart implies the column identity there;
no full-matrix identity outside that chart is concluded. -/
theorem kernel_column_eq_of_regular (F : MapFamily X)
    (domain : Fin 5 → Quadruple X → Prop)
    (h : ∀ x, FamilyPathsRegular F domain x → familyLeftPath F x = familyRightPath F x)
    (x : State X) (hx : FamilyPathsRegular F domain x) :
    (fun y ↦ leftKernelProduct F y x) = (fun y ↦ rightKernelProduct F y x) :=
  (kernel_column_eq_iff F x).mpr (h x hx)

/-- The common-map specialization uses exactly the original paths. -/
theorem kernel_products_const_eq_iff (R : Quadruple X → Quadruple X) :
    leftKernelProduct (fun _ ↦ R) = rightKernelProduct (fun _ ↦ R) ↔
      leftPath R = rightPath R := kernel_products_eq_iff (fun _ ↦ R)

/-- The original common-map regularity chart also yields only admitted columns. -/
theorem kernel_column_const_eq_of_regular (R : Quadruple X → Quadruple X)
    (domain : Quadruple X → Prop)
    (h : ∀ x, PathsRegular R domain x → leftPath R x = rightPath R x)
    (x : State X) (hx : PathsRegular R domain x) :
    (fun y ↦ leftKernelProduct (fun _ ↦ R) y x) =
      (fun y ↦ rightKernelProduct (fun _ ↦ R) y x) :=
  (kernel_column_eq_iff (fun _ ↦ R) x).mpr (h x hx)

end Finite

end IntegrableSystems.Simplex.FourSimplex
