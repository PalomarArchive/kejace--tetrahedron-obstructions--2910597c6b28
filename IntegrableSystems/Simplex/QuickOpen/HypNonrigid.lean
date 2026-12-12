module

public import IntegrableSystems.Simplex.GaugeClass3.GenericRigid

/-!
# No rigid surface in a coordinate hyperplane of `GL₂`

Write a `2 × 2` matrix as `M = [[a, b], [c, d]]`. A coordinate hyperplane is `{M i j = 0}` for one
entry `(i, j)`. A surface contained in this hyperplane is, inside `hyperplane ∩ GL₂`, the zero set
of one polynomial `h` in the entries:

    HypSet i j h = {M | M i j = 0 ∧ h(M) = 0 ∧ det M ≠ 0}.

Here `h : MvPolynomial (Fin 2 × Fin 2) K` is arbitrary. No hypothesis on `h` is used: `h = 0`
gives the whole hyperplane in `GL₂`, and a set with no points satisfies the statements vacuously.

**Result** (`no_rigid_surface_in_hyperplane`). Let `K` be an algebraically closed field. Take the
family `HypSet i j h → M₂(K)` given by the inclusion. Then *every* point `M` of `HypSet i j h` is
neither right rigid nor left rigid (`GaugeClass3.RightRigidAt`, `GaugeClass3.LeftRigidAt`): there
are units `α, β`, not both `1`, with `M · diag(α, β)` in `HypSet i j h`, and units `α', β'`, not
both `1`, with `diag(α', β') · M` in `HypSet i j h` (`exists_mul_dg_mem`, `exists_dg_mul_mem`).

Because the statement holds at every point, it holds at a generic point for every meaning of
"generic". In particular no such surface is generically right rigid or generically left rigid.

**Proof.** `M · diag(α, β)` has entries `α a, β b, α c, β d`. It keeps the zero entry, and its
determinant is `α β det M ≠ 0`. The polynomial `p(α, β) = h(α a, β b, α c, β d)` has
`p(1, 1) = 0`. The key lemma `exists_ne_one_one_root` gives a zero `(α, β) ≠ (1, 1)` of `p` with
`α ≠ 0`, `β ≠ 0`. The left case is the same with entries `α a, α b, β c, β d`.

**Key lemma** (`exists_ne_one_one_root`). Let `p ∈ K[α, β]` with `p(1, 1) = 0`, `K` algebraically
closed. Write `p = Σ cₖ(β) αᵏ`. If two coefficients `cᵢ, cⱼ` (`i ≠ j`) are nonzero, choose
`β₀ ∉ {0, 1}` that is not a root of `cᵢ cⱼ`. Then `p(α, β₀)` has two nonzero coefficients, so it is
not `c αⁿ`, and it has a root `α₀ ≠ 0` (`exists_ne_zero_root`). Otherwise `p = cₖ(β) αᵏ`, so
`cₖ(1) = 0` and `p(α, 1) = 0` for every `α`; take `α ∉ {0, 1}`.

**Paper coordinates.** For `h : MvPolynomial (Fin 3) K` in the three free entries:

* `HypA0 h`: `a = 0`, `h(b, c, d) = 0` (`hypA0_not_rigid`);
* `HypB0 h`: `b = 0`, `h(a, c, d) = 0` (`hypB0_not_rigid`);
* `HypC0 h`: `c = 0`, `h(a, b, d) = 0` (`hypC0_not_rigid`);
* `HypD0 h`: `d = 0`, `h(a, b, c) = 0` (`hypD0_not_rigid`).

Each is `HypSet i j (rename e h)` for the map `e` of the three variables to the entries
(`hypSet3_eq`).

Scope: the result is about rigidity only. It makes no statement about the tetrahedron equation
for a family on such a surface.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.QuickOpen.HypNonrigid

open Matrix
open GaugeClass GaugeClass3

variable {K : Type*} [Field K]

/-! ### One variable: a root different from zero -/

/-- Over an algebraically closed field, a polynomial with two nonzero coefficients has a nonzero
root. -/
theorem exists_ne_zero_root [IsAlgClosed K] (f : Polynomial K) {i j : ℕ} (hij : i ≠ j)
    (hi : f.coeff i ≠ 0) (hj : f.coeff j ≠ 0) : ∃ a : K, a ≠ 0 ∧ f.eval a = 0 := by
  by_contra hcon
  push Not at hcon
  have hroots : f.roots = Multiset.replicate f.roots.card 0 := by
    refine Multiset.eq_replicate.2 ⟨rfl, fun a ha ↦ ?_⟩
    by_contra ha0
    exact hcon a ha0 (Polynomial.mem_roots'.1 ha).2
  obtain ⟨c, n, hf⟩ : ∃ (c : K) (n : ℕ), f = Polynomial.C c * Polynomial.X ^ n := by
    refine ⟨f.leadingCoeff, f.roots.card, ?_⟩
    conv_lhs => rw [(IsAlgClosed.splits f).eq_prod_roots, hroots]
    simp
  subst hf
  rw [Polynomial.coeff_C_mul_X_pow] at hi hj
  have hi' : i = n := by
    by_contra hne
    simp [hne] at hi
  have hj' : j = n := by
    by_contra hne
    simp [hne] at hj
  exact hij (hi'.trans hj'.symm)

/-! ### Two variables -/

section Bivariate

open MvPolynomial

/-- A polynomial in two variables `(α, β)` as a polynomial in `α` with coefficients in `K[β]`. -/
noncomputable def toBiv (p : MvPolynomial (Fin 2) K) : Polynomial (Polynomial K) :=
  aeval ![Polynomial.X, Polynomial.C Polynomial.X] p

/-- Evaluate `toBiv p`: first the coefficients at `β = b`, then the result at `α = a`. -/
theorem eval_toBiv (p : MvPolynomial (Fin 2) K) (a b : K) :
    ((toBiv p).map (Polynomial.evalRingHom b)).eval a = eval ![a, b] p := by
  have hhom : (Polynomial.evalRingHom a).comp
      ((Polynomial.mapRingHom (Polynomial.evalRingHom b)).comp
        (aeval ![Polynomial.X, Polynomial.C Polynomial.X] :
          MvPolynomial (Fin 2) K →ₐ[K] Polynomial (Polynomial K)).toRingHom) = eval ![a, b] := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro n
      fin_cases n <;> simp
  exact RingHom.congr_fun hhom p

/-- **Key lemma.** A polynomial in two variables that is zero at `(1, 1)` has a zero `(α, β)` with
`α ≠ 0`, `β ≠ 0` and `(α, β) ≠ (1, 1)`, if the field is algebraically closed. -/
theorem exists_ne_one_one_root [IsAlgClosed K] (p : MvPolynomial (Fin 2) K)
    (hp : eval ![1, 1] p = 0) :
    ∃ α β : Kˣ, (α ≠ 1 ∨ β ≠ 1) ∧ eval ![(α : K), (β : K)] p = 0 := by
  classical
  by_cases hex : ∃ i j, i ≠ j ∧ (toBiv p).coeff i ≠ 0 ∧ (toBiv p).coeff j ≠ 0
  · -- Two nonzero coefficients: specialize `β` and find a nonzero root in `α`.
    obtain ⟨i, j, hij, hi, hj⟩ := hex
    obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset
      (((toBiv p).coeff i * (toBiv p).coeff j).roots.toFinset ∪ {0, 1})
    simp only [Finset.mem_union, Multiset.mem_toFinset, Finset.mem_insert, Finset.mem_singleton,
      not_or] at hb
    obtain ⟨hroot, hb0, hb1⟩ := hb
    have hne : ((toBiv p).coeff i * (toBiv p).coeff j).eval b ≠ 0 := fun h0 ↦
      hroot ((Polynomial.mem_roots (mul_ne_zero hi hj)).2 h0)
    rw [Polynomial.eval_mul] at hne
    obtain ⟨a, ha0, ha⟩ := exists_ne_zero_root ((toBiv p).map (Polynomial.evalRingHom b)) hij
      (by rw [Polynomial.coeff_map]; exact left_ne_zero_of_mul hne)
      (by rw [Polynomial.coeff_map]; exact right_ne_zero_of_mul hne)
    rw [eval_toBiv] at ha
    refine ⟨Units.mk0 a ha0, Units.mk0 b hb0, Or.inr fun h1 ↦ hb1 ?_, ha⟩
    simpa using congrArg Units.val h1
  · -- At most one nonzero coefficient `cₖ`: then `cₖ(1) = 0` and `p(α, 1) = 0` for every `α`.
    push Not at hex
    have hzero : (toBiv p).map (Polynomial.evalRingHom 1) = 0 := by
      by_cases hP0 : toBiv p = 0
      · simp [hP0]
      obtain ⟨k, hk⟩ : ∃ k, (toBiv p).coeff k ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hP0 (Polynomial.ext (by simpa using hall))
      obtain ⟨c, hmono⟩ : ∃ c, toBiv p = Polynomial.monomial k c := by
        refine ⟨(toBiv p).coeff k, Polynomial.ext fun n ↦ ?_⟩
        rw [Polynomial.coeff_monomial_apply]
        split_ifs with hkn
        · rw [hkn]
        · exact hex k n hkn hk
      have h1 := eval_toBiv p 1 1
      rw [hp, hmono, Polynomial.map_monomial, Polynomial.eval_monomial, one_pow, mul_one] at h1
      rw [hmono, Polynomial.map_monomial, h1, map_zero]
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    refine ⟨Units.mk0 a ha.1, 1, Or.inl fun h1 ↦ ha.2 (by simpa using congrArg Units.val h1), ?_⟩
    rw [Units.val_one, Units.val_mk0, ← eval_toBiv, hzero, Polynomial.eval_zero]

end Bivariate

/-! ### Surfaces in a coordinate hyperplane -/

open MvPolynomial

/-- The points of `GL₂` in the coordinate hyperplane `M i j = 0` at which the polynomial `h` in the
four entries is zero. -/
def HypSet (i j : Fin 2) (h : MvPolynomial (Fin 2 × Fin 2) K) : Set (Matrix (Fin 2) (Fin 2) K) :=
  {M | M i j = 0 ∧ eval (fun k ↦ M k.1 k.2) h = 0 ∧ M.det ≠ 0}

private theorem eval_bind₁_eq {σ τ : Type*} (v : τ → K) (f : σ → MvPolynomial τ K)
    (h : MvPolynomial σ K) : eval v (bind₁ f h) = eval (fun k ↦ eval v (f k)) h :=
  eval₂Hom_bind₁ _ _ _ _

/-- Every point of `HypSet i j h` has a second point of the form `M · diag(α, β)` in
`HypSet i j h`, with `(α, β) ≠ (1, 1)`. -/
theorem exists_mul_dg_mem [IsAlgClosed K] {i j : Fin 2} {h : MvPolynomial (Fin 2 × Fin 2) K}
    {M : Matrix (Fin 2) (Fin 2) K} (hM : M ∈ HypSet i j h) :
    ∃ α β : Kˣ, (α ≠ 1 ∨ β ≠ 1) ∧ M * dg (α : K) (β : K) ∈ HypSet i j h := by
  obtain ⟨hz, hh, hd⟩ := hM
  have key : ∀ a b : K,
      eval ![a, b] (bind₁ (fun k : Fin 2 × Fin 2 ↦ C (M k.1 k.2) * X k.2) h) =
        eval (fun k ↦ (M * dg a b) k.1 k.2) h := by
    intro a b
    rw [eval_bind₁_eq]
    congr 2
    funext k
    simp [mul_dg_apply]
  obtain ⟨α, β, hne, hroot⟩ :=
    exists_ne_one_one_root _ (by rw [key, dg_one_one, mul_one]; exact hh)
  refine ⟨α, β, hne, ?_, ?_, ?_⟩
  · rw [mul_dg_apply, hz, zero_mul]
  · rw [← key]
    exact hroot
  · rw [det_mul, det_dg]
    exact mul_ne_zero hd (mul_ne_zero α.ne_zero β.ne_zero)

/-- Every point of `HypSet i j h` has a second point of the form `diag(α, β) · M` in
`HypSet i j h`, with `(α, β) ≠ (1, 1)`. -/
theorem exists_dg_mul_mem [IsAlgClosed K] {i j : Fin 2} {h : MvPolynomial (Fin 2 × Fin 2) K}
    {M : Matrix (Fin 2) (Fin 2) K} (hM : M ∈ HypSet i j h) :
    ∃ α β : Kˣ, (α ≠ 1 ∨ β ≠ 1) ∧ dg (α : K) (β : K) * M ∈ HypSet i j h := by
  obtain ⟨hz, hh, hd⟩ := hM
  have key : ∀ a b : K,
      eval ![a, b] (bind₁ (fun k : Fin 2 × Fin 2 ↦ C (M k.1 k.2) * X k.1) h) =
        eval (fun k ↦ (dg a b * M) k.1 k.2) h := by
    intro a b
    rw [eval_bind₁_eq]
    congr 2
    funext k
    simp [dg_mul_apply, mul_comm]
  obtain ⟨α, β, hne, hroot⟩ :=
    exists_ne_one_one_root _ (by rw [key, dg_one_one, one_mul]; exact hh)
  refine ⟨α, β, hne, ?_, ?_, ?_⟩
  · rw [dg_mul_apply, hz, mul_zero]
  · rw [← key]
    exact hroot
  · rw [det_mul, det_dg]
    exact mul_ne_zero (mul_ne_zero α.ne_zero β.ne_zero) hd

/-! ### Rigidity of the inclusion of a set of matrices -/

/-- A point `M` of a set `S` of matrices is not right rigid for the inclusion `S → M₂(K)` if
`M · diag(α, β)` is in `S` for some `(α, β) ≠ (1, 1)`. -/
theorem not_rightRigidAt_of_mem {S : Set (Matrix (Fin 2) (Fin 2) K)} (M : S) {α β : Kˣ}
    (hne : α ≠ 1 ∨ β ≠ 1) (hmem : (M : Matrix (Fin 2) (Fin 2) K) * dg (α : K) (β : K) ∈ S) :
    ¬ RightRigidAt (fun N : S ↦ (N : Matrix (Fin 2) (Fin 2) K)) M := by
  intro hR
  have h1 := hR ⟨_, hmem⟩ α β rfl
  exact hne.elim (fun hα ↦ hα h1.1) (fun hβ ↦ hβ h1.2)

/-- A point `M` of a set `S` of matrices is not left rigid for the inclusion `S → M₂(K)` if
`diag(α, β) · M` is in `S` for some `(α, β) ≠ (1, 1)`. -/
theorem not_leftRigidAt_of_mem {S : Set (Matrix (Fin 2) (Fin 2) K)} (M : S) {α β : Kˣ}
    (hne : α ≠ 1 ∨ β ≠ 1) (hmem : dg (α : K) (β : K) * (M : Matrix (Fin 2) (Fin 2) K) ∈ S) :
    ¬ LeftRigidAt (fun N : S ↦ (N : Matrix (Fin 2) (Fin 2) K)) M := by
  intro hL
  have h1 := hL ⟨_, hmem⟩ α β rfl
  exact hne.elim (fun hα ↦ hα h1.1) (fun hβ ↦ hβ h1.2)

/-! ### Main theorem -/

/-- No point of a surface in a coordinate hyperplane of `GL₂` is right rigid. -/
theorem not_rightRigidAt [IsAlgClosed K] (i j : Fin 2) (h : MvPolynomial (Fin 2 × Fin 2) K)
    (M : HypSet i j h) :
    ¬ RightRigidAt (fun N : HypSet i j h ↦ (N : Matrix (Fin 2) (Fin 2) K)) M := by
  obtain ⟨α, β, hne, hmem⟩ := exists_mul_dg_mem M.2
  exact not_rightRigidAt_of_mem M hne hmem

/-- No point of a surface in a coordinate hyperplane of `GL₂` is left rigid. -/
theorem not_leftRigidAt [IsAlgClosed K] (i j : Fin 2) (h : MvPolynomial (Fin 2 × Fin 2) K)
    (M : HypSet i j h) :
    ¬ LeftRigidAt (fun N : HypSet i j h ↦ (N : Matrix (Fin 2) (Fin 2) K)) M := by
  obtain ⟨α, β, hne, hmem⟩ := exists_dg_mul_mem M.2
  exact not_leftRigidAt_of_mem M hne hmem

/-- **No rigid surface in a hyperplane.** Let `K` be algebraically closed. For every entry
`(i, j)` and every polynomial `h` in the four entries, every point of
`{M | M i j = 0, h(M) = 0, det M ≠ 0}` is neither right rigid nor left rigid for the inclusion
into `M₂(K)`. -/
theorem no_rigid_surface_in_hyperplane [IsAlgClosed K] (i j : Fin 2)
    (h : MvPolynomial (Fin 2 × Fin 2) K) (M : HypSet i j h) :
    ¬ RightRigidAt (fun N : HypSet i j h ↦ (N : Matrix (Fin 2) (Fin 2) K)) M ∧
      ¬ LeftRigidAt (fun N : HypSet i j h ↦ (N : Matrix (Fin 2) (Fin 2) K)) M :=
  ⟨not_rightRigidAt i j h M, not_leftRigidAt i j h M⟩

/-! ### The four hyperplanes in the coordinates `M = [[a, b], [c, d]]` -/

/-- The surface `a = 0`, `h(b, c, d) = 0` in `GL₂`. -/
def HypA0 (h : MvPolynomial (Fin 3) K) : Set (Matrix (Fin 2) (Fin 2) K) :=
  {M | M 0 0 = 0 ∧ eval ![M 0 1, M 1 0, M 1 1] h = 0 ∧ M.det ≠ 0}

/-- The surface `b = 0`, `h(a, c, d) = 0` in `GL₂`. -/
def HypB0 (h : MvPolynomial (Fin 3) K) : Set (Matrix (Fin 2) (Fin 2) K) :=
  {M | M 0 1 = 0 ∧ eval ![M 0 0, M 1 0, M 1 1] h = 0 ∧ M.det ≠ 0}

/-- The surface `c = 0`, `h(a, b, d) = 0` in `GL₂`. -/
def HypC0 (h : MvPolynomial (Fin 3) K) : Set (Matrix (Fin 2) (Fin 2) K) :=
  {M | M 1 0 = 0 ∧ eval ![M 0 0, M 0 1, M 1 1] h = 0 ∧ M.det ≠ 0}

/-- The surface `d = 0`, `h(a, b, c) = 0` in `GL₂`. -/
def HypD0 (h : MvPolynomial (Fin 3) K) : Set (Matrix (Fin 2) (Fin 2) K) :=
  {M | M 1 1 = 0 ∧ eval ![M 0 0, M 0 1, M 1 0] h = 0 ∧ M.det ≠ 0}

/-- A surface given by a polynomial in three of the entries is a `HypSet`. -/
theorem hypSet3_eq (i j : Fin 2) (e : Fin 3 → Fin 2 × Fin 2) (h : MvPolynomial (Fin 3) K) :
    {M : Matrix (Fin 2) (Fin 2) K | M i j = 0 ∧
      eval ![M (e 0).1 (e 0).2, M (e 1).1 (e 1).2, M (e 2).1 (e 2).2] h = 0 ∧ M.det ≠ 0} =
      HypSet i j (rename e h) := by
  ext M
  have he : (fun k : Fin 2 × Fin 2 ↦ M k.1 k.2) ∘ e =
      ![M (e 0).1 (e 0).2, M (e 1).1 (e 1).2, M (e 2).1 (e 2).2] := by
    funext n
    fin_cases n <;> rfl
  simp only [HypSet, Set.mem_ofPred_eq, eval_rename, he]

/-- A set of matrices equal to a `HypSet` has no right rigid and no left rigid point. -/
theorem not_rigid_of_eq_hypSet [IsAlgClosed K] {S : Set (Matrix (Fin 2) (Fin 2) K)} {i j : Fin 2}
    {h : MvPolynomial (Fin 2 × Fin 2) K} (hS : S = HypSet i j h) (M : S) :
    ¬ RightRigidAt (fun N : S ↦ (N : Matrix (Fin 2) (Fin 2) K)) M ∧
      ¬ LeftRigidAt (fun N : S ↦ (N : Matrix (Fin 2) (Fin 2) K)) M := by
  subst hS
  exact no_rigid_surface_in_hyperplane i j h M

/-- No point of the surface `a = 0`, `h(b, c, d) = 0` is right rigid or left rigid. -/
theorem hypA0_not_rigid [IsAlgClosed K] (h : MvPolynomial (Fin 3) K) (M : HypA0 h) :
    ¬ RightRigidAt (fun N : HypA0 h ↦ (N : Matrix (Fin 2) (Fin 2) K)) M ∧
      ¬ LeftRigidAt (fun N : HypA0 h ↦ (N : Matrix (Fin 2) (Fin 2) K)) M :=
  not_rigid_of_eq_hypSet (hypSet3_eq 0 0 ![(0, 1), (1, 0), (1, 1)] h) M

/-- No point of the surface `b = 0`, `h(a, c, d) = 0` is right rigid or left rigid. -/
theorem hypB0_not_rigid [IsAlgClosed K] (h : MvPolynomial (Fin 3) K) (M : HypB0 h) :
    ¬ RightRigidAt (fun N : HypB0 h ↦ (N : Matrix (Fin 2) (Fin 2) K)) M ∧
      ¬ LeftRigidAt (fun N : HypB0 h ↦ (N : Matrix (Fin 2) (Fin 2) K)) M :=
  not_rigid_of_eq_hypSet (hypSet3_eq 0 1 ![(0, 0), (1, 0), (1, 1)] h) M

/-- No point of the surface `c = 0`, `h(a, b, d) = 0` is right rigid or left rigid. -/
theorem hypC0_not_rigid [IsAlgClosed K] (h : MvPolynomial (Fin 3) K) (M : HypC0 h) :
    ¬ RightRigidAt (fun N : HypC0 h ↦ (N : Matrix (Fin 2) (Fin 2) K)) M ∧
      ¬ LeftRigidAt (fun N : HypC0 h ↦ (N : Matrix (Fin 2) (Fin 2) K)) M :=
  not_rigid_of_eq_hypSet (hypSet3_eq 1 0 ![(0, 0), (0, 1), (1, 1)] h) M

/-- No point of the surface `d = 0`, `h(a, b, c) = 0` is right rigid or left rigid. -/
theorem hypD0_not_rigid [IsAlgClosed K] (h : MvPolynomial (Fin 3) K) (M : HypD0 h) :
    ¬ RightRigidAt (fun N : HypD0 h ↦ (N : Matrix (Fin 2) (Fin 2) K)) M ∧
      ¬ LeftRigidAt (fun N : HypD0 h ↦ (N : Matrix (Fin 2) (Fin 2) K)) M :=
  not_rigid_of_eq_hypSet (hypSet3_eq 1 1 ![(0, 0), (0, 1), (1, 0)] h) M

end IntegrableSystems.Simplex.QuickOpen.HypNonrigid

#print axioms IntegrableSystems.Simplex.QuickOpen.HypNonrigid.exists_ne_one_one_root
#print axioms IntegrableSystems.Simplex.QuickOpen.HypNonrigid.no_rigid_surface_in_hyperplane
#print axioms IntegrableSystems.Simplex.QuickOpen.HypNonrigid.hypA0_not_rigid
#print axioms IntegrableSystems.Simplex.QuickOpen.HypNonrigid.hypB0_not_rigid
#print axioms IntegrableSystems.Simplex.QuickOpen.HypNonrigid.hypC0_not_rigid
#print axioms IntegrableSystems.Simplex.QuickOpen.HypNonrigid.hypD0_not_rigid
