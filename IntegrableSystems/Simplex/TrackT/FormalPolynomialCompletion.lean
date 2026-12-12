module

public import IntegrableSystems.Simplex.TrackT.AllOrderCompletion
public import IntegrableSystems.Simplex.TrackT.RationalJetAlgebra

/-!
# Formal nonlinear completion with a nonsingular unknown-column Jacobian

For a square system, arbitrary prescribed initial series with the stated background
have a unique exact formal completion. Finite-order existence is constructed one
coefficient at a time. Finite-prefix uniqueness then proves coherence of the chosen
approximations and justifies the infinite series, without an analytic convergence claim.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.FormalPolynomialCompletion

open MvPolynomial Matrix TangentCompletionJacobian AllOrderPolynomialExpansion AllOrderCompletion
open scoped Classical

variable {K : Type*} [Field K] {n m : ℕ}

/-- A finite-order solution with the actual background and the entire prescribed initial
series retained. Coefficients beyond the stated order in unknown coordinates are free. -/
def CompletionThrough (N : ℕ) (faces : Fin m → MvPolynomial (Fin n) K)
    (I : Set (Fin n)) (b : Fin n → K) (a : I → PowerSeries K) (x : Fin n → PowerSeries K) : Prop :=
  PowerSeries.constantCoeff ∘ x = b ∧ (∀ i : I, x i = a i) ∧ SolvesThrough N faces x

theorem completionThrough_mono {N L : ℕ} (hLN : L ≤ N)
    {faces : Fin m → MvPolynomial (Fin n) K} {I : Set (Fin n)}
    {b : Fin n → K} {a : I → PowerSeries K} {x : Fin n → PowerSeries K}
    (hx : CompletionThrough N faces I b a x) : CompletionThrough L faces I b a x :=
  ⟨hx.1, hx.2.1, fun j k hk ↦ hx.2.2 j k (hk.trans hLN)⟩

private theorem next_coeff_eq (N : ℕ) (hN : 0 < N)
    (faces : Fin m → MvPolynomial (Fin n) K) (I : Set (Fin n)) (b : Fin n → K)
    (r : {i // i ∉ I} → Fin m) (hB : (pivotBlock (jacobian faces b) I r).det ≠ 0)
    (a : I → PowerSeries K) (x y : Fin n → PowerSeries K)
    (hx : CompletionThrough N faces I b a x) (hy : CompletionThrough N faces I b a y)
    (hl : ∀ i k, k < N → PowerSeries.coeff k (x i) = PowerSeries.coeff k (y i)) :
    ∀ i, PowerSeries.coeff N (x i) = PowerSeries.coeff N (y i) := by
  let w : Fin n → K := fun i ↦ PowerSeries.coeff N (y i) - PowerSeries.coeff N (x i)
  have hp (i : Fin n) : RationalJetAlgebra.AgreesThrough N (raiseOrder N x w i) (y i) := by
    intro k hk
    rw [coeff_raiseOrder]
    by_cases he : k = N
    · subst k
      simp [w]
    · rw [ite_eq_right he, add_zero]
      exact hl i k (by omega)
  have hw : jacobian faces b *ᵥ w = 0 := by
    funext j
    have he := RationalJetAlgebra.agreesThrough_eval N (faces j) (raiseOrder N x w) y hp N le_rfl
    rw [coeff_eval_raiseOrder (faces j) N hN x w, hx.2.2 j N le_rfl,
      hy.2.2 j N le_rfl, zero_add, hx.1] at he
    exact he
  have hi (i : I) : w i = 0 := by simp [w, hx.2.1 i, hy.2.1 i]
  have hw0 : w = 0 := by
    have he := eq_completion_of_pivot (jacobian faces b) I r hB 0 w hi
      (fun j ↦ congrFun hw (r j))
    apply he.trans
    funext i
    unfold TangentCompletionJacobian.completion TangentCompletionJacobian.assemble
    split_ifs <;> simp
  intro i
  exact (sub_eq_zero.mp (congrFun hw0 i)).symm

/-- A nonsingular unknown-column minor forces uniqueness of every retained coefficient.
No arbitrary higher coefficients of finite approximations are identified. -/
theorem completionThrough_unique (N : ℕ)
    (faces : Fin m → MvPolynomial (Fin n) K) (I : Set (Fin n)) (b : Fin n → K)
    (r : {i // i ∉ I} → Fin m) (hB : (pivotBlock (jacobian faces b) I r).det ≠ 0)
    (a : I → PowerSeries K) (x y : Fin n → PowerSeries K)
    (hx : CompletionThrough N faces I b a x) (hy : CompletionThrough N faces I b a y) :
    ∀ i, RationalJetAlgebra.AgreesThrough N (x i) (y i) := by
  intro i k
  induction k using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    intro hk
    by_cases h0 : k = 0
    · subst k
      simp only [PowerSeries.coeff_zero_eq_constantCoeff]
      exact (congrFun hx.1 i).trans (congrFun hy.1 i).symm
    · exact next_coeff_eq k (Nat.pos_of_ne_zero h0) faces I b r hB a x y
        (completionThrough_mono hk hx) (completionThrough_mono hk hy)
        (fun j l hl ↦ ih l hl j (hl.le.trans hk)) i

/-- Every finite order has an actual solution for arbitrary prescribed initial series
with the original background, when the unknown-column Jacobian is square nonsingular. -/
theorem exists_completionThrough (N : ℕ)
    (faces : Fin m → MvPolynomial (Fin n) K) (I : Set (Fin n)) (b : Fin n → K)
    (hb : ∀ j, eval b (faces j) = 0)
    (r : {i // i ∉ I} ≃ Fin m) (hB : (pivotBlock (jacobian faces b) I r).det ≠ 0)
    (a : I → PowerSeries K) (ha : ∀ i : I, PowerSeries.constantCoeff (a i) = b i) :
    ∃ x : Fin n → PowerSeries K, CompletionThrough N faces I b a x := by
  induction N with
  | zero =>
    let x : Fin n → PowerSeries K := assemble I a (fun i ↦ PowerSeries.C (b i))
    have hxb : PowerSeries.constantCoeff ∘ x = b := by
      funext i
      by_cases hi : i ∈ I
      · simpa [x, assemble, hi] using ha ⟨i, hi⟩
      · simp [x, assemble, hi]
    refine ⟨x, hxb, ?_, ?_⟩
    · exact assemble_initial I a _
    · intro j k hk
      have hk0 : k = 0 := by omega
      subst k
      rw [PowerSeries.coeff_zero_eq_constantCoeff, RationalJetAlgebra.constantCoeff_eval, hxb]
      exact hb j
  | succ N ih =>
    obtain ⟨x, hx⟩ := ih
    have hB' : (pivotBlock (jacobian faces (PowerSeries.constantCoeff ∘ x)) I r).det ≠ 0 := by
      rw [hx.1]
      exact hB
    obtain ⟨w, hw, _⟩ := square_unique_extension (N + 1) (by omega) faces I x
      (by simpa only [Nat.add_sub_cancel] using hx.2.2) r hB' 0
    refine ⟨raiseOrder (N + 1) x w, ?_, ?_, hw.2⟩
    · exact (background_raiseOrder (N + 1) (by omega) x w).trans hx.1
    · intro i
      simp [raiseOrder, hw.1 i, hx.2.1 i]

/-- An exact formal solution with the original background and prescribed initial series. -/
def FormalCompletion (faces : Fin m → MvPolynomial (Fin n) K)
    (I : Set (Fin n)) (b : Fin n → K) (a : I → PowerSeries K) (x : Fin n → PowerSeries K) : Prop :=
  PowerSeries.constantCoeff ∘ x = b ∧ (∀ i : I, x i = a i) ∧
    ∀ j, eval₂ PowerSeries.C x (faces j) = 0

theorem formalCompletion_through (N : ℕ)
    {faces : Fin m → MvPolynomial (Fin n) K} {I : Set (Fin n)} {b : Fin n → K}
    {a : I → PowerSeries K} {x : Fin n → PowerSeries K}
    (hx : FormalCompletion faces I b a x) : CompletionThrough N faces I b a x :=
  ⟨hx.1, hx.2.1, fun j k _ ↦ by rw [hx.2.2 j, map_zero]⟩

/-- The formal polynomial implicit-function theorem for a square nonsingular
unknown-column Jacobian. Arbitrary initial formal series with the stated background
have a unique exact formal completion, over every field and in every characteristic. -/
theorem existsUnique_formalCompletion
    (faces : Fin m → MvPolynomial (Fin n) K) (I : Set (Fin n)) (b : Fin n → K)
    (hb : ∀ j, eval b (faces j) = 0)
    (r : {i // i ∉ I} ≃ Fin m) (hB : (pivotBlock (jacobian faces b) I r).det ≠ 0)
    (a : I → PowerSeries K) (ha : ∀ i : I, PowerSeries.constantCoeff (a i) = b i) :
    ∃! x : Fin n → PowerSeries K, FormalCompletion faces I b a x := by
  let approx (N : ℕ) := (exists_completionThrough N faces I b hb r hB a ha).choose
  have happrox (N : ℕ) : CompletionThrough N faces I b a (approx N) :=
    (exists_completionThrough N faces I b hb r hB a ha).choose_spec
  let x : Fin n → PowerSeries K := fun i ↦
    PowerSeries.mk fun N ↦ PowerSeries.coeff N (approx N i)
  have hprefix (N : ℕ) (i : Fin n) : RationalJetAlgebra.AgreesThrough N (x i) (approx N i) := by
    intro k hk
    simp only [x, PowerSeries.coeff_mk]
    exact completionThrough_unique k faces I b r hB a (approx k) (approx N)
      (happrox k) (completionThrough_mono hk (happrox N)) i k le_rfl
  have hx : FormalCompletion faces I b a x := by
    refine ⟨?_, ?_, ?_⟩
    · funext i
      have h := hprefix 0 i 0 le_rfl
      rw [PowerSeries.coeff_zero_eq_constantCoeff] at h
      exact h.trans (congrFun (happrox 0).1 i)
    · intro i
      ext k
      simp only [x, PowerSeries.coeff_mk, (happrox k).2.1 i]
    · intro j
      ext k
      have h := RationalJetAlgebra.agreesThrough_eval k (faces j) x (approx k) (hprefix k) k le_rfl
      exact h.trans ((happrox k).2.2 j k le_rfl)
  refine ⟨x, hx, ?_⟩
  intro y hy
  funext i
  ext k
  exact completionThrough_unique k faces I b r hB a y x
    (formalCompletion_through k hy) (formalCompletion_through k hx) i k le_rfl

end IntegrableSystems.Simplex.TrackT.FormalPolynomialCompletion
