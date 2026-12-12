module

public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Tactic

/-!
# The diagonal product map `(u, v, w) ↦ (a(u) a(v), a(w) d(u), d(v) d(w))` is not injective

Let `a, d ∈ K[t]` be nonconstant polynomials over an algebraically closed field `K` of
characteristic zero, and let `Φ(u, v, w) = (a(u) a(v), a(w) d(u), d(v) d(w))` (`gens a d`, the
three components as polynomials in three variables). For diagonal blocks `diag(a(t), d(t))` the
original local equation `A₁₂(u) A₁₃(v) A₂₃(w) = A₂₃(z) A₁₃(y) A₁₂(x)` reads
`Φ(u, v, w) = Φ(x, y, z)`.

`exists_second_solution`: for every nonzero polynomial `D` in three variables there are points
`pt, q ∈ K³` with `D(pt) ≠ 0`, `Φ(q) = Φ(pt)` and `q₀ ≠ pt₀`. So `Φ` is not injective on any
principal open set.

Proof.

1. *Degrees* (`degree_aeval_gens`). For a monomial order, the degree of the `i`-th component of
   `Φ` is `(p, p, 0)`, `(q, 0, p)`, `(0, q, q)` (`p = deg a`, `q = deg d`). These three vectors
   are linearly independent, so the monomials `Φ₀^i Φ₁^j Φ₂^k` have pairwise distinct degrees,
   and a sum of nonzero polynomials with pairwise distinct degrees is nonzero with the degree of
   one of its terms (`sum_ne_zero_of_degree_injOn`). Hence for `G ≠ 0` the polynomial `G(Φ)` is
   nonzero and its degree is an `ℕ`-combination `expo p q n` of the three vectors. So the
   components of `Φ` are algebraically independent (`algebraicIndependent_gens`), and
   `x · G₂(Φ) = G₁(Φ)` is impossible (`X_mul_aeval_gens_ne`): the first coordinates would give
   `(p + q) s = 1` for an integer `s`.
2. *A conjugate point* (`exists_conjugate`). Let `L` be an algebraically closed field with a
   transcendence basis `(x, y, z)` over `K`, and `E = K(Φ(x, y, z)) ⊆ L`. By step 1 and the
   count of transcendence degrees, `L` is algebraic over `E`, hence Galois over `E`
   (characteristic zero), and `x ∉ E`. So an `E`-automorphism `σ` of `L` moves `x`, and
   `(σ x, σ y, σ z)` is a second solution of `Φ(u, v, w) = Φ(x, y, z)` in `L`.
3. *Transfer to `K`* (`eq_of_forall_eq`). If `Φ(q) = Φ(pt)` forced `q₀ = pt₀` at all points
   `pt, q ∈ K³` with `D(pt) ≠ 0`, the polynomial `D(x) (u₀ - x₀)` would vanish on the zero set of
   the ideal `⟨Φᵢ(u) - Φᵢ(x)⟩`, so a power of it would lie in the ideal (Nullstellensatz), and
   the same implication would hold over `L`. This contradicts step 2.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass3.Diagonal

open MvPolynomial

variable {K : Type*} [Field K]

section Degree

variable {σ : Type*} (m : MonomialOrder σ)

/-- A finite nonempty sum of nonzero polynomials with pairwise distinct degrees is nonzero, and
its degree is the degree of one of the terms. -/
theorem sum_ne_zero_of_degree_injOn {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ K)
    (hf : ∀ i ∈ s, f i ≠ 0) (hinj : Set.InjOn (fun i ↦ m.degree (f i)) s) (hs : s.Nonempty) :
    ∑ i ∈ s, f i ≠ 0 ∧ ∃ i ∈ s, m.degree (∑ i ∈ s, f i) = m.degree (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs (by simp)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.sum_empty, add_zero]
      exact ⟨hf j (by simp), j, by simp, rfl⟩
    · obtain ⟨-, i, hi, hdeg⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (hinj.mono (by simp)) hne
      have hne' : m.degree (f j) ≠ m.degree (∑ i ∈ s, f i) := by
        rw [hdeg]
        intro h
        have e : j = i := hinj (Finset.mem_coe.mpr (Finset.mem_insert_self j s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) h
        exact hj (e ▸ hi)
      have hsum := m.degree_add_of_ne hne'
      refine ⟨fun h ↦ hne' ?_, ?_⟩
      · rw [eq_neg_of_add_eq_zero_left h, m.degree_neg]
      · rcases le_total (m.toSyn (m.degree (f j))) (m.toSyn (m.degree (∑ i ∈ s, f i))) with h | h
        · refine ⟨i, Finset.mem_insert_of_mem hi, ?_⟩
          rw [sup_eq_right.mpr h] at hsum
          rw [m.toSyn.injective hsum, hdeg]
        · refine ⟨j, Finset.mem_insert_self j s, ?_⟩
          rw [sup_eq_left.mpr h] at hsum
          exact m.toSyn.injective hsum

/-- `a(X_i)` as a sum of monomials. -/
theorem aeval_X_eq_sum (i : σ) (a : Polynomial K) :
    Polynomial.aeval (X i : MvPolynomial σ K) a =
      ∑ k ∈ Finset.range (a.natDegree + 1), monomial (Finsupp.single i k) (a.coeff k) := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← C_mul_X_pow_eq_monomial, smul_eq_C_mul]

/-- For every monomial order, `a(X_i)` has degree `deg a` in the variable `i`. -/
theorem degree_aeval_X (i : σ) {a : Polynomial K} (ha : a ≠ 0) :
    Polynomial.aeval (X i : MvPolynomial σ K) a ≠ 0 ∧
      m.degree (Polynomial.aeval (X i : MvPolynomial σ K) a) = Finsupp.single i a.natDegree := by
  classical
  have hc : (Polynomial.aeval (X i : MvPolynomial σ K) a).coeff (Finsupp.single i a.natDegree) =
      a.leadingCoeff := by
    rw [aeval_X_eq_sum, coeff_sum]
    simp only [coeff_monomial, (Finsupp.single_injective i).eq_iff]
    rw [Finset.sum_ite_eq' (Finset.range (a.natDegree + 1)) a.natDegree]
    simp
  have hc0 : (Polynomial.aeval (X i : MvPolynomial σ K) a).coeff
      (Finsupp.single i a.natDegree) ≠ 0 := by
    rw [hc]
    exact Polynomial.leadingCoeff_ne_zero.mpr ha
  refine ⟨fun h ↦ hc0 (by rw [h]; rfl),
    m.toSyn.injective (le_antisymm ?_ (m.le_degree (mem_support_iff.mpr hc0)))⟩
  rw [aeval_X_eq_sum]
  refine le_trans m.degree_sum_le (Finset.sup_le fun k hk ↦ ?_)
  refine le_trans (m.degree_monomial_le _) ?_
  have hk' : k ≤ a.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have e : Finsupp.single i a.natDegree =
      Finsupp.single i k + Finsupp.single i (a.natDegree - k) := by
    rw [← Finsupp.single_add, Nat.add_sub_cancel' hk']
  rw [e, map_add]
  exact m.le_add_right _ _

end Degree

section Gens

/-- The components of `Φ(u, v, w) = (a(u) a(v), a(w) d(u), d(v) d(w))` as polynomials in the
three labels. -/
noncomputable def gens (a d : Polynomial K) : Fin 3 → MvPolynomial (Fin 3) K :=
  ![Polynomial.aeval (X 0) a * Polynomial.aeval (X 1) a,
    Polynomial.aeval (X 2) a * Polynomial.aeval (X 0) d,
    Polynomial.aeval (X 1) d * Polynomial.aeval (X 2) d]

/-- The components of `Φ` at a point of a `K`-algebra. -/
theorem aeval_gens {S : Type*} [CommRing S] [Algebra K S] (a d : Polynomial K) (pt : Fin 3 → S) :
    (fun i ↦ aeval pt (gens a d i)) =
      ![Polynomial.aeval (pt 0) a * Polynomial.aeval (pt 1) a,
        Polynomial.aeval (pt 2) a * Polynomial.aeval (pt 0) d,
        Polynomial.aeval (pt 1) d * Polynomial.aeval (pt 2) d] := by
  have h : ∀ (j : Fin 3) (r : Polynomial K),
      aeval pt (Polynomial.aeval (X j : MvPolynomial (Fin 3) K) r) = Polynomial.aeval (pt j) r :=
    fun j r ↦ by rw [← Polynomial.aeval_algHom_apply, aeval_X]
  funext i
  fin_cases i <;> simp [gens, h]

/-- The exponent vector `n₀ (p, p, 0) + n₁ (q, 0, p) + n₂ (0, q, q)`. -/
noncomputable def expo (p q : ℕ) (n : Fin 3 →₀ ℕ) : Fin 3 →₀ ℕ :=
  n 0 • (Finsupp.single 0 p + Finsupp.single 1 p) +
    n 1 • (Finsupp.single 2 p + Finsupp.single 0 q) +
    n 2 • (Finsupp.single 1 q + Finsupp.single 2 q)

theorem expo_zero (p q : ℕ) (n : Fin 3 →₀ ℕ) : expo p q n 0 = n 0 * p + n 1 * q := by
  simp [expo]

theorem expo_one (p q : ℕ) (n : Fin 3 →₀ ℕ) : expo p q n 1 = n 0 * p + n 2 * q := by
  simp [expo]

theorem expo_two (p q : ℕ) (n : Fin 3 →₀ ℕ) : expo p q n 2 = n 1 * p + n 2 * q := by
  simp [expo]

theorem expo_injective {p q : ℕ} (hp : 0 < p) (hq : 0 < q) : Function.Injective (expo p q) := by
  intro n n' h
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  have h2 := DFunLike.congr_fun h 2
  rw [expo_zero, expo_zero] at h0
  rw [expo_one, expo_one] at h1
  rw [expo_two, expo_two] at h2
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hpq : (p : ℤ) + q ≠ 0 := by positivity
  have z0 : (n 0 : ℤ) * p + n 1 * q = n' 0 * p + n' 1 * q := by exact_mod_cast h0
  have z1 : (n 0 : ℤ) * p + n 2 * q = n' 0 * p + n' 2 * q := by exact_mod_cast h1
  have z2 : (n 1 : ℤ) * p + n 2 * q = n' 1 * p + n' 2 * q := by exact_mod_cast h2
  have e12 : ((n 1 : ℤ) - n' 1) - (n 2 - n' 2) = 0 := by
    have : (q : ℤ) * (((n 1 : ℤ) - n' 1) - (n 2 - n' 2)) = 0 := by linear_combination z0 - z1
    exact (mul_eq_zero.mp this).resolve_left hq'
  have e1 : (n 1 : ℤ) - n' 1 = 0 := by
    have : ((p : ℤ) + q) * ((n 1 : ℤ) - n' 1) = 0 := by linear_combination z2 + q * e12
    exact (mul_eq_zero.mp this).resolve_left hpq
  have e0 : (n 0 : ℤ) - n' 0 = 0 := by
    have : (p : ℤ) * ((n 0 : ℤ) - n' 0) = 0 := by linear_combination z0 - q * e1
    exact (mul_eq_zero.mp this).resolve_left hp'
  ext i
  fin_cases i
  · exact_mod_cast sub_eq_zero.mp e0
  · exact_mod_cast sub_eq_zero.mp e1
  · have : (n 2 : ℤ) = n' 2 := by linear_combination e1 - e12
    exact_mod_cast this

variable {a d : Polynomial K}

theorem gens_ne_zero (ha : a ≠ 0) (hd : d ≠ 0) (i : Fin 3) : gens a d i ≠ 0 := by
  have h := fun (j : Fin 3) ↦ (degree_aeval_X (K := K) MonomialOrder.lex j ha).1
  have h' := fun (j : Fin 3) ↦ (degree_aeval_X (K := K) MonomialOrder.lex j hd).1
  fin_cases i <;> simp [gens, h, h']

variable (m : MonomialOrder (Fin 3))

theorem degree_gens (ha : a ≠ 0) (hd : d ≠ 0) :
    m.degree (gens a d 0) = Finsupp.single 0 a.natDegree + Finsupp.single 1 a.natDegree ∧
    m.degree (gens a d 1) = Finsupp.single 2 a.natDegree + Finsupp.single 0 d.natDegree ∧
    m.degree (gens a d 2) = Finsupp.single 1 d.natDegree + Finsupp.single 2 d.natDegree := by
  have h := fun (j : Fin 3) ↦ degree_aeval_X (K := K) m j ha
  have h' := fun (j : Fin 3) ↦ degree_aeval_X (K := K) m j hd
  refine ⟨?_, ?_, ?_⟩
  · show m.degree (Polynomial.aeval (X 0) a * Polynomial.aeval (X 1) a) = _
    rw [m.degree_mul (h 0).1 (h 1).1, (h 0).2, (h 1).2]
  · show m.degree (Polynomial.aeval (X 2) a * Polynomial.aeval (X 0) d) = _
    rw [m.degree_mul (h 2).1 (h' 0).1, (h 2).2, (h' 0).2]
  · show m.degree (Polynomial.aeval (X 1) d * Polynomial.aeval (X 2) d) = _
    rw [m.degree_mul (h' 1).1 (h' 2).1, (h' 1).2, (h' 2).2]

/-- A monomial in the components of `Φ` is nonzero of degree `expo p q n`. -/
theorem degree_term (ha : a ≠ 0) (hd : d ≠ 0) (n : Fin 3 →₀ ℕ) {c : K} (hc : c ≠ 0) :
    C c * ∏ i, gens a d i ^ n i ≠ 0 ∧
      m.degree (C c * ∏ i, gens a d i ^ n i) = expo a.natDegree d.natDegree n := by
  have hg := gens_ne_zero ha hd
  obtain ⟨d0, d1, d2⟩ := degree_gens m ha hd
  have hC : (C c : MvPolynomial (Fin 3) K) ≠ 0 := by simpa using hc
  have hP : ∏ i, gens a d i ^ n i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hg i)
  refine ⟨mul_ne_zero hC hP, ?_⟩
  rw [m.degree_mul hC hP, m.degree_C, zero_add,
    m.degree_prod fun i _ ↦ pow_ne_zero _ (hg i), Fin.sum_univ_three]
  simp only [m.degree_pow, d0, d1, d2, expo]

/-- For `G ≠ 0` the polynomial `G(Φ)` is nonzero and its degree is some `expo p q n`. -/
theorem degree_aeval_gens (hp : 0 < a.natDegree) (hq : 0 < d.natDegree)
    {G : MvPolynomial (Fin 3) K} (hG : G ≠ 0) :
    aeval (gens a d) G ≠ 0 ∧
      ∃ n, m.degree (aeval (gens a d) G) = expo a.natDegree d.natDegree n := by
  have ha : a ≠ 0 := fun h ↦ by simp [h] at hp
  have hd : d ≠ 0 := fun h ↦ by simp [h] at hq
  rw [aeval_def, eval₂_eq', algebraMap_eq]
  have hterm := fun (n : Fin 3 →₀ ℕ) (hn : n ∈ G.support) ↦
    degree_term m ha hd n (mem_support_iff.mp hn)
  obtain ⟨h0, n, hnG, hn⟩ := sum_ne_zero_of_degree_injOn m G.support
    (fun n ↦ C (G.coeff n) * ∏ i, gens a d i ^ n i) (fun n hn ↦ (hterm n hn).1)
    (fun n hn n' hn' h ↦ expo_injective hp hq (by
      rw [← (hterm n hn).2, ← (hterm n' hn').2]
      exact h))
    (support_nonempty.mpr hG)
  exact ⟨h0, n, hn.trans (hterm n hnG).2⟩

/-- The components of `Φ` are algebraically independent. -/
theorem algebraicIndependent_gens (hp : 0 < a.natDegree) (hq : 0 < d.natDegree) :
    AlgebraicIndependent K (gens a d) := by
  rw [algebraicIndependent_iff]
  intro G hG
  by_contra h
  exact (degree_aeval_gens MonomialOrder.lex hp hq h).1 hG

/-- **`x` is not a rational function of `Φ(x, y, z)`.** -/
theorem X_mul_aeval_gens_ne (hp : 0 < a.natDegree) (hq : 0 < d.natDegree)
    (G₁ G₂ : MvPolynomial (Fin 3) K) (h2 : aeval (gens a d) G₂ ≠ 0) :
    X 0 * aeval (gens a d) G₂ ≠ aeval (gens a d) G₁ := by
  intro h
  set m : MonomialOrder (Fin 3) := MonomialOrder.lex
  have hG₂ : G₂ ≠ 0 := fun h0 ↦ h2 (by rw [h0, map_zero])
  have hG₁ : G₁ ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at h
    exact mul_ne_zero (X_ne_zero 0) h2 h
  obtain ⟨-, n₁, e₁⟩ := degree_aeval_gens m hp hq hG₁
  obtain ⟨-, n₂, e₂⟩ := degree_aeval_gens m hp hq hG₂
  have e := congrArg m.degree h
  rw [m.degree_mul (X_ne_zero 0) h2, m.degree_X, e₁, e₂] at e
  have h0 := DFunLike.congr_fun e 0
  have h1 := DFunLike.congr_fun e 1
  have h2 := DFunLike.congr_fun e 2
  simp only [Finsupp.add_apply, expo_zero, expo_one, expo_two] at h0 h1 h2
  simp only [Finsupp.single_apply] at h0 h1 h2
  norm_num at h0 h1 h2
  set p := a.natDegree
  set q := d.natDegree
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have z0 : (1 : ℤ) + (n₂ 0 * p + n₂ 1 * q) = n₁ 0 * p + n₁ 1 * q := by exact_mod_cast h0
  have z1 : (n₂ 0 : ℤ) * p + n₂ 2 * q = n₁ 0 * p + n₁ 2 * q := by exact_mod_cast h1
  have z2 : (n₂ 1 : ℤ) * p + n₂ 2 * q = n₁ 1 * p + n₁ 2 * q := by exact_mod_cast h2
  have e01 : ((n₁ 0 : ℤ) - n₂ 0) - (n₁ 1 - n₂ 1) = 0 := by
    have : (p : ℤ) * (((n₁ 0 : ℤ) - n₂ 0) - (n₁ 1 - n₂ 1)) = 0 := by linear_combination z2 - z1
    exact (mul_eq_zero.mp this).resolve_left hp'
  have hdvd : ((p : ℤ) + q) ∣ 1 :=
    Dvd.intro ((n₁ 0 : ℤ) - n₂ 0) (by linear_combination q * e01 - z0)
  have hle := Int.le_of_dvd one_pos hdvd
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hp
  have hq1 : (1 : ℤ) ≤ q := by exact_mod_cast hq
  linarith

end Gens

section Conjugate

variable [CharZero K] {a d : Polynomial K}

/-- **A conjugate solution.** Let `L` be an algebraically closed field with a transcendence
basis `xs = (x, y, z)` over `K` (characteristic zero) and let `a, d` be nonconstant. Then
`Φ(u) = Φ(xs)` has a solution `us ∈ L³` with `us₀ ≠ x`: the image of `xs` under an automorphism
of `L` over `K(Φ(xs))` that moves `x`. -/
theorem exists_conjugate {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L]
    (hp : 0 < a.natDegree) (hq : 0 < d.natDegree) (xs : Fin 3 → L)
    (hxs : IsTranscendenceBasis K xs) :
    ∃ us : Fin 3 → L, us 0 ≠ xs 0 ∧ ∀ i, aeval us (gens a d i) = aeval xs (gens a d i) := by
  set ys : Fin 3 → L := fun i ↦ aeval xs (gens a d i) with hys
  have hyI : AlgebraicIndependent K ys :=
    hxs.1.aeval_of_algebraicIndependent (algebraicIndependent_gens hp hq)
  have hyB : IsTranscendenceBasis K ys :=
    hyI.isTranscendenceBasis_of_lift_trdeg_le_of_finite hxs.lift_cardinalMk_eq_trdeg.ge
  let E : IntermediateField K L := IntermediateField.adjoin K (Set.range ys)
  have halg : Algebra.IsAlgebraic E L := hyB.isAlgebraic_field
  have hcl : IsAlgClosure E L := ⟨inferInstance, halg⟩
  have hchar : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have hgal : IsGalois E L := inferInstance
  have hcomp : ∀ G : MvPolynomial (Fin 3) K, aeval ys G = aeval xs (aeval (gens a d) G) :=
    fun G ↦ by rw [← AlgHom.comp_apply, comp_aeval]
  have hinj : Function.Injective (aeval xs : MvPolynomial (Fin 3) K →ₐ[K] L) := hxs.1
  have hx : xs 0 ∉ Set.range (algebraMap E L) := by
    rintro ⟨e, he⟩
    have hmem : xs 0 ∈ E := he ▸ e.2
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_range_iff K ys (xs 0)).mp hmem
    have hx0 : xs 0 ≠ 0 := by
      intro h0
      have e0 : aeval xs (X 0 : MvPolynomial (Fin 3) K) =
          aeval xs (0 : MvPolynomial (Fin 3) K) := by
        rw [aeval_X, h0, map_zero]
      exact X_ne_zero 0 (hinj e0)
    have hs : aeval (gens a d) s ≠ 0 := by
      intro h0
      rw [hcomp s, h0, map_zero, div_zero] at hrs
      exact hx0 hrs
    have hs' : aeval ys s ≠ 0 := by
      rw [hcomp]
      exact fun h0 ↦ hs (hinj (by rw [h0, map_zero]))
    refine X_mul_aeval_gens_ne hp hq r s hs (hinj ?_)
    rw [map_mul, aeval_X, ← hcomp, ← hcomp, hrs, div_mul_cancel₀ _ hs']
  rw [InfiniteGalois.mem_range_algebraMap_iff_fixed, not_forall] at hx
  obtain ⟨f, hf⟩ := hx
  refine ⟨fun i ↦ f (xs i), hf, fun i ↦ ?_⟩
  have h1 : aeval (fun i ↦ f (xs i)) (gens a d i) = f (aeval xs (gens a d i)) :=
    (AlgHom.congr_fun
      (comp_aeval (R := K) xs ((f.restrictScalars K : L ≃ₐ[K] L) : L →ₐ[K] L)) (gens a d i)).symm
  rw [h1]
  have hmem : ys i ∈ E := IntermediateField.subset_adjoin K _ ⟨i, rfl⟩
  exact f.commutes ⟨ys i, hmem⟩

end Conjugate

section Transfer

/-- **Transfer by the Nullstellensatz.** Let `K` be algebraically closed, `g = (g₀, g₁, g₂)`
polynomials in three variables and `D` a polynomial such that `g(q) = g(pt)` forces `q₀ = pt₀`
at all points `pt, q ∈ K³` with `D(pt) ≠ 0`. Then the same holds for points of every field
extension `L` of `K`. -/
theorem eq_of_forall_eq [IsAlgClosed K] (D : MvPolynomial (Fin 3) K)
    (g : Fin 3 → MvPolynomial (Fin 3) K)
    (h : ∀ pt q : Fin 3 → K, eval pt D ≠ 0 → (∀ i, eval q (g i) = eval pt (g i)) → q 0 = pt 0)
    {L : Type*} [Field L] [Algebra K L] (xs us : Fin 3 → L) (hD : aeval xs D ≠ 0)
    (he : ∀ i, aeval us (g i) = aeval xs (g i)) : us 0 = xs 0 := by
  set J : Ideal (MvPolynomial (Fin 3 ⊕ Fin 3) K) :=
    Ideal.span (Set.range fun i ↦ rename Sum.inr (g i) - rename Sum.inl (g i)) with hJ
  set H : MvPolynomial (Fin 3 ⊕ Fin 3) K :=
    rename Sum.inl D * (X (Sum.inr 0) - X (Sum.inl 0)) with hH
  have hmem : H ∈ vanishingIdeal K (zeroLocus K J) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    have hx' : ∀ i, eval (x ∘ Sum.inr) (g i) = eval (x ∘ Sum.inl) (g i) := by
      intro i
      have e := hx _ (Ideal.subset_span ⟨i, rfl⟩)
      rw [map_sub, aeval_rename, aeval_rename, sub_eq_zero] at e
      exact e
    rw [hH, map_mul, map_sub, aeval_rename, aeval_X, aeval_X]
    by_cases hD0 : eval (x ∘ Sum.inl) D = 0
    · rw [aeval_eq_eval, hD0, zero_mul]
    · have e := h _ _ hD0 hx'
      simp only [Function.comp_apply] at e
      rw [e, sub_self, mul_zero]
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  obtain ⟨N, hN⟩ := hmem
  set ψ : MvPolynomial (Fin 3 ⊕ Fin 3) K →ₐ[K] L := aeval (Sum.elim xs us) with hψ
  have hker : ∀ p ∈ J, ψ p = 0 := by
    intro p hp
    refine Submodule.span_induction ?_ (map_zero ψ) (fun p q _ _ hp hq ↦ ?_)
      (fun c p _ hp ↦ ?_) hp
    · rintro _ ⟨i, rfl⟩
      rw [hψ, map_sub, aeval_rename, aeval_rename, Sum.elim_comp_inr, Sum.elim_comp_inl, he i,
        sub_self]
    · rw [map_add, hp, hq, add_zero]
    · rw [smul_eq_mul, map_mul, hp, mul_zero]
  have h0 : ψ H ^ N = 0 := by
    rw [← map_pow]
    exact hker _ hN
  have h1 : ψ H = 0 := eq_zero_of_pow_eq_zero h0
  rw [hH, hψ, map_mul, map_sub, aeval_rename, aeval_X, aeval_X, Sum.elim_comp_inl, Sum.elim_inr,
    Sum.elim_inl] at h1
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd h hD
  · exact sub_eq_zero.mp h

end Transfer

section Main

variable [IsAlgClosed K] [CharZero K] {a d : Polynomial K}

/-- **`Φ` is not injective on any principal open set.** For nonconstant `a, d` over an
algebraically closed field of characteristic zero and every nonzero polynomial `D` there are
`pt, q ∈ K³` with `D(pt) ≠ 0`, `Φ(q) = Φ(pt)` and `q₀ ≠ pt₀`. -/
theorem exists_second_solution (hp : 0 < a.natDegree) (hq : 0 < d.natDegree)
    {D : MvPolynomial (Fin 3) K} (hD : D ≠ 0) :
    ∃ pt q : Fin 3 → K, eval pt D ≠ 0 ∧
      (∀ i, eval q (gens a d i) = eval pt (gens a d i)) ∧ q 0 ≠ pt 0 := by
  by_contra hcon
  have hcon' : ∀ pt q : Fin 3 → K, eval pt D ≠ 0 →
      (∀ i, eval q (gens a d i) = eval pt (gens a d i)) → q 0 = pt 0 :=
    fun pt q h1 h2 ↦ by_contra fun h3 ↦ hcon ⟨pt, q, h1, h2, h3⟩
  have halg : Algebra.IsAlgebraic (MvPolynomial (Fin 3) K)
      (AlgebraicClosure (FractionRing (MvPolynomial (Fin 3) K))) :=
    (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing (MvPolynomial (Fin 3) K))).mpr
      inferInstance
  have hfaith : FaithfulSMul (MvPolynomial (Fin 3) K)
      (AlgebraicClosure (FractionRing (MvPolynomial (Fin 3) K))) := by
    rw [faithfulSMul_iff_algebraMap_injective,
      IsScalarTower.algebraMap_eq (MvPolynomial (Fin 3) K)
        (FractionRing (MvPolynomial (Fin 3) K))
        (AlgebraicClosure (FractionRing (MvPolynomial (Fin 3) K)))]
    exact (algebraMap (FractionRing (MvPolynomial (Fin 3) K))
      (AlgebraicClosure (FractionRing (MvPolynomial (Fin 3) K)))).injective.comp
      (IsFractionRing.injective _ _)
  have hB : IsTranscendenceBasis K
      (algebraMap (MvPolynomial (Fin 3) K)
        (AlgebraicClosure (FractionRing (MvPolynomial (Fin 3) K))) ∘ X) :=
    (IsTranscendenceBasis.mvPolynomial (Fin 3) K).algebraMap_comp
  obtain ⟨us, hne, hus⟩ := exists_conjugate hp hq _ hB
  refine hne (eq_of_forall_eq D (gens a d) hcon' _ us (fun h0 ↦ hD (hB.1 ?_)) hus)
  rw [h0, map_zero]

end Main

end IntegrableSystems.Simplex.GaugeClass3.Diagonal
