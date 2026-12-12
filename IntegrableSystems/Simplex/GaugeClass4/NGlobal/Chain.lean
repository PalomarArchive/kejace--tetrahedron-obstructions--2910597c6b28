module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.NoncommRing

/-!
# Chain gauges of ordered products of supported matrices

A general framework for the global gauge lemma of the N-simplex matrix product. Coordinates are
a finite type `ι`; a list `L` of labels `e : E` carries supports `supp e : ι → Prop`, and a tuple
`a : E → Matrix ι ι K` of matrices, each the identity outside its support (`SuppOn`), has the
ordered product `lprod L a`.

* `Chain supp L a b G₀ G₁`: the tuple `b` is obtained from `a` by inserting diagonal matrices
  between consecutive factors: there are invertible diagonals `G₀ = H₀, H₁, …, Hₙ = G₁` with
  `H_{k-1} b_k = a_k H_k` and `H_{k-1}, H_k` equal outside the support of the `k`-th factor. Then
  `G₀ · ∏ b = ∏ a · G₁` (`chain_prod`). Chains compose (`chain_trans`), concatenate
  (`chain_append`), and a diagonal can be absorbed into a tuple from either end
  (`absorbL`, `absorbR`).
* `diag_of_tail` (**diagonality**): if `Z D ∏ T s = ∏ T s'` where `D` is supported on a set `X`
  of coordinates, `Z` on a set disjoint from `X`, each coordinate of `X` is met by at most one
  factor of `T`, each factor meets at most one coordinate of `X`, and at those meetings the entry
  of the factor and of its inverse are nonzero, then `D` is diagonal.
* `chainLemma_append` (**peeling**): if the chain lemma (`ChainLemma`: equal products imply a chain
  with trivial endpoints) holds for a head list `H` and a tail list `T`, and the coordinates met by
  `H` satisfy the hypotheses of `diag_of_tail` relative to `T`, then it holds for `H ++ T`.
  This is the "merge strings and apply uniqueness repeatedly" mechanism of
  Kashaev–Korepanov–Sergeev (solv-int/9801015, §2.1).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass4.NGlobal

open Matrix

set_option linter.unusedSectionVars false

variable {ι E K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-! ### Supported matrices -/

/-- `M` is the identity outside `S × S`: its rows and columns at coordinates outside `S` are those
of the identity matrix. -/
def SuppOn (S : ι → Prop) (M : Matrix ι ι K) : Prop :=
  ∀ c, ¬ S c → (∀ j, M c j = (1 : Matrix ι ι K) c j) ∧ ∀ i, M i c = (1 : Matrix ι ι K) i c

variable {S T : ι → Prop} {A B M : Matrix ι ι K}

theorem SuppOn.mono (h : SuppOn S M) (hST : ∀ c, S c → T c) : SuppOn T M :=
  fun c hc ↦ h c fun hs ↦ hc (hST c hs)

theorem suppOn_one : SuppOn S (1 : Matrix ι ι K) := fun _ _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem SuppOn.mul_apply_left (h : SuppOn S M) {c : ι} (hc : ¬ S c) (N : Matrix ι ι K)
    (j : ι) : (M * N) c j = N c j := by
  simp [Matrix.mul_apply, (h c hc).1, Matrix.one_apply]

theorem SuppOn.mul_apply_right (h : SuppOn S M) {c : ι} (hc : ¬ S c) (N : Matrix ι ι K)
    (i : ι) : (N * M) i c = N i c := by
  simp [Matrix.mul_apply, (h c hc).2, Matrix.one_apply]

theorem SuppOn.mul (hA : SuppOn S A) (hB : SuppOn S B) : SuppOn S (A * B) := fun c hc ↦
  ⟨fun j ↦ by rw [hA.mul_apply_left hc, (hB c hc).1], fun i ↦ by
    rw [hB.mul_apply_right hc, (hA c hc).2]⟩

theorem SuppOn.inv (h : SuppOn S A) (hd : A.det ≠ 0) : SuppOn S A⁻¹ := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hd
  intro c hc
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · have := congrFun (congrFun (Matrix.mul_nonsing_inv A hu) c) j
    rwa [h.mul_apply_left hc] at this
  · have := congrFun (congrFun (Matrix.nonsing_inv_mul A hu) i) c
    rwa [h.mul_apply_right hc] at this

/-- Matrices supported on disjoint sets commute. -/
theorem SuppOn.commute (hA : SuppOn S A) (hB : SuppOn T B) (hST : ∀ c, S c → T c → False) :
    A * B = B * A := by
  have key : ∀ {S T : ι → Prop} {A B : Matrix ι ι K}, SuppOn S A → SuppOn T B →
      (∀ c, S c → T c → False) → (A - 1) * (B - 1) = 0 := by
    intro S T A B hA hB hST
    ext i j
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : S k
    · have : (B - 1) k j = 0 := by
        rw [Matrix.sub_apply, (hB k fun h ↦ hST k hk h).1 j, sub_self]
      rw [this, mul_zero]
    · have : (A - 1) i k = 0 := by
        rw [Matrix.sub_apply, (hA k hk).2 i, sub_self]
      rw [this, zero_mul]
  have h₁ := key hA hB hST
  have h₂ := key hB hA fun c h h' ↦ hST c h' h
  have e₁ : A * B = (A - 1) * (B - 1) + A + B - 1 := by noncomm_ring
  have e₂ : B * A = (B - 1) * (A - 1) + A + B - 1 := by noncomm_ring
  rw [e₁, e₂, h₁, h₂]

/-! ### Diagonal matrices of units -/

/-- The diagonal matrix of a unit-valued function. -/
def dg (u : ι → Kˣ) : Matrix ι ι K := diagonal fun i ↦ (u i : K)

theorem dg_mul (u v : ι → Kˣ) : dg u * dg v = dg (u * v) := by
  simp [dg, diagonal_mul_diagonal]

theorem dg_one : dg (1 : ι → Kˣ) = 1 := by
  simp [dg]

theorem dg_comm (u v : ι → Kˣ) : dg u * dg v = dg v * dg u := by
  rw [dg_mul, dg_mul, mul_comm]

theorem dg_inv_mul (u : ι → Kˣ) : dg u⁻¹ * dg u = 1 := by
  rw [dg_mul, inv_mul_cancel, dg_one]

theorem dg_mul_inv (u : ι → Kˣ) : dg u * dg u⁻¹ = 1 := by
  rw [dg_mul, mul_inv_cancel, dg_one]

theorem det_dg_ne_zero (u : ι → Kˣ) : (dg u).det ≠ 0 := by
  rw [dg, det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (u i).ne_zero

theorem sandwich_apply (u v : ι → Kˣ) (M : Matrix ι ι K) (i j : ι) :
    (dg u * M * dg v) i j = u i * M i j * v j := by
  simp [dg, diagonal_mul, mul_diagonal]

theorem mul_dg_apply (v : ι → Kˣ) (M : Matrix ι ι K) (i j : ι) :
    (M * dg v) i j = M i j * v j := by
  simp [dg, mul_diagonal]

theorem suppOn_dg {u : ι → Kˣ} (hu : ∀ c, ¬ S c → u c = 1) : SuppOn S (dg u) := by
  intro c hc
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · by_cases h : c = j
    · subst h; simp [dg, hu c hc]
    · simp [dg, h, Matrix.one_apply_ne h]
  · by_cases h : i = c
    · subst h; simp [dg, hu i hc]
    · simp [dg, h, Matrix.one_apply_ne h]

theorem suppOn_sandwich {u v : ι → Kˣ} (hM : SuppOn S M)
    (huv : ∀ c, ¬ S c → (u c : K) * v c = 1) : SuppOn S (dg u * M * dg v) := by
  intro c hc
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · rw [sandwich_apply, (hM c hc).1 j]
    by_cases h : c = j
    · subst h; simp [huv c hc]
    · simp [Matrix.one_apply_ne h]
  · rw [sandwich_apply, (hM c hc).2 i]
    by_cases h : i = c
    · subst h; simp [huv i hc]
    · simp [Matrix.one_apply_ne h]

/-! ### Ordered products -/

/-- The coordinates met by some factor of the list. -/
def Touched (supp : E → ι → Prop) (L : List E) (c : ι) : Prop := ∃ e ∈ L, supp e c

/-- The ordered product of a tuple along a list. -/
def lprod (L : List E) (a : E → Matrix ι ι K) : Matrix ι ι K := (L.map a).prod

@[simp] theorem lprod_nil (a : E → Matrix ι ι K) : lprod [] a = 1 := rfl

@[simp] theorem lprod_cons (e : E) (L : List E) (a : E → Matrix ι ι K) :
    lprod (e :: L) a = a e * lprod L a := by
  simp [lprod]

theorem lprod_append (L₁ L₂ : List E) (a : E → Matrix ι ι K) :
    lprod (L₁ ++ L₂) a = lprod L₁ a * lprod L₂ a := by
  simp [lprod]

variable {supp : E → ι → Prop}

theorem suppOn_lprod {a : E → Matrix ι ι K} :
    ∀ {L : List E}, (∀ e ∈ L, SuppOn (supp e) (a e)) → SuppOn (Touched supp L) (lprod L a)
  | [], _ => suppOn_one
  | e :: L, h => by
    rw [lprod_cons]
    refine SuppOn.mul ((h e List.mem_cons_self).mono fun c hc ↦ ⟨e, List.mem_cons_self, hc⟩)
      ((suppOn_lprod fun f hf ↦ h f (List.mem_cons_of_mem e hf)).mono ?_)
    rintro c ⟨f, hf, hfc⟩
    exact ⟨f, List.mem_cons_of_mem e hf, hfc⟩

theorem det_lprod_ne_zero {a : E → Matrix ι ι K} :
    ∀ {L : List E}, (∀ e ∈ L, (a e).det ≠ 0) → (lprod L a).det ≠ 0
  | [], _ => by simp
  | e :: L, h => by
    rw [lprod_cons, det_mul]
    exact mul_ne_zero (h e List.mem_cons_self)
      (det_lprod_ne_zero fun f hf ↦ h f (List.mem_cons_of_mem e hf))

variable (supp) in
/-- Every factor along the list is supported and invertible. -/
def GoodOn (L : List E) (a : E → Matrix ι ι K) : Prop :=
  ∀ e ∈ L, SuppOn (supp e) (a e) ∧ (a e).det ≠ 0

theorem goodOn_append {L₁ L₂ : List E} {a : E → Matrix ι ι K} :
    GoodOn supp (L₁ ++ L₂) a ↔ GoodOn supp L₁ a ∧ GoodOn supp L₂ a := by
  simp only [GoodOn, List.mem_append]
  constructor
  · intro h
    exact ⟨fun e he ↦ h e (Or.inl he), fun e he ↦ h e (Or.inr he)⟩
  · rintro ⟨h₁, h₂⟩ e (he | he)
    exacts [h₁ e he, h₂ e he]

theorem GoodOn.of_cons {e : E} {L : List E} {a : E → Matrix ι ι K} (h : GoodOn supp (e :: L) a) :
    GoodOn supp L a := fun f hf ↦ h f (List.mem_cons_of_mem e hf)

/-! ### Chains -/

variable (supp) in
/-- `b` is obtained from `a` by a chain of diagonal insertions from `G₀` to `G₁`: there is a
diagonal `G` with `G₀` and `G` equal off the support of the first factor, `G₀ b₁ = a₁ G`, and a
chain from `G` along the rest. -/
def Chain : List E → (E → Matrix ι ι K) → (E → Matrix ι ι K) → (ι → Kˣ) → (ι → Kˣ) → Prop
  | [], _, _, G₀, G₁ => G₀ = G₁
  | e :: L, a, b, G₀, G₂ => ∃ G₁ : ι → Kˣ, (∀ c, ¬ supp e c → G₀ c = G₁ c) ∧
      dg G₀ * b e = a e * dg G₁ ∧ Chain L a b G₁ G₂

variable {a b c' : E → Matrix ι ι K}

theorem chain_prod : ∀ {L : List E} {G₀ G₁ : ι → Kˣ}, Chain supp L a b G₀ G₁ →
    dg G₀ * lprod L b = lprod L a * dg G₁
  | [], G₀, G₁, h => by
    obtain rfl : G₀ = G₁ := h
    simp
  | e :: L, _, _, ⟨_, _, h₁, h₂⟩ => by
    rw [lprod_cons, lprod_cons, ← mul_assoc, h₁, mul_assoc, chain_prod h₂, mul_assoc]

theorem chain_append : ∀ {L₁ L₂ : List E} {G₀ G₂ : ι → Kˣ},
    Chain supp (L₁ ++ L₂) a b G₀ G₂ ↔ ∃ G₁, Chain supp L₁ a b G₀ G₁ ∧ Chain supp L₂ a b G₁ G₂
  | [], L₂, G₀, G₂ => by
    constructor
    · intro h
      exact ⟨G₀, rfl, h⟩
    · rintro ⟨G₁, h₁, h₂⟩
      obtain rfl : G₀ = G₁ := h₁
      exact h₂
  | e :: L₁, L₂, G₀, G₂ => by
    rw [List.cons_append]
    constructor
    · rintro ⟨G, hA, hE, h⟩
      obtain ⟨G₁, h₁, h₂⟩ := chain_append.1 h
      exact ⟨G₁, ⟨G, hA, hE, h₁⟩, h₂⟩
    · rintro ⟨G₁, ⟨G, hA, hE, h₁⟩, h₂⟩
      exact ⟨G, hA, hE, chain_append.2 ⟨G₁, h₁, h₂⟩⟩

theorem chain_trans : ∀ {L : List E} {G₀ G₁ H₀ H₁ : ι → Kˣ}, Chain supp L a b G₀ G₁ →
    Chain supp L b c' H₀ H₁ → Chain supp L a c' (G₀ * H₀) (G₁ * H₁)
  | [], _, _, _, _, h, h' => by
    obtain rfl := (h : _ = _)
    obtain rfl := (h' : _ = _)
    rfl
  | e :: L, G₀, _, H₀, _, ⟨G, hA, hE, h⟩, ⟨H, hA', hE', h'⟩ => by
    refine ⟨G * H, fun c hc ↦ by simp [hA c hc, hA' c hc], ?_, chain_trans h h'⟩
    rw [← dg_mul, ← dg_mul, mul_assoc, hE', ← mul_assoc, hE, mul_assoc]

theorem chain_congr {a' b' : E → Matrix ι ι K} : ∀ {L : List E} {G₀ G₁ : ι → Kˣ},
    (∀ e ∈ L, a e = a' e) → (∀ e ∈ L, b e = b' e) → Chain supp L a b G₀ G₁ →
    Chain supp L a' b' G₀ G₁
  | [], _, _, _, _, h => h
  | e :: L, _, _, ha, hb, ⟨G, hA, hE, h⟩ => by
    refine ⟨G, hA, ?_, chain_congr (fun f hf ↦ ha f (List.mem_cons_of_mem e hf))
      (fun f hf ↦ hb f (List.mem_cons_of_mem e hf)) h⟩
    rw [← ha e List.mem_cons_self, ← hb e List.mem_cons_self]
    exact hE

/-- Multiplying a chain by a diagonal that is trivial on every coordinate met by the list. -/
theorem chain_shift {C : ι → Kˣ} : ∀ {L : List E} {G₀ G₁ : ι → Kˣ},
    (∀ e ∈ L, SuppOn (supp e) (a e)) → (∀ c, Touched supp L c → C c = 1) →
    Chain supp L a b G₀ G₁ → Chain supp L a b (C * G₀) (C * G₁)
  | [], _, _, _, _, h => by
    obtain rfl := (h : _ = _)
    rfl
  | e :: L, G₀, _, ha, hC, ⟨G, hA, hE, h⟩ => by
    refine ⟨C * G, fun c hc ↦ by simp [hA c hc], ?_,
      chain_shift (fun f hf ↦ ha f (List.mem_cons_of_mem e hf))
        (fun c ⟨f, hf, hfc⟩ ↦ hC c ⟨f, List.mem_cons_of_mem e hf, hfc⟩) h⟩
    have hcomm : dg C * a e = a e * dg C :=
      (SuppOn.commute (S := fun c ↦ ¬ supp e c) (suppOn_dg fun c hc ↦
        hC c ⟨e, List.mem_cons_self, not_not.mp hc⟩) (ha e List.mem_cons_self)
        fun c h h' ↦ h h')
    rw [← dg_mul, ← dg_mul, mul_assoc, hE, ← mul_assoc, hcomm, mul_assoc]

/-- A chain from a good tuple produces a good tuple. -/
theorem good_of_chain : ∀ {L : List E} {G₀ G₁ : ι → Kˣ}, GoodOn supp L a →
    Chain supp L b a G₀ G₁ → GoodOn supp L b
  | [], _, _, _, _ => fun _ h ↦ absurd h List.not_mem_nil
  | e :: L, G₀, _, ha, ⟨G, hA, hE, h⟩ => by
    have hb : b e = dg G₀ * a e * dg G⁻¹ := by
      rw [hE, mul_assoc, dg_mul_inv, mul_one]
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · rw [hb]
      refine ⟨suppOn_sandwich (ha f List.mem_cons_self).1 fun c hc ↦ ?_, ?_⟩
      · rw [hA c hc]; simp
      · rw [det_mul, det_mul]
        exact mul_ne_zero (mul_ne_zero (det_dg_ne_zero _) (ha f List.mem_cons_self).2)
          (det_dg_ne_zero _)
    · exact good_of_chain ha.of_cons h f hf

/-- **Absorbing a diagonal from the left.** -/
theorem absorbL (a : E → Matrix ι ι K) : ∀ {L : List E}, L.Nodup → ∀ G : ι → Kˣ,
    (∀ c, ¬ Touched supp L c → G c = 1) → ∃ b : E → Matrix ι ι K, Chain supp L b a G 1
  | [], _, G, hG => ⟨a, funext fun c ↦ hG c fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil⟩
  | e :: L, hnd, G, hG => by
    classical
    rw [List.nodup_cons] at hnd
    set G₁ : ι → Kˣ := fun c ↦ if supp e c then 1 else G c with hG₁
    obtain ⟨b, hb⟩ := absorbL a hnd.2 G₁ fun c hc ↦ by
      simp only [hG₁]
      split_ifs with h
      · rfl
      · exact hG c fun ⟨f, hf, hfc⟩ ↦ by
          rcases List.mem_cons.1 hf with rfl | hf
          · exact h hfc
          · exact hc ⟨f, hf, hfc⟩
    refine ⟨Function.update b e (dg G * a e * dg G₁⁻¹), G₁, fun c hc ↦ by simp [hG₁, hc], ?_,
      chain_congr (fun f hf ↦ ?_) (fun _ _ ↦ rfl) hb⟩
    · rw [Function.update_self, mul_assoc, dg_inv_mul, mul_one]
    · rw [Function.update_of_ne fun h ↦ hnd.1 (by rwa [h] at hf)]

/-- **Absorbing a diagonal from the right.** -/
theorem absorbR (a : E → Matrix ι ι K) : ∀ {L : List E}, L.Nodup →
    (∀ e ∈ L, SuppOn (supp e) (a e)) → ∀ G : ι → Kˣ,
    (∀ c, ¬ Touched supp L c → G c = 1) →
    ∃ b : E → Matrix ι ι K, (∀ e ∈ L, SuppOn (supp e) (b e)) ∧ Chain supp L b a 1 G
  | [], _, _, G, hG => ⟨a, fun _ h ↦ absurd h List.not_mem_nil,
      (funext fun c ↦ hG c fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil).symm⟩
  | e :: L, hnd, ha, G, hG => by
    classical
    rw [List.nodup_cons] at hnd
    set G₁ : ι → Kˣ := fun c ↦ if Touched supp L c then G c else 1 with hG₁
    set G₀ : ι → Kˣ := fun c ↦ if Touched supp L c then 1 else G c with hG₀
    have hGG : G₀ * G₁ = G := funext fun c ↦ by
      simp only [hG₀, hG₁, Pi.mul_apply]
      split_ifs <;> simp
    have hG₀e : ∀ c, ¬ supp e c → G₀ c = 1 := fun c hc ↦ by
      simp only [hG₀]
      split_ifs with h
      · rfl
      · exact hG c fun ⟨f, hf, hfc⟩ ↦ by
          rcases List.mem_cons.1 hf with rfl | hf
          · exact hc hfc
          · exact h ⟨f, hf, hfc⟩
    obtain ⟨b, hbs, hb⟩ := absorbR a hnd.2 (fun f hf ↦ ha f (List.mem_cons_of_mem e hf)) G₁
      fun c hc ↦ by simp [hG₁, hc]
    have hb' := chain_shift (C := G₀) hbs (fun c hc ↦ by simp [hG₀, hc]) hb
    rw [mul_one, hGG] at hb'
    have hne : ∀ f ∈ L, f ≠ e := fun f hf h ↦ hnd.1 (h ▸ hf)
    refine ⟨Function.update b e (a e * dg G₀⁻¹), fun f hf ↦ ?_, G₀,
      fun c hc ↦ (hG₀e c hc).symm, ?_,
      chain_congr (fun f hf ↦ by rw [Function.update_of_ne (hne f hf)]) (fun _ _ ↦ rfl) hb'⟩
    · rcases List.mem_cons.1 hf with rfl | hf
      · rw [Function.update_self]
        exact (ha f List.mem_cons_self).mul (suppOn_dg fun c hc ↦ by simp [hG₀e c hc])
      · rw [Function.update_of_ne (hne f hf)]
        exact hbs f hf
    · rw [Function.update_self, mul_assoc, dg_inv_mul, mul_one, dg_one, one_mul]

/-! ### Diagonality -/

/-- **Diagonality.** Let `Z D ∏ T s = ∏ T s'` with `D` supported on `X` and `Z` on a set `W`
disjoint from `X`. Suppose each coordinate of `X` is met by at most one factor of `T`, each factor
of `T` meets at most one coordinate of `X`, and where a factor `s f` meets `c ∈ X` the entries
`(s f) c c` and `(s f)⁻¹ c c` are nonzero. Then `D` is diagonal. -/
theorem diag_of_tail (s s' : E → Matrix ι ι K) : ∀ (T : List E), GoodOn supp T s →
    GoodOn supp T s' → ∀ (X W : ι → Prop) (D Z : Matrix ι ι K),
    T.Pairwise (fun f g ↦ ∀ c, X c → ¬ (supp f c ∧ supp g c)) →
    (∀ f ∈ T, ∀ c c', X c → X c' → supp f c → supp f c' → c = c') →
    (∀ f ∈ T, ∀ c, X c → supp f c → s f c c ≠ 0 ∧ (s f)⁻¹ c c ≠ 0) →
    (∀ c, X c → ¬ W c) → SuppOn X D → SuppOn W Z → D.det ≠ 0 → Z.det ≠ 0 →
    Z * D * lprod T s = lprod T s' → ∀ x y, x ≠ y → D x y = 0
  | [], _, _, X, W, D, Z, _, _, _, hXW, hD, hZ, _, _, h => by
    intro x y hxy
    by_cases hx : X x
    · have h1 : (Z * D) x y = D x y := hZ.mul_apply_left (hXW x hx) D y
      simp only [lprod_nil, mul_one] at h
      rw [← h1, h, Matrix.one_apply_ne hxy]
    · rw [(hD x hx).1 y, Matrix.one_apply_ne hxy]
  | f :: T, hs, hs', X, W, D, Z, hpw, hu, hnz, hXW, hD, hZ, hDd, hZd, h => by
    classical
    rw [List.pairwise_cons] at hpw
    obtain ⟨hpf, hpT⟩ := hpw
    have hsf := hs f List.mem_cons_self
    have hs'f := hs' f List.mem_cons_self
    have hP := suppOn_lprod (a := s) fun g hg ↦ (hs.of_cons g hg).1
    have hP' := suppOn_lprod (a := s') fun g hg ↦ (hs'.of_cons g hg).1
    have hPd := det_lprod_ne_zero (a := s) fun g hg ↦ (hs.of_cons g hg).2
    have hP'd := det_lprod_ne_zero (a := s') fun g hg ↦ (hs'.of_cons g hg).2
    rw [lprod_cons, lprod_cons] at h
    have hs'fu : IsUnit (s' f).det := isUnit_iff_ne_zero.mpr hs'f.2
    have hs'finv : (s' f)⁻¹ * s' f = 1 := Matrix.nonsing_inv_mul _ hs'fu
    by_cases hc : ∃ c₁, X c₁ ∧ supp f c₁
    · obtain ⟨c₁, hX1, hf1⟩ := hc
      have hT1 : ¬ Touched supp T c₁ := fun ⟨g, hg, hgc⟩ ↦ hpf g hg c₁ hX1 ⟨hf1, hgc⟩
      have huf : ∀ c, X c → supp f c → c = c₁ := fun c hc hfc ↦
        hu f List.mem_cons_self c c₁ hc hX1 hfc hf1
      have hnz1 := hnz f List.mem_cons_self c₁ hX1 hf1
      -- the column `c₁` of `D`
      have col : ∀ y, y ≠ c₁ → D y c₁ = 0 := by
        intro y hy
        by_cases hXy : X y
        · have e1 : (Z * D * (s f * lprod T s)) y c₁ = D y c₁ * s f c₁ c₁ := by
            rw [← mul_assoc, hP.mul_apply_right hT1, mul_assoc,
              hZ.mul_apply_left (hXW y hXy), Matrix.mul_apply, Finset.sum_eq_single c₁]
            · intro k _ hk
              by_cases hXk : X k
              · have : ¬ supp f k := fun h' ↦ hk (huf k hXk h')
                rw [(hsf.1 k this).1 c₁, Matrix.one_apply_ne hk, mul_zero]
              · rw [(hD k hXk).2 y, Matrix.one_apply_ne fun h' ↦ hXk (by subst h'; exact hXy),
                  zero_mul]
            · simp
          have e2 : (s' f * lprod T s') y c₁ = 0 := by
            rw [hP'.mul_apply_right hT1]
            have : ¬ supp f y := fun h' ↦ hy (huf y hXy h')
            rw [(hs'f.1 y this).1 c₁, Matrix.one_apply_ne hy]
          rw [h, e2] at e1
          exact (mul_eq_zero.1 e1.symm).resolve_right hnz1.1
        · rw [(hD y hXy).1 c₁, Matrix.one_apply_ne hy]
      -- the row `c₁` of `D⁻¹`
      have hDinv := hD.inv hDd
      have rowInv : ∀ y, y ≠ c₁ → D⁻¹ c₁ y = 0 := by
        intro y hy
        by_cases hXy : X y
        · have hi := congrArg (fun M ↦ M⁻¹) h
          simp only [Matrix.mul_inv_rev] at hi
          have e1 : ((lprod T s)⁻¹ * (s f)⁻¹ * (D⁻¹ * Z⁻¹)) c₁ y =
              (s f)⁻¹ c₁ c₁ * D⁻¹ c₁ y := by
            rw [mul_assoc, (hP.inv hPd).mul_apply_left hT1, ← mul_assoc,
              (hZ.inv hZd).mul_apply_right (hXW y hXy), Matrix.mul_apply,
              Finset.sum_eq_single c₁]
            · intro k _ hk
              by_cases hXk : X k
              · have : ¬ supp f k := fun h' ↦ hk (huf k hXk h')
                rw [((hsf.1.inv hsf.2) k this).2 c₁, Matrix.one_apply_ne (Ne.symm hk),
                  zero_mul]
              · rw [(hDinv k hXk).1 y, Matrix.one_apply_ne fun h' ↦ hXk (by subst h'; exact hXy),
                  mul_zero]
            · simp
          have e2 : ((lprod T s')⁻¹ * (s' f)⁻¹) c₁ y = 0 := by
            rw [(hP'.inv hP'd).mul_apply_left hT1]
            have : ¬ supp f y := fun h' ↦ hy (huf y hXy h')
            rw [((hs'f.1.inv hs'f.2) y this).2 c₁, Matrix.one_apply_ne (Ne.symm hy)]
          rw [hi, e2] at e1
          exact (mul_eq_zero.1 e1.symm).resolve_left hnz1.2
        · rw [(hDinv y hXy).2 c₁, Matrix.one_apply_ne (Ne.symm hy)]
      -- the row `c₁` of `D`
      have hDD : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.mpr hDd)
      have key : ∀ j, (D⁻¹ * D) c₁ j = D⁻¹ c₁ c₁ * D c₁ j := by
        intro j
        rw [Matrix.mul_apply, Finset.sum_eq_single c₁]
        · intro k _ hk
          rw [rowInv k hk, zero_mul]
        · simp
      have d11 : D⁻¹ c₁ c₁ * D c₁ c₁ = 1 := by rw [← key, hDD, Matrix.one_apply_eq]
      have hd1 : D c₁ c₁ ≠ 0 := right_ne_zero_of_mul_eq_one d11
      have row : ∀ j, j ≠ c₁ → D c₁ j = 0 := by
        intro j hj
        have := key j
        rw [hDD, Matrix.one_apply_ne (Ne.symm hj)] at this
        exact (mul_eq_zero.1 this.symm).resolve_left (left_ne_zero_of_mul_eq_one d11)
      -- split off the coordinate `c₁`
      set u : ι → Kˣ := fun c ↦ if c = c₁ then Units.mk0 (D c₁ c₁) hd1 else 1 with hudef
      obtain ⟨D₂, hD₂def⟩ : ∃ D₂, D₂ = D * dg u⁻¹ := ⟨_, rfl⟩
      have hDeq : D = D₂ * dg u := by rw [hD₂def, mul_assoc, dg_inv_mul, mul_one]
      have hD₂ : SuppOn (fun c ↦ X c ∧ c ≠ c₁) D₂ := by
        intro c hc
        rw [hD₂def]
        by_cases hcc : c = c₁
        · subst hcc
          refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
          · rw [mul_dg_apply]
            by_cases hj : j = c
            · subst hj; simp [hudef, hd1]
            · rw [row j hj, zero_mul, Matrix.one_apply_ne (Ne.symm hj)]
          · rw [mul_dg_apply]
            by_cases hi : i = c
            · subst hi; simp [hudef, hd1]
            · rw [col i hi, zero_mul, Matrix.one_apply_ne hi]
        · have hXc : ¬ X c := fun h' ↦ hc ⟨h', hcc⟩
          refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
          · rw [mul_dg_apply, (hD c hXc).1 j]
            by_cases hj : c = j
            · subst hj; simp [hudef, hcc]
            · simp [Matrix.one_apply_ne hj]
          · rw [mul_dg_apply, (hD c hXc).2 i]
            simp [hudef, hcc]
      have hD₂d : D₂.det ≠ 0 := by
        rw [hD₂def, det_mul]
        exact mul_ne_zero hDd (det_dg_ne_zero _)
      have hF : SuppOn (supp f) (dg u * s f) :=
        (suppOn_dg fun c hc ↦ by
          have : c ≠ c₁ := fun h' ↦ hc (by subst h'; exact hf1)
          simp [hudef, this]).mul hsf.1
      have hcomm : D₂ * (dg u * s f) = (dg u * s f) * D₂ :=
        hD₂.commute hF fun c hc hfc ↦ hc.2 (huf c hc.1 hfc)
      set Z₂ := (s' f)⁻¹ * Z * (dg u * s f) with hZ₂def
      have h2 : Z₂ * D₂ * lprod T s = lprod T s' := by
        have e : Z * D * (s f * lprod T s) = Z * (dg u * s f) * D₂ * lprod T s := by
          rw [hDeq]
          calc Z * (D₂ * dg u) * (s f * lprod T s)
              = Z * (D₂ * (dg u * s f)) * lprod T s := by simp only [mul_assoc]
            _ = Z * ((dg u * s f) * D₂) * lprod T s := by rw [hcomm]
            _ = Z * (dg u * s f) * D₂ * lprod T s := by simp only [mul_assoc]
        rw [h] at e
        rw [hZ₂def]
        calc (s' f)⁻¹ * Z * (dg u * s f) * D₂ * lprod T s
            = (s' f)⁻¹ * (Z * (dg u * s f) * D₂ * lprod T s) := by simp only [mul_assoc]
          _ = lprod T s' := by rw [← e, ← mul_assoc, hs'finv, one_mul]
      have hZ₂ : SuppOn (fun c ↦ W c ∨ supp f c) Z₂ :=
        (((hs'f.1.inv hs'f.2).mono fun _ h ↦ Or.inr h).mul (hZ.mono fun _ h ↦ Or.inl h)).mul
          (hF.mono fun _ h ↦ Or.inr h)
      have hZ₂d : Z₂.det ≠ 0 := by
        simp only [hZ₂def, det_mul]
        refine mul_ne_zero (mul_ne_zero ?_ hZd) (mul_ne_zero (det_dg_ne_zero _) hsf.2)
        exact isUnit_iff_ne_zero.mp (Matrix.isUnit_nonsing_inv_det _ hs'fu)
      have ih := diag_of_tail s s' T hs.of_cons hs'.of_cons (fun c ↦ X c ∧ c ≠ c₁)
        (fun c ↦ W c ∨ supp f c) D₂ Z₂ (hpT.imp fun h c hc ↦ h c hc.1)
        (fun g hg c c' hc hc' ↦ hu g (List.mem_cons_of_mem f hg) c c' hc.1 hc'.1)
        (fun g hg c hc ↦ hnz g (List.mem_cons_of_mem f hg) c hc.1)
        (fun c hc h' ↦ h'.elim (hXW c hc.1) fun hfc ↦ hc.2 (huf c hc.1 hfc))
        hD₂ hZ₂ hD₂d hZ₂d h2
      intro x y hxy
      rw [hDeq, mul_dg_apply, ih x y hxy, zero_mul]
    · push Not at hc
      have hcomm : D * s f = s f * D := hD.commute hsf.1 fun c hc' hfc ↦ hc c hc' hfc
      set Z₂ := (s' f)⁻¹ * Z * s f with hZ₂def
      have h2 : Z₂ * D * lprod T s = lprod T s' := by
        rw [hZ₂def]
        calc (s' f)⁻¹ * Z * s f * D * lprod T s
            = (s' f)⁻¹ * (Z * (D * s f) * lprod T s) := by rw [hcomm]; simp only [mul_assoc]
          _ = lprod T s' := by
            rw [show Z * (D * s f) * lprod T s = Z * D * (s f * lprod T s) by
              simp only [mul_assoc], h, ← mul_assoc, hs'finv, one_mul]
      have hZ₂ : SuppOn (fun c ↦ W c ∨ supp f c) Z₂ :=
        (((hs'f.1.inv hs'f.2).mono fun _ h ↦ Or.inr h).mul (hZ.mono fun _ h ↦ Or.inl h)).mul
          (hsf.1.mono fun _ h ↦ Or.inr h)
      have hZ₂d : Z₂.det ≠ 0 := by
        rw [hZ₂def, det_mul, det_mul]
        refine mul_ne_zero (mul_ne_zero ?_ hZd) hsf.2
        exact isUnit_iff_ne_zero.mp (Matrix.isUnit_nonsing_inv_det _ hs'fu)
      exact diag_of_tail s s' T hs.of_cons hs'.of_cons X (fun c ↦ W c ∨ supp f c) D Z₂ hpT
        (fun g hg ↦ hu g (List.mem_cons_of_mem f hg))
        (fun g hg ↦ hnz g (List.mem_cons_of_mem f hg))
        (fun c hc' h' ↦ h'.elim (hXW c hc') fun hfc ↦ hc c hc' hfc) hD hZ₂ hDd hZ₂d h2

/-! ### The chain lemma and peeling -/

variable (supp) in
/-- The chain lemma for a list on a region `Ω`: equal products of a tuple in `Ω` and a good tuple
give a chain with trivial endpoints. -/
def ChainLemma (L : List E) (Ω : (E → Matrix ι ι K) → Prop) : Prop :=
  ∀ s s', Ω s → GoodOn supp L s' → lprod L s' = lprod L s → Chain supp L s s' 1 1

theorem chainLemma_nil (Ω : (E → Matrix ι ι K) → Prop) : ChainLemma supp [] Ω :=
  fun _ _ _ _ _ ↦ rfl

/-- The chain lemma for a list with at most one element. -/
theorem chainLemma_of_subsingleton (Ω : (E → Matrix ι ι K) → Prop) {L : List E} (hnd : L.Nodup)
    (h : ∀ e ∈ L, ∀ f ∈ L, e = f) : ChainLemma supp L Ω := by
  match L, hnd, h with
  | [], _, _ => exact chainLemma_nil Ω
  | [e], _, _ =>
    intro s s' _ _ hp
    simp only [lprod_cons, lprod_nil, mul_one] at hp
    exact ⟨1, fun _ _ ↦ rfl, by rw [hp, dg_one, one_mul, mul_one], rfl⟩
  | e :: f :: L, hnd, h =>
    have hef := h e List.mem_cons_self f (List.mem_cons_of_mem e List.mem_cons_self)
    subst hef
    exact absurd List.mem_cons_self (List.nodup_cons.1 hnd).1

/-- **Peeling.** The chain lemma for a head list and a tail list gives the chain lemma for their
concatenation, when the coordinates met by the head are met at most once by the tail, the tail
factors meet at most one of them each, and the meeting entries are nonzero on `Ω`. -/
theorem chainLemma_append {H T : List E} {Ω : (E → Matrix ι ι K) → Prop}
    (hH : ChainLemma supp H Ω) (hT : ChainLemma supp T Ω)
    (hgood : ∀ s, Ω s → GoodOn supp (H ++ T) s) (hnd : (H ++ T).Nodup)
    (hpw : T.Pairwise fun f g ↦ ∀ c, Touched supp H c → ¬ (supp f c ∧ supp g c))
    (hu : ∀ f ∈ T, ∀ c c', Touched supp H c → Touched supp H c' → supp f c → supp f c' →
      c = c')
    (hnz : ∀ s, Ω s → ∀ f ∈ T, ∀ c, Touched supp H c → supp f c →
      s f c c ≠ 0 ∧ (s f)⁻¹ c c ≠ 0) :
    ChainLemma supp (H ++ T) Ω := by
  intro s s' hs hs' hp
  obtain ⟨gsH, gsT⟩ := goodOn_append.1 (hgood s hs)
  obtain ⟨gs'H, gs'T⟩ := goodOn_append.1 hs'
  rw [List.nodup_append] at hnd
  rw [lprod_append, lprod_append] at hp
  have hSd := det_lprod_ne_zero (a := s) fun e he ↦ (gsH e he).2
  have hS'd := det_lprod_ne_zero (a := s') fun e he ↦ (gs'H e he).2
  have hPd := det_lprod_ne_zero (a := s) fun e he ↦ (gsT e he).2
  have hS'u : IsUnit (lprod H s').det := isUnit_iff_ne_zero.mpr hS'd
  have hPu : IsUnit (lprod T s).det := isUnit_iff_ne_zero.mpr hPd
  set D := (lprod H s')⁻¹ * lprod H s with hDdef
  have hDP : 1 * D * lprod T s = lprod T s' := by
    rw [one_mul, hDdef, mul_assoc, ← hp, ← mul_assoc, Matrix.nonsing_inv_mul _ hS'u, one_mul]
  have hD : SuppOn (Touched supp H) D :=
    ((suppOn_lprod fun e he ↦ (gs'H e he).1).inv hS'd).mul
      (suppOn_lprod fun e he ↦ (gsH e he).1)
  have hDd : D.det ≠ 0 := by
    rw [hDdef, det_mul]
    exact mul_ne_zero (isUnit_iff_ne_zero.mp (Matrix.isUnit_nonsing_inv_det _ hS'u)) hSd
  have hdiag := diag_of_tail s s' T gsT gs'T (Touched supp H) (fun _ ↦ False) D 1 hpw hu
    (hnz s hs) (fun _ _ h ↦ h) hD suppOn_one hDd (by simp) hDP
  have hDT : SuppOn (Touched supp T) D := by
    have : D = lprod T s' * (lprod T s)⁻¹ := by
      rw [← hDP, one_mul, mul_assoc, Matrix.mul_nonsing_inv _ hPu, mul_one]
    rw [this]
    exact (suppOn_lprod fun e he ↦ (gs'T e he).1).mul
      ((suppOn_lprod fun e he ↦ (gsT e he).1).inv hPd)
  have hDdiag : D = diagonal fun c ↦ D c c := by
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [hdiag x y hxy, diagonal_apply_ne _ hxy]
  have hdd : ∀ c, D c c ≠ 0 := by
    have := hDd
    rw [hDdiag, det_diagonal] at this
    exact fun c ↦ Finset.prod_ne_zero_iff.mp this c (Finset.mem_univ c)
  set δ : ι → Kˣ := fun c ↦ Units.mk0 (D c c) (hdd c) with hδ
  have hDδ : D = dg δ := by rw [hDdiag]; rfl
  have δH : ∀ c, ¬ Touched supp H c → δ c = 1 := fun c hc ↦ Units.ext (by
    simp [hδ, (hD c hc).1 c])
  have δT : ∀ c, ¬ Touched supp T c → δ c = 1 := fun c hc ↦ Units.ext (by
    simp [hδ, (hDT c hc).1 c])
  -- the head
  obtain ⟨b, -, hbc⟩ := absorbR s' hnd.1 (fun e he ↦ (gs'H e he).1) δ⁻¹
    fun c hc ↦ by simp [δH c hc]
  have hbprod : lprod H b = lprod H s := by
    have := chain_prod hbc
    rw [dg_one, one_mul] at this
    calc lprod H b = lprod H b * dg δ⁻¹ * dg δ := by rw [mul_assoc, dg_inv_mul, mul_one]
      _ = lprod H s' * D := by rw [← this, hDδ]
      _ = lprod H s := by
        rw [hDdef, ← mul_assoc, Matrix.mul_nonsing_inv _ hS'u, one_mul]
  have cH := chain_trans (hH s b hs (good_of_chain gs'H hbc) hbprod) hbc
  -- the tail
  obtain ⟨b', hb'c⟩ := absorbL s' hnd.2.1 δ⁻¹ fun c hc ↦ by simp [δT c hc]
  have hb'prod : lprod T b' = lprod T s := by
    have := chain_prod hb'c
    rw [dg_one, mul_one] at this
    rw [← this, ← hDP, one_mul, hDδ, ← mul_assoc, dg_inv_mul, one_mul]
  have cT := chain_trans (hT s b' hs (good_of_chain gs'T hb'c) hb'prod) hb'c
  simp only [one_mul, mul_one] at cH cT
  exact chain_append.2 ⟨δ⁻¹, cH, cT⟩

end IntegrableSystems.Simplex.GaugeClass4.NGlobal
