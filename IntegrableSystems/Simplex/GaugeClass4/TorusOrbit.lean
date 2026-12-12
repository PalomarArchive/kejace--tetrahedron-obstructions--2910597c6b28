module

public import IntegrableSystems.Simplex.GaugeClass4.LocalGauge
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Torus-orbit surfaces are never birational

The left-right diagonal torus acts on `2 × 2` matrices by `M ↦ D M E`. A *torus-orbit surface*
is an orbit of a two-dimensional subtorus. Such a family is right and left non-rigid by
construction: its image is stable under right multiplication by a one-parameter group of
diagonal matrices, and under left multiplication by another. These are the surfaces of
route (c) for S-RIGID (surfaces invariant under one-parameter subgroups of the gauge).

Labels are torus elements `x = (λ, μ₁, μ₂) ∈ (Kˣ)³` (the left factor normalized to
`diag(1, λ)`), the block is `torusBlock M x = diag(1, λ) M diag(μ₁, μ₂)` for an arbitrary fixed
matrix `M`, and the surface is cut out by one character, `χ(x) = λ^Q μ₁^R μ₂^S = 1`
(`OrbitLabel K Q R S`). In these coordinates the forward and reverse local tori act on labels by
multiplication (`fwdU`, `fwdV`, `fwdW`, `revZ`, `revY`, `revX`), and each move multiplies `χ` by
a character of the torus. So a local solution has a second output (input) whenever the integer
matrix `fwdMat Q R S` (`revMat Q R S`) has a nontrivial kernel element in `(Kˣ)³`.

* `exists_ne_one_kernel`: an integer `3 × 3` matrix whose determinant is not `±1` has a
  nontrivial kernel element in `(Kˣ)³`, when `K` has primitive `p`-th roots of unity for all
  primes `p` (reduce modulo a prime `p ∣ det`, take a kernel vector over `ZMod p`, exponentiate
  a primitive `p`-th root).
* `det_fwdMat`, `det_revMat`: the determinants are `S (Q - R - S)(Q - R)` and
  `-R Q (Q - R)`; they cannot both be `±1` (`not_both_det_unit`).
* `orbit_not_birational`: for every field with these roots of unity, all integers `Q R S` and
  every matrix `M`, either every input with a local solution has at least two outputs, or every
  output with a local solution has at least two inputs. In particular no torus-orbit surface has
  a birational local map; this holds over every algebraically closed field of characteristic
  zero (`orbit_not_birational_of_isAlgClosed`).
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GaugeClass4

open Matrix GroupTetrahedronMaps TrackT.LaxEmbeddingBridge GaugeClass

variable {K : Type*} [Field K]

/-! ### Kernel elements of integer matrices in a torus -/

/-- An integer `3 × 3` matrix whose determinant is not a unit has a nontrivial kernel element
in `(Kˣ)³`, given primitive `p`-th roots of unity for all primes `p`. -/
theorem exists_ne_one_kernel (hroot : ∀ p : ℕ, p.Prime → ∃ ζ : K, IsPrimitiveRoot ζ p)
    (F : Matrix (Fin 3) (Fin 3) ℤ) (hF : F.det.natAbs ≠ 1) :
    ∃ e : Fin 3 → Kˣ, e ≠ 1 ∧ ∀ i, ∏ j, e j ^ F i j = 1 := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hF
  have := Fact.mk hp
  set F' : Matrix (Fin 3) (Fin 3) (ZMod p) := (Int.castRingHom (ZMod p)).mapMatrix F
  have hdet : F'.det = 0 := by
    rw [← RingHom.map_det]
    simp only [eq_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.natCast_dvd.mpr hpd)
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨ζ, hζ⟩ := hroot p hp
  set z : Kˣ := (hζ.isUnit hp.ne_zero).unit
  have hz : IsPrimitiveRoot z p := by
    rw [← IsPrimitiveRoot.coe_units_iff]
    simpa [z] using hζ
  refine ⟨fun j ↦ z ^ ((v j).val : ℤ), ?_, ?_⟩
  · intro h
    apply hv0
    funext j
    have hj := congrFun h j
    simp only [Pi.one_apply] at hj
    rw [zpow_natCast, hz.pow_eq_one_iff_dvd] at hj
    have hlt := ZMod.val_lt (v j)
    have : (v j).val = 0 := Nat.eq_zero_of_dvd_of_lt hj hlt
    simpa using (ZMod.val_eq_zero (v j)).mp this
  · intro i
    simp only [← zpow_mul]
    have hsum : ∏ j, z ^ (((v j).val : ℤ) * F i j) = z ^ (∑ j, ((v j).val : ℤ) * F i j) := by
      simp [Fin.prod_univ_three, Fin.sum_univ_three, zpow_add]
    rw [hsum, hz.zpow_eq_one_iff_dvd]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hi := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, F', RingHom.mapMatrix_apply, Matrix.map_apply,
      Pi.zero_apply, eq_intCast] at hi
    push_cast
    rw [← hi]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [ZMod.natCast_val, mul_comm]

/-! ### The torus-orbit family -/

/-- Torus labels `(λ, μ₁, μ₂)`. -/
abbrev TLabel (K : Type*) [Field K] := Kˣ × Kˣ × Kˣ

/-- The block `diag(1, λ) M diag(μ₁, μ₂)`. -/
def torusBlock (M : Matrix (Fin 2) (Fin 2) K) (x : TLabel K) : Matrix (Fin 2) (Fin 2) K :=
  dg 1 (x.1 : K) * M * dg (x.2.1 : K) (x.2.2 : K)

/-- The character `λ^Q μ₁^R μ₂^S`. -/
def chi (Q R S : ℤ) (x : TLabel K) : Kˣ := x.1 ^ Q * x.2.1 ^ R * x.2.2 ^ S

/-- The labels of the torus-orbit surface `χ = 1`. -/
def OrbitLabel (K : Type*) [Field K] (Q R S : ℤ) := {x : TLabel K // chi Q R S x = 1}

/-- The torus-orbit family. -/
def orbitFamily (M : Matrix (Fin 2) (Fin 2) K) (Q R S : ℤ) :
    OrbitLabel K Q R S → Matrix (Fin 2) (Fin 2) K :=
  fun x ↦ torusBlock M x.1

/-! ### The moves on labels -/

/-- Forward move of the first output label: `u ↦ u diag(e₁, e₂)`. -/
def fwdU (e₁ e₂ : Kˣ) (x : TLabel K) : TLabel K := (x.1, x.2.1 * e₁, x.2.2 * e₂)

/-- Forward move of the second output label: `v ↦ diag(1/e₁, 1) v diag(1, f)`. -/
def fwdV (e₁ f : Kˣ) (x : TLabel K) : TLabel K := (x.1 * e₁, x.2.1 * e₁⁻¹, x.2.2 * f * e₁⁻¹)

/-- Forward move of the third output label: `w ↦ diag(1/e₂, 1/f) w`. -/
def fwdW (e₂ f : Kˣ) (x : TLabel K) : TLabel K :=
  (x.1 * e₂ * f⁻¹, x.2.1 * e₂⁻¹, x.2.2 * e₂⁻¹)

/-- Reverse move of the third input label: `z ↦ z diag(f, g)`. -/
def revZ (f g : Kˣ) (x : TLabel K) : TLabel K := (x.1, x.2.1 * f, x.2.2 * g)

/-- Reverse move of the second input label: `y ↦ diag(1, 1/g) y diag(h, 1)`. -/
def revY (g h : Kˣ) (x : TLabel K) : TLabel K := (x.1 * g⁻¹, x.2.1 * h, x.2.2)

/-- Reverse move of the first input label: `x ↦ diag(1/h, 1/f) x`. -/
def revX (f h : Kˣ) (x : TLabel K) : TLabel K := (x.1 * h * f⁻¹, x.2.1 * h⁻¹, x.2.2 * h⁻¹)

section Blocks

variable (M : Matrix (Fin 2) (Fin 2) K) (x : TLabel K)

theorem torusBlock_fwdU (e₁ e₂ : Kˣ) :
    torusBlock M (fwdU e₁ e₂ x) = torusBlock M x * dg (e₁ : K) e₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torusBlock, fwdU] <;> ring

theorem torusBlock_fwdV (e₁ f : Kˣ) :
    torusBlock M (fwdV e₁ f x) = dg (e₁ : K)⁻¹ 1 * torusBlock M x * dg 1 (f : K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torusBlock, fwdV] <;> field_simp

theorem torusBlock_fwdW (e₂ f : Kˣ) :
    torusBlock M (fwdW e₂ f x) = dg (e₂ : K)⁻¹ (f : K)⁻¹ * torusBlock M x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torusBlock, fwdW] <;> field_simp

theorem torusBlock_revZ (f g : Kˣ) :
    torusBlock M (revZ f g x) = torusBlock M x * dg (f : K) g := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torusBlock, revZ] <;> ring

theorem torusBlock_revY (g h : Kˣ) :
    torusBlock M (revY g h x) = dg 1 (g : K)⁻¹ * torusBlock M x * dg (h : K) 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torusBlock, revY] <;> ring

theorem torusBlock_revX (f h : Kˣ) :
    torusBlock M (revX f h x) = dg (h : K)⁻¹ (f : K)⁻¹ * torusBlock M x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torusBlock, revX] <;> field_simp

end Blocks

section Chi

variable (Q R S : ℤ) (x : TLabel K)

theorem chi_fwdU (e₁ e₂ : Kˣ) :
    chi Q R S (fwdU e₁ e₂ x) = chi Q R S x * (e₁ ^ R * e₂ ^ S) := by
  simp only [chi, fwdU, mul_zpow]
  simp only [mul_comm, mul_left_comm, mul_assoc]

theorem chi_fwdV (e₁ f : Kˣ) :
    chi Q R S (fwdV e₁ f x) = chi Q R S x * (e₁ ^ (Q - R - S) * f ^ S) := by
  simp only [chi, fwdV, mul_zpow, inv_zpow', zpow_sub, zpow_neg]
  simp only [mul_comm, mul_left_comm, mul_assoc]

theorem chi_fwdW (e₂ f : Kˣ) :
    chi Q R S (fwdW e₂ f x) = chi Q R S x * (e₂ ^ (Q - R - S) * f ^ (-Q)) := by
  simp only [chi, fwdW, mul_zpow, inv_zpow', zpow_sub, zpow_neg]
  simp only [mul_comm, mul_left_comm, mul_assoc]

theorem chi_revZ (f g : Kˣ) :
    chi Q R S (revZ f g x) = chi Q R S x * (f ^ R * g ^ S) := by
  simp only [chi, revZ, mul_zpow]
  simp only [mul_comm, mul_left_comm, mul_assoc]

theorem chi_revY (g h : Kˣ) :
    chi Q R S (revY g h x) = chi Q R S x * (g ^ (-Q) * h ^ R) := by
  simp only [chi, revY, mul_zpow, inv_zpow', zpow_neg]
  simp only [mul_comm, mul_left_comm, mul_assoc]

theorem chi_revX (f h : Kˣ) :
    chi Q R S (revX f h x) = chi Q R S x * (f ^ (-Q) * h ^ (Q - R - S)) := by
  simp only [chi, revX, mul_zpow, inv_zpow', zpow_sub, zpow_neg]
  simp only [mul_comm, mul_left_comm, mul_assoc]

end Chi

/-! ### Torus-orbit surfaces are right and left non-rigid -/

/-- Left multiplication by `diag(α, β)` on labels. -/
def leftMove (α β : Kˣ) (x : TLabel K) : TLabel K := (x.1 * β * α⁻¹, x.2.1 * α, x.2.2 * α)

theorem torusBlock_leftMove (M : Matrix (Fin 2) (Fin 2) K) (x : TLabel K) (α β : Kˣ) :
    torusBlock M (leftMove α β x) = dg (α : K) β * torusBlock M x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torusBlock, leftMove] <;> field_simp

theorem chi_leftMove (Q R S : ℤ) (x : TLabel K) (α β : Kˣ) :
    chi Q R S (leftMove α β x) = chi Q R S x * (β ^ Q * α ^ (R + S - Q)) := by
  simp only [chi, leftMove, mul_zpow, inv_zpow', zpow_sub, zpow_add, zpow_neg]
  simp only [mul_comm, mul_left_comm, mul_assoc]

/-- Every torus-orbit surface is right non-rigid along a one-parameter group:
`A(y) = A(x) diag(t^S, t^(-R))` with `y` again on the surface, for every unit `t`. -/
theorem orbit_right_nonrigid (M : Matrix (Fin 2) (Fin 2) K) (Q R S : ℤ)
    (x : OrbitLabel K Q R S) (t : Kˣ) :
    ∃ y : OrbitLabel K Q R S,
      orbitFamily M Q R S y = orbitFamily M Q R S x * dg ((t ^ S : Kˣ) : K) (t ^ (-R) : Kˣ) :=
  ⟨⟨fwdU (t ^ S) (t ^ (-R)) x.1, by
    rw [chi_fwdU, x.2, one_mul, ← zpow_mul, ← zpow_mul, ← zpow_add]
    ring_nf
    exact zpow_zero t⟩, torusBlock_fwdU M x.1 _ _⟩

/-- Every torus-orbit surface is left non-rigid along a one-parameter group:
`A(y) = diag(t^Q, t^(Q - R - S)) A(x)` with `y` again on the surface, for every unit `t`. -/
theorem orbit_left_nonrigid (M : Matrix (Fin 2) (Fin 2) K) (Q R S : ℤ)
    (x : OrbitLabel K Q R S) (t : Kˣ) :
    ∃ y : OrbitLabel K Q R S,
      orbitFamily M Q R S y =
        dg ((t ^ Q : Kˣ) : K) (t ^ (Q - R - S) : Kˣ) * orbitFamily M Q R S x :=
  ⟨⟨leftMove (t ^ Q) (t ^ (Q - R - S)) x.1, by
    rw [chi_leftMove, x.2, one_mul, ← zpow_mul, ← zpow_mul, ← zpow_add]
    ring_nf
    exact zpow_zero t⟩, torusBlock_leftMove M x.1 _ _⟩

/-! ### The two integer matrices -/

/-- Exponents of the three forward characters in `(e₁, e₂, f)`. -/
def fwdMat (Q R S : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![R, S, 0; Q - R - S, 0, S; 0, Q - R - S, -Q]

/-- Exponents of the three reverse characters in `(f, g, h)`. -/
def revMat (Q R S : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![R, S, 0; 0, -Q, R; -Q, 0, Q - R - S]

theorem det_fwdMat (Q R S : ℤ) : (fwdMat Q R S).det = S * (Q - R - S) * (Q - R) := by
  simp [fwdMat, Matrix.det_fin_three]
  ring

theorem det_revMat (Q R S : ℤ) : (revMat Q R S).det = -(R * Q * (Q - R)) := by
  simp [revMat, Matrix.det_fin_three]
  ring

private theorem natAbs_eq_one_of_mul {a b : ℤ} (h : (a * b).natAbs = 1) :
    a.natAbs = 1 ∧ b.natAbs = 1 := by
  rw [Int.natAbs_mul] at h
  exact ⟨Nat.eq_one_of_mul_eq_one_right h, Nat.eq_one_of_mul_eq_one_left h⟩

/-- The two determinants are never both units. -/
theorem not_both_det_unit (Q R S : ℤ) :
    ¬ ((fwdMat Q R S).det.natAbs = 1 ∧ (revMat Q R S).det.natAbs = 1) := by
  rintro ⟨h₁, h₂⟩
  rw [det_fwdMat] at h₁
  rw [det_revMat, Int.natAbs_neg] at h₂
  obtain ⟨h₁, hQR⟩ := natAbs_eq_one_of_mul h₁
  obtain ⟨hS, -⟩ := natAbs_eq_one_of_mul h₁
  obtain ⟨h₂, -⟩ := natAbs_eq_one_of_mul h₂
  obtain ⟨hR, hQ⟩ := natAbs_eq_one_of_mul h₂
  omega

/-! ### Second solutions -/

variable (M : Matrix (Fin 2) (Fin 2) K) (Q R S : ℤ)

/-- A nontrivial forward kernel element gives every local solution a second output. -/
theorem second_output {e₁ e₂ f : Kˣ} (hne : ¬ (e₁ = 1 ∧ e₂ = 1 ∧ f = 1))
    (k₁ : e₁ ^ R * e₂ ^ S = 1) (k₂ : e₁ ^ (Q - R - S) * f ^ S = 1)
    (k₃ : e₂ ^ (Q - R - S) * f ^ (-Q) = 1) {q q' : Triple (OrbitLabel K Q R S)}
    (hq : LocalEquation (orbitFamily M Q R S) q q') :
    ∃ q'' : Triple (OrbitLabel K Q R S),
      LocalEquation (orbitFamily M Q R S) q q'' ∧ q'' ≠ q' := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩ := q'
  refine ⟨(⟨fwdU e₁ e₂ u, by rw [chi_fwdU, hu, k₁, one_mul]⟩,
    ⟨fwdV e₁ f v, by rw [chi_fwdV, hv, k₂, one_mul]⟩,
    ⟨fwdW e₂ f w, by rw [chi_fwdW, hw, k₃, one_mul]⟩), ?_, ?_⟩
  · exact localEquation_fwdMove _ hq e₁.ne_zero e₂.ne_zero f.ne_zero
      (torusBlock_fwdU M u e₁ e₂) (torusBlock_fwdV M v e₁ f) (torusBlock_fwdW M w e₂ f)
  · intro h
    have hu1 := congrArg (fun q : Triple (OrbitLabel K Q R S) ↦ q.1.1.2.1) h
    have hu2 := congrArg (fun q : Triple (OrbitLabel K Q R S) ↦ q.1.1.2.2) h
    have hv2 := congrArg (fun q : Triple (OrbitLabel K Q R S) ↦ q.2.1.1.2.2) h
    simp only [fwdU, fwdV] at hu1 hu2 hv2
    apply hne
    have h1 : e₁ = 1 := mul_eq_left.mp hu1
    have h2 : e₂ = 1 := mul_eq_left.mp hu2
    refine ⟨h1, h2, ?_⟩
    rw [h1, inv_one, mul_one] at hv2
    exact mul_eq_left.mp hv2

/-- A nontrivial reverse kernel element gives every local solution a second input. -/
theorem second_input {f g h : Kˣ} (hne : ¬ (f = 1 ∧ g = 1 ∧ h = 1))
    (k₁ : f ^ R * g ^ S = 1) (k₂ : g ^ (-Q) * h ^ R = 1)
    (k₃ : f ^ (-Q) * h ^ (Q - R - S) = 1) {q q' : Triple (OrbitLabel K Q R S)}
    (hq : LocalEquation (orbitFamily M Q R S) q q') :
    ∃ q₀ : Triple (OrbitLabel K Q R S),
      LocalEquation (orbitFamily M Q R S) q₀ q' ∧ q₀ ≠ q := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ := q
  refine ⟨(⟨revX f h x, by rw [chi_revX, hx, k₃, one_mul]⟩,
    ⟨revY g h y, by rw [chi_revY, hy, k₂, one_mul]⟩,
    ⟨revZ f g z, by rw [chi_revZ, hz, k₁, one_mul]⟩), ?_, ?_⟩
  · exact localEquation_revMove _ hq f.ne_zero g.ne_zero h.ne_zero
      (torusBlock_revZ M z f g) (torusBlock_revY M y g h) (torusBlock_revX M x f h)
  · intro he
    have hy1 := congrArg (fun q : Triple (OrbitLabel K Q R S) ↦ q.2.1.1.2.1) he
    have hz1 := congrArg (fun q : Triple (OrbitLabel K Q R S) ↦ q.2.2.1.2.1) he
    have hz2 := congrArg (fun q : Triple (OrbitLabel K Q R S) ↦ q.2.2.1.2.2) he
    simp only [revY, revZ] at hy1 hz1 hz2
    exact hne ⟨mul_eq_left.mp hz1, mul_eq_left.mp hz2, mul_eq_left.mp hy1⟩

/-- **Torus-orbit surfaces are never birational.** For every matrix `M` and integers `Q, R, S`,
over a field with primitive `p`-th roots of unity for all primes `p`, either every input with a
local solution has at least two outputs, or every output with a local solution has at least two
inputs. -/
theorem orbit_not_birational (hroot : ∀ p : ℕ, p.Prime → ∃ ζ : K, IsPrimitiveRoot ζ p) :
    (∀ q q' : Triple (OrbitLabel K Q R S), LocalEquation (orbitFamily M Q R S) q q' →
      ∃ q'', LocalEquation (orbitFamily M Q R S) q q'' ∧ q'' ≠ q') ∨
    (∀ q q' : Triple (OrbitLabel K Q R S), LocalEquation (orbitFamily M Q R S) q q' →
      ∃ q₀, LocalEquation (orbitFamily M Q R S) q₀ q' ∧ q₀ ≠ q) := by
  by_cases hf : (fwdMat Q R S).det.natAbs = 1
  · have hr : (revMat Q R S).det.natAbs ≠ 1 := fun hr ↦ not_both_det_unit Q R S ⟨hf, hr⟩
    obtain ⟨e, he, hk⟩ := exists_ne_one_kernel hroot _ hr
    right
    intro q q' hq
    refine second_input M Q R S (f := e 0) (g := e 1) (h := e 2) ?_ ?_ ?_ ?_ hq
    · rintro ⟨h0, h1, h2⟩
      exact he (funext fun j ↦ by fin_cases j <;> assumption)
    · simpa [revMat, Fin.prod_univ_three] using hk 0
    · simpa [revMat, Fin.prod_univ_three] using hk 1
    · simpa [revMat, Fin.prod_univ_three] using hk 2
  · obtain ⟨e, he, hk⟩ := exists_ne_one_kernel hroot _ hf
    left
    intro q q' hq
    refine second_output M Q R S (e₁ := e 0) (e₂ := e 1) (f := e 2) ?_ ?_ ?_ ?_ hq
    · rintro ⟨h0, h1, h2⟩
      exact he (funext fun j ↦ by fin_cases j <;> assumption)
    · simpa [fwdMat, Fin.prod_univ_three] using hk 0
    · simpa [fwdMat, Fin.prod_univ_three] using hk 1
    · simpa [fwdMat, Fin.prod_univ_three] using hk 2

/-- Over an algebraically closed field of characteristic zero, no torus-orbit surface has a
birational local map: some input has no unique output, or some output has no unique input; in
fact one of the two uniqueness statements fails at every point where the local equation is
solvable. -/
theorem orbit_not_birational_of_isAlgClosed [IsAlgClosed K] [CharZero K] :
    (∀ q q' : Triple (OrbitLabel K Q R S), LocalEquation (orbitFamily M Q R S) q q' →
      ∃ q'', LocalEquation (orbitFamily M Q R S) q q'' ∧ q'' ≠ q') ∨
    (∀ q q' : Triple (OrbitLabel K Q R S), LocalEquation (orbitFamily M Q R S) q q' →
      ∃ q₀, LocalEquation (orbitFamily M Q R S) q₀ q' ∧ q₀ ≠ q) := by
  refine orbit_not_birational M Q R S fun p hp ↦ ?_
  have : NeZero (p : K) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot K p

/-- Consequently a torus-orbit surface admits no local map `R` with unique outputs and no
inverse `R'` with unique inputs at even a single pair of points: if `q` has the unique output
`R q`, then no output has a unique input. -/
theorem orbit_no_two_sided_uniqueness [IsAlgClosed K] [CharZero K]
    {q₁ q₂ : Triple (OrbitLabel K Q R S)} (r₁ r₂ : Triple (OrbitLabel K Q R S))
    (h₁ : ∀ q', LocalEquation (orbitFamily M Q R S) q₁ q' ↔ q' = r₁)
    (h₂ : ∀ q, LocalEquation (orbitFamily M Q R S) q q₂ ↔ q = r₂) : False := by
  rcases orbit_not_birational_of_isAlgClosed M Q R S with h | h
  · obtain ⟨q'', hq'', hne⟩ := h q₁ r₁ ((h₁ r₁).mpr rfl)
    exact hne (((h₁ q'').mp hq'').trans rfl)
  · obtain ⟨q₀, hq₀, hne⟩ := h r₂ q₂ ((h₂ r₂).mpr rfl)
    exact hne ((h₂ q₀).mp hq₀)

end IntegrableSystems.Simplex.GaugeClass4
