module

public import IntegrableSystems.Simplex.TrackT.EulerPotentialSolution
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Constructive local converse for the corrected Euler potential

On the original nonzero potential chart, the signed branch equations reconstruct the
Euler rotations over an algebraically closed field. The supplied branch variable is
preserved, including when one of the initial sine coordinates vanishes. This is local
algebraic reconstruction; no coherent choice of signs on a lattice is asserted.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.EulerPotentialConverse

open EulerPotentialBridge EulerPotentialSolution GroupTetrahedronMaps
open IntegrableSystems.CubeType.Hyperdet

variable {K : Type*} [Field K]

/-- Cosines reconstructed from the four independent cosine coordinates. -/
def reconstructedCosines (a b c d : K) : Fin 6 → K :=
  ![a, b, c, a * b / d, d, b * c / d]

/-- Sines reconstructed from the initial triple and the shifted middle sine. -/
def reconstructedSines (a c d u t v w : K) : Fin 6 → K :=
  ![u, t, v, (u * c + a * t * v) / d, w, (a * v + u * t * c) / d]

/-- The local Euler decomposition is explicit on the nonzero shifted-middle-cosine chart. -/
theorem reconstructed_matrices (a b c d u t v w : K) (hd : d ≠ 0)
    (ha : a ^ 2 + u ^ 2 = 1) (hb : b ^ 2 + t ^ 2 = 1)
    (hc : c ^ 2 + v ^ 2 = 1) (hdw : d ^ 2 + w ^ 2 = 1)
    (hw : w = a * t * c - u * v) :
    EulerMatrices (reconstructedCosines a b c d) (reconstructedSines a c d u t v w) := by
  have ha' : a ^ 2 = 1 - u ^ 2 := by linear_combination ha
  have hb' : b ^ 2 = 1 - t ^ 2 := by linear_combination hb
  have hc' : c ^ 2 = 1 - v ^ 2 := by linear_combination hc
  have ha3 : a ^ 3 = (1 - u ^ 2) * a := by rw [pow_succ, ha']
  have hc3 : c ^ 3 = (1 - v ^ 2) * c := by rw [pow_succ, hc']
  have hd' : d ^ 2 = 1 - (a * t * c - u * v) ^ 2 := by rw [← hw]; linear_combination hdw
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reconstructedCosines, reconstructedSines, rotation, emb12, emb13, emb23]
  all_goals field_simp [hd]
  all_goals try simp only [hd', hw]
  all_goals ring_nf
  all_goals try simp only [ha', hb', hc', ha3, hc3]
  all_goals ring

/-- The same formulas reconstruct all six rotation equations. -/
theorem reconstructed_rotations (a b c d u t v w : K) (hd : d ≠ 0)
    (ha : a ^ 2 + u ^ 2 = 1) (hb : b ^ 2 + t ^ 2 = 1)
    (hc : c ^ 2 + v ^ 2 = 1) (hdw : d ^ 2 + w ^ 2 = 1)
    (hw : w = a * t * c - u * v) :
    RotationCoordinates (reconstructedCosines a b c d) (reconstructedSines a c d u t v w) := by
  have ha' : a ^ 2 = 1 - u ^ 2 := by linear_combination ha
  have hb' : b ^ 2 = 1 - t ^ 2 := by linear_combination hb
  have hc' : c ^ 2 = 1 - v ^ 2 := by linear_combination hc
  have hd' : d ^ 2 = 1 - (a * t * c - u * v) ^ 2 := by rw [← hw]; linear_combination hdw
  intro i
  fin_cases i <;> simp [reconstructedCosines, reconstructedSines, ha, hb, hc, hdw]
  all_goals field_simp [hd]
  all_goals rw [hd']
  all_goals ring_nf
  all_goals simp only [ha', hb', hc']
  all_goals ring

/-- Four independent squared cosines determine all six corrected potential ratios. -/
theorem reconstructed_ratios {e : Fin 3 → K} {τ : Fin 8 → K}
    (hr : Regular e τ) (a b c d : K)
    (ha : a ^ 2 = e 2 * τ 0 * τ 4 / (τ 1 * τ 2))
    (hb : b ^ 2 = e 1 * τ 2 * τ 7 / (τ 4 * τ 6))
    (hc : c ^ 2 = e 0 * τ 0 * τ 6 / (τ 2 * τ 3))
    (hd : d ^ 2 = e 1 * τ 0 * τ 5 / (τ 1 * τ 3)) :
    CorrectedRatios e τ (reconstructedCosines a b c d) := by
  refine ⟨hc, hd, ha, ?_, hb, ?_⟩
  all_goals dsimp [reconstructedCosines]
  all_goals simp only [div_pow, mul_pow, ha, hb, hc, hd]
  all_goals field_simp [hr.1, hr.2]

/-- The potential radicand is the product of the three independent sine-square candidates. -/
theorem branchProduct_normalized {e : Fin 3 → K} {τ : Fin 8 → K}
    (hτ : ∀ i, τ i ≠ 0) (a c d : K)
    (ha : a ^ 2 = e 2 * τ 0 * τ 4 / (τ 1 * τ 2))
    (hc : c ^ 2 = e 0 * τ 0 * τ 6 / (τ 2 * τ 3))
    (hd : d ^ 2 = e 1 * τ 0 * τ 5 / (τ 1 * τ 3)) :
    branchProduct e τ = (τ 1 * τ 2 * τ 3)^2 * (1 - a^2) * (1 - c^2) * (1 - d^2) := by
  have hA := (eq_div_iff (mul_ne_zero (hτ 1) (hτ 2))).mp ha
  have hC := (eq_div_iff (mul_ne_zero (hτ 2) (hτ 3))).mp hc
  have hD := (eq_div_iff (mul_ne_zero (hτ 1) (hτ 3))).mp hd
  rw [branchProduct, ← hA, ← hC, ← hD]
  ring

/-- The normalized signed branch equation determines the missing initial sine. -/
theorem middle_rotation (a b c d u v w : K) (ha0 : a ≠ 0) (hc0 : c ≠ 0)
    (ha : a^2 + u^2 = 1) (hc : c^2 + v^2 = 1) (hd : d^2 + w^2 = 1)
    (hb : a^2 * c^2 * b^2 - a^2 - d^2 - c^2 + 2 = -2 * u * v * w) :
    b^2 + ((w + u * v) / (a * c))^2 = 1 := by
  field_simp [ha0, hc0]
  linear_combination hb + hd + v^2 * ha + (1 - a^2) * hc

/-- Square roots can be chosen with the prescribed product sign, including the zero-product
stratum. No nonzero assumption on any sine is needed. -/
theorem exists_signed_sines [IsAlgClosed K] (T a c d H : K) (hT : T ≠ 0)
    (hH : H^2 = T^2 * (1 - a^2) * (1 - c^2) * (1 - d^2)) :
    ∃ u v w : K, (a^2 + u^2 = 1) ∧ (c^2 + v^2 = 1) ∧
      (d^2 + w^2 = 1) ∧ -T * u * v * w = H := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (1 - a^2) (n := 2) (by decide)
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (1 - c^2) (n := 2) (by decide)
  have hnorm : H^2 = (T * (u * v))^2 * (1 - d^2) := by
    rw [hH, mul_pow, mul_pow, hu, hv]
    ring
  by_cases huv : u * v = 0
  · have hH0 : H = 0 := by
      apply (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
      simpa [huv] using hnorm
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (1 - d^2) (n := 2) (by decide)
    refine ⟨u, v, w, ?_, ?_, ?_, ?_⟩
    · linear_combination hu
    · linear_combination hv
    · linear_combination hw
    · calc
        -T * u * v * w = -T * (u * v) * w := by ring
        _ = H := by rw [huv, mul_zero, zero_mul, hH0]
  · obtain ⟨hu0, hv0⟩ := mul_ne_zero_iff.mp huv
    refine ⟨u, v, -H / (T * (u * v)), ?_, ?_, ?_, ?_⟩
    · linear_combination hu
    · linear_combination hv
    · rw [div_pow, neg_sq, hnorm]
      field_simp [hT, hu0, hv0]
      ring
    · field_simp [hT, hu0, hv0]

/-- Supplied roots and the exact branch sign give the full corrected Euler reconstruction.
This algebraic step works over any field and requires no nonzero sine coordinate. -/
theorem reconstruct_of_signed_roots {e : Fin 3 → K} {τ : Fin 8 → K} {H : K}
    (hr : Regular e τ) (hB : BranchRelation e τ H) (a b c d u v w : K)
    (ha : a^2 = e 2 * τ 0 * τ 4 / (τ 1 * τ 2))
    (hb : b^2 = e 1 * τ 2 * τ 7 / (τ 4 * τ 6))
    (hc : c^2 = e 0 * τ 0 * τ 6 / (τ 2 * τ 3))
    (hd : d^2 = e 1 * τ 0 * τ 5 / (τ 1 * τ 3))
    (hu : a^2 + u^2 = 1) (hv : c^2 + v^2 = 1) (hw : d^2 + w^2 = 1)
    (hH : -(τ 1 * τ 2 * τ 3) * u * v * w = H) :
    let C := reconstructedCosines a b c d
    let S := reconstructedSines a c d u ((w + u * v) / (a * c)) v w
    RotationCoordinates C S ∧ CorrectedRatios e τ C ∧ EulerMatrices C S ∧
      branchWitness τ S = H := by
  have hnz (i : Fin 3) (j k l m : Fin 8) : e i * τ j * τ k / (τ l * τ m) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (hr.1 i) (hr.2 j)) (hr.2 k))
      (mul_ne_zero (hr.2 l) (hr.2 m))
  have ha0 : a ≠ 0 := by
    intro hz
    apply hnz 2 0 4 1 2
    rw [← ha, hz]
    norm_num
  have hc0 : c ≠ 0 := by
    intro hz
    apply hnz 0 0 6 2 3
    rw [← hc, hz]
    norm_num
  have hd0 : d ≠ 0 := by
    intro hz
    apply hnz 1 0 5 1 3
    rw [← hd, hz]
    norm_num
  have hrat := reconstructed_ratios hr a b c d ha hb hc hd
  have hres := residual_from_ratios hr.2 hrat
  change branchResidual e τ = (τ 1 * τ 2 * τ 3) *
    (a^2 * c^2 * b^2 - a^2 - d^2 - c^2 + 2) at hres
  have hnorm : a^2 * c^2 * b^2 - a^2 - d^2 - c^2 + 2 = -2 * u * v * w := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (hr.2 1) (hr.2 2)) (hr.2 3))
    calc
      (τ 1 * τ 2 * τ 3) * (a^2 * c^2 * b^2 - a^2 - d^2 - c^2 + 2) =
          branchResidual e τ := hres.symm
      _ = 2 * H := hB.1
      _ = (τ 1 * τ 2 * τ 3) * (-2 * u * v * w) := by rw [← hH]; ring
  have hmid := middle_rotation a b c d u v w ha0 hc0 hu hv hw hnorm
  have hentry : w = a * ((w + u * v) / (a * c)) * c - u * v := by
    field_simp [ha0, hc0]
    ring
  refine ⟨reconstructed_rotations a b c d u _ v w hd0 hu hmid hv hw hentry,
    hrat, reconstructed_matrices a b c d u _ v w hd0 hu hmid hv hw hentry, ?_⟩
  simpa [branchWitness, reconstructedSines] using hH

/-- The original regular signed branch reconstructs all corrected Euler data over an
algebraically closed field, preserving the prescribed value of `H` exactly. -/
theorem exists_euler_of_branch [IsAlgClosed K] {e : Fin 3 → K} {τ : Fin 8 → K} {H : K}
    (_h2 : (2 : K) ≠ 0) (hr : Regular e τ) (hB : BranchRelation e τ H) :
    ∃ C S : Fin 6 → K, RotationCoordinates C S ∧ CorrectedRatios e τ C ∧
      EulerMatrices C S ∧ branchWitness τ S = H := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq
    (e 2 * τ 0 * τ 4 / (τ 1 * τ 2)) (n := 2) (by decide)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq
    (e 1 * τ 2 * τ 7 / (τ 4 * τ 6)) (n := 2) (by decide)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq
    (e 0 * τ 0 * τ 6 / (τ 2 * τ 3)) (n := 2) (by decide)
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq
    (e 1 * τ 0 * τ 5 / (τ 1 * τ 3)) (n := 2) (by decide)
  have hnorm : H^2 = (τ 1 * τ 2 * τ 3)^2 * (1 - a^2) * (1 - c^2) * (1 - d^2) :=
    hB.2.trans (branchProduct_normalized hr.2 a c d ha hc hd)
  obtain ⟨u, v, w, hu, hv, hw, hH⟩ := exists_signed_sines (τ 1 * τ 2 * τ 3) a c d H
    (mul_ne_zero (mul_ne_zero (hr.2 1) (hr.2 2)) (hr.2 3)) hnorm
  exact ⟨reconstructedCosines a b c d,
    reconstructedSines a c d u ((w + u * v) / (a * c)) v w,
    reconstruct_of_signed_roots hr hB a b c d u v w ha hb hc hd hu hv hw hH⟩

/-- Exact local equivalence with the signed Euler realization on the original chart. -/
theorem branch_iff_exists_euler [IsAlgClosed K] {e : Fin 3 → K} {τ : Fin 8 → K} {H : K}
    (h2 : (2 : K) ≠ 0) (hr : Regular e τ) :
    BranchRelation e τ H ↔ ∃ C S : Fin 6 → K, RotationCoordinates C S ∧
      CorrectedRatios e τ C ∧ EulerMatrices C S ∧ branchWitness τ S = H := by
  constructor
  · exact exists_euler_of_branch h2 hr
  · rintro ⟨C, S, hrot, hratio, hmatrix, hH⟩
    rw [← hH]
    exact branch_relation hr hrot hratio hmatrix

/-- In characteristic other than two, the hyperdeterminant selects the signed branch
`H = branchResidual / 2`; no square-root choice or nonzero potential assumption is needed. -/
theorem branch_of_hyperdet {e : Fin 3 → K} {τ : Fin 8 → K} (h2 : (2 : K) ≠ 0)
    (he : MvPolynomial.eval τ (hyperdetEta (e 0) (e 1) (e 2)) = 0) :
    BranchRelation e τ (branchResidual e τ / 2) := by
  have hid := branch_square_identity e τ
  rw [he, mul_zero] at hid
  constructor
  · field_simp [h2]
  · field_simp [h2]
    linear_combination hid

/-- Exact corrected local elimination over an algebraically closed field on the original
regular chart. This equivalence makes no claim about coherent lattice signs or potentials. -/
theorem hyperdet_eq_zero_iff_exists_euler [IsAlgClosed K]
    {e : Fin 3 → K} {τ : Fin 8 → K} (h2 : (2 : K) ≠ 0) (hr : Regular e τ) :
    MvPolynomial.eval τ (hyperdetEta (e 0) (e 1) (e 2)) = 0 ↔
      ∃ C S : Fin 6 → K, RotationCoordinates C S ∧ CorrectedRatios e τ C ∧ EulerMatrices C S := by
  constructor
  · intro he
    obtain ⟨C, S, hrot, hratio, hmatrix, _⟩ :=
      exists_euler_of_branch h2 hr (branch_of_hyperdet h2 he)
    exact ⟨C, S, hrot, hratio, hmatrix⟩
  · rintro ⟨C, S, hrot, hratio, hmatrix⟩
    exact hyperdet_of_euler hr hrot hratio hmatrix

/-- A nonzero signed branch on an explicit rational regular potential chart. -/
theorem nonzero_rational_branch_control :
    let τ : Fin 8 → ℚ := ![1, 1, 1, 1, 9/25, 369/625, 9/25, 81/625]
    Regular (fun _ ↦ 1) τ ∧ BranchRelation (fun _ ↦ 1) τ (256/625) ∧ (256/625 : ℚ) ≠ 0 := by
  norm_num [Regular, BranchRelation, branchResidual, branchProduct, Fin.forall_fin_succ]

end IntegrableSystems.Simplex.TrackT.EulerPotentialConverse
