module

public import IntegrableSystems.Simplex.FourSimplex
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# A published Hirota-type 4-simplex map

Konstantinou-Rizos, *Electric network and Hirota type 4-simplex maps*,
arXiv:2303.13333v2, Proposition 4.1, equation (16), p. 6. Each of the ten factors
is a pair of field elements. The fourth output pair depends on the first two
input pairs, so this is not the trivial extension that leaves the fourth input fixed.

All statements concern the functional map identity, not scalar cube consistency.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.FourSimplex.Hirota

variable {K : Type*} [Field K]

/-- The common denominator `x₂ z₁ + x₁ z₂` in the source formula. -/
def denominator (x z : K × K) : K := x.2 * z.1 + x.1 * z.2

/-- The eight-component map `S₂`, equation (16). -/
def map (q : Quadruple (K × K)) : Quadruple (K × K) :=
  let x := q.1
  let y := q.2.1
  let z := q.2.2.1
  let t := q.2.2.2
  let D := denominator x z
  ((x.1 * y.1 * z.2 / D, y.2), (D / z.2, x.2),
    (x.2 * y.1 * z.1 * z.2 / (y.2 * D), z.2), (t.1 * x.2 / y.2, t.2))

/-- Exactly the local factors appearing in the denominators of equation (16). -/
def Domain (q : Quadruple (K × K)) : Prop :=
  denominator q.1 q.2.2.1 ≠ 0 ∧ q.2.1.2 ≠ 0 ∧ q.2.2.1.2 ≠ 0

/-- After a regular update, the new common denominator is the original `y₁ z₂`. -/
theorem denominator_map (q : Quadruple (K × K)) (hq : Domain q) :
    denominator (map q).1 (map q).2.2.1 = q.2.1.1 * q.2.2.1.2 := by
  rcases q with ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩, ⟨t₁, t₂⟩⟩
  rcases hq with ⟨hD, hy₂, hz₂⟩
  dsimp [map, denominator] at *
  have hD' : x₂ * z₁ + z₂ * x₁ ≠ 0 := by simpa only [mul_comm z₂ x₁] using hD
  field_simp [hD, hD', hy₂, hz₂]

/-- On the original domain, exactly two additional factors make the reverse step regular. -/
theorem domain_map_iff (q : Quadruple (K × K)) (hq : Domain q) :
    Domain (map q) ↔ q.1.2 ≠ 0 ∧ q.2.1.1 ≠ 0 := by
  change (denominator (map q).1 (map q).2.2.1 ≠ 0 ∧
    q.1.2 ≠ 0 ∧ q.2.2.1.2 ≠ 0) ↔ _
  rw [denominator_map q hq, mul_ne_zero_iff]
  constructor
  · rintro ⟨hm, hx, _⟩
    exact ⟨hx, hm.1⟩
  · rintro ⟨hx, hy⟩
    exact ⟨⟨hy, hq.2.2⟩, hx, hq.2.2⟩

/-- The original denominator domain together with the two factors needed for reversal. -/
def ReversibleDomain (q : Quadruple (K × K)) : Prop :=
  Domain q ∧ q.1.2 ≠ 0 ∧ q.2.1.1 ≠ 0

/-- This reversible domain is exactly the domain of two successive actual map evaluations. -/
theorem reversibleDomain_iff (q : Quadruple (K × K)) :
    ReversibleDomain q ↔ Domain q ∧ Domain (map q) := by
  constructor
  · rintro ⟨hq, hx, hy⟩
    exact ⟨hq, (domain_map_iff q hq).mpr ⟨hx, hy⟩⟩
  · rintro ⟨hq, hm⟩
    exact ⟨hq, (domain_map_iff q hq).mp hm⟩

/-- The involution asserted in §4.2, p. 7, with both evaluation domains explicit. -/
theorem map_involutive (q : Quadruple (K × K)) (hq : Domain q) (hm : Domain (map q)) :
    map (map q) = q := by
  obtain ⟨hx₂, hy₁⟩ := (domain_map_iff q hq).mp hm
  rw [map, denominator_map q hq]
  rcases q with ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩, ⟨t₁, t₂⟩⟩
  rcases hq with ⟨hD, hy₂, hz₂⟩
  dsimp [map, denominator] at *
  ext <;> field_simp

/-- An update remains in the reversible domain, so iteration continues without singular steps. -/
theorem reversibleDomain_map (q : Quadruple (K × K)) (hq : ReversibleDomain q) :
    ReversibleDomain (map q) := by
  obtain ⟨hd, hm⟩ := (reversibleDomain_iff q).mp hq
  apply (reversibleDomain_iff (map q)).mpr
  exact ⟨hm, (map_involutive q hd hm).symm ▸ hd⟩

/-- The restricted map is an involution on its stable reversible domain. -/
theorem map_involutive_on (q : Quadruple (K × K)) (hq : ReversibleDomain q) :
    map (map q) = q :=
  map_involutive q hq.1 ((reversibleDomain_iff q).mp hq).2

variable (x : State (K × K))

local notation "a" => Prod.fst (x 0)
local notation "b" => Prod.fst (x 1)
local notation "c" => Prod.fst (x 2)
local notation "d" => Prod.fst (x 3)
local notation "e" => Prod.fst (x 4)
local notation "f" => Prod.fst (x 5)
local notation "g" => Prod.fst (x 6)
local notation "h" => Prod.fst (x 7)
local notation "i" => Prod.fst (x 8)
local notation "j" => Prod.fst (x 9)
local notation "A" => Prod.snd (x 0)
local notation "B" => Prod.snd (x 1)
local notation "C" => Prod.snd (x 2)
local notation "D" => Prod.snd (x 3)
local notation "E" => Prod.snd (x 4)
local notation "F" => Prod.snd (x 5)
local notation "G" => Prod.snd (x 6)
local notation "H" => Prod.snd (x 7)
local notation "I" => Prod.snd (x 8)
local notation "J" => Prod.snd (x 9)

/-- First left-path denominator. -/
def L : K := A * c + a * C
/-- Denominator on support D before the other nonlinear updates. -/
def N : K := C * h + c * H
/-- Numerator of the second left-path denominator. -/
def P : K := B * f * L x + a * b * C * F
/-- Numerator arising from the middle right-path update. -/
def Q : K := b * F * N x + B * f * h * C
/-- Common polynomial controlling the two middle updates. -/
def T : K := A * C * h + L x * H
/-- First right-path denominator, on support E. -/
def R : K := D * i + d * I

/-- Explicit nonvanishing factors needed by both five-step paths. -/
structure Regular : Prop where
  hA : A ≠ 0
  hB : B ≠ 0
  hC : C ≠ 0
  hE : E ≠ 0
  hF : F ≠ 0
  hG : G ≠ 0
  hH : H ≠ 0
  hI : I ≠ 0
  hL : L x ≠ 0
  hN : N x ≠ 0
  hP : P x ≠ 0
  hQ : Q x ≠ 0
  hT : T x ≠ 0
  hR : R x ≠ 0

theorem factor_left : h * C * P x + b * c * F * T x = L x * Q x := by
  unfold P T L Q N
  ring

theorem factor_right : B * c * f * T x + a * C * Q x = N x * P x := by
  unfold P T L Q N
  ring

theorem T_right : T x = A * N x + a * C * H := by
  unfold T L N
  ring

/-- First normalized state on the A, B, C, D, E path. -/
def left₁Form : State (K × K) :=
  ![(a * b * C / L x, B), (L x / C, A), (A * b * c * C / (B * L x), C),
    (d * A / B, D), (e, E), (f, F), (g, G), (h, H), (i, I), (j, J)]

/-- Second normalized state on the forward support path. -/
def left₂Form : State (K × K) :=
  ![(a * b * e * C * F / P x, E), (L x / C, A),
    (A * b * c * C / (B * L x), C), (d * A / B, D), (P x / (F * L x), B),
    (e * f * B * F * L x / (E * P x), F), (g * B / E, G), (h, H), (i, I), (j, J)]

/-- Third normalized state on the forward support path. -/
def left₃Form : State (K × K) :=
  ![(a * b * e * C * F / P x, E), (H * P x / (F * T x), B),
    (A * b * c * C / (B * L x), C), (d * A / B, D), (T x / (C * H), A),
    (e * f * B * F * L x / (E * P x), F), (g * B / E, G),
    (A * h * C * H * P x / (B * F * L x * T x), H), (i * A / B, I), (j, J)]

/-- Fourth normalized state on the forward support path. -/
def left₄Form : State (K × K) :=
  ![(a * b * e * C * F / P x, E), (H * P x / (F * T x), B),
    (b * c * e * f * B * F ^ 2 * T x / (E * P x * Q x), F),
    (d * A / B, D), (T x / (C * H), A), (A * C * Q x / (B * F * T x), C),
    (g * B / E, G), (e * f * h * B * C * H / (E * Q x), H),
    (i * A / B, I), (j * C / F, J)]

/-- First normalized state on the reversed support path. -/
def right₁Form : State (K × K) :=
  ![(a, A), (b, B), (c, C), (d * g * I / R x, G), (e, E), (f, F),
    (R x / I, D), (h, H), (D * g * i * I / (G * R x), I), (j * D / G, J)]

/-- Second normalized state on the reversed support path. -/
def right₂Form : State (K × K) :=
  ![(a, A), (b, B), (c * f * H / N x, F), (d * g * I / R x, G), (e, E),
    (N x / H, C), (R x / I, D), (C * f * h * H / (F * N x), H),
    (D * g * i * I / (G * R x), I), (j * C * D / (F * G), J)]

/-- Third normalized state on the reversed support path. -/
def right₃Form : State (K × K) :=
  ![(a, A), (b * e * F * N x / Q x, E), (c * f * H / N x, F),
    (d * g * I / R x, G), (Q x / (F * N x), B), (N x / H, C), (R x / I, D),
    (e * f * h * B * C * H / (E * Q x), H),
    (g * i * B * D * I / (E * G * R x), I), (j * C * D / (F * G), J)]

/-- Fourth normalized state on the reversed support path. -/
def right₄Form : State (K × K) :=
  ![(a * C * H * Q x / (F * N x * T x), B), (b * e * F * N x / Q x, E),
    (c * f * H / N x, F), (d * g * I / R x, G), (T x / (C * H), A),
    (A * C * Q x / (B * F * T x), C), (A * R x / (B * I), D),
    (e * f * h * B * C * H / (E * Q x), H),
    (g * i * B * D * I / (E * G * R x), I), (j * C * D / (F * G), J)]

/-- The common endpoint of the two five-step compositions. -/
def common : State (K × K) :=
  ![(a * b * e * C * F / P x, E), (H * P x / (F * T x), B),
    (b * c * e * f * B * F ^ 2 * T x / (E * P x * Q x), F),
    (d * g * B * I / (E * R x), G), (T x / (C * H), A),
    (A * C * Q x / (B * F * T x), C), (A * R x / (B * I), D),
    (e * f * h * B * C * H / (E * Q x), H),
    (g * i * B * D * I / (E * G * R x), I), (j * C * D / (F * G), J)]

theorem denominator_left₂ (hL : L x ≠ 0) :
    denominator (a * b * C / L x, B) (f, F) = P x / L x := by
  unfold denominator P
  field_simp

theorem denominator_left₃ (hC : C ≠ 0) :
    denominator (L x / C, A) (h, H) = T x / C := by
  unfold denominator T
  field_simp

theorem denominator_left₄ (hB : B ≠ 0) (hF : F ≠ 0) (hL : L x ≠ 0)
    (hT : T x ≠ 0) :
    denominator (A * b * c * C / (B * L x), C)
      (A * h * C * H * P x / (B * F * L x * T x), H) =
        A * C * H * Q x / (B * F * T x) := by
  unfold denominator
  field_simp
  unfold P T Q L N
  ring

theorem denominator_left₅ (hB : B ≠ 0) :
    denominator (d * A / B, D) (i * A / B, I) = A * R x / B := by
  unfold denominator R
  field_simp

theorem denominator_right₂ : denominator (c, C) (h, H) = N x := rfl

theorem denominator_right₃ (hF : F ≠ 0) (hN : N x ≠ 0) :
    denominator (b, B) (C * f * h * H / (F * N x), H) = H * Q x / (F * N x) := by
  unfold denominator Q
  field_simp
  ring

theorem denominator_right₄ (hH : H ≠ 0) :
    denominator (a, A) (N x / H, C) = T x / H := by
  rw [T_right]
  unfold denominator
  field_simp

theorem denominator_right₅ (hF : F ≠ 0) (hN : N x ≠ 0) (hT : T x ≠ 0) :
    denominator (a * C * H * Q x / (F * N x * T x), B) (c * f * H / N x, F) =
      H * P x / T x := by
  unfold denominator
  field_simp
  unfold P T Q L N
  ring

theorem stepA_eq : stepA map x = left₁Form x := by
  ext s <;> fin_cases s <;> rfl

theorem stepE_eq : stepE map x = right₁Form x := by
  ext s <;> fin_cases s <;> rfl

theorem stepB_left₁ (hL : L x ≠ 0) (hP : P x ≠ 0) :
    stepB map (left₁Form x) = left₂Form x := by
  ext s <;> fin_cases s <;>
    simp [stepB, left₁Form, left₂Form, onQuadruple, readQuadruple, map,
      denominator_left₂ x hL]
  all_goals field_simp

theorem stepC_left₂ (hC : C ≠ 0) (hF : F ≠ 0) (hL : L x ≠ 0) (hT : T x ≠ 0) :
    stepC map (left₂Form x) = left₃Form x := by
  ext s <;> fin_cases s <;>
    simp [stepC, left₂Form, left₃Form, onQuadruple, readQuadruple, map,
      denominator_left₃ x hC]
  all_goals field_simp

theorem stepD_right₁ : stepD map (right₁Form x) = right₂Form x := by
  ext s <;> fin_cases s <;>
    simp [stepD, right₁Form, right₂Form, onQuadruple, readQuadruple, map,
      denominator_right₂ x]
  all_goals ring

theorem stepD_left₃ (hr : Regular x) : stepD map (left₃Form x) = left₄Form x := by
  rcases hr with ⟨hA, hB, hC, hE, hF, hG, hH, hI, hL, hN, hP, hQ, hT, hR⟩
  ext s <;> fin_cases s <;>
    simp [stepD, left₃Form, left₄Form, onQuadruple, readQuadruple, map,
      denominator_left₄ x hB hF hL hT]
  all_goals field_simp

theorem stepE_left₄ (hr : Regular x) : stepE map (left₄Form x) = common x := by
  rcases hr with ⟨hA, hB, hC, hE, hF, hG, hH, hI, hL, hN, hP, hQ, hT, hR⟩
  ext s <;> fin_cases s <;>
    simp [stepE, left₄Form, common, onQuadruple, readQuadruple, map,
      denominator_left₅ x hB]
  all_goals field_simp

theorem stepC_right₂ (hr : Regular x) : stepC map (right₂Form x) = right₃Form x := by
  rcases hr with ⟨hA, hB, hC, hE, hF, hG, hH, hI, hL, hN, hP, hQ, hT, hR⟩
  ext s <;> fin_cases s <;>
    simp [stepC, right₂Form, right₃Form, onQuadruple, readQuadruple, map,
      denominator_right₃ x hF hN]
  all_goals field_simp

theorem stepB_right₃ (hr : Regular x) : stepB map (right₃Form x) = right₄Form x := by
  rcases hr with ⟨hA, hB, hC, hE, hF, hG, hH, hI, hL, hN, hP, hQ, hT, hR⟩
  ext s <;> fin_cases s <;>
    simp [stepB, right₃Form, right₄Form, onQuadruple, readQuadruple, map,
      denominator_right₄ x hH]
  all_goals field_simp

theorem stepA_right₄ (hr : Regular x) : stepA map (right₄Form x) = common x := by
  rcases hr with ⟨hA, hB, hC, hE, hF, hG, hH, hI, hL, hN, hP, hQ, hT, hR⟩
  ext s <;> fin_cases s <;>
    simp [stepA, right₄Form, common, onQuadruple, readQuadruple, map,
      denominator_right₅ x hF hN hT]
  all_goals field_simp

/-- The full forward composition equals the common twenty-coordinate normal form. -/
theorem leftPath_eq_common (hr : Regular x) : leftPath map x = common x := by
  rw [leftPath, stepA_eq, stepB_left₁ x hr.hL hr.hP,
    stepC_left₂ x hr.hC hr.hF hr.hL hr.hT, stepD_left₃ x hr, stepE_left₄ x hr]

/-- The reversed composition has the same twenty-coordinate normal form. -/
theorem rightPath_eq_common (hr : Regular x) : rightPath map x = common x := by
  rw [rightPath, stepE_eq, stepD_right₁, stepC_right₂ x hr, stepB_right₃ x hr,
    stepA_right₄ x hr]

/-- The five supported maps satisfy the published functional 4-simplex identity. -/
theorem fourSimplex (hr : Regular x) : leftPath map x = rightPath map x :=
  (leftPath_eq_common x hr).trans (rightPath_eq_common x hr).symm

/-- The polynomial conditions guarantee every denominator on both actual paths is nonzero. -/
theorem pathsRegular_of_regular (hr : Regular x) : PathsRegular map Domain x := by
  simp only [PathsRegular, stepA_eq, stepB_left₁ x hr.hL hr.hP,
    stepC_left₂ x hr.hC hr.hF hr.hL hr.hT, stepD_left₃ x hr,
    stepE_eq, stepD_right₁, stepC_right₂ x hr, stepB_right₃ x hr]
  simp [Domain, readQuadruple, left₁Form, left₂Form, left₃Form, left₄Form,
    right₁Form, right₂Form, right₃Form, right₄Form,
    denominator_left₂ x hr.hL, denominator_left₃ x hr.hC,
    denominator_left₄ x hr.hB hr.hF hr.hL hr.hT, denominator_left₅ x hr.hB,
    denominator_right₂ x, denominator_right₃ x hr.hF hr.hN,
    denominator_right₄ x hr.hH, denominator_right₅ x hr.hF hr.hN hr.hT,
    show denominator (x 0) (x 2) = L x from rfl,
    show denominator (x 3) (x 8) = R x from rfl,
    hr.hA, hr.hB, hr.hC, hr.hE, hr.hF,
    hr.hG, hr.hH, hr.hI, hr.hL, hr.hN, hr.hP, hr.hQ, hr.hT, hr.hR]

/-- Conversely, the actual path domains force every declared nonvanishing condition. -/
theorem regular_of_pathsRegular (hp : PathsRegular map Domain x) : Regular x := by
  rcases hp with ⟨hl₁, hl₂, hl₃, hl₄, _, hr₁, hr₂, hr₃, _, _⟩
  have hL : L x ≠ 0 := hl₁.1
  have hB : B ≠ 0 := hl₁.2.1
  have hC : C ≠ 0 := hl₁.2.2
  have hR : R x ≠ 0 := hr₁.1
  have hG : G ≠ 0 := hr₁.2.1
  have hI : I ≠ 0 := hr₁.2.2
  rw [stepA_eq] at hl₂
  have hE : E ≠ 0 := hl₂.2.1
  have hF : F ≠ 0 := hl₂.2.2
  have hP : P x ≠ 0 :=
    (div_ne_zero_iff.mp ((denominator_left₂ x hL) ▸ hl₂.1)).1
  rw [stepA_eq, stepB_left₁ x hL hP] at hl₃
  have hH : H ≠ 0 := hl₃.2.2
  have hT : T x ≠ 0 :=
    (div_ne_zero_iff.mp ((denominator_left₃ x hC) ▸ hl₃.1)).1
  rw [stepE_eq] at hr₂
  have hN : N x ≠ 0 := hr₂.1
  rw [stepE_eq, stepD_right₁] at hr₃
  have hqD : H * Q x / (F * N x) ≠ 0 := (denominator_right₃ x hF hN) ▸ hr₃.1
  have hQ : Q x ≠ 0 := (mul_ne_zero_iff.mp (div_ne_zero_iff.mp hqD).1).2
  rw [stepA_eq, stepB_left₁ x hL hP, stepC_left₂ x hC hF hL hT] at hl₄
  have haD : A * C * H * Q x / (B * F * T x) ≠ 0 :=
    (denominator_left₄ x hB hF hL hT) ▸ hl₄.1
  have hA : A ≠ 0 := by
    intro hz
    simp [hz] at haD
  exact ⟨hA, hB, hC, hE, hF, hG, hH, hI, hL, hN, hP, hQ, hT, hR⟩

/-- The explicit regular set is exactly the simultaneous domain of the two five-step paths. -/
theorem regular_iff_pathsRegular : Regular x ↔ PathsRegular map Domain x :=
  ⟨pathsRegular_of_regular x, regular_of_pathsRegular x⟩

/-- The published identity assumes only that all ten actual local updates are defined. -/
theorem fourSimplex_of_pathsRegular (hp : PathsRegular map Domain x) :
    leftPath map x = rightPath map x := fourSimplex x (regular_of_pathsRegular x hp)

/-- The simultaneous path domain contains the rational configuration of ten unit pairs. -/
theorem regular_one : Regular (fun _ : Fin 10 ↦ ((1 : ℚ), (1 : ℚ))) := by
  constructor <;> norm_num [L, N, P, Q, T, R]

/-- Nonemptiness is explicit, separately from the conditional functional identity. -/
theorem pathsRegular_nonempty :
    ∃ y : State (ℚ × ℚ), PathsRegular map Domain y :=
  ⟨fun _ ↦ (1, 1), pathsRegular_of_regular _ regular_one⟩

/-- A regular input at which the fourth pair changes, unlike a trivial fixed-factor extension. -/
theorem fourth_pair_changes :
    ∃ q : Quadruple (ℚ × ℚ), Domain q ∧ (map q).2.2.2 ≠ q.2.2.2 := by
  refine ⟨((1, 2), (1, 1), (1, 1), (1, 1)), ?_⟩
  norm_num [Domain, map, denominator]

end IntegrableSystems.Simplex.FourSimplex.Hirota
