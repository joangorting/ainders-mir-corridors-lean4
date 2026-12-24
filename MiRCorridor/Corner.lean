/-
Author: Anders Houlberg, Ainders Math Lab, Copenhagen (ORCID: 0009-0001-5943-3957)
Shared geometry of the rectangular body and an inner corner.
-/
module

public import MiRCorridor.Defs

@[expose] public section

open Real Set

namespace MiRCorridor

/-- For `l, w, R > 0` there is an angle `φ` in `(0, π/2)` with `ρ sin φ = R + w/2` and `ρ cos φ = l/2`, where
`ρ = rho l w R > 0`. An outer body corner reaches furthest towards its wall at this heading. -/
theorem exists_phi {l w R : ℝ} (hl : 0 < l) (hw : 0 < w) (hR : 0 < R) :
    ∃ φ, 0 < φ ∧ φ < π / 2 ∧ 0 < rho l w R ∧ rho l w R * sin φ = R + w / 2 ∧
      rho l w R * cos φ = l / 2 := by
  have hρ2 : rho l w R ^ 2 = (R + w / 2) ^ 2 + (l / 2) ^ 2 := sq_sqrt (by positivity)
  have hρ : 0 < rho l w R := sqrt_pos.2 (by positivity)
  have hlt : l / 2 < rho l w R := by nlinarith [sq_nonneg (R + w / 2), mul_pos hR hw]
  have h1 : l / 2 / rho l w R < 1 := (div_lt_one hρ).2 hlt
  have h0 : 0 < l / 2 / rho l w R := by positivity
  refine ⟨arccos (l / 2 / rho l w R), arccos_pos.2 h1, arccos_lt_pi_div_two.2 h0, hρ, ?_, ?_⟩
  · rw [sin_arccos]
    have : 1 - (l / 2 / rho l w R) ^ 2 = ((R + w / 2) / rho l w R) ^ 2 := by
      field_simp
      linarith
    rw [this, sqrt_sq (by positivity)]
    field_simp
  · rw [cos_arccos (by linarith) h1.le]
    field_simp

/-- Cauchy-Schwarz against a unit vector: if `ρ ≥ 0`, `A² + B² ≤ ρ²` and `S² + K² = 1`, then
`A S + B K ≤ ρ`. -/
theorem dot_le {A B S K ρ : ℝ} (hρ : 0 ≤ ρ) (h : A ^ 2 + B ^ 2 ≤ ρ ^ 2) (hs : S ^ 2 + K ^ 2 = 1) :
    A * S + B * K ≤ ρ := by
  refine le_of_sq_le_sq ?_ hρ
  nlinarith [sq_nonneg (A * K - B * S)]

theorem rho_sq (l w R : ℝ) : rho l w R ^ 2 = (R + w / 2) ^ 2 + (l / 2) ^ 2 := sq_sqrt (by positivity)

theorem rho_nonneg (l w R : ℝ) : 0 ≤ rho l w R := sqrt_nonneg _

theorem rho_bounds (l w R : ℝ) :
    l / 2 ≤ rho l w R ∧ R + w / 2 ≤ rho l w R :=
  ⟨le_sqrt_of_sq_le (by nlinarith [sq_nonneg (R + w / 2)]),
   le_sqrt_of_sq_le (by nlinarith [sq_nonneg (l / 2)])⟩

/-- For `w > 0` and `R ≥ w/2`, body points (`|u| ≤ l/2`, `|v| ≤ w/2`) on an arc of radius `R` stay within
distance `rho l w R` of the turning centre. -/
theorem radius_le {l w R u v : ℝ} (hw : 0 < w) (hR : w / 2 ≤ R) (hu : |u| ≤ l / 2)
    (hv : |v| ≤ w / 2) : (R + v) ^ 2 + u ^ 2 ≤ rho l w R ^ 2 := by
  rw [rho_sq]
  have h1 := abs_le.1 hv
  have h2 : u ^ 2 ≤ (l / 2) ^ 2 := sq_le_sq' (abs_le.1 hu).1 (abs_le.1 hu).2
  nlinarith

theorem div_sqrt_two (r : ℝ) : r / √2 = r * (√2 / 2) := by
  have h2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  rw [div_eq_iff (by positivity)]
  linear_combination (-(r / 2)) * h2

/-- Let `R ≥ w/2`, `v ≥ -w/2`, and let `(S, K)`, `(A, B)` be unit vectors with `S, K ≥ 0`. A body point
`(u, v)` on an arc of radius `R` does not enter the open quadrant below the point at distance `R - w/2`
from the turning centre in direction `(A, B)`. -/
theorem arc_corner {R w u v S K A B : ℝ} (hR : w / 2 ≤ R) (hv : -(w / 2) ≤ v) (hS : 0 ≤ S)
    (hK : 0 ≤ K) (hSK : S ^ 2 + K ^ 2 = 1) (hAB : A ^ 2 + B ^ 2 = 1) :
    (R - w / 2) * A ≤ (R + v) * S + u * K ∨ (R - w / 2) * B ≤ (R + v) * K - u * S := by
  by_contra hneg
  rw [not_or, not_le, not_le] at hneg
  obtain ⟨a1, a2⟩ := hneg
  have hr0 : 0 ≤ R - w / 2 := by linarith
  have a3 : A * S + B * K ≤ 1 := by nlinarith [sq_nonneg (S - A), sq_nonneg (K - B)]
  have a4 : R + v = ((R + v) * S + u * K) * S + ((R + v) * K - u * S) * K := by
    linear_combination (-(R + v)) * hSK
  have b1 := mul_le_mul_of_nonneg_right a1.le hS
  have b2 := mul_le_mul_of_nonneg_right a2.le hK
  have b3 := mul_le_mul_of_nonneg_left a3 hr0
  rcases hS.lt_or_eq with h | h
  · have := mul_lt_mul_of_pos_right a1 h
    linarith
  · have hK' : 0 < K := by
      rcases hK.lt_or_eq with h' | h'
      · exact h'
      · rw [← h, ← h'] at hSK; norm_num at hSK
    have := mul_lt_mul_of_pos_right a2 hK'
    linarith

/-- If `0 ≤ B ≤ A` and `A² + B² = 1`, some angle in `[π/4, π/2]` has sine `A` and cosine `B`. -/
theorem exists_angle {A B : ℝ} (hB : 0 ≤ B) (hBA : B ≤ A) (h : A ^ 2 + B ^ 2 = 1) :
    ∃ α, π / 4 ≤ α ∧ α ≤ π / 2 ∧ sin α = A ∧ cos α = B := by
  have hB1 : B ≤ 1 := by nlinarith
  have h0 : 0 ≤ arccos B := arccos_nonneg B
  have h1 : arccos B ≤ π / 2 := arccos_le_pi_div_two.2 hB
  have hc : cos (arccos B) = B := cos_arccos (by linarith) hB1
  have hsn : sin (arccos B) = A := by
    rw [sin_arccos, show 1 - B ^ 2 = A ^ 2 by linarith, sqrt_sq (by linarith)]
  refine ⟨arccos B, ?_, h1, hsn, hc⟩
  by_contra hlt
  have h3 : sin (arccos B) < sin (π / 4) :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) (not_le.1 hlt)
  have h4 : cos (π / 4) < cos (arccos B) :=
    cos_lt_cos_of_nonneg_of_le_pi h0 (by linarith [pi_pos]) (not_le.1 hlt)
  rw [hsn, sin_pi_div_four] at h3
  rw [hc, cos_pi_div_four] at h4
  linarith

/-- Static corner fact. Let `w > 0` and `cos β > 0`, and let the body avoid the open quadrant
`X < 0, Y < 0`. If its rear lower corner has `X < 0` and its front lower corner has `X ≥ 0`, then the origin
lies on or below the line of the lower body edge: `x sin β + y cos β ≥ w/2`. -/
theorem corner_static {l w x y β : ℝ} (hw : 0 < w) (hβ : 0 < cos β)
    (hin : BodyIn l w x y β fun X Y => 0 ≤ X ∨ 0 ≤ Y)
    (hr : x - l / 2 * cos β - w / 2 * sin β < 0) (hf : 0 ≤ x + l / 2 * cos β - w / 2 * sin β) :
    w / 2 ≤ x * sin β + y * cos β := by
  by_contra hneg
  rw [not_le] at hneg
  set σ := x * sin β + y * cos β - w / 2 with hσ
  have hσ0 : σ < 0 := by linarith
  set X := max (x - l / 2 * cos β - w / 2 * sin β) (σ / 2) with hX
  have hX0 : X < 0 := max_lt hr (by linarith)
  have hX1 : x - l / 2 * cos β - w / 2 * sin β ≤ X := le_max_left _ _
  have hX2 : σ / 2 ≤ X := le_max_right _ _
  set u := (X - x + w / 2 * sin β) / cos β with hu
  have hu' : u * cos β = X - x + w / 2 * sin β := by rw [hu]; field_simp
  have hub : |u| ≤ l / 2 := by
    rw [abs_le]
    constructor
    · by_contra h; nlinarith [mul_lt_mul_of_pos_right (not_le.1 h) hβ]
    · by_contra h; nlinarith [mul_lt_mul_of_pos_right (not_le.1 h) hβ]
  have hwb : |-(w / 2)| ≤ w / 2 := by rw [abs_neg, abs_of_pos (by positivity)]
  have key := hin u (-(w / 2)) hub hwb
  have hsk := sin_sq_add_cos_sq β
  have e1 : x + u * cos β + -(w / 2) * sin β = X := by rw [hu']; ring
  have e2 : (y - u * sin β + -(w / 2) * cos β) * cos β = σ - X * sin β := by
    have : u * sin β * cos β = (X - x + w / 2 * sin β) * sin β := by rw [← hu']; ring
    rw [hσ]; linear_combination -this - w / 2 * hsk
  rw [e1] at key
  have hY : 0 ≤ y - u * sin β + -(w / 2) * cos β := key.resolve_left (not_le.2 hX0)
  have : 0 ≤ σ - X * sin β := by rw [← e2]; positivity
  nlinarith [sin_le_one β, neg_one_le_sin β]

end MiRCorridor
