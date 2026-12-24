/-
Author: Anders Houlberg, Ainders Math Lab, Copenhagen (ORCID: 0009-0001-5943-3957)
Lower bound of Theorem A and exclusion of the reverse winding branch.
-/
module

public import MiRCorridor.Corner

@[expose] public section

open Real Set

namespace MiRCorridor

/-- Core lower bound. Let `l, w > 0`, `R ≥ w/2`, `R ≥ (l-w)/2` and `c < (l+w)/√2`. If a forward path keeps the
body in the L-corridor of width `c` on `[a, b]`, with `θ a ≤ 0` and `θ b ≥ π/2`, then `c ≥ c*`. The start
heading need not be exactly `0`, and nothing is assumed about where the motion starts. -/
theorem lturn_core {l w R c a b : ℝ} {x y θ : ℝ → ℝ} (hl : 0 < l) (hw : 0 < w)
    (hR : w / 2 ≤ R) (hR' : (l - w) / 2 ≤ R) (hp : ForwardPath R x y θ) (hab : a ≤ b)
    (ha : θ a ≤ 0) (hb : π / 2 ≤ θ b)
    (hin : ∀ t ∈ Icc a b, BodyIn l w (x t) (y t) (θ t) (LRegion c))
    (hc : c < (l + w) / √2) : cStar l w R ≤ c := by
  have hR0 : 0 < R := by linarith
  obtain ⟨φ, hφ0, hφ1, hρ, hs, hk⟩ := exists_phi hl hw hR0
  have hcosφ : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩
  have hφ4 : π / 4 ≤ φ := by
    by_contra h
    have h1 : sin φ < sin (π / 4) :=
      sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) (not_le.1 h)
    have h2 : cos (π / 4) < cos φ := cos_lt_cos_of_nonneg_of_le_pi hφ0.le (by linarith [pi_pos])
      (not_le.1 h)
    rw [sin_pi_div_four] at h1
    rw [cos_pi_div_four] at h2
    nlinarith
  obtain ⟨s, e, has, hse, heb, hθs, hθe, hwin, -⟩ :=
    crossing hab (show π / 2 - φ ≤ φ by linarith) (hp.continuous hR0) (by linarith) (by linarith)
  obtain ⟨m, hm, hθm⟩ := intermediate_value_Icc hse (hp.continuous hR0).continuousOn
    (show π / 4 ∈ Icc (θ s) (θ e) from ⟨by rw [hθs]; linarith, by rw [hθe]; exact hφ4⟩)
  have hwin' : ∀ t ∈ Icc s e, θ t ∈ Icc 0 (π / 2) := fun t ht =>
    ⟨by linarith [(hwin t ht).1], by linarith [(hwin t ht).2]⟩
  -- progress in x from heading 45° to heading φ
  have hX := progress hR0 hm.2 hp.hx hp.lip fun t ht => hwin' t ⟨hm.1.trans ht.1, ht.2⟩
  -- progress in y from heading 90° - φ to heading 45°
  have hY := progress (a := -m) (b := -s) hR0
    (neg_le_neg hm.1) hp.swap.hx hp.swap.lip (fun t ht => by
      have := hwin' (-t) ⟨by linarith [ht.2], by linarith [ht.1, hm.2]⟩
      exact ⟨by linarith [this.2], by linarith [this.1]⟩)
  simp only [neg_neg, sin_pi_div_two_sub] at hY
  rw [hθe, hθm, sin_pi_div_four] at hX
  rw [hθs, hθm, cos_pi_div_two_sub, cos_pi_div_four] at hY
  have hl2 : |l / 2| ≤ l / 2 := (abs_of_pos (by positivity)).le
  have hw2 : |w / 2| ≤ w / 2 := (abs_of_pos (by positivity)).le
  have hl2' : |-(l / 2)| ≤ l / 2 := by rwa [abs_neg]
  have hw2' : |-(w / 2)| ≤ w / 2 := by rwa [abs_neg]
  -- outer walls
  have hE := (hin e ⟨has.trans hse, heb⟩ (l / 2) (w / 2) hl2 hw2).1
  have hS := (hin s ⟨has, hse.trans heb⟩ (-(l / 2)) (w / 2) hl2' hw2).2.1
  rw [hθe] at hE
  rw [hθs, sin_pi_div_two_sub, cos_pi_div_two_sub] at hS
  have hmem : m ∈ Icc a b := ⟨has.trans hm.1, hm.2.trans heb⟩
  have h2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have hq : 0 < √2 := sqrt_pos.2 (by norm_num)
  have hc' : c < (l + w) * (√2 / 2) := by
    calc c < (l + w) / √2 := hc
      _ = _ := by field_simp; linarith
  -- inner corner at heading 45°
  have hcorner : w * (√2 / 2) ≤ x m + y m := by
    have hfo := (hin m hmem (l / 2) (w / 2) hl2 hw2).1
    have hro := (hin m hmem (-(l / 2)) (w / 2) hl2' hw2).2.1
    have hfr := (hin m hmem (l / 2) (-(w / 2)) hl2 hw2').2.2
    rw [hθm, sin_pi_div_four, cos_pi_div_four] at hfo hro hfr
    have key := corner_static (l := l) (x := x m) (y := y m) (β := π / 4) hw
      (by rw [cos_pi_div_four]; positivity)
      (fun u v hu hv => by have := (hin m hmem u v hu hv).2.2; rwa [hθm] at this)
      (by rw [sin_pi_div_four, cos_pi_div_four]; by_contra h; linarith)
      (by
        rw [sin_pi_div_four, cos_pi_div_four]
        rcases hfr with h | h
        · linarith
        · exfalso; linarith)
    rw [sin_pi_div_four, cos_pi_div_four] at key
    have : (x m + y m) * (√2 / 2) * √2 = x m + y m := by linear_combination (x m + y m) / 2 * h2
    calc w * (√2 / 2) = w / 2 * √2 := by ring
      _ ≤ (x m * (√2 / 2) + y m * (√2 / 2)) * √2 := mul_le_mul_of_nonneg_right key hq.le
      _ = x m + y m := by rw [← this]; ring
  have hq' : (R - w / 2) / √2 = (R - w / 2) * (√2 / 2) := div_sqrt_two _
  have hid : (R + w / 2) * sin φ + l / 2 * cos φ = rho l w R := by
    rw [← hs, ← hk]; linear_combination rho l w R * sin_sq_add_cos_sq φ
  unfold cStar
  rw [hq']
  have e1 : (R + w / 2) * sin φ - R * (√2 / 2) + l / 2 * cos φ ≤ c - x m := by linarith
  have e2 : (R + w / 2) * sin φ - R * (√2 / 2) + l / 2 * cos φ ≤ c - y m := by linarith
  linarith

/-- **Reverse winding exclusion.** Let `l, w, R > 0`; `R ≥ w/2` is not needed. If a forward path keeps the
body in the L-corridor of width `c` on `[a, b]`, with `θ a ≥ 0` and `θ b ≤ -π/2`, then
`c ≥ R + (l + w)/2`. This covers the `-270°` way round the corner. -/
theorem reverse_winding {l w R c a b : ℝ} {x y θ : ℝ → ℝ} (hl : 0 < l) (hw : 0 < w)
    (hR0 : 0 < R) (hp : ForwardPath R x y θ) (hab : a ≤ b) (ha : 0 ≤ θ a) (hb : θ b ≤ -(π / 2))
    (hin : ∀ t ∈ Icc a b, BodyIn l w (x t) (y t) (θ t) (LRegion c)) : R + (l + w) / 2 ≤ c := by
  obtain ⟨s, e, has, hse, heb, hθs, hθe, hwin, -⟩ :=
    crossing (α := 0) (β := π / 2) hab (by positivity) (hp.mirror.continuous hR0)
      (by linarith) (by linarith)
  have hX := progress hR0 hse hp.mirror.hx hp.mirror.lip hwin
  have hY := progress (a := -e) (b := -s) hR0 (neg_le_neg hse) hp.mirror.swap.hx hp.mirror.swap.lip
    (fun t ht => by
      have := hwin (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact ⟨by linarith [this.2], by linarith [this.1]⟩)
  simp only [neg_neg, sin_pi_div_two_sub] at hX hY
  have hs' : θ s = 0 := by linarith
  have he' : θ e = -(π / 2) := by linarith
  rw [hs', he'] at hX hY
  simp only [neg_neg, neg_zero, sin_pi_div_two, sin_zero, cos_zero, cos_pi_div_two] at hX hY
  have hl2 : |l / 2| ≤ l / 2 := (abs_of_pos (by positivity)).le
  have hw2 : |w / 2| ≤ w / 2 := (abs_of_pos (by positivity)).le
  have hl2' : |-(l / 2)| ≤ l / 2 := by rwa [abs_neg]
  have hw2' : |-(w / 2)| ≤ w / 2 := by rwa [abs_neg]
  have hS := (hin s ⟨has, hse.trans heb⟩ (-(l / 2)) (-(w / 2)) hl2' hw2').2.2
  have hE1 := (hin e ⟨has.trans hse, heb⟩ (l / 2) (w / 2) hl2 hw2).2.1
  have hE2 := (hin e ⟨has.trans hse, heb⟩ (l / 2) (-(w / 2)) hl2 hw2').1
  rw [hs'] at hS
  rw [he'] at hE1 hE2
  simp only [sin_neg, cos_neg, sin_pi_div_two, cos_pi_div_two, sin_zero, cos_zero] at hS hE1 hE2
  rcases hS with h | h <;> linarith

/-- For `l, w > 0` and `R ≥ w/2`, the reverse-winding threshold `R + (l + w)/2` exceeds `c*`. -/
theorem cStar_lt_reverse {l w R : ℝ} (hl : 0 < l) (hw : 0 < w) (hR : w / 2 ≤ R) :
    cStar l w R < R + (l + w) / 2 := by
  have h1 : rho l w R < R + (l + w) / 2 := by
    rw [rho, sqrt_lt' (by linarith)]
    nlinarith [mul_pos hl (show 0 < R + w / 2 by linarith)]
  have h2 : 0 ≤ (R - w / 2) / √2 := div_nonneg (by linarith) (sqrt_nonneg _)
  unfold cStar; linarith

/-- **Theorem A, lower bound.** Let `l, w > 0`, `R ≥ w/2`, `R ≥ (l-w)/2` and `c* ≤ (l+w)/√2`. Every traversal in
the sense of `LTurn` (start heading `0`, end heading `π/2 + 2πk` for any integer `k`) needs `c ≥ c*`. -/
theorem lturn_lower {l w R c a b : ℝ} {x y θ : ℝ → ℝ} (hl : 0 < l) (hw : 0 < w)
    (hR : w / 2 ≤ R) (hR' : (l - w) / 2 ≤ R) (hreg : cStar l w R ≤ (l + w) / √2)
    (h : LTurn l w R c x y θ a b) : cStar l w R ≤ c := by
  have hR0 : 0 < R := by linarith
  rcases le_or_gt ((l + w) / √2) c with hc | hc
  · exact hreg.trans hc
  obtain ⟨k, hk⟩ := h.end_heading
  rcases le_or_gt 0 k with h0 | h0
  · have : (0 : ℝ) ≤ k := by exact_mod_cast h0
    exact lturn_core hl hw hR hR' h.path h.hab h.start_heading.le
      (by rw [hk]; nlinarith [pi_pos]) h.inside hc
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
    exact (cStar_lt_reverse hl hw hR).le.trans
      (reverse_winding hl hw hR0 h.path h.hab h.start_heading.ge
        (by rw [hk]; nlinarith [pi_pos]) h.inside)

end MiRCorridor
