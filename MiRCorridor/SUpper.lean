/-
Author: Anders Houlberg, Ainders Math Lab, Copenhagen (ORCID: 0009-0001-5943-3957)
S-corridor: two-arc witness, monotonicity in the width, and the interaction penalty.
-/
module

public import MiRCorridor.SCorridor

@[expose] public section

open Real Set

namespace MiRCorridor

/-- **Interaction theorem, upper bound.** Let `l, w, c > 0`, `R ≥ w/2`, `π/4 ≤ α ≤ π/2`,
`ρ - c ≤ (R - w/2) cos α`, `D ≥ R - w/2 + l/2` and `c - D + 2(R - w/2) cos α ≥ 0`. If the turning circles
belonging to `α` touch, `(c + 2(R - w/2) sin α)² + (c - D + 2(R - w/2) cos α)² = (2R)²`, then two tangent arcs
between straight legs of any length traverse the S-corridor, with all headings in `[0, π/2]`. -/
theorem sturn_tangent {l w R c D α : ℝ} (hl : 0 < l) (hw : 0 < w) (hR : w / 2 ≤ R) (hc0 : 0 < c)
    (hα4 : π / 4 ≤ α) (hα : α ≤ π / 2) (htop : rho l w R - c ≤ (R - w / 2) * cos α)
    (hD : R - w / 2 + l / 2 ≤ D) (hWy : 0 ≤ c - D + 2 * (R - w / 2) * cos α)
    (hcirc : (c + 2 * (R - w / 2) * sin α) ^ 2 + (c - D + 2 * (R - w / 2) * cos α) ^ 2 =
      (2 * R) ^ 2) : SFeasible l w R c D := by
  intro L
  have hπ := pi_pos
  have hR0 : 0 < R := by linarith
  have hr0 : 0 ≤ R - w / 2 := by linarith
  obtain ⟨hρl, hρw⟩ := rho_bounds l w R
  have hcα : 0 ≤ cos α := cos_nonneg_of_mem_Icc ⟨by linarith, hα⟩
  have hsc : cos α ≤ sin α := by
    rw [← sin_pi_div_two_sub]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) hα (by linarith)
  have hsα : 0 ≤ sin α := hcα.trans hsc
  have hside : rho l w R - c ≤ (R - w / 2) * sin α :=
    htop.trans (mul_le_mul_of_nonneg_left hsc hr0)
  have hrs : 0 ≤ (R - w / 2) * sin α := mul_nonneg hr0 hsα
  have hrc : (R - w / 2) * cos α ≤ R - w / 2 := mul_le_of_le_one_right hr0 (cos_le_one α)
  -- the common tangent direction
  set Wx := c + 2 * (R - w / 2) * sin α with hWx
  set Wy := c - D + 2 * (R - w / 2) * cos α with hWy'
  have hWx0 : 0 < Wx := by rw [hWx]; linarith
  have hWyR : Wy ≤ 2 * R := le_of_sq_le_sq (by linarith [sq_nonneg Wx]) (by linarith)
  have hWylt : Wy / (2 * R) < 1 := by
    rw [div_lt_one (by linarith)]
    refine lt_of_le_of_ne hWyR fun h => ?_
    rw [h] at hcirc; nlinarith [pow_pos hWx0 2]
  obtain ⟨P, hP0, hP1, hsP, hcP⟩ : ∃ P, 0 < P ∧ P ≤ π / 2 ∧ 2 * R * sin P = Wx ∧
      2 * R * cos P = Wy := by
    refine ⟨arccos (Wy / (2 * R)), arccos_pos.2 hWylt, arccos_le_pi_div_two.2 (by positivity), ?_, ?_⟩
    · rw [sin_arccos, show 1 - (Wy / (2 * R)) ^ 2 = (Wx / (2 * R)) ^ 2 by
        field_simp; linarith, sqrt_sq (by positivity)]
      field_simp
    · rw [cos_arccos (by linarith [show 0 ≤ Wy / (2 * R) by positivity]) hWylt.le]
      field_simp
  set Cx := -((R - w / 2) * sin α) with hCx
  set Cy := -((R - w / 2) * cos α) with hCy
  have hm : P + -(R * P) / R = 0 := by field_simp; ring
  have hRP : 0 < R * P := by positivity
  have q1 := straight hR0 Cx (Cy + R) 0 (-(R * P))
  have q2 := arcCW hR0 Cx Cy P
  have g1 := q1.glue (m := -(R * P)) q2 (by simp [hm]) (by simp [hm]) (by simp [hm])
  have hn : ¬ (0 : ℝ) ≤ -(R * P) := by linarith
  have ex : 2 * (Cx + R * sin P) = c := by rw [hCx]; linarith
  have ey : 2 * (Cy + R * cos P) = c - D := by rw [hCy]; linarith
  -- everything on the first half
  have half : ∀ t ≤ 0, (0 ≤ (if t ≤ -(R * P) then 0 else P + t / R) ∧
      (if t ≤ -(R * P) then 0 else P + t / R) ≤ π / 2) ∧
      BodyIn l w (if t ≤ -(R * P) then Cx + (t - -(R * P)) * cos 0 else Cx + R * sin (P + t / R))
        (if t ≤ -(R * P) then Cy + R - (t - -(R * P)) * sin 0 else Cy + R * cos (P + t / R))
        (if t ≤ -(R * P) then 0 else P + t / R) (SRegion c D) := by
    intro t ht
    by_cases h1 : t ≤ -(R * P)
    · simp only [h1, ite_true]
      refine ⟨⟨le_rfl, by positivity⟩, fun u v hu hv => ?_⟩
      have hu' := abs_le.1 hu
      have hv' := abs_le.1 hv
      simp only [sin_zero, cos_zero]
      exact ⟨by linarith, by linarith, Or.inr (by linarith), Or.inl (by linarith)⟩
    · simp only [h1, ite_false]
      have ht0 : 0 ≤ P + t / R := by
        have : -P ≤ t / R := by rw [le_div_iff₀ hR0]; linarith [not_le.1 h1]
        linarith
      have ht1 : P + t / R ≤ π / 2 := by
        have : t / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht hR0.le
        linarith
      refine ⟨⟨ht0, ht1⟩, fun u v hu hv => ?_⟩
      have hu' := abs_le.1 hu
      have hv' := abs_le.1 hv
      have hrad := radius_le (l := l) hw hR hu hv
      set τ := P + t / R
      have hs : 0 ≤ sin τ := sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith)
      have hk : 0 ≤ cos τ := cos_nonneg_of_mem_Icc ⟨by linarith, ht1⟩
      have hsk := sin_sq_add_cos_sq τ
      have e1 := dot_le (rho_nonneg l w R) hrad hsk
      have e2 := dot_le (A := R + v) (B := -u) (S := cos τ) (K := sin τ)
        (rho_nonneg l w R) (by linarith [neg_sq u]) (by linarith)
      have e3 : 0 ≤ (R + v) * cos τ := mul_nonneg (by linarith) hk
      have e4 : u * sin τ ≤ l / 2 := by
        have a1 := mul_le_mul_of_nonneg_right hu'.2 hs
        have a2 := mul_le_mul_of_nonneg_left (sin_le_one τ) hl.le
        linarith
      refine ⟨by linarith, by linarith, ?_, Or.inl (by linarith)⟩
      rcases arc_corner (u := u) (A := sin α) (B := cos α) hR hv'.1 hs hk hsk
        (sin_sq_add_cos_sq α) with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
  have g2 := g1.glue (m := 0) (g1.reflect c (c - D))
    (by simp only [hn, neg_zero, ite_false, zero_div, add_zero]; linarith)
    (by simp only [hn, neg_zero, ite_false, zero_div, add_zero]; linarith)
    (by simp only [neg_zero])
  set T := R * P + |L| + l / 2 + c with hT
  have hL := le_abs_self L
  have hL0 := abs_nonneg L
  have hT0 : -T ≤ 0 := by linarith
  have hT1 : -T ≤ -(R * P) := by linarith
  have hT2 : ¬ T ≤ 0 := by linarith
  refine ⟨_, _, _, -T, T, ⟨g2, by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [hT0, hT1, ite_true]
  · simp only [hT0, hT1, ite_true, cos_zero]; linarith
  · simp only [hT2, hT1, ite_true, ite_false]
  · simp only [hT2, hT1, ite_true, ite_false, cos_zero]; linarith
  · intro t _
    by_cases h0 : t ≤ 0
    · simp only [h0, ite_true]
      have := (half t h0).1
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · simp only [h0, ite_false]
      have := (half (-t) (by linarith [not_le.1 h0])).1
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · intro t _
    by_cases h0 : t ≤ 0
    · simp only [h0, ite_true]
      exact (half t h0).2
    · simp only [h0, ite_false]
      exact reflect_body (half (-t) (by linarith [not_le.1 h0])).2
  · simp only [hT0, hT1, ite_true, cos_zero]; linarith
  · simp only [hT2, hT1, ite_true, ite_false, cos_zero]; linarith

/-- Certificate form of the upper bound. Let `l, w, c > 0`, `R ≥ w/2`, `π/4 ≤ α₂ ≤ π/2`,
`ρ - c ≤ (R - w/2) cos α₂`, `D ≥ R - w/2 + l/2` and `c - D + 2(R - w/2) cos α₂ ≥ 0`. If the squared distance of
the turning centres is at most `(2R)²` for the angle `π/4` and at least `(2R)²` for `α₂`, then width `c`
suffices. -/
theorem sfeasible_of_cert {l w R c D α₂ : ℝ} (hl : 0 < l) (hw : 0 < w) (hR : w / 2 ≤ R)
    (hc0 : 0 < c) (hα4 : π / 4 ≤ α₂) (hα : α₂ ≤ π / 2)
    (htop : rho l w R - c ≤ (R - w / 2) * cos α₂)
    (hD : R - w / 2 + l / 2 ≤ D) (hWy : 0 ≤ c - D + 2 * (R - w / 2) * cos α₂)
    (h1 : (c + 2 * (R - w / 2) * (√2 / 2)) ^ 2 + (c - D + 2 * (R - w / 2) * (√2 / 2)) ^ 2 ≤
      (2 * R) ^ 2)
    (h2 : (2 * R) ^ 2 ≤
      (c + 2 * (R - w / 2) * sin α₂) ^ 2 + (c - D + 2 * (R - w / 2) * cos α₂) ^ 2) :
    SFeasible l w R c D := by
  have hc : Continuous fun α =>
      (c + 2 * (R - w / 2) * sin α) ^ 2 + (c - D + 2 * (R - w / 2) * cos α) ^ 2 := by fun_prop
  obtain ⟨α, hα', he⟩ := intermediate_value_Icc hα4 hc.continuousOn
    (show (2 * R) ^ 2 ∈ Icc _ _ from ⟨by simpa only [sin_pi_div_four, cos_pi_div_four] using h1, h2⟩)
  have hcos : cos α₂ ≤ cos α :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos, hα'.1]) (by linarith [pi_pos]) hα'.2
  have := mul_le_mul_of_nonneg_left hcos (show 0 ≤ R - w / 2 by linarith)
  exact sturn_tangent hl hw hR hc0 hα'.1 (hα'.2.trans hα) (by linarith) hD (by linarith) he

/-- Widening all aisles from `c` to `c' ≥ c`, with the jog `D` fixed, keeps the S-corridor traversable
(headings in `[-π/4, 3π/4]`). No other hypotheses. -/
theorem SFeasible.mono {l w R c c' D : ℝ} (hcc : c ≤ c') (h : SFeasible l w R c D) :
    SFeasible l w R c' D := by
  intro L
  obtain ⟨x, y, θ, a, b, h, ha, hb⟩ := h (|L| + (c' - c) + |c'| + |l|)
  have hL := le_abs_self L
  have hL0 := abs_nonneg L
  have hc' := le_abs_self c'
  have hc0 := abs_nonneg c'
  have hl1 := le_abs_self l
  have hl0 := abs_nonneg l
  have hs := h.start_pos
  have he := h.end_pos
  refine ⟨fun t => x t + (c' - c) / 2, fun t => y t + (c' - c) / 2, θ, a, b,
    ⟨⟨fun t => (h.path.hx t).add_const _, fun t => (h.path.hy t).add_const _, h.path.lip⟩, h.hab,
      h.start_heading, ?_, h.end_heading, ?_, h.window, fun t ht u v hu hv => ?_⟩, ?_, ?_⟩
  · linarith
  · linarith
  · obtain ⟨h1, h2, h3, h4⟩ := h.inside t ht u v hu hv
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · rcases h3 with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rcases h4 with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
  · linarith
  · linarith

/-- **Strict penalty.** Let `R > w/2` and `π/4 < α ≤ π/2`. If `ρ - c = (R - w/2) cos α`, then `c > c*`.
So the exact S-corridor width of `sturn_isLeast` is strictly larger than the L-turn width whenever
`α > π/4` and `R > w/2`. At `α = π/4` the same equation gives `c = c*`. -/
theorem strict_penalty {l w R c α : ℝ} (hR : w / 2 < R) (hα4 : π / 4 < α) (hα : α ≤ π / 2)
    (htop : rho l w R - c = (R - w / 2) * cos α) : cStar l w R < c := by
  have h := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith [pi_pos]) hα4
  rw [cos_pi_div_four] at h
  have := mul_lt_mul_of_pos_left h (sub_pos.2 hR)
  rw [cStar, div_sqrt_two]; linarith

/-- **Interaction theorem, exact form, for headings in `[-π/4, 3π/4]`.** Under the hypotheses below, `c` is
the least width that is feasible in the sense of `SFeasible`, for the S-corridor with jog `D`:
* `hw`, `hwl`, `hR`, `hR'`: `0 < w ≤ l`, `R ≥ w/2`, `R ≥ (l-w)/2`;
* `hα4`, `hα`, `hs`: `π/4 ≤ α ≤ π/2` and `w √2 ≤ l (sin α + cos α) + w (cos α - sin α)`;
* `hwc`, `hcD`, `hc`: `w < c ≤ D` and `c < l sin α + w cos α`;
* `htop`: the walls and corners fix `α` through `ρ - c = (R - w/2) cos α`;
* `hD`: `D ≥ R - w/2 + l/2`;
* `hsq`: `c sin α + (c - D) cos α < w`;
* `hWy`: `c - D + 2(R - w/2) cos α > 0`, which by `htop` says `D < 2ρ - c`;
* `hcirc`: the turning circles touch, `(c + 2(R - w/2) sin α)² + (c - D + 2(R - w/2) cos α)² = (2R)²`.

`strict_penalty` gives `c > c*` when also `α > π/4` and `R > w/2`. `sturn_isLeast_all` removes the heading
window when also `c < windowWidth l w R`. -/
theorem sturn_isLeast {l w R c D α : ℝ} (hw : 0 < w) (hwl : w ≤ l)
    (hR : w / 2 ≤ R) (hR' : (l - w) / 2 ≤ R) (hα4 : π / 4 ≤ α) (hα : α ≤ π / 2)
    (hs : w * √2 ≤ l * (sin α + cos α) + w * (cos α - sin α))
    (hwc : w < c) (hcD : c ≤ D) (hc : c < l * sin α + w * cos α)
    (htop : rho l w R - c = (R - w / 2) * cos α) (hD : R - w / 2 + l / 2 ≤ D)
    (hsq : c * sin α + (c - D) * cos α < w)
    (hWy : 0 < c - D + 2 * (R - w / 2) * cos α)
    (hcirc : (c + 2 * (R - w / 2) * sin α) ^ 2 + (c - D + 2 * (R - w / 2) * cos α) ^ 2 =
      (2 * R) ^ 2) :
    IsLeast {c | SFeasible l w R c D} c := by
  have hl : 0 < l := by linarith
  have hr0 : 0 ≤ R - w / 2 := by linarith
  have hsα : 0 ≤ sin α := sin_nonneg_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  have hcα : 0 ≤ cos α := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hα⟩
  refine ⟨sturn_tangent hl hw hR (by linarith) hα4 hα htop.le hD hWy.le hcirc, fun c₁ h₁ => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  set c₂ := max c₁ (max w (c - (c - D + 2 * (R - w / 2) * cos α)))
  have k1 : c₁ ≤ c₂ := le_max_left _ _
  have k2 : w ≤ c₂ := (le_max_left _ _).trans (le_max_right _ _)
  have k3 : c - (c - D + 2 * (R - w / 2) * cos α) ≤ c₂ := (le_max_right _ _).trans (le_max_right _ _)
  have k4 : c₂ < c := max_lt hlt (max_lt hwc (by linarith))
  obtain ⟨x, y, θ, a, b, h, -, -⟩ := h₁.mono k1 0
  have hX : 0 < c₂ + 2 * (R - w / 2) * sin α := by
    have := mul_nonneg hr0 hsα
    linarith
  refine sturn_impossible hw hwl hR hR' hα4 hα hs k2 (k4.le.trans hcD) (k4.trans hc) (by linarith)
    ?_ ?_ h
  · have e1 := mul_le_mul_of_nonneg_right k4.le hsα
    have e2 := mul_le_mul_of_nonneg_right (show c₂ - D ≤ c - D by linarith) hcα
    linarith
  · rw [← hcirc]
    have e1 := pow_lt_pow_left₀ (show c₂ + 2 * (R - w / 2) * sin α < c + 2 * (R - w / 2) * sin α by
      linarith) hX.le two_ne_zero
    have e2 := pow_le_pow_left₀ (show 0 ≤ c₂ - D + 2 * (R - w / 2) * cos α by linarith)
      (show c₂ - D + 2 * (R - w / 2) * cos α ≤ c - D + 2 * (R - w / 2) * cos α by linarith) 2
    linarith

end MiRCorridor
