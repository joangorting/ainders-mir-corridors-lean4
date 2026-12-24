/-
Author: Anders Houlberg, Ainders Math Lab, Copenhagen (ORCID: 0009-0001-5943-3957)
Quarter-arc witness and the exact statement of Theorem A.
-/
module

public import MiRCorridor.Corner

@[expose] public section

open Real Set

namespace MiRCorridor

/-- **Theorem A, upper bound.** For `w > 0`, `R ≥ w/2` and `c ≥ c*`, a single quarter arc between straight
legs of any length traverses the L-corridor of width `c`. -/
theorem lturn_upper {l w R c : ℝ} (hw : 0 < w) (hR : w / 2 ≤ R)
    (hc : cStar l w R ≤ c) : LFeasible l w R c := by
  intro L
  have hR0 : 0 < R := by linarith
  have hq : 0 < √2 := sqrt_pos.2 (by norm_num)
  have h2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have hq1 : √2 ≤ 2 := by nlinarith
  obtain ⟨hρl, hρw⟩ := rho_bounds l w R
  have hc' : rho l w R - (R - w / 2) * (√2 / 2) ≤ c := by
    have : (R - w / 2) / √2 = (R - w / 2) * (√2 / 2) := div_sqrt_two _
    rw [← this]; exact hc
  set p := c - rho l w R with hp
  have hr0 : 0 ≤ R - w / 2 := by linarith
  have hpr : 0 ≤ p + (R - w / 2) := by nlinarith
  have hp1 := straight hR0 p (p + R) 0 0
  have hp2 := arcCW hR0 p p 0
  have hp3 := straight hR0 (p + R) p (π / 2) (R * (π / 2))
  have g1 := hp1.glue (m := 0) hp2 (by simp) (by simp) (by simp)
  have hm : R * (π / 2) / R = π / 2 := by field_simp
  have hmpos : 0 < R * (π / 2) := by positivity
  have g2 := g1.glue (m := R * (π / 2)) hp3
    (by simp [not_le.2 hmpos, hm]) (by simp [not_le.2 hmpos, hm]) (by simp [not_le.2 hmpos, hm])
  set T := |L| + |p| with hT
  have hT0 : 0 ≤ T := by positivity
  have hpT : p - T ≤ -L := by linarith [le_abs_self p, le_abs_self L]
  have hTm : -T ≤ R * (π / 2) := by linarith
  refine ⟨_, _, _, -T, R * (π / 2) + T + 1, ⟨g2, by linarith, ?_, ?_, ⟨0, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · simp [hTm, hT0]
  · intro u v _ hv
    have := abs_le.1 hv
    simp only [hTm, hT0, neg_nonpos, ite_true, sin_zero, cos_zero]
    linarith
  · simp [show ¬ (R * (π / 2) + T + 1 ≤ R * (π / 2)) by linarith]
  · intro u v _ hv
    have := abs_le.1 hv
    simp only [show ¬ (R * (π / 2) + T + 1 ≤ R * (π / 2)) by linarith, ite_false, sin_pi_div_two,
      cos_pi_div_two]
    linarith
  · intro t _ u v hu hv
    have hu' := abs_le.1 hu
    have hv' := abs_le.1 hv
    have hrad := radius_le hw hR hu hv
    unfold LRegion
    by_cases h1 : t ≤ R * (π / 2)
    · by_cases h0 : t ≤ 0
      · simp only [h1, h0, ite_true, sin_zero, cos_zero]
        exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩
      · simp only [h1, h0, ite_true, ite_false, zero_add]
        have ht0 : 0 ≤ t / R := div_nonneg (not_le.1 h0).le hR0.le
        have ht1 : t / R ≤ π / 2 := by rw [div_le_iff₀ hR0]; linarith
        have hs : 0 ≤ sin (t / R) := sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [pi_pos])
        have hk : 0 ≤ cos (t / R) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], ht1⟩
        have hsk := sin_sq_add_cos_sq (t / R)
        have e1 := dot_le (rho_nonneg l w R) hrad hsk
        have e2 := dot_le (A := R + v) (B := -u) (S := cos (t / R)) (K := sin (t / R))
          (rho_nonneg l w R) (by linarith [neg_sq u]) (by linarith)
        refine ⟨by linarith, by linarith, ?_⟩
        rcases arc_corner (u := u) (A := √2 / 2) (B := √2 / 2) hR hv'.1 hs hk hsk (by nlinarith)
          with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
    · simp only [h1, ite_false, sin_pi_div_two, cos_pi_div_two]
      exact ⟨by linarith, by linarith [not_le.1 h1], Or.inl (by linarith)⟩
  · simp only [hTm, hT0, neg_nonpos, ite_true, cos_zero]
    linarith
  · simp only [show ¬ (R * (π / 2) + T + 1 ≤ R * (π / 2)) by linarith, ite_false, sin_pi_div_two]
    linarith

end MiRCorridor
