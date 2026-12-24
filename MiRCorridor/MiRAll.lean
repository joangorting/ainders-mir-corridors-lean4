/-
Author: Anders Houlberg, Ainders Math Lab, Copenhagen (ORCID: 0009-0001-5943-3957)
The two certified S-corridor instances over all forward paths, without a heading window. Lengths in
millimetres. The turning radius `R` is a model parameter, not a manufacturer specification.
-/
module

public import MiRCorridor.MiR
public import MiRCorridor.Window

@[expose] public section

open Real Set

namespace MiRCorridor

/-- For the footprint `800 x 580` mm and `R = 1000` mm the window threshold exceeds `1070` mm. -/
theorem windowWidth_mir250_R1000 : (1070 : ℝ) < windowWidth 800 580 1000 := by
  have s1 := sqrt_two_lo
  have s2 := sqrt_two_hi
  rw [windowWidth_eq, lt_min_iff]
  constructor <;> linarith

/-- S-corridor, footprint `800 x 580` mm, jog `D = 1700` mm, `R = 1000` mm, over **all** forward paths with curvature
at most `1/R`, start heading `0` and end heading `2πk` (any integer `k`), with no heading window:
* for every `c ≤ 900.01` mm there is no traversal at all, from any start position before the aisle;
* hence no such `c` is feasible, while `900.03` mm is feasible;
* the exact minimum L-corridor width `c*` for the same footprint and `R` is below `848.55` mm. -/
theorem sjog_mir250_R1000_D1700_all :
    (∀ c ≤ (90001 / 100 : ℝ), ∀ (x y θ : ℝ → ℝ) (a b : ℝ), ¬ STurnAll 800 580 1000 c 1700 x y θ a b) ∧
      (∀ c ≤ (90001 / 100 : ℝ), ¬ SFeasibleAll 800 580 1000 c 1700) ∧
      SFeasibleAll 800 580 1000 (90003 / 100) 1700 ∧
      IsLeast {c | LFeasible 800 580 1000 c} (cStar 800 580 1000) ∧ cStar 800 580 1000 < 16971 / 20 := by
  have key : ∀ c ≤ (90001 / 100 : ℝ), ∀ (x y θ : ℝ → ℝ) (a b : ℝ),
      ¬ STurnAll 800 580 1000 c 1700 x y θ a b := by
    intro c hc x y θ a b h
    obtain ⟨r1, r2⟩ := rho_bracket (l := 800) (w := 580) (R := 1000) (lo := 3376481 / 2500) (hi := 540237 / 400)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have s2 := sqrt_two_hi
    have hcw : 580 ≤ c := h.width_le (by norm_num) (by norm_num)
    obtain ⟨α, h1, h2, hA, hB⟩ := exists_angle (A := 81732 / 105757) (B := 67115 / 105757)
      (by norm_num) (by norm_num) (by norm_num)
    have hwin := windowWidth_mir250_R1000
    refine sturn_impossible_all (α := α) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2
      ?_ hcw (by linarith) ?_ ?_ ?_ ?_ (by linarith) h
    all_goals simp only [hA, hB]
    · linarith
    · linarith
    · linarith
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hcw) (sub_nonneg.2 hc)]
  refine ⟨key, fun c hc hf => ?_, sjog_mir250_R1000_D1700.2.1.toAll, lturn_mir250_R1000.1,
    lturn_mir250_R1000.2.2.trans (by norm_num)⟩
  obtain ⟨x, y, θ, a, b, h, -, -⟩ := hf 0
  exact key c hc x y θ a b h

/-- For the footprint `1350 x 910` mm and `R = 1500` mm the window threshold exceeds `1693` mm. -/
theorem windowWidth_mir600_mir1350_R1500 : (1693 : ℝ) < windowWidth 1350 910 1500 := by
  have s1 := sqrt_two_lo
  have s2 := sqrt_two_hi
  rw [windowWidth_eq, lt_min_iff]
  constructor <;> linarith

/-- S-corridor, footprint `1350 x 910` mm, jog `D = 2400` mm, `R = 1500` mm, over **all** forward paths with curvature
at most `1/R`, start heading `0` and end heading `2πk` (any integer `k`), with no heading window:
* for every `c ≤ 1389.97` mm there is no traversal at all, from any start position before the aisle;
* hence no such `c` is feasible, while `1389.99` mm is feasible;
* the exact minimum L-corridor width `c*` for the same footprint and `R` is below `1329.33` mm. -/
theorem sjog_mir600_mir1350_R1500_D2400_all :
    (∀ c ≤ (138997 / 100 : ℝ), ∀ (x y θ : ℝ → ℝ) (a b : ℝ), ¬ STurnAll 1350 910 1500 c 2400 x y θ a b) ∧
      (∀ c ≤ (138997 / 100 : ℝ), ¬ SFeasibleAll 1350 910 1500 c 2400) ∧
      SFeasibleAll 1350 910 1500 (138999 / 100) 2400 ∧
      IsLeast {c | LFeasible 1350 910 1500 c} (cStar 1350 910 1500) ∧ cStar 1350 910 1500 < 132933 / 100 := by
  have key : ∀ c ≤ (138997 / 100 : ℝ), ∀ (x y θ : ℝ → ℝ) (a b : ℝ),
      ¬ STurnAll 1350 910 1500 c 2400 x y θ a b := by
    intro c hc x y θ a b h
    obtain ⟨r1, r2⟩ := rho_bracket (l := 1350) (w := 910) (R := 1500) (lo := 41364961 / 20000) (hi := 103412403 / 50000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have s2 := sqrt_two_hi
    have hcw : 910 ≤ c := h.width_le (by norm_num) (by norm_num)
    obtain ⟨α, h1, h2, hA, hB⟩ := exists_angle (A := 104160 / 136921) (B := 88871 / 136921)
      (by norm_num) (by norm_num) (by norm_num)
    have hwin := windowWidth_mir600_mir1350_R1500
    refine sturn_impossible_all (α := α) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2
      ?_ hcw (by linarith) ?_ ?_ ?_ ?_ (by linarith) h
    all_goals simp only [hA, hB]
    · linarith
    · linarith
    · linarith
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hcw) (sub_nonneg.2 hc)]
  refine ⟨key, fun c hc hf => ?_, sjog_mir600_mir1350_R1500_D2400.2.1.toAll, lturn_mir600_mir1350_R1500.1,
    lturn_mir600_mir1350_R1500.2.2.trans (by norm_num)⟩
  obtain ⟨x, y, θ, a, b, h, -, -⟩ := hf 0
  exact key c hc x y θ a b h

end MiRCorridor
