/-
Author: Anders Houlberg, Ainders Math Lab, Copenhagen (ORCID: 0009-0001-5943-3957)
Certified rational brackets, in millimetres, for the public MiR footprints
(MiR250: 800 x 580; MiR600 and MiR1350: 1350 x 910). The turning radius `R` is a model parameter,
not a manufacturer specification. Bare-body geometry with zero clearance; not a safety statement.
-/
module

public import MiRCorridor.TheoremA
public import MiRCorridor.SUpper

@[expose] public section

open Real Set

namespace MiRCorridor

/-- Rational lower bound for `√2`. -/
theorem sqrt_two_lo : (141421356 / 100000000 : ℝ) < √2 := by
  rw [lt_sqrt (by norm_num)]; norm_num

/-- Rational upper bound for `√2`. -/
theorem sqrt_two_hi : √2 < (141421357 / 100000000 : ℝ) := by
  rw [sqrt_lt' (by norm_num)]; norm_num

/-- If `lo ≥ 0`, `hi > 0` and `lo² < (R + w/2)² + (l/2)² < hi²`, then `lo < ρ < hi`. -/
theorem rho_bracket {l w R lo hi : ℝ} (h0 : 0 ≤ lo) (h1 : 0 < hi)
    (h2 : lo ^ 2 < (R + w / 2) ^ 2 + (l / 2) ^ 2) (h3 : (R + w / 2) ^ 2 + (l / 2) ^ 2 < hi ^ 2) :
    lo < rho l w R ∧ rho l w R < hi :=
  ⟨(lt_sqrt h0).2 h2, (sqrt_lt' h1).2 h3⟩

/-- Numeric certificate for Theorem A. Let `l, w > 0`, `R ≥ w/2`, `R ≥ (l-w)/2`, and let `a ≥ 0`, `b > 0` with
`a² < (R + w/2)² + (l/2)² < b²`. If `lo ≤ a - (R - w/2) q₂`, `b - (R - w/2) q₁ ≤ hi` and `hi ≤ (l + w) q₁`, where
`q₁ = 141421356/200000000 < √2/2 < q₂ = 141421357/200000000`, then `c*` is the exact minimum L-corridor width and
`lo < c* < hi`. -/
theorem lturn_bracket {l w R lo hi a b : ℝ} (hl : 0 < l) (hw : 0 < w) (hR : w / 2 ≤ R)
    (hR' : (l - w) / 2 ≤ R) (h0 : 0 ≤ a) (h1 : 0 < b)
    (h2 : a ^ 2 < (R + w / 2) ^ 2 + (l / 2) ^ 2) (h3 : (R + w / 2) ^ 2 + (l / 2) ^ 2 < b ^ 2)
    (h4 : lo ≤ a - (R - w / 2) * (141421357 / 200000000))
    (h5 : b - (R - w / 2) * (141421356 / 200000000) ≤ hi)
    (h6 : hi ≤ (l + w) * (141421356 / 200000000)) :
    IsLeast {c | LFeasible l w R c} (cStar l w R) ∧ lo < cStar l w R ∧ cStar l w R < hi := by
  obtain ⟨r1, r2⟩ := rho_bracket h0 h1 h2 h3
  have s1 := sqrt_two_lo
  have s2 := sqrt_two_hi
  have hr : 0 ≤ R - w / 2 := by linarith
  have t1 := mul_le_mul_of_nonneg_left s1.le hr
  have t2 := mul_le_mul_of_nonneg_left s2.le hr
  have t3 := mul_le_mul_of_nonneg_left s1.le (show 0 ≤ l + w by linarith)
  have e : cStar l w R = rho l w R - (R - w / 2) * (√2 / 2) := by rw [cStar, div_sqrt_two]
  have b1 : lo < cStar l w R := by rw [e]; linarith
  have b2 : cStar l w R < hi := by rw [e]; linarith
  refine ⟨lturn_isLeast hl hw hR hR' ?_, b1, b2⟩
  rw [div_sqrt_two]; linarith

/-- Footprint `800 x 580` mm, `R = 290` mm, curvature at most `1/R`, start heading `0`, end heading `π/2 + 2πk`:
`c*` is the exact minimum L-corridor width, and `704.556 < c* < 704.558` mm. -/
theorem lturn_mir250_R290 :
    IsLeast {c | LFeasible 800 580 290 c} (cStar 800 580 290) ∧
      (176139 / 250 : ℝ) < cStar 800 580 290 ∧ cStar 800 580 290 < 352279 / 500 :=
  lturn_bracket (a := 70455659 / 100000) (b := 70455661 / 100000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- Footprint `800 x 580` mm, `R = 600` mm, curvature at most `1/R`, start heading `0`, end heading `π/2 + 2πk`:
`c*` is the exact minimum L-corridor width, and `756.552 < c* < 756.554` mm. -/
theorem lturn_mir250_R600 :
    IsLeast {c | LFeasible 800 580 600 c} (cStar 800 580 600) ∧
      (94569 / 125 : ℝ) < cStar 800 580 600 ∧ cStar 800 580 600 < 378277 / 500 :=
  lturn_bracket (a := 97575611 / 100000) (b := 97575613 / 100000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- Footprint `800 x 580` mm, `R = 1000` mm, curvature at most `1/R`, start heading `0`, end heading `π/2 + 2πk`:
`c*` is the exact minimum L-corridor width, and `848.546 < c* < 848.548` mm. -/
theorem lturn_mir250_R1000 :
    IsLeast {c | LFeasible 800 580 1000 c} (cStar 800 580 1000) ∧
      (424273 / 500 : ℝ) < cStar 800 580 1000 ∧ cStar 800 580 1000 < 212137 / 250 :=
  lturn_bracket (a := 67529623 / 50000) (b := 8441203 / 6250) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- Footprint `1350 x 910` mm, `R = 455` mm, curvature at most `1/R`, start heading `0`, end heading `π/2 + 2πk`:
`c*` is the exact minimum L-corridor width, and `1133.015 < c* < 1133.017` mm. -/
theorem lturn_mir600_mir1350_R455 :
    IsLeast {c | LFeasible 1350 910 455 c} (cStar 1350 910 455) ∧
      (226603 / 200 : ℝ) < cStar 1350 910 455 ∧ cStar 1350 910 455 < 1133017 / 1000 :=
  lturn_bracket (a := 28325397 / 25000) (b := 11330159 / 10000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- Footprint `1350 x 910` mm, `R = 600` mm, curvature at most `1/R`, start heading `0`, end heading `π/2 + 2πk`:
`c*` is the exact minimum L-corridor width, and `1149.927 < c* < 1149.929` mm. -/
theorem lturn_mir600_mir1350_R600 :
    IsLeast {c | LFeasible 1350 910 600 c} (cStar 1350 910 600) ∧
      (1149927 / 1000 : ℝ) < cStar 1350 910 600 ∧ cStar 1350 910 600 < 1149929 / 1000 :=
  lturn_bracket (a := 62622879 / 50000) (b := 782786 / 625) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- Footprint `1350 x 910` mm, `R = 1000` mm, curvature at most `1/R`, start heading `0`, end heading `π/2 + 2πk`:
`c*` is the exact minimum L-corridor width, and `1218.574 < c* < 1218.576` mm. -/
theorem lturn_mir600_mir1350_R1000 :
    IsLeast {c | LFeasible 1350 910 1000 c} (cStar 1350 910 1000) ∧
      (609287 / 500 : ℝ) < cStar 1350 910 1000 ∧ cStar 1350 910 1000 < 152322 / 125 :=
  lturn_bracket (a := 6415793 / 4000) (b := 160394827 / 100000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- Footprint `1350 x 910` mm, `R = 1500` mm, curvature at most `1/R`, start heading `0`, end heading `π/2 + 2πk`:
`c*` is the exact minimum L-corridor width, and `1329.321 < c* < 1329.323` mm. -/
theorem lturn_mir600_mir1350_R1500 :
    IsLeast {c | LFeasible 1350 910 1500 c} (cStar 1350 910 1500) ∧
      (1329321 / 1000 : ℝ) < cStar 1350 910 1500 ∧ cStar 1350 910 1500 < 1329323 / 1000 :=
  lturn_bracket (a := 41364961 / 20000) (b := 206824807 / 100000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- S-corridor, footprint `800 x 580` mm, jog `D = 1700` mm, `R = 1000` mm, **headings in `[-π/4, 3π/4]`**: no
width up to `900.01` mm is feasible (`SFeasible`), `900.03` mm is, and the L-corridor is feasible at `848.55` mm.
`sjog_mir250_R1000_D1700_all` proves the same without the heading window. -/
theorem sjog_mir250_R1000_D1700 :
    (∀ c ≤ (90001 / 100 : ℝ), ¬ SFeasible 800 580 1000 c 1700) ∧ SFeasible 800 580 1000 (90003 / 100) 1700 ∧
      LFeasible 800 580 1000 (16971 / 20) := by
  obtain ⟨r1, r2⟩ := rho_bracket (l := 800) (w := 580) (R := 1000) (lo := 3376481 / 2500) (hi := 540237 / 400)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s1 := sqrt_two_lo
  have s2 := sqrt_two_hi
  have s3 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  refine ⟨fun c hc hf => ?_, ?_, ?_⟩
  · obtain ⟨α, h1, h2, hA, hB⟩ := exists_angle (A := 81732 / 105757) (B := 67115 / 105757)
      (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨x, y, θ, a, b, h, -, -⟩ := hf.mono hc 0
    refine sturn_impossible (α := α) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2
      ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ h
    all_goals simp only [hA, hB]
    · linarith
    · norm_num
    · linarith
    · norm_num
    · norm_num
  · obtain ⟨α, h1, h2, hA, hB⟩ := exists_angle (A := 27007 / 34945) (B := 22176 / 34945)
      (by norm_num) (by norm_num) (by norm_num)
    refine sfeasible_of_cert (α₂ := α) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2
      ?_ (by norm_num) ?_ (by nlinarith) ?_
    all_goals rw [hB]
    · linarith
    · norm_num
    · rw [hA]; norm_num
  · refine lturn_upper (by norm_num) (by norm_num) ?_
    rw [cStar, div_sqrt_two]; linarith

/-- S-corridor, footprint `1350 x 910` mm, jog `D = 2400` mm, `R = 1500` mm, **headings in `[-π/4, 3π/4]`**: no
width up to `1389.97` mm is feasible (`SFeasible`), `1389.99` mm is, and the L-corridor is feasible at
`1329.33` mm. `sjog_mir600_mir1350_R1500_D2400_all` proves the same without the heading window. -/
theorem sjog_mir600_mir1350_R1500_D2400 :
    (∀ c ≤ (138997 / 100 : ℝ), ¬ SFeasible 1350 910 1500 c 2400) ∧ SFeasible 1350 910 1500 (138999 / 100) 2400 ∧
      LFeasible 1350 910 1500 (132933 / 100) := by
  obtain ⟨r1, r2⟩ := rho_bracket (l := 1350) (w := 910) (R := 1500) (lo := 41364961 / 20000) (hi := 103412403 / 50000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s1 := sqrt_two_lo
  have s2 := sqrt_two_hi
  have s3 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  refine ⟨fun c hc hf => ?_, ?_, ?_⟩
  · obtain ⟨α, h1, h2, hA, hB⟩ := exists_angle (A := 104160 / 136921) (B := 88871 / 136921)
      (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨x, y, θ, a, b, h, -, -⟩ := hf.mono hc 0
    refine sturn_impossible (α := α) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2
      ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ h
    all_goals simp only [hA, hB]
    · linarith
    · norm_num
    · linarith
    · norm_num
    · norm_num
  · obtain ⟨α, h1, h2, hA, hB⟩ := exists_angle (A := 56189 / 73861) (B := 47940 / 73861)
      (by norm_num) (by norm_num) (by norm_num)
    refine sfeasible_of_cert (α₂ := α) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2
      ?_ (by norm_num) ?_ (by nlinarith) ?_
    all_goals rw [hB]
    · linarith
    · norm_num
    · rw [hA]; norm_num
  · refine lturn_upper (by norm_num) (by norm_num) ?_
    rw [cStar, div_sqrt_two]; linarith

end MiRCorridor
