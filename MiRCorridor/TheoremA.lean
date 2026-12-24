/-
Author: Anders Houlberg, Ainders Math Lab, Copenhagen (ORCID: 0009-0001-5943-3957)
Theorem A: exact minimum L-corridor width.
-/
module

public import MiRCorridor.LTurnLower
public import MiRCorridor.LTurnUpper

@[expose] public section

open Real Set

namespace MiRCorridor

/-- **Theorem A.** Let `l, w > 0`, `R ≥ w/2`, `R ≥ (l-w)/2` and `c* ≤ (l+w)/√2`. Then `c*` is the exact minimum
width of the L-corridor over all forward motions with curvature at most `1/R`, start heading `0` and end
heading `π/2 + 2πk` for any integer `k`. -/
theorem lturn_isLeast {l w R : ℝ} (hl : 0 < l) (hw : 0 < w) (hR : w / 2 ≤ R)
    (hR' : (l - w) / 2 ≤ R) (hreg : cStar l w R ≤ (l + w) / √2) :
    IsLeast {c | LFeasible l w R c} (cStar l w R) := by
  refine ⟨lturn_upper hw hR le_rfl, fun c hc => ?_⟩
  obtain ⟨x, y, θ, a, b, h, -, -⟩ := hc 0
  exact lturn_lower hl hw hR hR' hreg h

/-- Under the hypotheses of `lturn_isLeast` (`l, w > 0`, `R ≥ w/2`, `R ≥ (l-w)/2`, `c* ≤ (l+w)/√2`), a width `c`
is feasible exactly when `c ≥ c*`. -/
theorem lturn_iff {l w R c : ℝ} (hl : 0 < l) (hw : 0 < w) (hR : w / 2 ≤ R)
    (hR' : (l - w) / 2 ≤ R) (hreg : cStar l w R ≤ (l + w) / √2) :
    LFeasible l w R c ↔ cStar l w R ≤ c :=
  ⟨fun h => (lturn_isLeast hl hw hR hR' hreg).2 h, lturn_upper hw hR⟩

end MiRCorridor
