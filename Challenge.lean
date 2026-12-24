/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Challenge

Textbook definitions and eleven exported theorem statements for bounded-curvature
planar L-corridor and S-corridor minimal widths of a closed `l × w` rectangular
robot moving forward at unit speed with `1/R`-Lipschitz clockwise heading and
zero wall clearance.

This file imports only Mathlib. Every definition is a verbatim copy of the
corresponding definition in `MiRCorridor`; the eleven theorem bodies are `sorry`
placeholders for independent `lake comparator` verification against `Solution.lean`.
-/

@[expose] public section

open Real Set

namespace MiRCorridors

/-- Forward unit-speed motion with curvature at most `1/R`. The heading `θ` is measured clockwise from
the positive `x`-axis and is `1/R`-Lipschitz, so arcs and lines may be joined without smoothing. -/
structure ForwardPath (R : ℝ) (x y θ : ℝ → ℝ) : Prop where
  hx : ∀ t, HasDerivAt x (cos (θ t)) t
  hy : ∀ t, HasDerivAt y (-sin (θ t)) t
  lip : ∀ s t, |θ s - θ t| ≤ |s - t| / R

/-- The closed `l × w` rectangle with centre `(x, y)` and clockwise heading `θ` lies in `S`. -/
def BodyIn (l w x y θ : ℝ) (S : ℝ → ℝ → Prop) : Prop :=
  ∀ u v : ℝ, |u| ≤ l / 2 → |v| ≤ w / 2 →
    S (x + u * cos θ + v * sin θ) (y - u * sin θ + v * cos θ)

/-- L-corridor with both legs of width `c`; the inner corner is the origin. -/
def LRegion (c X Y : ℝ) : Prop := X ≤ c ∧ Y ≤ c ∧ (0 ≤ X ∨ 0 ≤ Y)

/-- One forward traversal of the L-corridor: it starts in the horizontal leg (body in `Y ≥ 0`) with heading
exactly `0`, along the corridor, and ends in the vertical leg (body in `X ≥ 0`) with heading `π/2 + 2πk`,
pointing down it. The winding number `k` is arbitrary. -/
structure LTurn (l w R c : ℝ) (x y θ : ℝ → ℝ) (a b : ℝ) : Prop where
  path : ForwardPath R x y θ
  hab : a ≤ b
  start_heading : θ a = 0
  start_leg : BodyIn l w (x a) (y a) (θ a) fun _ Y => 0 ≤ Y
  end_heading : ∃ k : ℤ, θ b = π / 2 + k * (2 * π)
  end_leg : BodyIn l w (x b) (y b) (θ b) fun X _ => 0 ≤ X
  inside : ∀ t ∈ Icc a b, BodyIn l w (x t) (y t) (θ t) (LRegion c)

/-- Width `c` suffices for the L-corridor: from arbitrarily far in one leg to arbitrarily far in the other. -/
def LFeasible (l w R c : ℝ) : Prop :=
  ∀ L : ℝ, ∃ (x y θ : ℝ → ℝ) (a b : ℝ), LTurn l w R c x y θ a b ∧ x a ≤ -L ∧ y b ≤ -L

/-- Distance from the turning centre to the outer body corners. -/
noncomputable def rho (l w R : ℝ) : ℝ := √((R + w / 2) ^ 2 + (l / 2) ^ 2)

/-- The critical L-corridor width `c* = ρ - (R - w/2) / √2`. -/
noncomputable def cStar (l w R : ℝ) : ℝ := rho l w R - (R - w / 2) / √2

/-- S-corridor of aisle width `c` and centreline jog `D`: horizontal leg `Y ∈ [0, c]` for `X ≤ c`,
vertical aisle `X ∈ [0, c]` for `Y ∈ [-D, c]`, and outgoing horizontal leg `Y ∈ [-D, c - D]` for `X ≥ 0`. -/
def SRegion (c D X Y : ℝ) : Prop := Y ≤ c ∧ -D ≤ Y ∧ (0 ≤ X ∨ 0 ≤ Y) ∧ (X ≤ c ∨ Y ≤ c - D)

/-- Heading-window threshold for an S-corridor: below this width, neither a left swing past `-π/4`
nor an overturn past `3π/4` fits inside `SRegion c D`. -/
noncomputable def windowWidth (l w R : ℝ) : ℝ :=
  min (w / 2 + R * (1 - 1 / √2) + (l + w) / (2 * √2)) (l / 2 + R / √2 + (l - w) / (2 * √2))

/-- Forward traversal of the S-corridor with no restriction on intermediate headings. The path starts
before the vertical aisle with heading `0` and exits past it with heading `2πk` for any integer `k`. -/
structure STurnAll (l w R c D : ℝ) (x y θ : ℝ → ℝ) (a b : ℝ) : Prop where
  path : ForwardPath R x y θ
  hab : a ≤ b
  start_heading : θ a = 0
  start_pos : x a + l / 2 ≤ 0
  end_heading : ∃ k : ℤ, θ b = k * (2 * π)
  end_pos : c ≤ x b - l / 2
  inside : ∀ t ∈ Icc a b, BodyIn l w (x t) (y t) (θ t) (SRegion c D)

/-- Width `c` suffices for the S-corridor with jog `D` over all unrestricted forward traversals `STurnAll`:
from arbitrarily far in the incoming leg to arbitrarily far in the outgoing leg. -/
def SFeasibleAll (l w R c D : ℝ) : Prop :=
  ∀ L : ℝ, ∃ (x y θ : ℝ → ℝ) (a b : ℝ), STurnAll l w R c D x y θ a b ∧ x a ≤ -L ∧ L ≤ x b

/-! ### Exported Theorems -/

/-- Exact minimal L-corridor width over all forward `1/R`-Lipschitz paths (arbitrary integer winding):
for `l, w > 0`, `R ≥ w/2`, `R ≥ (l - w)/2`, and `c* ≤ (l + w)/√2`, `c*` is the least feasible width. -/
theorem lturn_isLeast {l w R : ℝ} (hl : 0 < l) (hw : 0 < w) (hR : w / 2 ≤ R)
    (hR' : (l - w) / 2 ≤ R) (hreg : cStar l w R ≤ (l + w) / √2) :
    IsLeast {c | LFeasible l w R c} (cStar l w R) := by
  sorry

/-- Reverse-winding lower bound: any forward `1/R`-Lipschitz motion inside `LRegion c` whose heading moves
from `≥ 0` to `≤ -π/2` requires corridor width at least `R + (l + w)/2`. -/
theorem reverse_winding {l w R c a b : ℝ} {x y θ : ℝ → ℝ} (hl : 0 < l) (hw : 0 < w)
    (hR0 : 0 < R) (hp : ForwardPath R x y θ) (hab : a ≤ b) (ha : 0 ≤ θ a) (hb : θ b ≤ -(π / 2))
    (hin : ∀ t ∈ Icc a b, BodyIn l w (x t) (y t) (θ t) (LRegion c)) : R + (l + w) / 2 ≤ c := by
  sorry

/-- Whenever `l, w > 0` and `R ≥ w/2`, the reverse-winding threshold strictly exceeds `c*`. -/
theorem cStar_lt_reverse {l w R : ℝ} (hl : 0 < l) (hw : 0 < w) (hR : w / 2 ≤ R) :
    cStar l w R < R + (l + w) / 2 := by
  sorry

/-- Window elimination: below `windowWidth l w R`, every unrestricted S-corridor traversal `STurnAll`
keeps its heading strictly inside `(-π/4, 3π/4)` and finishes with zero net winding (`θ b = 0`). -/
theorem STurnAll.window {l w R c D a b : ℝ} {x y θ : ℝ → ℝ} (hl : 0 ≤ l) (hw : 0 ≤ w) (hR : 0 < R)
    (hc : c < windowWidth l w R) (h : STurnAll l w R c D x y θ a b) :
    (∀ t ∈ Icc a b, θ t ∈ Ioo (-(π / 4)) (3 * π / 4)) ∧ θ b = 0 := by
  sorry

/-- S-corridor interaction lower bound over all forward traversals `STurnAll` (no heading window):
when the two turning-centre discs overlap strictly (`hcirc`), no traversal exists. -/
theorem sturn_impossible_all {l w R c D α a b : ℝ} {x y θ : ℝ → ℝ} (hw : 0 < w) (hwl : w ≤ l)
    (hR : w / 2 ≤ R) (hR' : (l - w) / 2 ≤ R) (hα4 : π / 4 ≤ α) (hα : α ≤ π / 2)
    (hs : w * √2 ≤ l * (sin α + cos α) + w * (cos α - sin α))
    (hwc : w ≤ c) (hcD : c ≤ D) (hc : c < l * sin α + w * cos α)
    (htop : (R - w / 2) * cos α ≤ rho l w R - c)
    (hsq : c * sin α + (c - D) * cos α < w)
    (hcirc : (c + 2 * (R - w / 2) * sin α) ^ 2 + (c - D + 2 * (R - w / 2) * cos α) ^ 2 < (2 * R) ^ 2)
    (hwin : c < windowWidth l w R) (h : STurnAll l w R c D x y θ a b) : False := by
  sorry

/-- Exact minimal S-corridor width over all forward traversals `SFeasibleAll` (no heading window) in the
pre-peak turning-circle interaction regime: under the explicit geometric side conditions and circle-tangency
equation `hcirc`, `c` is the least feasible width. -/
theorem sturn_isLeast_all {l w R c D α : ℝ} (hw : 0 < w) (hwl : w ≤ l)
    (hR : w / 2 ≤ R) (hR' : (l - w) / 2 ≤ R) (hα4 : π / 4 ≤ α) (hα : α ≤ π / 2)
    (hs : w * √2 ≤ l * (sin α + cos α) + w * (cos α - sin α))
    (hwc : w < c) (hcD : c ≤ D) (hc : c < l * sin α + w * cos α)
    (htop : rho l w R - c = (R - w / 2) * cos α) (hD : R - w / 2 + l / 2 ≤ D)
    (hsq : c * sin α + (c - D) * cos α < w)
    (hWy : 0 < c - D + 2 * (R - w / 2) * cos α)
    (hcirc : (c + 2 * (R - w / 2) * sin α) ^ 2 + (c - D + 2 * (R - w / 2) * cos α) ^ 2 =
      (2 * R) ^ 2) (hwin : c < windowWidth l w R) :
    IsLeast {c | SFeasibleAll l w R c D} c := by
  sorry

/-- Strict interaction penalty: whenever `R > w/2` and `π/4 < α ≤ π/2`, the width determined by
`ρ - c = (R - w/2) cos α` strictly exceeds the single-turn L-corridor minimum `c*`. -/
theorem strict_penalty {l w R c α : ℝ} (hR : w / 2 < R) (hα4 : π / 4 < α) (hα : α ≤ π / 2)
    (htop : rho l w R - c = (R - w / 2) * cos α) : cStar l w R < c := by
  sorry

/-- Certified rational L-corridor minimal-width brackets (in mm) for the nominal bare-body footprints of
MiR250 (`800 × 580` mm at `R = 290, 600, 1000` mm) and MiR600/MiR1350 (`1350 × 910` mm at
`R = 455, 600, 1000, 1500` mm), where `R` is a model curvature-bound parameter, not a manufacturer spec. -/
theorem mir_lturn_certified_brackets :
    (IsLeast {c | LFeasible 800 580 290 c} (cStar 800 580 290) ∧
      (176139 / 250 : ℝ) < cStar 800 580 290 ∧ cStar 800 580 290 < 352279 / 500) ∧
    (IsLeast {c | LFeasible 800 580 600 c} (cStar 800 580 600) ∧
      (94569 / 125 : ℝ) < cStar 800 580 600 ∧ cStar 800 580 600 < 378277 / 500) ∧
    (IsLeast {c | LFeasible 800 580 1000 c} (cStar 800 580 1000) ∧
      (424273 / 500 : ℝ) < cStar 800 580 1000 ∧ cStar 800 580 1000 < 212137 / 250) ∧
    (IsLeast {c | LFeasible 1350 910 455 c} (cStar 1350 910 455) ∧
      (226603 / 200 : ℝ) < cStar 1350 910 455 ∧ cStar 1350 910 455 < 1133017 / 1000) ∧
    (IsLeast {c | LFeasible 1350 910 600 c} (cStar 1350 910 600) ∧
      (1149927 / 1000 : ℝ) < cStar 1350 910 600 ∧ cStar 1350 910 600 < 1149929 / 1000) ∧
    (IsLeast {c | LFeasible 1350 910 1000 c} (cStar 1350 910 1000) ∧
      (609287 / 500 : ℝ) < cStar 1350 910 1000 ∧ cStar 1350 910 1000 < 152322 / 125) ∧
    (IsLeast {c | LFeasible 1350 910 1500 c} (cStar 1350 910 1500) ∧
      (1329321 / 1000 : ℝ) < cStar 1350 910 1500 ∧ cStar 1350 910 1500 < 1329323 / 1000) := by
  sorry

/-- Certified S-corridor interaction penalty for the `800 × 580` mm footprint (MiR250) at `R = 1000` mm
and jog `D = 1700` mm over all unrestricted forward paths (`STurnAll`): impossible for every `c ≤ 900.01` mm,
feasible at `900.03` mm, while the single-turn L-corridor minimum `c*` is below `848.55` mm (`> 51.4` mm penalty). -/
theorem sjog_mir250_R1000_D1700_all :
    (∀ c ≤ (90001 / 100 : ℝ), ∀ (x y θ : ℝ → ℝ) (a b : ℝ), ¬ STurnAll 800 580 1000 c 1700 x y θ a b) ∧
      (∀ c ≤ (90001 / 100 : ℝ), ¬ SFeasibleAll 800 580 1000 c 1700) ∧
      SFeasibleAll 800 580 1000 (90003 / 100) 1700 ∧
      IsLeast {c | LFeasible 800 580 1000 c} (cStar 800 580 1000) ∧ cStar 800 580 1000 < 16971 / 20 := by
  sorry

/-- Certified S-corridor interaction penalty for the `1350 × 910` mm footprint (MiR600/MiR1350) at
`R = 1500` mm and jog `D = 2400` mm over all unrestricted forward paths (`STurnAll`): impossible for every
`c ≤ 1389.97` mm, feasible at `1389.99` mm, while `c*` is below `1329.33` mm (`> 60.6` mm penalty). -/
theorem sjog_mir600_mir1350_R1500_D2400_all :
    (∀ c ≤ (138997 / 100 : ℝ), ∀ (x y θ : ℝ → ℝ) (a b : ℝ), ¬ STurnAll 1350 910 1500 c 2400 x y θ a b) ∧
      (∀ c ≤ (138997 / 100 : ℝ), ¬ SFeasibleAll 1350 910 1500 c 2400) ∧
      SFeasibleAll 1350 910 1500 (138999 / 100) 2400 ∧
      IsLeast {c | LFeasible 1350 910 1500 c} (cStar 1350 910 1500) ∧ cStar 1350 910 1500 < 132933 / 100 := by
  sorry

/-- Non-vacuity witness for `sturn_isLeast_all` and `strict_penalty`: for the `800 × 580` mm footprint
at `R = 1000` mm, there exist `c ∈ (899.95, 899.97)` mm and `D ∈ (1696, 1698)` mm such that `c* < c`
and `c` is the exact least feasible S-corridor width over all unrestricted forward paths `SFeasibleAll`. -/
theorem sturn_isLeast_all_instance :
    ∃ c D : ℝ, 89995 / 100 < c ∧ c < 89997 / 100 ∧ 1696 < D ∧ D < 1698 ∧
      cStar 800 580 1000 < c ∧ IsLeast {c | SFeasibleAll 800 580 1000 c D} c := by
  sorry

end MiRCorridors
