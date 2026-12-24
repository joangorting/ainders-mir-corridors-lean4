/-
Author: Anders Houlberg, Ainders Math Lab, Copenhagen (ORCID: 0009-0001-5943-3957)
Window elimination: below an explicit width, no forward path that starts along the S-corridor can
swing 45° left or overturn to 135°. This removes the heading window from the S-corridor theorems.
-/
module

public import MiRCorridor.SUpper

@[expose] public section

open Real Set

namespace MiRCorridor

/-- The window threshold `min (w/2 + R (1 - 1/√2) + (l+w)/(2√2)) (l/2 + R/√2 + (l-w)/(2√2))`. -/
noncomputable def windowWidth (l w R : ℝ) : ℝ :=
  min (w / 2 + R * (1 - 1 / √2) + (l + w) / (2 * √2)) (l / 2 + R / √2 + (l - w) / (2 * √2))

/-- The window threshold without square roots in denominators. No hypotheses. -/
theorem windowWidth_eq (l w R : ℝ) : windowWidth l w R =
    min (w / 2 + R * (1 - √2 / 2) + (l + w) / 2 * (√2 / 2))
      (l / 2 + R * (√2 / 2) + (l - w) / 2 * (√2 / 2)) := by
  have e : ∀ z : ℝ, z / (2 * √2) = z / 2 * (√2 / 2) := fun z => by
    rw [← div_div, div_sqrt_two]
  rw [windowWidth, e, e, div_sqrt_two, div_sqrt_two, one_mul]

/-- **Left-swing exclusion.** Let `l ≥ 0`, `w ≥ 0`, `R > 0`. If a forward path keeps the body in the
S-corridor region (any `c`, any `D`) on `[a, b]`, has heading `≥ 0` at time `a` and heading `≤ -π/4`
at time `b`, then `c ≥ windowWidth l w R`. -/
theorem left_swing_width {l w R c D a b : ℝ} {x y θ : ℝ → ℝ} (hl : 0 ≤ l) (hw : 0 ≤ w)
    (hR : 0 < R) (hp : ForwardPath R x y θ) (hab : a ≤ b) (ha : 0 ≤ θ a) (hb : θ b ≤ -(π / 4))
    (hin : ∀ t ∈ Icc a b, BodyIn l w (x t) (y t) (θ t) (SRegion c D)) : windowWidth l w R ≤ c := by
  have hπ := pi_pos
  obtain ⟨s, e, has, hse, heb, hθs, hθe, hwin, -⟩ :=
    crossing (α := 0) (β := π / 4) hab (by positivity) (hp.mirror.continuous hR)
      (by linarith) (by linarith)
  have hwin' : ∀ t ∈ Icc s e, -θ t ∈ Icc 0 (π / 2) := fun t ht =>
    ⟨(hwin t ht).1, by linarith [(hwin t ht).2]⟩
  have hX := progress hR hse hp.mirror.hx hp.mirror.lip hwin'
  have hY := progress (a := -e) (b := -s) hR (neg_le_neg hse) hp.mirror.swap.hx hp.mirror.swap.lip
    (fun t ht => by
      have := hwin' (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact ⟨by linarith [this.2], by linarith [this.1]⟩)
  simp only [neg_neg, sin_pi_div_two_sub] at hX hY
  have hs' : θ s = 0 := by linarith
  have he' : θ e = -(π / 4) := by linarith
  rw [hs', he'] at hX hY
  simp only [neg_neg, neg_zero, sin_pi_div_four, sin_zero, cos_zero, cos_pi_div_four] at hX hY
  have hl2 : |l / 2| ≤ l / 2 := (abs_of_nonneg (by positivity)).le
  have hw2 : |w / 2| ≤ w / 2 := (abs_of_nonneg (by positivity)).le
  have hl2' : |-(l / 2)| ≤ l / 2 := by rwa [abs_neg]
  have hw2' : |-(w / 2)| ≤ w / 2 := by rwa [abs_neg]
  -- rear lower corner at heading `0`, front upper corner at heading `-π/4`
  have hS := hin s ⟨has, hse.trans heb⟩ (-(l / 2)) (-(w / 2)) hl2' hw2'
  have hE := hin e ⟨has.trans hse, heb⟩ (l / 2) (w / 2) hl2 hw2
  rw [hs'] at hS
  rw [he'] at hE
  simp only [SRegion, sin_neg, cos_neg, sin_pi_div_four, cos_pi_div_four, sin_zero, cos_zero]
    at hS hE
  obtain ⟨-, hS2, hS3, -⟩ := hS
  obtain ⟨hE1, -, -, hE4⟩ := hE
  rw [windowWidth_eq]
  rcases hS3 with h | h
  · rcases hE4 with h' | h'
    · exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_left _ _).trans (by linarith)

/-- **Overturn exclusion.** Let `l ≥ 0`, `w ≥ 0`, `R > 0`. If a forward path keeps the body in the
S-corridor region (any `c`, any `D`) on `[a, b]`, has heading `≤ π/2` at time `a` and heading `≥ 3π/4`
at time `b`, then `c ≥ windowWidth l w R`. -/
theorem overturn_width {l w R c D a b : ℝ} {x y θ : ℝ → ℝ} (hl : 0 ≤ l) (hw : 0 ≤ w)
    (hR : 0 < R) (hp : ForwardPath R x y θ) (hab : a ≤ b) (ha : θ a ≤ π / 2) (hb : 3 * π / 4 ≤ θ b)
    (hin : ∀ t ∈ Icc a b, BodyIn l w (x t) (y t) (θ t) (SRegion c D)) : windowWidth l w R ≤ c := by
  have hπ := pi_pos
  obtain ⟨s, e, has, hse, heb, hθs, hθe, hwin, -⟩ :=
    crossing (α := π / 2) (β := 3 * π / 4) hab (by linarith) (hp.continuous hR) ha hb
  -- the centre moves down by at least `R/√2` and left by at least `R (1 - 1/√2)`
  have hY := hp.progress_n (P := π) hR hse fun t ht =>
    ⟨by linarith [(hwin t ht).1], by linarith [(hwin t ht).2]⟩
  have hX := hp.swap.progress_n (P := 0) (a := -e) (b := -s) hR (neg_le_neg hse) fun t ht => by
    have := hwin (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  simp only [neg_neg] at hX
  rw [hθs, hθe] at hX hY
  rw [show π - 3 * π / 4 = π / 4 by ring, show π - π / 2 = π / 2 by ring] at hY
  rw [show 0 - (π / 2 - π / 2) = 0 by ring, show 0 - (π / 2 - 3 * π / 4) = π / 4 by ring] at hX
  simp only [cos_pi_div_four, cos_pi_div_two, cos_pi, sin_pi, cos_zero, sin_zero] at hX hY
  have hl2 : |l / 2| ≤ l / 2 := (abs_of_nonneg (by positivity)).le
  have hw2 : |w / 2| ≤ w / 2 := (abs_of_nonneg (by positivity)).le
  have hl2' : |-(l / 2)| ≤ l / 2 := by rwa [abs_neg]
  have hw2' : |-(w / 2)| ≤ w / 2 := by rwa [abs_neg]
  -- rear outer corner at heading `π/2`, leftmost corner at heading `3π/4`
  have hS := hin s ⟨has, hse.trans heb⟩ (-(l / 2)) (w / 2) hl2' hw2
  have hE := hin e ⟨has.trans hse, heb⟩ (l / 2) (-(w / 2)) hl2 hw2'
  have s3 : sin (3 * π / 4) = √2 / 2 := by
    rw [show 3 * π / 4 = π - π / 4 by ring, sin_pi_sub, sin_pi_div_four]
  have c3 : cos (3 * π / 4) = -(√2 / 2) := by
    rw [show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four]
  rw [hθs] at hS
  rw [hθe] at hE
  simp only [SRegion, s3, c3, sin_pi_div_two, cos_pi_div_two] at hS hE
  obtain ⟨hS1, -, -, hS4⟩ := hS
  obtain ⟨-, hE2, hE3, -⟩ := hE
  rw [windowWidth_eq]
  rcases hS4 with h | h
  · rcases hE3 with h' | h'
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

/-- Forward traversal of the S-corridor with **no restriction on the heading in between**. The path
starts at heading exactly `0` with the body wholly before the connecting aisle, and ends at heading
`2πk` for an arbitrary integer `k` with the body wholly beyond it. Swinging out, overturning and full
loops in either direction are all allowed. -/
structure STurnAll (l w R c D : ℝ) (x y θ : ℝ → ℝ) (a b : ℝ) : Prop where
  path : ForwardPath R x y θ
  hab : a ≤ b
  start_heading : θ a = 0
  start_pos : x a + l / 2 ≤ 0
  end_heading : ∃ k : ℤ, θ b = k * (2 * π)
  end_pos : c ≤ x b - l / 2
  inside : ∀ t ∈ Icc a b, BodyIn l w (x t) (y t) (θ t) (SRegion c D)

/-- Width `c` suffices for the S-corridor with jog `D`, over all `STurnAll` traversals: from
arbitrarily far in one leg to arbitrarily far in the other. -/
def SFeasibleAll (l w R c D : ℝ) : Prop :=
  ∀ L : ℝ, ∃ (x y θ : ℝ → ℝ) (a b : ℝ), STurnAll l w R c D x y θ a b ∧ x a ≤ -L ∧ L ≤ x b

/-- Every traversal with the heading window is an unrestricted one (`k = 0`). No hypotheses. -/
theorem STurn.toAll {l w R c D a b : ℝ} {x y θ : ℝ → ℝ} (h : STurn l w R c D x y θ a b) :
    STurnAll l w R c D x y θ a b :=
  ⟨h.path, h.hab, h.start_heading, h.start_pos, ⟨0, by simp [h.end_heading]⟩, h.end_pos, h.inside⟩

/-- Feasibility with the heading window implies unrestricted feasibility. No hypotheses. -/
theorem SFeasible.toAll {l w R c D : ℝ} (h : SFeasible l w R c D) : SFeasibleAll l w R c D := by
  intro L
  obtain ⟨x, y, θ, a, b, h, ha, hb⟩ := h L
  exact ⟨x, y, θ, a, b, h.toAll, ha, hb⟩

/-- **Window elimination.** Let `l ≥ 0`, `w ≥ 0`, `R > 0` and `c < windowWidth l w R`. Then every
unrestricted traversal keeps its heading strictly between `-π/4` and `3π/4`, and ends at heading
exactly `0` (that is, `k = 0`). -/
theorem STurnAll.window {l w R c D a b : ℝ} {x y θ : ℝ → ℝ} (hl : 0 ≤ l) (hw : 0 ≤ w) (hR : 0 < R)
    (hc : c < windowWidth l w R) (h : STurnAll l w R c D x y θ a b) :
    (∀ t ∈ Icc a b, θ t ∈ Ioo (-(π / 4)) (3 * π / 4)) ∧ θ b = 0 := by
  have hπ := pi_pos
  have hwin : ∀ t ∈ Icc a b, θ t ∈ Ioo (-(π / 4)) (3 * π / 4) := fun t ht => by
    have hin : ∀ s ∈ Icc a t, BodyIn l w (x s) (y s) (θ s) (SRegion c D) :=
      fun s hs => h.inside s ⟨hs.1, hs.2.trans ht.2⟩
    constructor
    · by_contra hn
      exact absurd (left_swing_width hl hw hR h.path ht.1 h.start_heading.ge (not_lt.1 hn) hin)
        (not_le.2 hc)
    · by_contra hn
      exact absurd (overturn_width hl hw hR h.path ht.1 (by rw [h.start_heading]; positivity)
        (not_lt.1 hn) hin) (not_le.2 hc)
  refine ⟨hwin, ?_⟩
  obtain ⟨k, hk⟩ := h.end_heading
  have hb := hwin b ⟨h.hab, le_rfl⟩
  rw [hk] at hb
  have h1 : (-1 : ℝ) < k := by nlinarith [hb.1]
  have h2 : (k : ℝ) < 1 := by nlinarith [hb.2]
  have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
  have h2' : k < (1 : ℤ) := by exact_mod_cast h2
  have : k = 0 := by omega
  rw [hk, this]; simp

/-- Below the threshold (`l ≥ 0`, `w ≥ 0`, `R > 0`, `c < windowWidth l w R`) an unrestricted
traversal is a traversal in the sense of `STurn`. -/
theorem STurnAll.toSTurn {l w R c D a b : ℝ} {x y θ : ℝ → ℝ} (hl : 0 ≤ l) (hw : 0 ≤ w) (hR : 0 < R)
    (hc : c < windowWidth l w R) (h : STurnAll l w R c D x y θ a b) :
    STurn l w R c D x y θ a b := by
  obtain ⟨h1, h2⟩ := h.window hl hw hR hc
  exact ⟨h.path, h.hab, h.start_heading, h.start_pos, h2, h.end_pos,
    fun t ht => Ioo_subset_Icc_self (h1 t ht), h.inside⟩

/-- For `l ≥ 0`, `w ≥ 0`, `R > 0` and `c < windowWidth l w R`, the heading window does not matter:
the two notions of feasibility agree. -/
theorem sfeasibleAll_iff {l w R c D : ℝ} (hl : 0 ≤ l) (hw : 0 ≤ w) (hR : 0 < R)
    (hc : c < windowWidth l w R) : SFeasibleAll l w R c D ↔ SFeasible l w R c D := by
  refine ⟨fun h L => ?_, SFeasible.toAll⟩
  obtain ⟨x, y, θ, a, b, h, ha, hb⟩ := h L
  exact ⟨x, y, θ, a, b, h.toSTurn hl hw hR hc, ha, hb⟩

/-- An unrestricted traversal needs `c ≥ w` (for `l > 0`, `w ≥ 0`): already the start position does. -/
theorem STurnAll.width_le {l w R c D a b : ℝ} {x y θ : ℝ → ℝ} (hl : 0 < l) (hw : 0 ≤ w)
    (h : STurnAll l w R c D x y θ a b) : w ≤ c := by
  have hl2' : |-(l / 2)| ≤ l / 2 := by rw [abs_neg, abs_of_pos (by positivity)]
  have hw2 : |w / 2| ≤ w / 2 := (abs_of_nonneg (by positivity)).le
  have hw2' : |-(w / 2)| ≤ w / 2 := by rwa [abs_neg]
  have h0 := h.start_pos
  have h1 := h.inside a ⟨le_rfl, h.hab⟩ (-(l / 2)) (w / 2) hl2' hw2
  have h2 := h.inside a ⟨le_rfl, h.hab⟩ (-(l / 2)) (-(w / 2)) hl2' hw2'
  rw [h.start_heading] at h1 h2
  simp only [SRegion, sin_zero, cos_zero] at h1 h2
  rcases h2.2.2.1 with h3 | h3 <;> linarith [h1.1]

/-- **Interaction theorem, lower bound, over all forward traversals** (`STurnAll`: start heading `0`, end
heading `2πk`, no heading window). The hypotheses are those of `sturn_impossible`:
* shape and radius: `0 < w ≤ l`, `R ≥ w/2`, `R ≥ (l-w)/2`;
* a free certificate angle `α` in `[π/4, π/2]` with `w √2 ≤ l (sin α + cos α) + w (cos α - sin α)`;
* widths: `w ≤ c ≤ D`, `c < l sin α + w cos α`, `(R - w/2) cos α ≤ ρ - c`, `c sin α + (c - D) cos α < w`;
* circles too close: `(c + 2(R - w/2) sin α)² + (c - D + 2(R - w/2) cos α)² < (2R)²`;

plus one more: `c < windowWidth l w R`. -/
theorem sturn_impossible_all {l w R c D α a b : ℝ} {x y θ : ℝ → ℝ} (hw : 0 < w) (hwl : w ≤ l)
    (hR : w / 2 ≤ R) (hR' : (l - w) / 2 ≤ R) (hα4 : π / 4 ≤ α) (hα : α ≤ π / 2)
    (hs : w * √2 ≤ l * (sin α + cos α) + w * (cos α - sin α))
    (hwc : w ≤ c) (hcD : c ≤ D) (hc : c < l * sin α + w * cos α)
    (htop : (R - w / 2) * cos α ≤ rho l w R - c)
    (hsq : c * sin α + (c - D) * cos α < w)
    (hcirc : (c + 2 * (R - w / 2) * sin α) ^ 2 + (c - D + 2 * (R - w / 2) * cos α) ^ 2 < (2 * R) ^ 2)
    (hwin : c < windowWidth l w R) (h : STurnAll l w R c D x y θ a b) : False :=
  sturn_impossible hw hwl hR hR' hα4 hα hs hwc hcD hc htop hsq hcirc
    (h.toSTurn (hw.le.trans hwl) hw.le (by linarith) hwin)

/-- **Interaction theorem, exact form, over all forward traversals.** Under the hypotheses below, `c` is the
least width that is feasible in the sense of `SFeasibleAll` (start heading `0`, end heading `2πk` for any
integer `k`, no heading window), for the S-corridor with jog `D`:
* `hw`, `hwl`, `hR`, `hR'`: `0 < w ≤ l`, `R ≥ w/2`, `R ≥ (l-w)/2`;
* `hα4`, `hα`, `hs`: `π/4 ≤ α ≤ π/2` and `w √2 ≤ l (sin α + cos α) + w (cos α - sin α)`;
* `hwc`, `hcD`, `hc`: `w < c ≤ D` and `c < l sin α + w cos α`;
* `htop`: `ρ - c = (R - w/2) cos α`;
* `hD`: `D ≥ R - w/2 + l/2`;
* `hsq`: `c sin α + (c - D) cos α < w`;
* `hWy`: `c - D + 2(R - w/2) cos α > 0`, which by `htop` says `D < 2ρ - c`;
* `hcirc`: `(c + 2(R - w/2) sin α)² + (c - D + 2(R - w/2) cos α)² = (2R)²`;
* `hwin`: `c < windowWidth l w R`. This is the only addition to `sturn_isLeast`. -/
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
  have key := sturn_isLeast hw hwl hR hR' hα4 hα hs hwc hcD hc htop hD hsq hWy hcirc
  refine ⟨key.1.toAll, fun c₁ h₁ => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  exact absurd (key.2 ((sfeasibleAll_iff (hw.le.trans hwl) hw.le (by linarith) (hlt.trans hwin)).1 h₁))
    (not_le.2 hlt)

end MiRCorridor
