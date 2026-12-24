/-
Author: Anders Houlberg, Ainders Math Lab, Copenhagen (ORCID: 0009-0001-5943-3957)
S-corridor: two opposite right-angle turns with jog `D`; all three aisles have width `c`.
-/
module

public import MiRCorridor.Corner

@[expose] public section

open Real Set Filter Topology

namespace MiRCorridor

/-- Legs `0 ≤ Y ≤ c` (left) and `-D ≤ Y ≤ c - D` (right), joined by the aisle `0 ≤ X ≤ c`. -/
def SRegion (c D X Y : ℝ) : Prop := Y ≤ c ∧ -D ≤ Y ∧ (0 ≤ X ∨ 0 ≤ Y) ∧ (X ≤ c ∨ Y ≤ c - D)

/-- Forward traversal of the S-corridor **with a heading window**. The body starts wholly before and ends
wholly beyond the connecting aisle, with heading exactly `0` at both ends. The field `window` keeps every
heading in `[-π/4, 3π/4]`, which allows swinging out and overturning but excludes loops. `STurnAll` (in
`Window.lean`) drops the window, and `STurnAll.toSTurn` shows when that makes no difference. -/
structure STurn (l w R c D : ℝ) (x y θ : ℝ → ℝ) (a b : ℝ) : Prop where
  path : ForwardPath R x y θ
  hab : a ≤ b
  start_heading : θ a = 0
  start_pos : x a + l / 2 ≤ 0
  end_heading : θ b = 0
  end_pos : c ≤ x b - l / 2
  window : ∀ t ∈ Icc a b, θ t ∈ Icc (-(π / 4)) (3 * π / 4)
  inside : ∀ t ∈ Icc a b, BodyIn l w (x t) (y t) (θ t) (SRegion c D)

/-- Width `c` suffices for the S-corridor with jog `D`, over traversals with headings in `[-π/4, 3π/4]`
(`STurn`): from arbitrarily far in one leg to arbitrarily far in the other. See `SFeasibleAll` for the
version without a heading window. -/
def SFeasible (l w R c D : ℝ) : Prop :=
  ∀ L : ℝ, ∃ (x y θ : ℝ → ℝ) (a b : ℝ), STurn l w R c D x y θ a b ∧ x a ≤ -L ∧ L ≤ x b

/-- The part of the constraints seen by the first turn. -/
def HalfRegion (c X Y : ℝ) : Prop := Y ≤ c ∧ (0 ≤ X ∨ 0 ≤ Y)

/-- Let `l, w, R > 0` and `a ≤ b`. If a forward path keeps the body out of the open quadrant `X < 0, Y < 0`
on `[a, b]`, and its rear lower corner has `X < 0` at time `a` and `X ≥ 0` at time `b`, then that corner first
reaches the line `X = 0` at a point with `Y ≥ 0`. -/
theorem first_pass {l w R a b : ℝ} {x y θ : ℝ → ℝ} (hl : 0 < l) (hw : 0 < w) (hR : 0 < R)
    (hp : ForwardPath R x y θ) (hab : a ≤ b)
    (hin : ∀ t ∈ Icc a b, BodyIn l w (x t) (y t) (θ t) fun X Y => 0 ≤ X ∨ 0 ≤ Y)
    (ha : x a - l / 2 * cos (θ a) - w / 2 * sin (θ a) < 0)
    (hb : 0 ≤ x b - l / 2 * cos (θ b) - w / 2 * sin (θ b)) :
    ∃ t ∈ Icc a b, x t - l / 2 * cos (θ t) - w / 2 * sin (θ t) = 0 ∧
      0 ≤ y t + l / 2 * sin (θ t) - w / 2 * cos (θ t) ∧
      ∀ s ∈ Ico a t, x s - l / 2 * cos (θ s) - w / 2 * sin (θ s) < 0 := by
  have cθ := hp.continuous hR
  have cx : Continuous x := continuous_iff_continuousAt.2 fun t => (hp.hx t).continuousAt
  have cy : Continuous y := continuous_iff_continuousAt.2 fun t => (hp.hy t).continuousAt
  obtain ⟨_, t, _, hst, htb, _, ht0, -, hlt⟩ := crossing (α := 0) (β := 0)
    (f := fun t => x t - l / 2 * cos (θ t) - w / 2 * sin (θ t)) hab le_rfl (by fun_prop) ha.le hb
  have hat : a ≤ t := by linarith
  refine ⟨t, ⟨hat, htb⟩, ht0, ?_, hlt⟩
  by_contra hneg
  rw [not_le] at hneg
  have hat' : a < t := lt_of_le_of_ne hat (by rintro rfl; linarith)
  have cY : Continuous fun t => y t + l / 2 * sin (θ t) - w / 2 * cos (θ t) := by fun_prop
  have h1 : ∀ᶠ s in 𝓝[<] t, y s + l / 2 * sin (θ s) - w / 2 * cos (θ s) < 0 :=
    ((cY.tendsto t).mono_left nhdsWithin_le_nhds).eventually_lt_const hneg
  have h2 : ∀ᶠ s in 𝓝[<] t, s ∈ Ioo a t := Ioo_mem_nhdsLT hat'
  obtain ⟨s, hs1, hs2⟩ := (h1.and h2).exists
  have hlb : |-(l / 2)| ≤ l / 2 := by rw [abs_neg, abs_of_pos (by positivity)]
  have hwb : |-(w / 2)| ≤ w / 2 := by rw [abs_neg, abs_of_pos (by positivity)]
  have := hin s ⟨hs2.1.le, hs2.2.le.trans htb⟩ _ _ hlb hwb
  have h3 := hlt s ⟨hs2.1.le, hs2.2⟩
  rcases this with h | h <;> linarith

/-- Shape condition used to compare the corner side at different headings. Let `0 < w ≤ l`, `α ≤ π/2`,
`w √2 ≤ l (sin α + cos α) + w (cos α - sin α)` and `0 ≤ δ ≤ α + π/4`. Then `w ≤ l sin δ + w cos δ`. -/
theorem shape {l w α δ : ℝ} (hw : 0 < w) (hwl : w ≤ l) (hα : α ≤ π / 2)
    (hs : w * √2 ≤ l * (sin α + cos α) + w * (cos α - sin α)) (h0 : 0 ≤ δ) (h1 : δ ≤ α + π / 4) :
    w ≤ l * sin δ + w * cos δ := by
  have hq : 0 < √2 := sqrt_pos.2 (by norm_num)
  have h2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have hπ := pi_pos
  rcases le_total δ (π / 2) with h | h
  · have hs' : 0 ≤ sin δ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
    have hc' : 0 ≤ cos δ := cos_nonneg_of_mem_Icc ⟨by linarith, h⟩
    have : 1 ≤ sin δ + cos δ := by nlinarith [sin_sq_add_cos_sq δ, mul_nonneg hs' hc']
    nlinarith
  · have e1 : sin (α + π / 4) ≤ sin δ := by
      rw [← cos_sub_pi_div_two, ← cos_sub_pi_div_two]
      exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have e2 : cos (α + π / 4) ≤ cos δ := cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h1
    rw [sin_add, sin_pi_div_four, cos_pi_div_four] at e1
    rw [cos_add, sin_pi_div_four, cos_pi_div_four] at e2
    have : w ≤ l * (sin α * (√2 / 2) + cos α * (√2 / 2)) +
        w * (cos α * (√2 / 2) - sin α * (√2 / 2)) := by nlinarith
    nlinarith

/-- At the first pass, the centre is already on the far side of the corner as seen at heading `α`. Here
`0 < w ≤ l`, `0 ≤ α ≤ π/2`, `w √2 ≤ l (sin α + cos α) + w (cos α - sin α)`, the heading `β` is in `[-π/4, α]`,
and the rear lower corner lies on `X = 0` with `Y ≥ 0`. -/
theorem pass_side {l w α x y β : ℝ} (hw : 0 < w) (hwl : w ≤ l) (hα0 : 0 ≤ α) (hα : α ≤ π / 2)
    (hs : w * √2 ≤ l * (sin α + cos α) + w * (cos α - sin α)) (h0 : -(π / 4) ≤ β) (h1 : β ≤ α)
    (hx : x - l / 2 * cos β - w / 2 * sin β = 0) (hy : 0 ≤ y + l / 2 * sin β - w / 2 * cos β) :
    w / 2 ≤ x * sin α + y * cos α := by
  have := shape hw hwl hα hs (δ := α - β) (by linarith) (by linarith)
  rw [sin_sub, cos_sub] at this
  have hc : 0 ≤ cos α := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hα⟩
  have hx' : x = l / 2 * cos β + w / 2 * sin β := by linarith
  subst hx'
  nlinarith [mul_nonneg hc hy]

/-- **First-turn lemma.** Shape and radius: `0 < w ≤ l`, `R ≥ w/2`, `R ≥ (l-w)/2`. Certificate angle:
`π/4 ≤ α ≤ π/2`, `w √2 ≤ l (sin α + cos α) + w (cos α - sin α)`, `c < l sin α + w cos α` and
`(R - w/2) cos α ≤ ρ - c`. Path on `[a, p]`: body in `HalfRegion c`, `θ a = 0`, `x a < l/2`, and all headings
in `[-π/4, P]`, where `P = θ p` is in `[α, 3π/4]`. Then at time `p` the body centre is at least
`R - (R - w/2) cos (P - α)` beyond the inner corner in the direction normal to the heading. -/
theorem first_turn {l w R c α a p : ℝ} {x y θ : ℝ → ℝ} (hw : 0 < w) (hwl : w ≤ l)
    (hR : w / 2 ≤ R) (hR' : (l - w) / 2 ≤ R) (hα4 : π / 4 ≤ α) (hα : α ≤ π / 2)
    (hs : w * √2 ≤ l * (sin α + cos α) + w * (cos α - sin α))
    (hc : c < l * sin α + w * cos α) (htop : (R - w / 2) * cos α ≤ rho l w R - c)
    (hp : ForwardPath R x y θ) (hap : a ≤ p) (ha : θ a = 0) (hxa : x a - l / 2 < 0)
    (hP : α ≤ θ p) (hP' : θ p ≤ 3 * π / 4) (hmax : ∀ t ∈ Icc a p, θ t ≤ θ p)
    (hmin : ∀ t ∈ Icc a p, -(π / 4) ≤ θ t)
    (hin : ∀ t ∈ Icc a p, BodyIn l w (x t) (y t) (θ t) (HalfRegion c)) :
    R - (R - w / 2) * cos (θ p - α) ≤ x p * sin (θ p) + y p * cos (θ p) := by
  have hπ := pi_pos
  have hl : 0 < l := by linarith
  have hR0 : 0 < R := by linarith
  have cθ := hp.continuous hR0
  obtain ⟨φ, hφ0, hφ1, hρ, hsφ, hkφ⟩ := exists_phi hl hw hR0
  have hcosφ : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩
  have hφ4 : π / 4 ≤ φ := by
    by_contra h
    have h1 : sin φ < sin (π / 4) :=
      sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (not_le.1 h)
    have h2 : cos (π / 4) < cos φ := cos_lt_cos_of_nonneg_of_le_pi hφ0.le (by linarith)
      (not_le.1 h)
    rw [sin_pi_div_four] at h1
    rw [cos_pi_div_four] at h2
    nlinarith
  have hsα : 0 < sin α := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcα : 0 ≤ cos α := cos_nonneg_of_mem_Icc ⟨by linarith, hα⟩
  have hl2' : |-(l / 2)| ≤ l / 2 := by rw [abs_neg, abs_of_pos (by positivity)]
  have hl2 : |l / 2| ≤ l / 2 := (abs_of_pos (by positivity)).le
  have hw2' : |-(w / 2)| ≤ w / 2 := by rw [abs_neg, abs_of_pos (by positivity)]
  have hw2 : |w / 2| ≤ w / 2 := (abs_of_pos (by positivity)).le
  -- `m` is the first time with heading `α`; `s` is the last earlier time with heading `90° - φ`
  obtain ⟨s, m, has, hsm, hmp, hθs, hθm, hwin, hfirst⟩ :=
    crossing hap (show π / 2 - φ ≤ α by linarith) cθ (by linarith) hP
  have ham : a ≤ m := has.trans hsm
  have hbefore : ∀ t ∈ Icc a m, θ t ≤ α := fun t ht => by
    rcases eq_or_lt_of_le ht.2 with rfl | h
    · exact hθm.le
    · exact (hfirst t ⟨ht.1, h⟩).le
  -- height at time `m`
  have hym : y m ≤ w / 2 * cos α := by
    have hY := progress (a := -m) (b := -s) hR0 (neg_le_neg hsm) hp.swap.hx hp.swap.lip
      (fun t ht => by
        have := hwin (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        exact ⟨by linarith [this.2], by linarith [this.1]⟩)
    simp only [neg_neg, sin_pi_div_two_sub] at hY
    rw [hθs, hθm, cos_pi_div_two_sub] at hY
    have hS := (hin s ⟨has, hsm.trans hmp⟩ (-(l / 2)) (w / 2) hl2' hw2).1
    rw [hθs, sin_pi_div_two_sub, cos_pi_div_two_sub] at hS
    have hid : (R + w / 2) * sin φ + l / 2 * cos φ = rho l w R := by
      rw [← hsφ, ← hkφ]; linear_combination rho l w R * sin_sq_add_cos_sq φ
    nlinarith
  -- the corner is beside the body at time `m`
  have hside : w / 2 ≤ x m * sin α + y m * cos α := by
    rcases lt_or_ge (x m - l / 2 * cos α - w / 2 * sin α) 0 with h | h
    · rcases lt_or_ge (x m + l / 2 * cos α - w / 2 * sin α) 0 with h' | h'
      · exfalso
        have h1 := (hin m ⟨ham, hmp⟩ (l / 2) (-(w / 2)) hl2 hw2').2
        have h2 := (hin m ⟨ham, hmp⟩ (-(l / 2)) (w / 2) hl2' hw2).1
        rw [hθm] at h1 h2
        rcases h1 with h1 | h1 <;> linarith
      · have hcα' : 0 < cos α := by
          rcases hcα.lt_or_eq with h0 | h0
          · exact h0
          · rw [← h0] at h h'; linarith
        have := corner_static (l := l) (x := x m) (y := y m) hw hcα'
          (fun u v hu hv => by have := (hin m ⟨ham, hmp⟩ u v hu hv).2; rwa [hθm] at this) h h'
        exact this
    · obtain ⟨t, ht, e1, e2, -⟩ := first_pass hl hw hR0 hp ham
        (fun t ht u v hu hv => (hin t ⟨ht.1, ht.2.trans hmp⟩ u v hu hv).2)
        (by rw [ha]; simpa using hxa) (by rw [hθm]; exact h)
      have h1 := pass_side hw hwl (by linarith) hα hs (hmin t ⟨ht.1, ht.2.trans hmp⟩)
        (hbefore t ht) e1 e2
      have h2 := hp.mono_n (P := α) ht.2 fun u hu =>
        ⟨by linarith [hmin u ⟨ht.1.trans hu.1, hu.2.trans hmp⟩], hbefore u ⟨ht.1.trans hu.1, hu.2⟩⟩
      linarith
  -- continue from heading `α` to the peak
  set P := θ p with hPdef
  obtain ⟨s', e, hms, hse, hep, hθs', hθe, hwin', -⟩ :=
    crossing hmp hP cθ hθm.le le_rfl
  have wide : ∀ t ∈ Icc m p, θ t ∈ Icc (P - π) P := fun t ht =>
    ⟨by linarith [hmin t ⟨ham.trans ht.1, ht.2⟩], hmax t ⟨ham.trans ht.1, ht.2⟩⟩
  have m1 := hp.mono_n (P := P) hms fun t ht => wide t ⟨ht.1, ht.2.trans (hse.trans hep)⟩
  have m2 := hp.progress_n (P := P) hR0 hse fun t ht =>
    ⟨by linarith [(hwin' t ht).1], (hwin' t ht).2⟩
  have m3 := hp.mono_n (P := P) hep fun t ht => wide t ⟨(hms.trans hse).trans ht.1, ht.2⟩
  rw [hθs', hθe, sub_self, cos_zero] at m2
  have hsP : 0 ≤ sin P := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsPα : 0 ≤ sin (P - α) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hN : w / 2 * cos (P - α) ≤ x m * sin P + y m * cos P := by
    have e1 : (x m * sin P + y m * cos P) * sin α =
        sin P * (x m * sin α + y m * cos α) - sin (P - α) * y m := by
      rw [sin_sub]; ring
    have e2 : cos (P - α) * sin α = sin P - sin (P - α) * cos α := by
      have := sin_add (P - α) α
      rw [sub_add_cancel] at this; linarith
    have h1 := mul_le_mul_of_nonneg_left hside hsP
    have h2 := mul_le_mul_of_nonneg_left hym hsPα
    refine le_of_mul_le_mul_right ?_ hsα
    rw [e1, mul_assoc, e2]; linarith
  linarith

/-- `SRegion` is symmetric under the point reflection `(X, Y) ↦ (c - X, c - D - Y)`, and so is the condition
that the body lies in it. No hypotheses on the parameters. -/
theorem reflect_body {l w c D x y β : ℝ} (h : BodyIn l w x y β (SRegion c D)) :
    BodyIn l w (c - x) (c - D - y) β (SRegion c D) := by
  intro u v hu hv
  obtain ⟨h1, h2, h3, h4⟩ := h (-u) (-v) (by rwa [abs_neg]) (by rwa [abs_neg])
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rcases h4 with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rcases h3 with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-- The S-corridor region is contained in the region seen by the first turn. No hypotheses. -/
theorem SRegion.half {c D X Y : ℝ} (h : SRegion c D X Y) : HalfRegion c X Y := ⟨h.1, h.2.2.1⟩

/-- **Interaction theorem, lower bound, for headings in `[-π/4, 3π/4]`.** If the two turning circles cannot
be separated at width `c`, then no traversal in the sense of `STurn` exists. Exact hypotheses:
* shape and radius: `0 < w ≤ l`, `R ≥ w/2`, `R ≥ (l-w)/2`;
* a free certificate angle `α` in `[π/4, π/2]` with `w √2 ≤ l (sin α + cos α) + w (cos α - sin α)`;
* widths: `w ≤ c ≤ D`, `c < l sin α + w cos α`, `(R - w/2) cos α ≤ ρ - c`, `c sin α + (c - D) cos α < w`;
* circles too close: `(c + 2(R - w/2) sin α)² + (c - D + 2(R - w/2) cos α)² < (2R)²`.

The heading window is part of `STurn`; `sturn_impossible_all` removes it for `c < windowWidth l w R`. -/
theorem sturn_impossible {l w R c D α a b : ℝ} {x y θ : ℝ → ℝ} (hw : 0 < w) (hwl : w ≤ l)
    (hR : w / 2 ≤ R) (hR' : (l - w) / 2 ≤ R) (hα4 : π / 4 ≤ α) (hα : α ≤ π / 2)
    (hs : w * √2 ≤ l * (sin α + cos α) + w * (cos α - sin α))
    (hwc : w ≤ c) (hcD : c ≤ D) (hc : c < l * sin α + w * cos α)
    (htop : (R - w / 2) * cos α ≤ rho l w R - c)
    (hsq : c * sin α + (c - D) * cos α < w)
    (hcirc : (c + 2 * (R - w / 2) * sin α) ^ 2 + (c - D + 2 * (R - w / 2) * cos α) ^ 2 < (2 * R) ^ 2)
    (h : STurn l w R c D x y θ a b) : False := by
  have hπ := pi_pos
  have hl : 0 < l := by linarith
  have hR0 : 0 < R := by linarith
  have hq := h.path.reflect c (c - D)
  have hcα : 0 ≤ cos α := cos_nonneg_of_mem_Icc ⟨by linarith, hα⟩
  have hxa : x a - l / 2 < 0 := by linarith [h.start_pos]
  have hxb : c - x (- -b) - l / 2 < 0 := by rw [neg_neg]; linarith [h.end_pos]
  have hin' : ∀ t ∈ Icc (-b) (-a), BodyIn l w (c - x (-t)) (c - D - y (-t)) (θ (-t)) (SRegion c D) :=
    fun t ht => reflect_body (h.inside (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  obtain ⟨p, hpm, hpmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 h.hab)
    (h.path.continuous hR0).continuousOn
  have hmax : ∀ t ∈ Icc a b, θ t ≤ θ p := fun t ht => hpmax ht
  rcases le_or_gt α (θ p) with hP | hP
  · have k1 := first_turn hw hwl hR hR' hα4 hα hs hc htop h.path hpm.1 h.start_heading hxa hP
      (h.window p hpm).2 (fun t ht => hmax t ⟨ht.1, ht.2.trans hpm.2⟩)
      (fun t ht => (h.window t ⟨ht.1, ht.2.trans hpm.2⟩).1)
      (fun t ht u v hu hv => (h.inside t ⟨ht.1, ht.2.trans hpm.2⟩ u v hu hv).half)
    have k2 := first_turn (a := -b) (p := -p) hw hwl hR hR' hα4 hα hs hc htop hq
      (neg_le_neg hpm.2) (by simpa using h.end_heading) hxb (by simpa using hP)
      (by simpa using (h.window p hpm).2)
      (fun t ht => by
        simpa using hmax (-t) ⟨by linarith [ht.2, hpm.1], by linarith [ht.1]⟩)
      (fun t ht => (h.window (-t) ⟨by linarith [ht.2, hpm.1], by linarith [ht.1]⟩).1)
      (fun t ht u v hu hv => (hin' t ⟨ht.1, by linarith [ht.2, hpm.1]⟩ u v hu hv).half)
    simp only [neg_neg] at k2
    set P := θ p
    have hdot := dot_le (A := c + 2 * (R - w / 2) * sin α) (B := c - D + 2 * (R - w / 2) * cos α)
      (sqrt_nonneg _) (sq_sqrt (by positivity)).ge (sin_sq_add_cos_sq P)
    have hlt : √((c + 2 * (R - w / 2) * sin α) ^ 2 + (c - D + 2 * (R - w / 2) * cos α) ^ 2) < 2 * R :=
      (sqrt_lt' (by linarith)).2 hcirc
    rw [cos_sub] at k1 k2
    nlinarith
  · -- the heading never reaches `α`: the body must squeeze between the two corners
    have hall : ∀ t ∈ Icc a b, θ t ≤ α := fun t ht => (hmax t ht).trans hP.le
    obtain ⟨t₁, ht₁, e1, e2, hlt⟩ := first_pass hl hw hR0 h.path h.hab
      (fun t ht u v hu hv => (h.inside t ht u v hu hv).2.2.1)
      (by rw [h.start_heading]; simpa using hxa)
      (by rw [h.end_heading]; simp only [cos_zero, sin_zero]; linarith [h.end_pos])
    obtain ⟨t₂, ht₂, f1, f2, -⟩ := first_pass hl hw hR0 hq (neg_le_neg h.hab)
      (fun t ht u v hu hv => (hin' t ht u v hu hv).2.2.1)
      (by simp only [neg_neg, h.end_heading, cos_zero, sin_zero]; linarith [h.end_pos])
      (by simp only [neg_neg, h.start_heading, cos_zero, sin_zero]; linarith [h.start_pos])
    have ht₂' : -t₂ ∈ Icc a b := ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩
    rcases le_or_gt t₁ (-t₂) with h12 | h12
    · have g1 := pass_side hw hwl (by linarith) hα hs (h.window t₁ ht₁).1 (hall t₁ ht₁) e1 e2
      have g2 := pass_side hw hwl (by linarith) hα hs (h.window _ ht₂').1 (hall _ ht₂') f1 f2
      have g3 := h.path.mono_n (P := α) h12 fun t ht =>
        ⟨by linarith [(h.window t ⟨ht₁.1.trans ht.1, ht.2.trans ht₂'.2⟩).1],
          hall t ⟨ht₁.1.trans ht.1, ht.2.trans ht₂'.2⟩⟩
      linarith
    · have hr := hlt (-t₂) ⟨ht₂'.1, h12⟩
      have hw' := h.window _ ht₂'
      have ha' := hall _ ht₂'
      set β := θ (-t₂)
      have hcβ : 0 < cos β := by
        rcases ha'.lt_or_eq with h0 | h0
        · exact cos_pos_of_mem_Ioo ⟨by linarith [hw'.1], by linarith⟩
        · exact absurd h0 ((hmax _ ht₂').trans_lt hP).ne
      have g1 := corner_static hw hcβ
        (fun u v hu hv => (h.inside _ ht₂' u v hu hv).2.2.1) hr
        (by have := mul_le_of_le_one_right hw.le (sin_le_one β); linarith)
      have g2 : w / 2 ≤ (c - x (-t₂)) * sin β + (c - D - y (-t₂)) * cos β := by
        have : c - x (-t₂) = l / 2 * cos β + w / 2 * sin β := by linarith
        have e : (c - x (-t₂)) * sin β + (c - D - y (-t₂)) * cos β =
            w / 2 * (sin β ^ 2 + cos β ^ 2) +
              cos β * (c - D - y (-t₂) + l / 2 * sin β - w / 2 * cos β) := by
          rw [this]; ring
        rw [e, sin_sq_add_cos_sq]
        linarith [mul_nonneg hcβ.le f2]
      have g3 : w ≤ c * sin β + (c - D) * cos β := by linarith
      rcases le_total β 0 with h0 | h0
      · have s1 : sin β ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le h0 (by linarith [hw'.1])
        have s2 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ c by linarith) s1
        have s3 := mul_nonpos_of_nonpos_of_nonneg (show c - D ≤ 0 by linarith) hcβ.le
        linarith
      · have s1 : sin β ≤ sin α := sin_le_sin_of_le_of_le_pi_div_two (by linarith) hα ha'
        have s2 : cos α ≤ cos β := cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) ha'
        have s3 := mul_le_mul_of_nonneg_left s1 (show 0 ≤ c by linarith)
        have s4 := mul_le_mul_of_nonpos_left s2 (show c - D ≤ 0 by linarith)
        linarith

end MiRCorridor
