/-
Author: Anders Houlberg, Ainders Math Lab, Copenhagen (ORCID: 0009-0001-5943-3957)
Model: rectangular body, forward unit-speed motion, curvature at most `1/R`, L-corridor.
-/
module

public import MiRCorridor.Progress
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

open Real Set

namespace MiRCorridor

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

/-- The critical width of Theorem A. -/
noncomputable def cStar (l w R : ℝ) : ℝ := rho l w R - (R - w / 2) / √2

/-- For `R > 0` the heading of a forward path is continuous. -/
theorem ForwardPath.continuous {R : ℝ} {x y θ : ℝ → ℝ} (hR : 0 < R) (h : ForwardPath R x y θ) :
    Continuous θ := by
  refine Metric.continuous_iff.2 fun t ε hε => ⟨ε * R, by positivity, fun s hs => ?_⟩
  rw [Real.dist_eq] at hs ⊢
  exact (h.lip s t).trans_lt ((div_lt_iff₀ hR).2 hs)

/-- Let `R > 0` and `a ≤ b`. If a forward path has headings in `[P - π/2, P]` on `[a, b]`, its motion
along `n(P) = (sin P, cos P)` is at least `R (cos (P - θ b) - cos (P - θ a))`. -/
theorem ForwardPath.progress_n {R P a b : ℝ} {x y θ : ℝ → ℝ} (hR : 0 < R)
    (h : ForwardPath R x y θ) (hab : a ≤ b) (hr : ∀ t ∈ Icc a b, θ t ∈ Icc (P - π / 2) P) :
    R * (cos (P - θ b) - cos (P - θ a)) ≤
      (x b * sin P + y b * cos P) - (x a * sin P + y a * cos P) := by
  have key := progress (x := fun t => x t * sin P + y t * cos P) (θ := fun t => θ t - P + π / 2)
    hR hab ?_ ?_ ?_
  · have e : ∀ t, sin (θ t - P + π / 2) = cos (P - θ t) := fun t => by
      rw [sin_add_pi_div_two, ← cos_neg]; ring_nf
    simpa only [e] using key
  · intro t
    have := ((h.hx t).mul_const (sin P)).add ((h.hy t).mul_const (cos P))
    convert this using 1
    rw [cos_add_pi_div_two, sin_sub]; ring
  · intro s t
    have := h.lip s t
    simpa using this
  · intro t ht
    have := hr t ht
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- Let `a ≤ b`. If a forward path has headings in `[P - π, P]` on `[a, b]`, it does not move backwards
along `n(P) = (sin P, cos P)`. -/
theorem ForwardPath.mono_n {R P a b : ℝ} {x y θ : ℝ → ℝ}
    (h : ForwardPath R x y θ) (hab : a ≤ b) (hr : ∀ t ∈ Icc a b, θ t ∈ Icc (P - π) P) :
    x a * sin P + y a * cos P ≤ x b * sin P + y b * cos P := by
  have hd : ∀ t, HasDerivAt (fun t => x t * sin P + y t * cos P) (sin (P - θ t)) t := fun t => by
    have := ((h.hx t).mul_const (sin P)).add ((h.hy t).mul_const (cos P))
    convert this using 1
    rw [sin_sub]; ring
  have hm : MonotoneOn (fun t => x t * sin P + y t * cos P) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t).deriv]
      have := hr t (interior_subset ht)
      exact sin_nonneg_of_nonneg_of_le_pi (by linarith [this.2]) (by linarith [this.1])
  exact hm (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab

/-- Point reflection plus time reversal: used to transfer first-turn facts to the second turn. -/
theorem ForwardPath.reflect {R : ℝ} {x y θ : ℝ → ℝ} (h : ForwardPath R x y θ) (X Y : ℝ) :
    ForwardPath R (fun t => X - x (-t)) (fun t => Y - y (-t)) (fun t => θ (-t)) where
  hx t := by
    have := ((h.hx (-t)).comp t (hasDerivAt_neg t)).const_sub X
    simpa [Function.comp_def] using this
  hy t := by
    have := ((h.hy (-t)).comp t (hasDerivAt_neg t)).const_sub Y
    simpa [Function.comp_def] using this
  lip s t := by
    have := h.lip (-s) (-t)
    rwa [show -s - -t = -(s - t) by ring, abs_neg] at this

/-- Diagonal mirror `(x, y) ↦ (y, x)` plus time reversal: swaps the two legs of the L-corridor. -/
theorem ForwardPath.swap {R : ℝ} {x y θ : ℝ → ℝ} (h : ForwardPath R x y θ) :
    ForwardPath R (fun t => y (-t)) (fun t => x (-t)) (fun t => π / 2 - θ (-t)) where
  hx t := by
    have := (h.hy (-t)).comp t (hasDerivAt_neg t)
    simpa [Function.comp_def, cos_pi_div_two_sub] using this
  hy t := by
    have := (h.hx (-t)).comp t (hasDerivAt_neg t)
    simpa [Function.comp_def, sin_pi_div_two_sub] using this
  lip s t := by
    have := h.lip (-t) (-s)
    rw [show -t - -s = s - t by ring] at this
    rwa [show π / 2 - θ (-s) - (π / 2 - θ (-t)) = θ (-t) - θ (-s) by ring]

/-- Horizontal mirror `y ↦ -y`: turns left swings into right swings. -/
theorem ForwardPath.mirror {R : ℝ} {x y θ : ℝ → ℝ} (h : ForwardPath R x y θ) :
    ForwardPath R x (fun t => -y t) (fun t => -θ t) where
  hx t := by simpa using h.hx t
  hy t := by
    have := (h.hy t).neg
    convert this using 1
    simp
  lip s t := by
    have := h.lip t s
    rw [abs_sub_comm t s] at this
    rwa [show -θ s - -θ t = θ t - θ s by ring]

/-- Join two forward paths whose positions and headings agree at time `m`. -/
theorem ForwardPath.glue {R m : ℝ} {x₁ y₁ θ₁ x₂ y₂ θ₂ : ℝ → ℝ}
    (h₁ : ForwardPath R x₁ y₁ θ₁) (h₂ : ForwardPath R x₂ y₂ θ₂)
    (ex : x₁ m = x₂ m) (ey : y₁ m = y₂ m) (eθ : θ₁ m = θ₂ m) :
    ForwardPath R (fun t => if t ≤ m then x₁ t else x₂ t) (fun t => if t ≤ m then y₁ t else y₂ t)
      (fun t => if t ≤ m then θ₁ t else θ₂ t) := by
  have glueD : ∀ (f g f' g' : ℝ → ℝ), (∀ t, HasDerivAt f (f' t) t) → (∀ t, HasDerivAt g (g' t) t) →
      f m = g m → f' m = g' m → ∀ t, HasDerivAt (fun t => if t ≤ m then f t else g t)
        (if t ≤ m then f' t else g' t) t := by
    intro f g f' g' hf hg e e' t
    rcases lt_trichotomy t m with h | h | h
    · rw [ite_eq_left h.le]
      refine (hf t).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with s hs
      exact ite_eq_left (le_of_lt hs)
    · subst h
      rw [ite_eq_left le_rfl, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := t)]
      refine HasDerivWithinAt.union ?_ ?_
      · exact (hf t).hasDerivWithinAt.congr (fun s hs => ite_eq_left hs) (ite_eq_left le_rfl)
      · rw [e']
        refine (hg t).hasDerivWithinAt.congr (fun s hs => ?_) ((ite_eq_left le_rfl).trans e)
        rcases eq_or_lt_of_le (show t ≤ s from hs) with rfl | hs'
        · exact (ite_eq_left le_rfl).trans e
        · exact ite_eq_right (not_le.2 hs')
    · rw [ite_eq_right (not_le.2 h)]
      refine (hg t).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with s hs
      exact ite_eq_right (not_le.2 hs)
  have mix : ∀ s t, s ≤ m → m < t → |θ₁ s - θ₂ t| ≤ |s - t| / R := by
    intro s t hs ht
    have h1 := h₁.lip s m
    have h2 := h₂.lip m t
    rw [abs_of_nonpos (show s - m ≤ 0 by linarith)] at h1
    rw [abs_of_nonpos (show m - t ≤ 0 by linarith)] at h2
    rw [abs_of_nonpos (show s - t ≤ 0 by linarith)]
    have := abs_sub_le (θ₁ s) (θ₁ m) (θ₂ t)
    rw [eθ] at this h1
    calc _ ≤ _ := this
      _ ≤ -(s - m) / R + -(m - t) / R := add_le_add h1 h2
      _ = -(s - t) / R := by ring
  refine ⟨fun t => ?_, fun t => ?_, fun s t => ?_⟩
  · have := glueD x₁ x₂ _ _ h₁.hx h₂.hx ex (by rw [eθ]) t
    convert this using 1
    split_ifs <;> rfl
  · have := glueD y₁ y₂ _ _ h₁.hy h₂.hy ey (by rw [eθ]) t
    convert this using 1
    split_ifs <;> rfl
  · by_cases hs : s ≤ m <;> by_cases ht : t ≤ m
    · simpa [hs, ht] using h₁.lip s t
    · simpa [hs, ht] using mix s t hs (not_le.1 ht)
    · have := mix t s ht (not_le.1 hs)
      simp only [hs, ht, ite_true, ite_false]
      rwa [abs_sub_comm, abs_sub_comm s t]
    · simpa [hs, ht] using h₂.lip s t

/-- For `R > 0`, straight motion with constant heading `α` through `(X, Y)` at time `m` is a forward path. -/
theorem straight {R : ℝ} (hR : 0 < R) (X Y α m : ℝ) :
    ForwardPath R (fun t => X + (t - m) * cos α) (fun t => Y - (t - m) * sin α) (fun _ => α) where
  hx t := by simpa using (((hasDerivAt_id t).sub_const m).mul_const (cos α)).const_add X
  hy t := by simpa using (((hasDerivAt_id t).sub_const m).mul_const (sin α)).const_sub Y
  lip s t := by simpa using by positivity

/-- For `R > 0`, the clockwise arc of radius `R` about `(X, Y)` with heading `P` at time `0` is a forward
path. -/
theorem arcCW {R : ℝ} (hR : 0 < R) (X Y P : ℝ) :
    ForwardPath R (fun t => X + R * sin (P + t / R)) (fun t => Y + R * cos (P + t / R))
      (fun t => P + t / R) where
  hx t := by
    have h : HasDerivAt (fun t : ℝ => P + t / R) (1 / R) t :=
      ((hasDerivAt_id' t).div_const R).const_add P
    refine ((h.sin.const_mul R).const_add X).congr_deriv ?_
    field_simp
  hy t := by
    have h : HasDerivAt (fun t : ℝ => P + t / R) (1 / R) t :=
      ((hasDerivAt_id' t).div_const R).const_add P
    refine ((h.cos.const_mul R).const_add Y).congr_deriv ?_
    field_simp
  lip s t := by
    rw [show P + s / R - (P + t / R) = (s - t) / R by ring, abs_div, abs_of_pos hR]

end MiRCorridor
