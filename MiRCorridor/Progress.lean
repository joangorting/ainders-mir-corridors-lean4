/-
Author: Anders Houlberg, Ainders Math Lab, Copenhagen (ORCID: 0009-0001-5943-3957)
Progress and crossing lemmas for forward motion with Lipschitz heading.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open Real Set Filter Topology

namespace MiRCorridor

/-- **Progress lemma.** Let `R > 0` and `a ≤ b`. If `x' = cos θ` everywhere, `θ` is `1/R`-Lipschitz, and
`θ` stays in `[0, π/2]` on `[a, b]`, then `x` advances over `[a, b]` by at least `R (sin θ b - sin θ a)`.
The heading need not be differentiable. -/
theorem progress {R a b : ℝ} (hR : 0 < R) (hab : a ≤ b) {x θ : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (cos (θ t)) t)
    (hθ : ∀ s t, |θ s - θ t| ≤ |s - t| / R)
    (hr : ∀ t ∈ Icc a b, θ t ∈ Icc 0 (π / 2)) :
    R * (sin (θ b) - sin (θ a)) ≤ x b - x a := by
  have hcont : Continuous θ := by
    refine Metric.continuous_iff.2 fun t ε hε => ⟨ε * R, by positivity, fun s hs => ?_⟩
    rw [Real.dist_eq] at hs ⊢
    exact (hθ s t).trans_lt ((div_lt_iff₀ hR).2 hs)
  have key : ∀ t ∈ Ico a b, ∀ r, cos (θ t) < r →
      ∃ᶠ z in 𝓝[>] t, slope (fun s => R * sin (θ s)) t z < r := by
    intro t ht r hrt
    apply Eventually.frequently
    have hc : Continuous fun z => cos ((θ z + θ t) / 2) := by fun_prop
    have h1 : ∀ᶠ z in 𝓝[>] t, cos ((θ z + θ t) / 2) < r := by
      apply (hc.tendsto t).mono_left nhdsWithin_le_nhds |>.eventually_lt_const
      simpa using hrt
    have h2 : ∀ᶠ z in 𝓝[>] t, z ∈ Ioo t b := Ioo_mem_nhdsGT ht.2
    filter_upwards [h1, h2] with z hz1 hz2
    have hzt : 0 < z - t := sub_pos.2 hz2.1
    have hz := hr z ⟨ht.1.trans hz2.1.le, hz2.2.le⟩
    have ht' := hr t ⟨ht.1, ht.2.le⟩
    have hcos : 0 ≤ cos ((θ z + θ t) / 2) :=
      cos_nonneg_of_mem_Icc ⟨by linarith [hz.1, ht'.1, pi_pos], by linarith [hz.2, ht'.2]⟩
    have hsin : 2 * sin ((θ z - θ t) / 2) ≤ (z - t) / R := by
      have h3 := hθ z t
      rw [abs_of_pos hzt] at h3
      have h4 : |sin ((θ z - θ t) / 2)| ≤ |(θ z - θ t) / 2| := abs_sin_le_abs
      rw [abs_div, abs_two] at h4
      linarith [le_abs_self (sin ((θ z - θ t) / 2))]
    have hle : R * sin (θ z) - R * sin (θ t) ≤ (z - t) * cos ((θ z + θ t) / 2) := by
      have h5 := mul_le_mul_of_nonneg_right hsin (mul_nonneg hR.le hcos)
      have h6 : (z - t) / R * (R * cos ((θ z + θ t) / 2)) = (z - t) * cos ((θ z + θ t) / 2) := by
        field_simp
      rw [h6] at h5
      calc R * sin (θ z) - R * sin (θ t) = R * (sin (θ z) - sin (θ t)) := by ring
        _ = 2 * sin ((θ z - θ t) / 2) * (R * cos ((θ z + θ t) / 2)) := by
            rw [sin_sub_sin]; ring
        _ ≤ _ := h5
    rw [slope_def_field, div_lt_iff₀ hzt]
    nlinarith
  have := image_le_of_liminf_slope_right_le_deriv_boundary
    (f := fun s => R * sin (θ s)) (a := a) (b := b)
    (B := fun s => x s - x a + R * sin (θ a)) (B' := fun s => cos (θ s))
    (by fun_prop) (by simp only [sub_self, zero_add, le_refl])
    (fun s _ => (((hx s).continuousAt.sub continuousAt_const).add
      continuousAt_const).continuousWithinAt)
    (fun s _ => (((hx s).sub_const (x a)).add_const (R * sin (θ a))).hasDerivWithinAt)
    key (right_mem_Icc.2 hab)
  linarith

/-- **Crossing lemma.** Let `a ≤ b` and `α ≤ β`. A continuous function with `f a ≤ α` and `β ≤ f b` has a
subinterval `[s, t]` of `[a, b]` on which it runs from `α` to `β` while staying in `[α, β]`; moreover
`f < β` on `[a, t)`. -/
theorem crossing {a b α β : ℝ} (hab : a ≤ b) (hαβ : α ≤ β) {f : ℝ → ℝ} (hf : Continuous f)
    (ha : f a ≤ α) (hb : β ≤ f b) :
    ∃ s t, a ≤ s ∧ s ≤ t ∧ t ≤ b ∧ f s = α ∧ f t = β ∧
      (∀ u ∈ Icc s t, f u ∈ Icc α β) ∧ ∀ u ∈ Ico a t, f u < β := by
  obtain ⟨t, ⟨ht, htβ⟩, htmin⟩ :=
    (isCompact_Icc.inter_right (isClosed_Ici.preimage hf) :
      IsCompact (Icc a b ∩ f ⁻¹' Ici β)).exists_isLeast ⟨b, ⟨hab, le_rfl⟩, hb⟩
  have hft : f t = β := by
    refine le_antisymm (not_lt.1 fun h => ?_) htβ
    obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc ht.1 hf.continuousOn
      ⟨ha.trans hαβ, h.le⟩
    have : t ≤ u := htmin ⟨⟨hu.1, hu.2.trans ht.2⟩, hfu.ge⟩
    have : u = t := le_antisymm hu.2 this
    subst this; exact absurd hfu h.ne'
  obtain ⟨s, ⟨hs, hsα⟩, hsmax⟩ :=
    (isCompact_Icc.inter_right (isClosed_Iic.preimage hf) :
      IsCompact (Icc a t ∩ f ⁻¹' Iic α)).exists_isGreatest ⟨a, ⟨le_rfl, ht.1⟩, ha⟩
  have hfs : f s = α := by
    refine le_antisymm hsα (not_lt.1 fun h => ?_)
    obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc hs.2 hf.continuousOn
      ⟨h.le, hαβ.trans hft.ge⟩
    have : u ≤ s := hsmax ⟨⟨hs.1.trans hu.1, hu.2⟩, hfu.le⟩
    have : u = s := le_antisymm this hu.1
    subst this; exact absurd hfu h.ne
  refine ⟨s, t, hs.1, hs.2, ht.2, hfs, hft,
    fun u hu => ⟨not_lt.1 fun h => ?_, not_lt.1 fun h => ?_⟩,
    fun u hu => not_le.1 fun h =>
      absurd (htmin ⟨⟨hu.1, hu.2.le.trans ht.2⟩, h⟩) (not_le.2 hu.2)⟩
  · have h1 : u ≤ s := hsmax ⟨⟨hs.1.trans hu.1, hu.2⟩, h.le⟩
    have : u = s := le_antisymm h1 hu.1
    subst this; exact absurd hfs h.ne
  · have h1 : t ≤ u := htmin ⟨⟨(hs.1.trans hu.1), hu.2.trans ht.2⟩, h.le⟩
    have : u = t := le_antisymm hu.2 h1
    subst this; exact absurd hft h.ne'

end MiRCorridor
