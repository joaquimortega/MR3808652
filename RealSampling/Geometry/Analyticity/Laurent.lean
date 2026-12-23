/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Cauchy's formula on an annulus without negative Laurent coefficients

If `φ` is holomorphic near the annulus `r₁ ≤ |η| ≤ r` and `∮_{|η|=r} φ (η) η ^ j = 0` for all
`j`, then Cauchy's formula on the outer circle alone gives the values of `φ` in the annulus.
See `blueprint/M07_Geometry.md`.
-/

open Set Filter Topology Metric Complex
open scoped Real

@[expose] public section

namespace RealSampling

/-- The integral over the inner circle vanishes if all the moments of `φ` do. -/
theorem circleIntegral_sub_inv_mul_eq_zero {φ : ℂ → ℂ} {r₁ : ℝ} (h1 : 0 < r₁)
    (hφ : ContinuousOn φ (sphere 0 r₁)) (hmom : ∀ j : ℕ, (∮ η in C(0, r₁), φ η * η ^ j) = 0)
    {ζ : ℂ} (hζ : r₁ < ‖ζ‖) : (∮ η in C(0, r₁), (η - ζ)⁻¹ * φ η) = 0 := by
  have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (h1.trans hζ)
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) r₁).exists_bound_of_continuousOn hφ
  have hmem : ∀ θ, circleMap 0 r₁ θ ∈ sphere (0 : ℂ) r₁ := circleMap_mem_sphere 0 h1.le
  have hnorm : ∀ θ, ‖circleMap 0 r₁ θ‖ = r₁ := fun θ ↦ by simpa using hmem θ
  have hq : r₁ / ‖ζ‖ < 1 := (div_lt_one (h1.trans hζ)).2 hζ
  have hq0 : 0 ≤ r₁ / ‖ζ‖ := by positivity
  have hcont : Continuous fun θ ↦ φ (circleMap 0 r₁ θ) :=
    hφ.comp_continuous (continuous_circleMap 0 r₁) hmem
  set F : ℕ → ℝ → ℂ := fun j θ ↦ deriv (circleMap 0 r₁) θ •
    (-(ζ⁻¹ * (circleMap 0 r₁ θ / ζ) ^ j) * φ (circleMap 0 r₁ θ)) with hF
  have hsum : HasSum (fun j ↦ ∫ θ in (0 : ℝ)..2 * π, F j θ)
      (∫ θ in (0 : ℝ)..2 * π, deriv (circleMap 0 r₁) θ •
        ((circleMap 0 r₁ θ - ζ)⁻¹ * φ (circleMap 0 r₁ θ))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun j _ ↦ r₁ * (‖ζ‖⁻¹ * (r₁ / ‖ζ‖) ^ j * M)) (fun j ↦ ?_) (fun j ↦ ?_) ?_ ?_ ?_
    · have : Continuous (deriv (circleMap 0 r₁)) := by
        rw [funext (deriv_circleMap 0 r₁)]
        fun_prop
      exact (this.smul (((continuous_const.mul (((continuous_circleMap 0 r₁).div_const
        _).pow j)).neg).mul hcont)).aestronglyMeasurable
    · refine Eventually.of_forall fun θ _ ↦ ?_
      simp only [hF, norm_smul, deriv_circleMap, norm_mul, norm_neg, norm_inv, norm_pow,
        norm_div, hnorm, Complex.norm_I, mul_one]
      gcongr
      exact hM _ (hmem θ)
    · refine Eventually.of_forall fun θ _ ↦ ?_
      exact (((summable_geometric_of_lt_one hq0 hq).mul_left _).mul_right _).mul_left _
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun θ _ ↦ ?_
      refine HasSum.const_smul _ (HasSum.mul_right _ ?_)
      set η := circleMap 0 r₁ θ with hη
      have hlt : ‖η / ζ‖ < 1 := by rwa [norm_div, hnorm]
      have hne : η - ζ ≠ 0 := by
        refine sub_ne_zero.2 fun h ↦ ?_
        rw [← h, hnorm] at hζ
        exact lt_irrefl _ hζ
      have hne' : ζ - η ≠ 0 := by rwa [← neg_sub, neg_ne_zero]
      have h := ((hasSum_geometric_of_norm_lt_one hlt).mul_left ζ⁻¹).neg
      have hval : -(ζ⁻¹ * (1 - η / ζ)⁻¹) = (η - ζ)⁻¹ := by
        rw [one_sub_div hζ0, inv_div, ← neg_sub ζ η, inv_neg]
        field_simp
      rwa [hval] at h
  have h0 : ∀ j, (∫ θ in (0 : ℝ)..2 * π, F j θ) = 0 := by
    intro j
    change (∮ η in C(0, r₁), -(ζ⁻¹ * (η / ζ) ^ j) * φ η) = 0
    have : (fun η ↦ -(ζ⁻¹ * (η / ζ) ^ j) * φ η) =
        fun η ↦ (-(ζ⁻¹ * (ζ ^ j)⁻¹)) • (φ η * η ^ j) := by
      funext η
      rw [smul_eq_mul, div_pow]
      ring
    rw [this, circleIntegral.integral_smul, hmom, smul_zero]
  simp only [h0] at hsum
  exact hsum.unique hasSum_zero

/-- **Cauchy's formula on an annulus** for a function without negative Laurent coefficients. -/
theorem circleIntegral_sub_inv_mul_eq {φ : ℂ → ℂ} {r₁ r : ℝ} (h1 : 0 < r₁)
    (hφ : ∀ η : ℂ, r₁ ≤ ‖η‖ → ‖η‖ ≤ r → AnalyticAt ℂ φ η)
    (hmom : ∀ j : ℕ, (∮ η in C(0, r), φ η * η ^ j) = 0)
    {ζ : ℂ} (hζ : r₁ < ‖ζ‖) (hζ' : ‖ζ‖ < r) :
    (2 * π * I)⁻¹ * (∮ η in C(0, r), (η - ζ)⁻¹ * φ η) = φ ζ := by
  have hr : r₁ ≤ r := (hζ.trans hζ').le
  have hr0 : 0 < r := h1.trans_le hr
  have hann : ∀ η ∈ closedBall (0 : ℂ) r \ ball 0 r₁, r₁ ≤ ‖η‖ ∧ ‖η‖ ≤ r := by
    intro η hη
    simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt] at hη
    exact ⟨hη.2, hη.1⟩
  have hann' : ∀ η ∈ (ball (0 : ℂ) r \ closedBall 0 r₁) \ ∅,
      η ∈ closedBall (0 : ℂ) r \ ball 0 r₁ := fun η hη ↦
    ⟨ball_subset_closedBall hη.1.1, fun h ↦ hη.1.2 (ball_subset_closedBall h)⟩
  -- the moments over the inner circle
  have hmom₁ : ∀ j : ℕ, (∮ η in C(0, r₁), φ η * η ^ j) = 0 := by
    intro j
    have han : ∀ η ∈ closedBall (0 : ℂ) r \ ball 0 r₁,
        AnalyticAt ℂ (fun η ↦ φ η * η ^ j) η := fun η hη ↦
      (hφ η (hann η hη).1 (hann η hη).2).fun_mul (analyticAt_id.fun_pow j)
    rw [← circleIntegral_eq_of_differentiable_on_annulus_off_countable h1 hr countable_empty
      (fun η hη ↦ (han η hη).continuousAt.continuousWithinAt)
      (fun η hη ↦ (han η (hann' η hη)).differentiableAt), hmom]
  -- the difference quotient is holomorphic in the annulus
  have hds : ∀ η ∈ closedBall (0 : ℂ) r \ ball 0 r₁, AnalyticAt ℂ (dslope φ ζ) η := by
    intro η hη
    rcases eq_or_ne η ζ with rfl | hne
    · obtain ⟨p, hp⟩ := hφ η hζ.le hζ'.le
      exact hp.dslope_fslope.analyticAt
    · have : AnalyticAt ℂ (fun z ↦ (z - ζ)⁻¹ * (φ z - φ ζ)) η :=
        ((analyticAt_id.fun_sub analyticAt_const).fun_inv (sub_ne_zero.2 hne)).fun_mul
          ((hφ η (hann η hη).1 (hann η hη).2).fun_sub analyticAt_const)
      refine this.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hne] with z hz
      rw [dslope_of_ne _ hz, slope_def_field, div_eq_inv_mul]
  have heq := circleIntegral_eq_of_differentiable_on_annulus_off_countable h1 hr countable_empty
    (fun η hη ↦ (hds η hη).continuousAt.continuousWithinAt)
    (fun η hη ↦ (hds η (hann' η hη)).differentiableAt)
  have hsplit : ∀ ρ : ℝ, 0 < ρ → ρ ≠ ‖ζ‖ → (∀ η ∈ sphere (0 : ℂ) ρ, AnalyticAt ℂ φ η) →
      (∮ η in C(0, ρ), dslope φ ζ η) =
        (∮ η in C(0, ρ), (η - ζ)⁻¹ * φ η) - φ ζ * ∮ η in C(0, ρ), (η - ζ)⁻¹ := by
    intro ρ hρ hρζ han
    have hne : ∀ η ∈ sphere (0 : ℂ) ρ, η - ζ ≠ 0 := by
      intro η hη h
      rw [sub_eq_zero.1 h, mem_sphere_zero_iff_norm] at hη
      exact hρζ hη.symm
    have hinv : ContinuousOn (fun η ↦ (η - ζ)⁻¹) (sphere (0 : ℂ) ρ) :=
      (continuousOn_id.sub continuousOn_const).inv₀ hne
    have hc : ContinuousOn φ (sphere (0 : ℂ) ρ) := fun η hη ↦
      (han η hη).continuousAt.continuousWithinAt
    have h1 : CircleIntegrable (fun η ↦ (η - ζ)⁻¹ * φ η) 0 ρ :=
      (hinv.mul hc).circleIntegrable hρ.le
    have h2 : CircleIntegrable (fun η ↦ φ ζ * (η - ζ)⁻¹) 0 ρ :=
      (continuousOn_const.mul hinv).circleIntegrable hρ.le
    rw [← circleIntegral.integral_const_mul, ← circleIntegral.integral_sub h1 h2]
    refine circleIntegral.integral_congr hρ.le fun η hη ↦ ?_
    have : η ≠ ζ := sub_ne_zero.1 (hne η hη)
    rw [dslope_of_ne _ this, slope_def_field]
    ring
  have hs : ∀ ρ, r₁ ≤ ρ → ρ ≤ r → ∀ η ∈ sphere (0 : ℂ) ρ, AnalyticAt ℂ φ η := by
    intro ρ hρ hρ' η hη
    rw [mem_sphere_zero_iff_norm] at hη
    exact hφ η (hη ▸ hρ) (hη ▸ hρ')
  rw [hsplit r hr0 hζ'.ne' (hs r hr le_rfl), hsplit r₁ h1 hζ.ne (hs r₁ le_rfl hr),
    circleIntegral.integral_sub_inv_of_mem_ball (by simpa using hζ'),
    circleIntegral_sub_inv_mul_eq_zero h1
      (fun η hη ↦ (hs r₁ le_rfl hr η hη).continuousAt.continuousWithinAt) hmom₁ hζ] at heq
  have h0 : (∮ η in C(0, r₁), (η - ζ)⁻¹) = 0 := by
    have han : ∀ η ∈ closedBall (0 : ℂ) r₁, AnalyticAt ℂ (fun η ↦ (η - ζ)⁻¹) η := by
      intro η hη
      refine (analyticAt_id.fun_sub analyticAt_const).fun_inv (sub_ne_zero.2 ?_)
      rintro rfl
      exact hζ.not_ge (mem_closedBall_zero_iff.1 hη)
    exact circleIntegral_eq_zero_of_differentiable_on_off_countable h1.le countable_empty
      (fun η hη ↦ (han η hη).continuousAt.continuousWithinAt)
      (fun η hη ↦ (han η (ball_subset_closedBall hη.1)).differentiableAt)
  rw [h0, mul_zero, sub_zero, sub_eq_zero] at heq
  rw [heq]
  field_simp [two_pi_I_ne_zero]

end RealSampling
