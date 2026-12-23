/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit

/-!
# Holomorphic functions that take every value a bounded number of times

The growth of a holomorphic function in a disc in terms of the number of times that it takes each
value (Cartan's identity), and the control of `|f|` on a small disc by the integral of `|f|` on its
diameter, by Lagrange interpolation. It replaces the theorem of Sadullaev used by M. Berman and
J. Ortega-Cerdà (MR3805019). See `blueprint/M06_OneVariable.md`.

## Implementation notes

* Cartan's identity is proved directly, with Fubini on the two circles, since the statements of
  Mathlib's value distribution theory need a function that is meromorphic on all of `ℂ`.
* In `exists_norm_eval_le_mul_integral` the nodes of the interpolation are minima of `‖Q‖` on the
  middle thirds of `N + 1` equal subintervals; the constant is `18 e²`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

/-- A function on a product of finite measure spaces that is bounded above, integrable in the
second variable and with integrable partial integrals is integrable. -/
private lemma integrable_of_le_of_integral_eq {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {L : α → β → ℝ} (hL : Measurable (Function.uncurry L)) {K : ℝ} (hLK : ∀ x y, L x y ≤ K)
    (hx : ∀ x, Integrable (L x) ν) (hI : Integrable (fun x ↦ ∫ y, L x y ∂ν) μ) :
    Integrable (Function.uncurry L) (μ.prod ν) := by
  have h1 : Integrable (Function.uncurry fun x y ↦ K - L x y) (μ.prod ν) := by
    refine (integrable_prod_iff (measurable_const.sub hL).aestronglyMeasurable).2
      ⟨.of_forall fun x ↦ (integrable_const K).sub (hx x), ?_⟩
    have h2 : ∀ x, ∫ y, ‖K - L x y‖ ∂ν = (∫ _, K ∂ν) - ∫ y, L x y ∂ν := by
      intro x
      rw [integral_congr_ae (g := fun y ↦ K - L x y)
        (.of_forall fun y ↦ Real.norm_of_nonneg (sub_nonneg.2 (hLK x y))),
        integral_sub (integrable_const K) (hx x)]
    change Integrable (fun x ↦ ∫ y, ‖K - L x y‖ ∂ν) μ
    simp only [h2]
    exact (integrable_const _).sub hI
  refine ((integrable_const K).sub h1).congr (.of_forall fun x ↦ ?_)
  exact sub_sub_cancel K (L x.1 x.2)

/-- The mean on the circle of radius `R` of `log ‖g - c‖`, `‖c‖ = 1`, by Jensen's formula: the
zeros of `g - c` are outside the disc of radius `r` where `‖g‖ ≤ 1 / 2`. -/
private lemma circleAverage_log_norm_sub_le {g : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) (hgm : ∀ z ∈ closedBall (0 : ℂ) r, ‖g z‖ ≤ 1 / 2)
    {p : ℕ} {c : ℂ} (hc1 : ‖c‖ = 1)
    (hD : ∑ᶠ z, MeromorphicOn.divisor (fun z ↦ g z - c) (closedBall 0 R) z ≤ p) :
    Real.circleAverage (fun z ↦ Real.log ‖g z - c‖) 0 R ≤
      Real.log ‖c - g 0‖ + p * Real.log (R / r) := by
  have hR : 0 < R := hr.trans hrR
  have hRabs : |R| = R := abs_of_pos hR
  have h0r : (0 : ℂ) ∈ closedBall (0 : ℂ) r := mem_closedBall_self hr.le
  have hlogRr : 0 ≤ Real.log (R / r) := Real.log_nonneg ((one_le_div hr).2 hrR.le)
  have han : AnalyticOnNhd ℂ (fun z ↦ g z - c) (closedBall 0 |R|) := by
    rw [hRabs]
    exact hg.sub analyticOnNhd_const
  have h0 : g 0 - c ≠ 0 := by
    intro h
    have := hgm 0 h0r
    rw [sub_eq_zero.1 h, hc1] at this
    norm_num at this
  have hJ := han.circleAverage_log_norm h0
  rw [hRabs] at hJ han
  set D := MeromorphicOn.divisor (fun z ↦ g z - c) (closedBall 0 R) with hDdef
  have hDfin : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall _ _)
  have hD0 : 0 ≤ D := MeromorphicOn.AnalyticOnNhd.divisor_nonneg han
  have hterm : ∀ u, (D u : ℝ) * Real.log (R * ‖(0 : ℂ) - u‖⁻¹)
      ≤ (D u : ℝ) * Real.log (R / r) := by
    intro u
    by_cases hu : D u = 0
    · simp [hu]
    have huR : u ∈ closedBall (0 : ℂ) R := D.supportWithinDomain hu
    have hzero : g u - c = 0 := by
      by_contra h
      apply hu
      rw [hDdef, MeromorphicOn.AnalyticOnNhd.divisor_apply han huR,
        (han u huR).analyticOrderAt_eq_zero.2 h]
      rfl
    have hur : r < ‖u‖ := by
      by_contra h
      have := hgm u (mem_closedBall_zero_iff.2 (not_lt.1 h))
      rw [sub_eq_zero.1 hzero, hc1] at this
      norm_num at this
    have hu0 : 0 < ‖u‖ := hr.trans hur
    refine mul_le_mul_of_nonneg_left ?_ (by exact_mod_cast hD0 u)
    rw [zero_sub, norm_neg, ← div_eq_mul_inv]
    exact Real.log_le_log (div_pos hR hu0) (div_le_div_of_nonneg_left hR.le hr hur.le)
  have hsum : ∑ᶠ u, (D u : ℝ) * Real.log (R * ‖(0 : ℂ) - u‖⁻¹) ≤ p * Real.log (R / r) := by
    have hsub : ∀ F : ℂ → ℝ, (Function.support fun u ↦ (D u : ℝ) * F u) ⊆ hDfin.toFinset := by
      intro F u hu
      rw [hDfin.coe_toFinset]
      intro h
      exact hu (by simp [h])
    rw [finsum_eq_sum_of_support_subset _ (hsub _)]
    refine (Finset.sum_le_sum fun u _ ↦ hterm u).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hlogRr
    rw [finsum_eq_sum_of_support_subset (s := hDfin.toFinset) _
      (by rw [hDfin.coe_toFinset])] at hD
    exact_mod_cast hD
  rw [hJ, norm_sub_rev c, add_comm (Real.log _)]
  exact add_le_add hsum le_rfl

/-- The normalized form of `norm_le_of_card_zeros_le`: the mean of `log⁺ ‖g‖` on the circle of
radius `R`, by Cartan's identity. -/
private lemma circleAverage_posLog_norm_le {g : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) (hgm : ∀ z ∈ closedBall (0 : ℂ) r, ‖g z‖ ≤ 1 / 2)
    {p : ℕ} {S : Set ℂ} (hS : S.Finite)
    (hp : ∀ c ∉ S, ∑ᶠ z, MeromorphicOn.divisor (fun z ↦ g z - c) (closedBall 0 R) z ≤ p) :
    Real.circleAverage (fun z ↦ Real.posLog ‖g z‖) 0 R ≤ p * Real.log (R / r) := by
  have hR : 0 < R := hr.trans hrR
  have h0r : (0 : ℂ) ∈ closedBall (0 : ℂ) r := mem_closedBall_self hr.le
  -- an upper bound for `log ‖g - c‖`, `‖c‖ = 1`
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hg.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self hR.le))
  set K : ℝ := Real.log (M + 1)
  have hK0 : 0 ≤ K := Real.log_nonneg (by linarith)
  have hmem : ∀ θ, circleMap 0 R θ ∈ closedBall (0 : ℂ) R := fun θ ↦
    sphere_subset_closedBall (circleMap_mem_sphere 0 hR.le θ)
  have hcont : Continuous fun θ ↦ g (circleMap 0 R θ) :=
    hg.continuousOn.comp_continuous (continuous_circleMap 0 R) hmem
  set L : ℝ → ℝ → ℝ := fun θ φ ↦ Real.log ‖g (circleMap 0 R θ) - circleMap 0 1 φ‖ with hLdef
  have hLK : ∀ θ φ, L θ φ ≤ K := by
    intro θ φ
    have h1 : ‖g (circleMap 0 R θ) - circleMap 0 1 φ‖ ≤ M + 1 := by
      refine (norm_sub_le _ _).trans (add_le_add (hM _ (hmem θ)) ?_)
      simp [norm_circleMap_zero]
    rcases (norm_nonneg (g (circleMap 0 R θ) - circleMap 0 1 φ)).lt_or_eq with h | h
    · exact Real.log_le_log h h1
    · simp only [hLdef, ← h, Real.log_zero]
      exact hK0
  have hLmeas : Measurable (Function.uncurry L) := by
    refine Real.measurable_log.comp (Continuous.measurable ?_)
    exact ((hcont.comp continuous_fst).sub ((continuous_circleMap 0 1).comp continuous_snd)).norm
  set μ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  have hμuniv : ∀ x : ℝ, ∫ _ in Ioc (0 : ℝ) (2 * Real.pi), x = 2 * Real.pi * x := by
    intro x
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), sub_zero, smul_eq_mul]
  have havg : ∀ (F : ℂ → ℝ) (ρ : ℝ),
      ∫ θ, F (circleMap 0 ρ θ) ∂μ = 2 * Real.pi * Real.circleAverage F 0 ρ := by
    intro F ρ
    rw [Real.circleAverage_def, smul_eq_mul, mul_inv_cancel_left₀ (by positivity),
      intervalIntegral.integral_of_le (by positivity)]
  -- the mean in `φ`
  have hφ : ∀ θ, ∫ φ, L θ φ ∂μ = 2 * Real.pi * Real.posLog ‖g (circleMap 0 R θ)‖ := by
    intro θ
    have h := havg (fun c ↦ Real.log ‖c - g (circleMap 0 R θ)‖) 1
    rw [circleAverage_log_norm_sub_const_eq_posLog] at h
    rw [← h]
    exact integral_congr_ae (.of_forall fun φ ↦ by simp only [hLdef, norm_sub_rev])
  have hφint : ∀ θ, Integrable (L θ) μ := by
    intro θ
    have h : CircleIntegrable (fun c ↦ Real.log ‖c - g (circleMap 0 R θ)‖) 0 1 :=
      MeromorphicOn.circleIntegrable_log_norm (f := fun c ↦ c - g (circleMap 0 R θ))
        (fun c _ ↦ (analyticAt_id.sub analyticAt_const).meromorphicAt)
    refine h.1.congr (.of_forall fun φ ↦ ?_)
    simp only [hLdef, norm_sub_rev]
  have hposcont : Continuous fun θ ↦ Real.posLog ‖g (circleMap 0 R θ)‖ :=
    Real.continuous_posLog.comp hcont.norm
  have hint : Integrable (Function.uncurry L) (μ.prod μ) :=
    integrable_of_le_of_integral_eq hLmeas hLK hφint
      (((continuous_const.mul hposcont).integrableOn_Ioc).congr (.of_forall fun θ ↦ (hφ θ).symm))
  -- the mean in `θ`
  have hθ : ∀ᵐ φ ∂μ, ∫ θ, L θ φ ∂μ
      ≤ 2 * Real.pi * (Real.log ‖circleMap 0 1 φ - g 0‖ + p * Real.log (R / r)) := by
    have hcount : (circleMap 0 1 ⁻¹' S).Countable :=
      hS.countable.preimage_circleMap 0 one_ne_zero
    filter_upwards [(hcount.ae_notMem volume).filter_mono (ae_mono Measure.restrict_le_self)]
      with φ hφS
    have hc1 : ‖circleMap 0 1 φ‖ = 1 := by rw [norm_circleMap_zero, abs_one]
    refine (havg (fun z ↦ Real.log ‖g z - circleMap 0 1 φ‖) R).trans_le
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact circleAverage_log_norm_sub_le hr hrR hg hgm hc1 (hp _ hφS)
  -- exchange the two means
  have hg0 : Real.posLog ‖g 0‖ = 0 := by
    rw [Real.posLog_eq_zero_iff, abs_norm]
    exact (hgm 0 h0r).trans (by norm_num)
  have h1 : ∫ φ, Real.log ‖circleMap 0 1 φ - g 0‖ ∂μ = 0 := by
    have h := havg (fun c ↦ Real.log ‖c - g 0‖) 1
    rwa [circleAverage_log_norm_sub_const_eq_posLog, hg0, mul_zero] at h
  have h2 : Integrable (fun φ ↦ Real.log ‖circleMap 0 1 φ - g 0‖) μ :=
    (MeromorphicOn.circleIntegrable_log_norm (f := fun c ↦ c - g 0) (c := 0) (R := 1)
      (fun c _ ↦ (analyticAt_id.sub analyticAt_const).meromorphicAt)).1
  have hswap : ∫ θ, ∫ φ, L θ φ ∂μ ∂μ = ∫ φ, ∫ θ, L θ φ ∂μ ∂μ := integral_integral_swap hint
  have hle : ∫ φ, ∫ θ, L θ φ ∂μ ∂μ ≤ 2 * Real.pi * (2 * Real.pi * (p * Real.log (R / r))) := by
    refine (integral_mono_ae hint.integral_prod_right
      ((h2.add (integrable_const _)).const_mul (2 * Real.pi)) hθ).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add h2 (integrable_const _), h1, zero_add, hμuniv]
  simp only [hφ] at hswap
  rw [integral_const_mul, havg (fun z ↦ Real.posLog ‖g z‖)] at hswap
  rw [← hswap] at hle
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left hle (by positivity)) (by positivity)

/-- Poisson–Jensen: in the disc of radius `R / 2`, `log ‖g‖` is at most three times the mean of
`log⁺ ‖g‖` on the circle of radius `R`. -/
private lemma log_norm_le_three_mul_circleAverage {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) {w : ℂ} (hw : ‖w‖ ≤ R / 2) (hgw : g w ≠ 0) :
    Real.log ‖g w‖ ≤ 3 * Real.circleAverage (fun z ↦ Real.posLog ‖g z‖) 0 R := by
  have hRabs : |R| = R := abs_of_pos hR
  have hwR : ‖w‖ < R := by linarith
  have hwb : w ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 hwR
  have hwc : w ∈ closedBall (0 : ℂ) R := ball_subset_closedBall hwb
  have hmer : MeromorphicOn g (closedBall 0 R) := hg.meromorphicOn
  have hord : meromorphicOrderAt g w = 0 := by
    rw [(hg w hwc).meromorphicOrderAt_eq, (hg w hwc).analyticOrderAt_eq_zero.2 hgw]
    rfl
  have h := MeromorphicOn.log_norm_meromorphicTrailingCoeffAt hwb hord hmer
  rw [(hg w hwc).meromorphicTrailingCoeffAt_of_ne_zero hgw] at h
  have hsum : 0 ≤ ∑ᶠ i, (MeromorphicOn.divisor g (ball 0 R) i : ℝ) *
      Real.log ‖Complex.canonicalFactor R (i - 0) (w - 0)‖ := by
    refine finsum_nonneg fun i ↦ ?_
    have hball : AnalyticOnNhd ℂ g (ball 0 R) := hg.mono ball_subset_closedBall
    by_cases hi : MeromorphicOn.divisor g (ball 0 R) i = 0
    · simp [hi]
    refine mul_nonneg (by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hball i)
      (Real.log_nonneg ?_)
    have hiR : i ∈ ball (0 : ℂ) R := (MeromorphicOn.divisor g (ball 0 R)).supportWithinDomain hi
    have hiw : w - i ≠ 0 := by
      refine sub_ne_zero.2 fun h ↦ hi ?_
      rw [← h, MeromorphicOn.AnalyticOnNhd.divisor_apply hball hwb,
        (hg w hwc).analyticOrderAt_eq_zero.2 hgw]
      rfl
    rw [mem_ball_zero_iff] at hiR
    have key : R * ‖w - i‖ ≤ ‖(R : ℂ) ^ 2 - (starRingEnd ℂ) i * w‖ := by
      refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
      have hid : ‖(R : ℂ) ^ 2 - (starRingEnd ℂ) i * w‖ ^ 2 - (R * ‖w - i‖) ^ 2
          = (R ^ 2 - ‖i‖ ^ 2) * (R ^ 2 - ‖w‖ ^ 2) := by
        rw [mul_pow]
        simp only [Complex.sq_norm, Complex.normSq_apply, ← Complex.ofReal_pow, Complex.sub_re,
          Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      have h1 : 0 ≤ R ^ 2 - ‖i‖ ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) hiR.le 2)
      have h2 : 0 ≤ R ^ 2 - ‖w‖ ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) hwR.le 2)
      linarith [mul_nonneg h1 h2]
    rw [sub_zero, sub_zero, Complex.canonicalFactor_apply, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hR.le, one_le_div (mul_pos hR (norm_pos_iff.2 hiw))]
    exact key
  have hsph : ∀ z ∈ sphere (0 : ℂ) |R|, z ∈ closedBall (0 : ℂ) R := fun z hz ↦ by
    rw [hRabs] at hz
    exact sphere_subset_closedBall hz
  have hP : ∀ z ∈ sphere (0 : ℂ) |R|, 0 ≤ poissonKernel 0 w z ∧ poissonKernel 0 w z ≤ 3 := by
    intro z hz
    rw [hRabs] at hz
    have hzR : ‖z‖ = R := mem_sphere_zero_iff_norm.1 hz
    constructor
    · rw [poissonKernel_def, sub_zero, sub_zero, hzR]
      exact div_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) hwR.le 2)) (sq_nonneg _)
    · have h1 := re_herglotzRieszKernel_le (c := 0) (w := w) hz hwb
      rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply, herglotzRieszKernel_def]
      refine h1.trans ?_
      rw [sub_zero, div_le_iff₀ (by linarith)]
      linarith
  have hPcont : Continuous fun θ ↦ poissonKernel 0 w (circleMap 0 R θ) := by
    simp only [poissonKernel_def, sub_zero]
    refine Continuous.div (by fun_prop) (by fun_prop) fun θ ↦ ?_
    refine pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 fun h ↦ ?_))
    rw [← h, norm_circleMap_zero, hRabs] at hwR
    exact lt_irrefl _ hwR
  have hPint : CircleIntegrable (poissonKernel 0 w • fun z ↦ Real.log ‖g z‖) 0 R := by
    have h1 : CircleIntegrable (fun z ↦ Real.log ‖g z‖) 0 R :=
      MeromorphicOn.circleIntegrable_log_norm (hmer.mono_set hsph)
    exact IntervalIntegrable.continuousOn_mul h1 hPcont.continuousOn
  have hQint : CircleIntegrable (fun z ↦ (3 : ℝ) • Real.posLog ‖g z‖) 0 R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    have h1 : ContinuousOn g (sphere 0 R) := hg.continuousOn.mono sphere_subset_closedBall
    exact (Real.continuous_posLog.comp_continuousOn h1.norm).const_smul (3 : ℝ)
  have hmono := Real.circleAverage_mono hPint hQint fun z hz ↦ by
    obtain ⟨h0, h3⟩ := hP z hz
    change poissonKernel 0 w z * Real.log ‖g z‖ ≤ 3 * Real.posLog ‖g z‖
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) h0).trans
      (mul_le_mul_of_nonneg_right h3 Real.posLog_nonneg)
  rw [Real.circleAverage_fun_smul] at hmono
  simp only [smul_eq_mul] at hmono
  change Real.circleAverage (poissonKernel 0 w • fun z ↦ Real.log ‖g z‖) 0 R ≤ _ at hmono
  linarith

/-- **Doubling.** Let `f` be holomorphic near the closed disc of radius `R`, `|f| ≤ m` in the disc
of radius `r < R`, and suppose that, except for finitely many values `c`, the function `f - c` has
at most `p` zeros in the closed disc of radius `R`, with multiplicity. Then `|f| ≤ 2 m (R / r) ^
(3 p)` in the disc of radius `R / 2`. -/
theorem norm_le_of_card_zeros_le {f : ℂ → ℂ} {r R m : ℝ} (hr : 0 < r) (hrR : r < R) (hm : 0 < m)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (hfm : ∀ z ∈ closedBall (0 : ℂ) r, ‖f z‖ ≤ m) {p : ℕ}
    {S : Set ℂ} (hS : S.Finite)
    (hp : ∀ c ∉ S, ∑ᶠ z, MeromorphicOn.divisor (fun z ↦ f z - c) (closedBall 0 R) z ≤ p)
    {z : ℂ} (hz : ‖z‖ ≤ R / 2) : ‖f z‖ ≤ 2 * m * (R / r) ^ (3 * p) := by
  have hR : 0 < R := hr.trans hrR
  have h2m : (2 * m : ℂ) ≠ 0 := by exact_mod_cast (show (2 * m : ℝ) ≠ 0 by positivity)
  have hnorm2m : ‖(2 * m : ℂ)‖ = 2 * m := by
    rw [norm_mul, RCLike.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hm.le]
  set g : ℂ → ℂ := fun z ↦ (2 * m : ℂ)⁻¹ * f z with hgdef
  have hg : AnalyticOnNhd ℂ g (closedBall 0 R) := analyticOnNhd_const.mul hf
  have hgnorm : ∀ z, ‖g z‖ = ‖f z‖ / (2 * m) := fun z ↦ by
    rw [hgdef, norm_mul, norm_inv, hnorm2m, inv_mul_eq_div]
  have hgm : ∀ z ∈ closedBall (0 : ℂ) r, ‖g z‖ ≤ 1 / 2 := fun z hz ↦ by
    rw [hgnorm, div_le_iff₀ (by positivity)]
    linarith [hfm z hz]
  have hgS : ∀ c ∉ (fun d ↦ (2 * m : ℂ)⁻¹ * d) '' S,
      ∑ᶠ z, MeromorphicOn.divisor (fun z ↦ g z - c) (closedBall 0 R) z ≤ p := by
    intro c hc
    have hc' : (2 * m : ℂ) * c ∉ S := fun h ↦ hc ⟨_, h, inv_mul_cancel_left₀ h2m c⟩
    refine le_of_eq_of_le (finsum_congr fun z ↦ ?_) (hp _ hc')
    have h1 : AnalyticOnNhd ℂ (fun z ↦ g z - c) (closedBall 0 R) := hg.sub analyticOnNhd_const
    have h2 : AnalyticOnNhd ℂ (fun z ↦ f z - 2 * m * c) (closedBall 0 R) :=
      hf.sub analyticOnNhd_const
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    swap
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz,
        Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz]
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply h1 hz,
      MeromorphicOn.AnalyticOnNhd.divisor_apply h2 hz]
    have h3 : (fun z ↦ g z - c) = (fun _ ↦ (2 * m : ℂ)⁻¹) * fun z ↦ f z - 2 * m * c := by
      funext x
      simp only [hgdef, Pi.mul_apply]
      rw [mul_sub, inv_mul_cancel_left₀ h2m]
    rw [h3, analyticOrderAt_mul analyticAt_const (h2 z hz),
      analyticAt_const.analyticOrderAt_eq_zero.2 (inv_ne_zero h2m), zero_add]
  have hmean := circleAverage_posLog_norm_le hr hrR hg hgm (hS.image _) hgS
  have hRr : 1 ≤ R / r := (one_le_div hr).2 hrR.le
  have hgz : ‖g z‖ ≤ (R / r) ^ (3 * p) := by
    rcases le_or_gt ‖g z‖ 1 with h | h
    · exact h.trans (one_le_pow₀ hRr)
    have h0 : 0 < ‖g z‖ := one_pos.trans h
    have h1 := log_norm_le_three_mul_circleAverage hR hg hz (norm_pos_iff.1 h0)
    refine (Real.log_le_log_iff h0 (by positivity)).1 ?_
    rw [Real.log_pow]
    push_cast
    linarith
  rw [hgnorm, div_le_iff₀ (by positivity)] at hgz
  linarith

/-- The order of a nonzero polynomial at a point is the multiplicity of the root. -/
private lemma analyticOrderAt_polynomial_eval {a : Polynomial ℂ} (ha : a ≠ 0) (z : ℂ) :
    analyticOrderAt (fun w ↦ a.eval w) z = (a.rootMultiplicity z : ℕ∞) := by
  have h : AnalyticAt ℂ (fun w ↦ a.eval w) z := by
    simpa using! (analyticOnNhd_id.aeval_polynomial (A := ℂ) a) z (mem_univ z)
  rw [h.analyticOrderAt_eq_natCast]
  refine ⟨fun w ↦ (a /ₘ (Polynomial.X - Polynomial.C z) ^ a.rootMultiplicity z).eval w, ?_,
    Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero z ha, .of_forall fun w ↦ ?_⟩
  · simpa using! (analyticOnNhd_id.aeval_polynomial (A := ℂ)
      (a /ₘ (Polynomial.X - Polynomial.C z) ^ a.rootMultiplicity z)) z (mem_univ z)
  · conv_lhs => rw [← a.pow_mul_divByMonic_rootMultiplicity_eq z]
    simp

/-- If `A(z, f(z)) = 0` on a closed disc, then it vanishes near every point of the disc. -/
private lemma eval_relation_eventuallyEq_zero {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) {A : Polynomial (Polynomial ℂ)}
    (hrel : ∀ z ∈ closedBall (0 : ℂ) R, (A.map (Polynomial.evalRingHom z)).eval (f z) = 0)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    (fun z ↦ (A.map (Polynomial.evalRingHom z)).eval (f z)) =ᶠ[𝓝 z] 0 := by
  set Φ : ℂ → ℂ := fun z ↦ (A.map (Polynomial.evalRingHom z)).eval (f z) with hΦ
  have hΦsum : ∀ z, Φ z = A.sum fun j b ↦ b.eval z * f z ^ j := by
    intro z
    simp only [hΦ, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.coe_evalRingHom]
  have hΦan : AnalyticAt ℂ Φ z := by
    rw [funext hΦsum]
    simp only [Polynomial.sum]
    refine Finset.analyticAt_fun_sum _ fun j _ ↦ AnalyticAt.mul ?_ ((hf z hz).pow _)
    simpa using! (analyticOnNhd_id.aeval_polynomial (A := ℂ) (A.coeff j)) z (mem_univ z)
  refine hΦan.frequently_zero_iff_eventually_zero.1 ?_
  have hcl : z ∈ closure ({z}ᶜ ∩ ball (0 : ℂ) R) := by
    have h1 : ball (0 : ℂ) R ⊆ closure ({z}ᶜ ∩ ball (0 : ℂ) R) :=
      (dense_compl_singleton z).open_subset_closure_inter isOpen_ball |>.trans
        (by rw [inter_comm])
    have h2 := closure_minimal h1 isClosed_closure
    rw [closure_ball _ hR.ne'] at h2
    exact h2 hz
  have hne : (𝓝[{z}ᶜ ∩ ball (0 : ℂ) R] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have h3 : ∃ᶠ w in 𝓝[{z}ᶜ ∩ ball (0 : ℂ) R] z, Φ w = 0 :=
    (eventually_mem_nhdsWithin.mono fun w (hw : w ∈ {z}ᶜ ∩ ball (0 : ℂ) R) ↦
      hrel w (ball_subset_closedBall hw.2)).frequently
  exact h3.filter_mono (nhdsWithin_mono _ inter_subset_left)

/-- If `A(w, f(w)) = 0` near `z` then the order of `f - c` at `z` is at most the multiplicity of
`z` as a root of `A(·, c)`. -/
private lemma analyticOrderAt_sub_const_le {f : ℂ → ℂ} {z c : ℂ} (hf : AnalyticAt ℂ f z)
    {A : Polynomial (Polynomial ℂ)} (ha : A.eval (Polynomial.C c) ≠ 0)
    (h0 : (fun z ↦ (A.map (Polynomial.evalRingHom z)).eval (f z)) =ᶠ[𝓝 z] 0) :
    analyticOrderAt (fun w ↦ f w - c) z ≤
      ((A.eval (Polynomial.C c)).rootMultiplicity z : ℕ∞) := by
  set a : Polynomial ℂ := A.eval (Polynomial.C c) with hadef
  -- `a(z) - A(z, f(z)) = (c - f(z)) h(z)`
  set h : ℂ → ℂ := fun z ↦ A.sum fun j b ↦
    b.eval z * ∑ i ∈ Finset.range j, c ^ i * f z ^ (j - 1 - i) with hh
  have haeval : ∀ z, a.eval z = A.sum fun j b ↦ b.eval z * c ^ j := by
    intro z
    rw [hadef, Polynomial.eval_eq_sum (p := A), Polynomial.sum, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C]
  have hfactor : ∀ z, a.eval z - (A.map (Polynomial.evalRingHom z)).eval (f z) =
      (c - f z) * h z := by
    intro z
    rw [haeval, Polynomial.eval_map, Polynomial.eval₂_eq_sum]
    simp only [hh, Polynomial.sum, Polynomial.coe_evalRingHom]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_sub, ← geom_sum₂_mul c (f z) j]
    ring
  have hhan : AnalyticAt ℂ h z := by
    simp only [hh, Polynomial.sum]
    refine Finset.analyticAt_fun_sum _ fun j _ ↦ AnalyticAt.mul ?_ ?_
    · simpa using! (analyticOnNhd_id.aeval_polynomial (A := ℂ) (A.coeff j)) z (mem_univ z)
    · exact Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.mul (hf.pow _)
  have h1 : AnalyticAt ℂ (fun w ↦ c - f w) z := analyticAt_const.sub hf
  have h2 : (fun w ↦ a.eval w) =ᶠ[𝓝 z] (fun w ↦ c - f w) * h := by
    filter_upwards [h0] with w hw
    have := hfactor w
    rw [hw, Pi.zero_apply, sub_zero] at this
    exact this
  have h3 := analyticOrderAt_congr h2
  rw [analyticOrderAt_mul h1 hhan, analyticOrderAt_polynomial_eval ha] at h3
  have h4 : analyticOrderAt (fun w ↦ f w - c) z = analyticOrderAt (fun w ↦ c - f w) z := by
    rw [← analyticOrderAt_neg]
    congr 1
    funext w
    exact neg_sub (f w) c
  rw [h4, h3]
  exact le_self_add

/-- A polynomial relation `A(z, f(z)) = 0`, of degree at most `p` in `z`, bounds the number of
times that `f` takes a value. -/
theorem exists_finite_forall_divisor_le {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) {A : Polynomial (Polynomial ℂ)} (hA : A ≠ 0) {p : ℕ}
    (hp : ∀ j, (A.coeff j).natDegree ≤ p)
    (hrel : ∀ z ∈ closedBall (0 : ℂ) R, (A.map (Polynomial.evalRingHom z)).eval (f z) = 0) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ c ∉ S,
      ∑ᶠ z, MeromorphicOn.divisor (fun z ↦ f z - c) (closedBall 0 R) z ≤ p := by
  refine ⟨{c | A.eval (Polynomial.C c) = 0},
    (Polynomial.finite_setOfPred_isRoot hA).preimage Polynomial.C_injective.injOn, fun c hc ↦ ?_⟩
  set a : Polynomial ℂ := A.eval (Polynomial.C c) with hadef
  have ha : a ≠ 0 := hc
  -- the degree of `a`
  have hadeg : a.natDegree ≤ p := by
    rw [hadef, Polynomial.eval_eq_sum, Polynomial.sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    rw [← map_pow]
    exact (Polynomial.natDegree_mul_C_le _ _).trans (hp j)
  -- compare the orders
  have hfc : AnalyticOnNhd ℂ (fun z ↦ f z - c) (closedBall 0 R) := hf.sub analyticOnNhd_const
  have hle : ∀ z, MeromorphicOn.divisor (fun z ↦ f z - c) (closedBall 0 R) z
      ≤ (a.roots.count z : ℤ) := by
    intro z
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    swap
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz]
      positivity
    obtain ⟨n, hn, hnle⟩ := ENat.le_natCast_iff.1 (analyticOrderAt_sub_const_le (hf z hz) ha
      (eval_relation_eventuallyEq_zero hR hf hrel hz))
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hfc hz, hn, Polynomial.count_roots]
    exact Int.ofNat_le.2 hnle
  set D := MeromorphicOn.divisor (fun z ↦ f z - c) (closedBall 0 R)
  have hsupp : Function.support D ⊆ a.roots.toFinset := by
    intro z hz
    have h0 : 0 ≤ D z := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfc z
    have h1 : 0 < D z := lt_of_le_of_ne h0 (Ne.symm hz)
    have h2 := h1.trans_le (hle z)
    rw [Finset.mem_coe, Multiset.mem_toFinset, ← Multiset.count_pos]
    exact_mod_cast h2
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  calc ∑ z ∈ a.roots.toFinset, D z ≤ ∑ z ∈ a.roots.toFinset, (a.roots.count z : ℤ) :=
        Finset.sum_le_sum fun z _ ↦ hle z
    _ = (a.roots.card : ℤ) := by exact_mod_cast a.roots.toFinset_sum_count_eq
    _ ≤ p := by exact_mod_cast a.card_roots'.trans hadeg

private lemma prod_range_erase_abs_sub (N j : ℕ) (hj : j ≤ N) :
    ∏ i ∈ (Finset.range (N + 1)).erase j, |(j : ℝ) - i| = j.factorial * (N - j).factorial := by
  have hsplit : (Finset.range (N + 1)).erase j = Finset.range j ∪ Finset.Ico (j + 1) (N + 1) := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range j) (Finset.Ico (j + 1) (N + 1)) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Ico] at hi'
    omega
  rw [hsplit, Finset.prod_union hdisj]
  congr 1
  · rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod,
      ← Finset.prod_range_reflect (fun i ↦ ((i + 1 : ℕ) : ℝ)) j]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have h : j - 1 - i + 1 = j - i := by omega
    rw [h, Nat.cast_sub hi.le, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hi.le))]
  · rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod, Finset.prod_Ico_eq_prod_range,
      Nat.add_sub_add_right]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h : (j : ℝ) - ((j + 1 + i : ℕ) : ℝ) = -((i + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [h, abs_neg, Nat.abs_cast]

/-- In the middle third of the `j`-th of the `N + 1` equal subintervals of `[-1, 1]` there is a
point where `‖Q‖` is at most `3 / h` times its integral, `h = 2 / (N + 1)`. -/
private lemma exists_node {N j : ℕ} (hj : j ≤ N) (Q : Polynomial ℂ) {h : ℝ} (hh0 : 0 < h)
    (hhN : h * (N + 1) = 2) :
    ∃ t ∈ Icc (-1 + j * h + h / 3) (-1 + j * h + 2 * h / 3),
      ‖Q.eval (t : ℂ)‖ ≤ 3 * (∫ t in (-1 : ℝ)..1, ‖Q.eval (t : ℂ)‖) / h := by
  set X : ℝ := ∫ t in (-1 : ℝ)..1, ‖Q.eval (t : ℂ)‖
  have hcont : Continuous fun t : ℝ ↦ ‖Q.eval (t : ℂ)‖ :=
    (Q.continuous.comp Complex.continuous_ofReal).norm
  set a : ℝ := -1 + j * h + h / 3 with ha
  set b : ℝ := -1 + j * h + 2 * h / 3 with hb
  have hab : a ≤ b := by rw [ha, hb]; linarith
  have hba : b - a = h / 3 := by rw [ha, hb]; ring
  obtain ⟨t, ht, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hcont.continuousOn
  refine ⟨t, ht, ?_⟩
  have h1 : ‖Q.eval (t : ℂ)‖ * (h / 3) ≤ ∫ s in a..b, ‖Q.eval (s : ℂ)‖ := by
    have h2 := intervalIntegral.integral_mono_on hab
      (intervalIntegrable_const (μ := volume) (c := ‖Q.eval (t : ℂ)‖))
      (hcont.intervalIntegrable a b) fun s hs ↦ isMinOn_iff.1 hmin s hs
    rwa [intervalIntegral.integral_const, smul_eq_mul, hba, mul_comm] at h2
  have h3 : ∫ s in a..b, ‖Q.eval (s : ℂ)‖ ≤ X := by
    have hjN : (j : ℝ) * h ≤ N * h := by gcongr
    have hj0 : (0 : ℝ) ≤ j * h := by positivity
    refine intervalIntegral.integral_mono_interval (by rw [ha]; linarith) hab
      (by rw [hb]; linarith) (.of_forall fun s ↦ norm_nonneg _) (hcont.intervalIntegrable _ _)
  rw [le_div_iff₀ hh0]
  linarith

/-- The Lagrange basis polynomials of separated nodes in `[-1, 1]` are bounded in the unit disc
by `3 ^ N e ^ (N + 1)`. -/
private lemma norm_eval_lagrange_basis_le {N j : ℕ} (hj : j ∈ Finset.range (N + 1)) {h : ℝ}
    (hh : h = 2 / (N + 1)) {t : ℕ → ℝ} (htmem : ∀ i ≤ N, |t i| ≤ 1)
    (hsep : ∀ i ≤ N, ∀ j ≤ N, i ≠ j → 2 * h / 3 * |(j : ℝ) - i| ≤ |t j - t i|) {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    ‖(Lagrange.basis (Finset.range (N + 1)) (fun i ↦ (t i : ℂ)) j).eval z‖
      ≤ 3 ^ N * Real.exp (N + 1) := by
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  have hh0 : 0 < h := hh ▸ by positivity
  set s : Finset ℕ := Finset.range (N + 1) with hs
  have hsN : ∀ i ∈ s, i ≤ N := fun i hi ↦ Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hjN := hsN j hj
  have hcard : (s.erase j).card = N := by
    rw [Finset.card_erase_of_mem hj, hs, Finset.card_range, Nat.add_sub_cancel]
  rw [Lagrange.basis, Polynomial.eval_prod, norm_prod]
  have hfac : ∀ i ∈ s.erase j,
      ‖(Lagrange.basisDivisor (t j : ℂ) (t i : ℂ)).eval z‖ ≤ 3 / h * |(j : ℝ) - i|⁻¹ := by
    intro i hi
    obtain ⟨hij, his⟩ := Finset.mem_erase.1 hi
    have hiN := hsN i his
    have hpos : 0 < |(j : ℝ) - i| := abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast Ne.symm hij))
    have h1 := hsep i hiN j hjN hij
    have h2 : ‖z - (t i : ℂ)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith [htmem i hiN]
    rw [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, norm_mul, norm_inv, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    calc |t j - t i|⁻¹ * ‖z - (t i : ℂ)‖ ≤ (2 * h / 3 * |(j : ℝ) - i|)⁻¹ * 2 := by
          gcongr
      _ = 3 / h * |(j : ℝ) - i|⁻¹ := by
          rw [mul_inv]
          field_simp
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfac).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, Finset.prod_inv_distrib, hs,
    prod_range_erase_abs_sub N j hjN]
  have hchoose : ((j.factorial : ℝ) * (N - j).factorial)⁻¹ ≤ 2 ^ N / N.factorial := by
    have h1 : (N.choose j : ℝ) * j.factorial * (N - j).factorial = N.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjN
    have h2 : (N.choose j : ℝ) ≤ 2 ^ N := by exact_mod_cast Nat.choose_le_two_pow N j
    have h3 : ((j.factorial : ℝ) * (N - j).factorial)⁻¹ = N.choose j / N.factorial := by
      rw [← h1]
      have : (N.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hjN).ne'
      field_simp
    rw [h3]
    gcongr
  have h3h : 3 / h * 2 = 3 * (N + 1 : ℝ) := by
    rw [hh]
    field_simp
  calc (3 / h) ^ N * ((j.factorial : ℝ) * (N - j).factorial)⁻¹
      ≤ (3 / h) ^ N * (2 ^ N / N.factorial) := by gcongr
    _ = 3 ^ N * ((N + 1 : ℝ) ^ N / N.factorial) := by
        rw [← mul_div_assoc, ← mul_pow, h3h, mul_pow, mul_div_assoc]
    _ ≤ 3 ^ N * Real.exp (N + 1) := by
        gcongr
        exact Real.pow_div_factorial_le_exp _ hN1.le N

/-- The case `r = 1` of `exists_norm_eval_le_mul_integral`. -/
private lemma norm_eval_le_mul_integral_one {N : ℕ} (hN : 1 ≤ N) {Q : Polynomial ℂ}
    (hQ : Q.natDegree ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Q.eval z‖ ≤ (18 * Real.exp 1 ^ 2) ^ N * ∫ t in (-1 : ℝ)..1, ‖Q.eval (t : ℂ)‖ := by
  set X : ℝ := ∫ t in (-1 : ℝ)..1, ‖Q.eval (t : ℂ)‖
  have hX0 : 0 ≤ X :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ norm_nonneg _
  set h : ℝ := 2 / (N + 1) with hhdef
  have hh0 : 0 < h := by positivity
  have hhN : h * (N + 1) = 2 := by
    rw [hhdef]
    field_simp
  -- the nodes
  choose! t ht htX using fun j (hj : j ≤ N) ↦ exists_node hj Q hh0 hhN
  have htmem : ∀ j ≤ N, |t j| ≤ 1 := by
    intro j hj
    have hjN : (j : ℝ) * h ≤ N * h := by gcongr
    have hj0 : (0 : ℝ) ≤ j * h := by positivity
    obtain ⟨h1, h2⟩ := ht j hj
    rw [abs_le]
    constructor <;> linarith
  have hsep : ∀ i ≤ N, ∀ j ≤ N, i ≠ j → 2 * h / 3 * |(j : ℝ) - i| ≤ |t j - t i| := by
    intro i hi j hj hij
    wlog hlt : i < j generalizing i j with H
    · have := H j hj i hi hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
      rwa [abs_sub_comm (j : ℝ), abs_sub_comm (t j)]
    have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
    rw [abs_of_nonneg (show (0 : ℝ) ≤ j - i by linarith)]
    refine le_trans ?_ (le_abs_self _)
    have h2 := (ht i hi).2
    have h3 := (ht j hj).1
    have h4 : h * 1 ≤ h * ((j : ℝ) - i) := mul_le_mul_of_nonneg_left (by linarith) hh0.le
    linarith
  -- Lagrange interpolation
  set s : Finset ℕ := Finset.range (N + 1) with hs
  have hsN : ∀ i ∈ s, i ≤ N := fun i hi ↦ Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hinj : Set.InjOn (fun i ↦ (t i : ℂ)) s := by
    intro i hi j hj hij
    by_contra hne
    have h1 := hsep i (hsN i hi) j (hsN j hj) hne
    rw [Complex.ofReal_inj.1 hij, sub_self, abs_zero] at h1
    have h2 : 0 < |(j : ℝ) - i| := abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast Ne.symm hne))
    exact absurd h1 (not_le.2 (by positivity))
  have hdeg : Q.degree < s.card := by
    rw [hs, Finset.card_range]
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    exact_mod_cast Nat.lt_succ_of_le hQ
  have hQeq := Lagrange.eq_interpolate (v := fun i ↦ (t i : ℂ)) hinj hdeg
  have hbasis : ∀ j ∈ s, ‖(Lagrange.basis s (fun i ↦ (t i : ℂ)) j).eval z‖
      ≤ 3 ^ N * Real.exp (N + 1) := fun j hj ↦
    norm_eval_lagrange_basis_le hj hhdef htmem hsep hz
  have hsum : ‖Q.eval z‖ ≤ (N + 1 : ℝ) * (3 * X / h * (3 ^ N * Real.exp (N + 1))) := by
    conv_lhs => rw [hQeq]
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul s _ (3 * X / h * (3 ^ N * Real.exp (N + 1)))
      fun j hj ↦ ?_).trans_eq ?_
    · rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul]
      exact mul_le_mul (htX j (hsN j hj)) (hbasis j hj) (norm_nonneg _) (by positivity)
    · rw [hs, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
  -- the constants
  have hN4 : (N + 1 : ℝ) ^ 2 ≤ 4 ^ N := by
    have h1 : N + 1 ≤ 2 ^ N := Nat.lt_two_pow_self
    have h2 : (N + 1 : ℝ) ≤ 2 ^ N := by exact_mod_cast h1
    calc (N + 1 : ℝ) ^ 2 ≤ (2 ^ N) ^ 2 := by gcongr
      _ = 4 ^ N := by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hexp : Real.exp (N + 1) = Real.exp 1 ^ N * Real.exp 1 := by
    rw [Real.exp_add, ← Real.exp_natCast_mul, mul_one]
  have hc : 3 / 2 * Real.exp 1 ≤ (3 / 2 * Real.exp 1) ^ N :=
    le_self_pow₀ (by linarith) (by omega)
  have hXh : 3 * X / h = 3 / 2 * (N + 1) * X := by
    rw [hhdef]
    field_simp
  refine hsum.trans ?_
  rw [hXh, hexp]
  calc (N + 1 : ℝ) * (3 / 2 * (N + 1) * X * (3 ^ N * (Real.exp 1 ^ N * Real.exp 1)))
      = (N + 1 : ℝ) ^ 2 * (3 ^ N * Real.exp 1 ^ N) * (3 / 2 * Real.exp 1) * X := by ring
    _ ≤ 4 ^ N * (3 ^ N * Real.exp 1 ^ N) * (3 / 2 * Real.exp 1) ^ N * X := by gcongr
    _ = (18 * Real.exp 1 ^ 2) ^ N * X := by
        rw [← mul_pow, ← mul_pow, ← mul_pow]
        ring_nf

/-- A polynomial of degree at most `N` on a complex disc, in terms of its integral on an interval.
-/
theorem exists_norm_eval_le_mul_integral :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ Q : Polynomial ℂ, Q.natDegree ≤ N → ∀ r > (0 : ℝ),
      ∀ z ∈ closedBall (0 : ℂ) r,
        ‖Q.eval z‖ ≤ C ^ N * (r⁻¹ * ∫ t in -r..r, ‖Q.eval (t : ℂ)‖) := by
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  refine ⟨18 * Real.exp 1 ^ 2, ?_, fun N hN Q hQ r hr z hz ↦ ?_⟩
  · nlinarith [one_le_pow₀ (n := 2) he]
  have hdeg : (Q.comp (Polynomial.C (r : ℂ) * Polynomial.X)).natDegree ≤ N := by
    refine Polynomial.natDegree_comp_le.trans ?_
    exact (Nat.mul_le_mul hQ (Polynomial.natDegree_C_mul_X_pow_le (r : ℂ) 1
      |> (by rw [pow_one] at *; exact ·))).trans (mul_one N).le
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hzr : ‖z / r‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_le_one hr]
    exact mem_closedBall_zero_iff.1 hz
  have h := norm_eval_le_mul_integral_one hN hdeg hzr
  simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_div_cancel₀ z hr', ← Complex.ofReal_mul] at h
  rw [intervalIntegral.integral_comp_mul_left (fun t : ℝ ↦ ‖Q.eval (t : ℂ)‖) hr.ne',
    smul_eq_mul, mul_neg, mul_one] at h
  exact h

/-- A holomorphic function with `‖f‖ ≤ M` in the unit disc is close to its Taylor polynomial of
degree `N` in the smaller discs. -/
theorem exists_polynomial_norm_sub_le {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    {M : ℝ} (hM : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ M) (N : ℕ) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ N ∧ ∀ r : ℝ, r < 1 → ∀ z : ℂ, ‖z‖ ≤ r →
      ‖f z - Q.eval z‖ ≤ M * r ^ (N + 1) * (1 - r)⁻¹ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self zero_le_one))
  set c : ℕ → ℂ := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 with hc
  set Q : Polynomial ℂ := ∑ n ∈ Finset.range (N + 1), Polynomial.C (c n) * Polynomial.X ^ n with hQ
  refine ⟨Q, ?_, fun r hr1 z hz ↦ ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn ↦ ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hz
  have hdiff : DifferentiableOn ℂ f (closedBall 0 1) := hf.differentiableOn
  have hcoeff : ∀ n, ‖c n‖ ≤ M := by
    intro n
    have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := 1)
      (C := M) n one_pos (hdiff.diffContOnCl_ball subset_rfl)
      fun x hx ↦ hM x (sphere_subset_closedBall hx)
    rw [one_pow, div_one] at h1
    have h2 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    rw [hc, norm_mul, norm_inv, RCLike.norm_natCast, inv_mul_le_iff₀ h2]
    exact h1
  have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hz.trans_lt hr1)
  have h1 := Complex.hasSum_taylorSeries_on_ball (c := 0) (r := 1) (f := f)
    (hdiff.mono ball_subset_closedBall) hzb
  have h2 : HasSum (fun n ↦ c n * z ^ n) (f z) := by
    refine h1.congr_fun fun n ↦ ?_
    rw [hc, sub_zero, smul_eq_mul, smul_eq_mul]
    ring
  have h3 := (hasSum_nat_add_iff' (N + 1)).2 h2
  have h4 : Q.eval z = ∑ n ∈ Finset.range (N + 1), c n * z ^ n := by
    rw [hQ, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [Polynomial.eval_C_mul, Polynomial.eval_X_pow]
  rw [← h4] at h3
  have h5 : HasSum (fun n : ℕ ↦ M * r ^ (N + 1) * r ^ n) (M * r ^ (N + 1) * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left _
  rw [← h3.tsum_eq]
  refine tsum_of_norm_bounded h5 fun n ↦ ?_
  rw [norm_mul, norm_pow, mul_assoc, ← pow_add, add_comm (N + 1)]
  exact mul_le_mul (hcoeff _) (pow_le_pow_left₀ (norm_nonneg _) hz _)
    (pow_nonneg (norm_nonneg _) _) hM0

/-- The maximum of `‖f‖` on a small disc is controlled by the integral of `‖f‖` on the diameter,
if `f` is close to a polynomial of degree `N`. -/
private lemma norm_le_of_polynomial_approx {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    {r η C₀ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {N : ℕ} {T : Polynomial ℂ} (hC₀ : 0 ≤ C₀)
    (hpoly : ∀ z ∈ closedBall (0 : ℂ) r,
      ‖T.eval z‖ ≤ C₀ ^ N * (r⁻¹ * ∫ t in -r..r, ‖T.eval (t : ℂ)‖))
    (htail : ∀ x : ℂ, ‖x‖ ≤ r → ‖f x - T.eval x‖ ≤ η) {w : ℂ} (hw : ‖w‖ ≤ r) :
    ‖f w‖ ≤ C₀ ^ N * (r⁻¹ * ((∫ t in -r..r, ‖f t‖) + 2 * r * η)) + η := by
  set X : ℝ := ∫ t in -r..r, ‖f t‖
  have hrr : -r ≤ r := by linarith
  have hfcont : ContinuousOn (fun t : ℝ ↦ ‖f t‖) (Icc (-r) r) := by
    refine (hf.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht ↦ ?_).norm
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hfint : IntervalIntegrable (fun t : ℝ ↦ ‖f t‖) volume (-r) r :=
    hfcont.intervalIntegrable_of_Icc hrr
  have hTX : (∫ t in -r..r, ‖T.eval (t : ℂ)‖) ≤ X + 2 * r * η := by
    have h1 := intervalIntegral.integral_mono_on (g := fun t : ℝ ↦ ‖f t‖ + η) hrr
      ((T.continuous.comp Complex.continuous_ofReal).norm.intervalIntegrable (μ := volume) (-r) r)
      (hfint.add intervalIntegrable_const) fun t ht ↦ by
        have htr : ‖(t : ℂ)‖ ≤ r := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
          exact ht
        have h2 := htail t htr
        rw [norm_sub_rev] at h2
        exact (norm_le_norm_add_norm_sub' _ (f t)).trans (add_le_add le_rfl h2)
    rw [intervalIntegral.integral_add hfint intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, ← two_mul] at h1
    exact h1
  have h2 : ‖T.eval w‖ ≤ C₀ ^ N * (r⁻¹ * (X + 2 * r * η)) :=
    (hpoly w (mem_closedBall_zero_iff.2 hw)).trans (by gcongr)
  exact (norm_le_norm_add_norm_sub' (f w) (T.eval w)).trans (add_le_add h2 (htail w hw))

/-- There is a radius `r` such that a function that satisfies a doubling inequality between the
discs of radius `r` and `1`, with constant `D ^ k`, is bounded in the disc of radius `r` by its
integral on the interval `(-r, r)`. -/
theorem exists_radius_norm_le_mul_integral :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ D : ℝ, 1 ≤ D → ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∀ f : ℂ → ℂ,
      AnalyticOnNhd ℂ f (closedBall 0 1) →
      (∀ B : ℝ, (∀ z ∈ closedBall (0 : ℂ) r, ‖f z‖ ≤ B) →
        ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ D ^ k * B) →
      ∀ z ∈ closedBall (0 : ℂ) r, ‖f z‖ ≤ C ^ k * ∫ t in -r..r, ‖f t‖ := by
  obtain ⟨C₀, hC₀, hpoly⟩ := exists_norm_eval_le_mul_integral
  have hC₀0 : 0 < C₀ := one_pos.trans_le hC₀
  set r : ℝ := (16 * C₀)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hr16 : r ≤ 1 / 16 := by
    rw [hr, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have hC₀r : C₀ * r = 16⁻¹ := by
    rw [hr, mul_inv, mul_left_comm, mul_inv_cancel₀ hC₀0.ne', mul_one]
  refine ⟨r, hr0, by linarith, fun D hD ↦ ?_⟩
  obtain ⟨A, hA⟩ := pow_unbounded_of_one_lt (12 * D) (show (1 : ℝ) < 16 by norm_num)
  have hA0 : A ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hA
    linarith
  have hr1 : 1 ≤ r⁻¹ := (one_le_inv₀ hr0).2 (by linarith)
  refine ⟨2 * C₀ ^ A * r⁻¹,
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le one_le_two
      (one_le_pow₀ hC₀)) hr1, fun k hk f hf hdoub z hz ↦ ?_⟩
  set N : ℕ := A * k with hN
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (mul_ne_zero hA0 (by omega))
  have hsub : closedBall (0 : ℂ) r ⊆ closedBall 0 1 := closedBall_subset_closedBall (by linarith)
  -- the supremum on the small disc
  obtain ⟨w, hw, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
    ⟨0, mem_closedBall_self hr0.le⟩ (hf.continuousOn.mono hsub).norm
  set B : ℝ := ‖f w‖
  have hB0 : 0 ≤ B := norm_nonneg _
  have hfB : ∀ x ∈ closedBall (0 : ℂ) r, ‖f x‖ ≤ B := isMaxOn_iff.1 hmax
  have hbig := hdoub B hfB
  set M : ℝ := D ^ k * B with hM
  have hM0 : 0 ≤ M := mul_nonneg (pow_nonneg (zero_le_one.trans hD) _) hB0
  -- the Taylor polynomial
  obtain ⟨T, hTdeg, hT⟩ := exists_polynomial_norm_sub_le hf hbig N
  set η : ℝ := M * r ^ N with hη
  have htail : ∀ x : ℂ, ‖x‖ ≤ r → ‖f x - T.eval x‖ ≤ η := by
    intro x hx
    refine (hT r (by linarith) x hx).trans ?_
    have h7 : r * (1 - r)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by linarith)]
      linarith
    calc M * r ^ (N + 1) * (1 - r)⁻¹ = η * (r * (1 - r)⁻¹) := by rw [hη, pow_succ]; ring
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left h7 (mul_nonneg hM0 (pow_nonneg hr0.le _))
      _ = η := mul_one η
  set X : ℝ := ∫ t in -r..r, ‖f t‖
  have hX0 : 0 ≤ X := intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ norm_nonneg _
  have hBle : B ≤ C₀ ^ N * (r⁻¹ * (X + 2 * r * η)) + η :=
    norm_le_of_polynomial_approx hf hr0 (by linarith) hC₀0.le (hpoly N hN1 T hTdeg r hr0) htail
      (mem_closedBall_zero_iff.1 hw)
  -- absorption
  have hCN : 1 ≤ C₀ ^ N := one_le_pow₀ hC₀
  have habs : C₀ ^ N * η ≤ B / 12 := by
    have h1 : C₀ ^ N * η = D ^ k * (16 ^ N)⁻¹ * B := by
      have h2 : C₀ ^ N * r ^ N = (16 ^ N)⁻¹ := by rw [← mul_pow, hC₀r, inv_pow]
      rw [hη, hM, ← h2]
      ring
    have h3 : 12 * D ^ k ≤ 16 ^ N := by
      rw [hN, pow_mul]
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hA.le k)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega))
        (pow_nonneg (zero_le_one.trans hD) _)
    have h4 : D ^ k * (16 ^ N)⁻¹ ≤ 12⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
        le_div_iff₀ (by norm_num), mul_comm]
      exact h3
    rw [h1, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right h4 hB0
  have hfinal : B ≤ 2 * C₀ ^ N * r⁻¹ * X := by
    have h1 : C₀ ^ N * (r⁻¹ * (X + 2 * r * η)) = C₀ ^ N * r⁻¹ * X + 2 * (C₀ ^ N * η) := by
      field_simp
    have h2 : η ≤ C₀ ^ N * η :=
      le_mul_of_one_le_left (mul_nonneg hM0 (pow_nonneg hr0.le _)) hCN
    have h3 : 0 ≤ C₀ ^ N * r⁻¹ * X := by positivity
    rw [h1] at hBle
    linarith
  refine (hfB z hz).trans (hfinal.trans (mul_le_mul_of_nonneg_right ?_ hX0))
  rw [mul_pow, mul_pow, ← pow_mul, ← hN]
  have hk0 : k ≠ 0 := by omega
  gcongr
  · exact le_self_pow₀ one_le_two hk0
  · exact le_self_pow₀ hr1 hk0

end RealSampling
