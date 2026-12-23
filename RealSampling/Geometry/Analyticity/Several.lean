/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Analytic.Complexification.Basic
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import RealSampling.Geometry.Analyticity.Laurent
public import RealSampling.Geometry.Analyticity.Tools

/-!
# Analyticity of smooth functions with a polynomial relation: several variables

A smooth function `f (x', t)` with `F (x', t, f (x', t)) = 0`, where `F` satisfies a Bezout
identity `A F + B ∂_y F = D (x', t)` with `D (0, ·) ≠ 0`, is analytic at `0`.
See `blueprint/M07_Geometry.md`.
-/

open Set Filter Topology Metric Polynomial Complex
open scoped ContDiff Polynomial Real

@[expose] public section

namespace RealSampling

variable {m : ℕ}

/-- On the zeros of `F`, the derivative `∂_y F` does not vanish where `D` does not. -/
theorem aeval_pderiv_ne_zero {F A B D : MvPolynomial (Fin m ⊕ Fin 2) ℝ}
    (hbez : A * F + B * MvPolynomial.pderiv (Sum.inr 1) F = D)
    (hDy : ∀ (x' : Fin m → ℂ) (t y : ℂ),
      MvPolynomial.aeval (polyPoint x' t y) D = MvPolynomial.aeval (polyPoint x' t 0) D)
    {x' : Fin m → ℂ} {t y : ℂ} (hF : MvPolynomial.aeval (polyPoint x' t y) F = 0)
    (hD : MvPolynomial.aeval (polyPoint x' t 0) D ≠ 0) :
    MvPolynomial.aeval (polyPoint x' t y) (MvPolynomial.pderiv (Sum.inr 1) F) ≠ 0 := by
  intro hG
  apply hD
  rw [← hDy x' t y, ← hbez, map_add, map_mul, map_mul, hF, hG, mul_zero, mul_zero, add_zero]

/-- A polynomial evaluated at a real point `(0, t, y)`, over `ℂ`. -/
theorem aeval_polyPoint_zero_ofReal (q : MvPolynomial (Fin m ⊕ Fin 2) ℝ) (t y : ℝ) :
    MvPolynomial.aeval (polyPoint (0 : Fin m → ℂ) t y) q =
      (MvPolynomial.aeval (polyPoint (0 : Fin m → ℝ) t y) q : ℂ) := by
  have h := aeval_polyPoint_algebraMap (𝕜 := ℂ) q 0 t y
  simp only [Pi.zero_apply, map_zero, Complex.coe_algebraMap] at h
  exact h

private lemma norm_ofReal_pi (x : Fin m → ℝ) : ‖fun i ↦ (x i : ℂ)‖ = ‖x‖ := by
  simp only [Pi.norm_def, Complex.nnNorm_real]

/-- `D (0, ζ)` does not vanish on a punctured disc around `0`. -/
private lemma exists_radius_aeval_ne_zero {D : MvPolynomial (Fin m ⊕ Fin 2) ℝ}
    (hD0 : ∃ t₀ : ℝ, MvPolynomial.aeval (polyPoint (0 : Fin m → ℝ) t₀ 0) D ≠ 0) :
    ∃ d > (0 : ℝ), ∀ ζ : ℂ, ‖ζ‖ < d → ζ ≠ 0 →
      MvPolynomial.aeval (polyPoint (0 : Fin m → ℂ) ζ 0) D ≠ 0 := by
  set p : ℝ[X] := sliceT 0 D with hp
  have hpD : ∀ ζ : ℂ, MvPolynomial.aeval (polyPoint (0 : Fin m → ℂ) ζ 0) D =
      Polynomial.aeval ζ p := by
    intro ζ
    have h := aeval_sliceT (0 : Fin m → ℝ) D ζ
    simp only [Pi.zero_apply, map_zero] at h
    rw [hp, h]
    rfl
  have hp0 : p.map (algebraMap ℝ ℂ) ≠ 0 := by
    rw [Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective]
    intro h
    obtain ⟨t₀, ht₀⟩ := hD0
    have h' := aeval_sliceT (𝕜 := ℝ) (0 : Fin m → ℝ) D t₀
    rw [← hp, h, map_zero] at h'
    exact ht₀ (by simpa [Pi.zero_def] using h'.symm)
  have hpne : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), Polynomial.aeval ζ p ≠ 0 := by
    have han : AnalyticAt ℂ (fun ζ ↦ (p.map (algebraMap ℝ ℂ)).eval ζ) 0 :=
      (Polynomial.differentiable _).analyticAt 0
    refine (han.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h ↦ ?_).mono
      fun ζ hζ ↦ by rwa [aeval_def, ← eval_map]
    exact hp0 (eq_zero_of_infinite_isRoot _ (infinite_of_mem_nhds 0 h))
  obtain ⟨d, hd, hdp⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hpne)
  refine ⟨d, hd, fun ζ hζ hζ0 ↦ ?_⟩
  rw [hpD]
  exact hdp (by rwa [dist_zero_right]) hζ0

/-- The identity `F (0, ζ, h₀ ζ) = 0`, known for real `ζ`, holds on the whole disc. -/
private lemma aeval_eq_zero_on_disc {F : MvPolynomial (Fin m ⊕ Fin 2) ℝ} {f : (Fin m → ℝ) × ℝ → ℝ}
    {h₀ : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (han : ∀ ζ : ℂ, ‖ζ‖ < R → AnalyticAt ℂ h₀ ζ)
    (hf : ∀ t : ℝ, |t| < R → h₀ t = (f (0, t) : ℂ))
    (hrel : ∀ t : ℝ, |t| < R → MvPolynomial.aeval (polyPoint (0 : Fin m → ℝ) t (f (0, t))) F = 0)
    {ζ : ℂ} (hζ : ‖ζ‖ < R) : MvPolynomial.aeval (polyPoint (0 : Fin m → ℂ) ζ (h₀ ζ)) F = 0 := by
  have hFan : AnalyticOnNhd ℂ (fun ζ ↦ MvPolynomial.aeval (polyPoint (0 : Fin m → ℂ) ζ (h₀ ζ)) F)
      (ball 0 R) := fun ζ hζ ↦ analyticAt_aeval_zero F (han ζ (mem_ball_zero_iff.1 hζ))
  have hreal : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ),
      MvPolynomial.aeval (polyPoint (0 : Fin m → ℂ) ζ (h₀ ζ)) F = 0 := by
    refine tendsto_ofReal_nhdsNE_zero.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hR)] with t ht
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
    rw [hf t ht, aeval_polyPoint_zero_ofReal, hrel t ht, ofReal_zero]
  exact hFan.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball 0 _).isPreconnected
    (mem_ball_self hR) hreal (mem_ball_zero_iff.2 hζ)

/-- The slice `t ↦ f (0, t)` extends holomorphically to a disc, on which it is a root of `F`,
and `D (0, ·)` does not vanish on the punctured disc. -/
theorem exists_slice_extension {F A B D : MvPolynomial (Fin m ⊕ Fin 2) ℝ}
    (hbez : A * F + B * MvPolynomial.pderiv (Sum.inr 1) F = D)
    (hDyR : ∀ (x' : Fin m → ℝ) (t y : ℝ),
      MvPolynomial.aeval (polyPoint x' t y) D = MvPolynomial.aeval (polyPoint x' t 0) D)
    (hD0 : ∃ t₀ : ℝ, MvPolynomial.aeval (polyPoint (0 : Fin m → ℝ) t₀ 0) D ≠ 0)
    {f : (Fin m → ℝ) × ℝ → ℝ} {W : Set ((Fin m → ℝ) × ℝ)} (hW : IsOpen W) (h0W : 0 ∈ W)
    (hf : ContDiffOn ℝ ∞ f W)
    (hrel : ∀ p ∈ W, MvPolynomial.aeval (polyPoint p.1 p.2 (f p)) F = 0) :
    ∃ r > (0 : ℝ), ∃ h₀ : ℂ → ℂ, (∀ ζ : ℂ, ‖ζ‖ < 4 * r → AnalyticAt ℂ h₀ ζ) ∧
      (∀ t : ℝ, |t| < 4 * r → ((0 : Fin m → ℝ), t) ∈ W ∧ h₀ t = (f (0, t) : ℂ)) ∧
      (∀ ζ : ℂ, ‖ζ‖ < 4 * r → MvPolynomial.aeval (polyPoint (0 : Fin m → ℂ) ζ (h₀ ζ)) F = 0) ∧
      ∀ ζ : ℂ, ‖ζ‖ ≤ 3 * r → ζ ≠ 0 →
        MvPolynomial.aeval (polyPoint (0 : Fin m → ℂ) ζ 0) D ≠ 0 := by
  -- the slice `x' = 0` and its holomorphic extension `h₀`
  have hslice : AnalyticAt ℝ (fun t ↦ f (0, t)) 0 :=
    analyticAt_slice hbez hDyR hW hf hrel 0 hD0 h0W
  obtain ⟨r₁, hr₁, Fc, hFc, hFcf, -⟩ := AnalyticAt.exists_complexification
    (f := fun z : Unit → ℝ ↦ f (0, z ())) (a := fun _ ↦ 0)
    (hslice.comp_of_eq ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℝ) ()).analyticAt
      _) rfl)
  set h₀ : ℂ → ℂ := fun ζ ↦ Fc fun _ ↦ ζ
  have hh₀an : ∀ ζ : ℂ, ‖ζ‖ < r₁ → AnalyticAt ℂ h₀ ζ := by
    intro ζ hζ
    refine (hFc (fun _ ↦ ζ) ?_).comp (f := fun ζ : ℂ ↦ fun _ : Unit ↦ ζ)
      (AnalyticAt.pi fun _ ↦ analyticAt_id)
    rw [mem_ball, dist_pi_lt_iff hr₁]
    simpa using fun _ : Unit ↦ hζ
  have hh₀f : ∀ t : ℝ, |t| < r₁ → h₀ t = (f (0, t) : ℂ) := by
    intro t ht
    refine hFcf (fun _ ↦ t) ?_
    rw [mem_ball, dist_pi_lt_iff hr₁]
    simpa using fun _ : Unit ↦ ht
  -- the radius `r`
  obtain ⟨e, he, heW⟩ := Metric.isOpen_iff.1 hW 0 h0W
  obtain ⟨d, hd, hdD⟩ := exists_radius_aeval_ne_zero hD0
  obtain ⟨r, hr, hrr₁, hre, hrd⟩ : ∃ r > (0 : ℝ), 4 * r ≤ r₁ ∧ 4 * r ≤ e ∧ 4 * r ≤ d := by
    refine ⟨min r₁ (min e d) / 4, div_pos (lt_min hr₁ (lt_min he hd)) four_pos, ?_, ?_, ?_⟩
    · linarith [min_le_left r₁ (min e d)]
    · linarith [min_le_right r₁ (min e d), min_le_left e d]
    · linarith [min_le_right r₁ (min e d), min_le_right e d]
  have hWt : ∀ t : ℝ, |t| < 4 * r → ((0 : Fin m → ℝ), t) ∈ W := by
    intro t ht
    refine heW ?_
    rw [mem_ball, dist_zero_right, Prod.norm_def, norm_zero]
    exact max_lt he (lt_of_lt_of_le ht hre)
  refine ⟨r, hr, h₀, fun ζ hζ ↦ hh₀an ζ (hζ.trans_le hrr₁),
    fun t ht ↦ ⟨hWt t ht, hh₀f t (ht.trans_le hrr₁)⟩, ?_, ?_⟩
  · intro ζ hζ
    refine aeval_eq_zero_on_disc (F := F) (f := f) (h₀ := h₀) (R := 4 * r) ?_ ?_ ?_ ?_ hζ
    · positivity
    · exact fun ζ hζ ↦ hh₀an ζ (hζ.trans_le hrr₁)
    · exact fun t ht ↦ hh₀f t (ht.trans_le hrr₁)
    · exact fun t ht ↦ hrel (0, t) (hWt t ht)
  · exact fun ζ hζ hζ0 ↦ hdD ζ (by linarith) hζ0

/-- The derivatives at `σ = 0` of the moments of `H (σ x, ·)` vanish: they are integrals of
bounded meromorphic functions. -/
private lemma circleIntegral_rootDeriv_mul_pow_eq_zero {F : MvPolynomial (Fin m ⊕ Fin 2) ℝ}
    {f : (Fin m → ℝ) × ℝ → ℝ} {W : Set ((Fin m → ℝ) × ℝ)} (hW : IsOpen W)
    (hf : ContDiffOn ℝ ∞ f W)
    (hrel : ∀ p ∈ W, MvPolynomial.aeval (polyPoint p.1 p.2 (f p)) F = 0)
    {r : ℝ} (hr : 0 < r) {h₀ : ℂ → ℂ} (hh₀an : ∀ ζ : ℂ, ‖ζ‖ ≤ r → AnalyticAt ℂ h₀ ζ)
    (hh₀f : ∀ t : ℝ, |t| ≤ r → ((0 : Fin m → ℝ), t) ∈ W ∧ h₀ t = (f (0, t) : ℂ))
    (hG0 : ∀ ζ : ℂ, ‖ζ‖ ≤ r → ζ ≠ 0 → MvPolynomial.aeval
      (polyPoint (0 : Fin m → ℂ) ζ (h₀ ζ)) (MvPolynomial.pderiv (Sum.inr 1) F) ≠ 0)
    (x : Fin m → ℝ) (l j : ℕ) :
    (∮ η in C(0, r), rootDeriv F x l 0 η (h₀ η) * η ^ j) = 0 := by
  set μ : ℂ → ℂ := fun ζ ↦ rootDeriv F x l 0 ζ (h₀ ζ) with hμ
  have hμan : ∀ ζ : ℂ, ‖ζ‖ ≤ r → ζ ≠ 0 → AnalyticAt ℂ μ ζ := by
    intro ζ hζ hζ0
    have h := hh₀an ζ hζ
    exact (analyticAt_aeval_zero _ h).fun_div ((analyticAt_aeval_zero _ h).fun_pow _)
      (pow_ne_zero _ (hG0 ζ hζ hζ0))
  have hμmer : MeromorphicAt μ 0 := by
    have han : ∀ q : MvPolynomial (Fin m ⊕ Fin 2) ℝ,
        AnalyticAt ℂ (fun ζ ↦ MvPolynomial.aeval (polyPoint (0 : Fin m → ℂ) ζ (h₀ ζ)) q) 0 :=
      fun q ↦ analyticAt_aeval_zero q (hh₀an 0 (by simpa using hr.le))
    exact (han _).meromorphicAt.div ((han _).meromorphicAt.pow _)
  obtain ⟨φ, hφ, hφeq⟩ := exists_rootDeriv_extension hW hf hrel x l
  have hsub : ∀ t ∈ Icc (0 : ℝ) r, ((0 : Fin m → ℝ), t) ∈ W := fun t ht ↦
    (hh₀f t (by rw [abs_of_nonneg ht.1]; exact ht.2)).1
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) r)
    (f := fun t ↦ φ (0, t))
    (hφ.continuousOn.comp (Continuous.prodMk_right _).continuousOn hsub)
  refine circleIntegral_mul_pow_eq_zero_of_bounded hr hμan hμmer (C := C) (fun t ht ↦ ?_) j
  have htr : |t| = t := abs_of_pos ht.1
  have hhf := (hh₀f t (by rw [htr]; exact ht.2.le)).2
  have hG : MvPolynomial.aeval (polyPoint (0 : Fin m → ℝ) t (f (0, t)))
      (MvPolynomial.pderiv (Sum.inr 1) F) ≠ 0 := by
    intro h
    refine hG0 t (by rw [Complex.norm_real, Real.norm_eq_abs, htr]; exact ht.2.le)
      (ofReal_ne_zero.2 ht.1.ne') ?_
    rw [hhf, aeval_polyPoint_zero_ofReal, h, ofReal_zero]
  have hval : μ t = (φ (0, t) : ℂ) := by
    have h := rootDeriv_algebraMap F x l 0 t (f (0, t))
    simp only [Pi.zero_apply, ofReal_zero] at h
    rw [← hφeq t (hsub t (Ioo_subset_Icc_self ht)) hG, ← h]
    simp only [hμ, hhf]
    rfl
  rw [hval, Complex.norm_real]
  exact hC t (Ioo_subset_Icc_self ht)

/-- The moments of an analytic root `H (x', ·)` on the circle vanish for real `x'`: their
derivatives in `x'` at `0` are integrals of bounded meromorphic functions. -/
theorem circleIntegral_root_mul_pow_eq_zero {F : MvPolynomial (Fin m ⊕ Fin 2) ℝ}
    {f : (Fin m → ℝ) × ℝ → ℝ} {W : Set ((Fin m → ℝ) × ℝ)} (hW : IsOpen W)
    (hf : ContDiffOn ℝ ∞ f W)
    (hrel : ∀ p ∈ W, MvPolynomial.aeval (polyPoint p.1 p.2 (f p)) F = 0)
    {r δ : ℝ} (hr : 0 < r) {h₀ : ℂ → ℂ} (hh₀an : ∀ ζ : ℂ, ‖ζ‖ ≤ r → AnalyticAt ℂ h₀ ζ)
    (hh₀f : ∀ t : ℝ, |t| ≤ r → ((0 : Fin m → ℝ), t) ∈ W ∧ h₀ t = (f (0, t) : ℂ))
    (hG0 : ∀ ζ : ℂ, ‖ζ‖ ≤ r → ζ ≠ 0 → MvPolynomial.aeval
      (polyPoint (0 : Fin m → ℂ) ζ (h₀ ζ)) (MvPolynomial.pderiv (Sum.inr 1) F) ≠ 0)
    {H : (Fin m → ℂ) → ℂ → ℂ} (hH0 : ∀ η ∈ sphere (0 : ℂ) r, H 0 η = h₀ η)
    (hHan : ∀ x' : Fin m → ℂ, ‖x'‖ < δ → ∀ η ∈ sphere (0 : ℂ) r,
      AnalyticAt ℂ (fun z : (Fin m → ℂ) × ℂ ↦ H z.1 z.2) (x', η))
    (hHF : ∀ x' : Fin m → ℂ, ‖x'‖ < δ → ∀ η ∈ sphere (0 : ℂ) r,
      MvPolynomial.aeval (polyPoint x' η (H x' η)) F = 0)
    (hHG : ∀ x' : Fin m → ℂ, ‖x'‖ < δ → ∀ η ∈ sphere (0 : ℂ) r,
      MvPolynomial.aeval (polyPoint x' η (H x' η)) (MvPolynomial.pderiv (Sum.inr 1) F) ≠ 0)
    {x : Fin m → ℝ} (hx : ‖x‖ < δ) (j : ℕ) :
    (∮ η in C(0, r), H (fun i ↦ (x i : ℂ)) η * η ^ j) = 0 := by
  obtain ⟨ρ, hρ1, hρx⟩ : ∃ ρ : ℝ, 1 < ρ ∧ ρ * ‖x‖ < δ := by
    have hc : ∀ᶠ ρ in 𝓝 (1 : ℝ), ρ * ‖x‖ < δ :=
      (continuous_mul_const ‖x‖).continuousAt.eventually_lt_const (by simpa using hx)
    have hc' : ∀ᶠ ρ in 𝓝[>] (1 : ℝ), ρ * ‖x‖ < δ := nhdsWithin_le_nhds hc
    obtain ⟨ρ, h1, h2⟩ := (hc'.and self_mem_nhdsWithin).exists
    exact ⟨ρ, h2, h1⟩
  have hρ0 : (0 : ℝ) < ρ := one_pos.trans hρ1
  set line : ℂ → Fin m → ℂ := fun s i ↦ s * algebraMap ℝ ℂ (x i) with hline
  have hlineδ : ∀ s ∈ ball (0 : ℂ) ρ, ‖line s‖ < δ := by
    intro s hs
    have : line s = s • fun i ↦ (x i : ℂ) := rfl
    rw [this, norm_smul, norm_ofReal_pi]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.1 hs).le
      (norm_nonneg _)) hρx
  have hlinean : ∀ (i : Fin m) (z : ℂ × ℂ), AnalyticAt ℂ (fun z : ℂ × ℂ ↦ line z.1 i) z :=
    fun i z ↦ analyticAt_fst.fun_mul analyticAt_const
  have hHline : ∀ s ∈ ball (0 : ℂ) ρ, ∀ η ∈ sphere (0 : ℂ) r,
      AnalyticAt ℂ (fun z : ℂ × ℂ ↦ H (line z.1) z.2) (s, η) := by
    intro s hs η hη
    exact (hHan (line s) (hlineδ s hs) η hη).comp_of_eq
      (f := fun z : ℂ × ℂ ↦ (line z.1, z.2))
      ((AnalyticAt.pi fun i ↦ hlinean i _).prod analyticAt_snd) rfl
  set E : ℕ → ℂ × ℂ → ℂ := fun l z ↦
    rootDeriv F x l (line z.1) z.2 (H (line z.1) z.2) * z.2 ^ j with hE
  have hEan : ∀ l, ∀ s ∈ ball (0 : ℂ) ρ, ∀ η ∈ sphere (0 : ℂ) r,
      AnalyticAt ℂ (E l) (s, η) := by
    intro l s hs η hη
    exact (analyticAt_rootDeriv_line F x l (y := fun z : ℂ × ℂ ↦ H (line z.1) z.2)
      (z₀ := (s, η)) (hHline s hs η hη)
      (hHG _ (hlineδ s hs) η hη)).fun_mul (analyticAt_snd.fun_pow j)
  set c : ℂ → ℂ := fun s ↦ ∮ η in C(0, r), H (line s) η * η ^ j with hc
  have hcE : ∀ s, c s = ∮ η in C(0, r), E 0 (s, η) := by
    intro s
    simp only [hc, hE, rootDeriv_zero]
  have hcan : AnalyticOnNhd ℂ c (ball 0 ρ) := by
    intro s hs
    rw [funext hcE]
    refine TauCeti.analyticAt_circleIntegral fun η hη ↦ hEan 0 s hs η ?_
    rwa [abs_of_pos hr] at hη
  have hderiv : ∀ l, ∀ s ∈ ball (0 : ℂ) ρ,
      iteratedDeriv l c s = ∮ η in C(0, r), E l (s, η) := by
    intro l
    induction l with
    | zero => intro s _; rw [iteratedDeriv_zero, hcE]
    | succ l ih =>
      intro s hs
      have hev : iteratedDeriv l c =ᶠ[𝓝 s] fun s ↦ ∮ η in C(0, r), E l (s, η) := by
        filter_upwards [isOpen_ball.mem_nhds hs] with s' hs' using ih s' hs'
      rw [iteratedDeriv_succ, hev.deriv_eq]
      refine (hasDerivAt_circleIntegral_of_analyticAt (f' := fun η ↦ E (l + 1) (s, η)) hr.le
        (hEan l s hs) fun η hη ↦ ?_).deriv
      refine (hasDerivAt_rootDeriv F x l η (y := fun s ↦ H (line s) η) (s := s) ?_ ?_
        (hHG _ (hlineδ s hs) η hη)).mul_const (η ^ j)
      · exact ((hHline s hs η hη).comp_of_eq (f := fun s : ℂ ↦ (s, η))
          (analyticAt_id.prod analyticAt_const) rfl).differentiableAt
      · filter_upwards [isOpen_ball.mem_nhds hs] with s' hs'
        exact hHF _ (hlineδ s' hs') η hη
  have h0ρ : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ0
  have hline0 : line 0 = 0 := by
    funext i
    simp [hline]
  have hzero : ∀ l, iteratedDeriv l c 0 = 0 := by
    intro l
    rw [hderiv l 0 h0ρ]
    refine (circleIntegral.integral_congr hr.le fun η hη ↦ ?_).trans
      (circleIntegral_rootDeriv_mul_pow_eq_zero hW hf hrel hr hh₀an hh₀f hG0 x l j)
    simp only [hE, hline0, hH0 η hη]
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) ρ := by simpa using hρ1
  have := eqOn_zero_ball_of_iteratedDeriv hρ0 hcan hzero h1
  have hline1 : line 1 = fun i ↦ (x i : ℂ) := by
    funext i
    simp [hline]
  simpa only [hc, hline1, Pi.zero_apply] using this

/-- If `f (x', t) = H (x', t)` on an annulus, the moments of `H (x', ·)` vanish and the slices of
`f` are analytic, then `f` is analytic at `0`. -/
theorem analyticAt_zero_of_moments {f : (Fin m → ℝ) × ℝ → ℝ} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    {H : (Fin m → ℂ) → ℂ → ℂ}
    (hHan : ∀ x' : Fin m → ℂ, ‖x'‖ < δ → ∀ ζ : ℂ, r / 2 < ‖ζ‖ → ‖ζ‖ < 2 * r →
      AnalyticAt ℂ (fun z : (Fin m → ℂ) × ℂ ↦ H z.1 z.2) (x', ζ))
    (hHf : ∀ x : Fin m → ℝ, ‖x‖ < δ → ∀ t : ℝ, r / 2 ≤ |t| → |t| ≤ 2 * r →
      H (fun i ↦ (x i : ℂ)) t = (f (x, t) : ℂ))
    (hmom : ∀ x : Fin m → ℝ, ‖x‖ < δ → ∀ j : ℕ,
      (∮ η in C(0, r), H (fun i ↦ (x i : ℂ)) η * η ^ j) = 0)
    (hslice : ∀ x : Fin m → ℝ, ‖x‖ < δ → ∀ t ∈ Ioo (-r) r,
      AnalyticAt ℝ (fun t ↦ f (x, t)) t) :
    AnalyticAt ℝ f 0 := by
  have hsph : ∀ η ∈ sphere (0 : ℂ) r, r / 2 < ‖η‖ ∧ ‖η‖ < 2 * r := by
    intro η hη
    rw [mem_sphere_zero_iff_norm] at hη
    exact ⟨by linarith, by linarith⟩
  set Ht : (Fin m → ℂ) × ℂ → ℂ := fun z ↦
    (2 * π * I)⁻¹ * ∮ η in C(0, r), (η - z.2)⁻¹ * H z.1 η with hHt
  have hHtan : ∀ x' : Fin m → ℂ, ‖x'‖ < δ → ∀ ζ : ℂ, ‖ζ‖ < r → AnalyticAt ℂ Ht (x', ζ) := by
    intro x' hx' ζ hζ
    refine analyticAt_const.fun_mul (TauCeti.analyticAt_circleIntegral
      (f := fun q : ((Fin m → ℂ) × ℂ) × ℂ ↦ (q.2 - q.1.2)⁻¹ * H q.1.1 q.2) fun η hη ↦ ?_)
    rw [abs_of_pos hr] at hη
    have hne : η - ζ ≠ 0 := by
      refine sub_ne_zero.2 fun h ↦ ?_
      rw [h, mem_sphere_zero_iff_norm] at hη
      exact hζ.ne hη
    have h1 : AnalyticAt ℂ (fun q : ((Fin m → ℂ) × ℂ) × ℂ ↦ q.2 - q.1.2) ((x', ζ), η) :=
      analyticAt_snd.fun_sub (analyticAt_snd.comp analyticAt_fst)
    exact (h1.fun_inv hne).fun_mul ((hHan x' hx' η (hsph η hη).1 (hsph η hη).2).comp_of_eq
      (f := fun q : ((Fin m → ℂ) × ℂ) × ℂ ↦ (q.1.1, q.2))
      ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd) rfl)
  have hHtf : ∀ x : Fin m → ℝ, ‖x‖ < δ → ∀ t ∈ Ioo (-r) r, Ht (fun i ↦ (x i : ℂ), t) = f (x,
      t) := by
    intro x hx
    have hx' : ‖fun i ↦ (x i : ℂ)‖ < δ := by rwa [norm_ofReal_pi]
    have hu : AnalyticOnNhd ℝ (fun t : ℝ ↦ (f (x, t) : ℂ)) (Ioo (-r) r) := by
      intro t ht
      exact (ofRealCLM.analyticAt _).comp (hslice x hx t ht)
    have hw : AnalyticOnNhd ℝ (fun t : ℝ ↦ Ht (fun i ↦ (x i : ℂ), t)) (Ioo (-r) r) := by
      intro t ht
      have h1 := (hHtan _ hx' t (by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 ht)).restrictScalars (𝕜 := ℝ)
      exact h1.comp (f := fun t : ℝ ↦ (fun i ↦ (x i : ℂ), (t : ℂ)))
        (analyticAt_const.prod (ofRealCLM.analyticAt _))
    have hmid : 7 / 8 * r ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
    have heq : (fun t : ℝ ↦ Ht (fun i ↦ (x i : ℂ), t)) =ᶠ[𝓝 (7 / 8 * r)]
        fun t ↦ (f (x, t) : ℂ) := by
      filter_upwards [Ioo_mem_nhds (a := 3 / 4 * r) (b := r) (by linarith) (by linarith)] with t ht
      have htr : |t| = t := abs_of_pos (by linarith [ht.1])
      have hnt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, htr]
      have hcf := circleIntegral_sub_inv_mul_eq (φ := H fun i ↦ (x i : ℂ)) (r₁ := 3 / 4 * r)
        (r := r) (by positivity) (fun η h1 h2 ↦
          (hHan _ hx' η (by linarith) (by linarith)).comp (f := fun η : ℂ ↦
            (fun i ↦ (x i : ℂ), η)) (analyticAt_const.prod analyticAt_id))
        (hmom x hx) (ζ := t) (by rw [hnt]; exact ht.1) (by rw [hnt]; exact ht.2)
      simp only [hHt, hcf]
      exact hHf x hx t (by rw [htr]; linarith [ht.1]) (by rw [htr]; linarith [ht.2])
    exact hw.eqOn_of_preconnected_of_eventuallyEq hu (convex_Ioo _ _).isPreconnected hmid heq
  set ι : (Fin m → ℝ) × ℝ →L[ℝ] (Fin m → ℂ) × ℂ :=
    (ContinuousLinearMap.piMap fun _ : Fin m ↦ ofRealCLM).prodMap ofRealCLM
  have hfin : AnalyticAt ℝ (fun q ↦ (Ht (ι q)).re) 0 := by
    have h1 := (hHtan 0 (by simpa using hδ) 0 (by simpa using hr)).restrictScalars (𝕜 := ℝ)
    have h2 : ι 0 = ((0 : Fin m → ℂ), (0 : ℂ)) := by rw [map_zero]; rfl
    exact (reCLM.analyticAt _).comp (h1.comp_of_eq (ι.analyticAt 0) h2)
  refine hfin.congr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : (Fin m → ℝ) × ℝ) (lt_min hδ hr)] with q hq
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hq
  have h1 : ‖q.1‖ < δ := hq.1.trans_le (min_le_left _ _)
  have h2 : q.2 ∈ Ioo (-r) r := abs_lt.1 (hq.2.trans_le (min_le_right _ _))
  have h3 : ι q = (fun i ↦ (q.1 i : ℂ), (q.2 : ℂ)) := rfl
  rw [h3, hHtf _ h1 _ h2, ofReal_re]

/-- If `D (0, ·)` does not vanish on the circle of radius `r`, neither does `D (x', ·)` for `x'`
near `0`. -/
private lemma eventually_aeval_ne_zero_on_sphere {D : MvPolynomial (Fin m ⊕ Fin 2) ℝ} {r : ℝ}
    (hD : ∀ η : ℂ, ‖η‖ = r →
      MvPolynomial.aeval (polyPoint (0 : Fin m → ℂ) η 0) D ≠ 0) :
    ∀ᶠ x' in 𝓝 (0 : Fin m → ℂ), ∀ η ∈ sphere (0 : ℂ) r,
      MvPolynomial.aeval (polyPoint x' η 0) D ≠ 0 := by
  refine (isCompact_sphere (0 : ℂ) r).eventually_forall_of_forall_eventually fun η hη ↦ ?_
  have hc : ContinuousAt (fun z : (Fin m → ℂ) × ℂ ↦
      MvPolynomial.aeval (polyPoint z.1 z.2 0) D) (0, η) :=
    ((continuous_aeval_polyPoint (𝕜 := ℂ) D).comp (f := fun z : (Fin m → ℂ) × ℂ ↦
      (z.1, z.2, (0 : ℂ))) (by fun_prop)).continuousAt
  exact hc.eventually_ne (hD η (mem_sphere_zero_iff_norm.1 hη))

/-- A function that is continuous near the segment `{0} × [-R, R]` is uniformly close on it to its
values on the nearby segments. -/
private lemma eventually_abs_sub_lt {f : (Fin m → ℝ) × ℝ → ℝ} {W : Set ((Fin m → ℝ) × ℝ)}
    (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) {R ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ t ∈ Icc (-R) R, ((0 : Fin m → ℝ), t) ∈ W) :
    ∀ᶠ x in 𝓝 (0 : Fin m → ℝ), ∀ t ∈ Icc (-R) R, (x, t) ∈ W ∧ |f (x, t) - f (0, t)| < ε := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht ↦ ?_
  have htW : ((0 : Fin m → ℝ), t) ∈ W := h0 t ht
  have hfc : ContinuousAt f (0, t) := hf.continuousOn.continuousAt (hW.mem_nhds htW)
  have h0c : ContinuousAt (fun z : (Fin m → ℝ) × ℝ ↦ f (0, z.2)) (0, t) :=
    hfc.comp_of_eq (f := fun z : (Fin m → ℝ) × ℝ ↦ ((0 : Fin m → ℝ), z.2)) (by fun_prop) rfl
  refine Filter.Eventually.and (hW.mem_nhds htW) ?_
  exact (hfc.sub h0c).abs.eventually_lt_const (by simpa using hε)

/-- The root `H (x', ζ)` of `F = 0` along the annulus `r / 2 < ‖ζ‖ < 2 r`, for `x'` near `0`:
it extends `h₀`, is analytic, and coincides with `f` at the real points. -/
private lemma exists_root_on_annulus {F A B D : MvPolynomial (Fin m ⊕ Fin 2) ℝ}
    (hbez : A * F + B * MvPolynomial.pderiv (Sum.inr 1) F = D)
    (hDy : ∀ (x' : Fin m → ℂ) (t y : ℂ),
      MvPolynomial.aeval (polyPoint x' t y) D = MvPolynomial.aeval (polyPoint x' t 0) D)
    {f : (Fin m → ℝ) × ℝ → ℝ} {W : Set ((Fin m → ℝ) × ℝ)} (hW : IsOpen W)
    (hf : ContDiffOn ℝ ∞ f W)
    (hrel : ∀ p ∈ W, MvPolynomial.aeval (polyPoint p.1 p.2 (f p)) F = 0)
    {r : ℝ} (hr : 0 < r) {h₀ : ℂ → ℂ} (hh₀an : ∀ ζ : ℂ, ‖ζ‖ < 4 * r → AnalyticAt ℂ h₀ ζ)
    (hh₀f : ∀ t : ℝ, |t| < 4 * r → ((0 : Fin m → ℝ), t) ∈ W ∧ h₀ t = (f (0, t) : ℂ))
    (hF0 : ∀ ζ : ℂ, ‖ζ‖ < 4 * r → MvPolynomial.aeval (polyPoint (0 : Fin m → ℂ) ζ (h₀ ζ)) F = 0)
    (hD03 : ∀ ζ : ℂ, ‖ζ‖ ≤ 3 * r → ζ ≠ 0 →
      MvPolynomial.aeval (polyPoint (0 : Fin m → ℂ) ζ 0) D ≠ 0) :
    ∃ δ > (0 : ℝ), ∃ H : (Fin m → ℂ) → ℂ → ℂ,
      (∀ η : ℂ, r / 2 ≤ ‖η‖ → ‖η‖ ≤ 2 * r → H 0 η = h₀ η) ∧
      (∀ x' : Fin m → ℂ, ‖x'‖ < δ → ∀ ζ : ℂ, r / 2 < ‖ζ‖ → ‖ζ‖ < 2 * r →
        AnalyticAt ℂ (fun z : (Fin m → ℂ) × ℂ ↦ H z.1 z.2) (x', ζ)) ∧
      (∀ x' : Fin m → ℂ, ‖x'‖ < δ → ∀ ζ : ℂ, r / 2 ≤ ‖ζ‖ → ‖ζ‖ ≤ 2 * r →
        MvPolynomial.aeval (polyPoint x' ζ (H x' ζ)) F = 0) ∧
      (∀ x' : Fin m → ℂ, ‖x'‖ < δ → ∀ η ∈ sphere (0 : ℂ) r,
        MvPolynomial.aeval (polyPoint x' η 0) D ≠ 0) ∧
      (∀ x : Fin m → ℝ, ‖x‖ < δ → ∀ t : ℝ, r / 2 ≤ |t| → |t| ≤ 2 * r →
        H (fun i ↦ (x i : ℂ)) t = (f (x, t) : ℂ)) ∧
      ∀ x : Fin m → ℝ, ‖x‖ < δ → ∀ t ∈ Icc (-(2 * r)) (2 * r), (x, t) ∈ W := by
  have hG0 : ∀ ζ : ℂ, ‖ζ‖ ≤ 3 * r → ζ ≠ 0 →
      MvPolynomial.aeval (polyPoint (0 : Fin m → ℂ) ζ (h₀ ζ))
        (MvPolynomial.pderiv (Sum.inr 1) F) ≠ 0 := fun ζ hζ hζ0 ↦
    aeval_pderiv_ne_zero hbez hDy (hF0 ζ (by linarith)) (hD03 ζ hζ hζ0)
  set K : Set ℂ := closedBall 0 (2 * r) \ ball 0 (r / 2) with hKdef
  have hK : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have hKmem : ∀ ζ : ℂ, ζ ∈ K ↔ r / 2 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 2 * r := by
    intro ζ
    rw [hKdef, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt, and_comm]
  have hKint : ∀ ζ : ℂ, r / 2 < ‖ζ‖ → ‖ζ‖ < 2 * r → ζ ∈ interior K := by
    intro ζ h1 h2
    refine mem_interior.2 ⟨{z | r / 2 < ‖z‖ ∧ ‖z‖ < 2 * r},
      fun z hz ↦ (hKmem z).2 ⟨hz.1.le, hz.2.le⟩, ?_, h1, h2⟩
    exact (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hK0 : ∀ ζ ∈ K, ‖ζ‖ ≤ 3 * r ∧ ζ ≠ 0 := by
    intro ζ hζ
    rw [hKmem] at hζ
    exact ⟨by linarith, norm_pos_iff.1 (by linarith)⟩
  obtain ⟨ε, hε, g, hg0, hg⟩ := exists_implicit_root F (h₀ := h₀) hK
    (fun ζ hζ ↦ hh₀an ζ (by linarith [(hK0 ζ hζ).1]))
    (fun ζ hζ ↦ hF0 ζ (by linarith [(hK0 ζ hζ).1]))
    (fun ζ hζ ↦ hG0 ζ (hK0 ζ hζ).1 (hK0 ζ hζ).2)
  set H : (Fin m → ℂ) → ℂ → ℂ := fun x' ζ ↦ h₀ ζ + g (x', ζ) with hH
  -- the neighbourhood of `x' = 0`
  have hDsph := eventually_aeval_ne_zero_on_sphere (D := D) (r := r)
    (fun η hη ↦ hD03 η (by linarith) (norm_pos_iff.1 (by linarith)))
  have hreal := eventually_abs_sub_lt hW hf (R := 2 * r) hε fun t ht ↦
    (hh₀f t (lt_of_le_of_lt (abs_le.2 ht) (by linarith))).1
  obtain ⟨δ, hδ, hδc, hδr⟩ : ∃ δ > (0 : ℝ),
      (∀ x' : Fin m → ℂ, ‖x'‖ < δ → (∀ ζ ∈ K, (ζ ∈ interior K → AnalyticAt ℂ g (x', ζ)) ∧
          ‖g (x', ζ)‖ < ε ∧
          MvPolynomial.aeval (polyPoint x' ζ (h₀ ζ + g (x', ζ))) F = 0 ∧
          ∀ v : ℂ, ‖v‖ < ε → MvPolynomial.aeval (polyPoint x' ζ (h₀ ζ + v)) F = 0 →
            v = g (x', ζ)) ∧
        ∀ η ∈ sphere (0 : ℂ) r, MvPolynomial.aeval (polyPoint x' η 0) D ≠ 0) ∧
      ∀ x : Fin m → ℝ, ‖x‖ < δ → ∀ t ∈ Icc (-(2 * r)) (2 * r),
        (x, t) ∈ W ∧ |f (x, t) - f (0, t)| < ε := by
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.1 (hg.and hDsph)
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.1 hreal
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x' hx' ↦ h1 ?_, fun x hx ↦ h2 ?_⟩
    · rw [dist_zero_right]; exact hx'.trans_le (min_le_left _ _)
    · rw [dist_zero_right]; exact hx.trans_le (min_le_right _ _)
  have hHan : ∀ x' : Fin m → ℂ, ‖x'‖ < δ → ∀ ζ : ℂ, r / 2 < ‖ζ‖ → ‖ζ‖ < 2 * r →
      AnalyticAt ℂ (fun z : (Fin m → ℂ) × ℂ ↦ H z.1 z.2) (x', ζ) := by
    intro x' hx' ζ h1 h2
    have hζ : ζ ∈ K := (hKmem ζ).2 ⟨h1.le, h2.le⟩
    exact ((hh₀an ζ (by linarith)).comp_of_eq analyticAt_snd rfl).fun_add
      (((hδc x' hx').1 ζ hζ).1 (hKint ζ h1 h2))
  have hHF : ∀ x' : Fin m → ℂ, ‖x'‖ < δ → ∀ ζ ∈ K,
      MvPolynomial.aeval (polyPoint x' ζ (H x' ζ)) F = 0 := fun x' hx' ζ hζ ↦
    ((hδc x' hx').1 ζ hζ).2.2.1
  have hHf : ∀ x : Fin m → ℝ, ‖x‖ < δ → ∀ t : ℝ, r / 2 ≤ |t| → |t| ≤ 2 * r →
      H (fun i ↦ (x i : ℂ)) t = (f (x, t) : ℂ) := by
    intro x hx t h1 h2
    have htK : (t : ℂ) ∈ K := (hKmem _).2 ⟨by simpa using h1, by simpa using h2⟩
    obtain ⟨hxW, hxε⟩ := hδr x hx t (abs_le.1 h2)
    have hh := (hh₀f t (by linarith)).2
    have hsum : h₀ t + ((f (x, t) - f (0, t) : ℝ) : ℂ) = (f (x, t) : ℂ) := by
      rw [hh, ofReal_sub]; ring
    have hv := ((hδc _ (by rwa [norm_ofReal_pi])).1 _ htK).2.2.2 ((f (x, t) - f (0, t) : ℝ) : ℂ)
      (by rwa [Complex.norm_real, Real.norm_eq_abs]) (by
        have h := aeval_polyPoint_algebraMap (𝕜 := ℂ) F x t (f (x, t))
        rw [hrel _ hxW, map_zero, Complex.coe_algebraMap] at h
        rw [hsum]
        exact h)
    simp only [hH, ← hv, hsum]
  refine ⟨δ, hδ, H, fun η h1 h2 ↦ by simp only [hH, hg0 η ((hKmem η).2 ⟨h1, h2⟩), add_zero], hHan,
    fun x' hx' ζ h1 h2 ↦ hHF x' hx' ζ ((hKmem ζ).2 ⟨h1, h2⟩), fun x' hx' ↦ (hδc x' hx').2, hHf,
    fun x hx t ht ↦ (hδr x hx t ht).1⟩

/-! ## The theorem -/

/-- **The several-variable case**: a smooth function with `F (x', t, f (x', t)) = 0`, where `F`
satisfies a Bezout identity `A F + B ∂_y F = D (x', t)` with `D (0, ·) ≠ 0`, is analytic at
`0`. -/
theorem analyticAt_zero_of_bezout {F A B D : MvPolynomial (Fin m ⊕ Fin 2) ℝ}
    (hbez : A * F + B * MvPolynomial.pderiv (Sum.inr 1) F = D)
    (hDy : ∀ (x' : Fin m → ℂ) (t y : ℂ),
      MvPolynomial.aeval (polyPoint x' t y) D = MvPolynomial.aeval (polyPoint x' t 0) D)
    (hD0 : ∃ t₀ : ℝ, MvPolynomial.aeval (polyPoint (0 : Fin m → ℝ) t₀ 0) D ≠ 0)
    {f : (Fin m → ℝ) × ℝ → ℝ} {W : Set ((Fin m → ℝ) × ℝ)} (hW : IsOpen W) (h0W : 0 ∈ W)
    (hf : ContDiffOn ℝ ∞ f W)
    (hrel : ∀ p ∈ W, MvPolynomial.aeval (polyPoint p.1 p.2 (f p)) F = 0) :
    AnalyticAt ℝ f 0 := by
  have hDyR : ∀ (x' : Fin m → ℝ) (t y : ℝ),
      MvPolynomial.aeval (polyPoint x' t y) D = MvPolynomial.aeval (polyPoint x' t 0) D := by
    intro x' t y
    apply Complex.ofReal_injective
    simp only [← Complex.coe_algebraMap, ← aeval_polyPoint_algebraMap, hDy _ _ (algebraMap ℝ ℂ y),
      hDy _ _ (algebraMap ℝ ℂ 0)]
  obtain ⟨r, hr, h₀, hh₀an, hh₀f, hF0, hD03⟩ :=
    exists_slice_extension hbez hDyR hD0 hW h0W hf hrel
  obtain ⟨δ, hδ, H, hH0, hHan, hHF, hHD, hHf, hWx⟩ :=
    exists_root_on_annulus hbez hDy hW hf hrel hr hh₀an hh₀f hF0 hD03
  have hsph : ∀ η ∈ sphere (0 : ℂ) r, r / 2 < ‖η‖ ∧ ‖η‖ < 2 * r := by
    intro η hη
    rw [mem_sphere_zero_iff_norm] at hη
    exact ⟨by linarith, by linarith⟩
  have hmom : ∀ x : Fin m → ℝ, ‖x‖ < δ → ∀ j : ℕ,
      (∮ η in C(0, r), H (fun i ↦ (x i : ℂ)) η * η ^ j) = 0 := fun x hx j ↦
    circleIntegral_root_mul_pow_eq_zero hW hf hrel hr
      (fun ζ hζ ↦ hh₀an ζ (by linarith))
      (fun t ht ↦ hh₀f t (by linarith))
      (fun ζ hζ hζ0 ↦ aeval_pderiv_ne_zero hbez hDy (hF0 ζ (by linarith))
        (hD03 ζ (by linarith) hζ0))
      (H := H) (fun η hη ↦ hH0 η (hsph η hη).1.le (hsph η hη).2.le)
      (fun x' hx' η hη ↦ hHan x' hx' η (hsph η hη).1 (hsph η hη).2)
      (fun x' hx' η hη ↦ hHF x' hx' η (hsph η hη).1.le (hsph η hη).2.le)
      (fun x' hx' η hη ↦ aeval_pderiv_ne_zero hbez hDy
        (hHF x' hx' η (hsph η hη).1.le (hsph η hη).2.le) (hHD x' hx' η hη)) hx j
  refine analyticAt_zero_of_moments hr hδ hHan hHf hmom fun x hx t ht ↦ ?_
  have hD : ∃ t₀ : ℝ, MvPolynomial.aeval (polyPoint x t₀ 0) D ≠ 0 := by
    refine ⟨r, fun h ↦ hHD _ (by rwa [norm_ofReal_pi]) (r : ℂ) (by simp [abs_of_pos hr]) ?_⟩
    have h' := aeval_polyPoint_algebraMap (𝕜 := ℂ) D x r 0
    rw [h, map_zero] at h'
    exact h'
  exact analyticAt_slice hbez hDyR hW hf hrel x hD
    (hWx x hx t ⟨by linarith [ht.1], by linarith [ht.2]⟩)

end RealSampling
