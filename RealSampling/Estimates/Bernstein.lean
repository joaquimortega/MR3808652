/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Tube.Majorant

/-!
# The Bernstein inequality and the upper bound of the kernel

Theorem 9 and the upper bound in (1.4) of the paper (Berman and Ortega-Cerdà, MR3805019). Both
follow from the majorants of `RealSampling.Tube.Majorant`; the case `q = ∞` is obtained by letting
the exponent tend to infinity. See `blueprint/M09_Estimates.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

/-- A Lipschitz bound at a point for a polynomial on `M` bounds its tangential gradient there. -/
private lemma norm_tangentialGradient_le_of_lip (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (p : MvPolynomial (Fin m) ℝ) (y : M) {δ L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (h : ∀ x : M, dist x y ≤ δ → |polyFun M p x - polyFun M p y| ≤ L * dist x y) :
    ‖tangentialGradient M p y‖ ≤ 2 * L := by
  obtain ⟨ρ, hρ, -, hch⟩ := exists_graphChart hM hs
  obtain ⟨P, g, hg⟩ := hch y y.property
  refine (hg.norm_tangentialGradient_le hρ p).trans ?_
  refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
  filter_upwards [ball_mem_nhds (0 : Rn n) (lt_min hρ (half_pos hδ))] with u hu
  rw [mem_ball_zero_iff] at hu
  have h0 : (0 : Rn n) ∈ cube n ρ := fun i ↦ by simpa using hρ.le
  have huc : u ∈ cube n ρ := fun i ↦ by
    have := PiLp.norm_apply_le u i
    rw [Real.norm_eq_abs] at this
    exact this.trans (hu.le.trans (min_le_left _ _))
  have hd : dist (g u) (y : Rn m) ≤ 2 * ‖u‖ := by
    simpa [hg.map_zero] using hg.dist_le u huc 0 h0
  have hdδ : dist (⟨g u, hg.mem u huc⟩ : M) y ≤ δ := by
    have := hu.le.trans (min_le_right _ _)
    rw [Subtype.dist_eq]
    change dist (g u) (y : Rn m) ≤ δ
    linarith
  have h1 := h _ hdδ
  rw [Subtype.dist_eq] at h1
  simp only [polyFun, LinearMap.coe_mk, AddHom.coe_mk] at h1
  rw [hg.map_zero, sub_zero, Real.norm_eq_abs]
  refine h1.trans ?_
  calc L * dist (g u) (y : Rn m) ≤ L * (2 * ‖u‖) := by gcongr
    _ = 2 * L * ‖u‖ := by ring

/-- The values of a polynomial in terms of its norm in `L²(M)`: the upper bound in (1.4). -/
theorem exists_sq_le_mul_integral (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ f ∈ polySpace M k, ∀ x,
      f x ^ 2 ≤ C * (k : ℝ) ^ n * ∫ y, f y ^ 2 ∂vol n M := by
  have := isFiniteMeasure_vol hM hs
  obtain ⟨C, hC, hmaj⟩ := exists_isMajorant hM hs ha
  obtain ⟨c, hc, hball⟩ := exists_le_vol_ball hM hs
  have : 0 < C := by linarith
  refine ⟨C ^ 2 / c, by positivity, fun k hk f hf x ↦ ?_⟩
  obtain ⟨S, hS⟩ := hmaj k hk 2 one_le_two f hf
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsq : ∀ z : ℝ, |z| ^ (2 : ℝ) = z ^ 2 := fun z ↦ by rw [Real.rpow_two, sq_abs]
  have h1 : f x ^ 2 * (vol n M).real (ball x (1 / k)) ≤ ∫ y, S y ∂vol n M := by
    calc f x ^ 2 * (vol n M).real (ball x (1 / k)) = ∫ _ in ball x (1 / k), f x ^ 2 ∂vol n M := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ y in ball x (1 / k), S y ∂vol n M := by
          refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
            hS.integrable.integrableOn measurableSet_ball fun y hy ↦ ?_
          rw [← hsq]
          exact hS.value x y (by rw [dist_comm]; exact (mem_ball.1 hy).le)
      _ ≤ ∫ y, S y ∂vol n M :=
          setIntegral_le_integral hS.integrable (Eventually.of_forall hS.nonneg)
  have h2 := hS.integral_le
  simp only [hsq, Real.rpow_two] at h2
  have h3 := hball x (1 / k) (by positivity) (by
    rw [div_le_one hk0]; exact_mod_cast hk)
  rw [show (1 / (k : ℝ)) ^ n = ((k : ℝ) ^ n)⁻¹ by rw [one_div, inv_pow]] at h3
  have h4 : f x ^ 2 * (c * ((k : ℝ) ^ n)⁻¹) ≤ C ^ 2 * ∫ y, f y ^ 2 ∂vol n M :=
    (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans (h1.trans h2)
  have hkn : (0 : ℝ) < (k : ℝ) ^ n := pow_pos hk0 n
  rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hkn] at h4
  rw [show C ^ 2 / c * (k : ℝ) ^ n * ∫ y, f y ^ 2 ∂vol n M =
    (C ^ 2 * (∫ y, f y ^ 2 ∂vol n M) * (k : ℝ) ^ n) / c by ring, le_div_iff₀ hc]
  exact h4

/-- The Bernstein inequality in `L^∞` in the form of a Lipschitz estimate. -/
theorem exists_abs_sub_le_sup (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ f ∈ polySpace M k, ∀ B : ℝ, (∀ x, |f x| ≤ B) →
      ∀ x x', dist x x' ≤ 1 / (2 * k) → |f x - f x'| ≤ C * B * (k * dist x x') := by
  have := isFiniteMeasure_vol hM hs
  obtain ⟨C, hC, hmaj⟩ := exists_isMajorant hM hs ha
  have : 0 < C := by linarith
  refine ⟨C, this, fun k hk f hf B hB x x' hxx ↦ ?_⟩
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x)
  set r : ℝ := 1 / (2 * k) with hr
  have hr0 : 0 < r := by positivity
  have h2r : 1 / (k : ℝ) = r + r := by rw [hr]; field_simp; norm_num
  set VB := (vol n M).real (ball x r)
  set VM := (vol n M).real univ
  have hVB : 0 < VB := by
    have := isOpenPosMeasure_vol hM hs
    exact ENNReal.toReal_pos (measure_ball_pos (vol n M) x hr0).ne' (measure_ne_top _ _)
  have hVM : 0 < VM := hVB.trans_le (measureReal_mono (subset_univ _))
  set D : ℝ := |f x - f x'|
  set A : ℝ := C * B * (k * dist x x')
  have hA : 0 ≤ A := by positivity
  have key : ∀ q : ℕ, q ≠ 0 → D ≤ A * (VM / VB) ^ ((q : ℝ)⁻¹) := by
    intro q hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hq
    obtain ⟨S, hS⟩ := hmaj k hk q hq1 f hf
    have h1 : D ^ q * VB ≤ (k * dist x x') ^ q * ∫ y, S y ∂vol n M := by
      calc D ^ q * VB = ∫ _ in ball x r, D ^ q ∂vol n M := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ z in ball x r, (k * dist x x') ^ q * S z ∂vol n M := by
            refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
              (hS.integrable.const_mul _).integrableOn measurableSet_ball fun z hz ↦ ?_
            have hxz : dist x z ≤ r := by rw [dist_comm]; exact (mem_ball.1 hz).le
            have h := hS.diff x x' z (by rw [h2r]; linarith)
              (by rw [h2r]; exact (dist_triangle_left x' z x).trans (add_le_add hxx hxz))
            simpa only [Real.rpow_natCast] using h
        _ ≤ ∫ z, (k * dist x x') ^ q * S z ∂vol n M :=
            setIntegral_le_integral (hS.integrable.const_mul _)
              (Eventually.of_forall fun z ↦ mul_nonneg (by positivity) (hS.nonneg z))
        _ = (k * dist x x') ^ q * ∫ y, S y ∂vol n M := integral_const_mul _ _
    have h2 : ∫ y, S y ∂vol n M ≤ C ^ q * (B ^ q * VM) := by
      have h := hS.integral_le
      simp only [Real.rpow_natCast] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have : ∫ y, |f y| ^ q ∂vol n M ≤ ∫ _, B ^ q ∂vol n M :=
        integral_mono_of_nonneg (Eventually.of_forall fun y ↦ by positivity)
          (integrable_const _)
          (Eventually.of_forall fun y ↦ pow_le_pow_left₀ (abs_nonneg _) (hB y) q)
      rwa [integral_const, smul_eq_mul, mul_comm] at this
    have h3 : D ^ q ≤ A ^ q * (VM / VB) := by
      rw [← mul_div_assoc, le_div_iff₀ hVB]
      refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
      simp only [A, mul_pow]; ring
    have h4 := Real.rpow_le_rpow (by positivity) h3 (inv_nonneg.2 (Nat.cast_nonneg q))
    rwa [Real.mul_rpow (by positivity) (by positivity), Real.pow_rpow_inv_natCast (abs_nonneg _) hq,
      Real.pow_rpow_inv_natCast hA hq] at h4
  have hlim : Tendsto (fun q : ℕ ↦ A * (VM / VB) ^ ((q : ℝ)⁻¹)) atTop (𝓝 (A * 1)) := by
    refine tendsto_const_nhds.mul ?_
    have h := (Real.continuousAt_const_rpow (a := VM / VB) (b := 0) (div_pos hVM hVB).ne').tendsto
    rw [Real.rpow_zero] at h
    exact h.comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rw [mul_one] at hlim
  exact ge_of_tendsto hlim ((eventually_ne_atTop 0).mono key)

private lemma polyFun_mem_polySpace_totalDegree (p : MvPolynomial (Fin m) ℝ) :
    polyFun M p ∈ polySpace M p.totalDegree :=
  Submodule.mem_map_of_mem ((MvPolynomial.mem_restrictTotalDegree _ _ _).2 le_rfl)

private lemma tangentialGradient_eq_zero_of_totalDegree (p : MvPolynomial (Fin m) ℝ)
    (hp : p.totalDegree = 0) : tangentialGradient M p = 0 := by
  funext x
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hp
  have : (fun y : Rn m ↦ MvPolynomial.eval (fun i ↦ y i) p) = fun _ ↦ p.coeff 0 := by
    funext y
    conv_lhs => rw [hp]
    simp
  simp [tangentialGradient, this]

/-- The Bernstein inequality in `L^∞(M)`. -/
private lemma bernsteinInequality_top (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) : BernsteinInequality n M ⊤ := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  have := isFiniteMeasure_vol hM hs
  obtain ⟨C, hC, hsup⟩ := exists_abs_sub_le_sup hM hs ha
  have := isOpenPosMeasure_vol hM hs
  refine ⟨(2 * C).toNNReal, fun p ↦ ?_⟩
  rcases Nat.eq_zero_or_pos p.totalDegree with hd | hd
  · simp [tangentialGradient_eq_zero_of_totalDegree p hd]
  have : (0 : ℝ) < p.totalDegree := by exact_mod_cast hd
  have hcont := continuous_polyFun (M := M) p
  have hfin : eLpNorm (polyFun M p) ⊤ (vol n M) ≠ ⊤ :=
    (hcont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).eLpNorm_ne_top
  set B := (eLpNorm (polyFun M p) ⊤ (vol n M)).toReal with hBdef
  have hB : ∀ x, |polyFun M p x| ≤ B := by
    have hae : ∀ᵐ x ∂vol n M, |polyFun M p x| ≤ B := by
      rw [eLpNorm_exponent_top hcont.aestronglyMeasurable] at hfin hBdef
      filter_upwards [eNorm_ae_le_eLpNormEssSup (polyFun M p) (vol n M)] with x hx
      have := ENNReal.toReal_mono hfin hx
      rwa [toReal_eNorm, Real.norm_eq_abs, ← hBdef] at this
    have hcl : IsClosed {x : M | |polyFun M p x| ≤ B} :=
      isClosed_le hcont.abs continuous_const
    intro x
    have : {x : M | |polyFun M p x| ≤ B} = univ := by
      rw [← hcl.closure_eq]
      exact (Measure.dense_of_ae hae).closure_eq
    exact this.ge (mem_univ x)
  have hgrad : ∀ y, ‖tangentialGradient M p y‖ ≤ 2 * C * p.totalDegree * B := by
    intro y
    have : 0 ≤ B := ENNReal.toReal_nonneg
    have := norm_tangentialGradient_le_of_lip hM hs p y (δ := 1 / (2 * p.totalDegree))
      (L := C * B * p.totalDegree) (by positivity) (by positivity) fun x hx ↦ by
        have h := hsup _ hd _ (polyFun_mem_polySpace_totalDegree p) B hB x y hx
        linarith
    linarith
  rw [eLpNorm_exponent_top (continuous_tangentialGradient hM hs p).aestronglyMeasurable]
  refine (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hgrad)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), hBdef,
    ENNReal.ofReal_toReal hfin, ENNReal.ofReal_natCast]
  rfl

/-- The Bernstein inequality in `L^q(M)`, `1 ≤ q < ∞`. -/
private lemma bernsteinInequality_of_ne_top (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ⊤) :
    BernsteinInequality n M q := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  have := isFiniteMeasure_vol hM hs
  obtain ⟨C, hC, hmaj⟩ := exists_isMajorant hM hs ha
  have hC0 : 0 < C := by linarith
  set r := q.toReal with hr
  have hr1 : 1 ≤ r := by
    have := ENNReal.toReal_mono hqt hq
    simpa using this
  have hr0 : 0 < r := by linarith
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  refine ⟨(2 * C).toNNReal, fun p ↦ ?_⟩
  rcases Nat.eq_zero_or_pos p.totalDegree with hd | hd
  · simp [tangentialGradient_eq_zero_of_totalDegree p hd]
  set k := p.totalDegree
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hd
  have hcont := continuous_polyFun (M := M) p
  obtain ⟨S, hS⟩ := hmaj k hd r hr1 _ (polyFun_mem_polySpace_totalDegree p)
  have hpt : ∀ y, ‖tangentialGradient M p y‖ ^ r ≤ (2 * k) ^ r * S y := by
    intro y
    have hS0 := hS.nonneg y
    have h := norm_tangentialGradient_le_of_lip hM hs p y (δ := 1 / (2 * k))
      (L := k * S y ^ r⁻¹) (by positivity) (by positivity) fun x hx ↦ by
        have hxk : dist x y ≤ 1 / k := hx.trans (by gcongr; linarith)
        have h := hS.diff x y y hxk (by rw [dist_self]; positivity)
        have h' := Real.rpow_le_rpow (by positivity) h (inv_nonneg.2 hr0.le)
        rw [Real.rpow_rpow_inv (abs_nonneg _) hr0.ne', Real.mul_rpow (by positivity) hS0,
          Real.rpow_rpow_inv (by positivity) hr0.ne'] at h'
        linarith
    have h' := Real.rpow_le_rpow (norm_nonneg _) (h.trans_eq (show
      2 * (k * S y ^ r⁻¹) = 2 * k * S y ^ r⁻¹ by ring)) hr0.le
    rwa [Real.mul_rpow (by positivity) (by positivity), Real.rpow_inv_rpow hS0 hr0.ne'] at h'
  have hfr : Integrable (fun y ↦ |polyFun M p y| ^ r) (vol n M) :=
    (hcont.abs.rpow_const fun _ ↦ Or.inr hr0.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmain : ∫⁻ y, ‖tangentialGradient M p y‖ₑ ^ r ∂vol n M ≤
      ENNReal.ofReal ((2 * C * k) ^ r) * ∫⁻ y, ‖polyFun M p y‖ₑ ^ r ∂vol n M := by
    have e1 : ∫⁻ y, ‖polyFun M p y‖ₑ ^ r ∂vol n M =
        ENNReal.ofReal (∫ y, |polyFun M p y| ^ r ∂vol n M) := by
      rw [ofReal_integral_eq_lintegral_ofReal hfr (Eventually.of_forall fun y ↦ by positivity)]
      refine lintegral_congr fun y ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le]
    calc ∫⁻ y, ‖tangentialGradient M p y‖ₑ ^ r ∂vol n M
        ≤ ∫⁻ y, ENNReal.ofReal ((2 * k) ^ r * S y) ∂vol n M := by
          refine lintegral_mono fun y ↦ ?_
          dsimp only
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le]
          exact ENNReal.ofReal_le_ofReal (hpt y)
      _ = ENNReal.ofReal ((2 * k) ^ r * ∫ y, S y ∂vol n M) := by
          rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
            (hS.integrable.const_mul _)
            (Eventually.of_forall fun y ↦ mul_nonneg (by positivity) (hS.nonneg y))]
      _ ≤ ENNReal.ofReal ((2 * C * k) ^ r * ∫ y, |polyFun M p y| ^ r ∂vol n M) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [show 2 * C * (k : ℝ) = 2 * k * C by ring,
            Real.mul_rpow (x := 2 * (k : ℝ)) (by positivity) hC0.le, mul_assoc]
          exact mul_le_mul_of_nonneg_left hS.integral_le (by positivity)
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity), e1]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt
      (continuous_tangentialGradient hM hs p).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt hcont.aestronglyMeasurable, ← hr]
  refine (ENNReal.rpow_le_rpow hmain (by positivity)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hr0.le, one_div,
    ENNReal.rpow_rpow_inv hr0.ne', ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast]
  rfl

/-- **Theorem 9**: the Bernstein inequality in `L^q(M)`, `1 ≤ q ≤ ∞`. -/
theorem theorem9 (hM : IsCompact M) (hs : IsSmoothSubmanifold n M) (ha : HasAlgebraicDimLE n M)
    {q : ℝ≥0∞} (hq : 1 ≤ q) : BernsteinInequality n M q := by
  by_cases hqt : q = ⊤
  · subst hqt
    exact bernsteinInequality_top hM hs ha
  · exact bernsteinInequality_of_ne_top hM hs ha hq hqt

end RealSampling
