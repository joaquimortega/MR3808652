/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Tube.TubeEstimate

/-!
# Majorants of polynomials on `M` at scale `1 / k`

A majorant of a polynomial `p` of degree at most `k` is a function `S` on `M`, with
`∫_M S ≤ C ^ q ∫_M |p| ^ q`, that controls the values and the differences of `p` at distances
`1 / k`. It is the consequence of Theorem 10 of M. Berman and J. Ortega-Cerdà (MR3805019) from
which the results of Sections 2.4 and 2.5 follow. For large `k` the majorant is `k ^ (2 n)` times
the sum, over finitely many charts, of the means of `|p| ^ q` in the polydiscs of radius `4 / k`;
for the finitely many small `k` it is a constant. See `blueprint/M08_Tube.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

/-- A projection of norm at most `1` does not increase the distances. -/
private theorem norm_proj_sub_le {P : Rn m →L[ℝ] Rn n} (hP : ‖P‖ ≤ 1) (x y a : Rn m) :
    ‖P (x - a) - P (y - a)‖ ≤ dist x y := by
  rw [← map_sub, sub_sub_sub_cancel_right]
  refine (P.le_of_opNorm_le hP _).trans_eq ?_
  rw [one_mul, ← dist_eq_norm]

/-- A uniform bound of `p` in all the charts gives a bound and a Lipschitz bound on `M`. -/
private theorem abs_eval_le_and_abs_sub_le {p : MvPolynomial (Fin m) ℝ} {ρ R' B : ℝ}
    (hR'0 : 0 < R') (hR'ρ : R' ≤ ρ) (hB : 0 ≤ B)
    (hchart : ∀ a ∈ M, ∃ (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m) (G : Cn n → Cn m),
      IsComplexChart M a ρ P g G ∧ ∀ z ∈ polydisc n R', ‖cEval p (G z)‖ ≤ B) (x y : M) :
    |polyFun M p x| ≤ B ∧ |polyFun M p x - polyFun M p y| ≤ 8 / R' * B * dist x y := by
  have hρ : 0 < ρ := hR'0.trans_le hR'ρ
  set e : Rn m → ℝ := fun y ↦ MvPolynomial.eval (fun i ↦ y i) p with he
  have h00 : (0 : Rn n) ∈ cube n ρ := fun i ↦ by simpa using hρ.le
  have h0R : (0 : Cn n) ∈ polydisc n R' := fun i ↦ by simpa using hR'0.le
  have hb : ∀ x : M, |e x| ≤ B := by
    intro x
    obtain ⟨P, g, G, hx, hbound⟩ := hchart x x.property
    have h1 := hbound 0 h0R
    rwa [← toCn_zero, hx.real 0 h00, hx.map_zero, cEval_toCn, Complex.norm_real,
      Real.norm_eq_abs] at h1
  refine ⟨hb x, ?_⟩
  change |e x - e y| ≤ 8 / R' * B * dist x y
  have hL : 0 ≤ 8 / R' * B := by positivity
  rcases le_or_gt (dist x y) (R' / 4) with h | h
  swap
  · have h5 : 2 ≤ 8 / R' * dist x y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hR'0]
      linarith
    calc |e x - e y| ≤ 2 * B := by linarith [abs_sub (e x) (e y), hb x, hb y]
      _ ≤ (8 / R' * dist x y) * B := mul_le_mul_of_nonneg_right h5 hB
      _ = 8 / R' * B * dist x y := by ring
  rcases eq_or_ne (x : Rn m) y with hxy | hxy
  · rw [← hxy, sub_self, abs_zero]
    exact mul_nonneg hL dist_nonneg
  have hd : 0 < dist x y := dist_pos.2 fun h ↦ hxy (congrArg Subtype.val h)
  have hdist : dist (y : Rn m) x ≤ R' / 4 := by rwa [dist_comm]
  obtain ⟨P, g, G, hx, hbound⟩ := hchart x x.property
  obtain ⟨hu, hgu⟩ := hx.toIsGraphChart.proj_mem_cube y.property
    (show R' / 4 ≤ ρ by linarith) hdist
  set u := P ((y : Rn m) - x)
  have huρ : u ∈ cube n ρ := fun i ↦ (hu i).trans (by linarith)
  have hun : ‖u‖ ≤ dist x y := by
    have h1 := norm_proj_sub_le hx.norm_le (y : Rn m) x x
    rw [sub_self, map_zero, sub_zero] at h1
    exact h1.trans_eq (dist_comm _ _)
  set F : Cn n → ℂ := fun z ↦ cEval p (G z) with hF
  have h1 := norm_sub_le_of_forall_polydisc (F := F) (u := 0) (u' := toCn u)
    (d := dist x y) (δ := R' / 2) (B := B) hd (by positivity)
    (fun j ↦ by
      simpa [toCn] using (PiLp.norm_apply_le u j).trans hun)
    (fun σ hσ w hw ↦ by
      have hwR : w ∈ polydisc n R' := by
        intro j
        have h2 := hw j
        simp only [PiLp.zero_apply, zero_add, sub_zero] at h2
        have h3 : ‖(σ : ℂ) * toCn u j‖ ≤ R' / 4 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.1]
          refine (mul_le_of_le_one_left (norm_nonneg _) hσ.2).trans ?_
          simpa [toCn] using hu j
        linarith [norm_le_norm_add_norm_sub' (w j) ((σ : ℂ) * toCn u j)]
      exact ⟨analyticAt_cEval (hx.analyticOnNhd w fun j ↦ (hwR j).trans hR'ρ) p,
        hbound w hwR⟩)
  have h2 : F (toCn u) = (e y : ℂ) := by
    simp only [hF, hx.real u huρ, hgu, cEval_toCn, he]
  have h3 : F 0 = (e x : ℂ) := by
    simp only [hF, ← toCn_zero, hx.real 0 h00, hx.map_zero, cEval_toCn, he]
  rw [h2, h3, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at h1
  refine h1.trans ?_
  have h4 : B * dist x y / (R' / 2) = 2 / R' * B * dist x y := by field_simp
  rw [h4]
  gcongr
  norm_num

/-- The integral on a ball of `M` of the integrals on the polydiscs about the parameters. -/
theorem setLIntegral_ball_openPolydisc_le {C₃ : ℝ≥0}
    (Hvol : ∀ (M : Set (Rn m)) (a : Rn m) (ρ : ℝ) (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m),
      IsGraphChart M a ρ P g → ∀ r ≤ ρ, ∀ F : Rn m → ℝ≥0∞, Measurable F →
        ∫⁻ y in {y : M | dist (y : Rn m) a ≤ r}, F y ∂vol n M ≤ C₃ * ∫⁻ u in cube n r, F (g u))
    {a : Rn m} {ρ : ℝ} {P : Rn m →L[ℝ] Rn n} {g : Rn n → Rn m} (hc : IsGraphChart M a ρ P g)
    {r δ : ℝ} (hr : r ≤ ρ) (hδ : 0 ≤ δ) {H : Cn n → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ y in {y : M | dist (y : Rn m) a ≤ r},
        (∫⁻ w in openPolydisc (toCn (P ((y : Rn m) - a))) δ, H w) ∂vol n M ≤
      C₃ * (ENNReal.ofReal ((2 * δ) ^ n) *
        ∫⁻ w in {w : Cn n | ∀ j, |(w j).re| < r + δ ∧ |(w j).im| < δ}, H w) := by
  set Φ : Rn m → ℝ≥0∞ := fun y ↦ ∫⁻ w in openPolydisc (toCn (P (y - a))) δ, H w with hΦ
  have hΦm : Measurable Φ :=
    (measurable_lintegral_openPolydisc δ hH).comp
      (P.continuous.comp (continuous_id.sub continuous_const)).measurable
  refine (Hvol M a ρ P g hc r hr Φ hΦm).trans (mul_le_mul_right ?_ _)
  have h2 : ∫⁻ u in cube n r, Φ (g u) =
      ∫⁻ u in cube n r, ∫⁻ w in openPolydisc (toCn u) δ, H w := by
    refine setLIntegral_congr_fun (measurableSet_cube n r) fun u hu ↦ ?_
    simp only [hΦ, hc.proj u fun i ↦ (hu i).trans hr]
  rw [h2]
  exact lintegral_cube_le r hδ hH

/-- `S` is a majorant of `|f| ^ q` at scale `1 / k`: it controls the values of `f` and its
differences in the balls of radius `1 / k`. -/
structure IsMajorant (n : ℕ) (M : Set (Rn m)) (k : ℕ) (q C : ℝ) (f S : M → ℝ) : Prop where
  measurable : Measurable S
  nonneg : ∀ y, 0 ≤ S y
  integrable : Integrable S (vol n M)
  integral_le : ∫ y, S y ∂vol n M ≤ C ^ q * ∫ y, |f y| ^ q ∂vol n M
  value : ∀ x y, dist x y ≤ 1 / k → |f x| ^ q ≤ S y
  diff : ∀ x x' y, dist x y ≤ 1 / k → dist x' y ≤ 1 / k →
    |f x - f x'| ^ q ≤ (k * dist x x') ^ q * S y

/-- The integral on a chart of the local means of `‖p‖ ^ q`, in terms of the tube estimate. -/
private theorem setLIntegral_ball_polyWeight_le {C₃ : ℝ≥0}
    (Hvol : ∀ (M : Set (Rn m)) (a : Rn m) (ρ : ℝ) (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m),
      IsGraphChart M a ρ P g → ∀ r ≤ ρ, ∀ F : Rn m → ℝ≥0∞, Measurable F →
        ∫⁻ y in {y : M | dist (y : Rn m) a ≤ r}, F y ∂vol n M ≤ C₃ * ∫⁻ u in cube n r, F (g u))
    {a : Rn m} {ρ : ℝ} {P : Rn m →L[ℝ] Rn n} {g : Rn n → Rn m} (hc : IsGraphChart M a ρ P g)
    {R q A : ℝ} (hR : 0 < R) (hRρ : R ≤ ρ) (hq : 0 ≤ q) {F : Cn n → ℂ}
    (hF : AnalyticOnNhd ℂ F (polydisc n R)) {k : ℕ} (hk : (4 : ℝ) / k ≤ R / 8)
    (hA : ∫ w in tube n R 4 k, ‖F w‖ ^ q ≤ A) :
    ∫⁻ y in {y : M | dist (y : Rn m) a ≤ R / 16},
        (∫⁻ w in openPolydisc (toCn (P ((y : Rn m) - a))) (4 / k), polyWeight R q F w) ∂vol n M ≤
      ENNReal.ofReal (C₃ * ((8 / k) ^ n * A)) := by
  have hδ : (0 : ℝ) ≤ 4 / k := by positivity
  refine (setLIntegral_ball_openPolydisc_le Hvol hc (by linarith) hδ
    (measurable_polyWeight hq hF)).trans ?_
  have h4 : {w : Cn n | ∀ j, |(w j).re| < R / 16 + 4 / k ∧ |(w j).im| < 4 / k} ⊆
      tube n R 4 k := fun w hw j ↦
    ⟨(hw j).1.trans_le (by linarith), (hw j).2.trans_le (by linarith), (hw j).2⟩
  have htube : tube n R 4 k ⊆ polydisc n R := tube_subset_polydisc le_rfl k
  have h5 : ∫⁻ w in tube n R 4 k, polyWeight R q F w =
      ENNReal.ofReal (∫ w in tube n R 4 k, ‖F w‖ ^ q) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (((hF.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hq).integrableOn_compact
        (isCompact_polydisc n R)).mono_set htube) (Eventually.of_forall fun _ ↦ by positivity)]
    refine setLIntegral_congr_fun (measurableSet_tube _ _ _) fun w hw ↦ ?_
    simp only [polyWeight, indicator_of_mem (htube hw)]
  rw [ENNReal.ofReal_mul C₃.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (8 / k) ^ n),
    show (2 : ℝ) * (4 / k) = 8 / k by ring]
  exact mul_le_mul_right (mul_le_mul_right
    ((lintegral_mono_set h4).trans (h5.trans_le (ENNReal.ofReal_le_ofReal hA))) _) _

/-- The mean of `‖F‖ ^ q` (up to the factor `k ^ (2 n)`) on the polydisc of radius `4 / k` about
the parameter of a point of `M` close to the centre `a` of a chart, and `0` far from `a`. -/
private def chartMean (M : Set (Rn m)) (R q : ℝ) (k : ℕ) (F : Cn n → ℂ) (P : Rn m →L[ℝ] Rn n)
    (a : Rn m) : M → ℝ :=
  {y : M | dist (y : Rn m) a ≤ R / 16}.indicator fun y ↦
    (∫⁻ w in openPolydisc (toCn (P ((y : Rn m) - a))) (4 / k), polyWeight R q F w).toReal

private theorem chartMean_nonneg (R q : ℝ) (k : ℕ) (F : Cn n → ℂ) (P : Rn m →L[ℝ] Rn n)
    (a : Rn m) (y : M) : 0 ≤ chartMean M R q k F P a y :=
  indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) y

private theorem isClosed_setOf_dist_le (a : Rn m) (r : ℝ) :
    IsClosed {y : M | dist (y : Rn m) a ≤ r} :=
  isClosed_le (continuous_subtypeVal.dist continuous_const) continuous_const

private theorem measurable_chartMean {R q : ℝ} (hq : 0 ≤ q) (k : ℕ) {F : Cn n → ℂ}
    (hF : AnalyticOnNhd ℂ F (polydisc n R)) (P : Rn m →L[ℝ] Rn n) (a : Rn m) :
    Measurable (chartMean M R q k F P a) :=
  ((measurable_lintegral_openPolydisc _ (measurable_polyWeight hq hF)).comp
    (P.continuous.comp (continuous_subtypeVal.sub continuous_const)).measurable
    ).ennreal_toReal.indicator (isClosed_setOf_dist_le a _).measurableSet

/-- The integral of the local mean on a chart, in terms of the tube estimate. -/
private theorem lintegral_chartMean_le {C₃ : ℝ≥0}
    (Hvol : ∀ (M : Set (Rn m)) (a : Rn m) (ρ : ℝ) (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m),
      IsGraphChart M a ρ P g → ∀ r ≤ ρ, ∀ F : Rn m → ℝ≥0∞, Measurable F →
        ∫⁻ y in {y : M | dist (y : Rn m) a ≤ r}, F y ∂vol n M ≤ C₃ * ∫⁻ u in cube n r, F (g u))
    {a : Rn m} {ρ : ℝ} {P : Rn m →L[ℝ] Rn n} {g : Rn n → Rn m} (hc : IsGraphChart M a ρ P g)
    {R q A : ℝ} (hR : 0 < R) (hRρ : R ≤ ρ) (hq : 0 ≤ q) {F : Cn n → ℂ}
    (hF : AnalyticOnNhd ℂ F (polydisc n R)) {k : ℕ} (hk : (4 : ℝ) / k ≤ R / 8)
    (hA : ∫ w in tube n R 4 k, ‖F w‖ ^ q ≤ A) :
    ∫⁻ y, ENNReal.ofReal (chartMean M R q k F P a y) ∂vol n M ≤
      ENNReal.ofReal (C₃ * ((8 / k) ^ n * A)) := by
  have h1 : ∫⁻ y, ENNReal.ofReal (chartMean M R q k F P a y) ∂vol n M =
      ∫⁻ y in {y : M | dist (y : Rn m) a ≤ R / 16},
        (∫⁻ w in openPolydisc (toCn (P ((y : Rn m) - a))) (4 / k), polyWeight R q F w)
          ∂vol n M := by
    rw [← lintegral_indicator (isClosed_setOf_dist_le a _).measurableSet]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ {y : M | dist (y : Rn m) a ≤ R / 16}
    · simp only [chartMean, indicator_of_mem hy,
        ENNReal.ofReal_toReal (lintegral_openPolydisc_polyWeight_ne_top hq hF _ _)]
    · simp only [chartMean, indicator_of_notMem hy, ENNReal.ofReal_zero]
  rw [h1]
  exact setLIntegral_ball_polyWeight_le Hvol hc hR hRρ hq hF hk hA

/-- The integral of `k ^ (2 n)` times the sum of the local means over finitely many charts. -/
private theorem lintegral_sum_chartMean_le {C₃ : ℝ≥0} {ι : Type*} [Fintype ι] {k : ℕ} (hk : 1 ≤ k)
    {q C₁ C J : ℝ} (hq : 1 ≤ q) (hC₁ : 0 ≤ C₁) (hJ0 : 0 ≤ J)
    (hC : max 1 (Fintype.card ι * C₃ * 8 ^ n : ℝ) * C₁ ≤ C) {T : ι → M → ℝ}
    (hTm : ∀ a, Measurable (T a)) (hT0 : ∀ a y, 0 ≤ T a y)
    (hTint : ∀ a, ∫⁻ y, ENNReal.ofReal (T a y) ∂vol n M ≤
      ENNReal.ofReal (C₃ * ((8 / k) ^ n * (C₁ ^ q * ((k : ℝ) ^ n)⁻¹ * J)))) :
    ∫⁻ y, ENNReal.ofReal ((k : ℝ) ^ (2 * n) * ∑ a, T a y) ∂vol n M ≤
      ENNReal.ofReal (C ^ q * J) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  set N : ℝ := max 1 (Fintype.card ι * C₃ * 8 ^ n)
  have hN1 : 1 ≤ N := le_max_left _ _
  have h1 : ∫⁻ y, ENNReal.ofReal ((k : ℝ) ^ (2 * n) * ∑ a, T a y) ∂vol n M =
      ENNReal.ofReal ((k : ℝ) ^ (2 * n)) * ∑ a, ∫⁻ y, ENNReal.ofReal (T a y) ∂vol n M := by
    rw [← lintegral_finsetSum _ fun a _ ↦ (hTm a).ennreal_ofReal,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y ↦ ?_
    rw [ENNReal.ofReal_mul (pow_nonneg hk0.le _),
      ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hT0 a y]
  have h2 : (k : ℝ) ^ (2 * n) *
        (Fintype.card ι * (C₃ * ((8 / k) ^ n * (C₁ ^ q * ((k : ℝ) ^ n)⁻¹ * J)))) =
      (Fintype.card ι * C₃ * 8 ^ n) * (C₁ ^ q * J) := by
    rw [two_mul, pow_add, div_pow]
    field_simp
  have h3 : (Fintype.card ι * C₃ * 8 ^ n) * (C₁ ^ q * J) ≤ C ^ q * J := by
    have hN0 : 0 ≤ N := zero_le_one.trans hN1
    have h4 : (Fintype.card ι * C₃ * 8 ^ n : ℝ) ≤ N ^ q :=
      (le_max_right _ _).trans (Real.self_le_rpow_of_one_le hN1 hq)
    refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans ?_
    rw [← mul_assoc, ← Real.mul_rpow hN0 hC₁]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (mul_nonneg hN0 hC₁) hC hq0) hJ0
  rw [h1]
  refine (mul_le_mul_right (Finset.sum_le_card_nsmul _ _ _ fun a _ ↦ hTint a) _).trans ?_
  rw [Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (pow_nonneg hk0.le _), h2]
  exact ENNReal.ofReal_le_ofReal h3

/-- The parameters of the points of `M` at distance at most `1 / k` from a point `y` close to the
centre of a chart are close to the parameter of `y`, and `p ∘ G` takes there the values of `p`. -/
private theorem near_param {a : Rn m} {ρ R : ℝ} {P : Rn m →L[ℝ] Rn n} {g : Rn n → Rn m}
    {G : Cn n → Cn m} (hc : IsComplexChart M a ρ P g G) (hR0 : 0 < R) (hRρ : R ≤ ρ) {k : ℕ}
    (hk32 : 1 / (k : ℝ) ≤ R / 32) (p : MvPolynomial (Fin m) ℝ) {x y : M}
    (hy : dist (y : Rn m) a ≤ R / 16) (hxy : dist x y ≤ 1 / k) :
    (∀ j, ‖toCn (P ((x : Rn m) - a)) j - toCn (P ((y : Rn m) - a)) j‖ ≤ 1 / k) ∧
      cEval p (G (toCn (P ((x : Rn m) - a)))) = (polyFun M p x : ℂ) := by
  refine ⟨fun j ↦ (norm_toCn_apply_sub_le _ _ j).trans
    ((norm_proj_sub_le hc.norm_le _ _ _).trans hxy), ?_⟩
  have hxa : dist (x : Rn m) a ≤ R / 8 := by
    have h1 : dist (x : Rn m) y ≤ 1 / k := hxy
    linarith [dist_triangle (x : Rn m) y a]
  obtain ⟨hu, hgu⟩ := hc.toIsGraphChart.proj_mem_cube x.property (show R / 8 ≤ ρ by linarith) hxa
  have huρ : P ((x : Rn m) - a) ∈ cube n ρ := fun j ↦ (hu j).trans (by linarith)
  rw [hc.real _ huρ, hgu, cEval_toCn]
  rfl

/-- The values of `p ∘ G` about the parameter of a point of `M` are bounded by the local mean. -/
private theorem analyticAt_and_norm_rpow_le_chartMean {a : Rn m} {ρ R q : ℝ}
    {P : Rn m →L[ℝ] Rn n} {g : Rn n → Rn m} (hc : IsGraphChart M a ρ P g) (hRρ : R ≤ ρ)
    (hR0 : 0 < R) (hq : 0 ≤ q) {F : Cn n → ℂ} (hF : AnalyticOnNhd ℂ F (polydisc n R)) {k : ℕ}
    (hk : 1 ≤ k) (hk32 : 1 / (k : ℝ) ≤ R / 32) {y : M} (hy : dist (y : Rn m) a ≤ R / 16)
    {w : Cn n} (hw : ∀ j, ‖w j - toCn (P ((y : Rn m) - a)) j‖ ≤ 2 * (1 / k)) :
    AnalyticAt ℂ F w ∧ ‖F w‖ ^ q ≤ (k : ℝ) ^ (2 * n) * chartMean M R q k F P a y := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨hv, -⟩ := hc.proj_mem_cube y.property (show R / 16 ≤ ρ by linarith) hy
  have hvj : ∀ j, ‖toCn (P ((y : Rn m) - a)) j‖ ≤ R / 16 := fun j ↦ by
    rw [show toCn (P ((y : Rn m) - a)) j = ((P ((y : Rn m) - a) j : ℝ) : ℂ) from rfl,
      Complex.norm_real]
    exact hv j
  have h := analyticAt_and_norm_rpow_le_of_near hq hF hk0 hk32 hvj hw
  rwa [chartMean, indicator_of_mem (show y ∈ {y : M | dist (y : Rn m) a ≤ R / 16} from hy)]

/-- A bound `‖F w‖ ^ q ≤ S` in the polydisc of radius `2 / k` about `c` controls the values and,
by Cauchy's estimate, the differences of `F` at the points at distance `1 / k` from `c`. -/
private theorem norm_rpow_le_and_norm_sub_rpow_le {F : Cn n → ℂ} {c u u' : Cn n} {k q S d : ℝ}
    (hk : 0 < k) (hq : 0 < q) (hS : 0 ≤ S) (hd : 0 < d)
    (hw : ∀ w : Cn n, (∀ j, ‖w j - c j‖ ≤ 2 * (1 / k)) → AnalyticAt ℂ F w ∧ ‖F w‖ ^ q ≤ S)
    (hu : ∀ j, ‖u j - c j‖ ≤ 1 / k) (hu' : ∀ j, ‖u' j - c j‖ ≤ 1 / k)
    (huu : ∀ j, ‖u' j - u j‖ ≤ d) : ‖F u' - F u‖ ^ q ≤ (k * d) ^ q * S := by
  have hδ : 0 < 1 / k := by positivity
  set B : ℝ := S ^ q⁻¹
  have hB0 : 0 ≤ B := Real.rpow_nonneg hS _
  have hBq : B ^ q = S := Real.rpow_inv_rpow hS hq.ne'
  have h1 := norm_sub_le_of_forall_polydisc (F := F) (u := u) (u' := u')
    (d := d) (δ := 1 / k) (B := B) hd hδ huu fun σ hσ w hww ↦ by
      have h2 : ∀ j, ‖w j - c j‖ ≤ 2 * (1 / k) := by
        intro j
        have h3 := (convex_closedBall (c j) (1 / k)).add_smul_sub_mem
          (mem_closedBall_iff_norm.2 (hu j)) (mem_closedBall_iff_norm.2 (hu' j)) hσ
        rw [mem_closedBall_iff_norm, Complex.real_smul] at h3
        linarith [norm_sub_le_norm_sub_add_norm_sub (w j) (u j + σ * (u' j - u j)) (c j), hww j]
      obtain ⟨h3, h4⟩ := hw w h2
      refine ⟨h3, ?_⟩
      rw [← hBq] at h4
      exact (Real.rpow_le_rpow_iff (norm_nonneg _) hB0 hq).1 h4
  have h4 : B * d / (1 / k) = (k * d) * B := by field_simp
  rw [h4] at h1
  refine (Real.rpow_le_rpow (norm_nonneg _) h1 hq.le).trans_eq ?_
  rw [Real.mul_rpow (mul_nonneg hk.le hd.le) hB0, hBq]

/-- Existence of majorants for `1 / k` small with respect to the size of the charts. -/
private theorem exists_isMajorant_of_le {C₃ : ℝ≥0}
    (Hvol : ∀ (M : Set (Rn m)) (a : Rn m) (ρ : ℝ) (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m),
      IsGraphChart M a ρ P g → ∀ r ≤ ρ, ∀ F : Rn m → ℝ≥0∞, Measurable F →
        ∫⁻ y in {y : M | dist (y : Rn m) a ≤ r}, F y ∂vol n M ≤ C₃ * ∫⁻ u in cube n r, F (g u))
    {ρ R C₁ C q : ℝ} {k : ℕ} {p : MvPolynomial (Fin m) ℝ} (hR0 : 0 < R) (hRρ : R ≤ ρ)
    (hC₁ : 1 ≤ C₁)
    (Htube : ∀ (a : Rn m) (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m) (G : Cn n → Cn m),
      IsComplexChart M a ρ P g G → ∫ z in tube n R 4 k, ‖cEval p (G z)‖ ^ q ≤
        C₁ ^ q * ((k : ℝ) ^ n)⁻¹ * ∫ x, |polyFun M p x| ^ q ∂vol n M)
    (s : Finset (Rn m)) (P : Rn m → Rn m →L[ℝ] Rn n) (g : Rn m → Rn n → Rn m)
    (G : Rn m → Cn n → Cn m) (hsG : ∀ a ∈ s, IsComplexChart M a ρ (P a) (g a) (G a))
    (hcov : ∀ y ∈ M, ∃ a ∈ s, dist y a ≤ R / 16)
    (hk : 1 ≤ k) (hk32 : 1 / (k : ℝ) ≤ R / 32) (hq : 1 ≤ q)
    (hC : max 1 (s.card * C₃ * 8 ^ n : ℝ) * C₁ ≤ C) :
    ∃ S : M → ℝ, IsMajorant n M k q C (polyFun M p) S := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h4k : (4 : ℝ) / k = 4 * (1 / k) := by ring
  have hC1 : 1 ≤ C := (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hC₁).trans hC
  set J := ∫ x, |polyFun M p x| ^ q ∂vol n M
  have hJ0 : 0 ≤ J := integral_nonneg fun _ ↦ by positivity
  -- the charts at the points of `s`
  have hc : ∀ a : s, IsComplexChart M a ρ (P a) (g a) (G a) := fun a ↦ hsG a a.property
  set F : s → Cn n → ℂ := fun a z ↦ cEval p (G a z)
  have hRsub : polydisc n R ⊆ polydisc n ρ := fun z hz i ↦ (hz i).trans hRρ
  have hFa : ∀ a, AnalyticOnNhd ℂ (F a) (polydisc n R) := fun a z hz ↦
    analyticAt_cEval ((hc a).analyticOnNhd z (hRsub hz)) p
  set T : s → M → ℝ := fun a ↦ chartMean M R q k (F a) (P a) a
  set S : M → ℝ := fun y ↦ (k : ℝ) ^ (2 * n) * ∑ a, T a y
  have hTm : ∀ a, Measurable (T a) := fun a ↦ measurable_chartMean hq0.le k (hFa a) (P a) a
  have hT0 : ∀ a y, 0 ≤ T a y := fun a y ↦ chartMean_nonneg _ _ _ _ _ _ y
  have hSm : Measurable S := (Finset.measurable_fun_sum _ fun a _ ↦ hTm a).const_mul _
  have hS0 : ∀ y, 0 ≤ S y := fun y ↦
    mul_nonneg (pow_nonneg hk0.le _) (Finset.sum_nonneg fun a _ ↦ hT0 a y)
  -- the integral of the majorant
  have hSint : ∫⁻ y, ENNReal.ofReal (S y) ∂vol n M ≤ ENNReal.ofReal (C ^ q * J) :=
    lintegral_sum_chartMean_le hk hq (zero_le_one.trans hC₁) hJ0
      (by rwa [Fintype.card_coe]) hTm hT0 fun a ↦
        lintegral_chartMean_le Hvol (hc a).toIsGraphChart hR0 hRρ hq0.le (hFa a)
          (by rw [h4k]; linarith) (Htube _ _ _ _ (hc a))
  have hSi : Integrable S (vol n M) :=
    (lintegral_ofReal_ne_top_iff_integrable hSm.aestronglyMeasurable
      (Eventually.of_forall hS0)).1 (hSint.trans_lt ENNReal.ofReal_lt_top).ne
  have hSle : ∫ y, S y ∂vol n M ≤ C ^ q * J := by
    rw [← ofReal_integral_eq_lintegral_ofReal hSi (Eventually.of_forall hS0),
      ENNReal.ofReal_le_ofReal_iff] at hSint
    · exact hSint
    · exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hC1) _) hJ0
  -- the local estimates at a point `y`
  have hlocal : ∀ y : M, ∃ a : s, dist (y : Rn m) a ≤ R / 16 ∧
      ∀ w : Cn n, (∀ j, ‖w j - toCn (P a ((y : Rn m) - a)) j‖ ≤ 2 * (1 / k)) →
        AnalyticAt ℂ (F a) w ∧ ‖F a w‖ ^ q ≤ S y := by
    intro y
    obtain ⟨a₀, has, hya⟩ := hcov y y.property
    refine ⟨⟨a₀, has⟩, hya, fun w hw ↦ ?_⟩
    obtain ⟨h1, h2⟩ := analyticAt_and_norm_rpow_le_chartMean (hc ⟨a₀, has⟩).toIsGraphChart hRρ
      hR0 hq0.le (hFa _) hk hk32 hya hw
    refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hk0.le _))⟩
    exact Finset.single_le_sum (f := fun a ↦ T a y) (fun a _ ↦ hT0 a y) (Finset.mem_univ _)
  refine ⟨S, hSm, hS0, hSi, hSle, fun x y hxy ↦ ?_, fun x x' y hxy hx'y ↦ ?_⟩
  · obtain ⟨a, hya, hw⟩ := hlocal y
    obtain ⟨hu1, hu3⟩ := near_param (hc a) hR0 hRρ hk32 p hya hxy
    have h1 := (hw _ fun j ↦ (hu1 j).trans
      (le_mul_of_one_le_left (by positivity) one_le_two)).2
    change ‖cEval p (G a (toCn (P a ((x : Rn m) - a))))‖ ^ q ≤ S y at h1
    rwa [hu3, Complex.norm_real, Real.norm_eq_abs] at h1
  · obtain ⟨a, hya, hw⟩ := hlocal y
    obtain ⟨hu1, hu3⟩ := near_param (hc a) hR0 hRρ hk32 p hya hxy
    obtain ⟨hu'1, hu'3⟩ := near_param (hc a) hR0 hRρ hk32 p hya hx'y
    rcases eq_or_ne (x : Rn m) x' with hxx | hxx
    · rw [Subtype.val_injective hxx, sub_self, abs_zero, Real.zero_rpow hq0.ne']
      exact mul_nonneg (Real.rpow_nonneg (mul_nonneg hk0.le dist_nonneg) _) (hS0 y)
    have hd : 0 < dist x x' := dist_pos.2 fun h ↦ hxx (congrArg Subtype.val h)
    have h1 := norm_rpow_le_and_norm_sub_rpow_le (F := F a) hk0 hq0 (hS0 y) hd hw hu1 hu'1
      fun j ↦ (norm_toCn_apply_sub_le _ _ j).trans <|
        (norm_proj_sub_le (hc a).norm_le _ _ _).trans_eq (dist_comm _ _)
    change ‖cEval p (G a (toCn (P a ((x' : Rn m) - a)))) -
      cEval p (G a (toCn (P a ((x : Rn m) - a))))‖ ^ q ≤ (k * dist x x') ^ q * S y at h1
    rwa [hu3, hu'3, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at h1

/-- A polynomial with a uniform Lipschitz bound has a constant majorant. -/
private theorem exists_isMajorant_const (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    {p : MvPolynomial (Fin m) ℝ} {k : ℕ} (hk : 1 ≤ k) {q E V C : ℝ} (hq : 1 ≤ q) (hE1 : 1 ≤ E)
    (hV1 : 1 ≤ V) (hVM : (vol n M).real univ ≤ V) (hC : V * E * V ≤ C)
    (hpoint : ∀ x : M, |polyFun M p x| ≤ E * ∫ x, |polyFun M p x| ∂vol n M ∧
      ∀ x' : M, |polyFun M p x - polyFun M p x'| ≤
        E * (∫ x, |polyFun M p x| ∂vol n M) * dist x x') :
    ∃ S : M → ℝ, IsMajorant n M k q C (polyFun M p) S := by
  have : IsFiniteMeasure (vol n M) := isFiniteMeasure_vol hM hs
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hint : ∀ f : M → ℝ, Continuous f → Integrable f (vol n M) := fun f hf ↦
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpq : Continuous fun x : M ↦ |polyFun M p x| ^ q :=
    (continuous_polyFun p).abs.rpow_const fun _ ↦ Or.inr hq0.le
  have hIq := rpow_integral_abs_le hq (hint _ (continuous_polyFun p).abs) (hint _ hpq)
  have hVM' : max 1 ((vol n M).real univ) ≤ V := max_le hV1 hVM
  generalize hI : ∫ x, |polyFun M p x| ∂vol n M = I at hpoint hIq
  have hI0 : 0 ≤ I := hI ▸ integral_nonneg fun _ ↦ abs_nonneg _
  have hE0 : 0 ≤ E := zero_le_one.trans hE1
  have hV0 : 0 ≤ V := zero_le_one.trans hV1
  have hEI : 0 ≤ E * I := mul_nonneg hE0 hI0
  have hJ0 : 0 ≤ ∫ x, |polyFun M p x| ^ q ∂vol n M := integral_nonneg fun _ ↦ by positivity
  refine ⟨fun _ ↦ (E * I) ^ q, measurable_const, fun _ ↦ Real.rpow_nonneg hEI _,
    integrable_const _, ?_, fun x y _ ↦ ?_, fun x x' y _ _ ↦ ?_⟩
  · have hVq : V ≤ V ^ q := Real.self_le_rpow_of_one_le hV1 hq
    have hIq' : I ^ q ≤ V ^ q * ∫ x, |polyFun M p x| ^ q ∂vol n M :=
      hIq.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (le_max_of_le_left zero_le_one) hVM' hq0.le) hJ0)
    rw [integral_const, smul_eq_mul, Real.mul_rpow hE0 hI0]
    calc (vol n M).real univ * (E ^ q * I ^ q)
        ≤ V ^ q * (E ^ q * (V ^ q * ∫ x, |polyFun M p x| ^ q ∂vol n M)) :=
          mul_le_mul (hVM.trans hVq) (mul_le_mul_of_nonneg_left hIq' (by positivity))
            (by positivity) (by positivity)
      _ = (V * E * V) ^ q * ∫ x, |polyFun M p x| ^ q ∂vol n M := by
        rw [Real.mul_rpow (mul_nonneg hV0 hE0) hV0, Real.mul_rpow hV0 hE0]
        ring
      _ ≤ C ^ q * ∫ x, |polyFun M p x| ^ q ∂vol n M := by
        refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ?_ hC hq0.le) hJ0
        positivity
  · exact Real.rpow_le_rpow (abs_nonneg _) (hpoint x).1 hq0.le
  · have h1 : |polyFun M p x - polyFun M p x'| ≤ k * dist x x' * (E * I) := by
      refine ((hpoint x).2 x').trans ?_
      rw [mul_comm (E * I)]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left dist_nonneg hk1) hEI
    rw [← Real.mul_rpow (mul_nonneg hk0.le dist_nonneg) hEI]
    exact Real.rpow_le_rpow (abs_nonneg _) h1 hq0.le

/-- **Existence of majorants.** The constant depends only on `M`. -/
theorem exists_isMajorant (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∀ q : ℝ, 1 ≤ q → ∀ f ∈ polySpace M k,
      ∃ S : M → ℝ, IsMajorant n M k q C f S := by
  obtain ⟨ρ, hρ, hρ1, hchart⟩ := exists_complexChart hM hs ha
  obtain ⟨θ, hθ0, hθ1, H1⟩ := exists_setIntegral_tube_chart_le hM hs ha
  obtain ⟨θ', hθ'0, hθ'1, H2⟩ := exists_norm_chart_le hM hs ha
  obtain ⟨C₁, hC₁, Htube⟩ := H1 ρ hρ 4 (by norm_num)
  obtain ⟨C₂, hC₂, Hbw⟩ := H2 ρ hρ
  obtain ⟨C₃, Hvol⟩ := exists_lintegral_le_chart m n
  have : IsFiniteMeasure (vol n M) := isFiniteMeasure_vol hM hs
  obtain ⟨V, hV1, hVM⟩ : ∃ V : ℝ, 1 ≤ V ∧ (vol n M).real univ ≤ V :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = θ * ρ := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R' : ℝ, R' = θ' * ρ := ⟨_, rfl⟩
  have hR0 : 0 < R := hR ▸ mul_pos hθ0 hρ
  have hR'0 : 0 < R' := hR' ▸ mul_pos hθ'0 hρ
  have hRρ : R ≤ ρ := hR ▸ mul_le_of_le_one_left hρ.le hθ1.le
  have hR'ρ : R' ≤ ρ := hR' ▸ mul_le_of_le_one_left hρ.le hθ'1.le
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, k₀ = ⌈32 / R⌉₊ := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 8 / R' * C₂ ^ k₀ := ⟨_, rfl⟩
  have hL1 : 1 ≤ 8 / R' := by
    rw [le_div_iff₀ hR'0]
    linarith
  have hE1 : 1 ≤ E := hE ▸ one_le_mul_of_one_le_of_one_le hL1 (one_le_pow₀ hC₂)
  -- finitely many charts
  obtain ⟨t, htM, htfin, htc⟩ := finite_cover_balls_of_compact hM (e := R / 16) (by positivity)
  obtain ⟨s, hs'⟩ : ∃ s : Finset (Rn m), s = htfin.toFinset := ⟨_, rfl⟩
  have hsM : ∀ a ∈ s, a ∈ M := fun a ha' ↦ htM (htfin.mem_toFinset.1 (hs' ▸ ha'))
  choose! P g G hG using hchart
  obtain ⟨C, hCs, hCl⟩ : ∃ C : ℝ, V * E * V ≤ C ∧ max 1 (s.card * C₃ * 8 ^ n : ℝ) * C₁ ≤ C :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hC1 : 1 ≤ C := (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hC₁).trans hCl
  refine ⟨C, hC1, fun k hk q hq f hf ↦ ?_⟩
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hf
  rw [MvPolynomial.mem_restrictTotalDegree] at hp
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ x, |polyFun M p x| ∂vol n M := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := hI ▸ integral_nonneg fun _ ↦ abs_nonneg _
  by_cases hkk : k < k₀
  · -- small degrees: the majorant is constant
    have hpoint : ∀ x : M, |polyFun M p x| ≤ E * I ∧ ∀ x' : M,
        |polyFun M p x - polyFun M p x'| ≤ E * I * dist x x' := by
      have hCk : C₂ ^ k * I ≤ C₂ ^ k₀ * I :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC₂ hkk.le) hI0
      have hall : ∀ a ∈ M, ∃ (Pa : Rn m →L[ℝ] Rn n) (ga : Rn n → Rn m) (Ga : Cn n → Cn m),
          IsComplexChart M a ρ Pa ga Ga ∧
            ∀ z ∈ polydisc n R', ‖cEval p (Ga z)‖ ≤ C₂ ^ k₀ * I := by
        intro a ha'
        refine ⟨P a, g a, G a, hG a ha', fun z hz ↦ ?_⟩
        have hz' : z ∈ polydisc n (θ' * ρ) := by rwa [← hR']
        have h1 := Hbw _ _ _ _ (hG a ha') k hk p hp z hz'
        rw [← hI] at h1
        exact h1.trans hCk
      have h := abs_eval_le_and_abs_sub_le (p := p) (B := C₂ ^ k₀ * I) hR'0 hR'ρ
        (mul_nonneg (pow_nonneg (zero_le_one.trans hC₂) _) hI0) hall
      intro x
      have h1 : C₂ ^ k₀ * I ≤ E * I := hE ▸ mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hC₂) _) hL1) hI0
      refine ⟨(h x x).1.trans h1, fun x' ↦ (h x x').2.trans_eq ?_⟩
      rw [hE]
      ring
    exact exists_isMajorant_const hM hs hk hq hE1 hV1 hVM
      hCs (hI ▸ hpoint)
  -- large degrees
  push Not at hkk
  have hk32 : 1 / (k : ℝ) ≤ R / 32 := by
    have h1 : 32 / R ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk₀ ▸ hkk)
    rw [div_le_iff₀ hR0] at h1
    rw [div_le_div_iff₀ hk0 (by norm_num)]
    linarith
  refine exists_isMajorant_of_le Hvol hR0 hRρ hC₁ (fun a P g G hc ↦ by
    rw [hR]; exact Htube a P g G hc k hk p hp q hq)
    s P g G (fun a ha' ↦ hG a (hsM a ha')) (fun y hy ↦ ?_) hk hk32 hq
    hCl
  obtain ⟨a, hat, hya⟩ : ∃ a ∈ t, y ∈ ball a (R / 16) := by simpa using htc hy
  exact ⟨a, hs' ▸ htfin.mem_toFinset.2 hat, (mem_ball.1 hya).le⟩

end RealSampling
