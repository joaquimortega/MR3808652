/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.MZ.LocalComplexification
public import AlgebraicDesigns.Geometry.Volume
public import RealSampling.Tube.Majorant

/-!
# The integral on a tubular domain of the complexification

Lemma 3.1 of the paper, which is Theorem 10 of R. J. Berman, J. Ortega-Cerdà, *Sampling of real
multivariate polynomials and pluripotential theory* (reference [5], MR3805019), and Cauchy's
inequality for the tangential gradient. See `blueprint/M05_Tube.md`.

The proofs are adapted from `RealSampling/Tube/Complexification.lean` of the formalization of that
paper by R. J. Berman, J. Ortega-Cerdà (MR3805019): the finite cover by charts, the change of
variables between the parameters and the complexification, and the proof of `theorem10`, here with
`q = 1`.

## Implementation notes

NOTEBOOK: Lemma 3.1 of the paper is false for small `t`, as the complex zero set can have other
components, also of larger dimension, at distance less than `1` of `M`. It is stated here for
`t ≥ t₀`.
-/

open MeasureTheory Metric Set Filter Topology RealSampling
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

variable {n d : ℕ} {ι : Type*} {p : ι → MvPolynomial (Fin n) ℝ} {M : Set (Rn n)}

/-- The charts of the finite cover of `M` used in the tube estimate: for large `k` the points of the
tube of radius `1 / k` are in the polydiscs of finitely many complex charts, with imaginary parts
of the parameters at most `1 / k`. -/
private theorem exists_cover (hM : IsAlgebraicManifold d p M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ R' : ℝ, 0 < R' →
      ∃ (t : Finset (Rn n)) (P : Rn n → Rn n →L[ℝ] Rn d) (g : Rn n → Rn d → Rn n)
        (G : Rn n → Cn d → Cn n), (∀ a ∈ t, a ∈ M ∧ IsComplexChart M a ρ (P a) (g a) (G a)) ∧
          ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
            ∀ z ∈ complexTube p M (1 / k), ∃ a ∈ t, ∃ w : Cn d, z = G a w ∧
              (∀ j, ‖w j‖ < R') ∧ ∀ j, |(w j).im| ≤ 1 / k := by
  obtain ⟨ρ, hρ, -, hsub⟩ := hM.exists_complexZeroSet_subset
  refine ⟨ρ, hρ, fun R' hR' ↦ ?_⟩
  choose! P g G hc _ σ hσ hloc using hsub
  set σ' : Rn n → ℝ := fun a ↦ min (σ a) R'
  have hσ'0 : ∀ a ∈ M, 0 < σ' a := fun a ha ↦ lt_min (hσ a ha) hR'
  obtain ⟨t, htM, htc⟩ := hM.isCompact.elim_nhds_subcover (fun a ↦ ball a (σ' a / 2))
    fun a ha ↦ ball_mem_nhds a (half_pos (hσ'0 a ha))
  refine ⟨t, P, g, G, fun a ha ↦ ⟨htM a ha, hc a (htM a ha)⟩, ?_⟩
  have hev : ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ ∀ a ∈ t, 1 / (k : ℝ) ≤ σ' a / 2 :=
    (eventually_ge_atTop 1).and <| (Finset.eventually_all t).2 fun a ha ↦
      tendsto_one_div_atTop_nhds_zero_nat.eventually_le_const (half_pos (hσ'0 a (htM a ha)))
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hev
  refine ⟨max 1 k₀, le_max_left _ _, fun k hk z hz ↦ ?_⟩
  obtain ⟨-, hkσ⟩ := hk₀ k ((le_max_right _ _).trans hk)
  obtain ⟨hzV, hzt⟩ := hz
  have hk1 : (0 : ℝ) ≤ 1 / k := by positivity
  rw [(hM.isCompact.image continuous_toCn).cthickening_eq_biUnion_closedBall hk1] at hzt
  obtain ⟨_, ⟨x, hxM, rfl⟩, hzx⟩ := by simpa only [mem_iUnion₂, exists_prop] using hzt
  rw [mem_closedBall] at hzx
  obtain ⟨a, hat, hxa⟩ : ∃ a ∈ t, x ∈ ball a (σ' a / 2) := by simpa using htc hxM
  have haM := htM a hat
  have hca := hc a haM
  have hxa' : dist (toCn x) (toCn a) = dist x a := by
    simp only [EuclideanSpace.dist_eq]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [show dist (toCn x i) (toCn a i) = dist (x i) (a i) from
      Complex.isometry_ofReal.dist_eq _ _]
  have hza : dist z (toCn a) < σ' a := by
    have h1 := dist_triangle z (toCn x) (toCn a)
    rw [hxa'] at h1
    linarith [hkσ a hat, mem_ball.1 hxa]
  obtain ⟨w, hwρ, hwz⟩ := hloc a haM ⟨hzV, mem_ball.2 (hza.trans_le (min_le_left _ _))⟩
  have hw : complexifyCLM (P a) (z - toCn a) = w := by rw [← hwz, hca.complexifyCLM_sub hwρ]
  refine ⟨a, hat, w, hwz.symm, fun j ↦ ?_, fun j ↦ ?_⟩
  · refine (PiLp.norm_apply_le w j).trans_lt ?_
    rw [← hw]
    refine (norm_complexifyCLM_le hca.norm_le _).trans_lt ?_
    rw [← dist_eq_norm]
    exact hza.trans_le (min_le_right _ _)
  · rw [← hw]
    refine (abs_im_complexifyCLM_le hca.norm_le _ j).trans ?_
    have h1 : imPart (z - toCn a) = imPart (z - toCn x) := by
      ext
      simp [imPart, toCn]
    rw [h1]
    exact (norm_imPart_le _).trans (by rwa [← dist_eq_norm])

/-- The integral on the image of a `2`-Lipschitz map for the Hausdorff measure. -/
private theorem setLIntegral_hausdorff_image_le {G : Cn d → Cn n} {T : Set (Cn d)}
    (hT : MeasurableSet T) (hG : LipschitzOnWith 2 G T) {s : ℝ} (hs : 0 ≤ s) {H : Cn n → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ z in G '' T, H z ∂Measure.hausdorffMeasure s ≤
      (2 : ℝ≥0∞) ^ s * ∫⁻ w in T, H (G w) ∂Measure.hausdorffMeasure s := by
  have hGm : AEMeasurable G ((Measure.hausdorffMeasure s).restrict T) :=
    hG.continuousOn.aemeasurable hT
  have hle : (Measure.hausdorffMeasure s).restrict (G '' T) ≤
      (2 : ℝ≥0∞) ^ s • Measure.map G ((Measure.hausdorffMeasure s).restrict T) := by
    refine Measure.le_iff.2 fun A hA ↦ ?_
    rw [Measure.restrict_apply hA, smul_apply, Measure.map_apply_of_aemeasurable hGm hA,
      Measure.restrict_apply' hT, smul_eq_mul, inter_comm, ← image_inter_preimage, inter_comm T]
    exact (hG.mono inter_subset_right).hausdorffMeasure_image_le hs
  refine (lintegral_mono' hle le_rfl).trans_eq ?_
  rw [lintegral_smul_measure, lintegral_map' hH.aemeasurable hGm, smul_eq_mul]

/-- The Hausdorff measure of dimension `2 d` on `ℂ^d` is a multiple of Lebesgue measure. -/
private theorem exists_hausdorffMeasure_eq_smul_volume_complex (d : ℕ) :
    ∃ κ : ℝ≥0, 0 < κ ∧ (Measure.hausdorffMeasure (2 * d) : Measure (Cn d)) = κ • volume := by
  have h : (2 * d : ℝ) = Module.finrank ℝ (Cn d) := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
    push_cast
    rfl
  have : (Measure.hausdorffMeasure (2 * d) : Measure (Cn d)).IsAddHaarMeasure := by
    rw [h]
    infer_instance
  exact ⟨_, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _,
    Measure.isAddLeftInvariant_eq_smul _ _⟩

/-- A polynomial is continuous on `ℂⁿ`. -/
private theorem continuous_cEval (Q : MvPolynomial (Fin n) ℝ) : Continuous (cEval (m := n) Q) :=
  continuous_iff_continuousAt.2 fun _ ↦ (analyticAt_cEval analyticAt_id Q).continuousAt

/-- The integral of `|Q|` on the image of a tube of parameters, from the estimate of the integral
in the parameters. -/
private theorem setLIntegral_image_tube_le {a : Rn n} {ρ R B : ℝ} {P : Rn n →L[ℝ] Rn d}
    {g : Rn d → Rn n} {G : Cn d → Cn n} (hc : IsComplexChart M a ρ P g G) (hRρ : R ≤ ρ)
    {κ : ℝ≥0} (hκ : (Measure.hausdorffMeasure (2 * d) : Measure (Cn d)) = κ • volume)
    {k : ℕ} (Q : MvPolynomial (Fin n) ℝ) (Htube : ∫ w in tube d R 2 k, ‖cEval Q (G w)‖ ≤ B) :
    ∫⁻ z in G '' tube d R 2 k, ‖cEval Q z‖ₑ ∂Measure.hausdorffMeasure (2 * d) ≤
      (2 : ℝ≥0∞) ^ (2 * d) * κ * ENNReal.ofReal B := by
  set T := tube d R 2 k
  have hTρ : T ⊆ polydisc d ρ := tube_subset_polydisc hRρ k
  have hlip : LipschitzOnWith 2 G T :=
    (LipschitzOnWith.of_dist_le_mul (K := 2) fun x hx y hy ↦ by
      exact_mod_cast hc.dist_le_complex x hx y hy).mono hTρ
  refine (setLIntegral_hausdorff_image_le (measurableSet_tube _ _ _) hlip (by positivity)
    (continuous_cEval Q).eNorm.measurable).trans ?_
  have h2 : (2 : ℝ≥0∞) ^ (2 * (d : ℝ)) = 2 ^ (2 * d) := by
    rw [← ENNReal.rpow_natCast]
    push_cast
    rfl
  rw [h2, mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [hκ, Measure.restrict_smul, lintegral_smul_measure]
  refine mul_le_mul_right ?_ _
  have hcont : ContinuousOn (fun w ↦ ‖cEval Q (G w)‖) (polydisc d ρ) :=
    ((continuous_cEval Q).comp_continuousOn hc.analyticOnNhd.continuousOn).norm
  have hint : IntegrableOn (fun w ↦ ‖cEval Q (G w)‖) T :=
    (hcont.integrableOn_compact (isCompact_polydisc d ρ)).mono_set hTρ
  simp only [← ofReal_norm]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal Htube

/-- Lemma 3.1 with the Riemannian volume `vol` of `M`: Theorem 10 of MR3805019 for `q = 1`. -/
private theorem exists_setLIntegral_complexTube_le (hM : IsAlgebraicManifold d p M) :
    ∃ (C : ℝ) (k₀ : ℕ), 0 ≤ C ∧ 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → ∀ Q : MvPolynomial (Fin n) ℝ,
      Q.totalDegree ≤ k →
        ∫⁻ z in complexTube p M (1 / k), ‖cEval Q z‖ₑ ∂Measure.hausdorffMeasure (2 * d) ≤
          ENNReal.ofReal (C * ((k : ℝ) ^ d)⁻¹ * ∫ x, |polyFun M Q x| ∂vol d M) := by
  obtain ⟨θ, hθ0, hθ1, H1⟩ :=
    exists_setIntegral_tube_chart_le hM.isCompact hM.isSmoothSubmanifold hM.hasAlgebraicDimLE
  obtain ⟨ρ, hρ, hcov⟩ := exists_cover hM
  obtain ⟨C₁, hC₁, Htube⟩ := H1 ρ hρ 2 two_pos
  have hθρ : θ * ρ ≤ ρ := mul_le_of_le_one_left hρ.le hθ1.le
  obtain ⟨t, P, g, G, hG, k₀, hk₀, hk⟩ := hcov (θ * ρ / 4) (by positivity)
  obtain ⟨κ, -, hκ⟩ := exists_hausdorffMeasure_eq_smul_volume_complex d
  have : 0 ≤ C₁ := zero_le_one.trans hC₁
  refine ⟨t.card * 2 ^ (2 * d) * κ * C₁, k₀, by positivity, hk₀, fun k hkk Q hQ ↦ ?_⟩
  have hk1 : 1 ≤ k := hk₀.trans hkk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  set T := tube d (θ * ρ) 2 k
  have hsub : complexTube p M (1 / k) ⊆ ⋃ a : t, G a '' T := by
    intro z hz
    obtain ⟨a, hat, w, hzw, hw, hwim⟩ := hk k hkk z hz
    refine mem_iUnion.2 ⟨⟨a, hat⟩, w, fun j ↦ ?_, hzw.symm⟩
    have h1 := (Complex.abs_re_le_norm (w j)).trans_lt (hw j)
    have h2 := (Complex.abs_im_le_norm (w j)).trans_lt (hw j)
    have h3 : 0 < θ * ρ := mul_pos hθ0 hρ
    exact ⟨by linarith, by linarith, (hwim j).trans_lt (div_lt_div_of_pos_right one_lt_two hk0)⟩
  set J := ∫ x, |polyFun M Q x| ∂vol d M
  have : 0 ≤ J := integral_nonneg fun _ ↦ abs_nonneg _
  have hone : ∀ a : t, ∫⁻ z in G a '' T, ‖cEval Q z‖ₑ ∂Measure.hausdorffMeasure (2 * d) ≤
      (2 : ℝ≥0∞) ^ (2 * d) * κ * ENNReal.ofReal (C₁ * ((k : ℝ) ^ d)⁻¹ * J) := fun a ↦ by
    have hc := (hG a a.property).2
    refine setLIntegral_image_tube_le hc hθρ hκ Q ?_
    simpa only [Real.rpow_one] using Htube _ _ _ _ hc k hk1 Q hQ 1 le_rfl
  refine (lintegral_mono_set hsub).trans ((lintegral_iUnion_le _ _).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_card_nsmul _ _ _ fun a _ ↦ hone a).trans_eq ?_
  rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
    show (t.card : ℝ) * 2 ^ (2 * d) * κ * C₁ * ((k : ℝ) ^ d)⁻¹ * J =
      (t.card : ℝ) * (2 ^ (2 * d) * κ * (C₁ * ((k : ℝ) ^ d)⁻¹ * J)) by ring,
    ENNReal.ofReal_mul (p := (t.card : ℝ)) (Nat.cast_nonneg _),
    ENNReal.ofReal_mul (p := 2 ^ (2 * d) * (κ : ℝ)) (by positivity),
    ENNReal.ofReal_mul (p := (2 : ℝ) ^ (2 * d)) (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]

/-- **Lemma 3.1.** For large `t`, the integral of `|P|` on the tubular domain of radius `1 / t` of
the complexification is at most `C t^{-d} ∫_M |P|`, for all the polynomials `P` of degree at most
`t`. The measure of `X` is the Hausdorff measure of dimension `2 d`. -/
theorem lemma3_1 (hM : IsAlgebraicManifold d p M) :
    ∃ (C : ℝ) (t₀ : ℕ), 0 < C ∧ 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t → ∀ P : MvPolynomial (Fin n) ℝ,
      P.totalDegree ≤ t →
        ∫⁻ z in complexTube p M (1 / t), ‖MvPolynomial.aeval (fun j ↦ z j) P‖ₑ
            ∂Measure.hausdorffMeasure (2 * d) ≤
          ENNReal.ofReal (C / (t : ℝ) ^ d * ∫ x, |polyFun M P x| ∂normVol d M) := by
  obtain ⟨C, t₀, hC, ht₀, H⟩ := exists_setLIntegral_complexTube_le hM
  obtain ⟨κ, hκ, hv⟩ := exists_normVol_eq_smul hM.isCompact hM.isConnected.nonempty
    hM.isSmoothSubmanifold
  have : (0 : ℝ) < κ := hκ
  refine ⟨(C + 1) / κ, t₀, by positivity, ht₀, fun t ht P hP ↦ (H t ht P hP).trans ?_⟩
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 ≤ ∫ x, |polyFun M P x| ∂vol d M := integral_nonneg fun _ ↦ abs_nonneg _
  rw [hv, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    show (C + 1) / κ / (t : ℝ) ^ d * (κ * ∫ x, |polyFun M P x| ∂vol d M) =
      (C + 1) * ((t : ℝ) ^ d)⁻¹ * ∫ x, |polyFun M P x| ∂vol d M by field_simp]
  gcongr
  linarith

/-- The integral on a set of parameters in the polydisc of a chart is at most the integral on its
image: the chart has a `1`-Lipschitz inverse. -/
private theorem setLIntegral_chart_le_image {a : Rn n} {ρ : ℝ} {P : Rn n →L[ℝ] Rn d}
    {g : Rn d → Rn n} {G : Cn d → Cn n} (hc : IsComplexChart M a ρ P g G) {E : Set (Cn d)}
    (hE : MeasurableSet E) (hEρ : E ⊆ polydisc d ρ) {s : ℝ} (hs : 0 ≤ s) (H : Cn n → ℝ≥0∞) :
    ∫⁻ w in E, H (G w) ∂Measure.hausdorffMeasure s ≤
      ∫⁻ z in G '' E, H z ∂Measure.hausdorffMeasure s := by
  set R : Cn n → Cn d := fun z ↦ complexifyCLM P (z - toCn a) with hR
  have hRG : ∀ w ∈ E, R (G w) = w := fun w hw ↦ hc.complexifyCLM_sub (hEρ hw)
  have hRlip : LipschitzWith 1 R := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hR]
    dsimp only
    rw [← map_sub, sub_sub_sub_cancel_right]
    exact norm_complexifyCLM_le hc.norm_le _
  have hGinj : InjOn G E := fun x hx y hy hxy ↦ by rw [← hRG x hx, ← hRG y hy, hxy]
  have hGcont : ContinuousOn G E := hc.analyticOnNhd.continuousOn.mono hEρ
  have hGE : MeasurableSet (G '' E) := hE.image_of_continuousOn_injOn hGcont hGinj
  have hle : (Measure.hausdorffMeasure s).restrict E ≤
      Measure.map R ((Measure.hausdorffMeasure s).restrict (G '' E)) := by
    refine Measure.le_iff.2 fun A hA ↦ ?_
    rw [Measure.map_apply hRlip.continuous.measurable hA, Measure.restrict_apply hA,
      Measure.restrict_apply (hRlip.continuous.measurable hA)]
    have h1 : A ∩ E = R '' (G '' (A ∩ E)) := by
      rw [image_image]
      have h3 : (A ∩ E).EqOn (fun w ↦ R (G w)) id := fun w hw ↦ hRG w hw.2
      rw [h3.image_eq, image_id]
    have h2 : G '' (A ∩ E) ⊆ R ⁻¹' A ∩ G '' E := by
      rintro _ ⟨w, ⟨hwA, hwE⟩, rfl⟩
      exact ⟨by rwa [mem_preimage, hRG w hwE], mem_image_of_mem G hwE⟩
    conv_lhs => rw [h1]
    refine (hRlip.hausdorffMeasure_image_le hs _).trans ?_
    rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul]
    exact measure_mono h2
  refine (lintegral_mono' hle le_rfl).trans
    ((lintegral_map_le _ hRlip.continuous.aemeasurable).trans_eq ?_)
  refine setLIntegral_congr_fun hGE ?_
  rintro _ ⟨w, hw, rfl⟩
  change H (G (R (G w))) = H (G w)
  rw [hRG w hw]

/-- The sub-mean-value inequality in the polydisc of radius `δ` around `w`, transported to the
complexification: a bound of `|Q|` at `G w` by the integral of `|Q|` on a set containing the image
of the polydisc of radius `2 δ`. -/
private theorem norm_cEval_chart_le {a : Rn n} {ρ δ : ℝ} {P : Rn n →L[ℝ] Rn d}
    {g : Rn d → Rn n} {G : Cn d → Cn n} (hc : IsComplexChart M a ρ P g G) (hδ : 0 < δ)
    (hδρ : 2 * δ ≤ ρ) {κ : ℝ≥0} (hκ0 : 0 < κ)
    (hκ : (Measure.hausdorffMeasure (2 * d) : Measure (Cn d)) = κ • volume)
    {E : Set (Cn n)} (hE : G '' openPolydisc 0 (2 * δ) ⊆ E) (Q : MvPolynomial (Fin n) ℝ)
    (hfin : ∫⁻ z in E, ‖cEval Q z‖ₑ ∂Measure.hausdorffMeasure (2 * d) ≠ ⊤)
    {w : Cn d} (hw : ∀ j, ‖w j‖ ≤ δ) :
    ‖cEval Q (G w)‖ ≤ ((Real.pi * δ ^ 2) ^ d)⁻¹ *
      ((κ : ℝ)⁻¹ * (∫⁻ z in E, ‖cEval Q z‖ₑ ∂Measure.hausdorffMeasure (2 * d)).toReal) := by
  set I := ∫⁻ z in E, ‖cEval Q z‖ₑ ∂Measure.hausdorffMeasure (2 * d)
  have : (0 : ℝ) < κ := hκ0
  have hSρ : openPolydisc (0 : Cn d) (2 * δ) ⊆ polydisc d ρ := fun u hu j ↦ by
    have := (hu j).le
    simp only [PiLp.zero_apply, sub_zero] at this
    exact this.trans hδρ
  have hnorm : ∀ u : Cn d, (∀ j, ‖u j - w j‖ ≤ δ) → ∀ j, ‖u j‖ ≤ 2 * δ := fun u hu j ↦ by
    have h1 := norm_le_norm_add_norm_sub' (u j) (w j)
    linarith [hu j, hw j]
  have hsub : openPolydisc w δ ⊆ openPolydisc 0 (2 * δ) := fun u hu j ↦ by
    have h1 := norm_le_norm_add_norm_sub' (u j) (w j)
    simp only [PiLp.zero_apply, sub_zero]
    linarith [hu j, hw j]
  have h1 := norm_rpow_le_lintegral_openPolydisc (F := fun w ↦ cEval Q (G w)) (c := w) hδ
    zero_le_one fun u hu ↦
      analyticAt_cEval (hc.analyticOnNhd u fun j ↦ (hnorm u hu j).trans hδρ) Q
  simp only [Real.rpow_one] at h1
  have h2 := setLIntegral_chart_le_image hc (isOpen_openPolydisc _ _).measurableSet hSρ
    (s := 2 * d) (by positivity) (fun z ↦ ‖cEval Q z‖ₑ)
  have h3 : (κ : ℝ≥0∞) * ∫⁻ u in openPolydisc w δ, ENNReal.ofReal ‖cEval Q (G u)‖ ≤ I := by
    have h4 := h2.trans (lintegral_mono_set hE)
    rw [hκ, Measure.restrict_smul, lintegral_smul_measure] at h4
    refine le_trans ?_ h4
    refine mul_le_mul_right ?_ _
    simp only [ofReal_norm]
    exact lintegral_mono_set hsub
  have h5 := (mul_le_mul_right h1 (κ : ℝ≥0∞)).trans h3
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul κ.coe_nonneg,
    ENNReal.ofReal_le_iff_le_toReal hfin] at h5
  rw [← mul_assoc, ← mul_inv, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

/-- **Cauchy's estimate** for the differential at `0` of a polynomial read in a chart, from a bound
of its holomorphic extension on the polydisc of radius `δ`. -/
private theorem norm_fderiv_eval_chart_le {a : Rn n} {ρ δ B : ℝ} {P : Rn n →L[ℝ] Rn d}
    {g : Rn d → Rn n} {G : Cn d → Cn n} (hc : IsComplexChart M a ρ P g G) (hρ : 0 < ρ)
    (hδ : 0 < δ) (hδρ : δ ≤ ρ) (hB : 0 ≤ B) (Q : MvPolynomial (Fin n) ℝ)
    (hQ : ∀ w : Cn d, (∀ j, ‖w j‖ ≤ δ) → ‖cEval Q (G w)‖ ≤ B) :
    ‖fderiv ℝ (fun u ↦ MvPolynomial.eval (fun i ↦ g u i) Q) 0‖ ≤ B / δ := by
  set F : Cn d → ℂ := fun w ↦ cEval Q (G w) with hF
  set e : Rn d → ℝ := fun u ↦ MvPolynomial.eval (fun i ↦ g u i) Q
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set r := δ / ‖v‖ with hr
  have hr0 : 0 < r := by positivity
  have hcoord : ∀ s : ℂ, ‖s‖ ≤ r → ∀ j, ‖(s • toCn v) j‖ ≤ δ := by
    intro s hs j
    have h1 : ‖(s • toCn v) j‖ = ‖s‖ * |v j| := by simp [toCn]
    have h2 : |v j| ≤ ‖v‖ := PiLp.norm_apply_le v j
    rw [h1]
    calc ‖s‖ * |v j| ≤ r * ‖v‖ := by gcongr
      _ = δ := by rw [hr]; field_simp
  have hmem : ∀ s : ℂ, ‖s‖ ≤ r → s • toCn v ∈ polydisc d ρ := fun s hs j ↦
    (hcoord s hs j).trans hδρ
  have han : ∀ s : ℂ, ‖s‖ ≤ r → AnalyticAt ℂ (fun s : ℂ ↦ F (s • toCn v)) s := fun s hs ↦
    (analyticAt_cEval (hc.analyticOnNhd _ (hmem s hs)) Q).comp_of_eq
      (analyticAt_id.smul analyticAt_const) rfl
  have hdc : DiffContOnCl ℂ (fun s : ℂ ↦ F (s • toCn v)) (ball 0 r) := by
    refine DifferentiableOn.diffContOnCl fun s hs ↦ ?_
    rw [closure_ball _ hr0.ne'] at hs
    exact (han s (by simpa using hs)).differentiableAt.differentiableWithinAt
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0 hdc fun s hs ↦
    hQ (s • toCn v) (hcoord s (by simpa using (mem_sphere.1 hs).le))
  have hed : HasFDerivAt e (fderiv ℝ e 0) 0 := by
    obtain ⟨V, hVo, hVc, hV⟩ := hc.contDiffOn
    have h0 : (0 : Rn d) ∈ cube d ρ := fun i ↦ by simpa using hρ.le
    have h1 := (hV.contDiffAt (hVo.mem_nhds (hVc h0))).differentiableAt (by simp)
    exact (((contDiff_eval Q).differentiable (by simp) (g 0)).comp (0 : Rn d) h1).hasFDerivAt
  have hreal : HasDerivAt (fun s : ℝ ↦ e (s • v)) (fderiv ℝ e 0 v) 0 := by
    have h5 : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    exact hed.comp_hasDerivAt_of_eq (0 : ℝ) h5 (by simp)
  have hcx := (han 0 (by simpa using hr0.le)).differentiableAt.hasDerivAt
  have h8 : HasDerivAt (fun s : ℝ ↦ F ((s : ℂ) • toCn v))
      (deriv (fun s : ℂ ↦ F (s • toCn v)) 0) 0 :=
    HasDerivAt.comp_ofReal (z := 0) (by rw [Complex.ofReal_zero]; exact hcx)
  have h9 : (fun s : ℝ ↦ F ((s : ℂ) • toCn v)) =ᶠ[𝓝 0] fun s : ℝ ↦ (e (s • v) : ℂ) := by
    filter_upwards [ball_mem_nhds (0 : ℝ) hr0] with s hs
    have h7 : (s : ℂ) • toCn v = toCn (s • v) := by ext i; simp [toCn]
    have h6 : s • v ∈ cube d ρ := fun j ↦ by
      have := hmem (s : ℂ) (by simpa using (mem_ball_zero_iff.1 hs).le) j
      rw [h7] at this
      simpa [toCn] using this
    rw [h7]
    simp only [hF, hc.real _ h6, cEval_toCn]
    rfl
  have h10 := (h8.congr_of_eventuallyEq h9.symm).unique hreal.ofReal_comp
  rw [h10, Complex.norm_real] at hC
  refine hC.trans_eq ?_
  rw [hr]
  field_simp

/-- The image by a chart at `x` of the polydisc of radius `2 δ` is in the ball of the
complexification of radius `1 / t` around `x`, if `(d + 1) 2 δ = 1 / (4 t)`. -/
private theorem image_openPolydisc_subset {a : Rn n} {ρ δ t : ℝ} {P : Rn n →L[ℝ] Rn d}
    {g : Rn d → Rn n} {G : Cn d → Cn n} (hc : IsComplexChart M a ρ P g G) (hρ : 0 < ρ)
    (hGX : G '' polydisc d ρ ⊆ complexZeroSet p) (hδ : 0 < δ) (hδρ : 2 * δ ≤ ρ) (ht : 0 < t)
    (hδt : ((d : ℝ) + 1) * (2 * δ) = 1 / (4 * t)) :
    G '' openPolydisc 0 (2 * δ) ⊆ complexZeroSet p ∩ closedBall (toCn a) (1 / t) := by
  rintro _ ⟨w, hw, rfl⟩
  have hwρ : w ∈ polydisc d ρ := fun j ↦ by
    have := (hw j).le
    simp only [PiLp.zero_apply, sub_zero] at this
    exact this.trans hδρ
  refine ⟨hGX (mem_image_of_mem G hwρ), mem_closedBall.2 ?_⟩
  have h0ρ : (0 : Cn d) ∈ polydisc d ρ := fun i ↦ by simpa using hρ.le
  have hG0 : G 0 = toCn a := by
    have h1 := hc.real 0 fun i ↦ by simpa using hρ.le
    rwa [toCn_zero, hc.map_zero] at h1
  have h1 := hc.dist_le_complex w hwρ 0 h0ρ
  have h2 : ‖w‖ ≤ (d + 1) * (2 * δ) := norm_le_succ_mul (by positivity) fun j ↦ by
    simpa using (hw j).le
  rw [hG0, dist_zero_right] at h1
  rw [hδt] at h2
  have h3 : 2 * (1 / (4 * t)) ≤ 1 / t := by
    rw [show 2 * (1 / (4 * t)) = 1 / 2 * (1 / t) by field_simp; ring]
    linarith [show (0 : ℝ) < 1 / t by positivity]
  linarith

/-- Cauchy's inequality for large `t`. -/
private theorem exists_cauchy_of_le (hM : IsAlgebraicManifold d p M) :
    ∃ (C : ℝ) (t₀ : ℕ), 0 < C ∧ 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      ∀ (P : MvPolynomial (Fin n) ℝ) (x : M),
        ENNReal.ofReal ‖tangentialGradient M P x‖ ≤
          ENNReal.ofReal (C * (t : ℝ) ^ (2 * d + 1)) *
            ∫⁻ z in complexZeroSet p ∩ closedBall (toCn (x : Rn n)) (1 / t),
              ‖cEval P z‖ₑ ∂Measure.hausdorffMeasure (2 * d) := by
  obtain ⟨ρ, hρ, -, hch⟩ := hM.exists_complexZeroSet_subset
  obtain ⟨κ, hκ, hv⟩ := exists_hausdorffMeasure_eq_smul_volume_complex d
  have : (0 : ℝ) < κ := hκ
  obtain ⟨t₀, ht₀⟩ := exists_nat_ge (1 / ρ)
  -- with `δ = 1 / (c t)`, `c = 8 (d + 1)`, the constant is `δ⁻¹ (π δ²)⁻ᵈ κ⁻¹ t^{-(2 d + 1)}`
  set c : ℝ := 8 * (d + 1) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c * ((Real.pi * (1 / c) ^ 2) ^ d)⁻¹ * (κ : ℝ)⁻¹, max 1 t₀, by positivity,
    le_max_left _ _, fun t ht P x ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht1
  have htρ : 1 / (t : ℝ) ≤ ρ := by
    have : (t₀ : ℝ) ≤ t := by exact_mod_cast (le_max_right _ _).trans ht
    rw [div_le_iff₀ ht0]
    have h2 := ht₀.trans this
    rwa [div_le_iff₀ hρ, mul_comm] at h2
  obtain ⟨Pr, g, G, hG, hGX, -⟩ := hch x x.property
  set δ : ℝ := 1 / (c * t) with hδ
  have hδ0 : 0 < δ := by positivity
  have hdδ : ((d : ℝ) + 1) * (2 * δ) = 1 / (4 * t) := by
    rw [hδ, hc]
    field_simp
    ring
  have h2δ : 2 * δ ≤ ρ := by
    have h1 : 2 * δ ≤ ((d : ℝ) + 1) * (2 * δ) :=
      le_mul_of_one_le_left (by positivity) (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
    rw [hdδ] at h1
    exact h1.trans ((one_div_le_one_div_of_le ht0 (by linarith)).trans htρ)
  have hSE := image_openPolydisc_subset hG hρ hGX hδ0 h2δ ht0 hdδ
  set E := complexZeroSet p ∩ closedBall (toCn (x : Rn n)) (1 / t)
  set I := ∫⁻ z in E, ‖cEval P z‖ₑ ∂Measure.hausdorffMeasure (2 * d)
  rcases eq_or_ne I ⊤ with hItop | hItop
  · rw [hItop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  set B := ((Real.pi * δ ^ 2) ^ d)⁻¹ * ((κ : ℝ)⁻¹ * I.toReal) with hB
  have hB0 : 0 ≤ B := by positivity
  have hD := norm_fderiv_eval_chart_le hG hρ hδ0 (by linarith) hB0 P fun w hw ↦
    norm_cEval_chart_le hG hδ0 h2δ hκ hv hSE P hItop hw
  have hfin := (hG.toIsGraphChart.norm_tangentialGradient_le hρ P).trans hD
  rw [← ENNReal.ofReal_toReal hItop, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (hfin.trans_eq ?_)
  rw [hB, hδ]
  have hpow : (Real.pi * (1 / (c * t)) ^ 2) ^ d =
      (Real.pi * (1 / c) ^ 2) ^ d * ((t : ℝ) ^ (2 * d))⁻¹ := by
    rw [pow_mul, ← inv_pow, ← mul_pow]
    congr 1
    field_simp
  rw [hpow]
  have hq : 0 < (Real.pi * (1 / c) ^ 2) ^ d := by positivity
  generalize (Real.pi * (1 / c) ^ 2) ^ d = q at hq ⊢
  rw [pow_succ]
  field_simp

/-- **Cauchy's inequality** in the proof of Theorem 2.4: the tangential gradient at a point of `M`
is at most `C t^{2d+1}` times the integral of `|P|` in the ball of `X` of radius
`1 / t`. -/
theorem IsAlgebraicManifold.exists_cauchy (hM : IsAlgebraicManifold d p M) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t → ∀ (P : MvPolynomial (Fin n) ℝ) (x : M),
      ENNReal.ofReal ‖tangentialGradient M P x‖ ≤
        ENNReal.ofReal (C * (t : ℝ) ^ (2 * d + 1)) *
          ∫⁻ z in complexZeroSet p ∩ closedBall (toCn (x : Rn n)) (1 / t),
            ‖MvPolynomial.aeval (fun j ↦ z j) P‖ₑ ∂Measure.hausdorffMeasure (2 * d) := by
  obtain ⟨C, t₀, hC, ht₀, H⟩ := exists_cauchy_of_le hM
  have h1 : (1 : ℝ) ≤ (t₀ : ℝ) ^ (2 * d + 1) := one_le_pow₀ (by exact_mod_cast ht₀)
  refine ⟨C * (t₀ : ℝ) ^ (2 * d + 1), by positivity, fun t ht P x ↦ ?_⟩
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h2 : (1 : ℝ) ≤ (t : ℝ) ^ (2 * d + 1) := one_le_pow₀ ht1
  rcases le_total t₀ t with h | h
  · refine (H t h P x).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    gcongr
    exact le_mul_of_one_le_right hC.le h1
  · -- the ball of radius `1 / t₀` is contained in the ball of radius `1 / t`
    refine (H t₀ le_rfl P x).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
      (lintegral_mono_set (inter_subset_inter_right _ (closedBall_subset_closedBall ?_))))
    · exact le_mul_of_one_le_right (by positivity) h2
    · exact one_div_le_one_div_of_le (by linarith) (by exact_mod_cast h)

end AlgebraicDesigns
