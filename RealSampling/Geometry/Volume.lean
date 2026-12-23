/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Algebra.PolySpace
public import RealSampling.Geometry.Charts
public import RealSampling.Hilbert.Kernel

/-!
# The volume of a compact submanifold

The `n`-dimensional Hausdorff measure of a compact submanifold is finite and charges the open
sets, the balls of radius `r ≤ 1` have volume of the order of `rⁿ`, and in the graph charts it is
comparable to Lebesgue measure. The proofs compare both measures through the chart and the
projection, which are Lipschitz. These are the facts on the volume form used by M. Berman and
J. Ortega-Cerdà (MR3805019). See `blueprint/M07_Geometry.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

/-- The Hausdorff measure of dimension `n` of `ℝⁿ` is a positive multiple of Lebesgue measure. -/
private theorem exists_hausdorffMeasure_eq_smul_volume (n : ℕ) :
    ∃ κ : ℝ≥0, 0 < κ ∧ (μH[n] : Measure (Rn n)) = κ • volume := by
  have h : (n : ℝ) = Module.finrank ℝ (Rn n) := by simp
  have : (μH[n] : Measure (Rn n)).IsAddHaarMeasure := by
    rw [h]; infer_instance
  exact ⟨_, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _,
    Measure.isAddLeftInvariant_eq_smul _ _⟩

/-- The closed cube is a product of intervals. -/
theorem cube_eq_preimage_pi (n : ℕ) (r : ℝ) :
    cube n r = WithLp.ofLp ⁻¹' (univ.pi fun _ : Fin n ↦ Icc (-r) r) := by
  ext u
  simp [cube, abs_le, Pi.le_def, forall_and]

/-- The closed cube is compact. -/
theorem isCompact_cube (n : ℕ) (r : ℝ) : IsCompact (cube n r) := by
  rw [cube_eq_preimage_pi]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toHomeomorph.isCompact_preimage.2
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

private theorem volume_cube (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    volume (cube n r) = ENNReal.ofReal ((2 * r) ^ n) := by
  rw [cube_eq_preimage_pi, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity), sub_neg_eq_add, two_mul]

/-- The integral on a subset of `M` for the volume, in terms of the Hausdorff measure of `ℝᵐ`. -/
private theorem setLIntegral_vol (M : Set (Rn m)) {s : Set (Rn m)} (hs : MeasurableSet s)
    {F : Rn m → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y in {y : M | (y : Rn m) ∈ s}, F y ∂vol n M = ∫⁻ x in s, F x ∂(μH[n].restrict M) := by
  have h1 : (vol n M).map (Subtype.val : M → Rn m) = μH[n].restrict M := by
    have := (isometry_subtypeVal (s := M)).map_hausdorffMeasure (d := n)
      (Or.inl (Nat.cast_nonneg n))
    rwa [Subtype.range_coe] at this
  rw [← h1, setLIntegral_map hs hF measurable_subtypeVal]
  rfl

private theorem vol_eq_hausdorffMeasure_image (M : Set (Rn m)) (s : Set M) :
    vol n M s = μH[n] (Subtype.val '' s) :=
  ((isometry_subtypeVal (s := M)).hausdorffMeasure_image (Or.inl (Nat.cast_nonneg n)) s).symm

/-- The volume in a chart is comparable to Lebesgue measure: upper bound. -/
theorem exists_lintegral_le_chart (m n : ℕ) :
    ∃ C : ℝ≥0, ∀ (M : Set (Rn m)) (a : Rn m) (ρ : ℝ) (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m),
      IsGraphChart M a ρ P g → ∀ r ≤ ρ, ∀ F : Rn m → ℝ≥0∞, Measurable F →
        ∫⁻ y in {y : M | dist (y : Rn m) a ≤ r}, F y ∂vol n M ≤ C * ∫⁻ u in cube n r, F (g u) := by
  obtain ⟨κ, -, hκ⟩ := exists_hausdorffMeasure_eq_smul_volume n
  refine ⟨2 ^ n * κ, fun M a ρ P g h r hr F hF ↦ ?_⟩
  have hcr : cube n r ⊆ cube n ρ := fun u hu i ↦ (hu i).trans hr
  have hcm : MeasurableSet (cube n r) := (isCompact_cube n r).measurableSet
  have hg : AEMeasurable g (volume.restrict (cube n r)) := by
    obtain ⟨V, -, hVc, hV⟩ := h.contDiffOn
    exact (hV.continuousOn.mono (hcr.trans hVc)).aemeasurable hcm
  have hlip : LipschitzOnWith 2 g (cube n r) :=
    LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ h.dist_le u (hcr hu) v (hcr hv)
  have hle : (μH[n].restrict M).restrict (closedBall a r) ≤
      ((2 ^ n * κ : ℝ≥0) : ℝ≥0∞) • (volume.restrict (cube n r)).map g := by
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [Measure.restrict_apply hs, smul_apply, Measure.map_apply_of_aemeasurable hg hs,
      Measure.restrict_apply₀' hcm.nullMeasurableSet, smul_eq_mul]
    rw [Measure.restrict_apply (hs.inter measurableSet_closedBall)]
    have h1 : s ∩ closedBall a r ∩ M ⊆ g '' (g ⁻¹' s ∩ cube n r) := by
      rintro y ⟨⟨hys, hya⟩, hyM⟩
      obtain ⟨h2, h3⟩ := h.proj_mem_cube hyM hr (mem_closedBall.1 hya)
      exact ⟨_, ⟨by rwa [mem_preimage, h3], h2⟩, h3⟩
    have h3 := (hlip.mono (inter_subset_right (s := g ⁻¹' s))).hausdorffMeasure_image_le
      (d := n) (Nat.cast_nonneg n)
    refine (measure_mono h1).trans (h3.trans_eq ?_)
    rw [hκ, smul_apply, ENNReal.rpow_natCast, ENNReal.smul_def, smul_eq_mul,
      ← mul_assoc]
    norm_cast
  rw [show {y : M | dist (y : Rn m) a ≤ r} = {y : M | (y : Rn m) ∈ closedBall a r} from rfl,
    setLIntegral_vol M measurableSet_closedBall hF]
  refine (lintegral_mono' hle le_rfl).trans_eq ?_
  rw [lintegral_smul_measure, lintegral_map' hF.aemeasurable hg, smul_eq_mul]

/-- The volume in a chart is comparable to Lebesgue measure: lower bound. -/
theorem exists_lintegral_chart_le (m n : ℕ) :
    ∃ C : ℝ≥0, ∀ (M : Set (Rn m)) (a : Rn m) (ρ : ℝ) (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m),
      IsGraphChart M a ρ P g → ∀ S ⊆ cube n ρ, MeasurableSet S → ∀ F : Rn m → ℝ≥0∞, Measurable F →
        ∫⁻ u in S, F (g u) ≤ C * ∫⁻ y in {y : M | (y : Rn m) ∈ g '' S}, F y ∂vol n M := by
  obtain ⟨κ, hκ0, hκ⟩ := exists_hausdorffMeasure_eq_smul_volume n
  refine ⟨κ⁻¹, fun M a ρ P g h S hS hSm F hF ↦ ?_⟩
  obtain ⟨V, -, hVc, hV⟩ := h.contDiffOn
  have hgc : ContinuousOn g S := hV.continuousOn.mono (hS.trans hVc)
  have hinj : InjOn g S := fun u hu v hv huv ↦ by
    rw [← h.proj u (hS hu), ← h.proj v (hS hv), huv]
  have himm : MeasurableSet (g '' S) := hSm.image_of_continuousOn_injOn hgc hinj
  have hgSM : g '' S ⊆ M := by
    rintro _ ⟨u, hu, rfl⟩
    exact h.mem u (hS hu)
  have hg : AEMeasurable g (volume.restrict S) := hgc.aemeasurable hSm
  have hlip : LipschitzWith 1 (fun x ↦ P (x - a)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, sub_sub_sub_cancel_right, NNReal.coe_one]
    exact P.le_of_opNorm_le h.norm_le _
  have hle : (volume.restrict S).map g ≤
      ((κ⁻¹ : ℝ≥0) : ℝ≥0∞) • (μH[n].restrict M).restrict (g '' S) := by
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [Measure.map_apply_of_aemeasurable hg hs, Measure.restrict_apply₀' hSm.nullMeasurableSet,
      smul_apply, Measure.restrict_apply hs,
      Measure.restrict_eq_self _ (inter_subset_right.trans hgSM), smul_eq_mul]
    have h1 : g ⁻¹' s ∩ S ⊆ (fun x ↦ P (x - a)) '' (s ∩ g '' S) := by
      rintro u ⟨hus, huS⟩
      exact ⟨g u, ⟨hus, u, huS, rfl⟩, h.proj u (hS huS)⟩
    have h2 := (measure_mono (μ := μH[n]) h1).trans
      (hlip.hausdorffMeasure_image_le (d := n) (Nat.cast_nonneg n) _)
    rw [hκ, smul_apply, ENNReal.coe_one, ENNReal.one_rpow, one_mul,
      ENNReal.smul_def, smul_eq_mul] at h2
    calc volume (g ⁻¹' s ∩ S)
        = ((κ⁻¹ : ℝ≥0) : ℝ≥0∞) * (κ * volume (g ⁻¹' s ∩ S)) := by
          rw [← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ hκ0.ne', ENNReal.coe_one, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl h2
  rw [setLIntegral_vol M himm hF, ← lintegral_map' hF.aemeasurable hg]
  refine (lintegral_mono' hle le_rfl).trans_eq ?_
  rw [lintegral_smul_measure, smul_eq_mul]

/-- The volume of a compact submanifold is finite. -/
theorem isFiniteMeasure_vol (hM : IsCompact M) (hs : IsSmoothSubmanifold n M) :
    IsFiniteMeasure (vol n M) := by
  obtain ⟨C, hC⟩ := exists_lintegral_le_chart m n
  obtain ⟨ρ, hρ, -, hchart⟩ := exists_graphChart hM hs
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun a : M ↦ ball a ρ)
    (fun _ ↦ isOpen_ball) fun x _ ↦ mem_iUnion.2 ⟨x, mem_ball_self hρ⟩
  refine ⟨(measure_mono ht).trans_lt (measure_biUnion_lt_top t.finite_toSet fun a _ ↦ ?_)⟩
  obtain ⟨P, g, h⟩ := hchart a a.property
  have h1 := hC M a ρ P g h ρ le_rfl (fun _ ↦ 1) measurable_const
  rw [setLIntegral_one, setLIntegral_one, volume_cube n hρ.le] at h1
  exact (measure_mono fun y (hy : y ∈ ball a ρ) ↦ (mem_ball.1 hy).le).trans_lt
    (h1.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top))

/-- The volume of a ball is at most `C rⁿ`. -/
theorem exists_vol_ball_le (hM : IsCompact M) (hs : IsSmoothSubmanifold n M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : M) (r : ℝ), 0 < r → (vol n M).real (closedBall x r) ≤ C * r ^ n := by
  obtain ⟨C, hC⟩ := exists_lintegral_le_chart m n
  obtain ⟨ρ, hρ, -, hchart⟩ := exists_graphChart hM hs
  have := isFiniteMeasure_vol hM hs
  set V := (vol n M).real univ
  have : 0 ≤ V := measureReal_nonneg
  refine ⟨C * 2 ^ n + V / ρ ^ n + 1, by positivity, fun x r hr ↦ ?_⟩
  have hrn : 0 ≤ r ^ n := by positivity
  rcases le_or_gt r ρ with hrρ | hrρ
  · obtain ⟨P, g, h⟩ := hchart x x.property
    have h1 := hC M x ρ P g h r hrρ (fun _ ↦ 1) measurable_const
    rw [setLIntegral_one, setLIntegral_one, volume_cube n hr.le] at h1
    have h2 : (vol n M).real (closedBall x r) ≤ C * (2 * r) ^ n := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h1.trans_eq ?_)
      rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    refine h2.trans ?_
    rw [mul_pow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hrn
    have : 0 ≤ V / ρ ^ n := by positivity
    linarith
  · have h1 : (vol n M).real (closedBall x r) ≤ V := measureReal_mono (subset_univ _)
    have h2 : V ≤ V / ρ ^ n * r ^ n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      gcongr
    refine (h1.trans h2).trans (mul_le_mul_of_nonneg_right ?_ hrn)
    have : (0 : ℝ) ≤ C * 2 ^ n := by positivity
    linarith

/-- The volume of a ball of radius at most `1` is at least `c rⁿ`. -/
theorem exists_le_vol_ball (hM : IsCompact M) (hs : IsSmoothSubmanifold n M) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : M) (r : ℝ), 0 < r → r ≤ 1 → c * r ^ n ≤ (vol n M).real (ball x r) := by
  obtain ⟨C, hC⟩ := exists_lintegral_chart_le m n
  obtain ⟨ρ, hρ, hρ1, hchart⟩ := exists_graphChart hM hs
  have := isFiniteMeasure_vol hM hs
  set d : ℝ := 2 * (n + 1) with hd
  have hd0 : 0 < d := by positivity
  refine ⟨(ρ / d) ^ n / (C + 1), by positivity, fun x r hr hr1 ↦ ?_⟩
  -- it is enough to treat the radius `ρ r`
  set t := ρ * r
  have ht : 0 < t := by positivity
  have htρ : t ≤ ρ := mul_le_of_le_one_right hρ.le hr1
  have htr : t ≤ r := mul_le_of_le_one_left hr.le hρ1
  obtain ⟨P, g, h⟩ := hchart x x.property
  set s := t / (2 * d) with hs'
  have hs0 : 0 ≤ s := by positivity
  have hds : (n + 1) * s = t / 4 := by rw [hs', hd]; field_simp; ring
  have hsρ : s ≤ ρ := by
    have : s ≤ t := div_le_self ht.le (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    exact this.trans htρ
  have hsub : cube n s ⊆ cube n ρ := fun u hu i ↦ (hu i).trans hsρ
  have h1 := hC M x ρ P g h (cube n s) hsub (isCompact_cube n s).measurableSet (fun _ ↦ 1)
    measurable_const
  rw [setLIntegral_one, setLIntegral_one, volume_cube n hs0] at h1
  have h2 : {y : M | (y : Rn m) ∈ g '' cube n s} ⊆ ball x r := by
    rintro y ⟨u, hu, huy⟩
    have h0 : (0 : Rn n) ∈ cube n ρ := fun i ↦ by simpa using hρ.le
    have h3 := h.dist_le u (hsub hu) 0 h0
    rw [h.map_zero, dist_zero_right, huy] at h3
    have h4 : ‖u‖ ≤ t / 4 := hds ▸ norm_le_succ_mul hs0 hu
    rw [mem_ball, Subtype.dist_eq]
    linarith
  have h3 : ENNReal.ofReal ((2 * s) ^ n) ≤ C * vol n M (ball x r) :=
    h1.trans (by gcongr)
  have h4 : (2 * s) ^ n ≤ C * (vol n M).real (ball x r) := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)) h3
    rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.coe_toReal] at this
  have h5 : 2 * s = ρ / d * r := by
    rw [hs']; field_simp; ring
  rw [h5, mul_pow] at h4
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine h4.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) measureReal_nonneg

/-- The volume of a compact submanifold charges every nonempty open set. -/
theorem isOpenPosMeasure_vol (hM : IsCompact M) (hs : IsSmoothSubmanifold n M) :
    (vol n M).IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x, hx⟩ h0 ↦ ?_⟩
  obtain ⟨c, hc, h⟩ := exists_le_vol_ball hM hs
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hU x hx
  have h1 := h x (min r 1) (lt_min hr one_pos) (min_le_right _ _)
  have h2 : (vol n M).real (ball x (min r 1)) = 0 := by
    rw [measureReal_def, measure_mono_null ((ball_subset_ball (min_le_left _ _)).trans hsub) h0,
      ENNReal.toReal_zero]
  have : 0 < c * min r 1 ^ n := mul_pos hc (pow_pos (lt_min hr one_pos) n)
  linarith

/-- A function of `H_k(M)` that vanishes almost everywhere is zero. -/
theorem isL2Space_vol (hM : IsCompact M) (hs : IsSmoothSubmanifold n M) (k : ℕ) :
    IsL2Space (polySpace M k) (vol n M) := by
  have := isFiniteMeasure_vol hM hs
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  have := isOpenPosMeasure_vol hM hs
  refine ⟨finiteDimensional_polySpace k, fun f hf ↦ ?_, fun f hf h0 ↦ ?_⟩
  · exact (continuous_of_mem_polySpace hf).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace f)
  · exact ((continuous_of_mem_polySpace hf).ae_eq_iff_eq (vol n M) continuous_zero).1 h0

end RealSampling
