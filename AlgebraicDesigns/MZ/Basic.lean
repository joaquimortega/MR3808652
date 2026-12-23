/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.MZ.Tube
public import AlgebraicDesigns.Geometry.Normal

/-!
# Marcinkiewicz–Zygmund inequalities

Theorem 2.4 and Corollaries 3.2 and 2.6 of the paper. Theorem 2.4 compares the average with the
integral on each set of the partition, bounds the error by the tangential gradient at suitable
points, and estimates these gradients by Cauchy inequalities on the complex tube. Corollary 3.2
applies it to the components of a vector, and Corollary 2.6 to the polynomials that represent the
tangential gradient. The file also has the linear structure of the tangential gradient and the
integrability of continuous functions for `μ_M`. See `blueprint/M06_MZ.md`.

## Implementation notes

* SIMPLIFICATION: the bounded overlap of the balls of `ℂⁿ` uses the measure of the sets `R i` of the
  partition, not of disjoint inner balls as in the paper.
* In Corollary 2.6 the constant is `K = 2 √n w₁ / w₀`, where `w₀ ≤ W ≤ w₁` on `M` for the factor
  `W` of `exists_polynomial_gradient`.
* NOTEBOOK: Corollary 2.6 needs Corollary 3.2 for vectors with `m = n` components, and `n` can be
  larger than `2 d` (a curve in `ℝ³`). So Corollary 3.2 is stated for all `m`, with `√m` in the
  constant, and `√d` must be `√n` in Corollary 2.6.
* NOTEBOOK: for `t = 0` and `k ≥ 1` Corollary 3.2 is false (every `N` would be allowed), so it
  asks `1 ≤ t`.
-/

open MeasureTheory Metric Set Filter Topology RealSampling
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

variable {n d : ℕ} {ι : Type*} {p : ι → MvPolynomial (Fin n) ℝ} {M : Set (Rn n)}

/-- A continuous function on a compact submanifold is integrable for `μ_M`. -/
theorem integrable_normVol_of_continuous (hM : IsCompact M) (hne : M.Nonempty)
    (hs : IsSmoothSubmanifold d M) {E : Type*} [NormedAddCommGroup E] {f : M → E}
    (hf : Continuous f) : Integrable f (normVol d M) := by
  have := isProbabilityMeasure_normVol hM hne hs
  have := isCompact_iff_compactSpace.1 hM
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem differentiableAt_evalAt (P : MvPolynomial (Fin n) ℝ) (z : Rn n) :
    DifferentiableAt ℝ (evalAt P) z :=
  (contDiff_eval P).contDiffAt.differentiableAt (by simp)

/-- The tangential gradient at a point of `M` as a linear map of the polynomial. -/
def tangentialGradientₗ (M : Set (Rn n)) (x : M) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] Rn n where
  toFun P := tangentialGradient M P x
  map_add' P Q := by
    have h : gradient (evalAt (P + Q)) (x : Rn n) =
        gradient (evalAt P) x + gradient (evalAt Q) x := by
      have e : evalAt (P + Q) = evalAt P + evalAt Q := by
        funext z; simp
      rw [gradient, gradient, gradient, e,
        fderiv_add (differentiableAt_evalAt P _) (differentiableAt_evalAt Q _), map_add]
    unfold tangentialGradient
    rw [← map_add]
    exact congrArg _ h
  map_smul' c P := by
    have h : gradient (evalAt (c • P)) (x : Rn n) = c • gradient (evalAt P) x := by
      have e : evalAt (c • P) = c • evalAt P := by
        funext z; simp
      rw [gradient, gradient, e, fderiv_const_smul (differentiableAt_evalAt P _), map_smulₛₗ]
      simp
    unfold tangentialGradient
    rw [RingHom.id_apply, ← map_smul]
    exact congrArg _ h

@[simp]
theorem tangentialGradientₗ_apply (x : M) (P : MvPolynomial (Fin n) ℝ) :
    tangentialGradientₗ M x P = tangentialGradient M P x := rfl

/-- The tangential gradient of a constant vanishes. -/
theorem tangentialGradient_C (c : ℝ) (x : M) :
    tangentialGradient M (MvPolynomial.C c) x = 0 := by
  simp [tangentialGradient]

private theorem continuous_aeval_coe (P : MvPolynomial (Fin n) ℝ) :
    Continuous fun z : Cn n ↦ MvPolynomial.aeval (fun j ↦ z j) P := by
  simp only [MvPolynomial.aeval_def, ← MvPolynomial.eval_map]
  exact (MvPolynomial.continuous_eval _).comp
    (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i)

private theorem isClosed_complexZeroSet (p : ι → MvPolynomial (Fin n) ℝ) :
    IsClosed (complexZeroSet p) := by
  simp only [complexZeroSet, ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_eq (continuous_aeval_coe (p i)) continuous_const

private theorem dist_toCn (x y : Rn n) : dist (toCn x) (toCn y) = dist x y := by
  have h : toCn x - toCn y = toCn (x - y) := by
    ext i
    simp [toCn]
  rw [dist_eq_norm, dist_eq_norm, h, norm_toCn]

/-- At most `b 3 ^ d N / t ^ d` of the balls of radius `1 / t` of `ℂⁿ` around the points `x i`
have a common point. -/
private theorem card_overlap_le (hM : IsCompact M) (hc : IsConnected M)
    (hs : IsSmoothSubmanifold d M) {b : ℝ}
    (hb : ∀ (x : M) (r : ℝ), 0 < r → (normVol d M).real (closedBall x r) ≤ b * r ^ d)
    {t : ℕ} (ht : 1 ≤ t) {N : ℕ} {R : Fin N → Set M} (hR : IsAreaRegularPartition d M R)
    {x : Fin N → M} (hx : ∀ i, ∀ y ∈ R i, geodesicDist M (x i) y ≤ 1 / t) (z : Cn n)
    (I : Finset (Fin N)) (hI : ∀ i ∈ I, z ∈ closedBall (toCn (x i : Rn n)) (1 / t))
    (hne : I.Nonempty) : (I.card : ℝ) ≤ b * (3 / t) ^ d * N := by
  have := isProbabilityMeasure_normVol hM hc.nonempty hs
  obtain ⟨C, -, hC⟩ := exists_geodesicDist_le hM hc hs
  obtain ⟨i₀, hi₀⟩ := hne
  have : (0 : ℝ) < t := by exact_mod_cast ht
  have hN : (0 : ℝ) < N := by exact_mod_cast i₀.pos
  have hsub : (⋃ i ∈ I, R i) ⊆ closedBall (x i₀) (3 / t) := by
    refine iUnion₂_subset fun i hi y hy ↦ ?_
    have h1 : dist (x i) y ≤ 1 / t := (hC _ _).1.trans (hx i y hy)
    have h2 : dist (x i) (x i₀) ≤ 1 / t + 1 / t := by
      rw [Subtype.dist_eq, ← dist_toCn]
      exact (dist_triangle_left _ _ z).trans (add_le_add (hI i hi) (hI i₀ hi₀))
    rw [mem_closedBall]
    calc dist y (x i₀) ≤ dist (x i) y + dist (x i) (x i₀) := dist_triangle_left _ _ _
      _ ≤ 1 / t + (1 / t + 1 / t) := add_le_add h1 h2
      _ = 3 / t := by ring
  have hmeas : (normVol d M).real (⋃ i ∈ I, R i) = I.card * (N : ℝ)⁻¹ := by
    rw [measureReal_biUnion_finset₀ (fun i _ j _ hij ↦ hR.measure_inter i j hij)
      (fun i _ ↦ (hR.isClosed i).measurableSet.nullMeasurableSet)]
    simp [measureReal_def, hR.measure_eq]
  have := (measureReal_mono hsub).trans (hb (x i₀) (3 / t) (by positivity))
  rwa [hmeas, ← div_eq_mul_inv, div_le_iff₀ hN] at this

private theorem sum_setLIntegral_le {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    {μ : Measure α} {B : κ → Set α} {U : Set α} (hB : ∀ i, MeasurableSet (B i))
    (hU : MeasurableSet U) (hBU : ∀ i, B i ⊆ U) {f : α → ℝ≥0∞} (hf : Measurable f) {m : ℝ}
    (hm : ∀ z (I : Finset κ), (∀ i ∈ I, z ∈ B i) → I.Nonempty → (I.card : ℝ) ≤ m) :
    ∑ i, ∫⁻ z in B i, f z ∂μ ≤ ENNReal.ofReal m * ∫⁻ z in U, f z ∂μ := by
  classical
  simp_rw [← fun i ↦ lintegral_indicator (μ := μ) (hB i) f]
  rw [← lintegral_finsetSum _ fun i _ ↦ hf.indicator (hB i), ← lintegral_indicator hU,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z ↦ ?_
  set I := Finset.univ.filter fun i ↦ z ∈ B i
  have hsum : ∑ i, (B i).indicator f z = I.card * f z := by
    simp only [indicator_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  rcases I.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨i, hi⟩ := h
  have hzU : z ∈ U := hBU i (Finset.mem_filter.1 hi).2
  rw [indicator_of_mem hzU]
  gcongr
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (hm z I (fun j hj ↦ (Finset.mem_filter.1 hj).2) ⟨i, hi⟩)

/-- The sum of the gradients at one point near each set of an area regular partition: this is the
bound of (5) in the proof of Theorem 2.4. Each point `x i` is at geodesic distance at most
`1 / t` from all the points of `R i`. -/
theorem IsAlgebraicManifold.exists_sum_gradient_le (hM : IsAlgebraicManifold d p M) :
    ∃ (C : ℝ) (t₀ : ℕ), 0 < C ∧ 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t → ∀ (N : ℕ) (R : Fin N → Set M),
      IsAreaRegularPartition d M R → ∀ x : Fin N → M,
        (∀ i, ∀ y ∈ R i, geodesicDist M (x i) y ≤ 1 / t) → ∀ P : MvPolynomial (Fin n) ℝ,
          P.totalDegree ≤ t → (N : ℝ)⁻¹ * ∑ i, ‖tangentialGradient M P (x i)‖ ≤
            C * t * ∫ y, |polyFun M P y| ∂normVol d M := by
  obtain ⟨C₁, hC₁, hcauchy⟩ := hM.exists_cauchy
  obtain ⟨C₃, t₀, hC₃, ht₀, htube⟩ := lemma3_1 hM
  have hne : M.Nonempty := hM.isConnected.nonempty
  have hs := hM.isSmoothSubmanifold
  obtain ⟨_, b, -, hb, hball⟩ := exists_normVol_ball hM.isCompact hne hs
  refine ⟨C₁ * (b * 3 ^ d) * C₃, t₀, by positivity, ht₀, fun t ht N R hR x hx P hP ↦ ?_⟩
  have ht1 : 1 ≤ t := ht₀.trans ht
  have : (0 : ℝ) < t := by exact_mod_cast ht1
  set J := ∫ y, |polyFun M P y| ∂normVol d M
  have : 0 ≤ J := integral_nonneg fun _ ↦ abs_nonneg _
  have hsum : ∑ i, ‖tangentialGradient M P (x i)‖ ≤
      C₁ * (t : ℝ) ^ (2 * d + 1) * (b * (3 / t) ^ d * N) * (C₃ / (t : ℝ) ^ d * J) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
    refine (Finset.sum_le_sum fun i _ ↦ hcauchy t ht1 P (x i)).trans ?_
    rw [← Finset.mul_sum, mul_assoc (C₁ * _), ENNReal.ofReal_mul (p := C₁ * _) (by positivity),
      ENNReal.ofReal_mul (p := b * (3 / t) ^ d * N) (by positivity)]
    refine mul_le_mul_right ?_ _
    refine (sum_setLIntegral_le (U := complexTube p M (1 / t))
      (m := b * (3 / t) ^ d * N) (fun i ↦ ?_) ?_ (fun i ↦ ?_)
      (continuous_aeval_coe P).eNorm.measurable fun z I hI hIne ↦ ?_).trans
      (mul_le_mul_right (htube t ht P hP) _)
    · exact ((isClosed_complexZeroSet p).inter isClosed_closedBall).measurableSet
    · exact ((isClosed_complexZeroSet p).inter isClosed_cthickening).measurableSet
    · exact inter_subset_inter_right _
        (closedBall_subset_cthickening (mem_image_of_mem _ (x i).property) _)
    · exact card_overlap_le hM.isCompact hM.isConnected hs (fun y r hr ↦ (hball y r hr).1) ht1
        hR hx z I (fun i hi ↦ (hI i hi).2) hIne
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  have h1 : (N : ℝ)⁻¹ * N ≤ 1 := inv_mul_le_one
  have h2 : C₁ * (t : ℝ) ^ (2 * d + 1) * (b * (3 / t) ^ d * N) * (C₃ / (t : ℝ) ^ d * J) =
      N * (C₁ * (b * 3 ^ d) * C₃ * t * J) := by
    rw [div_pow, pow_succ, two_mul, pow_add]
    field_simp
  rw [h2, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) h1

/-- The error of the quadrature with one point in each set of an area regular partition. -/
private theorem average_sub_integral (hM : IsCompact M) (hne : M.Nonempty)
    (hs : IsSmoothSubmanifold d M) {N : ℕ} {R : Fin N → Set M}
    (hR : IsAreaRegularPartition d M R) (x : Fin N → M) {f : M → ℝ} (hf : Continuous f) :
    (N : ℝ)⁻¹ * ∑ i, f (x i) - ∫ z, f z ∂normVol d M =
      ∑ i, ∫ z in R i, (f (x i) - f z) ∂normVol d M := by
  have := isProbabilityMeasure_normVol hM hne hs
  have hint := integrable_normVol_of_continuous hM hne hs hf
  have h : ∫ z, f z ∂normVol d M = ∑ i, ∫ z in R i, f z ∂normVol d M := by
    rw [← setIntegral_univ, ← hR.iUnion_eq,
      integral_iUnion_ae (fun i ↦ (hR.isClosed i).measurableSet.nullMeasurableSet)
        (fun i j hij ↦ hR.measure_inter i j hij) hint.integrableOn, tsum_fintype]
  have hc : ∀ i, ∫ z in R i, (f (x i) - f z) ∂normVol d M =
      (N : ℝ)⁻¹ * f (x i) - ∫ z in R i, f z ∂normVol d M := fun i ↦ by
    rw [integral_sub (integrable_const _) hint.integrableOn, setIntegral_const, measureReal_def,
      hR.measure_eq, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  simp_rw [hc]
  rw [h, Finset.sum_sub_distrib, Finset.mul_sum]

/-- A point of the ball of centre `y` and radius `3 r` where the tangential gradient is maximal. -/
private theorem exists_max_gradient (hM : IsCompact M) (hc : IsConnected M)
    (hs : IsSmoothSubmanifold d M) (P : MvPolynomial (Fin n) ℝ) (y : M) {r : ℝ} (hr : 0 ≤ r) :
    ∃ x' : M, geodesicDist M y x' ≤ 3 * r ∧ ∀ w : M, geodesicDist M y w ≤ 3 * r →
      ‖tangentialGradient M P w‖ ≤ ‖tangentialGradient M P x'‖ := by
  have := isCompact_iff_compactSpace.1 hM
  obtain ⟨C, -, hC⟩ := exists_geodesicDist_le hM hc hs
  have hcont : Continuous (geodesicDist M y) := by
    refine (LipschitzWith.of_le_add_mul' C fun z w ↦ ?_).continuous
    have h1 := geodesicDist_triangle hM hc hs y w z
    rw [geodesicDist_comm w z] at h1
    exact h1.trans (by gcongr; exact (hC z w).2)
  obtain ⟨x', hx', hmax⟩ := (isClosed_le hcont continuous_const).isCompact.exists_isMaxOn
    (s := {z : M | geodesicDist M y z ≤ 3 * r})
    ⟨y, by simpa [geodesicDist_self] using hr⟩
    (continuous_tangentialGradient hM hs P).norm.continuousOn
  exact ⟨x', hx', fun w hw ↦ hmax hw⟩

/-- **(5)** in the proof of Theorem 2.4, in two forms: the first one is for the integrals of
`|P(x_i) - P|`, the second one, without absolute values, is used in Lemma 3.3. The points `x' i`,
where `|∇_M P|` is large, are in the ball with the centre of the ball that contains `R i` and three
times its radius. -/
theorem exists_sum_integral_sub_le (hM : IsCompact M) (hc : IsConnected M)
    (hs : IsSmoothSubmanifold d M) (P : MvPolynomial (Fin n) ℝ) {N : ℕ} {R : Fin N → Set M}
    (hR : IsAreaRegularPartition d M R) {r : ℝ} {y : Fin N → M}
    (hy : ∀ i, R i ⊆ geodesicBall (y i) r) {x : Fin N → M} (hx : ∀ i, x i ∈ R i) :
    ∃ x' : Fin N → M, (∀ i, geodesicDist M (y i) (x' i) ≤ 3 * r) ∧
      ∑ i, ∫ z in R i, |polyFun M P (x i) - polyFun M P z| ∂normVol d M ≤
        2 * r * ((N : ℝ)⁻¹ * ∑ i, ‖tangentialGradient M P (x' i)‖) ∧
      |(N : ℝ)⁻¹ * ∑ i, polyFun M P (x i) - ∫ z, polyFun M P z ∂normVol d M| ≤
        2 * r * ((N : ℝ)⁻¹ * ∑ i, ‖tangentialGradient M P (x' i)‖) := by
  have hne : M.Nonempty := hc.nonempty
  have := isProbabilityMeasure_normVol hM hne hs
  have hr : ∀ _ : Fin N, 0 ≤ r := fun i ↦
    ENNReal.toReal_nonneg.trans (le_of_lt (hy i (hx i)))
  choose x' hx' hmax using fun i ↦ exists_max_gradient hM hc hs P (y i) (hr i)
  have hcont := continuous_polyFun (M := M) P
  have hbound : ∀ i, ∫ z in R i, |polyFun M P (x i) - polyFun M P z| ∂normVol d M ≤
      2 * r * ((N : ℝ)⁻¹ * ‖tangentialGradient M P (x' i)‖) := fun i ↦ by
    have hpt : ∀ z ∈ R i, ‖|polyFun M P (x i) - polyFun M P z|‖ ≤
        ‖tangentialGradient M P (x' i)‖ * (2 * r) := fun z hz ↦ by
      have hd2 : geodesicDist M (x i) z < 2 * r := by
        refine (geodesicDist_triangle hM hc hs _ (y i) _).trans_lt ?_
        rw [geodesicDist_comm (x i), two_mul]
        exact add_lt_add (hy i (hx i)) (hy i hz)
      rw [Real.norm_eq_abs, abs_abs]
      refine (abs_polyFun_sub_le hM hc hs P (r := 2 * r) hd2 fun w hw ↦ hmax i w ?_).trans
        (mul_le_mul_of_nonneg_left hd2.le (norm_nonneg _))
      refine (geodesicDist_triangle hM hc hs _ (x i) _).trans ?_
      have h1 : geodesicDist M (y i) (x i) < r := hy i (hx i)
      have h2 : geodesicDist M (x i) w < 2 * r := hw
      linarith
    have h := norm_setIntegral_le_of_norm_le_const (measure_lt_top (normVol d M) (R i)) hpt
    rw [measureReal_def, hR.measure_eq, ENNReal.toReal_inv, ENNReal.toReal_natCast] at h
    exact (le_abs_self _).trans (h.trans_eq (by ring))
  have hsum : ∑ i, ∫ z in R i, |polyFun M P (x i) - polyFun M P z| ∂normVol d M ≤
      2 * r * ((N : ℝ)⁻¹ * ∑ i, ‖tangentialGradient M P (x' i)‖) := by
    refine (Finset.sum_le_sum fun i _ ↦ hbound i).trans_eq ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  refine ⟨x', hx', hsum, ?_⟩
  rw [average_sub_integral hM hne hs hR x hcont]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ abs_integral_le_integral_abs).trans hsum)

private theorem mul_rpow_neg_le {d t N : ℕ} (hd : 0 < d) (ht : 0 < t) (hN : 0 < N) {c : ℝ}
    (hc : 0 ≤ c) (h : c ^ d * (t : ℝ) ^ d ≤ N) :
    c * (N : ℝ) ^ (-(1 / d : ℝ)) ≤ 1 / t := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : c * t ≤ (N : ℝ) ^ ((d : ℝ)⁻¹) := by
    rw [← mul_pow] at h
    have := Real.rpow_le_rpow (by positivity) h (inv_nonneg.2 d.cast_nonneg)
    rwa [Real.pow_rpow_inv_natCast (by positivity) hd.ne'] at this
  rw [Real.rpow_neg hN'.le, one_div (d : ℝ), ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) ht', one_mul]
  exact h1

/-- Theorem 2.4 for large degrees. -/
private theorem theorem2_4_large (hM : IsAlgebraicManifold d p M) (hd : 0 < d) {c₂ : ℝ}
    (hc₂ : 0 < c₂) :
    ∃ (A : ℝ) (t₀ : ℕ), 0 < A ∧ 1 ≤ t₀ ∧ ∀ t N : ℕ, t₀ ≤ t → A * (t : ℝ) ^ d ≤ N →
      ∀ R : Fin N → Set M, IsAreaRegularPartition d M R →
        (∀ i, ∃ y : M, R i ⊆ geodesicBall y (c₂ * (N : ℝ) ^ (-(1 / d : ℝ)))) →
          ∀ x : Fin N → M, (∀ i, x i ∈ R i) → ∀ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ t →
            |(N : ℝ)⁻¹ * ∑ i, |polyFun M P (x i)| - ∫ y, |polyFun M P y| ∂normVol d M| ≤
              1 / 2 * ∫ y, |polyFun M P y| ∂normVol d M := by
  obtain ⟨C, t₀, hC, ht₀, hgrad⟩ := hM.exists_sum_gradient_le
  refine ⟨max ((4 * c₂) ^ d) ((4 * C * c₂) ^ d), t₀, lt_max_of_lt_left (by positivity), ht₀,
    fun t N ht hN R hR hball x hx P hP ↦ ?_⟩
  have hcpt := hM.isCompact
  have hcon := hM.isConnected
  have hs := hM.isSmoothSubmanifold
  have ht1 : 0 < t := ht₀.trans ht
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht1
  have hN0 : 0 < N := by
    have : (0 : ℝ) < N := lt_of_lt_of_le
      (mul_pos (lt_max_of_lt_left (by positivity)) (by positivity)) hN
    exact_mod_cast this
  set r := c₂ * (N : ℝ) ^ (-(1 / d : ℝ)) with hr
  have h4 : 4 * r ≤ 1 / t := by
    rw [hr, ← mul_assoc]
    exact mul_rpow_neg_le hd ht1 hN0 (by positivity)
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hN)
  have h4C : 4 * C * r ≤ 1 / t := by
    rw [hr, ← mul_assoc]
    exact mul_rpow_neg_le hd ht1 hN0 (by positivity)
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hN)
  choose y hy using hball
  obtain ⟨x', hx', hsum, -⟩ := exists_sum_integral_sub_le hcpt hcon hs P hR hy hx
  have hg := hgrad t ht N R hR x' (fun i z hz ↦ by
    have h1 := geodesicDist_triangle hcpt hcon hs (x' i) (y i) z
    rw [geodesicDist_comm (x' i) (y i)] at h1
    have h2 : geodesicDist M (y i) z < r := hy i hz
    linarith [hx' i]) P hP
  set J := ∫ y, |polyFun M P y| ∂normVol d M with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun _ ↦ abs_nonneg _
  have hrC : 2 * r * (C * t) ≤ 1 / 2 := by
    have := (le_div_iff₀ ht').1 h4C
    linarith
  rw [hJ, average_sub_integral hcpt hcon.nonempty hs hR x
    (f := fun z ↦ |polyFun M P z|) (continuous_polyFun P).abs, ← hJ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hint := integrable_normVol_of_continuous hcpt hcon.nonempty hs
    (continuous_polyFun (M := M) P)
  refine (Finset.sum_le_sum fun i _ ↦ abs_integral_le_integral_abs.trans ?_).trans
    (hsum.trans ((mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_))
  · have := isProbabilityMeasure_normVol hcpt hcon.nonempty hs
    exact integral_mono
      ((integrable_const _).sub hint.abs.integrableOn).abs
      ((integrable_const _).sub hint.integrableOn).abs
      fun z ↦ abs_abs_sub_abs_le_abs_sub _ _
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hrC hJ0

/-- **Theorem 2.4** (Marcinkiewicz–Zygmund inequalities). If `N ≥ A t^d`, `R` is an area regular
partition with each set in a ball of radius `c₂ N^{-1/d}`, and `x_i ∈ R_i`, then the average of
`|P(x_i)|` is between `1/2` and `3/2` times the integral of `|P|`, for `P` of degree at most `t`.
Only the outer balls of (2) are needed. -/
theorem theorem2_4 (hM : IsAlgebraicManifold d p M) (hd : 0 < d) {c₂ : ℝ} (hc₂ : 0 < c₂) :
    ∃ A : ℝ, 0 < A ∧ ∀ t N : ℕ, A * (t : ℝ) ^ d ≤ N → ∀ R : Fin N → Set M,
      IsAreaRegularPartition d M R →
        (∀ i, ∃ y : M, R i ⊆ geodesicBall y (c₂ * (N : ℝ) ^ (-(1 / d : ℝ)))) →
          ∀ x : Fin N → M, (∀ i, x i ∈ R i) → ∀ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ t →
            1 / 2 * ∫ y, |polyFun M P y| ∂normVol d M ≤ (N : ℝ)⁻¹ * ∑ i, |polyFun M P (x i)| ∧
              (N : ℝ)⁻¹ * ∑ i, |polyFun M P (x i)| ≤
                3 / 2 * ∫ y, |polyFun M P y| ∂normVol d M := by
  obtain ⟨A₀, t₀, hA₀, ht₀, hlarge⟩ := theorem2_4_large hM hd hc₂
  have hne : M.Nonempty := hM.isConnected.nonempty
  have := isProbabilityMeasure_normVol hM.isCompact hne hM.isSmoothSubmanifold
  have ht₀' : (1 : ℝ) ≤ (t₀ : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast ht₀)
  refine ⟨A₀ * (t₀ : ℝ) ^ d, by positivity, fun t N hN R hR hball x hx P hP ↦ ?_⟩
  set J := ∫ y, |polyFun M P y| ∂normVol d M with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun _ ↦ abs_nonneg _
  suffices h : |(N : ℝ)⁻¹ * ∑ i, |polyFun M P (x i)| - J| ≤ 1 / 2 * J by
    rw [abs_le] at h
    constructor <;> linarith [h.1, h.2]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · obtain ⟨c, rfl⟩ : ∃ c, P = MvPolynomial.C c :=
      ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hP)⟩
    have hN0 : (N : ℝ) ≠ 0 := by
      obtain ⟨z, hz⟩ := hne
      have : (⟨z, hz⟩ : M) ∈ ⋃ i, R i := hR.iUnion_eq ▸ mem_univ _
      obtain ⟨i, -⟩ := mem_iUnion.1 this
      exact_mod_cast i.pos.ne'
    have hc : ∀ y, polyFun M (MvPolynomial.C c) y = c := fun y ↦ MvPolynomial.eval_C c
    have hJc : J = |c| := by simp [hJ, hc]
    simp [hc, hJc, hN0]
  rcases le_or_gt t₀ t with htt | htt
  · refine hlarge t N htt (le_trans ?_ hN) R hR hball x hx P hP
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hA₀.le ht₀') (by positivity)
  · refine hlarge t₀ N le_rfl (le_trans ?_ hN) R hR hball x hx P (hP.trans htt.le)
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast ht))

/-- The vector `Q(x) = (Q₁(x), …, Q_m(x))`. -/
def polyVec {m : ℕ} (M : Set (Rn n)) (Q : Fin m → MvPolynomial (Fin n) ℝ) (x : M) : Rn m :=
  WithLp.toLp 2 fun j ↦ polyFun M (Q j) x

private theorem continuous_polyVec {m : ℕ} (Q : Fin m → MvPolynomial (Fin n) ℝ) :
    Continuous (polyVec M Q) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ continuous_polyFun (Q j))

private theorem norm_le_sum_abs {m : ℕ} (v : Rn m) : ‖v‖ ≤ ∑ j, |v j| := by
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).2 ?_
  simpa only [Real.norm_eq_abs] using
    Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) fun j _ ↦ abs_nonneg (v j)

private theorem sum_abs_le_sqrt_mul_norm {m : ℕ} (v : Rn m) : ∑ j, |v j| ≤ √m * ‖v‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_mul m.cast_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  simpa only [Real.norm_eq_abs, Finset.card_univ, Fintype.card_fin] using
    sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j ↦ |v j|)

/-- The passage from the components to the vector in Corollary 3.2. -/
private theorem vector_bounds (hM : IsCompact M) (hne : M.Nonempty)
    (hs : IsSmoothSubmanifold d M) {N m : ℕ} (x : Fin N → M)
    (Q : Fin m → MvPolynomial (Fin n) ℝ)
    (h : ∀ j, 1 / 2 * ∫ y, |polyFun M (Q j) y| ∂normVol d M ≤
          (N : ℝ)⁻¹ * ∑ i, |polyFun M (Q j) (x i)| ∧
        (N : ℝ)⁻¹ * ∑ i, |polyFun M (Q j) (x i)| ≤
          3 / 2 * ∫ y, |polyFun M (Q j) y| ∂normVol d M) :
    ∫ y, ‖polyVec M Q y‖ ∂normVol d M ≤ 2 * √m * ((N : ℝ)⁻¹ * ∑ i, ‖polyVec M Q (x i)‖) ∧
      (N : ℝ)⁻¹ * ∑ i, ‖polyVec M Q (x i)‖ ≤
        3 / 2 * √m * ∫ y, ‖polyVec M Q y‖ ∂normVol d M := by
  have hint : ∀ j, Integrable (fun y ↦ |polyFun M (Q j) y|) (normVol d M) := fun j ↦
    (integrable_normVol_of_continuous hM hne hs (continuous_polyFun (Q j))).abs
  have hintv : Integrable (fun y ↦ ‖polyVec M Q y‖) (normVol d M) :=
    (integrable_normVol_of_continuous hM hne hs (continuous_polyVec Q)).norm
  have hsint := integrable_finsetSum Finset.univ fun j _ ↦ hint j
  set S := (N : ℝ)⁻¹ * ∑ i, ‖polyVec M Q (x i)‖ with hS
  set T := ∑ j, (N : ℝ)⁻¹ * ∑ i, |polyFun M (Q j) (x i)| with hT
  have hTeq : T = (N : ℝ)⁻¹ * ∑ i, ∑ j, |polyVec M Q (x i) j| := by
    rw [hT, ← Finset.mul_sum, Finset.sum_comm]
    rfl
  have hST : S ≤ T := by
    rw [hTeq]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ norm_le_sum_abs _)
      (by positivity)
  have hTS : T ≤ √m * S := by
    rw [hTeq, hS, mul_left_comm, Finset.mul_sum _ _ (√m)]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ sum_abs_le_sqrt_mul_norm _) (by positivity)
  constructor
  · have h1 : ∫ y, ‖polyVec M Q y‖ ∂normVol d M ≤
        ∑ j, ∫ y, |polyFun M (Q j) y| ∂normVol d M := by
      rw [← integral_finsetSum _ fun j _ ↦ hint j]
      exact integral_mono hintv hsint fun y ↦ norm_le_sum_abs _
    have h2 : ∑ j, ∫ y, |polyFun M (Q j) y| ∂normVol d M ≤ 2 * T := by
      rw [hT, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ by linarith [(h j).1]
    linarith
  · have h1 : T ≤ 3 / 2 * ∑ j, ∫ y, |polyFun M (Q j) y| ∂normVol d M := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ (h j).2
    have h2 : ∑ j, ∫ y, |polyFun M (Q j) y| ∂normVol d M ≤
        √m * ∫ y, ‖polyVec M Q y‖ ∂normVol d M := by
      rw [← integral_finsetSum _ fun j _ ↦ hint j, ← integral_const_mul]
      exact integral_mono hsint (hintv.const_mul _) fun y ↦ sum_abs_le_sqrt_mul_norm (polyVec M Q y)
    linarith

/-- **Corollary 3.2**, for vectors with any number `m` of components; the constant `A` does not
depend on `m`. -/
theorem corollary3_2 (hM : IsAlgebraicManifold d p M) (hd : 0 < d) (k : ℕ) {c₂ : ℝ}
    (hc₂ : 0 < c₂) :
    ∃ A : ℝ, 0 < A ∧ ∀ t N : ℕ, 1 ≤ t → A * (t : ℝ) ^ d ≤ N → ∀ R : Fin N → Set M,
      IsAreaRegularPartition d M R →
        (∀ i, ∃ y : M, R i ⊆ geodesicBall y (c₂ * (N : ℝ) ^ (-(1 / d : ℝ)))) →
          ∀ x : Fin N → M, (∀ i, x i ∈ R i) →
            ∀ (m : ℕ) (Q : Fin m → MvPolynomial (Fin n) ℝ), (∀ j, (Q j).totalDegree ≤ t + k) →
              1 / (2 * √m) * ∫ y, ‖polyVec M Q y‖ ∂normVol d M ≤
                  (N : ℝ)⁻¹ * ∑ i, ‖polyVec M Q (x i)‖ ∧
                (N : ℝ)⁻¹ * ∑ i, ‖polyVec M Q (x i)‖ ≤
                  3 / 2 * √m * ∫ y, ‖polyVec M Q y‖ ∂normVol d M := by
  obtain ⟨A, hA, h⟩ := theorem2_4 hM hd hc₂
  refine ⟨A * (1 + k) ^ d, by positivity, fun t N ht hN R hR hball x hx m Q hQ ↦ ?_⟩
  have hdeg : A * ((t + k : ℕ) : ℝ) ^ d ≤ N := by
    refine le_trans ?_ hN
    rw [mul_assoc, ← mul_pow]
    gcongr
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left ht' (k.cast_nonneg (α := ℝ))]
  obtain ⟨h1, h2⟩ := vector_bounds hM.isCompact hM.isConnected.nonempty hM.isSmoothSubmanifold
    x Q fun j ↦ h (t + k) N hdeg R hR hball x hx (Q j) (hQ j)
  refine ⟨?_, h2⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [CharP.cast_eq_zero, Real.sqrt_zero, mul_zero, div_zero, zero_mul]
    positivity
  have : (0 : ℝ) < √m := Real.sqrt_pos.2 (by exact_mod_cast hm)
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity), mul_comm _ (2 * √m)]
  exact h1

/-- **Corollary 3.2** with the constants of the paper, for `m ≤ 2 d`. -/
theorem corollary3_2_of_le (hM : IsAlgebraicManifold d p M) (hd : 0 < d) (k : ℕ) {c₂ : ℝ}
    (hc₂ : 0 < c₂) :
    ∃ A : ℝ, 0 < A ∧ ∀ t N : ℕ, 1 ≤ t → A * (t : ℝ) ^ d ≤ N → ∀ R : Fin N → Set M,
      IsAreaRegularPartition d M R →
        (∀ i, ∃ y : M, R i ⊆ geodesicBall y (c₂ * (N : ℝ) ^ (-(1 / d : ℝ)))) →
          ∀ x : Fin N → M, (∀ i, x i ∈ R i) →
            ∀ m : ℕ, m ≤ 2 * d → ∀ Q : Fin m → MvPolynomial (Fin n) ℝ,
              (∀ j, (Q j).totalDegree ≤ t + k) →
                1 / (3 * √d) * ∫ y, ‖polyVec M Q y‖ ∂normVol d M ≤
                    (N : ℝ)⁻¹ * ∑ i, ‖polyVec M Q (x i)‖ ∧
                  (N : ℝ)⁻¹ * ∑ i, ‖polyVec M Q (x i)‖ ≤
                    3 * √d * ∫ y, ‖polyVec M Q y‖ ∂normVol d M := by
  obtain ⟨A, hA, h⟩ := corollary3_2 hM hd k hc₂
  refine ⟨A, hA, fun t N ht hN R hR hball x hx m hm Q hQ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h t N ht hN R hR hball x hx m Q hQ
  set I := ∫ y, ‖polyVec M Q y‖ ∂normVol d M with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  have hmd : (m : ℝ) ≤ 2 * d := by exact_mod_cast hm
  have h3 : √(9 * d : ℝ) = 3 * √d := by
    rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h2m : 2 * √m ≤ 3 * √d := by
    rw [← h3]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt m.cast_nonneg]
    linarith [d.cast_nonneg (α := ℝ)]
  constructor
  · rcases Nat.eq_zero_or_pos m with rfl | hm0
    · have : I = 0 := by
        simp [hI, Subsingleton.elim _ (0 : Rn 0)]
      rw [this, mul_zero]
      positivity
    have : (0 : ℝ) < √m := Real.sqrt_pos.2 (by exact_mod_cast hm0)
    exact (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) h2m) hI0).trans h1
  · refine h2.trans (mul_le_mul_of_nonneg_right ?_ hI0)
    linarith [Real.sqrt_nonneg (m : ℝ)]

/-- The vector of polynomials of `exists_polynomial_gradient` is comparable to the tangential
gradient. -/
private theorem norm_polyVec_bounds (hM : IsCompact M) (hne : M.Nonempty)
    {W : MvPolynomial (Fin n) ℝ} (hW : ∀ x ∈ M, 0 < evalAt W x) :
    ∃ w₀ w₁ : ℝ, 0 < w₀ ∧ 0 < w₁ ∧ ∀ (V : Fin n → MvPolynomial (Fin n) ℝ)
      (P : MvPolynomial (Fin n) ℝ),
      (∀ (x : M) j, evalAt (V j) x = evalAt W x * tangentialGradient M P x j) →
        ∀ x : M, w₀ * ‖tangentialGradient M P x‖ ≤ ‖polyVec M V x‖ ∧
          ‖polyVec M V x‖ ≤ w₁ * ‖tangentialGradient M P x‖ := by
  have := isCompact_iff_compactSpace.1 hM
  have := hne.to_subtype
  have hcont : ContinuousOn (fun x : M ↦ evalAt W x) univ :=
    (continuous_polyFun W).continuousOn
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcont
  obtain ⟨b, -, hb⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcont
  refine ⟨evalAt W a, evalAt W b, hW _ a.property, hW _ b.property, fun V P h x ↦ ?_⟩
  have hv : polyVec M V x = evalAt W x • tangentialGradient M P x := by
    ext j
    exact h x j
  rw [hv, norm_smul, Real.norm_of_nonneg (hW _ x.property).le]
  exact ⟨mul_le_mul_of_nonneg_right (ha (mem_univ x)) (norm_nonneg _),
    mul_le_mul_of_nonneg_right (hb (mem_univ x)) (norm_nonneg _)⟩

/-- The comparison of the averages and of the integrals in Corollary 2.6. -/
private theorem gradient_bounds (hM : IsCompact M) (hne : M.Nonempty)
    (hs : IsSmoothSubmanifold d M) (hn : 0 < n) {w₀ w₁ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁)
    (P : MvPolynomial (Fin n) ℝ) (V : Fin n → MvPolynomial (Fin n) ℝ)
    (hV : ∀ x : M, w₀ * ‖tangentialGradient M P x‖ ≤ ‖polyVec M V x‖ ∧
          ‖polyVec M V x‖ ≤ w₁ * ‖tangentialGradient M P x‖) {N : ℕ} (x : Fin N → M)
    (h1 : 1 / (2 * √n) * ∫ y, ‖polyVec M V y‖ ∂normVol d M ≤
      (N : ℝ)⁻¹ * ∑ i, ‖polyVec M V (x i)‖)
    (h2 : (N : ℝ)⁻¹ * ∑ i, ‖polyVec M V (x i)‖ ≤
      3 / 2 * √n * ∫ y, ‖polyVec M V y‖ ∂normVol d M) :
    1 / (2 * √n * w₁ / w₀) * ∫ y, ‖tangentialGradient M P y‖ ∂normVol d M ≤
        (N : ℝ)⁻¹ * ∑ i, ‖tangentialGradient M P (x i)‖ ∧
      (N : ℝ)⁻¹ * ∑ i, ‖tangentialGradient M P (x i)‖ ≤
        2 * √n * w₁ / w₀ * ∫ y, ‖tangentialGradient M P y‖ ∂normVol d M := by
  have hsn : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  set I := ∫ y, ‖tangentialGradient M P y‖ ∂normVol d M with hI
  set J := ∫ y, ‖polyVec M V y‖ ∂normVol d M
  set S := (N : ℝ)⁻¹ * ∑ i, ‖tangentialGradient M P (x i)‖ with hS
  set T := (N : ℝ)⁻¹ * ∑ i, ‖polyVec M V (x i)‖ with hT
  have hint : Integrable (fun y ↦ ‖tangentialGradient M P y‖) (normVol d M) :=
    (integrable_normVol_of_continuous hM hne hs (continuous_tangentialGradient hM hs P)).norm
  have hintv : Integrable (fun y ↦ ‖polyVec M V y‖) (normVol d M) :=
    (integrable_normVol_of_continuous hM hne hs (continuous_polyVec V)).norm
  have hIJ : w₀ * I ≤ J := by
    rw [hI, ← integral_const_mul]
    exact integral_mono (hint.const_mul _) hintv fun y ↦ (hV y).1
  have hJI : J ≤ w₁ * I := by
    rw [hI, ← integral_const_mul]
    exact integral_mono hintv (hint.const_mul _) fun y ↦ (hV y).2
  have hST : w₀ * S ≤ T := by
    rw [hS, mul_left_comm, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hV _).1) (by positivity)
  have hTS : T ≤ w₁ * S := by
    rw [hS, mul_left_comm, Finset.mul_sum _ _ w₁]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hV _).2) (by positivity)
  have hI0 : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)] at h1
  constructor
  · rw [one_div_mul_eq_div, div_le_iff₀ (by positivity), mul_div_assoc', le_div_iff₀ hw₀,
      mul_comm I]
    calc w₀ * I ≤ T * (2 * √n) := hIJ.trans h1
      _ ≤ w₁ * S * (2 * √n) := mul_le_mul_of_nonneg_right hTS (by positivity)
      _ = S * (2 * √n * w₁) := by ring
  · rw [div_mul_eq_mul_div, le_div_iff₀ hw₀, mul_comm S]
    calc w₀ * S ≤ 3 / 2 * √n * J := hST.trans h2
      _ ≤ 2 * √n * (w₁ * I) :=
        mul_le_mul (by linarith) hJI (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)
      _ = 2 * √n * w₁ * I := by ring

/-- **Corollary 2.6** (Marcinkiewicz–Zygmund inequalities for the tangential gradient). The
constant `K` depends only on `M`, and not on the constant `c₂` of the partition. -/
theorem corollary2_6 [Finite ι] (hM : IsAlgebraicManifold d p M) (hd : 0 < d) :
    ∃ K : ℝ, 0 < K ∧ ∀ c₂ : ℝ, 0 < c₂ → ∃ A : ℝ, 0 < A ∧ ∀ t N : ℕ, A * (t : ℝ) ^ d ≤ N →
      ∀ R : Fin N → Set M, IsAreaRegularPartition d M R →
        (∀ i, ∃ y : M, R i ⊆ geodesicBall y (c₂ * (N : ℝ) ^ (-(1 / d : ℝ)))) →
          ∀ x : Fin N → M, (∀ i, x i ∈ R i) → ∀ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ t →
            1 / K * ∫ y, ‖tangentialGradient M P y‖ ∂normVol d M ≤
                (N : ℝ)⁻¹ * ∑ i, ‖tangentialGradient M P (x i)‖ ∧
              (N : ℝ)⁻¹ * ∑ i, ‖tangentialGradient M P (x i)‖ ≤
                K * ∫ y, ‖tangentialGradient M P y‖ ∂normVol d M := by
  obtain ⟨k, W, V, hW, hdeg, hV⟩ := hM.exists_polynomial_gradient
  have hcpt := hM.isCompact
  have hne : M.Nonempty := hM.isConnected.nonempty
  have hs := hM.isSmoothSubmanifold
  obtain ⟨w₀, w₁, hw₀, hw₁, hbounds⟩ := norm_polyVec_bounds hcpt hne hW
  have hn : 0 < n := by
    obtain ⟨z, hz⟩ := hne
    have := hM.finrank_normal z hz
    omega
  have : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  refine ⟨2 * √n * w₁ / w₀, by positivity, fun c₂ hc₂ ↦ ?_⟩
  obtain ⟨A, hA, h⟩ := corollary3_2 hM hd k hc₂
  refine ⟨A, hA, fun t N hN R hR hball x hx P hP ↦ ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · obtain ⟨c, rfl⟩ : ∃ c, P = MvPolynomial.C c :=
      ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hP)⟩
    simp [tangentialGradient_C]
  obtain ⟨h1, h2⟩ := h t N ht hN R hR hball x hx n (V P)
    fun j ↦ (hdeg P j).trans (by omega)
  exact gradient_bounds hcpt hne hs hn hw₀ hw₁ P (V P) (hbounds (V P) P (hV P)) x h1 h2

end AlgebraicDesigns
