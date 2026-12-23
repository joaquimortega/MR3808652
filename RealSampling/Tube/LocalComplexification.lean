/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Tube.Polydisc

/-!
# Local description of the complexification

Near a point of a compact nonsingular algebraic variety `M`, its complexification is the image of
the holomorphic parametrization of a chart. The proof: the image of the chart is in the
complexification by the identity theorem from the real points, and the projection of the chart
together with suitable polynomials of the ideal of `M` are local coordinates of `ℂᵐ` near the
point. The file also has the complexification of a linear projection `ℝᵐ → ℝⁿ`. These facts are
used for Theorem 10 and Lemma 8 of M. Berman and J. Ortega-Cerdà (MR3805019). See
`blueprint/M08_Tube.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

private theorem norm_sq_eq_rePart_imPart (z :
    Cn m) : ‖z‖ ^ 2 = ‖rePart z‖ ^ 2 + ‖imPart z‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, rePart, imPart, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

private theorem rePart_add_imPart (z : Cn m) :
    toCn (rePart z) + Complex.I • toCn (imPart z) = z := by
  ext i
  simp [toCn, rePart, imPart, mul_comm Complex.I, Complex.re_add_im]

/-- The imaginary part is at most as long as the vector. -/
theorem norm_imPart_le (z : Cn m) : ‖imPart z‖ ≤ ‖z‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    (by rw [norm_sq_eq_rePart_imPart z]; exact le_add_of_nonneg_left (sq_nonneg _))

/-- The complexification of the linear map `P`. -/
def complexifyCLM (P : Rn m →L[ℝ] Rn n) : Cn m →L[ℂ] Cn n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦
        ∑ j, (P (EuclideanSpace.single j 1) i : ℂ) * v j
      map_add' := fun v w ↦ by
        ext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext i
        simp [Finset.mul_sum, mul_left_comm] }

/-- The coordinates of the complexification of `P`. -/
theorem complexifyCLM_apply (P : Rn m →L[ℝ] Rn n) (v : Cn m) (i : Fin n) :
    complexifyCLM P v i = ∑ j, (P (EuclideanSpace.single j 1) i : ℂ) * v j := rfl

private theorem apply_eq_sum (P : Rn m →L[ℝ] Rn n) (u : Rn m) (i : Fin n) :
    P u i = ∑ j, u j * P (EuclideanSpace.single j 1) i := by
  have h1 : u = ∑ j, u j • EuclideanSpace.single j (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr u]
    simp
  conv_lhs => rw [h1, map_sum]
  simp

private theorem rePart_complexifyCLM (P :
    Rn m →L[ℝ] Rn n) (v : Cn m) : rePart (complexifyCLM P v) = P (rePart v) := by
  ext i
  rw [apply_eq_sum]
  simp [rePart, complexifyCLM_apply, Complex.re_sum, mul_comm]

private theorem imPart_complexifyCLM (P :
    Rn m →L[ℝ] Rn n) (v : Cn m) : imPart (complexifyCLM P v) = P (imPart v) := by
  ext i
  rw [apply_eq_sum]
  simp [imPart, complexifyCLM_apply, Complex.im_sum, mul_comm]

/-- The complexification of a contraction is a contraction. -/
theorem norm_complexifyCLM_le {P : Rn m →L[ℝ] Rn n} (hP : ‖P‖ ≤ 1) (v : Cn m) :
    ‖complexifyCLM P v‖ ≤ ‖v‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  have h : ∀ u : Rn m, ‖P u‖ ≤ ‖u‖ := fun u ↦
    (P.le_of_opNorm_le hP u).trans_eq (one_mul _)
  rw [norm_sq_eq_rePart_imPart, norm_sq_eq_rePart_imPart v,
    rePart_complexifyCLM, imPart_complexifyCLM]
  gcongr <;> exact h _

/-- The imaginary parts of `P_ℂ v` are bounded by the imaginary part of `v`. -/
theorem abs_im_complexifyCLM_le {P : Rn m →L[ℝ] Rn n} (hP : ‖P‖ ≤ 1) (v : Cn m) (i : Fin n) :
    |(complexifyCLM P v i).im| ≤ ‖imPart v‖ := by
  have h1 := PiLp.norm_apply_le (imPart (complexifyCLM P v)) i
  rw [imPart_complexifyCLM] at h1
  change |imPart (complexifyCLM P v) i| ≤ ‖imPart v‖
  rw [imPart_complexifyCLM]
  exact h1.trans ((P.le_of_opNorm_le hP _).trans_eq (one_mul _))

/-- The projection of a complex chart, as an identity of linear maps. -/
theorem IsComplexChart.complexifyCLM_sub {a : Rn m} {ρ : ℝ} {P : Rn m →L[ℝ] Rn n} {g : Rn n → Rn m}
    {G : Cn n → Cn m} (h : IsComplexChart M a ρ P g G) {z : Cn n} (hz : z ∈ polydisc n ρ) :
    complexifyCLM P (G z - toCn a) = z := by
  ext i
  rw [← h.proj_complex hz i, complexifyCLM_apply]
  rfl

/-- The differential of a real polynomial at a real point, on real vectors. -/
private theorem fderiv_cEval_toCn (p : MvPolynomial (Fin m) ℝ) (a u : Rn m) :
    fderiv ℂ (cEval p) (toCn a) (toCn u) =
      (inner ℝ (gradient (fun y : Rn m ↦ MvPolynomial.eval (fun i ↦ y i) p) a) u : ℂ) := by
  set e : Rn m → ℝ := fun y ↦ MvPolynomial.eval (fun i ↦ y i) p
  have hd : HasFDerivAt (cEval p) (fderiv ℂ (cEval p) (toCn a)) (toCn a) :=
    (analyticAt_cEval analyticAt_id p).differentiableAt.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℂ ↦ cEval p (toCn a + t • toCn u))
      (fderiv ℂ (cEval p) (toCn a) (toCn u)) ((0 : ℝ) : ℂ) := by
    have h2 : HasDerivAt (fun t : ℂ ↦ toCn a + t • toCn u) (toCn u) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (toCn u)).const_add (toCn a)
    rw [Complex.ofReal_zero]
    exact hd.comp_hasDerivAt_of_eq (0 : ℂ) h2 (by simp)
  have h3 : HasDerivAt (fun t : ℝ ↦ e (a + t • u)) (inner ℝ (gradient e a) u) 0 := by
    have h4 : HasFDerivAt e (fderiv ℝ e a) a :=
      ((contDiff_eval p).differentiable (by simp) a).hasFDerivAt
    have h5 : HasDerivAt (fun t : ℝ ↦ a + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add a
    rw [inner_gradient_left]
    exact h4.comp_hasDerivAt_of_eq (0 : ℝ) h5 (by simp)
  have h6 : (fun t : ℝ ↦ cEval p (toCn a + (t : ℂ) • toCn u)) =
      fun t : ℝ ↦ (e (a + t • u) : ℂ) := by
    funext t
    have h7 : toCn a + (t : ℂ) • toCn u = toCn (a + t • u) := by
      ext i
      simp [toCn]
    rw [h7, cEval_toCn]
  have h8 := h1.comp_ofReal
  rw [h6] at h8
  exact h8.unique h3.ofReal_comp

/-- The differential at `0` of a graph chart is a right inverse of the projection. -/
private theorem IsGraphChart.proj_comp_fderiv_zero {a : Rn m} {ρ : ℝ} (hρ : 0 < ρ)
    {P : Rn m →L[ℝ] Rn n} {g : Rn n → Rn m} (hg : IsGraphChart M a ρ P g) :
    HasFDerivAt g (fderiv ℝ g 0) 0 ∧ (∀ᶠ v in 𝓝 (0 : Rn n), v ∈ cube n ρ) ∧
      ∀ w, P (fderiv ℝ g 0 w) = w := by
  obtain ⟨V, hVo, hVc, hV⟩ := hg.contDiffOn
  have h0 : (0 : Rn n) ∈ cube n ρ := fun i ↦ by simpa using hρ.le
  have hgd : HasFDerivAt g (fderiv ℝ g 0) 0 :=
    ((hV.contDiffAt (hVo.mem_nhds (hVc h0))).differentiableAt (by simp)).hasFDerivAt
  have hev : ∀ᶠ v in 𝓝 (0 : Rn n), v ∈ cube n ρ := by
    filter_upwards [ball_mem_nhds (0 : Rn n) hρ] with v hv i
    exact (PiLp.norm_apply_le v i).trans (mem_ball_zero_iff.1 hv).le
  refine ⟨hgd, hev, fun w ↦ ?_⟩
  have h1 : HasFDerivAt (fun v ↦ P (g v - a)) (P.comp (fderiv ℝ g 0)) 0 :=
    P.hasFDerivAt.comp (0 : Rn n) (hgd.sub_const a)
  have h2 : HasFDerivAt (fun v ↦ P (g v - a)) (ContinuousLinearMap.id ℝ (Rn n)) 0 :=
    (hasFDerivAt_id 0).congr_of_eventuallyEq (hev.mono fun v hv ↦ hg.proj v hv)
  exact congr($(h1.unique h2) w)

/-- The gradients at the centre of the polynomials of the ideal of `M` are orthogonal to the image
of the differential of a graph chart. -/
private theorem IsGraphChart.inner_gradient_fderiv_zero {a : Rn m} {ρ : ℝ} (hρ : 0 < ρ)
    {P : Rn m →L[ℝ] Rn n} {g : Rn n → Rn m} (hg : IsGraphChart M a ρ P g)
    {p : MvPolynomial (Fin m) ℝ} (hp : p ∈ idealOf M) (w : Rn n) :
    inner ℝ (gradient (fun y : Rn m ↦ MvPolynomial.eval (fun i ↦ y i) p) a)
      (fderiv ℝ g 0 w) = 0 := by
  obtain ⟨hgd, hev, -⟩ := hg.proj_comp_fderiv_zero hρ
  have h1 : HasFDerivAt (fun y : Rn m ↦ MvPolynomial.eval (fun i ↦ y i) p)
      (fderiv ℝ (fun y : Rn m ↦ MvPolynomial.eval (fun i ↦ y i) p) a) (g 0) := by
    rw [hg.map_zero]
    exact ((contDiff_eval p).differentiable (by simp) a).hasFDerivAt
  have h2 := h1.comp (0 : Rn n) hgd
  have h3 : HasFDerivAt ((fun y : Rn m ↦ MvPolynomial.eval (fun i ↦ y i) p) ∘ g)
      (0 : Rn n →L[ℝ] ℝ) 0 :=
    (hasFDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq
      (hev.mono fun v hv ↦ hp _ (hg.mem v hv))
  rw [inner_gradient_left]
  exact congr($(h2.unique h3) w)

/-- A real vector orthogonal to the gradients of the ideal and with vanishing projection is zero.
-/
private theorem eq_zero_of_inner_gradient (h : IsNonsingularVariety n M) {a : Rn m} (ha : a ∈ M)
    {ρ : ℝ} (hρ : 0 < ρ) {P : Rn m →L[ℝ] Rn n} {g : Rn n → Rn m} (hg : IsGraphChart M a ρ P g)
    {u : Rn m} (hP : P u = 0)
    (hu : ∀ v ∈ {v : Rn m | ∃ p ∈ idealOf M,
      v = gradient (fun y : Rn m ↦ MvPolynomial.eval (fun i ↦ y i) p) a}, inner ℝ v u = 0) :
    u = 0 := by
  set S := {v : Rn m | ∃ p ∈ idealOf M,
    v = gradient (fun y : Rn m ↦ MvPolynomial.eval (fun i ↦ y i) p) a} with hS
  have hmemO : ∀ x : Rn m, (∀ v ∈ S, inner ℝ v x = 0) → x ∈ (Submodule.span ℝ S)ᗮ := by
    intro x hx
    rw [Submodule.mem_orthogonal]
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv => exact hx v hv
    | zero => exact inner_zero_left _
    | add v w _ _ hv hw => rw [inner_add_left, hv, hw, add_zero]
    | smul c v _ hv => rw [inner_smul_left, hv, mul_zero]
  -- the image of the differential of the chart is the orthogonal of the gradients
  set A : Rn n →L[ℝ] Rn m := fderiv ℝ g 0
  have hPA : ∀ w, P (A w) = w := (hg.proj_comp_fderiv_zero hρ).2.2
  have hrange : LinearMap.range (A : Rn n →ₗ[ℝ] Rn m) ≤ (Submodule.span ℝ S)ᗮ := by
    rintro _ ⟨w, rfl⟩
    refine hmemO _ ?_
    rintro v ⟨p, hp, rfl⟩
    exact hg.inner_gradient_fderiv_zero hρ hp w
  have hdim : LinearMap.range (A : Rn n →ₗ[ℝ] Rn m) = (Submodule.span ℝ S)ᗮ := by
    refine Submodule.eq_of_le_of_finrank_le hrange ?_
    have h1 : Module.finrank ℝ (LinearMap.range (A : Rn n →ₗ[ℝ] Rn m)) = n := by
      rw [LinearMap.finrank_range_of_inj (f := (A : Rn n →ₗ[ℝ] Rn m))
        (Function.LeftInverse.injective (g := P) hPA)]
      simp
    have h2 := (Submodule.span ℝ S).finrank_add_finrank_orthogonal
    have h3 := h.rank_eq a ha
    rw [← hS] at h3
    rw [finrank_euclideanSpace_fin] at h2
    lia
  obtain ⟨w, hw⟩ : u ∈ LinearMap.range (A : Rn n →ₗ[ℝ] Rn m) := hdim ▸ hmemO u hu
  have hw0 : w = 0 := by
    have h1 := hPA w
    change A w = u at hw
    rw [hw, hP] at h1
    exact h1.symm
  rw [← hw, hw0, map_zero]

/-- A map with an injective strict differential is injective near the point. -/
private theorem exists_injOn_ball {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {L : E →L[ℂ] F}
    {x : E} (hf : HasStrictFDerivAt f L x) (hL : Function.Injective L) :
    ∃ σ > 0, InjOn f (ball x σ) := by
  obtain ⟨K, hK0, hK⟩ := (L : E →ₗ[ℂ] F).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hL)
  have hK' : (0 : ℝ) < K := hK0
  have h1 := hf.isLittleO.def (c := (2 * (K : ℝ))⁻¹) (by positivity)
  rw [nhds_prod_eq] at h1
  obtain ⟨σ, hσ, hb⟩ := Metric.mem_nhds_iff.1 (mem_prod_self_iff.1 h1 |>.choose_spec.1)
  have h2 := (mem_prod_self_iff.1 h1).choose_spec.2
  refine ⟨σ, hσ, fun y hy z hz hyz ↦ ?_⟩
  have h3 := h2 (mk_mem_prod (hb hy) (hb hz))
  simp only [mem_ofPred_eq, hyz, sub_self, zero_sub, norm_neg] at h3
  have h4 : ‖y - z‖ ≤ K * ‖L (y - z)‖ := by
    have := hK.le_mul_dist y z
    rwa [dist_eq_norm, dist_eq_norm, ContinuousLinearMap.coe_coe, ← map_sub] at this
  have h5 : ‖y - z‖ ≤ ‖y - z‖ / 2 := by
    refine h4.trans ((mul_le_mul_of_nonneg_left h3 hK'.le).trans_eq ?_)
    field_simp
  have h6 : ‖y - z‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 h6)

/-- At a point of `M`, the projection of a chart and finitely many polynomials of the ideal of `M`
are local coordinates of `ℂᵐ`: their differential is injective. -/
private theorem exists_injective_fderiv_coordinates (h : IsNonsingularVariety n M) {a : Rn m}
    (ha : a ∈ M) {ρ : ℝ} (hρ : 0 < ρ) {P : Rn m →L[ℝ] Rn n} {g : Rn n → Rn m}
    (hg : IsGraphChart M a ρ P g) :
    ∃ (b : Set (Rn m)) (_ : Fintype b) (p : b → MvPolynomial (Fin m) ℝ),
      (∀ v, p v ∈ idealOf M) ∧ Function.Injective ((complexifyCLM P).prod
        (ContinuousLinearMap.pi fun v ↦ fderiv ℂ (cEval (p v)) (toCn a))) := by
  -- independent gradients at `a`
  set S := {v : Rn m | ∃ p ∈ idealOf M,
    v = gradient (fun y : Rn m ↦ MvPolynomial.eval (fun i ↦ y i) p) a}
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent ℝ S
  have : Finite b := hbli.finite
  have : Fintype b := Fintype.ofFinite b
  choose p hp hpv using fun v : b ↦ hbS v.property
  refine ⟨b, this, p, hp, ?_⟩
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
  have h1 : complexifyCLM P w = 0 := congrArg Prod.fst hw
  have h2 : ∀ v : b, fderiv ℂ (cEval (p v)) (toCn a) w = 0 := fun v ↦
    congrFun (congrArg Prod.snd hw) v
  have h3 : ∀ v : b, inner ℝ (v : Rn m) (rePart w) = 0 ∧ inner ℝ (v : Rn m) (imPart w) = 0 := by
    intro v
    have h4 := h2 v
    rw [← rePart_add_imPart w, map_add, map_smul, fderiv_cEval_toCn, fderiv_cEval_toCn, ← hpv v,
      smul_eq_mul] at h4
    exact ⟨by simpa using congrArg Complex.re h4, by simpa using congrArg Complex.im h4⟩
  have hspan : ∀ u : Rn m, (∀ v : b, inner ℝ (v : Rn m) u = 0) → ∀ v ∈ S, inner ℝ v u = 0 := by
    intro u hu v hv
    have hv' : v ∈ Submodule.span ℝ b := hbspan ▸ Submodule.subset_span hv
    clear hv
    induction hv' using Submodule.span_induction with
    | mem x hx => exact hu ⟨x, hx⟩
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  have hre : rePart w = 0 := by
    refine eq_zero_of_inner_gradient h ha hρ hg ?_
      (hspan _ fun v ↦ (h3 v).1)
    rw [← rePart_complexifyCLM, h1]
    ext
    simp [rePart]
  have him : imPart w = 0 := by
    refine eq_zero_of_inner_gradient h ha hρ hg ?_
      (hspan _ fun v ↦ (h3 v).2)
    rw [← imPart_complexifyCLM, h1]
    ext
    simp [imPart]
  rw [← rePart_add_imPart w, hre, him]
  ext i
  simp [toCn]

/-- Near a point of `M`, the complexification of a nonsingular variety is the image of the complex
chart. -/
theorem IsNonsingularVariety.exists_complexTube_subset (hM : IsCompact M)
    (h : IsNonsingularVariety n M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ a ∈ M, ∃ (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m) (G : Cn n → Cn m),
      IsComplexChart M a ρ P g G ∧ G '' polydisc n ρ ⊆ complexification M ∧
        ∃ s : ℝ, 0 < s ∧ complexification M ∩ ball (toCn a) s ⊆ G '' polydisc n ρ := by
  obtain ⟨ρ, hρ, hρ1, hchart⟩ :=
    exists_complexChart hM h.isSmoothSubmanifold h.hasAlgebraicDimLE
  refine ⟨ρ, hρ, hρ1, fun a ha ↦ ?_⟩
  obtain ⟨P, g, G, hc⟩ := hchart a ha
  have hsub : G '' polydisc n ρ ⊆ complexification M := by
    rintro _ ⟨z, hz, rfl⟩ p hp
    refine eqOn_zero_polydisc_of_real (R := fun w ↦ cEval p (G w)) hρ
      (fun w hw ↦ analyticAt_cEval (hc.analyticOnNhd w hw) p) (fun u hu ↦ ?_) z hz
    rw [hc.real u hu, cEval_toCn, hp _ (hc.mem u hu), Complex.ofReal_zero]
  refine ⟨P, g, G, hc, hsub, ?_⟩
  obtain ⟨b, _, p, hp, hLinj⟩ :=
    exists_injective_fderiv_coordinates h ha hρ hc.toIsGraphChart
  set Ψ : Cn m → Cn n × (b → ℂ) := fun z ↦
    (complexifyCLM P (z - toCn a), fun v ↦ cEval (p v) z)
  set L : Cn m →L[ℂ] Cn n × (b → ℂ) :=
    (complexifyCLM P).prod (ContinuousLinearMap.pi fun v ↦ fderiv ℂ (cEval (p v)) (toCn a))
  have hstrict : HasStrictFDerivAt Ψ L (toCn a) := by
    refine HasStrictFDerivAt.prodMk ?_ (hasStrictFDerivAt_pi.2 fun v ↦ ?_)
    · have := (complexifyCLM P).hasStrictFDerivAt.comp (toCn a)
        ((hasStrictFDerivAt_id (toCn a)).sub_const (toCn a))
      simpa using this
    · exact (analyticAt_cEval analyticAt_id (p v)).hasStrictFDerivAt
  obtain ⟨σ, hσ, hinj⟩ := exists_injOn_ball hstrict hLinj
  refine ⟨min (σ / 2) ρ, lt_min (half_pos hσ) hρ, fun z ⟨hzV, hzb⟩ ↦ ?_⟩
  have hza : ‖z - toCn a‖ < min (σ / 2) ρ := by rwa [← dist_eq_norm]
  set w := complexifyCLM P (z - toCn a)
  have hwn : ‖w‖ ≤ ‖z - toCn a‖ := norm_complexifyCLM_le hc.norm_le _
  have hwρ : w ∈ polydisc n ρ := fun i ↦
    (PiLp.norm_apply_le w i).trans (hwn.trans (hza.le.trans (min_le_right _ _)))
  have h0 : (0 : Cn n) ∈ polydisc n ρ := fun i ↦ by simpa using hρ.le
  have hG0 : G 0 = toCn a := by
    have h1 := hc.real 0 fun i ↦ by simpa using hρ.le
    rwa [toCn_zero, hc.map_zero] at h1
  have hGw : G w ∈ ball (toCn a) σ := by
    have h1 := hc.dist_le_complex w hwρ 0 h0
    rw [hG0, dist_zero_right] at h1
    have h2 := hza.trans_le (min_le_left _ _)
    exact mem_ball.2 (by linarith)
  have hzσ : z ∈ ball (toCn a) σ :=
    mem_ball.2 (hzb.trans_le ((min_le_left _ _).trans (half_le_self hσ.le)))
  refine ⟨w, hwρ, hinj hGw hzσ (Prod.ext ?_ (funext fun v ↦ ?_))⟩
  · exact hc.complexifyCLM_sub hwρ
  · exact (hsub (mem_image_of_mem G hwρ) (p v) (hp v)).trans (hzV (p v) (hp v)).symm

end RealSampling
