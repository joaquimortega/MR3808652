/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.Algebra.Dimension
public import RealSampling.Tube.LocalComplexification

/-!
# Local description of the complexification of an algebraic manifold

Near a point of `M` the set of the complex zeros of the `p i` is the image of the holomorphic
parametrization of a chart. The image of the chart consists of zeros by the identity theorem from
the real points, and the projection of the chart together with finitely many of the `p i` are local
coordinates of `ℂⁿ` near the point. See `blueprint/M05_Tube.md`.

The proof is adapted from `RealSampling.IsNonsingularVariety.exists_complexTube_subset` and its
private lemmas in `RealSampling/Tube/LocalComplexification.lean` of the formalization of
R. J. Berman, J. Ortega-Cerdà (MR3805019).

## Implementation notes

The vendored theorem does not apply here: it asks `M` to be a nonsingular algebraic variety (false
for a component of a real zero set), and it describes the smallest complex variety containing `M`,
which can be smaller than the complex zero set of the `p i`.
-/

open MeasureTheory Metric Set Filter Topology RealSampling
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

variable {n d : ℕ} {ι : Type*} {p : ι → MvPolynomial (Fin n) ℝ} {M : Set (Rn n)}

/-- A vector of `ℂⁿ` is its real part plus `i` times its imaginary part. -/
private theorem rePart_add_imPart (z : Cn n) :
    toCn (rePart z) + Complex.I • toCn (imPart z) = z := by
  ext i
  simp [toCn, rePart, imPart, mul_comm Complex.I, Complex.re_add_im]

/-- The coordinates of `P u` in terms of the matrix of `P`. -/
private theorem apply_eq_sum (P : Rn n →L[ℝ] Rn d) (u : Rn n) (i : Fin d) :
    P u i = ∑ j, u j * P (EuclideanSpace.single j 1) i := by
  have h1 : u = ∑ j, u j • EuclideanSpace.single j (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr u]
    simp
  conv_lhs => rw [h1, map_sum]
  simp

/-- The real part commutes with the complexification of a linear map. -/
private theorem rePart_complexifyCLM (P : Rn n →L[ℝ] Rn d) (v : Cn n) :
    rePart (complexifyCLM P v) = P (rePart v) := by
  ext i
  rw [apply_eq_sum]
  simp [rePart, complexifyCLM_apply, Complex.re_sum, mul_comm]

/-- The imaginary part commutes with the complexification of a linear map. -/
private theorem imPart_complexifyCLM (P : Rn n →L[ℝ] Rn d) (v : Cn n) :
    imPart (complexifyCLM P v) = P (imPart v) := by
  ext i
  rw [apply_eq_sum]
  simp [imPart, complexifyCLM_apply, Complex.im_sum, mul_comm]

/-- At a real point, the complex derivative of a real polynomial in a real direction is given
by its real gradient. -/
private theorem fderiv_cEval_toCn (r : MvPolynomial (Fin n) ℝ) (a u : Rn n) :
    fderiv ℂ (cEval r) (toCn a) (toCn u) =
      (inner ℝ (gradient (fun y : Rn n ↦ MvPolynomial.eval (fun i ↦ y i) r) a) u : ℂ) := by
  set e : Rn n → ℝ := fun y ↦ MvPolynomial.eval (fun i ↦ y i) r
  have hd : HasFDerivAt (cEval r) (fderiv ℂ (cEval r) (toCn a)) (toCn a) :=
    (analyticAt_cEval analyticAt_id r).differentiableAt.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℂ ↦ cEval r (toCn a + t • toCn u))
      (fderiv ℂ (cEval r) (toCn a) (toCn u)) ((0 : ℝ) : ℂ) := by
    have h2 : HasDerivAt (fun t : ℂ ↦ toCn a + t • toCn u) (toCn u) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (toCn u)).const_add (toCn a)
    rw [Complex.ofReal_zero]
    exact hd.comp_hasDerivAt_of_eq (0 : ℂ) h2 (by simp)
  have h3 : HasDerivAt (fun t : ℝ ↦ e (a + t • u)) (inner ℝ (gradient e a) u) 0 := by
    have h4 : HasFDerivAt e (fderiv ℝ e a) a :=
      ((contDiff_eval r).differentiable (by simp) a).hasFDerivAt
    have h5 : HasDerivAt (fun t : ℝ ↦ a + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add a
    rw [inner_gradient_left]
    exact h4.comp_hasDerivAt_of_eq (0 : ℝ) h5 (by simp)
  have h6 : (fun t : ℝ ↦ cEval r (toCn a + (t : ℂ) • toCn u)) =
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
private theorem proj_comp_fderiv_zero {a : Rn n} {ρ : ℝ} (hρ : 0 < ρ)
    {P : Rn n →L[ℝ] Rn d} {g : Rn d → Rn n} (hg : IsGraphChart M a ρ P g) :
    HasFDerivAt g (fderiv ℝ g 0) 0 ∧ (∀ᶠ v in 𝓝 (0 : Rn d), v ∈ cube d ρ) ∧
      ∀ w, P (fderiv ℝ g 0 w) = w := by
  obtain ⟨V, hVo, hVc, hV⟩ := hg.contDiffOn
  have h0 : (0 : Rn d) ∈ cube d ρ := fun i ↦ by simpa using hρ.le
  have hgd : HasFDerivAt g (fderiv ℝ g 0) 0 :=
    ((hV.contDiffAt (hVo.mem_nhds (hVc h0))).differentiableAt (by simp)).hasFDerivAt
  have hev : ∀ᶠ v in 𝓝 (0 : Rn d), v ∈ cube d ρ := by
    filter_upwards [ball_mem_nhds (0 : Rn d) hρ] with v hv i
    exact (PiLp.norm_apply_le v i).trans (mem_ball_zero_iff.1 hv).le
  refine ⟨hgd, hev, fun w ↦ ?_⟩
  have h1 : HasFDerivAt (fun v ↦ P (g v - a)) (P.comp (fderiv ℝ g 0)) 0 :=
    P.hasFDerivAt.comp (0 : Rn d) (hgd.sub_const a)
  have h2 : HasFDerivAt (fun v ↦ P (g v - a)) (ContinuousLinearMap.id ℝ (Rn d)) 0 :=
    (hasFDerivAt_id 0).congr_of_eventuallyEq (hev.mono fun v hv ↦ hg.proj v hv)
  exact congr($(h1.unique h2) w)

/-- The gradient of a polynomial vanishing on `M` is normal to the image of the differential of
a graph chart. -/
private theorem inner_gradient_fderiv_zero {a : Rn n} {ρ : ℝ} (hρ : 0 < ρ)
    {P : Rn n →L[ℝ] Rn d} {g : Rn d → Rn n} (hg : IsGraphChart M a ρ P g)
    {r : MvPolynomial (Fin n) ℝ} (hp : r ∈ idealOf M) (w : Rn d) :
    inner ℝ (gradient (fun y : Rn n ↦ MvPolynomial.eval (fun i ↦ y i) r) a)
      (fderiv ℝ g 0 w) = 0 := by
  obtain ⟨hgd, hev, -⟩ := proj_comp_fderiv_zero hρ hg
  have h1 : HasFDerivAt (fun y : Rn n ↦ MvPolynomial.eval (fun i ↦ y i) r)
      (fderiv ℝ (fun y : Rn n ↦ MvPolynomial.eval (fun i ↦ y i) r) a) (g 0) := by
    rw [hg.map_zero]
    exact ((contDiff_eval r).differentiable (by simp) a).hasFDerivAt
  have h2 := h1.comp (0 : Rn d) hgd
  have h3 : HasFDerivAt ((fun y : Rn n ↦ MvPolynomial.eval (fun i ↦ y i) r) ∘ g)
      (0 : Rn d →L[ℝ] ℝ) 0 :=
    (hasFDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq
      (hev.mono fun v hv ↦ hp _ (hg.mem v hv))
  rw [inner_gradient_left]
  exact congr($(h2.unique h3) w)

/-- A vector which is orthogonal to the gradients of the `p i` at `a` and is killed by the
projection of the chart is zero: the normal space and the projection give coordinates at `a`. -/
private theorem eq_zero_of_inner_gradient (h : IsAlgebraicManifold d p M) {a : Rn n} (ha : a ∈ M)
    {ρ : ℝ} (hρ : 0 < ρ) {P : Rn n →L[ℝ] Rn d} {g : Rn d → Rn n} (hg : IsGraphChart M a ρ P g)
    {u : Rn n} (hP : P u = 0)
    (hu : ∀ v ∈ {v : Rn n | ∃ r ∈ range p,
      v = gradient (fun y : Rn n ↦ MvPolynomial.eval (fun i ↦ y i) r) a}, inner ℝ v u = 0) :
    u = 0 := by
  set S := {v : Rn n | ∃ r ∈ range p,
    v = gradient (fun y : Rn n ↦ MvPolynomial.eval (fun i ↦ y i) r) a} with hS
  have hmemO : ∀ x : Rn n, (∀ v ∈ S, inner ℝ v x = 0) → x ∈ (Submodule.span ℝ S)ᗮ := by
    intro x hx
    rw [Submodule.mem_orthogonal]
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv => exact hx v hv
    | zero => exact inner_zero_left _
    | add v w _ _ hv hw => rw [inner_add_left, hv, hw, add_zero]
    | smul c v _ hv => rw [inner_smul_left, hv, mul_zero]
  -- the image of the differential of the chart is the orthogonal of the gradients
  set A : Rn d →L[ℝ] Rn n := fderiv ℝ g 0
  have hPA : ∀ w, P (A w) = w := (proj_comp_fderiv_zero hρ hg).2.2
  have hrange : LinearMap.range (A : Rn d →ₗ[ℝ] Rn n) ≤ (Submodule.span ℝ S)ᗮ := by
    rintro _ ⟨w, rfl⟩
    refine hmemO _ ?_
    rintro v ⟨r, hr, rfl⟩
    exact (by
      obtain ⟨i, rfl⟩ := hr
      exact inner_gradient_fderiv_zero hρ hg (fun x hx ↦ h.subset_zeroSet hx i) w)
  have hdim : LinearMap.range (A : Rn d →ₗ[ℝ] Rn n) = (Submodule.span ℝ S)ᗮ := by
    refine Submodule.eq_of_le_of_finrank_le hrange ?_
    have h1 : Module.finrank ℝ (LinearMap.range (A : Rn d →ₗ[ℝ] Rn n)) = d := by
      rw [LinearMap.finrank_range_of_inj (f := (A : Rn d →ₗ[ℝ] Rn n))
        (Function.LeftInverse.injective (g := P) hPA)]
      simp
    have h2 := (Submodule.span ℝ S).finrank_add_finrank_orthogonal
    have hSr : S = range fun i ↦ gradient (evalAt (p i)) a := by
      ext v; simp [hS, eq_comm]
    have h3 := h.finrank_normal a ha
    rw [← hSr] at h3
    rw [finrank_euclideanSpace_fin] at h2
    lia
  obtain ⟨w, hw⟩ : u ∈ LinearMap.range (A : Rn d →ₗ[ℝ] Rn n) := hdim ▸ hmemO u hu
  have hw0 : w = 0 := by
    have h1 := hPA w
    change A w = u at hw
    rw [hw, hP] at h1
    exact h1.symm
  rw [← hw, hw0, map_zero]

/-- A map whose strict derivative is injective is injective near the point. -/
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

/-- The projection of a chart at `a`, together with finitely many of the `p i`, has injective
differential at `a`. -/
private theorem exists_injective_fderiv_coordinates (h : IsAlgebraicManifold d p M) {a : Rn n}
    (ha : a ∈ M) {ρ : ℝ} (hρ : 0 < ρ) {P : Rn n →L[ℝ] Rn d} {g : Rn d → Rn n}
    (hg : IsGraphChart M a ρ P g) :
    ∃ (b : Set (Rn n)) (_ : Fintype b) (q : b → MvPolynomial (Fin n) ℝ),
      (∀ v, q v ∈ range p) ∧ Function.Injective ((complexifyCLM P).prod
        (ContinuousLinearMap.pi fun v ↦ fderiv ℂ (cEval (q v)) (toCn a))) := by
  -- independent gradients at `a`
  set S := {v : Rn n | ∃ r ∈ range p,
    v = gradient (fun y : Rn n ↦ MvPolynomial.eval (fun i ↦ y i) r) a}
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent ℝ S
  have : Finite b := hbli.finite
  have : Fintype b := Fintype.ofFinite b
  choose q hp hpv using fun v : b ↦ hbS v.property
  refine ⟨b, this, q, hp, ?_⟩
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
  have h1 : complexifyCLM P w = 0 := congrArg Prod.fst hw
  have h2 : ∀ v : b, fderiv ℂ (cEval (q v)) (toCn a) w = 0 := fun v ↦
    congrFun (congrArg Prod.snd hw) v
  have h3 : ∀ v : b, inner ℝ (v : Rn n) (rePart w) = 0 ∧ inner ℝ (v : Rn n) (imPart w) = 0 := by
    intro v
    have h4 := h2 v
    rw [← rePart_add_imPart w, map_add, map_smul, fderiv_cEval_toCn, fderiv_cEval_toCn, ← hpv v,
      smul_eq_mul] at h4
    exact ⟨by simpa using congrArg Complex.re h4, by simpa using congrArg Complex.im h4⟩
  have hspan : ∀ u : Rn n, (∀ v : b, inner ℝ (v : Rn n) u = 0) → ∀ v ∈ S, inner ℝ v u = 0 := by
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

/-- Near a point of `M` the complexification is the image of a complex chart. -/
theorem IsAlgebraicManifold.exists_complexZeroSet_subset (hM : IsAlgebraicManifold d p M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ a ∈ M, ∃ (P : Rn n →L[ℝ] Rn d) (g : Rn d → Rn n) (G : Cn d → Cn n),
      IsComplexChart M a ρ P g G ∧ G '' polydisc d ρ ⊆ complexZeroSet p ∧
        ∃ s : ℝ, 0 < s ∧ complexZeroSet p ∩ ball (toCn a) s ⊆ G '' polydisc d ρ := by
  obtain ⟨ρ, hρ, hρ1, hchart⟩ :=
    exists_complexChart hM.isCompact hM.isSmoothSubmanifold hM.hasAlgebraicDimLE
  refine ⟨ρ, hρ, hρ1, fun a ha ↦ ?_⟩
  obtain ⟨P, g, G, hc⟩ := hchart a ha
  have hsub : G '' polydisc d ρ ⊆ complexZeroSet p := by
    rintro _ ⟨z, hz, rfl⟩ i
    refine eqOn_zero_polydisc_of_real (R := fun w ↦ cEval (p i) (G w)) hρ
      (fun w hw ↦ analyticAt_cEval (hc.analyticOnNhd w hw) (p i)) (fun u hu ↦ ?_) z hz
    rw [hc.real u hu, cEval_toCn, show MvPolynomial.eval (fun j ↦ (g u) j) (p i) = 0 from
      hM.subset_zeroSet (hc.mem u hu) i, Complex.ofReal_zero]
  refine ⟨P, g, G, hc, hsub, ?_⟩
  obtain ⟨b, _, q, hq, hLinj⟩ :=
    exists_injective_fderiv_coordinates hM ha hρ hc.toIsGraphChart
  set Ψ : Cn n → Cn d × (b → ℂ) := fun z ↦
    (complexifyCLM P (z - toCn a), fun v ↦ cEval (q v) z)
  set L : Cn n →L[ℂ] Cn d × (b → ℂ) :=
    (complexifyCLM P).prod (ContinuousLinearMap.pi fun v ↦ fderiv ℂ (cEval (q v)) (toCn a))
  have hstrict : HasStrictFDerivAt Ψ L (toCn a) := by
    refine HasStrictFDerivAt.prodMk ?_ (hasStrictFDerivAt_pi.2 fun v ↦ ?_)
    · have := (complexifyCLM P).hasStrictFDerivAt.comp (toCn a)
        ((hasStrictFDerivAt_id (toCn a)).sub_const (toCn a))
      simpa using this
    · exact (analyticAt_cEval analyticAt_id (q v)).hasStrictFDerivAt
  obtain ⟨σ, hσ, hinj⟩ := exists_injOn_ball hstrict hLinj
  refine ⟨min (σ / 2) ρ, lt_min (half_pos hσ) hρ, fun z ⟨hzV, hzb⟩ ↦ ?_⟩
  have hza : ‖z - toCn a‖ < min (σ / 2) ρ := by rwa [← dist_eq_norm]
  set w := complexifyCLM P (z - toCn a)
  have hwn : ‖w‖ ≤ ‖z - toCn a‖ := norm_complexifyCLM_le hc.norm_le _
  have hwρ : w ∈ polydisc d ρ := fun i ↦
    (PiLp.norm_apply_le w i).trans (hwn.trans (hza.le.trans (min_le_right _ _)))
  have h0 : (0 : Cn d) ∈ polydisc d ρ := fun i ↦ by simpa using hρ.le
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
  · obtain ⟨i, hi⟩ := hq v
    change cEval (q v) (G w) = cEval (q v) z
    rw [← hi]
    exact (hsub (mem_image_of_mem G hwρ) i).trans (hzV i).symm

end AlgebraicDesigns
