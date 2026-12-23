/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import RealSampling.Geometry.Analyticity.Implicit
public import RealSampling.Geometry.Analyticity.OneVariable
public import RealSampling.Geometry.Analyticity.Poly

/-!
# Tools for the several-variable analyticity theorem

The slices `t ↦ f (x', t)`, differentiation under a contour integral, vanishing of the moments of a
bounded meromorphic function, and the derivatives of `f` in the directions of `x'`.
See `blueprint/M07_Geometry.md`.
-/

open Set Filter Topology Metric Polynomial Complex
open scoped ContDiff Polynomial Real

@[expose] public section

namespace RealSampling

variable {m : ℕ}

/-! ## Slices -/

/-- A polynomial `p (x', t, y)` as a polynomial in `t` and `y`, for fixed `x'`. -/
noncomputable def sliceTY (x' : Fin m → ℝ) : MvPolynomial (Fin m ⊕ Fin 2) ℝ →ₐ[ℝ] ℝ[X][X] :=
  MvPolynomial.aeval (polyPoint (fun i ↦ C (C (x' i))) (C X) X)

/-- The polynomial `p (x', t, 0)` as a polynomial in `t`, for fixed `x'`. -/
noncomputable def sliceT (x' : Fin m → ℝ) : MvPolynomial (Fin m ⊕ Fin 2) ℝ →ₐ[ℝ] ℝ[X] :=
  MvPolynomial.aeval (polyPoint (fun i ↦ C (x' i)) X 0)

/-- Evaluation of `sliceTY`. -/
theorem evalEval_sliceTY (x' : Fin m → ℝ) (p : MvPolynomial (Fin m ⊕ Fin 2) ℝ) (t y : ℝ) :
    (sliceTY x' p).evalEval t y = MvPolynomial.aeval (polyPoint x' t y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [sliceTY]
  | add p q hp hq => simp only [map_add, evalEval_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, evalEval_mul, hp]
    congr 1
    rcases j with j | j
    · simp [sliceTY, polyPoint]
    · fin_cases j <;> simp [sliceTY, polyPoint, evalEval_C]

/-- Evaluation of `sliceT` at a real or complex point. -/
theorem aeval_sliceT {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    (x' : Fin m → ℝ) (p : MvPolynomial (Fin m ⊕ Fin 2) ℝ) (t : 𝕜) :
    Polynomial.aeval t (sliceT x' p) =
      MvPolynomial.aeval (polyPoint (fun i ↦ algebraMap ℝ 𝕜 (x' i)) t 0) p := by
  have h : (Polynomial.aeval t).comp (sliceT x') =
      MvPolynomial.aeval (polyPoint (fun i ↦ algebraMap ℝ 𝕜 (x' i)) t 0) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    rcases j with j | j
    · simp [sliceT, polyPoint]
    · fin_cases j <;> simp [sliceT, polyPoint]
  exact DFunLike.congr_fun h p

/-- The derivative in `y` commutes with `sliceTY`. -/
theorem derivative_sliceTY (x' : Fin m → ℝ) (p : MvPolynomial (Fin m ⊕ Fin 2) ℝ) :
    derivative (sliceTY x' p) = sliceTY x' (MvPolynomial.pderiv (Sum.inr 1) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [sliceTY]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, derivative_mul, MvPolynomial.pderiv_mul, map_add, hp]
    congr 2
    rcases j with j | j
    · simp [sliceTY, polyPoint]
    · fin_cases j <;> simp [sliceTY, polyPoint]

/-- Two polynomials in two variables with the same values are equal. -/
theorem eq_of_evalEval_eq {P Q : ℝ[X][X]} (h : ∀ t y : ℝ, P.evalEval t y = Q.evalEval t y) :
    P = Q := by
  refine eq_of_infinite_eval_eq P Q
    ((infinite_range_of_injective (C_injective (R := ℝ))).mono ?_)
  rintro - ⟨y, rfl⟩
  exact Polynomial.funext fun t ↦ h t y

/-- The one-variable theorem applied to the slices `t ↦ f (x', t)`. -/
theorem analyticAt_slice {F A B D : MvPolynomial (Fin m ⊕ Fin 2) ℝ}
    (hbez : A * F + B * MvPolynomial.pderiv (Sum.inr 1) F = D)
    (hDy : ∀ (x' : Fin m → ℝ) (t y : ℝ),
      MvPolynomial.aeval (polyPoint x' t y) D = MvPolynomial.aeval (polyPoint x' t 0) D)
    {f : (Fin m → ℝ) × ℝ → ℝ} {W : Set ((Fin m → ℝ) × ℝ)} (hW : IsOpen W)
    (hf : ContDiffOn ℝ ∞ f W)
    (hrel : ∀ p ∈ W, MvPolynomial.aeval (polyPoint p.1 p.2 (f p)) F = 0) (x' : Fin m → ℝ)
    (hD : ∃ t₀ : ℝ, MvPolynomial.aeval (polyPoint x' t₀ 0) D ≠ 0) {t : ℝ} (ht : (x', t) ∈ W) :
    AnalyticAt ℝ (fun t ↦ f (x', t)) t := by
  have heval : ∀ t : ℝ, (sliceT x' D).eval t = MvPolynomial.aeval (polyPoint x' t 0) D := by
    intro t
    simpa using aeval_sliceT (𝕜 := ℝ) x' D t
  refine analyticAt_of_bezout (U := (fun t ↦ (x', t)) ⁻¹' W) (Q := sliceTY x' F)
    (A := sliceTY x' A) (B := sliceTY x' B) (D := sliceT x' D)
    (hW.preimage (Continuous.prodMk_right x')) ht
    (hf.comp (contDiff_prodMk_right x').contDiffOn (mapsTo_preimage _ _)) ?_ ?_ fun t ht ↦ ?_
  · intro h0
    obtain ⟨t₀, ht₀⟩ := hD
    rw [← heval, h0, eval_zero] at ht₀
    exact ht₀ rfl
  · rw [derivative_sliceTY, ← map_mul, ← map_mul, ← map_add, hbez]
    refine eq_of_evalEval_eq fun t y ↦ ?_
    rw [evalEval_sliceTY, evalEval_C, heval, hDy]
  · rw [evalEval_sliceTY]
    exact hrel (x', t) ht

/-! ## Contour integrals and derivatives -/

/-- The real punctured neighbourhoods of `0` map to the complex ones. -/
theorem tendsto_ofReal_nhdsNE_zero : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.2
    ⟨(continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ ht ↦ ofReal_ne_zero.2 ht⟩

/-- Differentiation under a contour integral. -/
theorem hasDerivAt_circleIntegral_of_analyticAt {f : ℂ × ℂ → ℂ} {f' : ℂ → ℂ} {s : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hf : ∀ η ∈ sphere (0 : ℂ) r, AnalyticAt ℂ f (s, η))
    (hf' : ∀ η ∈ sphere (0 : ℂ) r, HasDerivAt (fun s ↦ f (s, η)) (f' η) s) :
    HasDerivAt (fun s ↦ ∮ η in C(0, r), f (s, η)) (∮ η in C(0, r), f' η) s := by
  have hf₁ : ∀ η ∈ sphere (0 : ℂ) |r|, AnalyticAt ℂ f (s, η) := by rwa [abs_of_nonneg hr]
  have h := (TauCeti.hasFDerivAt_circleIntegral (c := 0) (R := r) (p := s) hf₁).hasDerivAt
  refine h.congr_deriv ?_
  set L : ℂ → ℂ →L[ℂ] ℂ := fun η ↦ (fderiv ℂ f (s, η)).comp (ContinuousLinearMap.inl ℂ ℂ ℂ)
  have hL : ContinuousOn L (sphere 0 r) := by
    intro η hη
    have h1 : ContinuousAt (fderiv ℂ f) (s, η) := (hf η hη).fderiv.continuousAt
    exact ((h1.comp (f := fun η : ℂ ↦ (s, η))
      (Continuous.prodMk_right s).continuousAt).clm_comp continuousAt_const).continuousWithinAt
  change (∫ θ in (0 : ℝ)..2 * π, deriv (circleMap 0 r) θ • L (circleMap 0 r θ)) 1 =
    ∫ θ in (0 : ℝ)..2 * π, deriv (circleMap 0 r) θ • f' (circleMap 0 r θ)
  rw [ContinuousLinearMap.intervalIntegral_apply]
  · refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hη : circleMap 0 r θ ∈ sphere (0 : ℂ) r := circleMap_mem_sphere 0 hr θ
    change deriv (circleMap 0 r) θ • L (circleMap 0 r θ) 1 = _
    congr 1
    have h1 := (hf _ hη).differentiableAt.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s (circleMap 0 r θ)))
    exact h1.unique (hf' _ hη)
  · have : Continuous (deriv (circleMap 0 r)) := by
      rw [funext (deriv_circleMap 0 r)]
      fun_prop
    exact (this.continuousOn.smul (hL.comp (continuous_circleMap 0 r).continuousOn
      fun θ _ ↦ circleMap_mem_sphere 0 hr θ)).intervalIntegrable

/-- An analytic function all whose derivatives vanish at a point vanishes on a disc around it. -/
theorem eqOn_zero_ball_of_iteratedDeriv {c : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hc : AnalyticOnNhd ℂ c (ball 0 ρ)) (h0 : ∀ l, iteratedDeriv l c 0 = 0) :
    EqOn c 0 (ball 0 ρ) := by
  have hc0 := hc 0 (mem_ball_self hρ)
  have htop : analyticOrderAt c 0 = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.2 fun n ↦ ?_
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hc0).2 fun i _ ↦ h0 i
  exact hc.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 ρ).isPreconnected
    (mem_ball_self hρ) (analyticOrderAt_eq_top.1 htop)

/-- A function that is analytic on a punctured disc, meromorphic at its centre and bounded on the
positive reals has vanishing moments. -/
theorem circleIntegral_mul_pow_eq_zero_of_bounded {μ : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hμ : ∀ ζ : ℂ, ‖ζ‖ ≤ r → ζ ≠ 0 → AnalyticAt ℂ μ ζ) (hmer : MeromorphicAt μ 0) {C : ℝ}
    (hbd : ∀ t ∈ Ioo 0 r, ‖μ (t : ℂ)‖ ≤ C) (j : ℕ) : (∮ η in C(0, r), μ η * η ^ j) = 0 := by
  have hord : 0 ≤ meromorphicOrderAt μ 0 := by
    by_contra h
    have h1 := tendsto_cobounded_of_meromorphicOrderAt_neg (not_le.1 h)
    have h2 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_ofReal_nhdsNE_zero.mono_left (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt ht)
    have h3 := (tendsto_norm_cobounded_atTop.comp (h1.comp h2)).eventually_gt_atTop C
    obtain ⟨t, ht, htC⟩ := (h3.and (Ioo_mem_nhdsGT hr)).exists
    exact (hbd t htC).not_gt ht
  obtain ⟨L, hL⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hmer hord
  set M := Function.update μ 0 L
  have hMμ : ∀ ζ ≠ (0 : ℂ), M ζ = μ ζ := fun ζ hζ ↦ Function.update_of_ne hζ _ _
  have hM : ∀ ζ ∈ closedBall (0 : ℂ) r, AnalyticAt ℂ M ζ := by
    intro ζ hζ
    rcases eq_or_ne ζ 0 with rfl | hζ0
    · refine MeromorphicAt.analyticAt (hmer.congr ?_) (continuousAt_update_same.2 hL)
      exact eventually_nhdsWithin_of_forall fun z hz ↦ (hMμ z hz).symm
    · refine (hμ ζ (mem_closedBall_zero_iff.1 hζ) hζ0).congr ?_
      filter_upwards [isOpen_ne.mem_nhds hζ0] with z hz using (hMμ z hz).symm
  have han : ∀ ζ ∈ closedBall (0 : ℂ) r, AnalyticAt ℂ (fun η ↦ M η * η ^ j) ζ := fun ζ hζ ↦
    (hM ζ hζ).fun_mul (analyticAt_id.fun_pow j)
  have h0 : (∮ η in C(0, r), M η * η ^ j) = 0 :=
    circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty
      (fun η hη ↦ (han η hη).continuousAt.continuousWithinAt)
      (fun η hη ↦ (han η (ball_subset_closedBall hη.1)).differentiableAt)
  refine (circleIntegral.integral_congr hr.le fun η hη ↦ ?_).trans h0
  simp only [hMμ η (ne_of_mem_sphere hη hr.ne')]

/-! ## Derivatives of the real function -/

/-- The real derivatives of `f` in a direction `v` of `x'` are given by `rootDeriv`, and they are
continuous. -/
theorem exists_rootDeriv_extension {F : MvPolynomial (Fin m ⊕ Fin 2) ℝ}
    {f : (Fin m → ℝ) × ℝ → ℝ} {W : Set ((Fin m → ℝ) × ℝ)} (hW : IsOpen W)
    (hf : ContDiffOn ℝ ∞ f W)
    (hrel : ∀ p ∈ W, MvPolynomial.aeval (polyPoint p.1 p.2 (f p)) F = 0) (v : Fin m → ℝ)
    (l : ℕ) : ∃ φ : (Fin m → ℝ) × ℝ → ℝ, ContDiffOn ℝ ∞ φ W ∧ ∀ t : ℝ, (0, t) ∈ W →
      MvPolynomial.aeval (polyPoint 0 t (f (0, t))) (MvPolynomial.pderiv (Sum.inr 1) F) ≠ 0 →
      rootDeriv F v l 0 t (f (0, t)) = φ (0, t) := by
  have key : ∀ l, ∃ φ : (Fin m → ℝ) × ℝ → ℝ, ContDiffOn ℝ ∞ φ W ∧ ∀ t : ℝ, (0, t) ∈ W →
      MvPolynomial.aeval (polyPoint 0 t (f (0, t))) (MvPolynomial.pderiv (Sum.inr 1) F) ≠ 0 →
      ∀ᶠ s in 𝓝 (0 : ℝ),
        rootDeriv F v l (fun i ↦ s * v i) t (f (fun i ↦ s * v i, t)) =
          φ (fun i ↦ s * v i, t) := by
    intro l
    induction l with
    | zero => exact ⟨f, hf, fun t _ _ ↦ Eventually.of_forall fun s ↦ rootDeriv_zero ..⟩
    | succ l ih =>
      obtain ⟨φ, hφ, hφeq⟩ := ih
      refine ⟨fun p ↦ fderiv ℝ φ p (v, 0),
        (hφ.fderiv_of_isOpen hW le_rfl).clm_apply contDiffOn_const, fun t ht hG ↦ ?_⟩
      set x : ℝ → Fin m → ℝ := fun s i ↦ s * v i with hx
      have hx0 : x 0 = 0 := by
        funext i
        simp [hx]
      have hxc : Continuous fun s ↦ (x s, t) := by fun_prop
      have hWs : ∀ᶠ s in 𝓝 (0 : ℝ), (x s, t) ∈ W :=
        (hxc.tendsto' 0 (0, t) (by rw [hx0])).eventually (hW.mem_nhds ht)
      have hfs : ContinuousAt (fun s ↦ f (x s, t)) 0 := by
        refine ContinuousAt.comp (g := f) (f := fun s ↦ (x s, t)) ?_ hxc.continuousAt
        exact hf.continuousOn.continuousAt (hW.mem_nhds (by rwa [hx0]))
      have hGs : ∀ᶠ s in 𝓝 (0 : ℝ), MvPolynomial.aeval (polyPoint (x s) t (f (x s, t)))
          (MvPolynomial.pderiv (Sum.inr 1) F) ≠ 0 := by
        have hc : ContinuousAt (fun s ↦ MvPolynomial.aeval (polyPoint (x s) t (f (x s, t)))
            (MvPolynomial.pderiv (Sum.inr 1) F)) 0 := by
          simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
          refine (MvPolynomial.continuous_eval _).continuousAt.comp
            (f := fun s ↦ polyPoint (x s) t (f (x s, t))) (continuousAt_pi.2 fun j ↦ ?_)
          rcases j with j | j
          · exact (continuous_mul_const (v j)).continuousAt
          · fin_cases j
            exacts [continuousAt_const, hfs]
        exact hc.eventually_ne (by rwa [hx0])
      filter_upwards [(hWs.and hGs).eventually_nhds, hφeq t ht hG |>.eventually_nhds]
        with s hs hse
      have hsW : (x s, t) ∈ W := hs.self_of_nhds.1
      have hxd : HasDerivAt x v s := hasDerivAt_pi.2 fun i ↦ hasDerivAt_mul_const (v i)
      have hpd : HasDerivAt (fun s ↦ (x s, t)) (v, (0 : ℝ)) s :=
        hxd.prodMk (hasDerivAt_const s t)
      have hfd : DifferentiableAt ℝ (fun s ↦ f (x s, t)) s :=
        ((hf.contDiffAt (hW.mem_nhds hsW)).differentiableAt
          (by simp)).comp s hpd.differentiableAt
      have h1 := hasDerivAt_rootDeriv (𝕜 := ℝ) F v l t (y := fun s ↦ f (x s, t)) (s := s) hfd
        (hs.mono fun s' hs' ↦ by simpa [hx] using hrel _ hs'.1)
        (by simpa [hx] using hs.self_of_nhds.2)
      have h2 : HasDerivAt (fun s ↦ φ (x s, t)) (fderiv ℝ φ (x s, t) (v, 0)) s :=
        ((hφ.contDiffAt (hW.mem_nhds hsW)).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivAt s hpd
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
      exact h1.unique (h2.congr_of_eventuallyEq hse)
  obtain ⟨φ, hφ, hφeq⟩ := key l
  refine ⟨φ, hφ, fun t ht hG ↦ ?_⟩
  have h := (hφeq t ht hG).self_of_nhds
  simp only [zero_mul] at h
  exact h

/-- `rootDeriv` at a real point, computed over `ℂ`. -/
theorem rootDeriv_algebraMap (F : MvPolynomial (Fin m ⊕ Fin 2) ℝ) (v : Fin m → ℝ) (l : ℕ)
    (x' : Fin m → ℝ) (t y : ℝ) :
    rootDeriv F v l (fun i ↦ (x' i : ℂ)) (t : ℂ) (y : ℂ) = ((rootDeriv (𝕜 := ℝ) F v l x' t y :
        ℝ) : ℂ) := by
  simp only [rootDeriv, ← Complex.coe_algebraMap, aeval_polyPoint_algebraMap, map_div₀, map_pow]

/-- `rootDeriv` composed with analytic functions is analytic where `∂_y F ≠ 0`. -/
theorem analyticAt_rootDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : MvPolynomial (Fin m ⊕ Fin 2) ℝ) (v : Fin m → ℝ) (l : ℕ) {x' : Fin m → E → ℂ}
    {t y : E → ℂ} {z : E} (hx : ∀ i, AnalyticAt ℂ (x' i) z) (ht : AnalyticAt ℂ t z)
    (hy : AnalyticAt ℂ y z)
    (hG : MvPolynomial.aeval (polyPoint (fun i ↦ x' i z) (t z) (y z))
      (MvPolynomial.pderiv (Sum.inr 1) F) ≠ 0) :
    AnalyticAt ℂ (fun w ↦ rootDeriv F v l (fun i ↦ x' i w) (t w) (y w)) z :=
  (analyticAt_aeval_polyPoint _ hx ht hy).fun_div
    ((analyticAt_aeval_polyPoint _ hx ht hy).fun_pow _) (pow_ne_zero _ hG)

/-! ## The slice `x' = 0` -/

/-- A polynomial evaluated at `(0, ζ, h₀ ζ)` is analytic in `ζ`. -/
theorem analyticAt_aeval_zero (q : MvPolynomial (Fin m ⊕ Fin 2) ℝ) {h₀ : ℂ → ℂ} {ζ : ℂ}
    (h : AnalyticAt ℂ h₀ ζ) :
    AnalyticAt ℂ (fun z ↦ MvPolynomial.aeval (polyPoint (0 : Fin m → ℂ) z (h₀ z)) q) ζ :=
  analyticAt_aeval_polyPoint (𝕂 := ℂ) (𝕜 := ℂ) q (x' := fun (_ : Fin m) (_ : ℂ) ↦ (0 : ℂ))
    (t := fun z : ℂ ↦ z) (y := h₀) (fun _ ↦ analyticAt_const) analyticAt_id h

/-- `rootDeriv` along the line `σ ↦ σ v` is analytic in `(σ, t)` where `∂_y F ≠ 0`. -/
theorem analyticAt_rootDeriv_line (F : MvPolynomial (Fin m ⊕ Fin 2) ℝ) (v : Fin m → ℝ) (l : ℕ)
    {y : ℂ × ℂ → ℂ} {z₀ : ℂ × ℂ} (hy : AnalyticAt ℂ y z₀)
    (hG : MvPolynomial.aeval (polyPoint (fun i ↦ z₀.1 * algebraMap ℝ ℂ (v i)) z₀.2 (y z₀))
      (MvPolynomial.pderiv (Sum.inr 1) F) ≠ 0) :
    AnalyticAt ℂ
      (fun z : ℂ × ℂ ↦ rootDeriv F v l (fun i ↦ z.1 * algebraMap ℝ ℂ (v i)) z.2 (y z)) z₀ :=
  analyticAt_rootDeriv F v l (x' := fun i (z : ℂ × ℂ) ↦ z.1 * algebraMap ℝ ℂ (v i))
    (t := fun z : ℂ × ℂ ↦ z.2) (y := y) (fun _ ↦ analyticAt_fst.fun_mul analyticAt_const)
    analyticAt_snd hy hG

/-! ## The implicit root along a compact set -/

/-- The roots `y` of `F (x', ζ, y) = 0` near `h₀ ζ`, `ζ` in a compact set `K`, form an analytic
function of `(x', ζ)` for `x'` near `0`. -/
theorem exists_implicit_root (F : MvPolynomial (Fin m ⊕ Fin 2) ℝ) {h₀ : ℂ → ℂ} {K : Set ℂ}
    (hK : IsCompact K) (han : ∀ ζ ∈ K, AnalyticAt ℂ h₀ ζ)
    (h0 : ∀ ζ ∈ K, MvPolynomial.aeval (polyPoint (0 : Fin m → ℂ) ζ (h₀ ζ)) F = 0)
    (hd : ∀ ζ ∈ K, MvPolynomial.aeval (polyPoint (0 : Fin m → ℂ) ζ (h₀ ζ))
      (MvPolynomial.pderiv (Sum.inr 1) F) ≠ 0) :
    ∃ ε > (0 : ℝ), ∃ g : (Fin m → ℂ) × ℂ → ℂ, (∀ ζ ∈ K, g (0, ζ) = 0) ∧
      ∀ᶠ x' in 𝓝 (0 : Fin m → ℂ), ∀ ζ ∈ K, (ζ ∈ interior K → AnalyticAt ℂ g (x', ζ)) ∧
        ‖g (x', ζ)‖ < ε ∧
        MvPolynomial.aeval (polyPoint x' ζ (h₀ ζ + g (x', ζ))) F = 0 ∧
        ∀ v : ℂ, ‖v‖ < ε → MvPolynomial.aeval (polyPoint x' ζ (h₀ ζ + v)) F = 0 →
          v = g (x', ζ) := by
  refine exists_implicit_on_compact (E := Fin m → ℂ)
    (Φ := fun q ↦ MvPolynomial.aeval (polyPoint q.1.1 q.1.2 (h₀ q.1.2 + q.2)) F) hK
    (fun ζ hζ ↦ ?_) (fun ζ hζ ↦ ?_) (fun ζ hζ ↦ ?_)
  · have hsnd : AnalyticAt ℂ (fun q : ((Fin m → ℂ) × ℂ) × ℂ ↦ q.1.2) ((0, ζ), 0) :=
      analyticAt_snd.comp analyticAt_fst
    refine analyticAt_aeval_polyPoint F (x' := fun i (q : ((Fin m → ℂ) × ℂ) × ℂ) ↦ q.1.1 i)
      (t := fun q ↦ q.1.2) (y := fun q ↦ h₀ q.1.2 + q.2) (fun i ↦ ?_) hsnd
      (((han ζ hζ).comp_of_eq hsnd rfl).fun_add analyticAt_snd)
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m ↦ ℂ) i).analyticAt _).comp
      (analyticAt_fst.comp analyticAt_fst)
  · simpa only [add_zero] using h0 ζ hζ
  · have h1 : HasDerivAt (fun v : ℂ ↦ h₀ ζ + v) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add (h₀ ζ)
    have h2 := hasDerivAt_aeval_polyPoint (𝕜 := ℂ) F 0 ζ (h₀ ζ)
    have h3 := h2.comp_of_eq (0 : ℂ) h1 (add_zero _).symm
    rw [mul_one] at h3
    exact ne_of_eq_of_ne h3.deriv (hd ζ hζ)

end RealSampling
