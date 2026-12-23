/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.Flow.Viability
public import AlgebraicDesigns.MZ.Basic
public import AlgebraicDesigns.Partition.Basic

/-!
# Moving the points along the gradient

Lemma 3.3 of the paper: the points of an area regular partition are moved along the integral curves
of `∇_M P / U_ε(|∇_M P|)`. See `blueprint/M07_Flow.md`.

## Implementation notes

* SIMPLIFICATION: the smooth function `U_ε` of the paper is replaced by `max(·, ε)`, which is enough
  since Lipschitz fields have unique integral curves.
* The continuity in the polynomial uses that `f ↦ ∇_M s(f)`, with `s` a linear choice of
  polynomials, is a linear map from the finite-dimensional space `𝒫_t⁰` to `C(M, ℝⁿ)`.
* NOTEBOOK: the paper removes from `R_i` the points `x_j'` (then `R_i'` is not closed and the ball
  `B(c₁')` must avoid them). It is enough to add `x_i'` to `R_i`. Also, `A` must be the constant of
  Corollary 2.6 for the constant `c₂'` of the enlarged partition, which depends on `K_M`; this is
  possible because `K_M` does not depend on `c₂`.
-/

open MeasureTheory Metric Set Filter Topology RealSampling
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

variable {n d : ℕ} {ι : Type*} {p : ι → MvPolynomial (Fin n) ℝ} {M : Set (Rn n)}

/-- The map `v ↦ v / max(|v|, ε)`. -/
private def clamp (ε : ℝ) (v : Rn n) : Rn n := (max ‖v‖ ε)⁻¹ • v

private lemma norm_clamp_le_one {ε : ℝ} (hε : 0 < ε) (v : Rn n) : ‖clamp ε v‖ ≤ 1 := by
  have hm : 0 < max ‖v‖ ε := lt_max_of_lt_right hε
  rw [clamp, norm_smul, norm_inv, Real.norm_of_nonneg hm.le, inv_mul_le_iff₀ hm, mul_one]
  exact le_max_left _ _

private lemma norm_clamp_sub_le {ε : ℝ} (hε : 0 < ε) (v w : Rn n) :
    ‖clamp ε v - clamp ε w‖ ≤ 2 / ε * ‖v - w‖ := by
  set a := max ‖v‖ ε with ha
  set b := max ‖w‖ ε with hb
  have ha0 : 0 < a := lt_max_of_lt_right hε
  have hb0 : 0 < b := lt_max_of_lt_right hε
  have haε : ε ≤ a := le_max_right _ _
  have hab : |b - a| ≤ ‖v - w‖ := by
    rw [abs_sub_comm]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_norm_sub_norm_le _ _)
  have h1 : ‖a⁻¹ • (v - w)‖ ≤ ‖v - w‖ / ε := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ha0.le, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hε haε
  have h2 : ‖(a⁻¹ - b⁻¹) • w‖ ≤ ‖v - w‖ / ε := by
    have e : a⁻¹ - b⁻¹ = (b - a) / a / b := by
      have := ha0.ne'
      have := hb0.ne'
      field_simp
    rw [norm_smul, e, Real.norm_eq_abs, abs_div, abs_div, abs_of_pos ha0, abs_of_pos hb0]
    calc |b - a| / a / b * ‖w‖ ≤ |b - a| / a / b * b :=
          mul_le_mul_of_nonneg_left (le_max_left _ _)
            (div_nonneg (div_nonneg (abs_nonneg _) ha0.le) hb0.le)
      _ = |b - a| / a := div_mul_cancel₀ _ hb0.ne'
      _ ≤ ‖v - w‖ / ε := div_le_div₀ (norm_nonneg _) hab hε haε
  have hsplit : clamp ε v - clamp ε w = a⁻¹ • (v - w) + (a⁻¹ - b⁻¹) • w := by
    rw [clamp, clamp, ← ha, ← hb, smul_sub, sub_smul]; abel
  rw [hsplit, show 2 / ε * ‖v - w‖ = ‖v - w‖ / ε + ‖v - w‖ / ε by ring]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma differentiableAt_evalAt (P : MvPolynomial (Fin n) ℝ) (z : Rn n) :
    DifferentiableAt ℝ (evalAt P) z :=
  (contDiff_eval P).contDiffAt.differentiableAt (by simp)

private lemma tangentialGradient_add (P Q : MvPolynomial (Fin n) ℝ) (x : M) :
    tangentialGradient M (P + Q) x = tangentialGradient M P x + tangentialGradient M Q x := by
  have h : gradient (evalAt (P + Q)) (x : Rn n) =
      gradient (evalAt P) x + gradient (evalAt Q) x := by
    have e : evalAt (P + Q) = evalAt P + evalAt Q := by
      funext z; simp
    rw [gradient, gradient, gradient, e,
      fderiv_add (differentiableAt_evalAt P _) (differentiableAt_evalAt Q _), map_add]
  unfold tangentialGradient
  rw [← map_add]
  exact congrArg _ h

private lemma tangentialGradient_smul (c : ℝ) (P : MvPolynomial (Fin n) ℝ) (x : M) :
    tangentialGradient M (c • P) x = c • tangentialGradient M P x := by
  have h : gradient (evalAt (c • P)) (x : Rn n) = c • gradient (evalAt P) x := by
    have e : evalAt (c • P) = c • evalAt P := by
      funext z; simp
    rw [gradient, gradient, e, fderiv_const_smul (differentiableAt_evalAt P _), map_smulₛₗ]
    simp
  unfold tangentialGradient
  rw [← map_smul]
  exact congrArg _ h

private lemma tangentialGradient_C (c : ℝ) (x : M) :
    tangentialGradient M (MvPolynomial.C c) x = 0 := by
  have h : gradient (evalAt (MvPolynomial.C c)) (x : Rn n) = 0 := by
    have e : evalAt (MvPolynomial.C c : MvPolynomial (Fin n) ℝ) = fun _ ↦ c := by
      funext z; simp
    rw [e, gradient_fun_const]
  unfold tangentialGradient
  rw [← map_zero (tangentSpaceAt M (x : Rn n)).starProjection]
  exact congrArg _ h

/-- Tangent vectors of a compact submanifold: `d(a + h v, M) = o(h)`. -/
private lemma tendsto_infDist_tangent (hM : IsCompact M) (hs : IsSmoothSubmanifold d M)
    {a v : Rn n} (ha : a ∈ M) (hv : v ∈ tangentSpaceAt M a) :
    Tendsto (fun h : ℝ ↦ infDist (a + h • v) M / h) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ρ, hρ, -, hchart⟩ := exists_graphChart hM hs
  obtain ⟨P, g, h⟩ := hchart a ha
  have h0 : ∀ i, |(0 : Rn d) i| < ρ := fun i ↦ by simpa using hρ
  rw [← h.map_zero, h.tangentSpaceAt_eq h0 (by rw [h.map_zero, dist_self]; exact hρ)] at hv
  obtain ⟨w, hw⟩ := hv
  replace hw : fderiv ℝ g 0 w = v := hw
  have hder : HasDerivAt (fun t : ℝ ↦ g (t • w)) v 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    have h2 : HasFDerivAt g (fderiv ℝ g 0) ((0 : ℝ) • w) := by
      rw [zero_smul]; exact h.hasFDerivAt h0
    have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
    rwa [hw] at h3
  have hlim := tendsto_iff_norm_sub_tendsto_zero.1 hder.tendsto_slope_zero_right
  have hcube : ∀ᶠ t : ℝ in 𝓝 0, t • w ∈ {u : Rn d | ∀ i, |u i| < ρ} :=
    ((continuous_id.smul continuous_const).tendsto' (0 : ℝ) (0 : Rn d) (by simp)).eventually
      ((isOpen_openCube d ρ).mem_nhds h0)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_nonneg infDist_nonneg (le_of_lt ht)
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hcube] with t (ht : 0 < t) htc
    have hmem : g (t • w) ∈ M := h.mem _ fun i ↦ (htc i).le
    have e : t⁻¹ • (g ((0 + t) • w) - g ((0 : ℝ) • w)) - v =
        t⁻¹ • (g (t • w) - (a + t • v)) := by
      rw [zero_add, zero_smul, h.map_zero, ← sub_sub, smul_sub _ _ (t • v),
        inv_smul_smul₀ ht.ne']
    rw [e, norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ ht.le
    rw [← dist_eq_norm, dist_comm]
    exact infDist_le_dist_of_mem hmem

/-- The tangential gradient of a polynomial is Lipschitz on `M`. -/
private lemma exists_lipschitz_tangentialGradient [Finite ι] (hM : IsAlgebraicManifold d p M)
    (Q : MvPolynomial (Fin n) ℝ) :
    ∃ (K : ℝ≥0) (G : Rn n → Rn n), LipschitzOnWith K G M ∧
      ∀ x : M, G x = tangentialGradient M Q x := by
  obtain ⟨k, W, V, hW, -, hV⟩ := hM.exists_polynomial_gradient
  set G : Rn n → Rn n := fun z ↦ (evalAt W z)⁻¹ • WithLp.toLp 2 fun j ↦ evalAt (V Q j) z
  have hG : ∀ x : M, G x = tangentialGradient M Q x := fun x ↦ by
    ext j
    simp only [G, PiLp.smul_apply, smul_eq_mul, hV Q x j]
    rw [inv_mul_cancel_left₀ (hW x x.property).ne']
  have hloc : LocallyLipschitzOn M G := fun z hz ↦ by
    have h1 : ContDiffAt ℝ 1 (fun z : Rn n ↦ WithLp.toLp 2 fun j ↦ evalAt (V Q j) z) z :=
      (contDiffAt_piLp 2).2 fun j ↦ (contDiff_eval (V Q j)).contDiffAt.of_le (by simp)
    have h2 : ContDiffAt ℝ 1 G z :=
      (((contDiff_eval W).contDiffAt.of_le (by simp)).inv (hW z hz).ne').smul h1
    obtain ⟨K, t, ht, h3⟩ := h2.exists_lipschitzOnWith
    exact ⟨K, t, nhdsWithin_le_nhds ht, h3⟩
  obtain ⟨K, hK⟩ := hloc.exists_lipschitzOnWith_of_compact hM.isCompact
  exact ⟨K, G, hK, hG⟩

open scoped Classical in
/-- The field `∇_M Q / max(|∇_M Q|, ε)` on `M`, extended by zero. -/
private def field (M : Set (Rn n)) (ε : ℝ) (Q : MvPolynomial (Fin n) ℝ) (z : Rn n) : Rn n :=
  if h : z ∈ M then clamp ε (tangentialGradient M Q ⟨z, h⟩) else 0

private lemma field_apply (ε : ℝ) (Q : MvPolynomial (Fin n) ℝ) (x : M) :
    field M ε Q x = clamp ε (tangentialGradient M Q x) := by
  rw [field, dite_eq_left x.property]

private lemma exists_lipschitz_field [Finite ι] (hM : IsAlgebraicManifold d p M) {ε : ℝ}
    (hε : 0 < ε) (Q : MvPolynomial (Fin n) ℝ) : ∃ L : ℝ≥0, LipschitzOnWith L (field M ε Q) M := by
  obtain ⟨K, G, hK, hG⟩ := exists_lipschitz_tangentialGradient hM Q
  refine ⟨(2 / ε).toNNReal * K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have h2 : (0 : ℝ) ≤ 2 / ε := by positivity
  have h1 : ‖G x - G y‖ ≤ K * dist x y := by
    simpa only [dist_eq_norm] using hK.dist_le_mul x hx y hy
  rw [dist_eq_norm, field_apply ε Q ⟨x, hx⟩, field_apply ε Q ⟨y, hy⟩, ← hG, ← hG,
    NNReal.coe_mul, Real.coe_toNNReal _ h2, mul_assoc]
  exact (norm_clamp_sub_le hε _ _).trans (mul_le_mul_of_nonneg_left h1 h2)

/-- The integral curve of the field through a point of `M`. -/
private lemma exists_curve [Finite ι] (hM : IsAlgebraicManifold d p M) {ε T : ℝ} (hε : 0 < ε)
    (hT : 0 ≤ T) (Q : MvPolynomial (Fin n) ℝ) (x : M) :
    ∃ γ : ℝ → Rn n, γ 0 = x ∧ (∀ s ∈ Icc 0 T, γ s ∈ M) ∧
      (∀ s ∈ Icc 0 T, HasDerivWithinAt γ (field M ε Q (γ s)) (Icc 0 T) s) ∧
        LipschitzOnWith 1 γ (Icc 0 T) := by
  obtain ⟨L, hL⟩ := exists_lipschitz_field hM hε Q
  refine exists_integralCurve_of_tangent hM.isCompact.isClosed hL (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    hT x.property
  · rw [field_apply ε Q ⟨z, hz⟩]
    exact norm_clamp_le_one hε _
  · refine tendsto_infDist_tangent hM.isCompact hM.isSmoothSubmanifold hz ?_
    rw [field_apply ε Q ⟨z, hz⟩]
    exact Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)

/-- A linear choice of polynomials of degree at most `t` for the elements of `𝒫_t⁰`. -/
private lemma exists_section (d : ℕ) (M : Set (Rn n)) (t : ℕ) :
    ∃ S : meanZeroSpace d M t →ₗ[ℝ] MvPolynomial (Fin n) ℝ,
      ∀ f, (S f).totalDegree ≤ t ∧ polyFun M (S f) = f := by
  let r : MvPolynomial.restrictTotalDegree (Fin n) ℝ t →ₗ[ℝ] polySpace M t :=
    (polyFun M).restrict fun P hP ↦ Submodule.mem_map_of_mem hP
  have hr : Function.Surjective r := by
    rintro ⟨f, P, hP, rfl⟩
    exact ⟨⟨P, hP⟩, rfl⟩
  obtain ⟨g, hg⟩ := r.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hr)
  let j : meanZeroSpace d M t →ₗ[ℝ] polySpace M t := Submodule.inclusion fun f hf ↦ hf.1
  refine ⟨(MvPolynomial.restrictTotalDegree (Fin n) ℝ t).subtype ∘ₗ g ∘ₗ j, fun f ↦ ⟨?_, ?_⟩⟩
  · exact (MvPolynomial.mem_restrictTotalDegree _ _ _).1 (g (j f)).property
  · exact congrArg Subtype.val (LinearMap.congr_fun hg (j f))

private lemma finiteDimensional_meanZeroSpace (d : ℕ) (M : Set (Rn n)) (t : ℕ) :
    FiniteDimensional ℝ (meanZeroSpace d M t) := by
  have : FiniteDimensional ℝ (polySpace M t) := by
    unfold polySpace; infer_instance
  exact Submodule.finiteDimensional_of_le (show meanZeroSpace d M t ≤ polySpace M t from
    fun f hf ↦ hf.1)

/-- The curves depend continuously on the polynomial. -/
private lemma continuous_curve [Finite ι] (hM : IsAlgebraicManifold d p M) {t : ℕ} {ε T : ℝ}
    (hε : 0 < ε) (S : meanZeroSpace d M t →ₗ[ℝ] MvPolynomial (Fin n) ℝ) (x : M)
    (γ : meanZeroSpace d M t → ℝ → Rn n) (h0 : ∀ f, γ f 0 = x)
    (hγM : ∀ f, ∀ s ∈ Icc 0 T, γ f s ∈ M)
    (hγ : ∀ f, ∀ s ∈ Icc 0 T, HasDerivWithinAt (γ f) (field M ε (S f) (γ f s)) (Icc 0 T) s)
    {s : ℝ} (hs : s ∈ Icc 0 T) : Continuous fun f ↦ γ f s := by
  have := isCompact_iff_compactSpace.1 hM.isCompact
  have := finiteDimensional_meanZeroSpace d M t
  let Φ : meanZeroSpace d M t →ₗ[ℝ] C(M, Rn n) :=
    { toFun := fun f ↦ ⟨tangentialGradient M (S f),
        continuous_tangentialGradient hM.isCompact hM.isSmoothSubmanifold _⟩
      map_add' := fun f g ↦ by
        ext1 z
        simp [tangentialGradient_add]
      map_smul' := fun c f ↦ by
        ext1 z
        simp [tangentialGradient_smul] }
  have hΦ : Continuous Φ := Φ.continuous_of_finiteDimensional
  refine continuous_iff_continuousAt.2 fun f₀ ↦ tendsto_iff_dist_tendsto_zero.2 ?_
  obtain ⟨L, hL⟩ := exists_lipschitz_field hM hε (S f₀)
  set e : meanZeroSpace d M t → ℝ := fun f ↦ 2 / ε * ‖Φ f₀ - Φ f‖
  have he : Tendsto e (𝓝 f₀) (𝓝 0) := by
    have : Continuous e := continuous_const.mul (continuous_const.sub hΦ).norm
    simpa [e] using this.tendsto f₀
  have hlim : Tendsto (fun f ↦ gronwallBound 0 L (e f) s) (𝓝 f₀) (𝓝 0) := by
    have := ((gronwallBound_continuous_ε 0 L s).tendsto 0).comp he
    rwa [gronwallBound_ε0_δ0] at this
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun f ↦ ?_) hlim
  rw [dist_comm]
  refine dist_integralCurve_le hL (fun z hz ↦ ?_) ((h0 f₀).trans (h0 f).symm) (hγM f₀)
    (hγM f) (hγ f₀) (hγ f) s hs
  rw [field_apply ε _ ⟨z, hz⟩, field_apply ε _ ⟨z, hz⟩]
  refine (norm_clamp_sub_le hε _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (Φ f₀ - Φ f).norm_coe_le_norm ⟨z, hz⟩

/-- The derivative of a polynomial along an integral curve of the field. -/
private lemma hasDerivWithinAt_eval_curve {ε : ℝ} (P Q : MvPolynomial (Fin n) ℝ)
    (hPQ : tangentialGradient M P = tangentialGradient M Q) {γ : ℝ → Rn n} {I : Set ℝ} {s : ℝ}
    (x : M) (hx : γ s = x) (hγ : HasDerivWithinAt γ (field M ε Q (γ s)) I s) :
    HasDerivWithinAt (fun s ↦ evalAt P (γ s))
      (‖tangentialGradient M P x‖ ^ 2 / max ‖tangentialGradient M P x‖ ε) I s := by
  have h1 := (differentiableAt_evalAt P (γ s)).hasFDerivAt.comp_hasDerivWithinAt s hγ
  refine h1.congr_deriv ?_
  rw [← inner_gradient_left, hx, field_apply, ← hPQ, clamp]
  set H := tangentialGradient M P x
  set c := (max ‖H‖ ε)⁻¹
  have hmem : c • H ∈ tangentSpaceAt M (x : Rn n) :=
    Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)
  have h2 : inner ℝ (gradient (evalAt P) (x : Rn n)) (c • H) = inner ℝ H (c • H) := by
    conv_lhs => rw [← Submodule.starProjection_eq_self_iff.2 hmem]
    rw [← Submodule.inner_starProjection_left_eq_right]
    rfl
  rw [h2, real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div]

/-- The integral curves of the field `∇_M P / max(|∇_M P|, ε)` on `M` for the polynomials
`P ∈ 𝒫_t⁰`: they stay in `M`, have speed at most `1`, and at each time they depend continuously on
the polynomial. -/
theorem IsAlgebraicManifold.exists_gradientFlow [Finite ι] (hM : IsAlgebraicManifold d p M) (t : ℕ)
    {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) :
    ∃ y : meanZeroSpace d M t → M → ℝ → M,
      (∀ f x, y f x 0 = x) ∧ (∀ x, ∀ s ∈ Icc 0 T, Continuous fun f ↦ y f x s) ∧
        ∀ (f : meanZeroSpace d M t) (P : MvPolynomial (Fin n) ℝ), polyFun M P = f → ∀ x,
          LipschitzOnWith 1 (fun s ↦ (y f x s : Rn n)) (Icc 0 T) ∧
            ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ polyFun M P (y f x s))
              (‖tangentialGradient M P (y f x s)‖ ^ 2 /
                max ‖tangentialGradient M P (y f x s)‖ ε) (Icc 0 T) s := by
  classical
  obtain ⟨S, hS⟩ := exists_section d M t
  choose γ h0 hγM hγ hγL using fun (f : meanZeroSpace d M t) (x : M) ↦
    exists_curve hM hε hT (S f) x
  set y : meanZeroSpace d M t → M → ℝ → M := fun f x s ↦
    if hs : s ∈ Icc 0 T then ⟨γ f x s, hγM f x s hs⟩ else x
  have hy : ∀ f x, ∀ s ∈ Icc 0 T, (y f x s : Rn n) = γ f x s := fun f x s hs ↦ by
    simp only [y, dite_eq_left hs]
  refine ⟨y, fun f x ↦ ?_, fun x s hs ↦ ?_, fun f P hP x ↦ ⟨?_, fun s hs ↦ ?_⟩⟩
  · exact Subtype.ext ((hy f x 0 ⟨le_rfl, hT⟩).trans (h0 f x))
  · refine continuous_induced_rng.2 ?_
    have := continuous_curve hM hε S x (fun f ↦ γ f x) (fun f ↦ h0 f x) (fun f ↦ hγM f x)
      (fun f ↦ hγ f x) hs
    exact this.congr fun f ↦ (hy f x s hs).symm
  · intro a ha b hb
    dsimp only
    rw [hy f x a ha, hy f x b hb]
    exact hγL f x ha hb
  · have hPQ : tangentialGradient M P = tangentialGradient M (S f) :=
      tangentialGradient_congr hM.isCompact hM.isSmoothSubmanifold (hP.trans (hS f).2.symm)
    have h1 := hasDerivWithinAt_eval_curve P (S f) hPQ (y f x s) (hy f x s hs).symm
      (hγ f x s hs)
    exact h1.congr (fun a ha ↦ congrArg (evalAt P) (hy f x a ha))
      (congrArg (evalAt P) (hy f x s hs))

/-- There is no `P` with `∫ |∇_M P| = 1` of degree zero. -/
private lemma integral_norm_tangentialGradient_of_degree_zero {Q : MvPolynomial (Fin n) ℝ}
    (hQ : Q.totalDegree ≤ 0) : ∫ y, ‖tangentialGradient M Q y‖ ∂normVol d M = 0 := by
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hQ)]
  simp [tangentialGradient_C]

/-- The start of the curves: the mean of `Q` over the centres of the partition is small. -/
private lemma neg_le_sum_start (hM : IsAlgebraicManifold d p M) (hd : 0 < d)
    [IsProbabilityMeasure (normVol d M)] {K : ℝ} {N : ℕ} {R : Fin N → Set M}
    (hR : IsAreaRegularPartition d M R) {ρ r' : ℝ} (hρ : 0 < ρ) (hρr : 3 * ρ < r') {z : Fin N → M}
    (hRz : ∀ i, R i ⊆ geodesicBall (z i) ρ) (hz : ∀ i, z i ∈ R i)
    (Q : MvPolynomial (Fin n) ℝ) (hQ0 : ∫ y, polyFun M Q y ∂normVol d M = 0)
    (hQ1 : ∫ y, ‖tangentialGradient M Q y‖ ∂normVol d M = 1)
    (hMZ : ∀ R' : Fin N → Set M, IsAreaRegularPartition d M R' →
      (∀ i, ∃ y : M, R' i ⊆ geodesicBall y r') → ∀ x : Fin N → M, (∀ i, x i ∈ R' i) →
        (N : ℝ)⁻¹ * ∑ i, ‖tangentialGradient M Q (x i)‖ ≤
          K * ∫ y, ‖tangentialGradient M Q y‖ ∂normVol d M) :
    -(2 * ρ * K) ≤ (N : ℝ)⁻¹ * ∑ i, polyFun M Q (z i) := by
  have := nullSingletonClass_normVol hM.isCompact hM.isConnected.nonempty hM.isSmoothSubmanifold hd
  obtain ⟨x', hx', -, h⟩ := exists_sum_integral_sub_le hM.isCompact hM.isConnected
    hM.isSmoothSubmanifold Q hR hRz hz
  have hR' := hR.union_singleton x'
  have hsub : ∀ i, R i ∪ {x' i} ⊆ geodesicBall (z i) r' := fun i ↦ by
    refine union_subset (fun w hw ↦ ?_) (singleton_subset_iff.2 ?_)
    · exact (show geodesicDist M (z i) w < ρ from hRz i hw).trans (by linarith)
    · exact (hx' i).trans_lt hρr
  have h2 := hMZ _ hR' (fun i ↦ ⟨z i, hsub i⟩) x' (fun i ↦ .inr rfl)
  rw [hQ1, mul_one] at h2
  rw [hQ0, sub_zero] at h
  exact (abs_le.1 (h.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))).1

/-- The mean of `v² / max(v, ε)` is at least the mean of `v` minus `ε`. -/
private lemma sub_le_mean_sq_div {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) (v : Fin N → ℝ)
    (hv : ∀ i, 0 ≤ v i) :
    (N : ℝ)⁻¹ * ∑ i, v i - ε ≤ (N : ℝ)⁻¹ * ∑ i, v i ^ 2 / max (v i) ε := by
  have h1 : ∀ i, v i - ε ≤ v i ^ 2 / max (v i) ε := fun i ↦ by
    rw [le_div_iff₀ (lt_max_of_lt_right hε)]
    rcases le_total (v i) ε with h | h
    · rw [max_eq_right h]
      nlinarith [sq_nonneg (v i)]
    · rw [max_eq_left h]
      nlinarith [hv i]
  have h2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h1 i)
    (show (0 : ℝ) ≤ (N : ℝ)⁻¹ by positivity)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (by lia))] at h2
  exact h2

/-- The mean value inequality for a function on `[0, T]` with a lower bound of the derivative. -/
private lemma add_mul_le_of_hasDerivWithinAt {G G' : ℝ → ℝ} {T c : ℝ} (hT : 0 ≤ T)
    (hG : ∀ s ∈ Icc 0 T, HasDerivWithinAt G (G' s) (Icc 0 T) s) (hc : ∀ s ∈ Icc 0 T, c ≤ G' s) :
    G 0 + c * T ≤ G T := by
  have hint : ∀ s ∈ interior (Icc 0 T), HasDerivAt G (G' s) s := fun s hs ↦
    (hG s (interior_subset hs)).hasDerivAt (mem_interior_iff_mem_nhds.1 hs)
  have h := (convex_Icc (0 : ℝ) T).mul_sub_le_image_sub_of_le_deriv
    (fun s hs ↦ (hG s hs).continuousWithinAt)
    (fun s hs ↦ (hint s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hc s (interior_subset hs)).trans_eq (hint s hs).deriv.symm)
    0 (left_mem_Icc.2 hT) T (right_mem_Icc.2 hT) hT
  rw [sub_zero] at h
  linarith

/-- The kernel: `⟨P, ∑ K_{xᵢ}⟩ = ∑ P(xᵢ)`. -/
private lemma integral_mul_sum_kernel (hM : IsCompact M) [IsFiniteMeasure (normVol d M)] {t N : ℕ}
    {K : M → M → ℝ} (hK : IsKernel (meanZeroSpace d M t) (normVol d M) K)
    (f : meanZeroSpace d M t) (x : Fin N → M) :
    ∫ y, (f : M → ℝ) y * ∑ i, K (x i) y ∂normVol d M = ∑ i, (f : M → ℝ) (x i) := by
  have := isCompact_iff_compactSpace.1 hM
  have hcont : ∀ g ∈ meanZeroSpace d M t, Continuous g := fun g hg ↦ by
    obtain ⟨Q, -, rfl⟩ := hg.1
    exact (contDiff_eval Q).continuous.comp continuous_subtypeVal
  have hint : ∀ i, Integrable (fun y ↦ K (x i) y * (f : M → ℝ) y) (normVol d M) := fun i ↦
    ((hcont _ (hK.mem _)).mul (hcont _ f.property)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc ∫ y, (f : M → ℝ) y * ∑ i, K (x i) y ∂normVol d M
      = ∫ y, ∑ i, K (x i) y * (f : M → ℝ) y ∂normVol d M := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    _ = ∑ i, (f : M → ℝ) (x i) := by
        rw [integral_finsetSum _ fun i _ ↦ hint i]
        exact Finset.sum_congr rfl fun i _ ↦ hK.reproducing _ f.property _

/-- The sum of the values of `P` at the ends of the curves is positive. -/
private lemma sum_end_pos (hM : IsAlgebraicManifold d p M) (hd : 0 < d)
    [IsProbabilityMeasure (normVol d M)] {Km : ℝ} (hKm : 0 < Km) {t N : ℕ} (hN : 1 ≤ N)
    {R : Fin N → Set M} (hR : IsAreaRegularPartition d M R) {ρ r' : ℝ} (hρ : 0 < ρ)
    (hr' : (6 * Km ^ 2 + 4) * ρ = r') {z : Fin N → M}
    (hRz : ∀ i, R i ⊆ geodesicBall (z i) ρ) (hz : ∀ i, z i ∈ R i)
    (hMZ : ∀ R' : Fin N → Set M, IsAreaRegularPartition d M R' →
      (∀ i, ∃ y : M, R' i ⊆ geodesicBall y r') → ∀ x : Fin N → M, (∀ i, x i ∈ R' i) →
        ∀ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ t →
          1 / Km * ∫ y, ‖tangentialGradient M P y‖ ∂normVol d M ≤
              (N : ℝ)⁻¹ * ∑ i, ‖tangentialGradient M P (x i)‖ ∧
            (N : ℝ)⁻¹ * ∑ i, ‖tangentialGradient M P (x i)‖ ≤
              Km * ∫ y, ‖tangentialGradient M P y‖ ∂normVol d M)
    (Q : MvPolynomial (Fin n) ℝ) (hQt : Q.totalDegree ≤ t)
    (hQ0 : ∫ y, polyFun M Q y ∂normVol d M = 0)
    (hQ1 : ∫ y, ‖tangentialGradient M Q y‖ ∂normVol d M = 1)
    (γ : Fin N → ℝ → M) (h0 : ∀ i, γ i 0 = z i)
    (hL : ∀ i, LipschitzOnWith 1 (fun s ↦ (γ i s : Rn n)) (Icc 0 (6 * Km ^ 2 * ρ)))
    (hD : ∀ i, ∀ s ∈ Icc 0 (6 * Km ^ 2 * ρ), HasDerivWithinAt (fun s ↦ polyFun M Q (γ i s))
      (‖tangentialGradient M Q (γ i s)‖ ^ 2 /
        max ‖tangentialGradient M Q (γ i s)‖ (1 / (2 * Km))) (Icc 0 (6 * Km ^ 2 * ρ)) s) :
    0 < ∑ i, polyFun M Q (γ i (6 * Km ^ 2 * ρ)) := by
  set T := 6 * Km ^ 2 * ρ with hT
  have hKρ : 0 < Km ^ 2 * ρ := by positivity
  have hT0 : 0 ≤ T := by positivity
  have h3ρ : 3 * ρ < r' := by rw [← hr']; linarith
  have hstart := neg_le_sum_start hM hd (K := Km) hR hρ h3ρ hRz hz Q hQ0 hQ1
    fun R' h1 h2 x h3 ↦ (hMZ R' h1 h2 x h3 Q hQt).2
  have hspeed : ∀ s ∈ Icc 0 T, 1 / (2 * Km) ≤ (N : ℝ)⁻¹ * ∑ i,
      ‖tangentialGradient M Q (γ i s)‖ ^ 2 /
        max ‖tangentialGradient M Q (γ i s)‖ (1 / (2 * Km)) := fun s hs ↦ by
    have hdist : ∀ i, geodesicDist M (z i) (γ i s) ≤ s := fun i ↦
      geodesicDist_le_of_lipschitzOnWith (γ := fun s ↦ (γ i s : Rn n)) hs.1
        ((hL i).mono (Icc_subset_Icc_right hs.2)) (fun a _ ↦ (γ i a).property)
        (congrArg Subtype.val (h0 i)) rfl
    have hsub : ∀ i, R i ∪ {γ i s} ⊆ geodesicBall (z i) r' := fun i ↦ by
      refine union_subset (fun w hw ↦ ?_) (singleton_subset_iff.2 ?_)
      · exact (show geodesicDist M (z i) w < ρ from hRz i hw).trans (by linarith)
      · exact ((hdist i).trans hs.2).trans_lt (by rw [← hr']; linarith)
    have := nullSingletonClass_normVol hM.isCompact hM.isConnected.nonempty
      hM.isSmoothSubmanifold hd
    have h1 := (hMZ _ (hR.union_singleton fun i ↦ γ i s) (fun i ↦ ⟨z i, hsub i⟩)
      (fun i ↦ γ i s) (fun i ↦ .inr rfl) Q hQt).1
    rw [hQ1, mul_one] at h1
    refine le_trans ?_ (sub_le_mean_sq_div hN (by positivity) _ fun i ↦ norm_nonneg _)
    have e : 1 / (2 * Km) = 1 / Km - 1 / (2 * Km) := by
      field_simp
      ring
    linarith
  have h := add_mul_le_of_hasDerivWithinAt
    (G := fun s ↦ (N : ℝ)⁻¹ * ∑ i, polyFun M Q (γ i s)) hT0
    (fun s hs ↦ (HasDerivWithinAt.fun_sum fun i _ ↦ hD i s hs).const_mul _) hspeed
  simp only [h0] at h
  have e : 1 / (2 * Km) * T = 3 * Km * ρ := by
    rw [hT]
    field_simp
    ring
  have hpos : 0 < (N : ℝ)⁻¹ * ∑ i, polyFun M Q (γ i T) := by
    have : 0 < Km * ρ := by positivity
    linarith
  exact pos_of_mul_pos_right hpos (by positivity)

/-- **Lemma 3.3.** For `N ≥ A t^d` there is a continuous map `P ↦ (x₁(P), …, x_N(P))` from `𝒫_t⁰` to
`M^N` such that `⟨P, ∑ᵢ K_{xᵢ(P)}⟩ = ∑ᵢ P(xᵢ(P)) > 0` if `∫_M |∇_M P| = 1`. -/
theorem lemma3_3 [Finite ι] (hM : IsAlgebraicManifold d p M) (hd : 0 < d) :
    ∃ A : ℝ, 0 < A ∧ ∀ t N : ℕ, 1 ≤ N → A * (t : ℝ) ^ d ≤ N →
      ∃ x : meanZeroSpace d M t → Fin N → M, Continuous x ∧
        ∀ (K : M → M → ℝ), IsKernel (meanZeroSpace d M t) (normVol d M) K →
          ∀ (f : meanZeroSpace d M t) (P : MvPolynomial (Fin n) ℝ), polyFun M P = f →
            ∫ y, ‖tangentialGradient M P y‖ ∂normVol d M = 1 →
              ∫ y, polyFun M P y * ∑ i, K (x f i) y ∂normVol d M = ∑ i, polyFun M P (x f i) ∧
                0 < ∑ i, polyFun M P (x f i) := by
  have hne : M.Nonempty := hM.isConnected.nonempty
  have := isProbabilityMeasure_normVol hM.isCompact hne hM.isSmoothSubmanifold
  obtain ⟨Km, hKm, hMZ⟩ := corollary2_6 hM hd
  obtain ⟨c₁, c₂, N₀, hc₁, hc₂, hpart⟩ :=
    proposition2_3 hM.isCompact hM.isConnected hM.isSmoothSubmanifold hd
  obtain ⟨A₁, hA₁, hMZ'⟩ := hMZ ((6 * Km ^ 2 + 4) * c₂) (by positivity)
  refine ⟨max A₁ (max N₀ 1), lt_max_of_lt_left hA₁, fun t N hN hAt ↦ ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine ⟨fun _ _ ↦ ⟨_, hne.some_mem⟩, continuous_const, fun K _ f P hP h1 ↦ ?_⟩
    obtain ⟨Q, hQ, hQf⟩ := f.property.1
    rw [tangentialGradient_congr hM.isCompact hM.isSmoothSubmanifold (hP.trans hQf.symm),
      integral_norm_tangentialGradient_of_degree_zero
        ((MvPolynomial.mem_restrictTotalDegree _ _ _).1 hQ)] at h1
    exact absurd h1 zero_ne_one
  have htd : (1 : ℝ) ≤ (t : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast ht)
  have hA0 : (0 : ℝ) ≤ max A₁ (max N₀ 1) := le_max_of_le_left hA₁.le
  have hN₀ : N₀ ≤ N := by
    have : (N₀ : ℝ) ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans
      ((le_mul_of_one_le_right hA0 htd).trans hAt)
    exact_mod_cast this
  have hA₁N : A₁ * (t : ℝ) ^ d ≤ N :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hAt
  obtain ⟨R, hR, hz⟩ := hpart N hN₀
  choose z hzsub hzsup using hz
  set r : ℝ := (N : ℝ) ^ (-(1 / d : ℝ))
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have hzR : ∀ i, z i ∈ R i := fun i ↦ hzsub i <| by
    change geodesicDist M (z i) (z i) < c₁ * r
    rw [geodesicDist_self]
    positivity
  obtain ⟨y, hy0, hyc, hy⟩ := hM.exists_gradientFlow t (ε := 1 / (2 * Km))
    (T := 6 * Km ^ 2 * (c₂ * r)) (by positivity) (by positivity)
  refine ⟨fun f i ↦ y f (z i) (6 * Km ^ 2 * (c₂ * r)),
    continuous_pi fun i ↦ hyc _ _ (right_mem_Icc.2 (by positivity)), fun K hK f P hP h1 ↦ ?_⟩
  obtain ⟨Q, hQ, hQf⟩ := f.property.1
  have hQP : polyFun M Q = polyFun M P := hQf.trans hP.symm
  have hgr := tangentialGradient_congr hM.isCompact hM.isSmoothSubmanifold hQP
  refine ⟨by rw [hP]; exact integral_mul_sum_kernel hM.isCompact hK f _, ?_⟩
  rw [← hQP]
  rw [← hgr] at h1
  refine sum_end_pos hM hd hKm hN hR (mul_pos hc₂ hr0) (mul_assoc _ _ _).symm hzsup hzR
    (hMZ' t N hA₁N) Q ((MvPolynomial.mem_restrictTotalDegree _ _ _).1 hQ)
    (by rw [hQf]; exact f.property.2.2) h1 (fun i ↦ y f (z i)) (fun i ↦ hy0 _ _)
    (fun i ↦ (hy f Q hQf (z i)).1) (fun i ↦ (hy f Q hQf (z i)).2)

end AlgebraicDesigns
