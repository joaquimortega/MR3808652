/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.Designs.Basic
public import AlgebraicDesigns.Flow.Moving
public import AlgebraicDesigns.Flow.Brouwer

/-!
# The main theorem

Theorem 2.2 of the paper: existence of `t`-designs with `N` points for all `N ≥ C t^d`. See
`blueprint/M08_Designs.md`.
-/

open MeasureTheory Metric Set Filter Topology RealSampling
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

variable {n d : ℕ} {ι : Type*} {p : ι → MvPolynomial (Fin n) ℝ} {M : Set (Rn n)}

/-- A manifold of dimension `0` which is connected is a point. -/
private theorem subsingleton_of_dim_zero (hc : IsConnected M) (hs : IsSmoothSubmanifold 0 M) :
    Subsingleton M := by
  have : PreconnectedSpace M := isPreconnected_iff_preconnectedSpace.1 hc.isPreconnected
  have : DiscreteTopology M := by
    refine discreteTopology_iff_isOpen_singleton.2 fun x ↦ ?_
    obtain ⟨U, V, g, -, hU, hxU, -, -, -, himg, -, -⟩ := hs x x.property
    have hsub : (M ∩ U).Subsingleton := himg ▸ (V.subsingleton_of_subsingleton.image g)
    have : ({x} : Set M) = Subtype.val ⁻¹' U := by
      refine Subset.antisymm (singleton_subset_iff.2 hxU) fun y hy ↦ ?_
      exact Subtype.ext (hsub ⟨y.property, hy⟩ ⟨x.property, hxU⟩)
    rw [this]
    exact hU.preimage continuous_subtypeVal
  refine ⟨fun x y ↦ ?_⟩
  have h := IsClopen.eq_univ ⟨isClosed_discrete {y}, isOpen_discrete {y}⟩ (singleton_nonempty y)
  exact h.ge (mem_univ x)

/-- Theorem 2.2 for a point. -/
private theorem exists_isDesign_of_dim_zero (hM : IsCompact M) (hc : IsConnected M)
    (hs : IsSmoothSubmanifold 0 M) (t : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ x : Fin N → M, IsDesign 0 M t x := by
  have := subsingleton_of_dim_zero hc hs
  have := isProbabilityMeasure_normVol hM hc.nonempty hs
  let x0 : M := ⟨_, hc.nonempty.some_mem⟩
  refine ⟨fun _ ↦ x0, fun P _ ↦ ?_⟩
  have h : polyFun M P = fun _ ↦ polyFun M P x0 :=
    funext fun y ↦ congrArg _ (Subsingleton.elim y x0)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by lia)
  rw [h]
  simp [hN0]

/-- The sublevel set `{v : ∫ ‖∑ vⱼ Gⱼ‖ < 1}` of a norm given by an integral is a bounded open
neighbourhood of `0`, and the norm is `1` on its boundary. -/
private theorem sublevel_integral_norm {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} [IsFiniteMeasure μ] {m : ℕ} {G : Fin m → X → E}
    (hG : ∀ j, Continuous (G j)) (h0 : ∀ v : Rn m, ∫ y, ‖∑ j, v j • G j y‖ ∂μ = 0 → v = 0) :
    ∃ Ω : Set (Rn m), IsOpen Ω ∧ Bornology.IsBounded Ω ∧ 0 ∈ Ω ∧
      ∀ v ∈ frontier Ω, ∫ y, ‖∑ j, v j • G j y‖ ∂μ = 1 := by
  set ν : Rn m → ℝ := fun v ↦ ∫ y, ‖∑ j, v j • G j y‖ ∂μ with hν
  have hcont : Continuous ν := by
    have h : Continuous (Function.uncurry fun (v : Rn m) (y : X) ↦ ‖∑ j, v j • G j y‖) := by
      refine (continuous_finsetSum _ fun j _ ↦ ?_).norm
      exact ((PiLp.continuous_apply 2 _ j).comp continuous_fst).smul ((hG j).comp continuous_snd)
    simpa only [setIntegral_univ] using
      continuous_parametric_integral_of_continuous (μ := μ) h isCompact_univ
  have hsmul : ∀ (a : ℝ) (v : Rn m), ν (a • v) = |a| * ν v := fun a v ↦ by
    simp only [hν, PiLp.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, norm_smul,
      Real.norm_eq_abs, integral_const_mul]
  have hzero : ν 0 = 0 := by simpa using hsmul 0 0
  refine ⟨{v | ν v < 1}, isOpen_lt hcont continuous_const, ?_, by simp [hzero],
    fun v hv ↦ frontier_lt_subset_eq hcont continuous_const hv⟩
  have hunit : ∀ v : Rn m, v ≠ 0 → ‖v‖⁻¹ • v ∈ sphere (0 : Rn m) 1 := fun v hv ↦
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hv)
  rcases (sphere (0 : Rn m) 1).eq_empty_or_nonempty with he | hne
  · refine (Bornology.isBounded_singleton (x := (0 : Rn m))).subset fun v _ ↦ ?_
    by_contra hv
    exact (he ▸ hunit v hv : _ ∈ (∅ : Set (Rn m)))
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Rn m) 1).exists_isMinOn hne hcont.continuousOn
  have hpos : 0 < ν u := by
    refine (integral_nonneg fun y ↦ norm_nonneg _).lt_of_ne fun h ↦ ?_
    rw [h0 u h.symm] at hu
    simp at hu
  refine (isBounded_iff_forall_norm_le.2 ⟨(ν u)⁻¹, fun v hv ↦ ?_⟩)
  rcases eq_or_ne v 0 with rfl | hv0
  · simpa using hpos.le
  have h1 : ν u ≤ ‖v‖⁻¹ * ν v := by
    have := hmin (hunit v hv0)
    rwa [mem_ofPred_eq, hsmul, abs_inv, abs_norm] at this
  rw [le_inv_mul_iff₀ (norm_pos_iff.2 hv0)] at h1
  rw [← one_div, le_div_iff₀ hpos]
  exact h1.trans (le_of_lt hv)

/-- The tangential gradients of the polynomials are continuous on `M` and linear in the
polynomial. -/
private theorem tangentialGradient_linear [Finite ι] (hM : IsAlgebraicManifold d p M) :
    (∀ P, Continuous fun x : M ↦ tangentialGradient M P x) ∧
      ∀ {m : ℕ} (c : Fin m → ℝ) (P : Fin m → MvPolynomial (Fin n) ℝ) (x : M),
        tangentialGradient M (∑ j, c j • P j) x = ∑ j, c j • tangentialGradient M (P j) x := by
  obtain ⟨k, W, V, hW, -, hV⟩ := hM.exists_polynomial_gradient
  have heq : ∀ P (x : M) j,
      tangentialGradient M P x j = evalAt (V P j) x / evalAt W x := fun P x j ↦ by
    rw [hV, mul_div_cancel_left₀ _ (hW x x.property).ne']
  have hcont : ∀ Q : MvPolynomial (Fin n) ℝ, Continuous fun x : M ↦ evalAt Q x := fun Q ↦
    continuous_polyFun (M := M) Q
  refine ⟨fun P ↦ ?_, fun c P x ↦ ?_⟩
  · have h : Continuous fun x : M ↦
        WithLp.toLp 2 (fun j ↦ evalAt (V P j) x / evalAt W x) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
        (hcont _).div (hcont _) fun x ↦ (hW x x.property).ne')
    refine h.congr fun x ↦ ?_
    ext j
    exact (heq P x j).symm
  · ext j
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      heq, map_sum, map_smul, MvPolynomial.smul_eval, Finset.sum_div, mul_div_assoc]

/-- A function of `𝒫_t⁰` whose tangential gradient has `L¹` norm zero vanishes. -/
private theorem eq_zero_of_integral_norm_gradient [Finite ι] (hM : IsAlgebraicManifold d p M)
    {P : MvPolynomial (Fin n) ℝ} (h0 : ∫ y, polyFun M P y ∂normVol d M = 0)
    (hg : ∫ y, ‖tangentialGradient M P y‖ ∂normVol d M = 0) : polyFun M P = 0 := by
  have hne := hM.isConnected.nonempty
  have := isProbabilityMeasure_normVol hM.isCompact hne hM.isSmoothSubmanifold
  have := isOpenPosMeasure_normVol hM.isCompact hne hM.isSmoothSubmanifold
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM.isCompact
  have hc := ((tangentialGradient_linear hM).1 P).norm
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 hg
  have hz := (hc.ae_eq_iff_eq (normVol d M) continuous_const).1 hae
  have hconst : ∀ x y : M, polyFun M P x = polyFun M P y := fun x y ↦ by
    have h := abs_polyFun_sub_le hM.isCompact hM.isConnected hM.isSmoothSubmanifold P
      (x := x) (y := y) (r := geodesicDist M x y + 1) (B := 0) (lt_add_one (geodesicDist M x y))
      fun z _ ↦ (congrFun hz z).le
    rw [zero_mul] at h
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h)
  funext x
  have h : polyFun M P = fun _ ↦ polyFun M P x := funext fun y ↦ hconst y x
  rw [h] at h0
  simpa using h0

/-- The zero of the field `v ↦ (∑ᵢ eⱼ(xᵢ(f_v)))ⱼ` given by Theorem 2.7: there are points where
all the functions of an orthonormal basis of `𝒫_t⁰` have sum zero. -/
private theorem exists_sum_basis_eq_zero [Finite ι] (hM : IsAlgebraicManifold d p M) {t N m : ℕ}
    {e : Fin m → M → ℝ} (he : IsONB (meanZeroSpace d M t) (normVol d M) e)
    {x : meanZeroSpace d M t → Fin N → M} (hx : Continuous x)
    (hpos : ∀ (f : meanZeroSpace d M t) (P : MvPolynomial (Fin n) ℝ), polyFun M P = f →
      ∫ y, ‖tangentialGradient M P y‖ ∂normVol d M = 1 → 0 < ∑ i, polyFun M P (x f i)) :
    ∃ z : Fin N → M, ∀ j, ∑ i, e j (z i) = 0 := by
  have hne := hM.isConnected.nonempty
  have := isProbabilityMeasure_normVol hM.isCompact hne hM.isSmoothSubmanifold
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM.isCompact
  choose P _ hPe using fun j ↦ mem_polySpace_iff.1 (he.mem j).1
  let f : Rn m → meanZeroSpace d M t := fun v ↦
    ⟨∑ j, v j • e j, Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (he.mem j)⟩
  have hPf : ∀ v : Rn m, polyFun M (∑ j, v j • P j) = (f v : M → ℝ) := fun v ↦ by
    simp only [map_sum, map_smul, hPe, f]
  have hf : Continuous f := by
    refine Continuous.subtype_mk (continuous_pi fun y ↦ ?_) _
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact continuous_finsetSum _ fun j _ ↦ (PiLp.continuous_apply 2 _ j).mul continuous_const
  obtain ⟨hgc, hglin⟩ := tangentialGradient_linear hM
  have h0 : ∀ v : Rn m,
      ∫ y, ‖∑ j, v j • tangentialGradient M (P j) y‖ ∂normVol d M = 0 → v = 0 := by
    intro v hv
    simp only [← hglin] at hv
    have h1 := eq_zero_of_integral_norm_gradient hM (by rw [hPf]; exact (f v).property.2.2) hv
    rw [hPf] at h1
    have hV : ∀ k, v k = ∫ y, (f v : M → ℝ) y * e k y ∂normVol d M := fun k ↦ by
      have hint : ∀ j, Integrable (fun y ↦ e j y * e k y) (normVol d M) := fun j ↦ by
        refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
        exact (continuous_of_mem_polySpace (he.mem j).1).mul
          (continuous_of_mem_polySpace (he.mem k).1)
      simp only [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
      rw [integral_finsetSum _ fun j _ ↦ (hint j).const_mul _]
      simp [integral_const_mul, he.integral_mul]
    ext k
    simp [hV k, h1]
  obtain ⟨Ω, hΩo, hΩb, hΩ0, hΩ⟩ := sublevel_integral_norm (fun j ↦ hgc (P j)) h0
  let F : Rn m → Rn m := fun v ↦ WithLp.toLp 2 fun j ↦ ∑ i, e j (x (f v) i)
  have hF : Continuous F :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ continuous_finsetSum _ fun i _ ↦
      (continuous_of_mem_polySpace (he.mem j).1).comp ((continuous_apply i).comp (hx.comp hf)))
  have hinner : ∀ v, inner ℝ v (F v) = ∑ i, (f v : M → ℝ) (x (f v) i) := fun v ↦ by
    simp only [PiLp.inner_apply, F, RCLike.inner_apply, conj_trivial, f, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  obtain ⟨v, -, hv⟩ := theorem2_7 hF hΩo hΩb hΩ0 fun v hv ↦ by
    have h1 := hpos (f v) _ (hPf v) (by simp only [hglin]; exact hΩ v hv)
    rw [hPf] at h1
    rwa [hinner]
  exact ⟨x (f v), fun j ↦ by simpa [F] using congrArg (fun w : Rn m ↦ w j) hv⟩

/-- **Theorem 2.2.** Let `M` be a smooth, connected and compact algebraic manifold of dimension `d`.
There is a constant `C`, that depends only on `M`, such that for each `N ≥ C t^d` there are
`t`-designs in `M` with `N` points. (The condition `N ≥ 1` matters only for `t = 0`.) -/
theorem theorem2_2 [Finite ι] (hM : IsAlgebraicManifold d p M) :
    ∃ C : ℝ, 0 < C ∧ ∀ t N : ℕ, 1 ≤ N → C * (t : ℝ) ^ d ≤ N →
      ∃ x : Fin N → M, IsDesign d M t x := by
  have hne := hM.isConnected.nonempty
  rcases d.eq_zero_or_pos with rfl | hd
  · exact ⟨1, one_pos, fun t N hN _ ↦ exists_isDesign_of_dim_zero hM.isCompact hM.isConnected
      hM.isSmoothSubmanifold t hN⟩
  obtain ⟨A, hA, h⟩ := lemma3_3 hM hd
  refine ⟨A, hA, fun t N hN hAt ↦ ?_⟩
  have hs := hM.isSmoothSubmanifold
  obtain ⟨x, hx, hxK⟩ := h t N hN hAt
  obtain ⟨K, hK, -⟩ := existsUnique_isKernel_meanZeroSpace hM.isCompact hne hs t
  have hV : IsL2Space (meanZeroSpace d M t) (normVol d M) :=
    isL2Space_meanZeroSpace hM.isCompact hne hs t
  obtain ⟨e, he⟩ := hV.exists_isONB
  obtain ⟨z, hz⟩ := exists_sum_basis_eq_zero hM he hx fun f P hP h1 ↦ (hxK K hK f P hP h1).2
  refine ⟨z, isDesign_of_sum_eq_zero hM.isCompact hne hs hN z fun f hf ↦ ?_⟩
  rw [Finset.sum_congr rfl fun i _ ↦ he.span f hf (z i), Finset.sum_comm]
  simp [← Finset.mul_sum, hz]

/-- **Theorem 2.2** in terms of the dimension of `𝒫_t(M)`: there are `t`-designs with `N` points
for all `N ≥ C dim 𝒫_t(M)`. -/
theorem exists_isDesign_of_dimPoly_le [Finite ι] (hM : IsAlgebraicManifold d p M) :
    ∃ C : ℝ, 0 < C ∧ ∀ t N : ℕ, C * dimPoly M t ≤ N → ∃ x : Fin N → M, IsDesign d M t x := by
  obtain ⟨C, hC, h⟩ := theorem2_2 hM
  refine ⟨max 1 (d.factorial * C), lt_max_of_lt_left one_pos, fun t N hN ↦ ?_⟩
  have hch := choose_le_dimPoly hM.isSmoothSubmanifold hM.isConnected.nonempty t
  have h1 : (1 : ℝ) ≤ dimPoly M t := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left d t)).trans_le hch
  have h2 : (t : ℝ) ^ d / d.factorial ≤ dimPoly M t := by
    calc (t : ℝ) ^ d / d.factorial ≤ ((t : ℝ) + 1) ^ d / d.factorial := by
          gcongr
          linarith
      _ ≤ ((t + d).choose d : ℝ) := add_one_pow_div_factorial_le_choose d t
      _ ≤ dimPoly M t := by exact_mod_cast hch
  refine h t N ?_ ?_
  · have : (1 : ℝ) ≤ N := (one_le_mul_of_one_le_of_one_le (le_max_left _ _) h1).trans hN
    exact_mod_cast this
  · calc C * (t : ℝ) ^ d = (d.factorial * C) * ((t : ℝ) ^ d / d.factorial) := by
          field_simp
      _ ≤ max 1 (d.factorial * C) * dimPoly M t :=
          mul_le_mul (le_max_right _ _) h2 (by positivity) (le_max_of_le_left zero_le_one)
      _ ≤ N := hN

/-- **Theorem 2.2** with the hypotheses as in the paper: `M` is the set of all the common zeros of
`p₁, …, p_r`. -/
theorem theorem2_2_zeroSet {r : ℕ} (p : Fin r → MvPolynomial (Fin n) ℝ)
    (hcompact : IsCompact (zeroSet p)) (hconn : IsConnected (zeroSet p))
    (hsmooth : IsSmoothSubmanifold d (zeroSet p))
    (hnormal : ∀ x ∈ zeroSet p,
      Module.finrank ℝ (Submodule.span ℝ (range fun i ↦ gradient (evalAt (p i)) x)) + d = n) :
    ∃ C : ℝ, 0 < C ∧ ∀ t N : ℕ, 1 ≤ N → C * (t : ℝ) ^ d ≤ N →
      ∃ x : Fin N → zeroSet p, IsDesign d (zeroSet p) t x :=
  theorem2_2 ⟨hcompact, hconn, hsmooth, subset_rfl, hnormal⟩

end AlgebraicDesigns
