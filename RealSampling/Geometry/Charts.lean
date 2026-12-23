/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Geometry.Analyticity
public import RealSampling.Geometry.Relation
public import RealSampling.Equilibrium
public import TauCeti.Analysis.Analytic.Complexification.Basic

/-!
# Charts of a compact submanifold

A compact submanifold is, near each of its points and in a cube of fixed size, the graph of a
function over an `n`-dimensional plane; if it is algebraic the parametrization is holomorphic in a
polydisc of fixed size. The charts are obtained from the inverse function theorem for the
projection on the tangent plane; analyticity comes from the polynomial relations satisfied by the
coordinates. They are the local coordinates used by M. Berman and J. Ortega-Cerdà (MR3805019). See
`blueprint/M07_Geometry.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

/-- The closed cube of `ℝⁿ` with centre `0` and side `2r`. -/
def cube (n : ℕ) (r : ℝ) : Set (Rn n) := {u | ∀ i, |u i| ≤ r}

/-- The closed polydisc of `ℂⁿ` with centre `0` and radius `r`. -/
def polydisc (n : ℕ) (r : ℝ) : Set (Cn n) := {z | ∀ i, ‖z i‖ ≤ r}

/-- The value of a real polynomial at a point of `ℂᵐ`. -/
def cEval (p : MvPolynomial (Fin m) ℝ) (z : Cn m) : ℂ := MvPolynomial.aeval (fun i ↦ z i) p

/-- `g` parametrizes `M` near `a` by the cube of side `2ρ`, as a graph over an `n`-dimensional
plane: `P` is the projection. -/
structure IsGraphChart (M : Set (Rn m)) (a : Rn m) (ρ : ℝ) (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m) :
    Prop where
  map_zero : g 0 = a
  norm_le : ‖P‖ ≤ 1
  proj : ∀ u ∈ cube n ρ, P (g u - a) = u
  contDiffOn : ∃ V : Set (Rn n), IsOpen V ∧ cube n ρ ⊆ V ∧ ContDiffOn ℝ ∞ g V
  dist_le : ∀ u ∈ cube n ρ, ∀ v ∈ cube n ρ, dist (g u) (g v) ≤ 2 * dist u v
  mem : ∀ u ∈ cube n ρ, g u ∈ M
  exists_eq : ∀ y ∈ M, dist y a ≤ ρ → ∃ u ∈ cube n ρ, g u = y

/-- `G` is the holomorphic extension of the chart `g` to the polydisc of radius `ρ`. -/
structure IsComplexChart (M : Set (Rn m)) (a : Rn m) (ρ : ℝ) (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m)
    (G : Cn n → Cn m) : Prop extends IsGraphChart M a ρ P g where
  analyticOnNhd : AnalyticOnNhd ℂ G (polydisc n ρ)
  real : ∀ u ∈ cube n ρ, G (toCn u) = toCn (g u)
  dist_le_complex : ∀ z ∈ polydisc n ρ, ∀ w ∈ polydisc n ρ, dist (G z) (G w) ≤ 2 * dist z w

/-- The real part of a vector of `ℂᵐ`. -/
def rePart (z : Cn m) : Rn m := WithLp.toLp 2 fun i ↦ (z i).re

/-- The imaginary part of a vector of `ℂᵐ`. -/
def imPart (z : Cn m) : Rn m := WithLp.toLp 2 fun i ↦ (z i).im

/-- The norm of a vector all whose coordinates are at most `r` is at most `(k + 1) r`. -/
theorem norm_le_succ_mul {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} {u : EuclideanSpace 𝕜 (Fin k)} {r : ℝ}
    (hr : 0 ≤ r) (hu : ∀ i, ‖u i‖ ≤ r) : ‖u‖ ≤ (k + 1) * r := by
  have h1 : ‖u‖ ^ 2 ≤ ((k + 1) * r) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i, ‖u i‖ ^ 2 ≤ ∑ _i : Fin k, r ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hu i) 2
      _ = k * r ^ 2 := by simp
      _ ≤ ((k + 1) * r) ^ 2 := by
          rw [mul_pow]
          gcongr
          nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h1

/-- The inclusion of `ℝⁿ` in `ℂⁿ` preserves the norm. -/
theorem norm_toCn (x : Rn n) : ‖toCn x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [show toCn x i = (x i : ℂ) from rfl,
    Complex.norm_real])

/-- The parameter of a point of `M` close to the centre of a chart is its projection, and it lies
in the cube. -/
theorem IsGraphChart.proj_mem_cube {a : Rn m} {ρ : ℝ} {P : Rn m →L[ℝ] Rn n} {g : Rn n → Rn m}
    (h : IsGraphChart M a ρ P g) {y : Rn m} (hy : y ∈ M) {r : ℝ} (hr : r ≤ ρ)
    (hya : dist y a ≤ r) : P (y - a) ∈ cube n r ∧ g (P (y - a)) = y := by
  obtain ⟨u, hu, rfl⟩ := h.exists_eq y hy (hya.trans hr)
  rw [h.proj u hu]
  refine ⟨fun i ↦ ?_, rfl⟩
  have h1 : ‖u‖ ≤ r := by
    calc ‖u‖ = ‖P (g u - a)‖ := by rw [h.proj u hu]
      _ ≤ 1 * ‖g u - a‖ := P.le_of_opNorm_le h.norm_le _
      _ ≤ r := by rwa [one_mul, ← dist_eq_norm]
  exact (PiLp.norm_apply_le u i).trans h1

private theorem IsGraphChart.mono {a : Rn m} {ρ ρ' : ℝ} {P : Rn m →L[ℝ] Rn n} {g : Rn n → Rn m}
    (h : IsGraphChart M a ρ P g) (hρ : ρ' ≤ ρ) : IsGraphChart M a ρ' P g := by
  have hc : cube n ρ' ⊆ cube n ρ := fun u hu i ↦ (hu i).trans hρ
  obtain ⟨V, hVo, hVc, hV⟩ := h.contDiffOn
  refine ⟨h.map_zero, h.norm_le, fun u hu ↦ h.proj u (hc hu), ⟨V, hVo, hc.trans hVc, hV⟩,
    fun u hu v hv ↦ h.dist_le u (hc hu) v (hc hv), fun u hu ↦ h.mem u (hc hu), fun y hy hya ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h.proj_mem_cube hy hρ hya
  exact ⟨_, h1, h2⟩

private theorem IsComplexChart.mono {a : Rn m} {ρ ρ' : ℝ} {P : Rn m →L[ℝ] Rn n}
    {g : Rn n → Rn m} {G : Cn n → Cn m} (h : IsComplexChart M a ρ P g G) (hρ : ρ' ≤ ρ) :
    IsComplexChart M a ρ' P g G := by
  have hc : cube n ρ' ⊆ cube n ρ := fun u hu i ↦ (hu i).trans hρ
  have hd : polydisc n ρ' ⊆ polydisc n ρ := fun u hu i ↦ (hu i).trans hρ
  exact ⟨h.toIsGraphChart.mono hρ, h.analyticOnNhd.mono hd, fun u hu ↦ h.real u (hc hu),
    fun z hz w hw ↦ h.dist_le_complex z (hd hz) w (hd hw)⟩

/-- A chart centred at `a` defined on a Euclidean ball of radius `σ`. -/
private structure IsGerm (M : Set (Rn m)) (a : Rn m) (σ : ℝ) (P : Rn m →L[ℝ] Rn n)
    (g : Rn n → Rn m) : Prop where
  map_zero : g 0 = a
  norm_le : ‖P‖ ≤ 1
  contDiffOn : ∃ V : Set (Rn n), IsOpen V ∧ closedBall 0 σ ⊆ V ∧ ContDiffOn ℝ ∞ g V
  proj : ∀ u ∈ closedBall (0 : Rn n) σ, P (g u - a) = u
  dist_le : ∀ u ∈ closedBall (0 : Rn n) σ, ∀ v ∈ closedBall (0 : Rn n) σ,
    dist (g u) (g v) ≤ 2 * dist u v
  mem : ∀ u ∈ closedBall (0 : Rn n) σ, g u ∈ M
  eq_of : ∀ y ∈ M, dist y a ≤ σ → g (P (y - a)) = y
  norm_fderiv_zero : ∀ w, ‖fderiv ℝ g 0 w‖ = ‖w‖

/-- For an injective linear map `A : ℝⁿ → ℝᵐ` there is a contraction `ℝᵐ → ℝⁿ` that is
isometric on the range of `A`: the orthogonal projection on the range. -/
private theorem exists_contraction_norm_comp_eq {A : Rn n →L[ℝ] Rn m} (hA : Function.Injective A) :
    ∃ P : Rn m →L[ℝ] Rn n, ‖P‖ ≤ 1 ∧ ∀ v, ‖P (A v)‖ = ‖A v‖ := by
  set T : Submodule ℝ (Rn m) := LinearMap.range (A : Rn n →ₗ[ℝ] Rn m) with hT
  have hrank : Module.finrank ℝ T = n := by
    rw [hT, LinearMap.finrank_range_of_inj (f := (A : Rn n →ₗ[ℝ] Rn m)) hA]
    exact finrank_euclideanSpace_fin
  let e : Rn n ≃ₗᵢ[ℝ] T := ((stdOrthonormalBasis ℝ T).reindex (finCongr hrank)).repr.symm
  let P : Rn m →L[ℝ] Rn n :=
    (e.symm.toContinuousLinearEquiv : T →L[ℝ] Rn n).comp T.orthogonalProjectionOnto
  have hPn : ∀ x, ‖P x‖ ≤ ‖x‖ := fun x ↦ by
    change ‖e.symm (T.orthogonalProjectionOnto x)‖ ≤ ‖x‖
    rw [e.symm.norm_map]
    exact T.norm_orthogonalProjectionOnto_apply_le x
  have hP1 : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one fun x ↦ by
    rw [one_mul]
    exact hPn x
  have hPA : ∀ v, ‖P (A v)‖ = ‖A v‖ := fun v ↦ by
    change ‖e.symm (T.orthogonalProjectionOnto (A v))‖ = ‖A v‖
    have hv : A v ∈ T := ⟨v, rfl⟩
    rw [e.symm.norm_map, T.orthogonalProjectionOnto_mem_subspace_eq_self ⟨A v, hv⟩]
    rfl
  exact ⟨P, hP1, hPA⟩

/-- The reparametrization of a smooth immersion `γ` by the projection `P` on its tangent plane at
`u₀`: the local inverse of `P ∘ (γ - a)` gives a smooth function `g` on an open set around `0`. -/
private theorem exists_graph_reparametrization {V : Set (Rn n)} {γ : Rn n → Rn m} (hVo : IsOpen V)
    (hγ : ContDiffOn ℝ ∞ γ V) {u₀ : Rn n} (hu₀ : u₀ ∈ V) {a : Rn m} (hγu₀ : γ u₀ = a)
    (hinj : Function.Injective (fderiv ℝ γ u₀)) {P : Rn m →L[ℝ] Rn n}
    (hPA : ∀ v, ‖P (fderiv ℝ γ u₀ v)‖ = ‖fderiv ℝ γ u₀ v‖) :
    ∃ Φ : OpenPartialHomeomorph (Rn n) (Rn n), u₀ ∈ Φ.source ∧ (∀ u, Φ u = P (γ u - a)) ∧
      ∃ W : Set (Rn n), IsOpen W ∧ 0 ∈ W ∧ ContDiffOn ℝ ∞ (γ ∘ Φ.symm) W ∧
        (∀ w ∈ W, Φ.symm w ∈ V) ∧ (∀ w ∈ W, P (γ (Φ.symm w) - a) = w) ∧ Φ.symm 0 = u₀ ∧
        ∀ w, ‖fderiv ℝ (γ ∘ Φ.symm) 0 w‖ = ‖w‖ := by
  set A : Rn n →L[ℝ] Rn m := fderiv ℝ γ u₀
  set f : Rn n → Rn n := fun u ↦ P (γ u - a) with hf
  have hfV : ContDiffOn ℝ ∞ f V := P.contDiff.comp_contDiffOn (hγ.sub contDiffOn_const)
  have hγd : ∀ u ∈ V, HasFDerivAt γ (fderiv ℝ γ u) u := fun u hu ↦
    ((hγ.contDiffAt (hVo.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have hfd : ∀ u ∈ V, HasFDerivAt f (P.comp (fderiv ℝ γ u)) u := fun u hu ↦
    P.hasFDerivAt.comp u ((hγd u hu).sub_const a)
  set B : Rn n →L[ℝ] Rn n := P.comp A
  have hBinj : Function.Injective B := by
    refine (injective_iff_map_eq_zero B).2 fun v hv ↦ ?_
    have h1 : A v = 0 := by
      rw [← norm_eq_zero, ← hPA]
      exact norm_eq_zero.2 hv
    exact (injective_iff_map_eq_zero A).1 hinj v h1
  let B' : Rn n ≃L[ℝ] Rn n :=
    (LinearEquiv.ofInjectiveEndo (B : Rn n →ₗ[ℝ] Rn n) hBinj).toContinuousLinearEquiv
  have hB' : (B' : Rn n →L[ℝ] Rn n) = B := by ext v; rfl
  have hfu₀ : ContDiffAt ℝ ∞ f u₀ := hfV.contDiffAt (hVo.mem_nhds hu₀)
  have hfd₀ : HasFDerivAt f (B' : Rn n →L[ℝ] Rn n) u₀ := hB' ▸ hfd u₀ hu₀
  set Φ := hfu₀.toOpenPartialHomeomorph f hfd₀ (by simp)
  have hΦf : (Φ : Rn n → Rn n) = f := hfu₀.toOpenPartialHomeomorph_coe hfd₀ (by simp)
  have hΦs : u₀ ∈ Φ.source := hfu₀.mem_toOpenPartialHomeomorph_source hfd₀ (by simp)
  have hf0 : f u₀ = 0 := by simp [hf, hγu₀]
  have h0t : (0 : Rn n) ∈ Φ.target := by
    rw [← hf0, ← hΦf]; exact Φ.map_source hΦs
  have hΦ0 : Φ.symm 0 = u₀ := by
    rw [← hf0, ← hΦf]; exact Φ.left_inv hΦs
  -- the open set of parameters where the inverse is good
  set S : Set (Rn n) := V ∩ {u | P.comp (fderiv ℝ γ u) ∈
    range ((↑) : (Rn n ≃L[ℝ] Rn n) → (Rn n →L[ℝ] Rn n))}
  have hSo : IsOpen S := by
    have hc : ContinuousOn (fun u ↦ P.comp (fderiv ℝ γ u)) V :=
      continuousOn_const.clm_comp (hγ.continuousOn_fderiv_of_isOpen hVo (by simp))
    exact hc.isOpen_inter_preimage hVo ContinuousLinearEquiv.isOpen
  have hu₀S : u₀ ∈ S := ⟨hu₀, B', hB'⟩
  set W₀ : Set (Rn n) := Φ.target ∩ Φ.symm ⁻¹' S
  have hW₀o : IsOpen W₀ := Φ.isOpen_inter_preimage_symm hSo
  have h0W : (0 : Rn n) ∈ W₀ := ⟨h0t, by rw [mem_preimage, hΦ0]; exact hu₀S⟩
  set g : Rn n → Rn m := γ ∘ Φ.symm
  have hgW : ContDiffOn ℝ ∞ g W₀ := by
    intro w hw
    have hwV : Φ.symm w ∈ V := hw.2.1
    obtain ⟨L, hL⟩ := hw.2.2
    have hsym : ContDiffAt ℝ ∞ Φ.symm w := by
      refine Φ.contDiffAt_symm (f₀' := L) hw.1 ?_ ?_
      · rw [hΦf, hL]
        exact hfd _ hwV
      · rw [hΦf]; exact hfV.contDiffAt (hVo.mem_nhds hwV)
    exact ((hγ.contDiffAt (hVo.mem_nhds hwV)).comp w hsym).contDiffWithinAt
  have hfg : ∀ w ∈ W₀, P (g w - a) = w := fun w hw ↦ by
    have := Φ.right_inv hw.1
    rwa [hΦf] at this
  have hgd : HasFDerivAt g (fderiv ℝ g 0) 0 :=
    ((hgW.contDiffAt (hW₀o.mem_nhds h0W)).differentiableAt (by simp)).hasFDerivAt
  have hΦsd : HasFDerivAt Φ.symm (fderiv ℝ Φ.symm 0) 0 := by
    have hd : DifferentiableAt ℝ Φ.symm 0 := by
      refine (Φ.hasFDerivAt_symm (f' := B') h0t ?_).differentiableAt
      rw [hΦ0, hΦf]; exact hfd₀
    exact hd.hasFDerivAt
  have hDg : ∀ w, ‖fderiv ℝ g 0 w‖ = ‖w‖ := by
    have h1 : HasFDerivAt g (A.comp (fderiv ℝ Φ.symm 0)) 0 := by
      have h2 := hγd u₀ hu₀
      rw [← hΦ0] at h2
      have h3 := h2.comp 0 hΦsd
      rwa [hΦ0] at h3
    have h4 : HasFDerivAt (fun w ↦ P (g w - a)) (P.comp (fderiv ℝ g 0)) 0 :=
      P.hasFDerivAt.comp 0 (hgd.sub_const a)
    have h5 : HasFDerivAt (fun w ↦ P (g w - a)) (ContinuousLinearMap.id ℝ (Rn n)) 0 :=
      (hasFDerivAt_id 0).congr_of_eventuallyEq
        (eventually_of_mem (hW₀o.mem_nhds h0W) hfg)
    intro w
    have h6 : P (fderiv ℝ g 0 w) = w := congr($(h4.unique h5) w)
    have h7 : fderiv ℝ g 0 w = A (fderiv ℝ Φ.symm 0 w) := by
      rw [hgd.unique h1]; rfl
    rw [h7, ← hPA, ← h7, h6]
  refine ⟨Φ, hΦs, fun u ↦ congrFun hΦf u, W₀, hW₀o, h0W, hgW, fun w hw ↦ hw.2.1, hfg, hΦ0, hDg⟩

private theorem exists_germ (hs : IsSmoothSubmanifold n M) {a : Rn m} (ha : a ∈ M) :
    ∃ σ > 0, ∃ (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m), IsGerm M a σ P g := by
  obtain ⟨U, V, γ, h, hUo, haU, hVo, hγ, hinj, himg, hcont, hinv⟩ := hs a ha
  have haMU : a ∈ M ∩ U := ⟨ha, haU⟩
  rw [← himg] at haMU
  obtain ⟨u₀, hu₀, hγu₀⟩ := haMU
  have hha : h a = u₀ := by rw [← hγu₀, hinv u₀ hu₀]
  obtain ⟨P, hP1, hPA⟩ := exists_contraction_norm_comp_eq (hinj u₀ hu₀)
  obtain ⟨Φ, hΦs, hΦ, W₀, hW₀o, h0W, hgW, hWV, hfg, hΦ0, hDg⟩ :=
    exists_graph_reparametrization hVo hγ hu₀ hγu₀ (hinj u₀ hu₀) hPA
  set g : Rn n → Rn m := γ ∘ Φ.symm with hg
  have hg0 : g 0 = a := by rw [hg, Function.comp_apply, hΦ0, hγu₀]
  have h2 : ∀ᶠ w in 𝓝 (0 : Rn n), ‖fderiv ℝ g w‖ < 2 := by
    have hc : ContinuousAt (fderiv ℝ g) 0 :=
      (hgW.continuousOn_fderiv_of_isOpen hW₀o (by simp)).continuousAt (hW₀o.mem_nhds h0W)
    have h1 : ‖fderiv ℝ g 0‖ ≤ 1 :=
      (fderiv ℝ g 0).opNorm_le_bound zero_le_one fun w ↦ by rw [hDg, one_mul]
    exact hc.norm.eventually_lt_const (h1.trans_lt one_lt_two)
  obtain ⟨σ₁, hσ₁, hball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem (hW₀o.mem_nhds h0W) h2)
  -- points of `M` near `a`
  have h3 : ∀ᶠ y in 𝓝[M ∩ U] a, h y ∈ Φ.source ∩ V := by
    have : Φ.source ∩ V ∈ 𝓝 (h a) := by
      rw [hha]; exact inter_mem (Φ.open_source.mem_nhds hΦs) (hVo.mem_nhds hu₀)
    exact (hcont a ⟨ha, haU⟩).preimage_mem_nhdsWithin this
  rw [eventually_nhdsWithin_iff] at h3
  obtain ⟨τ, hτ, hτb⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem h3 (hUo.mem_nhds haU))
  set σ := min σ₁ τ
  have hsub : closedBall (0 : Rn n) σ ⊆ closedBall 0 σ₁ := closedBall_subset_closedBall
    (min_le_left _ _)
  have hW : ∀ w ∈ closedBall (0 : Rn n) σ, w ∈ W₀ := fun w hw ↦ (hball (hsub hw)).1
  refine ⟨σ, lt_min hσ₁ hτ, P, g, hg0, hP1, ⟨W₀, hW₀o, hW, hgW⟩,
    fun u hu ↦ hfg u (hW u hu), fun u hu v hv ↦ ?_, fun u hu ↦ ?_, fun y hy hya ↦ ?_, hDg⟩
  · have := (convex_closedBall (0 : Rn n) σ).norm_image_sub_le_of_norm_fderiv_le (f := g) (C := 2)
      (fun x hx ↦ (hgW.contDiffAt (hW₀o.mem_nhds (hW x hx))).differentiableAt (by simp))
      (fun x hx ↦ (hball (hsub hx)).2.le) hv hu
    rwa [dist_eq_norm, dist_eq_norm]
  · have : Φ.symm u ∈ V := hWV u (hW u hu)
    have h1 : g u ∈ γ '' V := ⟨_, this, rfl⟩
    rw [himg] at h1
    exact h1.1
  · have h1 := hτb (mem_closedBall.2 (hya.trans (min_le_right _ _)))
    have hyMU : y ∈ M ∩ U := ⟨hy, h1.2⟩
    have h4 := h1.1 hyMU
    rw [← himg] at hyMU
    obtain ⟨v, hv, hvy⟩ := hyMU
    have hhy : h y = v := by rw [← hvy, hinv v hv]
    rw [hhy] at h4
    have h5 : P (y - a) = Φ v := by rw [hΦ, ← hvy]
    rw [h5, hg, Function.comp_apply, Φ.left_inv h4.1, hvy]

/-- The chart at a point near the centre of a germ, obtained by a translation of the parameter. -/
private theorem IsGerm.isGraphChart {a : Rn m} {σ : ℝ} (hσ : 0 < σ) {P : Rn m →L[ℝ] Rn n}
    {g : Rn n → Rn m} (h : IsGerm M a σ P g) {a' : Rn m} (ha' : a' ∈ M)
    (haa : dist a' a ≤ σ / 4) :
    ‖P (a' - a)‖ ≤ σ / 4 ∧
      IsGraphChart M a' (σ / (4 * (n + 1))) P (fun u ↦ g (P (a' - a) + u)) := by
  set u' := P (a' - a) with hu'
  set ρ := σ / (4 * (n + 1)) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρσ : (n + 1) * ρ = σ / 4 := by rw [hρ]; field_simp
  have hρσ' : ρ ≤ σ / 4 := by
    rw [← hρσ]
    exact le_mul_of_one_le_left hρ0 (by simp)
  have hu'n : ‖u'‖ ≤ σ / 4 := by
    calc ‖u'‖ ≤ 1 * ‖a' - a‖ := P.le_of_opNorm_le h.norm_le _
      _ ≤ σ / 4 := by rwa [one_mul, ← dist_eq_norm]
  have hga : g u' = a' := h.eq_of a' ha' (haa.trans (by linarith))
  have hmem : ∀ u ∈ cube n ρ, u' + u ∈ closedBall (0 : Rn n) σ := fun u hu ↦ by
    have h1 : ‖u‖ ≤ σ / 4 := hρσ ▸ norm_le_succ_mul hρ0 hu
    rw [mem_closedBall_zero_iff]
    linarith [norm_add_le u' u]
  refine ⟨hu'n, by simpa using hga, h.norm_le, fun u hu ↦ ?_, ?_, fun u hu v hv ↦ ?_,
    fun u hu ↦ h.mem _ (hmem u hu), fun y hy hya ↦ ?_⟩
  · have h1 := h.proj _ (hmem u hu)
    have h2 : g (u' + u) - a' = (g (u' + u) - a) - (a' - a) := by abel
    rw [h2, map_sub, h1, ← hu', add_sub_cancel_left]
  · obtain ⟨V, hVo, hVc, hV⟩ := h.contDiffOn
    refine ⟨(fun u ↦ u' + u) ⁻¹' V, hVo.preimage (by fun_prop), fun u hu ↦ hVc (hmem u hu), ?_⟩
    exact hV.comp (contDiff_const.add contDiff_id).contDiffOn (mapsTo_preimage _ _)
  · simpa using h.dist_le _ (hmem u hu) _ (hmem v hv)
  · have hya' : dist y a ≤ σ := by
      linarith [dist_triangle y a' a]
    have h1 : P (y - a') = P (y - a) - u' := by
      rw [hu', ← map_sub, sub_sub_sub_cancel_right]
    refine ⟨P (y - a'), fun i ↦ ?_, ?_⟩
    · refine (PiLp.norm_apply_le (P (y - a')) i).trans ?_
      calc ‖P (y - a')‖ ≤ 1 * ‖y - a'‖ := P.le_of_opNorm_le h.norm_le _
        _ ≤ ρ := by rwa [one_mul, ← dist_eq_norm]
    · rw [h1, add_sub_cancel]
      exact h.eq_of y hy hya'

/-- A property that is antitone in the radius and holds locally uniformly on a compact set holds
with a uniform radius. -/
private theorem exists_uniform_radius (hM : IsCompact M) (Q : ℝ → Rn m → Prop)
    (hQ : ∀ ρ ρ' a, ρ' ≤ ρ → Q ρ a → Q ρ' a)
    (hloc : ∀ a ∈ M, ∃ δ > 0, ∃ ρ > 0, ∀ a' ∈ M, dist a' a ≤ δ → Q ρ a') :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ a ∈ M, Q ρ a := by
  have : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ a ∈ M, a ∈ M → Q ρ a := by
    refine hM.induction_on (p := fun s ↦ ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ a ∈ s, a ∈ M → Q ρ a)
      ⟨1, one_pos, le_rfl, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨ρ, h0, h1, h⟩
      exact ⟨ρ, h0, h1, fun a ha ↦ h a (hst ha)⟩
    · rintro s t ⟨ρ, h0, h1, h⟩ ⟨ρ', h0', -, h'⟩
      refine ⟨min ρ ρ', lt_min h0 h0', (min_le_left _ _).trans h1, fun a ha haM ↦ ?_⟩
      rcases ha with ha | ha
      · exact hQ _ _ _ (min_le_left _ _) (h a ha haM)
      · exact hQ _ _ _ (min_le_right _ _) (h' a ha haM)
    · intro a ha
      obtain ⟨δ, hδ, ρ, hρ, h⟩ := hloc a ha
      refine ⟨closedBall a δ, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds a hδ),
        min ρ 1, lt_min hρ one_pos, min_le_right _ _, fun a' ha' haM ↦ ?_⟩
      exact hQ _ _ _ (min_le_left _ _) (h a' haM ha')
  obtain ⟨ρ, h0, h1, h⟩ := this
  exact ⟨ρ, h0, h1, fun a ha ↦ h a ha ha⟩

/-- A compact submanifold has at each of its points a chart as a graph, over cubes of a fixed size
`ρ ≤ 1`. -/
theorem exists_graphChart (hM : IsCompact M) (hs : IsSmoothSubmanifold n M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ a ∈ M, ∃ (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m),
      IsGraphChart M a ρ P g := by
  refine exists_uniform_radius hM (fun ρ a ↦ ∃ (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m),
    IsGraphChart M a ρ P g) (fun ρ ρ' a hρ ⟨P, g, h⟩ ↦ ⟨P, g, h.mono hρ⟩) fun a ha ↦ ?_
  obtain ⟨σ, hσ, P, g, h⟩ := exists_germ hs ha
  exact ⟨σ / 4, by positivity, σ / (4 * (n + 1)), by positivity,
    fun a' ha' haa ↦ ⟨P, _, (h.isGraphChart hσ ha' haa).2⟩⟩

/-- The germ of chart of a manifold contained in an algebraic set of the same dimension is
analytic. -/
private theorem IsGerm.analyticAt (ha : HasAlgebraicDimLE n M) {a : Rn m} {σ : ℝ} (hσ : 0 < σ)
    {P : Rn m →L[ℝ] Rn n} {g : Rn n → Rn m} (h : IsGerm M a σ P g) : AnalyticAt ℝ g 0 := by
  obtain ⟨J, -, hJ⟩ := ha.exists_relation
  set ℓ : Fin n → MvPolynomial (Fin m) ℝ := fun j ↦
    ∑ i, MvPolynomial.C (P (EuclideanSpace.single i 1) j) *
      (MvPolynomial.X i - MvPolynomial.C (a i))
  have hℓd : ∀ j, (ℓ j).totalDegree ≤ 1 := fun j ↦ by
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_sub_C_le _ _).trans ?_
    exact (MvPolynomial.totalDegree_X i).le
  have hℓP : ∀ (y : Rn m) j, MvPolynomial.eval (fun i ↦ y i) (ℓ j) = P (y - a) j := fun y j ↦ by
    have h1 : y - a = ∑ i, (y i - a i) • EuclideanSpace.single i (1 : ℝ) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr (y - a)]
      simp
    rw [h1, map_sum]
    simp [mul_comm]
  have hg : ∀ i, AnalyticAt ℝ (fun u ↦ g u i) 0 := fun i ↦ by
    obtain ⟨A, hA0, -, -, hA⟩ := hJ ℓ hℓd 1 le_rfl (MvPolynomial.X i)
      (MvPolynomial.totalDegree_X i).le
    obtain ⟨V, -, hVc, hV⟩ := h.contDiffOn
    have hcd : ContDiffOn ℝ ∞ (fun u ↦ g u i) (ball 0 σ) :=
      (contDiffOn_piLp_apply (p := 2)).comp (hV.mono (ball_subset_closedBall.trans hVc))
        (mapsTo_univ _ _)
    refine analyticOnNhd_of_relation isOpen_ball hcd hA0 (fun u hu ↦ ?_) 0 (mem_ball_self hσ)
    have hu' : u ∈ closedBall (0 : Rn n) σ := ball_subset_closedBall hu
    have h1 := hA ⟨g u, h.mem u hu'⟩
    have h2 : (fun j ↦ polyFun M (ℓ j) ⟨g u, h.mem u hu'⟩) = fun j ↦ u j := by
      funext j
      change MvPolynomial.eval (fun i ↦ g u i) (ℓ j) = u j
      rw [hℓP, h.proj u hu']
    have h3 : polyFun M (MvPolynomial.X i) ⟨g u, h.mem u hu'⟩ = g u i := by
      simp [polyFun]
    rwa [h2, h3] at h1
  have h1 : AnalyticAt ℝ (fun u i ↦ g u i) 0 := analyticAt_pi_iff.2 hg
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.analyticAt _).comp h1

/-- A complex linear map which is the extension of a real linear isometry is a contraction. -/
private theorem norm_le_of_real_isometry (L : Cn n →L[ℂ] Cn m) (L₀ : Rn n →L[ℝ] Rn m)
    (hL : ∀ x, L (toCn x) = toCn (L₀ x)) (h₀ : ∀ x, ‖L₀ x‖ = ‖x‖) : ‖L‖ ≤ 1 := by
  refine L.opNorm_le_bound zero_le_one fun z ↦ ?_
  rw [one_mul]
  set x : Rn n := WithLp.toLp 2 fun i ↦ (z i).re with hx
  set y : Rn n := WithLp.toLp 2 fun i ↦ (z i).im with hy
  have hz : z = toCn x + Complex.I • toCn y := by
    ext i
    simp [toCn, hx, hy, mul_comm Complex.I]
  have key : ∀ {k : ℕ} (u v : Rn k),
      ‖toCn u + Complex.I • toCn v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := fun u v ↦ by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have : (toCn u + Complex.I • toCn v) i = (u i : ℂ) + (v i : ℂ) * Complex.I := by
      simp [toCn, mul_comm]
    rw [this, Complex.sq_norm, Complex.normSq_add_mul_I, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
  have h1 : ‖L z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [hz, map_add, map_smul, hL, hL, key, key, h₀, h₀]
  exact le_of_eq ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1)

/-- The holomorphic extension of an analytic germ of chart. -/
private theorem IsGerm.exists_extension {a : Rn m} {σ : ℝ} (hσ : 0 < σ) {P : Rn m →L[ℝ] Rn n}
    {g : Rn n → Rn m} (h : IsGerm M a σ P g) (hg : AnalyticAt ℝ g 0) :
    ∃ τ > 0, τ ≤ σ ∧ ∃ G : Cn n → Cn m, AnalyticOnNhd ℂ G (closedBall 0 τ) ∧
      (∀ u ∈ closedBall (0 : Rn n) τ, G (toCn u) = toCn (g u)) ∧
      ∀ z ∈ closedBall (0 : Cn n) τ, ∀ w ∈ closedBall (0 : Cn n) τ, dist (G z) (G w) ≤
        2 * dist z w := by
  set er := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ))
  set em := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ))
  set ec := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ))
  set fc := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin m ↦ ℂ))
  set f : (Fin n → ℝ) → (Fin m → ℝ) := fun x ↦ em (g (er.symm x))
  have hfa : AnalyticAt ℝ f 0 := by
    refine (ContinuousLinearMap.analyticAt (em : Rn m →L[ℝ] Fin m → ℝ) _).comp ?_
    have h1 : AnalyticAt ℝ g (er.symm 0) := (_root_.map_zero er.symm).symm ▸ hg
    exact h1.comp (ContinuousLinearMap.analyticAt (er.symm : (Fin n → ℝ) →L[ℝ] Rn n) 0)
  obtain ⟨r, hr, F, hF, hFf, -⟩ := hfa.exists_complexification_pi
  have h0 : (fun i : Fin n ↦ (((0 : Fin n → ℝ) i : ℝ) : ℂ)) = 0 := by
    funext; simp
  rw [h0] at hF
  set G : Cn n → Cn m := fun z ↦ fc.symm (F (ec z))
  have hGa : ∀ z : Cn n, ‖z‖ < r → AnalyticAt ℂ G z := fun z hz ↦ by
    have h1 : ec z ∈ ball (0 : Fin n → ℂ) r := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff hr]
      exact fun i ↦ (PiLp.norm_apply_le z i).trans_lt hz
    refine (ContinuousLinearMap.analyticAt (fc.symm : (Fin m → ℂ) →L[ℂ] Cn m) _).comp ?_
    exact (hF _ h1).comp (ContinuousLinearMap.analyticAt (ec : Cn n →L[ℂ] Fin n → ℂ) z)
  have hGr : ∀ u : Rn n, ‖u‖ < r → G (toCn u) = toCn (g u) := fun u hu ↦ by
    have h1 : er u ∈ ball (0 : Fin n → ℝ) r := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff hr]
      exact fun i ↦ (PiLp.norm_apply_le u i).trans_lt hu
    have h2 := hFf _ h1
    have h3 : ec (toCn u) = fun i ↦ ((er u) i : ℂ) := rfl
    change fc.symm (F (ec (toCn u))) = toCn (g u)
    refine fc.injective ?_
    rw [fc.apply_symm_apply, h3, h2]
    rfl
  have hG0 : AnalyticAt ℂ G 0 := hGa 0 (by simpa using hr)
  have hD : ‖fderiv ℂ G 0‖ ≤ 1 := by
    refine norm_le_of_real_isometry _ (fderiv ℝ g 0) (fun x ↦ ?_) h.norm_fderiv_zero
    set cn : Rn n →L[ℝ] Cn n := ((ec.symm : (Fin n → ℂ) →L[ℂ] Cn n).restrictScalars ℝ).comp
      ((ContinuousLinearMap.piMap fun _ ↦ Complex.ofRealCLM).comp
        (er : Rn n →L[ℝ] Fin n → ℝ))
    set cm : Rn m →L[ℝ] Cn m := ((fc.symm : (Fin m → ℂ) →L[ℂ] Cn m).restrictScalars ℝ).comp
      ((ContinuousLinearMap.piMap fun _ ↦ Complex.ofRealCLM).comp
        (em : Rn m →L[ℝ] Fin m → ℝ))
    have hcn' : ∀ u, cn u = toCn u := fun u ↦ rfl
    have hcm' : ∀ u, cm u = toCn u := fun u ↦ rfl
    have h1 : HasFDerivAt (fun u ↦ G (cn u)) (((fderiv ℂ G 0).restrictScalars ℝ).comp cn) 0 := by
      refine HasFDerivAt.comp (g := G) 0 ?_ cn.hasFDerivAt
      rw [_root_.map_zero]
      exact hG0.differentiableAt.hasFDerivAt.restrictScalars ℝ
    have h2 : HasFDerivAt (fun u ↦ cm (g u)) (cm.comp (fderiv ℝ g 0)) 0 :=
      cm.hasFDerivAt.comp 0 hg.differentiableAt.hasFDerivAt
    have h3 : (fun u ↦ G (cn u)) =ᶠ[𝓝 0] fun u ↦ cm (g u) := by
      filter_upwards [ball_mem_nhds (0 : Rn n) hr] with u hu
      rw [hcn', hcm', hGr u (by simpa using hu)]
    have h4 := (h1.congr_of_eventuallyEq h3.symm).unique h2
    have h5 := congr($h4 x)
    simpa [hcn', hcm'] using h5
  have h2 : ∀ᶠ z in 𝓝 (0 : Cn n), ‖fderiv ℂ G z‖ < 2 :=
    hG0.fderiv.continuousAt.norm.eventually_lt_const (hD.trans_lt one_lt_two)
  obtain ⟨τ₁, hτ₁, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h2
  set τ := min (min σ (r / 2)) τ₁
  have hτr : τ < r := (min_le_left _ _).trans_lt
    ((min_le_right _ _).trans_lt (half_lt_self hr))
  have hτ0 : 0 < τ := lt_min (lt_min hσ (half_pos hr)) hτ₁
  refine ⟨τ, hτ0, (min_le_left _ _).trans (min_le_left _ _), G,
    fun z hz ↦ hGa z ((mem_closedBall_zero_iff.1 hz).trans_lt hτr),
    fun u hu ↦ hGr u ((mem_closedBall_zero_iff.1 hu).trans_lt hτr), fun z hz w hw ↦ ?_⟩
  have := (convex_closedBall (0 : Cn n) τ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ) (f := G)
    (C := 2)
    (fun x hx ↦ (hGa x ((mem_closedBall_zero_iff.1 hx).trans_lt hτr)).differentiableAt)
    (fun x hx ↦ (hball (closedBall_subset_closedBall (min_le_right _ _) hx)).le) hw hz
  rwa [dist_eq_norm, dist_eq_norm]

/-- A compact submanifold that lies in an algebraic set of the same dimension has at each of its
points a chart with a holomorphic extension to a polydisc of a fixed radius `ρ ≤ 1`. -/
theorem exists_complexChart (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (ha : HasAlgebraicDimLE n M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ a ∈ M, ∃ (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m) (G : Cn n → Cn m),
      IsComplexChart M a ρ P g G := by
  refine exists_uniform_radius hM (fun ρ a ↦ ∃ (P : Rn m →L[ℝ] Rn n) (g : Rn n → Rn m)
    (G : Cn n → Cn m), IsComplexChart M a ρ P g G)
    (fun ρ ρ' a hρ ⟨P, g, G, h⟩ ↦ ⟨P, g, G, h.mono hρ⟩) fun a haM ↦ ?_
  obtain ⟨σ, hσ, P, g, h⟩ := exists_germ hs haM
  obtain ⟨τ, hτ, hτσ, G, hGa, hGr, hGd⟩ := h.exists_extension hσ (h.analyticAt ha hσ)
  have hsub : closedBall (0 : Rn n) τ ⊆ closedBall 0 σ := closedBall_subset_closedBall hτσ
  -- the germ restricted to the radius of the extension
  have h' : IsGerm M a τ P g := by
    obtain ⟨V, hVo, hVc, hV⟩ := h.contDiffOn
    exact ⟨h.map_zero, h.norm_le, ⟨V, hVo, hsub.trans hVc, hV⟩, fun u hu ↦ h.proj u (hsub hu),
      fun u hu v hv ↦ h.dist_le u (hsub hu) v (hsub hv), fun u hu ↦ h.mem u (hsub hu),
      fun y hy hya ↦ h.eq_of y hy (hya.trans hτσ), h.norm_fderiv_zero⟩
  refine ⟨τ / 4, by positivity, τ / (4 * (n + 1)), by positivity, fun a' ha' haa ↦ ?_⟩
  obtain ⟨hu', hchart⟩ := h'.isGraphChart hτ ha' haa
  set u' := P (a' - a)
  set ρ := τ / (4 * (n + 1)) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρτ : (n + 1) * ρ = τ / 4 := by rw [hρ]; field_simp
  have hmem : ∀ z ∈ polydisc n ρ, toCn u' + z ∈ closedBall (0 : Cn n) τ := fun z hz ↦ by
    have h1 : ‖z‖ ≤ τ / 4 := hρτ ▸ norm_le_succ_mul hρ0 hz
    rw [mem_closedBall_zero_iff]
    linarith [norm_add_le (toCn u') z, norm_toCn u']
  have hmemr : ∀ u ∈ cube n ρ, u' + u ∈ closedBall (0 : Rn n) τ := fun u hu ↦ by
    have h1 : ‖u‖ ≤ τ / 4 := hρτ ▸ norm_le_succ_mul hρ0 hu
    rw [mem_closedBall_zero_iff]
    linarith [norm_add_le u' u]
  refine ⟨P, _, fun z ↦ G (toCn u' + z), hchart, fun z hz ↦ ?_, fun u hu ↦ ?_,
    fun z hz w hw ↦ ?_⟩
  · exact (hGa _ (hmem z hz)).comp_of_eq (analyticAt_const.add analyticAt_id) rfl
  · have h1 : toCn u' + toCn u = toCn (u' + u) := by
      ext i
      simp [toCn]
    change G (toCn u' + toCn u) = _
    rw [h1, hGr _ (hmemr u hu)]
  · simpa using hGd _ (hmem z hz) _ (hmem w hw)

/-- A polynomial function on `ℝᵐ` is smooth. -/
theorem contDiff_eval (p : MvPolynomial (Fin m) ℝ) :
    ContDiff ℝ ∞ (fun y : Rn m ↦ MvPolynomial.eval (fun i ↦ y i) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    simpa using hp.mul (contDiff_piLp_apply (𝕜 := ℝ) (n := ∞) 2
      (E := fun _ : Fin m ↦ ℝ) (i := i))

private theorem isOpen_openCube (n : ℕ) (ρ : ℝ) : IsOpen {u : Rn n | ∀ i, |u i| < ρ} := by
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).abs continuous_const

private theorem IsGraphChart.hasFDerivAt {a : Rn m} {ρ : ℝ} {P : Rn m →L[ℝ] Rn n}
    {g : Rn n → Rn m} (h : IsGraphChart M a ρ P g) {u : Rn n} (hu : ∀ i, |u i| < ρ) :
    HasFDerivAt g (fderiv ℝ g u) u := by
  obtain ⟨V, hVo, hVc, hV⟩ := h.contDiffOn
  exact ((hV.contDiffAt (hVo.mem_nhds (hVc fun i ↦ (hu i).le))).differentiableAt
    (by simp)).hasFDerivAt

/-- The projection is a left inverse of the differential of the chart. -/
private theorem IsGraphChart.proj_fderiv {a : Rn m} {ρ : ℝ} {P : Rn m →L[ℝ] Rn n}
    {g : Rn n → Rn m} (h : IsGraphChart M a ρ P g) {u : Rn n} (hu : ∀ i, |u i| < ρ)
    (w : Rn n) : P (fderiv ℝ g u w) = w := by
  have h1 : HasFDerivAt (fun v ↦ P (g v - a)) (P.comp (fderiv ℝ g u)) u :=
    P.hasFDerivAt.comp u ((h.hasFDerivAt hu).sub_const a)
  have h2 : HasFDerivAt (fun v ↦ P (g v - a)) (ContinuousLinearMap.id ℝ (Rn n)) u :=
    (hasFDerivAt_id u).congr_of_eventuallyEq
      (eventually_of_mem ((isOpen_openCube n ρ).mem_nhds hu)
        fun v hv ↦ h.proj v fun i ↦ (hv i).le)
  exact congr($(h1.unique h2) w)

/-- The differential of the chart takes its values in the tangent cone. -/
private theorem IsGraphChart.fderiv_mem_tangentConeAt {a : Rn m} {ρ : ℝ} {P : Rn m →L[ℝ] Rn n}
    {g : Rn n → Rn m} (h : IsGraphChart M a ρ P g) {u : Rn n} (hu : ∀ i, |u i| < ρ)
    (w : Rn n) : fderiv ℝ g u w ∈ tangentConeAt ℝ M (g u) := by
  set s : Set (Rn n) := {u | ∀ i, |u i| < ρ}
  have h1 := (h.hasFDerivAt hu).hasFDerivWithinAt (s := s) |>.mapsTo_tangent_cone
  have h2 : tangentConeAt ℝ s u = univ :=
    tangentConeAt_of_mem_nhds ((isOpen_openCube n ρ).mem_nhds hu)
  have h3 : g '' s ⊆ M := by
    rintro _ ⟨v, hv, rfl⟩
    exact h.mem v fun i ↦ (hv i).le
  exact tangentConeAt_mono h3 (h1 (h2 ▸ mem_univ w))

/-- At a point of the chart close to the centre, the tangent space is the range of the
differential of the chart. -/
private theorem IsGraphChart.tangentSpaceAt_eq {a : Rn m} {ρ : ℝ} {P : Rn m →L[ℝ] Rn n}
    {g : Rn n → Rn m} (h : IsGraphChart M a ρ P g) {u : Rn n} (hu : ∀ i, |u i| < ρ)
    (hd : dist (g u) a < ρ) :
    tangentSpaceAt M (g u) = LinearMap.range (fderiv ℝ g u : Rn n →ₗ[ℝ] Rn m) := by
  refine le_antisymm (Submodule.span_le.2 fun y hy ↦ ?_) ?_
  · set t : Set (Rn m) := M ∩ ball a ρ with ht
    have hyt : y ∈ tangentConeAt ℝ t (g u) := by
      rwa [ht, tangentConeAt_inter_nhds (isOpen_ball.mem_nhds (mem_ball.2 hd))]
    have huP : P (g u - a) = u := h.proj u fun i ↦ (hu i).le
    have h1 : HasFDerivAt (fun z ↦ g (P (z - a))) ((fderiv ℝ g u).comp P) (g u) := by
      have h2 : HasFDerivAt (fun z ↦ P (z - a)) P (g u) :=
        P.hasFDerivAt.comp (g u) ((hasFDerivAt_id (g u)).sub_const a)
      have h3 := h.hasFDerivAt hu
      rw [← huP] at h3
      have h4 := h3.comp (g u) h2
      rwa [huP] at h4
    have h5 : HasFDerivWithinAt (fun z ↦ g (P (z - a))) (ContinuousLinearMap.id ℝ (Rn m)) t
        (g u) := by
      refine (hasFDerivWithinAt_id (g u) t).congr (fun z hz ↦ ?_) ?_
      · exact (h.proj_mem_cube hz.1 le_rfl (mem_ball.1 hz.2).le).2
      · rw [huP]; rfl
    have h6 := h1.hasFDerivWithinAt.unique_on h5 hyt
    exact ⟨P y, h6⟩
  · rintro _ ⟨w, rfl⟩
    exact Submodule.subset_span (h.fderiv_mem_tangentConeAt hu w)

/-- The differential of `p ∘ g` is the scalar product with the tangential gradient. -/
private theorem IsGraphChart.fderiv_eval {a : Rn m} {ρ : ℝ} {P : Rn m →L[ℝ] Rn n}
    {g : Rn n → Rn m} (h : IsGraphChart M a ρ P g) (p : MvPolynomial (Fin m) ℝ) {u : Rn n}
    (hu : ∀ i, |u i| < ρ) {x : M} (hx : g u = x) (w : Rn n) :
    fderiv ℝ (fun u ↦ MvPolynomial.eval (fun i ↦ g u i) p) u w =
      inner ℝ (tangentialGradient M p x) (fderiv ℝ g u w) := by
  set q : Rn m → ℝ := fun y ↦ MvPolynomial.eval (fun i ↦ y i) p
  have h1 : HasFDerivAt q (fderiv ℝ q (g u)) (g u) :=
    ((contDiff_eval p).differentiable (by simp) (g u)).hasFDerivAt
  have h2 : HasFDerivAt (fun u ↦ q (g u)) ((fderiv ℝ q (g u)).comp (fderiv ℝ g u)) u :=
    h1.comp u (h.hasFDerivAt hu)
  have h3 : fderiv ℝ g u w ∈ tangentSpaceAt M x :=
    hx ▸ Submodule.subset_span (h.fderiv_mem_tangentConeAt hu w)
  change fderiv ℝ (fun u ↦ q (g u)) u w = _
  rw [h2.fderiv]
  change fderiv ℝ q (g u) (fderiv ℝ g u w) =
    inner ℝ ((tangentSpaceAt M x).starProjection (gradient q x)) (fderiv ℝ g u w)
  rw [Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 h3, inner_gradient_left, hx]

/-- The projection of a complex chart: the formula of `IsGraphChart.proj` holds in the polydisc. -/
theorem IsComplexChart.proj_complex {a : Rn m} {ρ : ℝ} {P : Rn m →L[ℝ] Rn n} {g : Rn n → Rn m}
    {G : Cn n → Cn m} (h : IsComplexChart M a ρ P g G) {z : Cn n} (hz : z ∈ polydisc n ρ)
    (i : Fin n) : ∑ j, (P (EuclideanSpace.single j 1) i : ℂ) * (G z j - a j) = z i := by
  -- the identity at the real points of the cube
  have hreal : ∀ u ∈ cube n ρ,
      ∑ j, (P (EuclideanSpace.single j 1) i : ℂ) * (G (toCn u) j - a j) = (u i : ℂ) := by
    intro u hu
    have h1 : g u - a = ∑ j, (g u j - a j) • EuclideanSpace.single j (1 : ℝ) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr (g u - a)]
      simp
    have h2 := congr($(h.proj u hu) i)
    rw [h1, map_sum] at h2
    simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at h2
    rw [h.real u hu, ← h2, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [toCn, mul_comm]
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans (hz i)
  rcases hρ.eq_or_lt with hρ0 | hρ0
  · have hz0 : z = toCn 0 := by
      ext j
      have : ‖z j‖ ≤ 0 := hρ0 ▸ hz j
      simpa [toCn] using this
    have h0 : (0 : Rn n) ∈ cube n ρ := fun j ↦ by simpa using hρ
    rw [hz0, hreal 0 h0]
    simp [toCn]
  set ec := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)
  set F : Cn n → ℂ := fun w ↦
    ∑ j, (P (EuclideanSpace.single j 1) i : ℂ) * (G w j - a j) - w i with hF
  have hFa : AnalyticOnNhd ℂ F (polydisc n ρ) := fun w hw ↦ by
    refine (Finset.analyticAt_fun_sum _ fun j _ ↦ ?_).sub
      ((EuclideanSpace.proj (𝕜 := ℂ) i).analyticAt w)
    exact analyticAt_const.mul ((((EuclideanSpace.proj (𝕜 := ℂ) j).analyticAt _).comp
      (h.analyticOnNhd w hw)).sub analyticAt_const)
  have h0 : (0 : Cn n) ∈ polydisc n ρ := fun j ↦ by simpa using hρ
  have hF0 : F =ᶠ[𝓝 0] 0 := by
    have hH : AnalyticAt ℂ (F ∘ ec.symm) (fun k ↦ (((0 : Fin n → ℝ) k : ℝ) : ℂ)) := by
      have h1 : ec.symm (fun k ↦ (((0 : Fin n → ℝ) k : ℝ) : ℂ)) = 0 := by
        ext; simp [ec]
      exact AnalyticAt.comp (h1.symm ▸ hFa 0 h0)
        (ContinuousLinearMap.analyticAt (ec.symm : (Fin n → ℂ) →L[ℂ] Cn n) _)
    have h2 := hH.eventually_eq_zero_of_eventually_real (by
      filter_upwards [ball_mem_nhds (0 : Fin n → ℝ) hρ0] with x hx
      have hx' : WithLp.toLp 2 x ∈ cube n ρ := fun k ↦
        ((norm_le_pi_norm x k).trans_lt (mem_ball_zero_iff.1 hx)).le
      have h3 : ec.symm (fun k ↦ (x k : ℂ)) = toCn (WithLp.toLp 2 x) := rfl
      change F (ec.symm fun k ↦ (x k : ℂ)) = 0
      rw [h3, hF]
      exact sub_eq_zero.2 (hreal _ hx'))
    have h4 : (fun k : Fin n ↦ (((0 : Fin n → ℝ) k : ℝ) : ℂ)) = ec 0 := by
      funext; simp [ec]
    rw [h4] at h2
    filter_upwards [ec.continuous.continuousAt.eventually h2] with w hw
    simpa using hw
  have hconv : Convex ℝ (polydisc n ρ) := by
    intro x hx y hy a b ha hb hab k
    change ‖a • x k + b • y k‖ ≤ ρ
    calc ‖a • x k + b • y k‖ ≤ a * ‖x k‖ + b * ‖y k‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * ρ + b * ρ := by gcongr <;> [exact hx k; exact hy k]
      _ = ρ := by rw [← add_mul, hab, one_mul]
  exact sub_eq_zero.1
    (hFa.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconv.isPreconnected h0 hF0 hz)

/-- The tangential gradient at the centre of a chart is at most the gradient in the chart. -/
theorem IsGraphChart.norm_tangentialGradient_le {a : M} {ρ : ℝ} (hρ : 0 < ρ)
    {P : Rn m →L[ℝ] Rn n} {g : Rn n → Rn m} (h : IsGraphChart M a ρ P g)
    (p : MvPolynomial (Fin m) ℝ) :
    ‖tangentialGradient M p a‖ ≤
      ‖fderiv ℝ (fun u ↦ MvPolynomial.eval (fun i ↦ g u i) p) 0‖ := by
  have h0 : ∀ i, |(0 : Rn n) i| < ρ := fun i ↦ by simpa using hρ
  have h0a : dist (g 0) a < ρ := by rw [h.map_zero, dist_self]; exact hρ
  set τ := tangentialGradient M p a with hτ
  have hmem : τ ∈ LinearMap.range (fderiv ℝ g 0 : Rn n →ₗ[ℝ] Rn m) := by
    rw [← h.tangentSpaceAt_eq h0 h0a, h.map_zero]
    exact Submodule.starProjection_apply_mem _ _
  obtain ⟨w, hw⟩ := hmem
  replace hw : fderiv ℝ g 0 w = τ := hw
  have hwτ : ‖w‖ ≤ ‖τ‖ := by
    rw [← h.proj_fderiv h0 w, hw]
    simpa using P.le_of_opNorm_le h.norm_le τ
  have h1 := h.fderiv_eval p h0 (x := a) h.map_zero w
  rw [← hτ, hw, real_inner_self_eq_norm_sq] at h1
  have h2 : ‖τ‖ ^ 2 ≤ ‖fderiv ℝ (fun u ↦ MvPolynomial.eval (fun i ↦ g u i) p) 0‖ * ‖τ‖ := by
    rw [← h1]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
  rcases (norm_nonneg τ).eq_or_lt with h3 | h3
  · rw [← h3]
    positivity
  · rw [sq] at h2
    exact le_of_mul_le_mul_right h2 h3

/-- The gradient in a chart is at most twice the tangential gradient. -/
theorem IsGraphChart.norm_fderiv_le {a : Rn m} {ρ : ℝ} {P : Rn m →L[ℝ] Rn n} {g : Rn n → Rn m}
    (h : IsGraphChart M a ρ P g) (p : MvPolynomial (Fin m) ℝ) {u : Rn n} (hu : ∀ i, |u i| < ρ)
    {x : M} (hx : g u = x) :
    ‖fderiv ℝ (fun u ↦ MvPolynomial.eval (fun i ↦ g u i) p) u‖ ≤
      2 * ‖tangentialGradient M p x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [h.fderiv_eval p hu hx w]
  have hD : ‖fderiv ℝ g u‖ ≤ 2 := by
    refine norm_fderiv_le_of_lip' ℝ zero_le_two ?_
    filter_upwards [(isOpen_openCube n ρ).mem_nhds hu] with v hv
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact h.dist_le v (fun i ↦ (hv i).le) u (fun i ↦ (hu i).le)
  calc ‖inner ℝ (tangentialGradient M p x) (fderiv ℝ g u w)‖
      ≤ ‖tangentialGradient M p x‖ * ‖fderiv ℝ g u w‖ := norm_inner_le_norm _ _
    _ ≤ ‖tangentialGradient M p x‖ * (2 * ‖w‖) := by
        gcongr
        exact (fderiv ℝ g u).le_of_opNorm_le hD w
    _ = 2 * ‖tangentialGradient M p x‖ * ‖w‖ := by ring

/-- The tangential gradient of a polynomial is continuous on a compact submanifold. -/
theorem continuous_tangentialGradient (hM : IsCompact M) (hs : IsSmoothSubmanifold n M)
    (p : MvPolynomial (Fin m) ℝ) : Continuous (tangentialGradient M p) := by
  obtain ⟨ρ, hρ, -, hchart⟩ := exists_graphChart hM hs
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  obtain ⟨P, g, h⟩ := hchart x x.property
  obtain ⟨V, hVo, hVc, hV⟩ := h.contDiffOn
  set s : Set (Rn n) := {u | ∀ i, |u i| < ρ}
  have hsV : s ⊆ V := fun u hu ↦ hVc fun i ↦ (hu i).le
  have h0 : (0 : Rn n) ∈ s := fun i ↦ by simpa using hρ
  set A : Rn n → Rn n →L[ℝ] Rn m := fderiv ℝ g
  set N : Rn n → Rn n →L[ℝ] Rn n := fun u ↦ (ContinuousLinearMap.adjoint (A u)).comp (A u)
  have hAc : ContinuousOn A s :=
    (hV.continuousOn_fderiv_of_isOpen hVo (by simp)).mono hsV
  have hAa : ContinuousOn (fun u ↦ ContinuousLinearMap.adjoint (A u)) s :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Rn n) (F := Rn m)).continuous.comp_continuousOn hAc
  have hN : ∀ u ∈ s, ∃ L : Rn n ≃L[ℝ] Rn n, (L : Rn n →L[ℝ] Rn n) = N u := fun u hu ↦ by
    have hinj : Function.Injective (N u) := by
      refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
      have h1 : inner ℝ (N u w) w = (0 : ℝ) := by rw [hw, inner_zero_left]
      rw [show N u w = ContinuousLinearMap.adjoint (A u) (A u w) from rfl,
        ContinuousLinearMap.adjoint_inner_left, inner_self_eq_zero] at h1
      rw [← h.proj_fderiv hu w, show fderiv ℝ g u w = 0 from h1, map_zero]
    let L : Rn n ≃L[ℝ] Rn n :=
      (LinearEquiv.ofInjectiveEndo (N u : Rn n →ₗ[ℝ] Rn n) hinj).toContinuousLinearEquiv
    exact ⟨L, by ext v; rfl⟩
  set q : Rn m → ℝ := fun y ↦ MvPolynomial.eval (fun i ↦ y i) p
  have hgr : Continuous (gradient q) :=
    (InnerProductSpace.toDual ℝ (Rn m)).symm.continuous.comp
      ((contDiff_eval p).continuous_fderiv (by simp))
  set u : M → Rn n := fun y ↦ P ((y : Rn m) - x)
  have huc : Continuous u := P.continuous.comp (continuous_subtypeVal.sub continuous_const)
  have hux : u x = 0 := by simp [u]
  set F : M → Rn m := fun y ↦ A (u y) (ContinuousLinearMap.inverse (N (u y))
    (ContinuousLinearMap.adjoint (A (u y)) (gradient q y)))
  have hFc : ContinuousAt F x := by
    have hs0 : s ∈ 𝓝 (u x) := hux ▸ (isOpen_openCube n ρ).mem_nhds h0
    have hA1 : ContinuousAt (fun y ↦ A (u y)) x :=
      (hAc.continuousAt hs0).comp huc.continuousAt
    have hA2 : ContinuousAt (fun y ↦ ContinuousLinearMap.adjoint (A (u y))) x :=
      (hAa.continuousAt hs0).comp (f := u) huc.continuousAt
    have hN1 : ContinuousAt (fun y ↦ ContinuousLinearMap.inverse (N (u y))) x := by
      obtain ⟨L, hL⟩ := hN (u x) (mem_of_mem_nhds hs0)
      have h1 : ContinuousAt (ContinuousLinearMap.inverse : (Rn n →L[ℝ] Rn n) → _)
          (N (u x)) := hL ▸ (contDiffAt_map_inverse (𝕜 := ℝ) (n := 1) L).continuousAt
      exact h1.comp (f := fun y ↦ N (u y)) (hA2.clm_comp hA1)
    exact hA1.clm_apply (hN1.clm_apply (hA2.clm_apply
      (hgr.comp continuous_subtypeVal).continuousAt))
  refine hFc.congr ?_
  have h1 : ∀ᶠ y : M in 𝓝 x, u y ∈ s := huc.continuousAt.preimage_mem_nhds
    (hux ▸ (isOpen_openCube n ρ).mem_nhds h0)
  filter_upwards [h1, Metric.ball_mem_nhds x hρ] with y hy hyx
  have hyx' : dist (y : Rn m) x < ρ := hyx
  have hgu : g (u y) = y := (h.proj_mem_cube y.property le_rfl hyx'.le).2
  have hT : tangentSpaceAt M y = LinearMap.range (A (u y) : Rn n →ₗ[ℝ] Rn m) := by
    rw [← hgu]
    exact h.tangentSpaceAt_eq hy (by rwa [hgu])
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hT ▸ ⟨_, rfl⟩) fun v hv ↦ ?_
  rw [hT] at hv
  obtain ⟨w, rfl⟩ := hv
  change inner ℝ (gradient q y - F y) (A (u y) w) = (0 : ℝ)
  rw [← ContinuousLinearMap.adjoint_inner_left, map_sub]
  have h2 : ContinuousLinearMap.adjoint (A (u y)) (F y) =
      ContinuousLinearMap.adjoint (A (u y)) (gradient q y) := by
    obtain ⟨L, hL⟩ := hN _ hy
    change N (u y) (ContinuousLinearMap.inverse (N (u y))
      (ContinuousLinearMap.adjoint (A (u y)) (gradient q y))) = _
    rw [← hL, ContinuousLinearMap.inverse_equiv]
    exact L.apply_symm_apply _
  rw [h2, sub_self, inner_zero_left]

end RealSampling
