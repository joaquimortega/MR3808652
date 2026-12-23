/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.Defs

/-!
# Submanifolds given by equations

A set that is given, near each of its points, by `e` equations with independent differentials is a
smooth submanifold of codimension `e`. See `blueprint/M09_Examples.md`.
-/

open MeasureTheory Metric Set Filter Topology RealSampling
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

variable {n d : ℕ} {M : Set (Rn n)}

/-- A surjective linear map `A : ℝⁿ → ℝᵉ` can be completed by `L : ℝⁿ → ℝᵈ`, `d = n - e`, to a
linear bijection `(A, L)`: take for `L` the orthogonal projection on `ker A`. -/
private theorem exists_prod_bijective {e : ℕ} (hed : e + d = n) (A : Rn n →L[ℝ] Rn e)
    (hA : Function.Surjective A) :
    ∃ L : Rn n →L[ℝ] Rn d, Function.Bijective (A.prod L) := by
  set K : Submodule ℝ (Rn n) := LinearMap.ker (A : Rn n →ₗ[ℝ] Rn e) with hK
  have hKd : Module.finrank ℝ K = d := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (A : Rn n →ₗ[ℝ] Rn e)
    rw [LinearMap.range_eq_top.2 (show Function.Surjective (A : Rn n →ₗ[ℝ] Rn e) from hA),
      finrank_top, ← hK, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h1
    omega
  let ι : K ≃ₗᵢ[ℝ] Rn d :=
    (stdOrthonormalBasis ℝ K).repr.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hKd))
  set L : Rn n →L[ℝ] Rn d :=
    (ι.toContinuousLinearEquiv : K →L[ℝ] Rn d).comp K.orthogonalProjectionOnto
  have hinj : Function.Injective (A.prod L : Rn n →ₗ[ℝ] Rn e × Rn d) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    have hvK : v ∈ K := congr_arg Prod.fst hv
    have h2 : ι (K.orthogonalProjectionOnto v) = 0 := congr_arg Prod.snd hv
    have h3 : K.orthogonalProjectionOnto v = 0 := ι.injective (h2.trans (map_zero ι).symm)
    have h4 := K.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v, hvK⟩
    exact congr_arg Subtype.val (h4.symm.trans h3)
  refine ⟨L, hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin, hed]

/-- Implicit function theorem: a set given locally by `e` smooth equations with surjective
differential is a submanifold of dimension `n - e`. -/
theorem isSmoothSubmanifold_of_equations {e : ℕ} (hed : e + d = n)
    (h : ∀ x ∈ M, ∃ (U : Set (Rn n)) (F : Rn n → Rn e), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ F U ∧
      Function.Surjective (fderiv ℝ F x) ∧ M ∩ U = {y | y ∈ U ∧ F y = 0}) :
    IsSmoothSubmanifold d M := by
  intro x hx
  obtain ⟨U, F, hUo, hxU, hF, hsurj, hMU⟩ := h x hx
  set A : Rn n →L[ℝ] Rn e := fderiv ℝ F x
  obtain ⟨L, hbij⟩ := exists_prod_bijective hed A hsurj
  set Φ : Rn n → Rn e × Rn d := fun y ↦ (F y, L (y - x))
  have hΦsm : ContDiffOn ℝ ∞ Φ U :=
    hF.prodMk (L.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
  have hΦd : ∀ y ∈ U, HasFDerivAt Φ ((fderiv ℝ F y).prod L) y := fun y hy ↦ by
    have hFd : HasFDerivAt F (fderiv ℝ F y) y :=
      ((hF.contDiffAt (hUo.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    exact hFd.prodMk (L.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x))
  set B : Rn n ≃L[ℝ] Rn e × Rn d := ContinuousLinearEquiv.ofBijective (A.prod L)
    (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2)
  have hB : (B : Rn n →L[ℝ] Rn e × Rn d) = A.prod L :=
    ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hΦx : ContDiffAt ℝ ∞ Φ x := hΦsm.contDiffAt (hUo.mem_nhds hxU)
  have hΦdx : HasFDerivAt Φ (B : Rn n →L[ℝ] Rn e × Rn d) x := hB ▸ hΦd x hxU
  set Ψ := hΦx.toOpenPartialHomeomorph Φ hΦdx (by simp)
  have hΨ : (Ψ : Rn n → Rn e × Rn d) = Φ := hΦx.toOpenPartialHomeomorph_coe hΦdx (by simp)
  have hxΨ : x ∈ Ψ.source := hΦx.mem_toOpenPartialHomeomorph_source hΦdx (by simp)
  -- the open set of points of `U` where the derivative is invertible
  set S : Set (Rn n) := U ∩ {y | (fderiv ℝ F y).prod L ∈
    range ((↑) : (Rn n ≃L[ℝ] Rn e × Rn d) → (Rn n →L[ℝ] Rn e × Rn d))}
  have hSo : IsOpen S := by
    have hc : ContinuousOn (fun y ↦ (fderiv ℝ F y).prod L) U :=
      (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn
        ((hF.continuousOn_fderiv_of_isOpen hUo (by simp)).prodMk continuousOn_const)
    exact hc.isOpen_inter_preimage hUo ContinuousLinearEquiv.isOpen
  have hxS : x ∈ S := ⟨hxU, B, hB⟩
  set U' : Set (Rn n) := Ψ.source ∩ S
  have hU'o : IsOpen U' := Ψ.open_source.inter hSo
  set W : Set (Rn e × Rn d) := Ψ.target ∩ Ψ.symm ⁻¹' S
  have hWo : IsOpen W := Ψ.isOpen_inter_preimage_symm hSo
  set V : Set (Rn d) := (fun u ↦ ((0 : Rn e), u)) ⁻¹' W
  have hVo : IsOpen V := hWo.preimage (continuous_const.prodMk continuous_id)
  set g : Rn d → Rn n := fun u ↦ Ψ.symm (0, u)
  have hgV : ContDiffOn ℝ ∞ g V := by
    intro u hu
    have hgS : Ψ.symm (0, u) ∈ S := hu.2
    obtain ⟨C, hC⟩ := hgS.2
    have hsym : ContDiffAt ℝ ∞ Ψ.symm (0, u) := by
      refine Ψ.contDiffAt_symm (f₀' := C) hu.1 ?_ ?_
      · rw [hΨ, hC]
        exact hΦd _ hgS.1
      · rw [hΨ]
        exact hΦsm.contDiffAt (hUo.mem_nhds hgS.1)
    exact (hsym.comp u (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  have hΦg : ∀ u ∈ V, Φ (g u) = (0, u) := fun u hu ↦ by
    have := Ψ.right_inv hu.1
    rwa [hΨ] at this
  have hinv : ∀ u ∈ V, L (g u - x) = u := fun u hu ↦ congr_arg Prod.snd (hΦg u hu)
  refine ⟨U', V, g, fun y ↦ L (y - x), hU'o, ⟨hxΨ, hxS⟩, hVo, hgV, fun u hu ↦ ?_, ?_,
    (L.continuous.comp (continuous_id.sub continuous_const)).continuousOn, hinv⟩
  · have hgd : HasFDerivAt g (fderiv ℝ g u) u :=
      ((hgV.contDiffAt (hVo.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
    have h1 : HasFDerivAt (fun w ↦ L (g w - x)) (L.comp (fderiv ℝ g u)) u :=
      L.hasFDerivAt.comp u (hgd.sub_const x)
    have h2 : HasFDerivAt (fun w ↦ L (g w - x)) (ContinuousLinearMap.id ℝ (Rn d)) u :=
      (hasFDerivAt_id u).congr_of_eventuallyEq (eventually_of_mem (hVo.mem_nhds hu) hinv)
    exact Function.LeftInverse.injective (g := L) fun v ↦ congr($(h1.unique h2) v)
  · ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hgS : g u ∈ S := hu.2
      have hmem : g u ∈ M ∩ U := by
        rw [hMU]
        exact ⟨hgS.1, congr_arg Prod.fst (hΦg u hu)⟩
      exact ⟨hmem.1, Ψ.map_target hu.1, hgS⟩
    · rintro ⟨hyM, hyΨ, hyS⟩
      have hy : y ∈ {z | z ∈ U ∧ F z = 0} := hMU ▸ ⟨hyM, hyS.1⟩
      have hΨy : Ψ y = (0, L (y - x)) := by
        rw [hΨ]
        exact Prod.ext hy.2 rfl
      have hsy : Ψ.symm (0, L (y - x)) = y := by rw [← hΨy, Ψ.left_inv hyΨ]
      refine ⟨L (y - x), ⟨?_, ?_⟩, hsy⟩
      · change (0, L (y - x)) ∈ Ψ.target
        rw [← hΨy]
        exact Ψ.map_source hyΨ
      · rw [mem_preimage, hsy]
        exact hyS

end AlgebraicDesigns
