/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.Designs.Basic
public import AlgebraicDesigns.Examples.Hypersurface
public import TauCeti.Analysis.MvPolynomial.Sphere
public import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Lower bounds for spherical designs

The remark after Proposition 2.1: the dimension of the space of polynomials on the sphere and the
bounds of Delsarte, Goethals and Seidel. See `blueprint/M09_Examples.md`.

## Implementation notes

The injectivity of the restriction to the sphere in each degree is
`MvPolynomial.IsHomogeneous.eq_zero_of_sphereEval_eq_zero` of Tau Ceti. The lower bounds use the
results of `Designs/Basic` and `Geometry/Volume`.
-/

open MeasureTheory Metric Set Filter Topology RealSampling
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

/-- The unit sphere `S^d`. -/
private abbrev sph (d : ℕ) : Set (Rn (d + 1)) := sphere 0 1

/-- The restrictions to `S^d` of the homogeneous polynomials of degree `j`. -/
private def homog (d j : ℕ) : Submodule ℝ (sph d → ℝ) :=
  (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℝ j).map (polyFun (sph d))

private theorem mem_homog {d j : ℕ} {f : sph d → ℝ} : f ∈ homog d j ↔
    ∃ p : MvPolynomial (Fin (d + 1)) ℝ, p.IsHomogeneous j ∧ polyFun (sph d) p = f := Iff.rfl

private theorem homog_le_polySpace (d j : ℕ) : homog d j ≤ polySpace (sph d) j := fun _ hf ↦ by
  obtain ⟨p, hp, rfl⟩ := mem_homog.1 hf
  exact mem_polySpace_iff.2 ⟨p, hp.totalDegree_le, rfl⟩

private instance (d j : ℕ) : FiniteDimensional ℝ (homog d j) :=
  Submodule.finiteDimensional_of_le (homog_le_polySpace d j)

/-- The homogeneous polynomials of degree `j` have the parity of `j`. -/
private theorem homog_neg {d j : ℕ} {f : sph d → ℝ} (hf : f ∈ homog d j) (x : sph d) :
    f (-x) = (-1) ^ j * f x := by
  obtain ⟨p, hp, rfl⟩ := mem_homog.1 hf
  have h : (fun i ↦ ((-x : sph d) : Rn (d + 1)) i) =
      (-1 : ℝ) • fun i ↦ (x : Rn (d + 1)) i := by
    funext i
    simp
  rw [polyFun_apply, polyFun_apply, h, hp.eval_smul]

/-- Multiplying by a power of `|x|²`, the degree of a homogeneous polynomial increases by an even
number without changing its values on the sphere. -/
private theorem homog_le_add (d j k : ℕ) : homog d j ≤ homog d (j + 2 * k) := fun f hf ↦ by
  obtain ⟨p, hp, rfl⟩ := mem_homog.1 hf
  set r : MvPolynomial (Fin (d + 1)) ℝ := ∑ i, MvPolynomial.X i ^ 2
  have hr : r.IsHomogeneous 2 := MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦
    MvPolynomial.isHomogeneous_X_pow i 2
  have h1 : polyFun (sph d) r = 1 := by
    funext x
    have hx : ‖(x : Rn (d + 1))‖ = 1 := mem_sphere_zero_iff_norm.1 x.property
    have h2 := EuclideanSpace.real_norm_sq_eq (x : Rn (d + 1))
    rw [hx, one_pow] at h2
    simp [r, polyFun_apply, ← h2]
  refine mem_homog.2 ⟨p * r ^ k, hp.mul (hr.pow k), ?_⟩
  funext x
  have h3 := congrFun h1 x
  rw [polyFun_apply, Pi.one_apply] at h3
  rw [polyFun_apply, polyFun_apply, map_mul, map_pow, h3, one_pow, mul_one]

/-- Restriction to the sphere is injective in each degree, so the dimension of the restrictions is
that of the homogeneous polynomials. -/
private theorem finrank_homog (d j : ℕ) : Module.finrank ℝ (homog d j) = (d + j).choose d := by
  set T := (polyFun (sph d)).domRestrict (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℝ j)
  have hT : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun p hp ↦ Subtype.ext ?_
    refine MvPolynomial.IsHomogeneous.eq_zero_of_sphereEval_eq_zero p.property ?_
    ext x
    simpa [polyFun_apply, T] using congrFun hp x
  have hr : LinearMap.range T = homog d j := LinearMap.range_domRestrict _ _
  rw [← hr, LinearMap.finrank_range_of_inj hT,
    TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin,
    Nat.multichoose_eq, show d + 1 + j - 1 = d + j by omega, Nat.choose_symm_add]

/-- A polynomial of degree at most `s + 1` on the sphere splits into its two parities. -/
private theorem polySpace_le_homog {d s t : ℕ} {V : Submodule ℝ (sph d → ℝ)}
    (h : ∀ j ≤ s, homog d j ≤ V) (ht : t ≤ s) : polySpace (sph d) t ≤ V := fun f hf ↦ by
  obtain ⟨p, hp, rfl⟩ := mem_polySpace_iff.1 hf
  rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
  refine sum_mem fun j hj ↦ h j ?_ (mem_homog.2 ⟨_,
    MvPolynomial.homogeneousComponent_isHomogeneous j p, rfl⟩)
  rw [Finset.mem_range] at hj
  omega

private theorem polySpace_zero_eq (d : ℕ) : polySpace (sph d) 0 = homog d 0 :=
  le_antisymm (polySpace_le_homog (s := 0) (fun j hj ↦ by rw [Nat.le_zero.1 hj]) le_rfl)
    (homog_le_polySpace d 0)

private theorem polySpace_succ_eq (d s : ℕ) :
    polySpace (sph d) (s + 1) = homog d (s + 1) ⊔ homog d s := by
  refine le_antisymm (polySpace_le_homog (s := s + 1) (fun j hj ↦ ?_) le_rfl)
    (sup_le (homog_le_polySpace d _)
      ((homog_le_polySpace d s).trans (polySpace_mono s.le_succ)))
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' (s + 1 - j)
  · refine le_trans ?_ le_sup_left
    rw [show s + 1 = j + 2 * k by omega]
    exact homog_le_add d j k
  · refine le_trans ?_ le_sup_right
    rw [show s = j + 2 * k by omega]
    exact homog_le_add d j k

/-- The two parities are independent. -/
private theorem homog_inf_eq_bot (d s : ℕ) : homog d (s + 1) ⊓ homog d s = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf ↦ funext fun x ↦ ?_
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hf
  have h := (homog_neg h1 x).symm.trans (homog_neg h2 x)
  rw [pow_succ] at h
  have h0 : (-1 : ℝ) ^ s * f x = 0 := by linear_combination (-1 / 2 : ℝ) * h
  exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (by norm_num))

private theorem isSmoothSubmanifold_sphere {d : ℕ} (hd : 0 < d) :
    IsSmoothSubmanifold d (sph d) := by
  rw [sph, sphere_eq_ellipsoid]
  exact (isAlgebraicManifold_ellipsoid hd fun _ ↦ one_pos).isSmoothSubmanifold

/-- The normalized volume of the sphere is invariant under `x ↦ -x`, so the integral of an odd
function vanishes. -/
private theorem integral_eq_zero_of_odd {d : ℕ} {f : sph d → ℝ} (hf : ∀ x, f (-x) = -f x) :
    ∫ x, f x ∂normVol d (sph d) = 0 := by
  let e : sph d ≃ᵢ sph d :=
    { Equiv.neg (sph d) with
      isometry_toFun := Isometry.of_dist_eq fun x y ↦
        dist_neg_neg (x : Rn (d + 1)) (y : Rn (d + 1)) }
  have hv : MeasurePreserving e (vol d (sph d)) (vol d (sph d)) :=
    e.measurePreserving_hausdorffMeasure _
  have hmp : MeasurePreserving e (normVol d (sph d)) (normVol d (sph d)) :=
    hv.smul_measure _
  have h := hmp.integral_comp e.toHomeomorph.measurableEmbedding f
  have he : ∀ x, f (e x) = -f x := hf
  simp only [he, integral_neg] at h
  linarith

/-- The dimension of the space of polynomials of degree at most `s` on the sphere `S^d`,
`d ≥ 1`. -/
theorem dimPoly_sphere {d : ℕ} (hd : 0 < d) (s : ℕ) : dimPoly (sphere (0 : Rn (d + 1)) 1) s =
    (d + s).choose d + (d + s - 1).choose d := by
  change Module.finrank ℝ (polySpace (sph d) s) = _
  cases s with
  | zero =>
    rw [polySpace_zero_eq, finrank_homog, Nat.add_zero, Nat.choose_self,
      Nat.choose_eq_zero_of_lt (Nat.sub_one_lt hd.ne')]
  | succ s =>
    have h := Submodule.finrank_sup_add_finrank_inf_eq (homog d (s + 1)) (homog d s)
    rw [homog_inf_eq_bot, finrank_bot, add_zero, finrank_homog, finrank_homog] at h
    rw [polySpace_succ_eq, h, ← Nat.add_assoc, Nat.add_sub_cancel]

/-- A spherical `2s`-design has at least `binom(d+s, d) + binom(d+s-1, d)` points. -/
theorem le_card_sphere_even {d : ℕ} (hd : 0 < d) {s N : ℕ} {x : Fin N → sphere (0 : Rn (d + 1)) 1}
    (h : IsDesign d (sphere (0 : Rn (d + 1)) 1) (2 * s) x) :
    (d + s).choose d + (d + s - 1).choose d ≤ N := by
  rw [← dimPoly_sphere hd]
  exact h.dimPoly_le (isCompact_sphere _ _) (isSmoothSubmanifold_sphere hd) le_rfl

/-- The space of the restrictions of the homogeneous polynomials of degree `s` has a reproducing
kernel `K`; some point of a design has `K(x_j, x_j)` at least the dimension. -/
private theorem exists_kernel_diag_ge {d : ℕ} (hd : 0 < d) {s t N : ℕ} {x : Fin N → sph d}
    (hst : 2 * s ≤ t) (h : IsDesign d (sph d) t x) :
    ∃ (K : sph d → sph d → ℝ) (j : Fin N), IsKernel (homog d s) (normVol d (sph d)) K ∧
      ((d + s).choose d : ℝ) ≤ K (x j) (x j) := by
  have hne : (sph d).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  have hsm := isSmoothSubmanifold_sphere hd
  have := isProbabilityMeasure_normVol (isCompact_sphere _ _) hne hsm
  have := isOpenPosMeasure_normVol (isCompact_sphere _ _) hne hsm
  have hcont : ∀ f ∈ homog d s, Continuous f := fun f hf ↦ by
    obtain ⟨p, -, rfl⟩ := mem_homog.1 hf
    exact continuous_polyFun p
  have hL : IsL2Space (homog d s) (normVol d (sph d)) :=
    ⟨inferInstance,
      fun f hf ↦ memLp_of_continuous_of_compl isCompact_univ (by simp) (hcont f hf) _,
      fun f hf h0 ↦ ((hcont f hf).ae_eq_iff_eq _ continuous_zero).1 h0⟩
  obtain ⟨K, hK⟩ := exists_isKernel hL
  obtain ⟨e, he⟩ := hL.exists_isONB
  choose q hq hqe using fun i ↦ mem_homog.1 (he.mem i)
  set P : MvPolynomial (Fin (d + 1)) ℝ := ∑ i, q i ^ 2
  have hP : polyFun (sph d) P = fun y ↦ K y y := by
    funext y
    rw [hK.eq_sum he]
    simp only [← hqe, P, polyFun_apply, map_sum, sq, map_mul]
  have hPd : P.totalDegree ≤ t := by
    refine (MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_).trans hst
    exact (MvPolynomial.totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left 2 (hq i).totalDegree_le)
  have hN : N ≠ 0 := by
    rintro rfl
    have h1 := h 1 (by simp)
    simp [polyFun_apply] at h1
  have h1 := h P hPd
  rw [hP, hK.integral_diag hL, finrank_homog, eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.2 hN)]
    at h1
  have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le (s := Finset.univ)
    (f := fun _ : Fin N ↦ ((d + s).choose d : ℝ)) (g := fun i ↦ K (x i) (x i))
    Finset.univ_nonempty (by simpa using h1.le)
  exact ⟨K, j, hK, hj⟩

/-- A design of degree `2s + 1` tested on `(1 + ⟨z, y⟩) Q(y)²`, with `Q` of degree `s`. -/
private theorem design_weighted_sq {d : ℕ} (hd : 0 < d) {s N : ℕ} {x : Fin N → sph d}
    (h : IsDesign d (sph d) (2 * s + 1) x) {Q : sph d → ℝ} (hQ : Q ∈ homog d s) (z : sph d) :
    ∫ y, Q y ^ 2 ∂normVol d (sph d) = (N : ℝ)⁻¹ *
      ∑ i, (1 + inner ℝ (z : Rn (d + 1)) (x i : Rn (d + 1))) * Q (x i) ^ 2 := by
  have hne : (sph d).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  have := isProbabilityMeasure_normVol (isCompact_sphere _ _) hne (isSmoothSubmanifold_sphere hd)
  obtain ⟨q, hq, rfl⟩ := mem_homog.1 hQ
  set l : MvPolynomial (Fin (d + 1)) ℝ :=
    ∑ i, MvPolynomial.C ((z : Rn (d + 1)) i) * MvPolynomial.X i
  have hl : ∀ y : sph d, polyFun (sph d) l y = inner ℝ (z : Rn (d + 1)) (y : Rn (d + 1)) := by
    intro y
    simp [l, polyFun_apply, PiLp.inner_apply, mul_comm]
  have hld : l.totalDegree ≤ 1 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hR : ∀ y, polyFun (sph d) ((1 + l) * q ^ 2) y =
      (1 + inner ℝ (z : Rn (d + 1)) (y : Rn (d + 1))) * polyFun (sph d) q y ^ 2 := fun y ↦ by
    rw [← hl]
    simp [polyFun_apply]
  have hRd : ((1 + l) * q ^ 2).totalDegree ≤ 2 * s + 1 := by
    have h1 : (1 + l).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) hld)
    have h2 : (q ^ 2).totalDegree ≤ 2 * s :=
      (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 hq.totalDegree_le)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have h1 := h _ hRd
  simp only [hR] at h1
  have hQc := continuous_polyFun (M := sph d) q
  have hic : Continuous fun y : sph d ↦ inner ℝ (z : Rn (d + 1)) (y : Rn (d + 1)) :=
    continuous_const.inner continuous_subtypeVal
  have hodd : ∫ y, inner ℝ (z : Rn (d + 1)) (y : Rn (d + 1)) * polyFun (sph d) q y ^ 2
      ∂normVol d (sph d) = 0 := by
    refine integral_eq_zero_of_odd fun y ↦ ?_
    rw [homog_neg hQ, mul_pow, ← pow_mul, mul_comm s, pow_mul, neg_one_sq, one_pow, one_mul,
      coe_neg_sphere, inner_neg_right, neg_mul]
  have hi1 : Integrable (fun y ↦ polyFun (sph d) q y ^ 2) (normVol d (sph d)) :=
    (hQc.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi2 : Integrable (fun y : sph d ↦
      inner ℝ (z : Rn (d + 1)) (y : Rn (d + 1)) * polyFun (sph d) q y ^ 2) (normVol d (sph d)) :=
    (hic.mul (hQc.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [add_mul, one_mul] at h1 ⊢
  rwa [integral_add hi1 hi2, hodd, add_zero] at h1

/-- A spherical `(2s+1)`-design has at least `2 binom(d+s, d)` points. -/
theorem le_card_sphere_odd {d : ℕ} (hd : 0 < d) {s N : ℕ} {x : Fin N → sphere (0 : Rn (d + 1)) 1}
    (h : IsDesign d (sphere (0 : Rn (d + 1)) 1) (2 * s + 1) x) : 2 * (d + s).choose d ≤ N := by
  obtain ⟨K, j, hK, hj⟩ := exists_kernel_diag_ge hd (Nat.le_succ _) h
  have h1 := design_weighted_sq hd h (hK.mem (x j)) (x j)
  rw [← hK.diag_eq] at h1
  set k := K (x j) (x j)
  have hD : (0 : ℝ) < (d + s).choose d := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right d s)
  have hk : 0 < k := hD.trans_le hj
  have hN : (0 : ℝ) < N := by exact_mod_cast j.pos
  have hterm : 2 * k ^ 2 ≤
      ∑ i, (1 + inner ℝ (x j : Rn (d + 1)) (x i : Rn (d + 1))) * K (x j) (x i) ^ 2 := by
    have hnorm : ∀ y : sph d, ‖(y : Rn (d + 1))‖ = 1 := fun y ↦
      mem_sphere_zero_iff_norm.1 y.property
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun i _ ↦ ?_) (Finset.mem_univ j))
    · rw [real_inner_self_eq_norm_sq, hnorm]
      ring
    · refine mul_nonneg ?_ (sq_nonneg _)
      have := (abs_le.1 (abs_real_inner_le_norm (x j : Rn (d + 1)) (x i : Rn (d + 1)))).1
      rw [hnorm, hnorm] at this
      linarith
  rw [eq_inv_mul_iff_mul_eq₀ hN.ne'] at h1
  have h2 : 2 * k ≤ N := le_of_mul_le_mul_right (by linarith) hk
  exact_mod_cast (show (2 : ℝ) * (d + s).choose d ≤ N by linarith)

end AlgebraicDesigns
