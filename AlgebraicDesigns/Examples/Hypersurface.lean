/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.Geometry.Implicit
public import AlgebraicDesigns.Designs.Main
public import RealSampling.Examples.Oval

/-!
# Hypersurfaces: ellipsoids, spheres and an oval

The ellipsoids (the introduction of the paper mentions the ellipses), the spheres, and the bounded
component of the curve `y² = x³ - x`, which has `t`-designs with `O(t)` points but is not the set
of zeros of polynomials. See `blueprint/M09_Examples.md`.

## Implementation notes

The gradient of the equation of the ellipsoid does not vanish because its derivative in the radial
direction at a point of the ellipsoid equals `2`; the same vector gives the surjectivity needed for
the implicit function theorem.
-/

open MeasureTheory Metric Set Filter Topology RealSampling
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

/-- The ellipsoid with semiaxes `a i` in `ℝ^{d+1}`. -/
def ellipsoid {d : ℕ} (a : Fin (d + 1) → ℝ) : Set (Rn (d + 1)) := {x | ∑ i, (x i / a i) ^ 2 = 1}

/-- The equation of the ellipsoid. -/
def ellipsoidPoly {d : ℕ} (a : Fin (d + 1) → ℝ) : MvPolynomial (Fin (d + 1)) ℝ :=
  ∑ i, (MvPolynomial.C (a i)⁻¹ * MvPolynomial.X i) ^ 2 - 1

/-- The unit sphere is an ellipsoid. -/
theorem sphere_eq_ellipsoid (d : ℕ) :
    sphere (0 : Rn (d + 1)) 1 = ellipsoid fun _ : Fin (d + 1) ↦ (1 : ℝ) := by
  ext x
  simp [ellipsoid, EuclideanSpace.norm_eq]

/-- An ellipsoid is the set of the zeros of its equation. -/
theorem ellipsoid_eq_zeroSet {d : ℕ} (a : Fin (d + 1) → ℝ) :
    ellipsoid a = zeroSet fun _ : Unit ↦ ellipsoidPoly a := by
  ext x
  simp [ellipsoid, zeroSet, ellipsoidPoly, sub_eq_zero, div_eq_inv_mul]

private theorem evalAt_ellipsoidPoly {d : ℕ} (a : Fin (d + 1) → ℝ) :
    evalAt (ellipsoidPoly a) = fun y : Rn (d + 1) ↦ ∑ i, ((a i)⁻¹ * y i) ^ 2 - 1 := by
  funext y
  simp [ellipsoidPoly]

/-- The derivative of the equation of the ellipsoid. -/
private theorem hasFDerivAt_ellipsoidPoly {d : ℕ} (a : Fin (d + 1) → ℝ) (x : Rn (d + 1)) :
    HasFDerivAt (evalAt (ellipsoidPoly a))
      (∑ i, (2 * ((a i)⁻¹ * x i)) • ((a i)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) i)) x := by
  rw [evalAt_ellipsoidPoly]
  refine (HasFDerivAt.fun_sum fun i _ ↦ ?_).sub_const 1
  have h1 : HasFDerivAt (fun y : Rn (d + 1) ↦ (a i)⁻¹ * y i)
      ((a i)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.const_mul _
  simpa using h1.pow 2

/-- The equation of the ellipsoid has nonzero derivative at the points of the ellipsoid. -/
private theorem fderiv_ellipsoidPoly_ne {d : ℕ} {a : Fin (d + 1) → ℝ} {x : Rn (d + 1)}
    (hx : x ∈ ellipsoid a) : fderiv ℝ (evalAt (ellipsoidPoly a)) x x ≠ 0 := by
  have h : fderiv ℝ (evalAt (ellipsoidPoly a)) x x = 2 := by
    have hsum : ∑ i, ((a i)⁻¹ * x i) ^ 2 = 1 := by
      simpa [ellipsoid, div_eq_inv_mul] using hx
    rw [(hasFDerivAt_ellipsoidPoly a x).fderiv]
    simp only [_root_.sum_apply, _root_.smul_apply, PiLp.proj_apply, smul_eq_mul]
    calc _ = ∑ i, 2 * ((a i)⁻¹ * x i) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 2 := by rw [← Finset.mul_sum, hsum, mul_one]
  rw [h]
  norm_num

/-- If the derivative of `f` does not vanish, neither does the span of the gradient, which has
dimension one. -/
private theorem finrank_span_gradient {n : ℕ} {f : Rn n → ℝ} {x v : Rn n}
    (h : fderiv ℝ f x v ≠ 0) :
    Module.finrank ℝ (Submodule.span ℝ (range fun _ : Unit ↦ gradient f x)) = 1 := by
  rw [range_const]
  refine finrank_span_singleton fun h0 ↦ h ?_
  rw [gradient, LinearIsometryEquiv.map_eq_zero_iff] at h0
  rw [h0, _root_.zero_apply]

private theorem isCompact_ellipsoid {d : ℕ} {a : Fin (d + 1) → ℝ} (ha : ∀ i, 0 < a i) :
    IsCompact (ellipsoid a) := by
  have hc : ∀ i : Fin (d + 1), Continuous fun x : Rn (d + 1) ↦ x i := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact isClosed_eq (continuous_finsetSum _ fun i _ ↦ ((hc i).div_const _).pow 2)
      continuous_const
  refine (Metric.isBounded_closedBall (x := (0 : Rn (d + 1))) (r := √(∑ i, a i ^ 2))).subset
    fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i hi ↦ ?_)
  have h1 : (x i / a i) ^ 2 ≤ 1 := by
    have hx' : ∑ j, (x j / a j) ^ 2 = 1 := hx
    exact hx' ▸ Finset.single_le_sum (f := fun j ↦ (x j / a j) ^ 2) (fun j _ ↦ sq_nonneg _) hi
  rw [div_pow, div_le_one (pow_pos (ha i) 2)] at h1
  simpa using h1

private theorem isConnected_ellipsoid {d : ℕ} (hd : 0 < d) {a : Fin (d + 1) → ℝ}
    (ha : ∀ i, 0 < a i) : IsConnected (ellipsoid a) := by
  let T : Rn (d + 1) → Rn (d + 1) := fun y ↦ WithLp.toLp 2 fun i ↦ a i * y i
  have hT : Continuous T := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    exact continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have himg : ellipsoid a = T '' sphere (0 : Rn (d + 1)) 1 := by
    rw [sphere_eq_ellipsoid]
    ext x
    constructor
    · intro hx
      refine ⟨WithLp.toLp 2 fun i ↦ x i / a i, by simpa [ellipsoid] using hx, ?_⟩
      ext i
      simp [T, mul_div_cancel₀ _ (ha i).ne']
    · rintro ⟨y, hy, rfl⟩
      simpa [ellipsoid, T, mul_div_cancel_left₀ _ (ha _).ne'] using hy
  rw [himg]
  have hrank : 1 < Module.rank ℝ (Rn (d + 1)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.lt_add_of_pos_left hd
  exact (isConnected_sphere hrank 0 zero_le_one).image T hT.continuousOn

private theorem isSmoothSubmanifold_ellipsoid {d : ℕ} (a : Fin (d + 1) → ℝ) :
    IsSmoothSubmanifold d (ellipsoid a) := by
  refine isSmoothSubmanifold_of_equations (e := 1) (add_comm 1 d) fun x hx ↦ ?_
  set f := evalAt (ellipsoidPoly a)
  let L : ℝ →L[ℝ] Rn 1 := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
  have hf : ContDiff ℝ ∞ f := by
    rw [show f = _ from evalAt_ellipsoidPoly a]
    exact (ContDiff.sum fun i _ ↦ (contDiff_const.mul
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).pow 2).sub contDiff_const
  have hL : ∀ t : ℝ, L t 0 = t := fun t ↦ by simp [L]
  refine ⟨univ, fun y ↦ L (f y), isOpen_univ, mem_univ _, (L.contDiff.comp hf).contDiffOn,
    fun z ↦ ?_, ?_⟩
  · have hD : HasFDerivAt (fun y ↦ L (f y)) (L.comp (fderiv ℝ f x)) x :=
      L.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt
    refine ⟨(z 0 / fderiv ℝ f x x) • x, ?_⟩
    rw [hD.fderiv, ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul,
      div_mul_cancel₀ _ (fderiv_ellipsoidPoly_ne hx)]
    ext j
    rw [Subsingleton.elim j 0, hL]
  · rw [inter_univ, ellipsoid_eq_zeroSet a]
    ext y
    simp only [zeroSet, mem_ofPred_eq, forall_const, mem_univ, true_and]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [show f y = 0 from h, map_zero]
    · change f y = 0
      rw [← hL (f y), h, PiLp.zero_apply]

/-- An ellipsoid of dimension `d ≥ 1` is an algebraic manifold. -/
theorem isAlgebraicManifold_ellipsoid {d : ℕ} (hd : 0 < d) {a : Fin (d + 1) → ℝ}
    (ha : ∀ i, 0 < a i) :
    IsAlgebraicManifold d (fun _ : Unit ↦ ellipsoidPoly a) (ellipsoid a) where
  isCompact := isCompact_ellipsoid ha
  isConnected := isConnected_ellipsoid hd ha
  isSmoothSubmanifold := isSmoothSubmanifold_ellipsoid a
  subset_zeroSet := (ellipsoid_eq_zeroSet a).subset
  finrank_normal x hx := by
    rw [finrank_span_gradient (fderiv_ellipsoidPoly_ne hx), add_comm]

/-- An ellipsoid of dimension `d ≥ 1` has `t`-designs of `N` points for all `N ≥ C t^d`, and
this is the right order: a `t`-design has at least `c t^d` points. For `d = 1` these are the
Chebyshev-type quadrature formulas on the ellipses mentioned in the introduction. -/
theorem exists_isDesign_ellipsoid {d : ℕ} (hd : 0 < d) {a : Fin (d + 1) → ℝ} (ha : ∀ i, 0 < a i) :
    (∃ C : ℝ, 0 < C ∧ ∀ t N : ℕ, 1 ≤ N → C * (t : ℝ) ^ d ≤ N →
      ∃ x : Fin N → ellipsoid a, IsDesign d (ellipsoid a) t x) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ (t N : ℕ) (x : Fin N → ellipsoid a),
      IsDesign d (ellipsoid a) t x → c * (t : ℝ) ^ d ≤ N := by
  have hM := isAlgebraicManifold_ellipsoid hd ha
  exact ⟨theorem2_2 hM,
    proposition2_1 hM.isCompact hM.isConnected.nonempty hM.isSmoothSubmanifold⟩

/-- **The conjecture of Korevaar and Meyers** (theorem of Bondarenko, Radchenko and Viazovska,
reference [6]): there are spherical `t`-designs of `N` points for all `N ≥ C t^d`. -/
theorem exists_isDesign_sphere {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ t N : ℕ, 1 ≤ N → C * (t : ℝ) ^ d ≤ N →
      ∃ x : Fin N → sphere (0 : Rn (d + 1)) 1, IsDesign d (sphere (0 : Rn (d + 1)) 1) t x := by
  rw [sphere_eq_ellipsoid]
  exact (exists_isDesign_ellipsoid hd fun _ ↦ one_pos).1

/-- The equation of the cubic. -/
private def ovalPoly : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0

private theorem evalAt_ovalPoly (y : Rn 2) : evalAt ovalPoly y = y 1 ^ 2 - y 0 ^ 3 + y 0 := by
  simp [ovalPoly]

private theorem exists_fderiv_ovalPoly_ne {x : Rn 2} (hx : x ∈ oval) :
    ∃ v, fderiv ℝ (evalAt ovalPoly) x v ≠ 0 := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
  have hD := ((h1.pow 2).sub (h0.pow 3)).add h0
  have hD' := (hD.congr_of_eventuallyEq (f₁ := evalAt ovalPoly)
    (Eventually.of_forall fun y ↦ evalAt_ovalPoly y)).fderiv
  by_cases hy : x 1 = 0
  · refine ⟨EuclideanSpace.single 0 1, ?_⟩
    have h2 : x 0 * ((x 0 - 1) * (x 0 + 1)) = 0 := by
      have := hx.1
      rw [hy] at this
      linear_combination -this
    have h3 : 1 - 3 * x 0 ^ 2 ≠ 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · rw [h]
        norm_num
      rcases mul_eq_zero.1 h with h' | h
      · linarith [hx.2, h']
      · rw [show x 0 = -1 by linarith]
        norm_num
    rw [hD']
    simpa [neg_add_eq_sub] using h3
  · refine ⟨EuclideanSpace.single 1 1, ?_⟩
    rw [hD']
    simpa using hy

/-- The graph of `±√(x³ - x)` over `[-1, 0]`. -/
private def ovalArc (s : ℝ) (t : ℝ) : Rn 2 := !₂[t, s * √(t ^ 3 - t)]

private theorem continuous_ovalArc (s : ℝ) : Continuous (ovalArc s) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_id
  · exact continuous_const.mul ((continuous_pow 3).sub continuous_id).sqrt

private theorem cubic_nonneg {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 0) : 0 ≤ t ^ 3 - t := by
  have : 0 ≤ -t * ((1 - t) * (1 + t)) :=
    mul_nonneg (by linarith [ht.2]) (mul_nonneg (by linarith [ht.2]) (by linarith [ht.1]))
  linear_combination this

private theorem ovalArc_mem {s t : ℝ} (hs : s ^ 2 = 1) (ht : t ∈ Icc (-1 : ℝ) 0) :
    ovalArc s t ∈ oval := by
  refine ⟨?_, by simpa [ovalArc] using ht.2⟩
  simp [ovalArc, mul_pow, hs, Real.sq_sqrt (cubic_nonneg ht)]

private theorem oval_eq_union :
    oval = ovalArc 1 '' Icc (-1 : ℝ) 0 ∪ ovalArc (-1) '' Icc (-1 : ℝ) 0 := by
  ext x
  constructor
  swap
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> exact ovalArc_mem (by norm_num) ht
  intro hx
  have h1 : -1 ≤ x 0 := by
    by_contra! h
    have : 0 < -x 0 * ((-1 - x 0) * (1 - x 0)) :=
      mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
    have : -x 0 * ((-1 - x 0) * (1 - x 0)) = -(x 0 ^ 3 - x 0) := by ring
    linarith [hx.1, sq_nonneg (x 1)]
  have ht : x 0 ∈ Icc (-1 : ℝ) 0 := ⟨h1, hx.2⟩
  have hsq : √(x 0 ^ 3 - x 0) = |x 1| := by rw [← hx.1, Real.sqrt_sq_eq_abs]
  have key : ∀ s : ℝ, s * |x 1| = x 1 → ovalArc s (x 0) = x := by
    intro s hs
    ext i
    fin_cases i
    · simp [ovalArc]
    · simp [ovalArc, hsq, hs]
  rcases le_total 0 (x 1) with h | h
  · exact Or.inl ⟨x 0, ht, key 1 (by rw [one_mul, abs_of_nonneg h])⟩
  · exact Or.inr ⟨x 0, ht, key (-1) (by rw [abs_of_nonpos h]; ring)⟩

private theorem isConnected_oval : IsConnected oval := by
  have h : ∀ s, IsConnected (ovalArc s '' Icc (-1 : ℝ) 0) := fun s ↦
    (isConnected_Icc (by norm_num)).image _ (continuous_ovalArc s).continuousOn
  have h0 : ∀ s, ovalArc s (-1) = !₂[-1, 0] := fun s ↦ by
    norm_num [ovalArc]
  rw [oval_eq_union]
  have hm : (-1 : ℝ) ∈ Icc (-1 : ℝ) 0 := by norm_num
  exact (h 1).union ⟨_, ⟨-1, hm, h0 1⟩, ⟨-1, hm, h0 (-1)⟩⟩ (h (-1))

private theorem isAlgebraicManifold_oval :
    IsAlgebraicManifold 1 (fun _ : Unit ↦ ovalPoly) oval where
  isCompact := isCompact_oval
  isConnected := isConnected_oval
  isSmoothSubmanifold := isSmoothSubmanifold_oval
  subset_zeroSet x hx _ := by
    rw [evalAt_ovalPoly, hx.1]
    ring
  finrank_normal x hx := by
    obtain ⟨v, hv⟩ := exists_fderiv_ovalPoly_ne hx
    rw [finrank_span_gradient hv]

/-- **The converse of Theorem 2.2 as stated in the paper is false**: the bounded component of the
curve `y² = x³ - x` has `t`-designs of `N` points for all `N ≥ C t`, but it is not cut out by
polynomial equations. -/
theorem exists_isDesign_oval :
    (∃ C : ℝ, 0 < C ∧ ∀ t N : ℕ, 1 ≤ N → C * (t : ℝ) ≤ N →
      ∃ x : Fin N → oval, IsDesign 1 oval t x) ∧ ¬ IsAlgebraicSet oval := by
  refine ⟨?_, not_isAlgebraicSet_oval⟩
  obtain ⟨C, hC, h⟩ := theorem2_2 isAlgebraicManifold_oval
  exact ⟨C, hC, fun t N hN hle ↦ h t N hN (by rwa [pow_one])⟩

end AlgebraicDesigns
