/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.Algebra.Dimension
public import AlgebraicDesigns.Geometry.Volume
public import RealSampling.Hilbert.Kernel

/-!
# Designs: reproducing kernels and the lower bound

The reproducing kernel of `𝒫_t⁰`, the characterization (1) of the designs, the lower bound of
Proposition 2.1 and the remark on tight designs. See `blueprint/M08_Designs.md`.
-/

open MeasureTheory Metric Set Filter Topology RealSampling
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

variable {n d : ℕ} {ι : Type*} {p : ι → MvPolynomial (Fin n) ℝ} {M : Set (Rn n)}

/-- `𝒫_t(M)` is a space of functions of `L²(μ_M)`. -/
private theorem isL2Space_normVol (hM : IsCompact M) (hne : M.Nonempty)
    (hs : IsSmoothSubmanifold d M) (t : ℕ) : IsL2Space (polySpace M t) (normVol d M) := by
  obtain ⟨κ, hκ, hμ⟩ := exists_normVol_eq_smul hM hne hs
  have h := isL2Space_vol (n := d) hM hs t
  refine ⟨h.finiteDimensional, fun f hf ↦ ?_, fun f hf h0 ↦ h.eq_zero f hf ?_⟩
  · rw [hμ]
    exact (h.memLp f hf).smul_measure ENNReal.coe_ne_top
  · rw [hμ] at h0
    exact (Measure.ae_smul_measure_iff hκ.ne').1 h0

private theorem meanZeroSpace_le (t : ℕ) : meanZeroSpace d M t ≤ polySpace M t :=
  fun _ hf ↦ hf.1

/-- `𝒫_t⁰` is a space of functions of `L²(μ_M)`. -/
theorem isL2Space_meanZeroSpace (hM : IsCompact M) (hne : M.Nonempty)
    (hs : IsSmoothSubmanifold d M) (t : ℕ) : IsL2Space (meanZeroSpace d M t) (normVol d M) :=
  (isL2Space_normVol hM hne hs t).mono (meanZeroSpace_le t)

/-- The inner product of `f ∈ 𝒫_t⁰` with `∑ᵢ K_{xᵢ}` is `∑ᵢ f(xᵢ)`. -/
private theorem integral_mul_sum_kernel {t : ℕ} (hV : IsL2Space (meanZeroSpace d M t) (normVol d M))
    {K : M → M → ℝ} (hK : IsKernel (meanZeroSpace d M t) (normVol d M) K) {N : ℕ}
    (x : Fin N → M) {f : M → ℝ} (hf : f ∈ meanZeroSpace d M t) :
    ∫ y, f y * (∑ i, K (x i)) y ∂normVol d M = ∑ i, f (x i) := by
  simp only [Finset.sum_apply, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ hV.integrable_mul hf (hK.mem (x i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mul_comm (f _)]
  exact hK.reproducing f hf (x i)

/-- A family of points at which all the functions of `𝒫_t⁰` have sum zero is a `t`-design. -/
theorem isDesign_of_sum_eq_zero (hM : IsCompact M) (hne : M.Nonempty)
    (hs : IsSmoothSubmanifold d M) {t N : ℕ} (hN : 1 ≤ N) (x : Fin N → M)
    (h : ∀ f ∈ meanZeroSpace d M t, ∑ i, f (x i) = 0) : IsDesign d M t x := by
  intro P hP
  have := isProbabilityMeasure_normVol hM hne hs
  have hV := isL2Space_normVol hM hne hs t
  set c := ∫ y, polyFun M P y ∂normVol d M with hc
  have hPi : Integrable (polyFun M P) (normVol d M) :=
    (hV.memLp _ (mem_polySpace_iff.2 ⟨P, hP, rfl⟩)).integrable one_le_two
  have hsub : polyFun M (P - MvPolynomial.C c) = fun y ↦ polyFun M P y - c := by
    funext y
    simp [polyFun]
  have hf : (fun y ↦ polyFun M P y - c) ∈ meanZeroSpace d M t := by
    refine ⟨mem_polySpace_iff.2 ⟨_, ?_, hsub⟩, hPi.sub (integrable_const c), ?_⟩
    · refine (MvPolynomial.totalDegree_sub _ _).trans ?_
      simpa using hP
    · rw [integral_sub hPi (integrable_const c), ← hc]
      simp
  have h0 := h _ hf
  rw [Finset.sum_sub_distrib, sub_eq_zero] at h0
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by lia)
  rw [h0]
  simp [hN0]

private theorem dimPoly_empty_eq (k : ℕ) : dimPoly (∅ : Set (Rn n)) k = 0 :=
  Module.finrank_zero_of_subsingleton

/-- A design with `t ≥ 2 s` separates the functions of `𝒫_s(M)`. -/
private theorem eq_zero_of_isDesign (hM : IsCompact M) (hne : M.Nonempty)
    (hs : IsSmoothSubmanifold d M) {s t N : ℕ} (hst : 2 * s ≤ t) {x : Fin N → M}
    (h : IsDesign d M t x) {f : M → ℝ} (hf : f ∈ polySpace M s) (h0 : ∀ i, f (x i) = 0) :
    f = 0 := by
  by_contra hf0
  have hff : f * f ∈ polySpace M t :=
    polySpace_mono (two_mul s ▸ hst) (mul_mem_polySpace hf hf)
  obtain ⟨Q, hQ, hQf⟩ := mem_polySpace_iff.1 hff
  have hint := h Q hQ
  simp only [hQf, Pi.mul_apply, h0, ← sq, zero_pow two_ne_zero, Finset.sum_const_zero,
    mul_zero] at hint
  exact ((isL2Space_normVol hM hne hs s).integral_sq_pos hf hf0).ne' hint

/-- The evaluation of the functions of `𝒫_s(M)` at the points of a family. -/
private def evalAtPoints (s : ℕ) {N : ℕ} (x : Fin N → M) : polySpace M s →ₗ[ℝ] Fin N → ℝ :=
  LinearMap.pi fun i ↦ (LinearMap.proj (x i)).comp (polySpace M s).subtype

private theorem evalAtPoints_injective (hM : IsCompact M) (hne : M.Nonempty)
    (hs : IsSmoothSubmanifold d M) {s t N : ℕ} (hst : 2 * s ≤ t) {x : Fin N → M}
    (h : IsDesign d M t x) : Function.Injective (evalAtPoints s x) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ Subtype.ext ?_
  exact eq_zero_of_isDesign hM hne hs hst h f.property (congrFun hf)

/-- `𝒫_t⁰` with the inner product of `L²(μ_M)` has a unique reproducing kernel. -/
theorem existsUnique_isKernel_meanZeroSpace (hM : IsCompact M) (hne : M.Nonempty)
    (hs : IsSmoothSubmanifold d M) (t : ℕ) :
    ∃! K : M → M → ℝ, IsKernel (meanZeroSpace d M t) (normVol d M) K := by
  have hV := isL2Space_meanZeroSpace hM hne hs t
  obtain ⟨K, hK⟩ := exists_isKernel hV
  exact ⟨K, hK, fun K' hK' ↦ hK'.unique hV hK⟩

/-- **(1)**: the points `x₁, …, x_N` are a `t`-design if and only if `∑ᵢ K_{xᵢ} = 0`. -/
theorem isDesign_iff_sum_kernel_eq_zero (hM : IsCompact M) (hne : M.Nonempty)
    (hs : IsSmoothSubmanifold d M) {t N : ℕ} (hN : 1 ≤ N) {K : M → M → ℝ}
    (hK : IsKernel (meanZeroSpace d M t) (normVol d M) K) (x : Fin N → M) :
    IsDesign d M t x ↔ ∑ i, K (x i) = 0 := by
  have hV := isL2Space_meanZeroSpace hM hne hs t
  have hS : ∑ i, K (x i) ∈ meanZeroSpace d M t := Submodule.sum_mem _ fun i _ ↦ hK.mem (x i)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra h0
    have hsum : ∑ i, (∑ j, K (x j)) (x i) = 0 := by
      obtain ⟨P, hP, hPS⟩ := mem_polySpace_iff.1 hS.1
      have h1 := h P hP
      rw [hPS, hS.2.2, eq_comm, mul_eq_zero] at h1
      exact h1.resolve_left (inv_ne_zero (Nat.cast_ne_zero.2 (by lia)))
    refine (hV.integral_sq_pos hS h0).ne' ?_
    simp only [sq]
    rw [integral_mul_sum_kernel hV hK x hS, hsum]
  · refine isDesign_of_sum_eq_zero hM hne hs hN x fun f hf ↦ ?_
    rw [← integral_mul_sum_kernel hV hK x hf, h]
    simp

/-- The bound in the proof of Proposition 2.1: a `t`-design has at least `dim 𝒫_s(M)` points if
`2 s ≤ t`. -/
theorem IsDesign.dimPoly_le (hM : IsCompact M) (hs : IsSmoothSubmanifold d M) {s t N : ℕ}
    (hst : 2 * s ≤ t) {x : Fin N → M} (h : IsDesign d M t x) : dimPoly M s ≤ N := by
  rcases M.eq_empty_or_nonempty with rfl | hne
  · simp [dimPoly_empty_eq]
  have h' := LinearMap.finrank_le_finrank_of_injective (evalAtPoints_injective hM hne hs hst h)
  rwa [Module.finrank_fin_fun] at h'

/-- **Proposition 2.1.** The number of points of a `t`-design is at least `c t^d`. -/
theorem proposition2_1 (hM : IsCompact M) (hne : M.Nonempty) (hs : IsSmoothSubmanifold d M) :
    ∃ c : ℝ, 0 < c ∧ ∀ (t N : ℕ) (x : Fin N → M), IsDesign d M t x → c * (t : ℝ) ^ d ≤ N := by
  refine ⟨((2 : ℝ) ^ d * d.factorial)⁻¹, by positivity, fun t N x h ↦ ?_⟩
  have h1 : ((t / 2 + d).choose d : ℝ) ≤ N := by
    exact_mod_cast (choose_le_dimPoly hs hne (t / 2)).trans
      (h.dimPoly_le hM hs (Nat.mul_div_le t 2))
  have h2 : (t : ℝ) / 2 ≤ ((t / 2 : ℕ) : ℝ) + 1 := by
    have : (t : ℝ) ≤ 2 * ((t / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show t ≤ 2 * (t / 2) + 1 by lia)
    linarith
  calc ((2 : ℝ) ^ d * d.factorial)⁻¹ * (t : ℝ) ^ d = ((t : ℝ) / 2) ^ d / d.factorial := by
        rw [div_pow]
        field_simp
    _ ≤ (((t / 2 : ℕ) : ℝ) + 1) ^ d / d.factorial := by gcongr
    _ ≤ N := (add_one_pow_div_factorial_le_choose d (t / 2)).trans h1

/-- At the points of a tight design the kernels are `N` times the identity matrix. -/
private theorem kernel_apply_points (hM : IsCompact M) (hne : M.Nonempty)
    (hs : IsSmoothSubmanifold d M) {s N : ℕ} {x : Fin N → M} (h : IsDesign d M (2 * s) x)
    (hN : N = dimPoly M s) {K : M → M → ℝ} (hK : IsKernel (polySpace M s) (normVol d M) K)
    (j l : Fin N) : K (x j) (x l) = if j = l then (N : ℝ) else 0 := by
  have hsurj : Function.Surjective (evalAtPoints s x) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1
      (evalAtPoints_injective hM hne hs le_rfl h)
    rw [Module.finrank_fin_fun, hN, dimPoly]
  obtain ⟨f, hf⟩ := hsurj (Pi.single l 1)
  have hfx : ∀ i, (f : M → ℝ) (x i) = if i = l then 1 else 0 := fun i ↦ by
    have := congrFun hf i
    rwa [Pi.single_apply] at this
  have hmul : K (x j) * (f : M → ℝ) ∈ polySpace M (2 * s) :=
    two_mul s ▸ mul_mem_polySpace (hK.mem (x j)) f.property
  obtain ⟨Q, hQ, hQf⟩ := mem_polySpace_iff.1 hmul
  have h1 := h Q hQ
  simp only [hQf, Pi.mul_apply] at h1
  rw [hK.reproducing f f.property (x j), hfx] at h1
  simp only [hfx, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h1
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; exact l.elim0).ne'
  rw [eq_inv_mul_iff_mul_eq₀ hN0] at h1
  rw [← h1]
  split_ifs <;> simp

/-- **Remark on tight designs**: if a `2s`-design has `N = dim 𝒫_s(M)` points, the kernels
of `𝒫_s(M)` at the points of the design are an orthogonal basis of `𝒫_s(M)`, and
`K_s(x_j, x_j) = N`. -/
theorem IsDesign.tight (hM : IsCompact M) (hs : IsSmoothSubmanifold d M) {s N : ℕ}
    {x : Fin N → M} (h : IsDesign d M (2 * s) x) (hN : N = dimPoly M s) {K : M → M → ℝ}
    (hK : IsKernel (polySpace M s) (normVol d M) K) :
    (∀ i j, ∫ y, K (x i) y * K (x j) y ∂normVol d M = if i = j then (N : ℝ) else 0) ∧
      (∀ j, K (x j) (x j) = N) ∧ LinearIndependent ℝ (fun j ↦ K (x j)) ∧
        Submodule.span ℝ (range fun j ↦ K (x j)) = polySpace M s := by
  rcases M.eq_empty_or_nonempty with rfl | hne
  · have h0 : N = 0 := by rw [hN, dimPoly_empty_eq]
    subst h0
    have hbot : polySpace (∅ : Set (Rn n)) s = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun f _ ↦ Subsingleton.elim _ _
    exact ⟨fun i ↦ i.elim0, fun j ↦ j.elim0, linearIndependent_empty_type, by simp [hbot]⟩
  have hdual := kernel_apply_points hM hne hs h hN hK
  have hli : LinearIndependent ℝ (fun j ↦ K (x j)) := by
    refine Fintype.linearIndependent_iff.2 fun g hg l ↦ ?_
    have h1 := congrFun hg (x l)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_ne_zero fun h0 ↦ by
      subst h0; exact l.elim0).ne'
    simpa [Finset.sum_apply, hdual, hN0] using h1
  refine ⟨fun i j ↦ ?_, fun j ↦ by simp [hdual], hli, ?_⟩
  · rw [hK.reproducing _ (hK.mem (x j)) (x i), hdual]
    simp only [eq_comm]
  · have := (isL2Space_normVol hM hne hs s).finiteDimensional
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.2 (range_subset_iff.2 fun j ↦ hK.mem (x j))) ?_
    rw [finrank_span_eq_card hli, Fintype.card_fin, hN, dimPoly]

/-- **The converse of Theorem 2.2** (remark after the theorem), corrected: if a compact submanifold
has `t`-designs with `O(t^d)` points for all `t`, it is contained in an algebraic set of the same
dimension. -/
theorem hasAlgebraicDimLE_of_isDesign (hM : IsCompact M) (hs : IsSmoothSubmanifold d M) {C : ℝ}
    (h : ∀ t : ℕ, 1 ≤ t → ∃ (N : ℕ) (x : Fin N → M), (N : ℝ) ≤ C * (t : ℝ) ^ d ∧ IsDesign d M t x) :
    HasAlgebraicDimLE d M := by
  refine hasAlgebraicDimLE_iff.2 ⟨C * 2 ^ d, fun s hs1 ↦ ?_⟩
  obtain ⟨N, x, hN, hx⟩ := h (2 * s) (by lia)
  calc (dimPoly M s : ℝ) ≤ N := by exact_mod_cast hx.dimPoly_le hM hs le_rfl
    _ ≤ C * ((2 * s : ℕ) : ℝ) ^ d := hN
    _ = C * 2 ^ d * (s : ℝ) ^ d := by
      push_cast
      rw [mul_pow, mul_assoc]

end AlgebraicDesigns
