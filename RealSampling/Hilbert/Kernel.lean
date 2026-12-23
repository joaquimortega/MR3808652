/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Defs

/-!
# Finite-dimensional spaces with a reproducing kernel

Elementary theory of the reproducing kernel of a finite-dimensional space `V` of functions in
`L²(ν)`: it is built from an orthonormal basis, it is unique and symmetric, `K(x, x)` is extremal
and its integral is `dim V`. Then the canonical dual frame and the dual basis of a Riesz sequence,
used in the transport estimates of Berman and Ortega-Cerdà, *Sampling of real multivariate
polynomials and pluripotential theory* (Sections 1 and 3). See `blueprint/M02_Kernel.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {X : Type*} [MeasurableSpace X]

/-- `V` is a finite-dimensional space of functions which is a subspace of `L²(ν)`: a function of
`V` that vanishes almost everywhere is zero. -/
structure IsL2Space (V : Submodule ℝ (X → ℝ)) (ν : Measure X) : Prop where
  finiteDimensional : FiniteDimensional ℝ V
  memLp : ∀ f ∈ V, MemLp f 2 ν
  eq_zero : ∀ f ∈ V, f =ᵐ[ν] 0 → f = 0

/-- A continuous function is in `Lᵖ` of a finite measure with compact support. -/
theorem memLp_of_continuous_of_compl {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {S : Set X} (hS : IsCompact S) (hS0 : ν Sᶜ = 0) {f : X → ℝ} (hf : Continuous f)
    (p : ℝ≥0∞) : MemLp f p ν := by
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [mem_ae_iff.2 hS0] with x hx
  exact hC x hx

/-- A continuous function is integrable for a finite measure with compact support. -/
theorem integrable_of_continuous_of_compl {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {S : Set X} (hS : IsCompact S) (hS0 : ν Sᶜ = 0) {f : X → ℝ} (hf : Continuous f) :
    Integrable f ν :=
  memLp_one_iff_integrable.1 (memLp_of_continuous_of_compl hS hS0 hf 1)

variable {V W : Submodule ℝ (X → ℝ)} {ν ν' : Measure X} {K K' : X → X → ℝ}

/-- The product of two functions of `V` is integrable. -/
theorem IsL2Space.integrable_mul (hV : IsL2Space V ν) {f g : X → ℝ} (hf : f ∈ V) (hg : g ∈ V) :
    Integrable (fun x ↦ f x * g x) ν :=
  (hV.memLp f hf).integrable_mul (hV.memLp g hg)

/-- A subspace of a subspace of `L²(ν)` is a subspace of `L²(ν)`. -/
theorem IsL2Space.mono (hW : IsL2Space W ν) (h : V ≤ W) : IsL2Space V ν := by
  have := hW.finiteDimensional
  exact ⟨Submodule.finiteDimensional_of_le h, fun f hf ↦ hW.memLp f (h hf),
    fun f hf ↦ hW.eq_zero f (h hf)⟩

/-- The norm of a nonzero function of `V` is positive. -/
theorem IsL2Space.integral_sq_pos (hV : IsL2Space V ν) {f : X → ℝ} (hf : f ∈ V) (h0 : f ≠ 0) :
    0 < ∫ x, f x ^ 2 ∂ν := by
  refine (integral_nonneg fun x ↦ sq_nonneg (f x)).lt_of_ne fun h ↦ h0 (hV.eq_zero f hf ?_)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (f x))
    (hV.memLp f hf).integrable_sq).1 h.symm
  filter_upwards [hae] with x hx
  exact pow_eq_zero_iff two_ne_zero |>.1 hx

/-- An orthonormal basis of `V`, as a family of functions. -/
structure IsONB (V : Submodule ℝ (X → ℝ)) (ν : Measure X) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → X → ℝ) : Prop where
  mem : ∀ i, e i ∈ V
  integral_mul : ∀ i j, ∫ x, e i x * e j x ∂ν = if i = j then 1 else 0
  span : ∀ f ∈ V, ∀ x, f x = ∑ i, (∫ y, f y * e i y ∂ν) * e i x

/-- The linear map that sends a function of `V` to its class in `L²(ν)`. -/
private def IsL2Space.toLpMap (hV : IsL2Space V ν) : V →ₗ[ℝ] Lp ℝ 2 ν where
  toFun f := (hV.memLp f f.property).toLp f
  map_add' f g := MemLp.toLp_add (hV.memLp f f.property) (hV.memLp g g.property)
  map_smul' c f := MemLp.toLp_const_smul c (hV.memLp f f.property)

private theorem IsL2Space.toLpMap_injective (hV : IsL2Space V ν) :
    Function.Injective hV.toLpMap := by
  intro f g h
  have hae := (MemLp.toLp_eq_toLp_iff (hV.memLp f f.property) (hV.memLp g g.property)).1 h
  refine Subtype.ext (sub_eq_zero.1 (hV.eq_zero _ (V.sub_mem f.property g.property) ?_))
  filter_upwards [hae] with x hx
  simp [hx]

/-- The inner product space of the classes in `L²(ν)` of the functions of `V`. -/
private abbrev IsL2Space.Model (hV : IsL2Space V ν) : Submodule ℝ (Lp ℝ 2 ν) :=
  LinearMap.range hV.toLpMap

/-- `V` is linearly isomorphic to its image in `L²(ν)`. -/
private def IsL2Space.model (hV : IsL2Space V ν) : V ≃ₗ[ℝ] hV.Model :=
  LinearEquiv.ofInjective hV.toLpMap hV.toLpMap_injective

private theorem IsL2Space.finiteDimensional_model (hV : IsL2Space V ν) :
    FiniteDimensional ℝ hV.Model :=
  have := hV.finiteDimensional
  hV.model.finiteDimensional

private theorem inner_toLp {f g : X → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp [hx, hy, mul_comm]

private theorem IsL2Space.inner_model (hV : IsL2Space V ν) (f g : V) :
    inner ℝ (hV.model f) (hV.model g) = ∫ x, (f : X → ℝ) x * (g : X → ℝ) x ∂ν :=
  inner_toLp (hV.memLp f f.property) (hV.memLp g g.property)

private theorem IsL2Space.inner_model_symm (hV : IsL2Space V ν) (F G : hV.Model) :
    inner ℝ F G = ∫ x, (hV.model.symm F : X → ℝ) x * (hV.model.symm G : X → ℝ) x ∂ν := by
  rw [← hV.inner_model, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

private theorem IsL2Space.norm_sq_model (hV : IsL2Space V ν) (F : hV.Model) :
    ‖F‖ ^ 2 = ∫ x, (hV.model.symm F : X → ℝ) x ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, hV.inner_model_symm]
  simp only [sq]

/-- An orthonormal basis of the model space gives an orthonormal basis of `V`. -/
private theorem IsL2Space.isONB_model (hV : IsL2Space V ν) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : OrthonormalBasis ι ℝ hV.Model) :
    IsONB V ν (fun i ↦ (hV.model.symm (b i) : X → ℝ)) where
  mem i := (hV.model.symm (b i)).property
  integral_mul i j := by
    rw [← hV.inner_model_symm, orthonormal_iff_ite.1 b.orthonormal]
  span f hf x := by
    have h := congrArg hV.model.symm (b.sum_repr' (hV.model ⟨f, hf⟩))
    rw [map_sum, LinearEquiv.symm_apply_apply] at h
    have h' := congrFun (congrArg Subtype.val h) x
    simp only [map_smul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at h'
    rw [← h']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm, hV.inner_model_symm, LinearEquiv.symm_apply_apply]

/-- `V` has an orthonormal basis with `dim V` elements. -/
theorem IsL2Space.exists_isONB (hV : IsL2Space V ν) :
    ∃ e : Fin (Module.finrank ℝ V) → X → ℝ, IsONB V ν e := by
  have := hV.finiteDimensional_model
  have hn : Module.finrank ℝ hV.Model = Module.finrank ℝ V := hV.model.finrank_eq.symm
  exact ⟨_, hV.isONB_model ((stdOrthonormalBasis ℝ hV.Model).reindex (finCongr hn))⟩

/-- An orthonormal basis of `W` whose first elements are an orthonormal basis of `V ≤ W`. -/
theorem IsL2Space.exists_isONB_sum (hW : IsL2Space W ν) (h : V ≤ W) :
    ∃ e : Fin (Module.finrank ℝ V) ⊕ Fin (Module.finrank ℝ W - Module.finrank ℝ V) → X → ℝ,
      IsONB W ν e ∧ IsONB V ν (e ∘ Sum.inl) := by
  have hV := hW.mono h
  have := hW.finiteDimensional
  have := hW.finiteDimensional_model
  obtain ⟨e, he⟩ := hV.exists_isONB
  have hle : Module.finrank ℝ V ≤ Module.finrank ℝ W := Submodule.finrank_mono h
  have hcard : Module.finrank ℝ hW.Model = Fintype.card
      (Fin (Module.finrank ℝ V) ⊕ Fin (Module.finrank ℝ W - Module.finrank ℝ V)) := by
    rw [← hW.model.finrank_eq, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    lia
  let w : Fin (Module.finrank ℝ V) ⊕ Fin (Module.finrank ℝ W - Module.finrank ℝ V) → hW.Model :=
    Sum.elim (fun i ↦ hW.model ⟨e i, h (he.mem i)⟩) 0
  have hw : Orthonormal ℝ ((range Sum.inl).domRestrict w) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    simp only [domRestrict_apply, w, Sum.elim_inl, hW.inner_model, he.integral_mul,
      ]
    simp [Subtype.ext_iff]
  obtain ⟨b, hb⟩ := hw.exists_orthonormalBasis_extension_of_card_eq hcard
  refine ⟨_, hW.isONB_model b, ?_⟩
  have hbe : (fun i ↦ (hW.model.symm (b i) : X → ℝ)) ∘ Sum.inl = e := by
    funext i
    simp [hb _ (mem_range_self i), w]
  rw [hbe]
  exact he

/-- The kernel in terms of an orthonormal basis. -/
theorem IsKernel.eq_sum (hK : IsKernel V ν K) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → X → ℝ} (he : IsONB V ν e) (x y : X) : K x y = ∑ i, e i x * e i y := by
  rw [he.span (K x) (hK.mem x) y]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hK.reproducing (e i) (he.mem i) x]

/-- A finite-dimensional subspace of `L²(ν)` has a reproducing kernel. -/
theorem exists_isKernel (hV : IsL2Space V ν) : ∃ K, IsKernel V ν K := by
  obtain ⟨e, he⟩ := hV.exists_isONB
  refine ⟨fun x y ↦ ∑ i, e i x * e i y, fun x ↦ ?_, fun f hf x ↦ ?_⟩
  · have : (fun y ↦ ∑ i, e i x * e i y) = ∑ i, e i x • e i := by
      funext y; simp
    rw [this]
    exact V.sum_mem fun i _ ↦ V.smul_mem _ (he.mem i)
  · simp only [Finset.sum_mul]
    rw [integral_finsetSum]
    · rw [he.span f hf x]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, ← integral_const_mul]
      congr 1 with y
      ring
    · intro i _
      simp only [mul_assoc]
      exact (hV.integrable_mul (he.mem i) hf).const_mul _

/-- The reproducing kernel is unique. -/
theorem IsKernel.unique (hV : IsL2Space V ν) (hK : IsKernel V ν K) (hK' : IsKernel V ν K') :
    K = K' := by
  obtain ⟨e, he⟩ := hV.exists_isONB
  funext x y
  rw [hK.eq_sum he, hK'.eq_sum he]

/-- The reproducing kernel is symmetric. -/
theorem IsKernel.symm (hV : IsL2Space V ν) (hK : IsKernel V ν K) (x y : X) : K x y = K y x := by
  obtain ⟨e, he⟩ := hV.exists_isONB
  rw [hK.eq_sum he, hK.eq_sum he]
  simp only [mul_comm]

/-- `K(x, x)` is the square of the norm of `K(x, ·)`. -/
theorem IsKernel.diag_eq (hK : IsKernel V ν K) (x : X) : K x x = ∫ y, K x y ^ 2 ∂ν := by
  simp only [sq]
  exact (hK.reproducing _ (hK.mem x) x).symm

/-- `K(x, x)` is nonnegative. -/
theorem IsKernel.diag_nonneg (hK : IsKernel V ν K) (x : X) : 0 ≤ K x x := by
  rw [hK.diag_eq]
  exact integral_nonneg fun y ↦ sq_nonneg _

/-- The quotients of the functions `K(x, ·)` by constants belong to `V`; this is used for the
normalized kernels `K(x, ·) / √(K(x, x))`. -/
theorem IsKernel.div_const_mem (hK : IsKernel V ν K) (x : X) (c : ℝ) :
    (fun y ↦ K x y / c) ∈ V := by
  have : (fun y ↦ K x y / c) = c⁻¹ • K x := by
    funext y
    exact div_eq_inv_mul _ _
  rw [this]
  exact V.smul_mem _ (hK.mem x)

/-- The extremal property (1.7) of the kernel, the inequality. -/
theorem IsKernel.sq_le (hV : IsL2Space V ν) (hK : IsKernel V ν K) {f : X → ℝ} (hf : f ∈ V) (x : X) :
    f x ^ 2 ≤ K x x * ∫ y, f y ^ 2 ∂ν := by
  have hk := hV.memLp _ (hK.mem x)
  have hf' := hV.memLp f hf
  have h := real_inner_mul_inner_self_le (hk.toLp _) (hf'.toLp _)
  simp only [inner_toLp] at h
  rw [hK.reproducing f hf x, hK.reproducing _ (hK.mem x) x] at h
  simpa only [sq] using h

/-- `K(x, x)` is positive if some function of `V` does not vanish at `x`. -/
theorem IsKernel.diag_pos (hV : IsL2Space V ν) (hK : IsKernel V ν K) {f : X → ℝ} (hf : f ∈ V)
    {x : X} (hx : f x ≠ 0) : 0 < K x x := by
  refine (hK.diag_nonneg x).lt_of_ne fun h ↦ ?_
  have := hK.sq_le hV hf x
  rw [← h, zero_mul] at this
  exact (sq_pos_of_ne_zero hx).not_ge this

/-- The extremal property (1.7) of the kernel: `K(x, x)` is the supremum of `|f(x)|² / ‖f‖²`. -/
theorem IsKernel.isGreatest_diag (hV : IsL2Space V ν) (hK : IsKernel V ν K) {x : X}
    (hx : 0 < K x x) :
    IsGreatest {t : ℝ | ∃ f ∈ V, f ≠ 0 ∧ t = f x ^ 2 / ∫ y, f y ^ 2 ∂ν} (K x x) := by
  refine ⟨⟨K x, hK.mem x, fun h ↦ ?_, ?_⟩, ?_⟩
  · simp [h] at hx
  · rw [← hK.diag_eq, sq, mul_div_cancel_right₀ _ hx.ne']
  · rintro t ⟨f, hf, h0, rfl⟩
    rw [div_le_iff₀ (hV.integral_sq_pos hf h0)]
    exact hK.sq_le hV hf x

/-- The integral of `K(x, x)` is the dimension of `V`. -/
theorem IsKernel.integral_diag (hV : IsL2Space V ν) (hK : IsKernel V ν K) :
    ∫ x, K x x ∂ν = Module.finrank ℝ V := by
  obtain ⟨e, he⟩ := hV.exists_isONB
  simp only [hK.eq_sum he]
  rw [integral_finsetSum _ fun i _ ↦ hV.integrable_mul (he.mem i) (he.mem i)]
  simp [he.integral_mul]

/-- `x ↦ K(x, x)` is integrable. -/
theorem IsKernel.integrable_diag (hV : IsL2Space V ν) (hK : IsKernel V ν K) :
    Integrable (fun x ↦ K x x) ν := by
  obtain ⟨e, he⟩ := hV.exists_isONB
  simp only [hK.eq_sum he]
  exact integrable_finsetSum _ fun i _ ↦ hV.integrable_mul (he.mem i) (he.mem i)

/-- Comparison principle: a larger space and a smaller norm have a larger kernel. -/
theorem IsKernel.diag_le_mul (hW : IsL2Space W ν') (hK : IsKernel V ν K)
    (hK' : IsKernel W ν' K') (h : V ≤ W) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ f ∈ V, ∫ x, f x ^ 2 ∂ν' ≤ C * ∫ x, f x ^ 2 ∂ν) (x : X) :
    K x x ≤ C * K' x x := by
  rcases (hK.diag_nonneg x).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hC0 (hK'.diag_nonneg x)
  refine le_of_mul_le_mul_right ?_ h0
  calc K x x * K x x = K x x ^ 2 := (sq _).symm
    _ ≤ K' x x * ∫ y, K x y ^ 2 ∂ν' := hK'.sq_le hW (h (hK.mem x)) x
    _ ≤ K' x x * (C * ∫ y, K x y ^ 2 ∂ν) :=
      mul_le_mul_of_nonneg_left (hC _ (hK.mem x)) (hK'.diag_nonneg x)
    _ = C * K' x x * K x x := by rw [← hK.diag_eq]; ring

section Frame

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*}

/-- The canonical dual frame in a finite-dimensional inner product space. -/
private theorem dual_frame_aux [FiniteDimensional ℝ H] (s : Finset ι) (w : ι → H) {A : ℝ}
    (hA : 0 < A)
    (h : ∀ f, A * ‖f‖ ^ 2 ≤ ∑ a ∈ s, inner ℝ f (w a) ^ 2) :
    ∃ g : ι → H, (∀ a ∈ s, ‖g a‖ ^ 2 ≤ A⁻¹ ∧ 0 ≤ inner ℝ (w a) (g a) ∧
        inner ℝ (w a) (g a) ≤ 1) ∧ ∀ f, f = ∑ a ∈ s, inner ℝ f (w a) • g a := by
  let T : H →ₗ[ℝ] H := ∑ a ∈ s, (innerₛₗ ℝ (w a)).smulRight (w a)
  have hT : ∀ f, T f = ∑ a ∈ s, inner ℝ f (w a) • w a := fun f ↦ by
    simp [T, real_inner_comm f]
  have hTf : ∀ f, inner ℝ (T f) f = ∑ a ∈ s, inner ℝ f (w a) ^ 2 := fun f ↦ by
    rw [hT, sum_inner]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [real_inner_smul_left, real_inner_comm, sq]
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun f hf ↦ ?_
    have h1 := h f
    rw [← hTf, hf, inner_zero_left] at h1
    have h2 : ‖f‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h1 hA) (sq_nonneg _)
    simpa using h2
  let E := LinearEquiv.ofInjectiveEndo T hinj
  have hE : ∀ f, T (E.symm f) = f := fun f ↦ E.apply_symm_apply f
  refine ⟨fun a ↦ E.symm (w a), fun a ha ↦ ?_, fun f ↦ ?_⟩
  · set g := E.symm (w a)
    have ht : inner ℝ (w a) g = ∑ b ∈ s, inner ℝ g (w b) ^ 2 := by
      rw [← hTf, hE]
    have h1 : inner ℝ (w a) g ^ 2 ≤ inner ℝ (w a) g := by
      conv_rhs => rw [ht]
      rw [real_inner_comm g]
      exact Finset.single_le_sum (f := fun b ↦ inner ℝ g (w b) ^ 2) (fun b _ ↦ sq_nonneg _) ha
    have h0 : 0 ≤ inner ℝ (w a) g := (sq_nonneg _).trans h1
    have h2 : inner ℝ (w a) g ≤ 1 := by nlinarith
    refine ⟨?_, h0, h2⟩
    have h3 := h g
    rw [← ht] at h3
    rw [inv_eq_one_div, le_div_iff₀' hA]
    exact h3.trans h2
  · conv_lhs => rw [← E.symm_apply_apply f]
    change E.symm (T f) = _
    rw [hT, map_sum]
    simp only [map_smul]

/-- The dual basis of a Riesz sequence in an inner product space, by its coefficients. -/
private theorem dual_basis_aux [DecidableEq ι] (s : Finset ι) (w : ι → H) {A : ℝ} (hA : 0 < A)
    (h : ∀ c : ι → ℝ, A * ∑ a ∈ s, c a ^ 2 ≤ ‖∑ a ∈ s, c a • w a‖ ^ 2) {a : ι} (ha : a ∈ s) :
    ∃ c : ι → ℝ, ‖∑ b ∈ s, c b • w b‖ ^ 2 ≤ A⁻¹ ∧
      ∀ b ∈ s, inner ℝ (w b) (∑ d ∈ s, c d • w d) = if b = a then 1 else 0 := by
  let G : (s → ℝ) →ₗ[ℝ] (s → ℝ) := LinearMap.pi fun b ↦
    (innerₛₗ ℝ (w b)).comp (∑ d : s, (LinearMap.proj d).smulRight (w d))
  have hG : ∀ (c : s → ℝ) (b : s), G c b = inner ℝ (w b) (∑ d : s, c d • w d) := fun c b ↦ by
    simp [G]
  have hext : ∀ c : ι → ℝ, ∑ d : s, c d • w d = ∑ d ∈ s, c d • w d := fun c ↦
    Finset.sum_coe_sort s fun d ↦ c d • w d
  have hnorm : ∀ c : ι → ℝ, ‖∑ d ∈ s, c d • w d‖ ^ 2 =
      ∑ b ∈ s, c b * inner ℝ (w b) (∑ d ∈ s, c d • w d) := fun c ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [real_inner_smul_left]
  have hres : ∀ c : s → ℝ, ∃ c' : ι → ℝ, ∀ d : s, c' d = c d := fun c ↦
    ⟨fun d ↦ if hd : d ∈ s then c ⟨d, hd⟩ else 0, fun d ↦ by simp⟩
  have hinj : Function.Injective G := by
    refine (injective_iff_map_eq_zero G).2 fun c hc ↦ ?_
    obtain ⟨c', hc'⟩ := hres c
    have h0 : ∀ b ∈ s, inner ℝ (w b) (∑ d ∈ s, c' d • w d) = 0 := fun b hb ↦ by
      have := congrFun hc ⟨b, hb⟩
      rw [hG] at this
      simpa only [← hc', hext, Pi.zero_apply] using this
    have h1 := h c'
    have h3 : ∑ b ∈ s, c' b * inner ℝ (w b) (∑ d ∈ s, c' d • w d) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by rw [h0 b hb, mul_zero]
    rw [hnorm, h3] at h1
    have h2 : ∑ a ∈ s, c' a ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h1 hA)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h2
    funext d
    rw [← hc' d]
    exact pow_eq_zero_iff two_ne_zero |>.1 (h2 d d.property)
  obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.1 hinj (Pi.single ⟨a, ha⟩ 1)
  obtain ⟨c', hc'⟩ := hres c
  have h0 : ∀ b ∈ s, inner ℝ (w b) (∑ d ∈ s, c' d • w d) = if b = a then 1 else 0 := by
    intro b hb
    have := congrFun hc ⟨b, hb⟩
    rw [hG] at this
    simpa only [← hc', hext, Pi.single_apply, Subtype.mk.injEq] using this
  refine ⟨c', ?_, h0⟩
  have hn : ‖∑ d ∈ s, c' d • w d‖ ^ 2 = c' a := by
    rw [hnorm, Finset.sum_congr rfl fun b hb ↦ by rw [h0 b hb]]
    simp [ha]
  have h1 : A * c' a ^ 2 ≤ c' a :=
    calc A * c' a ^ 2 ≤ A * ∑ b ∈ s, c' b ^ 2 := by
          gcongr
          exact Finset.single_le_sum (f := fun b ↦ c' b ^ 2) (fun _ _ ↦ sq_nonneg _) ha
      _ ≤ _ := h c'
      _ = c' a := hn
  rw [hn, inv_eq_one_div, le_div_iff₀' hA]
  by_contra! hlt
  have h2 : 0 < c' a := pos_of_mul_pos_right (one_pos.trans hlt) hA.le
  nlinarith [mul_lt_mul_of_pos_right hlt h2]

end Frame

/-- **The dual frame.** If the vectors `v a`, `a ∈ s`, satisfy the lower frame inequality with
constant `A`, there are `g a ∈ V` with `f = ∑ ⟨f, v a⟩ g a`, with `‖g a‖² ≤ 1 / A` and `0 ≤ ⟨v a,
g a⟩ ≤ 1` (the claim on p. 814). -/
theorem IsL2Space.exists_dual_frame (hV : IsL2Space V ν) {ι : Type*} (s : Finset ι)
    {v : ι → X → ℝ} (hv : ∀ a ∈ s, v a ∈ V) {A : ℝ} (hA : 0 < A)
    (h : ∀ f ∈ V, A * ∫ x, f x ^ 2 ∂ν ≤ ∑ a ∈ s, (∫ x, f x * v a x ∂ν) ^ 2) :
    ∃ g : ι → X → ℝ, (∀ a ∈ s, g a ∈ V ∧ ∫ x, g a x ^ 2 ∂ν ≤ A⁻¹ ∧
        0 ≤ ∫ x, v a x * g a x ∂ν ∧ ∫ x, v a x * g a x ∂ν ≤ 1) ∧
      ∀ f ∈ V, ∀ x, f x = ∑ a ∈ s, (∫ y, f y * v a y ∂ν) * g a x := by
  classical
  have := hV.finiteDimensional_model
  let w : ι → hV.Model := fun a ↦ if ha : a ∈ s then hV.model ⟨v a, hv a ha⟩ else 0
  have hw : ∀ a ∈ s, (hV.model.symm (w a) : X → ℝ) = v a := fun a ha ↦ by simp [w, ha]
  have hinner : ∀ (F : hV.Model), ∀ a ∈ s,
      inner ℝ F (w a) = ∫ x, (hV.model.symm F : X → ℝ) x * v a x ∂ν := fun F a ha ↦ by
    rw [hV.inner_model_symm, hw a ha]
  obtain ⟨g, hg, hrec⟩ := dual_frame_aux s w hA fun F ↦ by
    rw [hV.norm_sq_model, Finset.sum_congr rfl fun a ha ↦ by rw [hinner F a ha]]
    exact h _ (hV.model.symm F).property
  refine ⟨fun a ↦ (hV.model.symm (g a) : X → ℝ), fun a ha ↦ ?_, fun f hf x ↦ ?_⟩
  · have ht : inner ℝ (w a) (g a) = ∫ x, v a x * (hV.model.symm (g a) : X → ℝ) x ∂ν := by
      rw [hV.inner_model_symm, hw a ha]
    rw [← ht, ← hV.norm_sq_model]
    exact ⟨(hV.model.symm (g a)).property, hg a ha⟩
  · have h1 := congrArg hV.model.symm (hrec (hV.model ⟨f, hf⟩))
    rw [map_sum, LinearEquiv.symm_apply_apply] at h1
    have h2 := congrFun (congrArg Subtype.val h1) x
    simp only [map_smul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [hinner _ a ha, LinearEquiv.symm_apply_apply]

/-- **The dual basis of a Riesz sequence.** -/
theorem IsL2Space.exists_dual_basis (hV : IsL2Space V ν) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {v : ι → X → ℝ} (hv : ∀ a ∈ s, v a ∈ V) {A : ℝ} (hA : 0 < A)
    (h : ∀ c : ι → ℝ, A * ∑ a ∈ s, c a ^ 2 ≤ ∫ x, (∑ a ∈ s, c a * v a x) ^ 2 ∂ν) :
    ∃ g : ι → X → ℝ, ∀ a ∈ s, g a ∈ Submodule.span ℝ (v '' s) ∧ ∫ x, g a x ^ 2 ∂ν ≤ A⁻¹ ∧
      ∀ b ∈ s, ∫ x, v b x * g a x ∂ν = if b = a then 1 else 0 := by
  let w : ι → hV.Model := fun a ↦ if ha : a ∈ s then hV.model ⟨v a, hv a ha⟩ else 0
  have hw : ∀ a ∈ s, (hV.model.symm (w a) : X → ℝ) = v a := fun a ha ↦ by simp [w, ha]
  have hsum : ∀ c : ι → ℝ,
      (hV.model.symm (∑ a ∈ s, c a • w a) : X → ℝ) = ∑ a ∈ s, c a • v a := fun c ↦ by
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun a ha ↦ by rw [map_smul, SetLike.val_smul, hw a ha]
  have hriesz : ∀ c : ι → ℝ, A * ∑ a ∈ s, c a ^ 2 ≤ ‖∑ a ∈ s, c a • w a‖ ^ 2 := fun c ↦ by
    rw [hV.norm_sq_model, hsum]
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h c
  choose! c hc horth using fun a (ha : a ∈ s) ↦ dual_basis_aux s w hA hriesz ha
  refine ⟨fun a ↦ ∑ b ∈ s, c a b • v b, fun a ha ↦ ⟨?_, ?_, fun b hb ↦ ?_⟩⟩
  · exact Submodule.sum_mem _ fun b hb ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem v hb))
  · simpa only [hV.norm_sq_model, hsum] using hc a ha
  · simpa only [hV.inner_model_symm, hsum, hw b hb] using horth a ha b hb

end RealSampling
