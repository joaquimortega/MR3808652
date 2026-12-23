/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.Examples.GrassmannianChart
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Path connectedness of the Grassmannian

A projection is joined, by a rotation inside the set of projections of rank `k`, to its conjugate
by a reflection; reflections generate the orthogonal group, which is transitive on the
projections of rank `k`. See `blueprint/M10_Grassmannian.md`.
-/

open Matrix

@[expose] public noncomputable section

namespace AlgebraicDesigns.Grassmannian

variable {m k : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}

/-! ### Connectedness -/

/-- The reflection in the hyperplane orthogonal to `v`. -/
def reflMatrix (v : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  1 - (2 / (v ⬝ᵥ v)) • vecMulVec v v

/-- A reflection matrix is symmetric. -/
lemma transpose_reflMatrix (v : Fin m → ℝ) : (reflMatrix v)ᵀ = reflMatrix v := by
  rw [reflMatrix, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]

/-- The action of a reflection matrix on a vector. -/
lemma reflMatrix_mulVec (v x : Fin m → ℝ) :
    reflMatrix v *ᵥ x = x - (2 / (v ⬝ᵥ v) * (v ⬝ᵥ x)) • v := by
  rw [reflMatrix, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    smul_smul]

/-- Conjugation by the reflection in a vector annihilated by a symmetric matrix does not change
it. -/
lemma refl_conj_of_mulVec_eq_zero {v : Fin m → ℝ} (hs : Aᵀ = A) (hv : A *ᵥ v = 0) :
    reflMatrix v * A * reflMatrix v = A := by
  have hv' : v ᵥ* A = 0 := by rw [← mulVec_transpose, hs, hv]
  have h1 : reflMatrix v * A = A := by
    rw [reflMatrix, Matrix.sub_mul, Matrix.one_mul, smul_mul, vecMulVec_mul, hv']
    simp
  rw [h1, reflMatrix, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, mul_vecMulVec, hv]
  simp

/-- Conjugation by the reflection in a fixed vector of a symmetric matrix does not change it. -/
lemma refl_conj_of_mulVec_eq_self {v : Fin m → ℝ} (hs : Aᵀ = A) (hv : A *ᵥ v = v)
    (h0 : v ≠ 0) : reflMatrix v * A * reflMatrix v = A := by
  have hv' : v ᵥ* A = v := by rw [← mulVec_transpose, hs, hv]
  have hn : v ⬝ᵥ v ≠ 0 := fun h ↦ h0 (dotProduct_self_eq_zero.1 h)
  have h1 : reflMatrix v * A = A - (2 / (v ⬝ᵥ v)) • vecMulVec v v := by
    rw [reflMatrix, Matrix.sub_mul, Matrix.one_mul, smul_mul, vecMulVec_mul, hv']
  have h2 : A * reflMatrix v = A - (2 / (v ⬝ᵥ v)) • vecMulVec v v := by
    rw [reflMatrix, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, mul_vecMulVec, hv]
  have h3 : vecMulVec v v * reflMatrix v = -vecMulVec v v := by
    have : v ᵥ* reflMatrix v = -v := by
      rw [← mulVec_transpose, transpose_reflMatrix, reflMatrix_mulVec, div_mul_cancel₀ _ hn]
      module
    rw [vecMulVec_mul, this, vecMulVec_neg]
  rw [h1, Matrix.sub_mul, h2, smul_mul, h3]
  module

/-- Replacing the unit vector `b` of the range of `A` by a unit vector `w` with `Q w = 0`. -/
lemma sub_add_mem_projMatrices {b w : Fin m → ℝ} (hA : A ∈ projMatrices k m)
    (hb : A *ᵥ b = b) (hbb : b ⬝ᵥ b = 1) (hww : w ⬝ᵥ w = 1)
    (hw : (A - vecMulVec b b) *ᵥ w = 0) :
    A - vecMulVec b b + vecMulVec w w ∈ projMatrices k m := by
  obtain ⟨hs, hi, ht⟩ := hA
  have hb' : b ᵥ* A = b := by rw [← mulVec_transpose, hs, hb]
  set Q := A - vecMulVec b b with hQ
  have hQs : Qᵀ = Q := by rw [hQ, transpose_sub, hs, transpose_vecMulVec]
  have hQQ : Q * Q = Q := by
    have h1 : A * vecMulVec b b = vecMulVec b b := by rw [mul_vecMulVec, hb]
    have h2 : vecMulVec b b * A = vecMulVec b b := by rw [vecMulVec_mul, hb']
    have h3 : vecMulVec b b * vecMulVec b b = vecMulVec b b := by
      rw [vecMulVec_mul_vecMulVec, hbb, one_smul]
    rw [hQ, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hi, h1, h2, h3, sub_self, sub_zero]
  have hwQ : w ᵥ* Q = 0 := by rw [← mulVec_transpose, hQs, hw]
  have h4 : Q * vecMulVec w w = 0 := by rw [mul_vecMulVec, hw, zero_vecMulVec]
  have h5 : vecMulVec w w * Q = 0 := by rw [vecMulVec_mul, hwQ, vecMulVec_zero]
  have h6 : vecMulVec w w * vecMulVec w w = vecMulVec w w := by
    rw [vecMulVec_mul_vecMulVec, hww, one_smul]
  refine ⟨?_, ?_, ?_⟩
  · rw [transpose_add, hQs, transpose_vecMulVec]
  · rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hQQ, h4, h5, h6, add_zero, zero_add]
  · rw [trace_add, hQ, trace_sub, trace_vecMulVec, trace_vecMulVec, hbb, hww, ht,
      sub_add_cancel]

/-- The path from `A` to its image by the rotation of the unit vector `b` of the range towards the
unit vector `c` of the orthogonal complement. -/
lemma joinedIn_rotate {b c : Fin m → ℝ} (hA : A ∈ projMatrices k m) (hb : A *ᵥ b = b)
    (hc : A *ᵥ c = 0) (hbb : b ⬝ᵥ b = 1) (hcc : c ⬝ᵥ c = 1) (hbc : b ⬝ᵥ c = 0) (θ : ℝ) :
    JoinedIn (projMatrices k m) A (A - vecMulVec b b +
      vecMulVec (Real.cos θ • b + Real.sin θ • c) (Real.cos θ • b + Real.sin θ • c)) := by
  set w : ℝ → Fin m → ℝ := fun t ↦ Real.cos (t * θ) • b + Real.sin (t * θ) • c with hwdef
  have hcb : c ⬝ᵥ b = 0 := by rw [dotProduct_comm, hbc]
  have hmem (t : ℝ) : A - vecMulVec b b + vecMulVec (w t) (w t) ∈ projMatrices k m := by
    refine sub_add_mem_projMatrices hA hb hbb ?_ ?_
    · simp only [hwdef, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hbb,
        hcc, hbc, hcb, smul_eq_mul]
      linear_combination Real.cos_sq_add_sin_sq (t * θ)
    · have h1 : (A - vecMulVec b b) *ᵥ b = 0 := by
        rw [sub_mulVec, hb, vecMulVec_mulVec, hbb]; simp
      have h2 : (A - vecMulVec b b) *ᵥ c = 0 := by
        rw [sub_mulVec, hc, vecMulVec_mulVec, hbc]; simp
      rw [hwdef]
      simp only [mulVec_add, mulVec_smul, h1, h2, smul_zero, add_zero]
  have hw : Continuous w := by fun_prop
  have hcont : Continuous fun t ↦ A - vecMulVec b b + vecMulVec (w t) (w t) :=
    continuous_const.add (hw.matrix_vecMulVec hw)
  refine JoinedIn.ofLine (f := fun t ↦ A - vecMulVec b b + vecMulVec (w t) (w t))
    hcont.continuousOn ?_ ?_ ?_
  · simp [hwdef]
  · simp [hwdef]
  · rintro _ ⟨t, -, rfl⟩
    exact hmem t

/-- The case of `joinedIn_refl` in which `v` has a component in the range and one orthogonal
to it, with unit vectors `b` and `c`. -/
lemma joinedIn_refl_aux {v b c : Fin m → ℝ} {β γ : ℝ} (hA : A ∈ projMatrices k m)
    (hb : A *ᵥ b = b) (hc : A *ᵥ c = 0) (hbb : b ⬝ᵥ b = 1) (hcc : c ⬝ᵥ c = 1)
    (hbc : b ⬝ᵥ c = 0) (hv : v = β • b + γ • c) (hβ : β ≠ 0) :
    JoinedIn (projMatrices k m) A (reflMatrix v * A * reflMatrix v) := by
  have hcb : c ⬝ᵥ b = 0 := by rw [dotProduct_comm, hbc]
  have hvv : v ⬝ᵥ v = β ^ 2 + γ ^ 2 := by
    simp only [hv, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hbb, hcc,
      hbc, hcb, smul_eq_mul]
    ring
  have hvb : v ⬝ᵥ b = β := by
    simp [hv, add_dotProduct, smul_dotProduct, hbb, hcb]
  have hn : β ^ 2 + γ ^ 2 ≠ 0 := by positivity
  set x := (γ ^ 2 - β ^ 2) / (β ^ 2 + γ ^ 2) with hx
  set y := -(2 * β * γ) / (β ^ 2 + γ ^ 2) with hy
  obtain ⟨θ, hcos, hsin⟩ : ∃ θ, Real.cos θ = x ∧ Real.sin θ = y := by
    have h : ‖(⟨x, y⟩ : ℂ)‖ = 1 := by
      have : x ^ 2 + y ^ 2 = 1 := by rw [hx, hy]; field_simp; ring
      rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, this, Real.sqrt_one]
    have h0 : (⟨x, y⟩ : ℂ) ≠ 0 := by
      rw [← norm_ne_zero_iff, h]; exact one_ne_zero
    exact ⟨Complex.arg ⟨x, y⟩, by rw [Complex.cos_arg h0, h, div_one],
      by rw [Complex.sin_arg, h, div_one]⟩
  have hRb : reflMatrix v *ᵥ b = Real.cos θ • b + Real.sin θ • c := by
    rw [reflMatrix_mulVec, hvv, hvb, hcos, hsin, hv, hx, hy]
    match_scalars <;> field_simp
    ring
  have hQv : (A - vecMulVec b b) *ᵥ v = 0 := by
    have : b ⬝ᵥ v = β := by rw [dotProduct_comm, hvb]
    rw [sub_mulVec, vecMulVec_mulVec, this, op_smul_eq_smul, hv, mulVec_add, mulVec_smul,
      mulVec_smul, hb, hc, smul_zero, add_zero, sub_self]
  have hQ : reflMatrix v * (A - vecMulVec b b) * reflMatrix v = A - vecMulVec b b :=
    refl_conj_of_mulVec_eq_zero (by rw [transpose_sub, hA.1, transpose_vecMulVec]) hQv
  have hbR : reflMatrix v * vecMulVec b b * reflMatrix v =
      vecMulVec (reflMatrix v *ᵥ b) (reflMatrix v *ᵥ b) := by
    rw [mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, transpose_reflMatrix]
  have key : reflMatrix v * A * reflMatrix v = A - vecMulVec b b +
      vecMulVec (Real.cos θ • b + Real.sin θ • c) (Real.cos θ • b + Real.sin θ • c) := by
    rw [← hRb, ← hbR]
    conv_rhs => arg 1; rw [← hQ]
    rw [← Matrix.add_mul, ← Matrix.mul_add, sub_add_cancel]
  rw [key]
  exact joinedIn_rotate hA hb hc hbb hcc hbc θ

/-- A projection of rank `k` is joined to its conjugate by any reflection, inside the projections
of rank `k`. -/
lemma joinedIn_refl {v : Fin m → ℝ} (hA : A ∈ projMatrices k m) :
    JoinedIn (projMatrices k m) A (reflMatrix v * A * reflMatrix v) := by
  obtain ⟨hs, hi, -⟩ := id hA
  by_cases h1 : A *ᵥ v = 0
  · rw [refl_conj_of_mulVec_eq_zero hs h1]; exact JoinedIn.refl hA
  by_cases h2 : A *ᵥ v = v
  · have h0 : v ≠ 0 := fun h ↦ h1 (by rw [h, mulVec_zero])
    rw [refl_conj_of_mulVec_eq_self hs h2 h0]; exact JoinedIn.refl hA
  set b := A *ᵥ v with hbdef
  set c := v - b with hcdef
  have hAb : A *ᵥ b = b := by rw [hbdef, mulVec_mulVec, hi]
  have hAc : A *ᵥ c = 0 := by rw [hcdef, mulVec_sub, ← hbdef, hAb, sub_self]
  have hbc : b ⬝ᵥ c = 0 := by
    rw [hbdef, ← vecMul_transpose, hs, ← dotProduct_mulVec, hAc, dotProduct_zero]
  have hpos (x : Fin m → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
    simpa using dotProduct_self_star_pos_iff.2 hx
  have hb0 := hpos b h1
  have hc0 := hpos c (sub_ne_zero.2 (Ne.symm h2))
  set β := Real.sqrt (b ⬝ᵥ b)
  set γ := Real.sqrt (c ⬝ᵥ c)
  have hβ0 : β ≠ 0 := (Real.sqrt_pos.2 hb0).ne'
  have hγ0 : γ ≠ 0 := (Real.sqrt_pos.2 hc0).ne'
  have hbb : b ⬝ᵥ b = β ^ 2 := (Real.sq_sqrt hb0.le).symm
  have hcc : c ⬝ᵥ c = γ ^ 2 := (Real.sq_sqrt hc0.le).symm
  have hv : v = β • (β⁻¹ • b) + γ • (γ⁻¹ • c) := by
    rw [smul_inv_smul₀ hβ0, smul_inv_smul₀ hγ0, hcdef, add_sub_cancel]
  exact joinedIn_refl_aux hA (b := β⁻¹ • b) (c := γ⁻¹ • c) (by rw [mulVec_smul, hAb])
    (by rw [mulVec_smul, hAc, smul_zero])
    (by rw [smul_dotProduct, dotProduct_smul, hbb, smul_eq_mul, smul_eq_mul]; field_simp)
    (by rw [smul_dotProduct, dotProduct_smul, hcc, smul_eq_mul, smul_eq_mul]; field_simp)
    (by rw [smul_dotProduct, dotProduct_smul, hbc, smul_zero, smul_zero]) hv hβ0

/-- The matrix of a linear isometry of `ℝᵐ`. -/
def isoMatrix (O : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ :=
  toEuclideanLin.symm (O.toLinearEquiv : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))

/-- `isoMatrix O` acts as `O`. -/
lemma toLp_isoMatrix_mulVec (O : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) : WithLp.toLp 2 (isoMatrix O *ᵥ x.ofLp) = O x := by
  rw [← toLpLin_apply]
  change toEuclideanLin (isoMatrix O) x = O x
  rw [isoMatrix, LinearEquiv.apply_symm_apply]
  rfl

/-- Matrices with the same action on `EuclideanSpace` are equal. -/
lemma matrix_ext_toLp {M N : Matrix (Fin m) (Fin m) ℝ}
    (h : ∀ x : EuclideanSpace ℝ (Fin m), WithLp.toLp 2 (M *ᵥ x.ofLp) =
      WithLp.toLp 2 (N *ᵥ x.ofLp)) : M = N :=
  ext_of_mulVec_single fun i ↦ WithLp.toLp_injective 2 (h (WithLp.toLp 2 (Pi.single i 1)))

/-- The matrix of the identity isometry. -/
lemma isoMatrix_one : isoMatrix (1 : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] _) = 1 :=
  matrix_ext_toLp fun x ↦ by rw [toLp_isoMatrix_mulVec, one_mulVec]; rfl

/-- The matrix of a product of isometries. -/
lemma isoMatrix_mul (O P : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    isoMatrix (O * P) = isoMatrix O * isoMatrix P :=
  matrix_ext_toLp fun x ↦ by
    rw [toLp_isoMatrix_mulVec, ← mulVec_mulVec]
    have h := toLp_isoMatrix_mulVec P x
    have h' := toLp_isoMatrix_mulVec O (P x)
    rw [← h] at h'
    simp only at h'
    rw [h', h]
    rfl

/-- The matrix of a linear isometry is orthogonal. -/
lemma transpose_isoMatrix_mul (O : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    (isoMatrix O)ᵀ * isoMatrix O = 1 := by
  have h : isoMatrix O = O.toLinearEquiv.toLinearMap.toMatrix
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis (EuclideanSpace.basisFun (Fin m) ℝ).toBasis := by
    rw [isoMatrix, toEuclideanLin_eq_toLin_orthonormal, toLin_symm]
  rw [h]
  exact (mem_orthogonalGroup_iff' _ _).1 (O.toMatrix_mem_unitaryGroup _ _)

/-- The matrix of the reflection in the hyperplane orthogonal to `v`. -/
lemma isoMatrix_reflection (v : EuclideanSpace ℝ (Fin m)) :
    isoMatrix (ℝ ∙ v)ᗮ.reflection = reflMatrix v.ofLp :=
  matrix_ext_toLp fun x ↦ by
    have hn : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hi : inner ℝ v x = v.ofLp ⬝ᵥ x.ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [toLp_isoMatrix_mulVec, Submodule.reflection_orthogonal_apply,
      reflMatrix_mulVec, Submodule.reflection_singleton_apply, hi]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [hn, WithLp.toLp_sub, WithLp.toLp_smul]
    simp only [WithLp.toLp_ofLp]
    module

/-- A projection is joined to all its conjugates by isometries (reflections generate). -/
lemma joinedIn_conj (O : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (hA : A ∈ projMatrices k m) :
    JoinedIn (projMatrices k m) A (isoMatrix O * A * (isoMatrix O)ᵀ) := by
  have hO : O ∈ Subgroup.closure (Set.range fun v : EuclideanSpace ℝ (Fin m) ↦
      (ℝ ∙ v)ᗮ.reflection) := by
    rw [LinearIsometryEquiv.reflections_generate]; trivial
  induction hO using Subgroup.closure_induction_left generalizing A with
  | one => rw [isoMatrix_one, transpose_one, Matrix.one_mul, Matrix.mul_one]
           exact JoinedIn.refl hA
  | mul_left x hx y _ ih =>
    obtain ⟨v, rfl⟩ := hx
    have h := ih hA
    refine h.trans ?_
    have := joinedIn_refl (v := v.ofLp) h.target_mem
    rw [isoMatrix_mul, isoMatrix_reflection, transpose_mul, transpose_reflMatrix]
    simpa only [Matrix.mul_assoc] using this
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨v, rfl⟩ := hx
    have h := ih hA
    refine h.trans ?_
    have := joinedIn_refl (v := v.ofLp) h.target_mem
    rw [Submodule.reflection_inv, isoMatrix_mul, isoMatrix_reflection, transpose_mul,
      transpose_reflMatrix]
    simpa only [Matrix.mul_assoc] using this

/-- There is an isometry that maps the range of `A` onto the range of `C`. -/
lemma exists_isometry_range {C : Matrix (Fin m) (Fin m) ℝ} (hA : A ∈ projMatrices k m)
    (hC : C ∈ projMatrices k m) :
    ∃ O : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m),
      (LinearMap.range (toEuclideanLin A)).map
        (O.toLinearEquiv : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) =
      LinearMap.range (toEuclideanLin C) := by
  have hrank (M : Matrix (Fin m) (Fin m) ℝ) (hM : M ∈ projMatrices k m) :
      Module.finrank ℝ (LinearMap.range (toEuclideanLin M)) = k := by
    have hp : LinearMap.IsProj (LinearMap.range (toEuclideanLin M)) (toEuclideanLin M) := by
      refine ⟨fun x ↦ LinearMap.mem_range_self _ x, ?_⟩
      rintro _ ⟨y, rfl⟩
      simp only [toLpLin_apply, mulVec_mulVec, hM.2.1]
    have h := hp.trace
    rw [toEuclideanLin_eq_toLin_orthonormal, trace_toLin_eq, hM.2.2] at h
    exact_mod_cast h.symm
  set V := LinearMap.range (toEuclideanLin A)
  set W := LinearMap.range (toEuclideanLin C)
  let e : V ≃ₗᵢ[ℝ] W := ((stdOrthonormalBasis ℝ V).reindex (finCongr (hrank A hA))).equiv
    ((stdOrthonormalBasis ℝ W).reindex (finCongr (hrank C hC))) (Equiv.refl _)
  let L : V →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) := W.subtypeₗᵢ.comp e.toLinearIsometry
  refine ⟨L.extend.toLinearIsometryEquiv rfl, ?_⟩
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have : L.extend x = (e ⟨x, hx⟩ : EuclideanSpace ℝ (Fin m)) := L.extend_apply ⟨x, hx⟩
    change L.extend x ∈ W
    rw [this]
    exact (e ⟨x, hx⟩).property
  · rw [LinearEquiv.finrank_map_eq, hrank A hA, hrank C hC]

/-- The projections of rank `k` form a path connected set. -/
lemma isPathConnected_projMatrices (hne : (projMatrices k m).Nonempty) :
    IsPathConnected (projMatrices k m) := by
  obtain ⟨A, hA⟩ := hne
  refine ⟨A, hA, fun {C} hC ↦ ?_⟩
  obtain ⟨O, hO⟩ := exists_isometry_range hA hC
  have h := joinedIn_conj O hA
  set D := isoMatrix O * A * (isoMatrix O)ᵀ with hD
  have hDm : D ∈ projMatrices k m := h.target_mem
  have hDO : D * isoMatrix O = isoMatrix O * A := by
    rw [hD, Matrix.mul_assoc, transpose_isoMatrix_mul, Matrix.mul_one]
  -- the range of `C` is fixed by `D`
  have hDC : D * C = C := by
    refine matrix_ext_toLp fun x ↦ ?_
    have hx : toEuclideanLin C x ∈ LinearMap.range (toEuclideanLin C) :=
      LinearMap.mem_range_self _ x
    rw [← hO] at hx
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hx
    have hCx : C *ᵥ x.ofLp = isoMatrix O *ᵥ (A *ᵥ y.ofLp) := by
      apply WithLp.toLp_injective 2
      have h1 := toLp_isoMatrix_mulVec O (toEuclideanLin A y)
      simp only [toLpLin_apply] at h1 hy
      rw [h1]; exact hy.symm
    rw [← mulVec_mulVec, hCx, mulVec_mulVec, hDO, ← mulVec_mulVec, mulVec_mulVec y.ofLp A,
      hA.2.1]
  have hCD : C * D = D := by
    refine matrix_ext_toLp fun x ↦ ?_
    set z := (isoMatrix O)ᵀ *ᵥ x.ofLp with hz
    have hx : O (toEuclideanLin A (WithLp.toLp 2 z)) ∈ LinearMap.range (toEuclideanLin C) := by
      rw [← hO]
      exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _)
    obtain ⟨y, hy⟩ := hx
    have h1 := toLp_isoMatrix_mulVec O (toEuclideanLin A (WithLp.toLp 2 z))
    simp only [toLpLin_apply] at h1 hy
    have hDx : D *ᵥ x.ofLp = C *ᵥ y.ofLp := by
      apply WithLp.toLp_injective 2
      rw [hD, ← mulVec_mulVec, ← hz, ← mulVec_mulVec, h1, hy]
    rw [← mulVec_mulVec, hDx, mulVec_mulVec y.ofLp C, hC.2.1]
  have : D = C := by
    have h1 := congrArg transpose hDC
    rw [transpose_mul, hC.1, hDm.1, hCD] at h1
    exact h1
  rwa [this] at h

end AlgebraicDesigns.Grassmannian
