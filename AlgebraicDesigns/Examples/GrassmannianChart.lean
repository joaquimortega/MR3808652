/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Trace

/-!
# Matrices of orthogonal projections

The matrix facts behind `AlgebraicDesigns/Examples/Grassmannian.lean`: the chart
`B ↦ J S⁻¹ Jᵀ`, `J = A + B`, `S = 1 + Bᵀ B`, of the Grassmannian at the point `A`, the dimension
of its parameter space and of the tangent space. Path connectedness is in
`AlgebraicDesigns/Examples/GrassmannianConnected.lean`. See `blueprint/M10_Grassmannian.md`.
-/

open Matrix
open scoped ContDiff Matrix.Norms.Operator

@[expose] public noncomputable section

namespace AlgebraicDesigns.Grassmannian

variable {m k : ℕ} {A B X : Matrix (Fin m) (Fin m) ℝ}

/-- The matrices of the orthogonal projections of rank `k`. -/
def projMatrices (k m : ℕ) : Set (Matrix (Fin m) (Fin m) ℝ) :=
  {A | Aᵀ = A ∧ A * A = A ∧ A.trace = k}

/-! ### The parameter space of the chart -/

/-- The matrices `B` with `B = (1 - A) B A`, the parameter space of the chart at `A`. -/
def horizontal (A : Matrix (Fin m) (Fin m) ℝ) : Submodule ℝ (Matrix (Fin m) (Fin m) ℝ) where
  carrier := {B | (1 - A) * B * A = B}
  add_mem' {B C} hB hC := by
    change (1 - A) * (B + C) * A = B + C
    rw [Matrix.mul_add, Matrix.add_mul, hB, hC]
  zero_mem' := by simp
  smul_mem' c B hB := by
    change (1 - A) * (c • B) * A = c • B
    rw [Matrix.mul_smul, Matrix.smul_mul, hB]

/-- `(1 - A) B A` lies in the parameter space at `A`. -/
lemma sandwich_mem_horizontal (hA : A * A = A) (B : Matrix (Fin m) (Fin m) ℝ) :
    (1 - A) * B * A ∈ horizontal A := by
  change (1 - A) * ((1 - A) * B * A) * A = (1 - A) * B * A
  simp only [Matrix.mul_assoc, hA]
  rw [← Matrix.mul_assoc (1 - A) (1 - A), (IsIdempotentElem.one_sub hA).eq]

/-- The projection `B ↦ (1 - A) B A`. -/
def sandwich (A : Matrix (Fin m) (Fin m) ℝ) : Module.End ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  (LinearMap.mulRight ℝ A).comp (LinearMap.mulLeft ℝ (1 - A))

/-- `B ↦ (1 - A) B A` as a map onto the parameter space. -/
def toHorizontal (hA : A * A = A) : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] horizontal A :=
  (sandwich A).codRestrict (horizontal A) fun B ↦ sandwich_mem_horizontal hA B

/-- The projection `toHorizontal` is the identity on the parameter space. -/
lemma toHorizontal_coe (hA : A * A = A) (B : horizontal A) : toHorizontal hA B.val = B :=
  Subtype.ext B.property

/-- The trace of `B ↦ P B Q` is `tr P tr Q`. -/
lemma trace_mulRight_mulLeft (P Q : Matrix (Fin m) (Fin m) ℝ) :
    LinearMap.trace ℝ _ ((LinearMap.mulRight ℝ Q).comp (LinearMap.mulLeft ℝ P)) =
      P.trace * Q.trace := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Matrix.stdBasis ℝ (Fin m) (Fin m))]
  simp only [Matrix.trace, Matrix.diag, Finset.sum_mul_sum]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single]
  change (P * Matrix.single i j (1 : ℝ) * Q) i j = P i i * Q j j
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and]

/-- The parameter space of the chart at `A` has dimension `k (m - k)`. -/
lemma finrank_horizontal (hk : k ≤ m) (hA : A ∈ projMatrices k m) :
    Module.finrank ℝ (horizontal A) = k * (m - k) := by
  have hproj : LinearMap.IsProj (horizontal A) (sandwich A) :=
    ⟨fun B ↦ sandwich_mem_horizontal hA.2.1 B, fun B hB ↦ hB⟩
  have h := hproj.trace
  rw [sandwich, trace_mulRight_mulLeft, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
    hA.2.2, ← Nat.cast_sub hk, ← Nat.cast_mul] at h
  rw [mul_comm]
  exact_mod_cast h.symm

/-! ### The chart -/

/-- A matrix that commutes with an invertible matrix `S` commutes with `S⁻¹`. -/
private lemma inv_mul_comm {S : Matrix (Fin m) (Fin m) ℝ} (hS : IsUnit S.det)
    (h : S * A = A * S) : S⁻¹ * A = A * S⁻¹ := by
  calc S⁻¹ * A = S⁻¹ * (A * S) * S⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc A, mul_nonsing_inv _ hS, Matrix.mul_one]
    _ = A * S⁻¹ := by rw [← h, nonsing_inv_mul_cancel_left _ _ hS]

/-- The matrix `S = 1 + Bᵀ B`. -/
def chartGram (B : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ := 1 + Bᵀ * B

/-- The chart `g(B) = J S⁻¹ Jᵀ`, `J = A + B`. -/
def chart (A B : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (A + B) * (chartGram B)⁻¹ * (A + B)ᵀ

/-- The inverse of the chart, `h(X) = (1 - A) X A (A X A + 1 - A)⁻¹`. -/
def chartInv (A X : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (1 - A) * X * A * (A * X * A + 1 - A)⁻¹

/-- The matrix `1 + Bᵀ B` is invertible. -/
lemma det_chartGram_ne_zero (B : Matrix (Fin m) (Fin m) ℝ) : (chartGram B).det ≠ 0 := by
  have h : (chartGram B).PosDef := by
    have := Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self B)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  exact h.det_pos.ne'

/-- `A B = 0` for `B` in the parameter space at `A`. -/
lemma mul_eq_zero_of_mem (hA : A * A = A) (hB : B ∈ horizontal A) : A * B = 0 := by
  have h : A * (1 - A) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hA, sub_self]
  rw [← (hB : (1 - A) * B * A = B), ← Matrix.mul_assoc, ← Matrix.mul_assoc, h,
    Matrix.zero_mul, Matrix.zero_mul]

/-- `B A = B` for `B` in the parameter space at `A`. -/
lemma mul_eq_self_of_mem (hA : A * A = A) (hB : B ∈ horizontal A) : B * A = B := by
  conv_lhs => rw [← (hB : (1 - A) * B * A = B), Matrix.mul_assoc, hA]
  exact hB

private lemma transpose_mul_of_mem (hs : Aᵀ = A) (hA : A * A = A) (hB : B ∈ horizontal A) :
    Bᵀ * A = 0 ∧ A * Bᵀ = Bᵀ := by
  constructor
  · have := congrArg transpose (mul_eq_zero_of_mem hA hB)
    rwa [transpose_mul, hs, transpose_zero] at this
  · have := congrArg transpose (mul_eq_self_of_mem hA hB)
    rwa [transpose_mul, hs] at this

/-- The identities `Jᵀ J = S A = A S`, `A J = A` and `J A = J`. -/
lemma chart_identities (hs : Aᵀ = A) (hA : A * A = A) (hB : B ∈ horizontal A) :
    (A + B)ᵀ * (A + B) = chartGram B * A ∧ chartGram B * A = A * chartGram B ∧
      A * (A + B) = A ∧ (A + B) * A = A + B := by
  have hAB := mul_eq_zero_of_mem hA hB
  have hBA := mul_eq_self_of_mem hA hB
  obtain ⟨hBtA, hABt⟩ := transpose_mul_of_mem hs hA hB
  have h1 : chartGram B * A = A + Bᵀ * B := by
    rw [chartGram, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, hBA]
  have h2 : A * chartGram B = A + Bᵀ * B := by
    rw [chartGram, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hABt]
  refine ⟨?_, h1.trans h2.symm, ?_, ?_⟩
  · rw [h1, transpose_add, hs, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hA, hAB, hBtA,
      add_zero, zero_add]
  · rw [Matrix.mul_add, hA, hAB, add_zero]
  · rw [Matrix.add_mul, hA, hBA]

/-- The chart takes its values in the projections of rank `k`. -/
lemma chart_mem (hA : A ∈ projMatrices k m) (hB : B ∈ horizontal A) :
    chart A B ∈ projMatrices k m := by
  obtain ⟨hs, hi, ht⟩ := hA
  obtain ⟨h1, -, -, h4⟩ := chart_identities hs hi hB
  have hu := (det_chartGram_ne_zero B).isUnit
  have hsymm : (chartGram B)ᵀ = chartGram B := by
    rw [chartGram, transpose_add, transpose_one, transpose_mul, transpose_transpose]
  refine ⟨?_, ?_, ?_⟩
  · rw [chart, transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv, hsymm,
      Matrix.mul_assoc]
  · calc chart A B * chart A B
        = (A + B) * (chartGram B)⁻¹ * ((A + B)ᵀ * (A + B)) * (chartGram B)⁻¹ * (A + B)ᵀ := by
          simp only [chart, Matrix.mul_assoc]
      _ = chart A B := by
          rw [h1, Matrix.mul_assoc (A + B), nonsing_inv_mul_cancel_left _ _ hu, h4, chart]
  · rw [chart, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.trace_mul_comm,
      nonsing_inv_mul_cancel_left _ _ hu, ht]

/-- At `g(B)` the matrix `A X A + 1 - A` is invertible and `h(g(B)) = B`. -/
lemma det_chart_and_chartInv (hs : Aᵀ = A) (hA : A * A = A) (hB : B ∈ horizontal A) :
    (A * chart A B * A + 1 - A).det ≠ 0 ∧ chartInv A (chart A B) = B := by
  obtain ⟨-, h2, h3, h4⟩ := chart_identities hs hA hB
  have hu := (det_chartGram_ne_zero B).isUnit
  have hcomm := inv_mul_comm hu h2
  have h3t : (A + B)ᵀ * A = A := by
    have := congrArg transpose h3
    rwa [transpose_mul, hs] at this
  have hgA : chart A B * A = (A + B) * ((chartGram B)⁻¹ * A) := by
    rw [chart, Matrix.mul_assoc, h3t, Matrix.mul_assoc]
  have hT : A * chart A B * A + 1 - A = (chartGram B)⁻¹ * A + 1 - A := by
    rw [Matrix.mul_assoc, hgA, ← Matrix.mul_assoc, h3, hcomm, ← Matrix.mul_assoc, hA]
  have key : (chartGram B)⁻¹ * A * (chartGram B * A + 1 - A) = A := by
    rw [add_sub_assoc, Matrix.mul_add, Matrix.mul_assoc _ A, ← Matrix.mul_assoc A, ← h2,
      Matrix.mul_assoc _ A, hA, nonsing_inv_mul_cancel_left _ _ hu, Matrix.mul_assoc _ A,
      Matrix.mul_sub, Matrix.mul_one, hA, sub_self, Matrix.mul_zero, add_zero]
  have hinv : ((chartGram B)⁻¹ * A + 1 - A) * (chartGram B * A + 1 - A) = 1 := by
    have h0 : (1 - A) * (chartGram B * A) = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc, ← h2, Matrix.mul_assoc, hA,
        sub_self]
    rw [add_sub_assoc, Matrix.add_mul, add_sub_assoc (chartGram B * A), ← add_sub_assoc, key,
      add_sub_assoc (chartGram B * A), Matrix.mul_add, h0,
      (IsIdempotentElem.one_sub hA).eq, zero_add, add_sub_cancel]
  refine ⟨by rw [hT]; exact det_ne_zero_of_right_inverse hinv, ?_⟩
  rw [chartInv, hT, inv_eq_right_inv hinv, Matrix.mul_assoc (1 - A), hgA, Matrix.mul_assoc,
    Matrix.mul_assoc (A + B), key, h4, Matrix.sub_mul, Matrix.one_mul, h3, add_sub_cancel_left]

/-- A projection `X` of rank `k` with `A X A + 1 - A` invertible is `g(h(X))`. -/
lemma eq_chart_of_det_ne_zero (hA : A ∈ projMatrices k m) (hX : X ∈ projMatrices k m)
    (hT : (A * X * A + 1 - A).det ≠ 0) :
    chartInv A X ∈ horizontal A ∧ chart A (chartInv A X) = X := by
  obtain ⟨-, hi, -⟩ := id hA
  set T := A * X * A + 1 - A with hTdef
  have hu : IsUnit T.det := hT.isUnit
  have hTA : T * A = A * X * A := by
    simp [hTdef, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, hi]
  have hAT : A * T = A * X * A := by
    simp [hTdef, Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc, hi]
  have hcomm : T⁻¹ * A = A * T⁻¹ := inv_mul_comm hu (hTA.trans hAT.symm)
  have hB : chartInv A X ∈ horizontal A := by
    have : chartInv A X = (1 - A) * (X * A * T⁻¹) * A := by
      rw [chartInv, ← hTdef]
      simp only [Matrix.mul_assoc, hcomm]
      rw [← Matrix.mul_assoc A A, hi]
    rw [this]
    exact sandwich_mem_horizontal hi _
  refine ⟨hB, ?_⟩
  have hJT : (A + chartInv A X) * T = X * A := by
    rw [Matrix.add_mul, hAT, chartInv, ← hTdef, nonsing_inv_mul_cancel_right _ _ hu,
      Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
  have hXJ : X * (A + chartInv A X) = A + chartInv A X := by
    have h : X * (A + chartInv A X) * T = (A + chartInv A X) * T := by
      rw [Matrix.mul_assoc, hJT, ← Matrix.mul_assoc, hX.2.1]
    have := congrArg (· * T⁻¹) h
    simpa only [mul_nonsing_inv_cancel_right _ _ hu] using this
  have hg := chart_mem hA hB
  have hXg : X * chart A (chartInv A X) = chart A (chartInv A X) := by
    rw [chart, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hXJ]
  have hgX : chart A (chartInv A X) * X = chart A (chartInv A X) := by
    have := congrArg transpose hXg
    rwa [transpose_mul, hg.1, hX.1] at this
  set D := X - chart A (chartInv A X) with hD
  have hDt : Dᵀ = D := by rw [hD, transpose_sub, hX.1, hg.1]
  have hDD : D * D = D := by
    rw [hD, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hX.2.1, hXg, hgX, hg.2.1, sub_self,
      sub_zero]
  have hD0 : D = 0 := by
    rw [← trace_conjTranspose_mul_self_eq_zero_iff, conjTranspose_eq_transpose_of_trivial, hDt,
      hDD, hD, trace_sub, hX.2.2, hg.2.2, sub_self]
  exact (sub_eq_zero.1 hD0).symm

/-! ### Smoothness -/

/-- Transposition as a continuous linear map. -/
def transposeCLM (m : ℕ) : Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  (transposeLinearEquiv (Fin m) (Fin m) ℝ ℝ).toLinearMap.toContinuousLinearMap

/-- Matrix inversion is smooth at the invertible matrices. -/
lemma contDiffAt_matrix_inv {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.det ≠ 0) :
    ContDiffAt ℝ ∞ (fun N : Matrix (Fin m) (Fin m) ℝ ↦ N⁻¹) M := by
  obtain ⟨u, hu⟩ := (isUnit_iff_isUnit_det M).2 hM.isUnit
  have : (fun N : Matrix (Fin m) (Fin m) ℝ ↦ N⁻¹) = Ring.inverse :=
    funext fun N ↦ nonsing_inv_eq_ringInverse N
  rw [this, ← hu]
  exact contDiffAt_ringInverse ℝ u

/-- The chart is smooth. -/
lemma contDiff_chart (A : Matrix (Fin m) (Fin m) ℝ) : ContDiff ℝ ∞ (chart A) := by
  have ht : ContDiff ℝ ∞ fun B : Matrix (Fin m) (Fin m) ℝ ↦ Bᵀ := (transposeCLM m).contDiff
  have hJ : ContDiff ℝ ∞ fun B : Matrix (Fin m) (Fin m) ℝ ↦ A + B := contDiff_const.add contDiff_id
  have hS : ContDiff ℝ ∞ (chartGram (m := m)) := contDiff_const.add (ht.mul contDiff_id)
  have hSi : ContDiff ℝ ∞ fun B : Matrix (Fin m) (Fin m) ℝ ↦ (chartGram B)⁻¹ :=
    contDiff_iff_contDiffAt.2 fun B ↦
      (contDiffAt_matrix_inv (det_chartGram_ne_zero B)).comp B hS.contDiffAt
  exact (hJ.mul hSi).mul (ht.comp hJ)

/-- The inverse of the chart is smooth where `A X A + 1 - A` is invertible. -/
lemma contDiffAt_chartInv (hT : (A * X * A + 1 - A).det ≠ 0) :
    ContDiffAt ℝ ∞ (chartInv A) X := by
  have hT' : ContDiff ℝ ∞ fun Y : Matrix (Fin m) (Fin m) ℝ ↦ A * Y * A + 1 - A :=
    (((contDiff_const.mul contDiff_id).mul contDiff_const).add contDiff_const).sub contDiff_const
  have hN : ContDiff ℝ ∞ fun Y : Matrix (Fin m) (Fin m) ℝ ↦ (1 - A) * Y * A :=
    (contDiff_const.mul contDiff_id).mul contDiff_const
  exact hN.contDiffAt.mul ((contDiffAt_matrix_inv hT).comp X hT'.contDiffAt)

/-! ### The tangent space -/

/-- The kernel of the differential of the equations `Aᵀ - A`, `A² - A`, `tr A - k` at `A`. -/
def tangent (A : Matrix (Fin m) (Fin m) ℝ) : Submodule ℝ (Matrix (Fin m) (Fin m) ℝ) where
  carrier := {V | Vᵀ = V ∧ A * V + V * A = V ∧ V.trace = 0}
  add_mem' {V W} hV hW := by
    refine ⟨by rw [transpose_add, hV.1, hW.1], ?_, by rw [trace_add, hV.2.2, hW.2.2, add_zero]⟩
    rw [Matrix.mul_add, Matrix.add_mul, add_add_add_comm, hV.2.1, hW.2.1]
  zero_mem' := by simp
  smul_mem' c V hV := by
    refine ⟨by rw [transpose_smul, hV.1], ?_, by rw [trace_smul, hV.2.2, smul_zero]⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hV.2.1]

/-- For `B` in the parameter space, `B + Bᵀ` is a tangent vector with `(1 - A) (B + Bᵀ) A = B`. -/
lemma add_transpose_mem_tangent (hs : Aᵀ = A) (hA : A * A = A) (hB : B ∈ horizontal A) :
    B + Bᵀ ∈ tangent A ∧ (1 - A) * (B + Bᵀ) * A = B := by
  have hAB := mul_eq_zero_of_mem hA hB
  have hBA := mul_eq_self_of_mem hA hB
  obtain ⟨hBtA, hABt⟩ := transpose_mul_of_mem hs hA hB
  have htr : B.trace = 0 := by
    rw [← hBA, trace_mul_comm, hAB, trace_zero]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [transpose_add, transpose_transpose, add_comm]
  · rw [Matrix.mul_add, Matrix.add_mul, hAB, hABt, hBA, hBtA, zero_add, add_zero, add_comm]
  · rw [trace_add, trace_transpose, htr, add_zero]
  · rw [Matrix.mul_add, Matrix.add_mul, (hB : (1 - A) * B * A = B), Matrix.mul_assoc, hBtA,
      Matrix.mul_zero, add_zero]

/-- A tangent vector `V` is `B + Bᵀ` with `B = (1 - A) V A`. -/
lemma eq_add_transpose_of_mem_tangent (hs : Aᵀ = A) (hA : A * A = A) {V}
    (hV : V ∈ tangent A) : (1 - A) * V * A + ((1 - A) * V * A)ᵀ = V := by
  obtain ⟨hVs, hVA, -⟩ := hV
  have h0 : A * V * A = 0 := by
    have h := congrArg (fun W ↦ A * W * A) hVA
    simp only [Matrix.mul_add, Matrix.add_mul] at h
    rw [← Matrix.mul_assoc A A V, hA, Matrix.mul_assoc A (V * A) A, Matrix.mul_assoc V A A, hA,
      ← Matrix.mul_assoc A V A] at h
    exact left_eq_add.1 h.symm
  have ht : ((1 - A) * V * A)ᵀ = A * V * (1 - A) := by
    rw [transpose_mul, transpose_mul, transpose_sub, transpose_one, hs, hVs, Matrix.mul_assoc]
  rw [ht, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, h0,
    sub_zero, sub_zero, add_comm]
  exact hVA

/-- The isomorphism `B ↦ B + Bᵀ` from the parameter space to the tangent space. -/
def horizontalEquivTangent (hs : Aᵀ = A) (hA : A * A = A) : horizontal A ≃ₗ[ℝ] tangent A where
  toFun B := ⟨B.val + B.valᵀ, (add_transpose_mem_tangent hs hA B.property).1⟩
  map_add' B C := Subtype.ext <| by
    simp only [Submodule.coe_add, transpose_add]; abel
  map_smul' c B := Subtype.ext <| by simp
  invFun V := toHorizontal hA V.val
  left_inv B := Subtype.ext (add_transpose_mem_tangent hs hA B.property).2
  right_inv V := Subtype.ext (eq_add_transpose_of_mem_tangent hs hA V.property)

/-- The tangent space at `A` has dimension `k (m - k)`. -/
lemma finrank_tangent (hk : k ≤ m) (hA : A ∈ projMatrices k m) :
    Module.finrank ℝ (tangent A) = k * (m - k) := by
  rw [← (horizontalEquivTangent hA.1 hA.2.1).finrank_eq, finrank_horizontal hk hA]

end AlgebraicDesigns.Grassmannian
