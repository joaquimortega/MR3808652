/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.Designs.Main
public import AlgebraicDesigns.Examples.GrassmannianConnected

/-!
# Designs in Grassmannians

The Grassmannian `G(k, ℝᵐ)`, as the set of the orthogonal projections of rank `k` in the space of
matrices, is an algebraic manifold of dimension `k (m - k)`. The paper's theorem gives the
conjecture of Kane (reference [21]). See `blueprint/M10_Grassmannian.md`. The matrix facts
are in `AlgebraicDesigns/Examples/GrassmannianChart.lean` (chart, tangent space) and
`AlgebraicDesigns/Examples/GrassmannianConnected.lean` (connectedness).

## Implementation notes

* The submanifold property is proved with the explicit charts `B ↦ J S⁻¹ Jᵀ`; they are defined
  on the whole parameter space.
-/

open MeasureTheory Metric Set Filter Topology RealSampling
open scoped ENNReal NNReal ContDiff Matrix.Norms.Operator

@[expose] public noncomputable section

namespace AlgebraicDesigns

variable {m : ℕ}

/-- A point of `ℝ^{m²}` as a matrix. -/
def toMatrix (x : Rn (m * m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ x (finProdFinEquiv (i, j))

/-- The Grassmannian of the subspaces of dimension `k` of `ℝᵐ`: the matrices of the orthogonal
projections of rank `k`. -/
def grassmannian (k m : ℕ) : Set (Rn (m * m)) :=
  {x | (toMatrix x).transpose = toMatrix x ∧ toMatrix x * toMatrix x = toMatrix x ∧
    (toMatrix x).trace = k}

/-- The entry `(i, j)` of the generic matrix. -/
def entryPoly (i j : Fin m) : MvPolynomial (Fin (m * m)) ℝ :=
  MvPolynomial.X (finProdFinEquiv (i, j))

/-- The equations of the Grassmannian: `Aᵀ = A`, `A² = A`, `tr A = k`. -/
def grassmannianPoly (k m : ℕ) :
    (Fin m × Fin m) ⊕ (Fin m × Fin m) ⊕ Unit → MvPolynomial (Fin (m * m)) ℝ
  | .inl (i, j) => entryPoly j i - entryPoly i j
  | .inr (.inl (i, j)) => ∑ l, entryPoly i l * entryPoly l j - entryPoly i j
  | .inr (.inr _) => ∑ l, entryPoly l l - MvPolynomial.C (k : ℝ)

/-- The values of the equations `Aᵀ = A`. -/
lemma evalAt_grassmannianPoly_inl (k : ℕ) (i j : Fin m) :
    evalAt (grassmannianPoly k m (.inl (i, j))) =
      fun y ↦ toMatrix y j i - toMatrix y i j := by
  funext y; simp [evalAt, grassmannianPoly, entryPoly, toMatrix]

/-- The values of the equations `A² = A`. -/
lemma evalAt_grassmannianPoly_inr_inl (k : ℕ) (i j : Fin m) :
    evalAt (grassmannianPoly k m (.inr (.inl (i, j)))) =
      fun y ↦ ∑ l, toMatrix y i l * toMatrix y l j - toMatrix y i j := by
  funext y; simp [evalAt, grassmannianPoly, entryPoly, toMatrix]

/-- The values of the equation `tr A = k`. -/
lemma evalAt_grassmannianPoly_inr_inr (k : ℕ) (u : Unit) :
    evalAt (grassmannianPoly k m (.inr (.inr u))) =
      fun y ↦ ∑ l, toMatrix y l l - (k : ℝ) := by
  funext y; simp [evalAt, grassmannianPoly, entryPoly, toMatrix]

/-- The Grassmannian is the set of all the common zeros of its equations. -/
theorem grassmannian_eq_zeroSet (k m : ℕ) :
    grassmannian k m = zeroSet (grassmannianPoly k m) := by
  ext x
  constructor
  · rintro ⟨h1, h2, h3⟩ (⟨i, j⟩ | ⟨i, j⟩ | u)
    · rw [evalAt_grassmannianPoly_inl]
      exact sub_eq_zero.2 (congrFun (congrFun h1 i) j)
    · rw [evalAt_grassmannianPoly_inr_inl]
      exact sub_eq_zero.2 (congrFun (congrFun h2 i) j)
    · rw [evalAt_grassmannianPoly_inr_inr]
      exact sub_eq_zero.2 h3
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      have h1 : evalAt (grassmannianPoly k m (.inl (i, j))) x = 0 := h _
      rw [evalAt_grassmannianPoly_inl] at h1
      exact sub_eq_zero.1 h1
    · ext i j
      have h2 : evalAt (grassmannianPoly k m (.inr (.inl (i, j)))) x = 0 := h _
      rw [evalAt_grassmannianPoly_inr_inl] at h2
      exact sub_eq_zero.1 h2
    · have h3 : evalAt (grassmannianPoly k m (.inr (.inr ()))) x = 0 := h _
      rw [evalAt_grassmannianPoly_inr_inr] at h3
      exact sub_eq_zero.1 h3

/-! ### Transfer from matrices -/

open Grassmannian

/-- `toMatrix` as a linear equivalence. -/
def toMatrixEquiv : Rn (m * m) ≃ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ where
  toFun := toMatrix
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun A := WithLp.toLp 2 fun l ↦ A (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2
  left_inv x := by
    ext l
    change x (finProdFinEquiv (finProdFinEquiv.symm l)) = x l
    rw [Equiv.apply_symm_apply]
  right_inv A := by ext i j; simp [toMatrix]

/-- `toMatrix` as a continuous linear equivalence. -/
def toMatrixCLE : Rn (m * m) ≃L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  toMatrixEquiv.toContinuousLinearEquiv

/-- The Grassmannian is the image of the projections of rank `k` in `ℝ^{m²}`. -/
lemma grassmannian_eq_image (k m : ℕ) :
    grassmannian k m = toMatrixCLE.symm '' projMatrices k m := by
  rw [ContinuousLinearEquiv.image_symm_eq_preimage]
  rfl

/-- The Grassmannian is compact. -/
lemma isCompact_grassmannian (k m : ℕ) : IsCompact (grassmannian k m) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h : IsClosed (projMatrices k m) := by
      refine (isClosed_eq ?_ continuous_id).inter
        ((isClosed_eq ?_ continuous_id).inter (isClosed_eq ?_ continuous_const))
      · exact continuous_id.matrix_transpose
      · exact continuous_id.matrix_mul continuous_id
      · exact continuous_id.matrix_trace
    exact h.preimage (toMatrixCLE (m := m)).continuous
  · refine (Metric.isBounded_closedBall (x := (0 : Rn (m * m))) (r := Real.sqrt k)).subset
      fun x hx ↦ ?_
    rw [mem_closedBall_zero_iff]
    refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    obtain ⟨hs, hi, ht⟩ := hx
    calc ‖x‖ ^ 2 = ∑ p : Fin m × Fin m, toMatrix x p.1 p.2 ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          exact (Fintype.sum_equiv finProdFinEquiv _ _ fun _ ↦ rfl).symm
      _ = ((toMatrix x).transpose * toMatrix x).trace := by
          rw [Fintype.sum_prod_type_right]
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
      _ = k := by rw [hs, hi, ht]

/-- There are projections of every rank `k ≤ m`. -/
lemma nonempty_projMatrices {k m : ℕ} (hk : k ≤ m) : (projMatrices k m).Nonempty := by
  refine ⟨Matrix.diagonal fun i ↦ if i.val < k then 1 else 0, Matrix.diagonal_transpose _, ?_, ?_⟩
  · rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    split_ifs <;> simp
  · rw [Matrix.trace_diagonal, Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right hk]

/-- The Grassmannian is connected. -/
lemma isConnected_grassmannian {k m : ℕ} (hk : k ≤ m) : IsConnected (grassmannian k m) := by
  rw [grassmannian_eq_image]
  exact ((isPathConnected_projMatrices (nonempty_projMatrices hk)).image
    (toMatrixCLE (m := m)).symm.continuous).isConnected

/-! ### The charts -/

/-- The Grassmannian is a submanifold of dimension `k (m - k)`. -/
lemma isSmoothSubmanifold_grassmannian {k m : ℕ} (hk : k ≤ m) :
    IsSmoothSubmanifold (k * (m - k)) (grassmannian k m) := by
  intro x hx
  set e := toMatrixCLE (m := m)
  set A := e x with hAdef
  have hA : A ∈ projMatrices k m := hx
  obtain ⟨φ⟩ : Nonempty (Rn (k * (m - k)) ≃ₗ[ℝ] horizontal A) :=
    ⟨LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin, finrank_horizontal hk hA])⟩
  let ψ : Rn (k * (m - k)) →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    ((horizontal A).subtype.comp φ.toLinearMap).toContinuousLinearMap
  let π : Matrix (Fin m) (Fin m) ℝ →L[ℝ] Rn (k * (m - k)) :=
    (φ.symm.toLinearMap.comp (toHorizontal hA.2.1)).toContinuousLinearMap
  set g := fun u ↦ e.symm (chart A (ψ u)) with hg
  set h := fun y ↦ π (chartInv A (e y)) with hh
  set U := {y | (A * e y * A + 1 - A).det ≠ 0} with hU
  have hπ (u) : π (ψ u) = u := by
    change φ.symm (toHorizontal hA.2.1 (φ u).val) = u
    rw [toHorizontal_coe, φ.symm_apply_apply]
  have hgU (u) : g u ∈ U ∧ h (g u) = u := by
    have := det_chart_and_chartInv hA.1 hA.2.1 (B := ψ u) (φ u).property
    simp only [hU, hh, hg, mem_ofPred_eq, e.apply_symm_apply, this.2, hπ, and_true]
    exact this.1
  have hgs : ContDiff ℝ ∞ g := e.symm.contDiff.comp ((contDiff_chart A).comp ψ.contDiff)
  have hhs (y) (hy : y ∈ U) : ContDiffAt ℝ ∞ h y :=
    π.contDiff.contDiffAt.comp y ((contDiffAt_chartInv hy).comp y e.contDiff.contDiffAt)
  have hUo : IsOpen U := by
    refine isOpen_ne_fun (Continuous.matrix_det ?_) continuous_const
    exact (((continuous_const.matrix_mul e.continuous).matrix_mul continuous_const).add
      continuous_const).sub continuous_const
  have hxU : x ∈ U := by
    simp only [hU, mem_ofPred_eq, ← hAdef, hA.2.1, add_sub_cancel_left, Matrix.det_one]
    exact one_ne_zero
  refine ⟨U, univ, g, h, hUo, hxU, isOpen_univ, hgs.contDiffOn, fun u _ ↦ ?_, ?_,
    fun y hy ↦ (hhs y hy.2).continuousAt.continuousWithinAt, fun u _ ↦ (hgU u).2⟩
  · have h1 := ((hhs _ (hgU u).1).differentiableAt (by simp)).hasFDerivAt.comp u
      (hgs.differentiable (by simp) u).hasFDerivAt
    have h2 : h ∘ g = id := funext fun v ↦ (hgU v).2
    rw [h2] at h1
    have h3 := h1.unique (hasFDerivAt_id u)
    exact Function.LeftInverse.injective (g := fderiv ℝ h (g u)) fun v ↦ DFunLike.congr_fun h3 v
  · rw [image_univ]
    refine Subset.antisymm ?_ fun y hy ↦ ?_
    · rintro _ ⟨u, rfl⟩
      refine ⟨?_, (hgU u).1⟩
      rw [grassmannian_eq_image]
      exact mem_image_of_mem _ (chart_mem hA (φ u).property)
    · have := eq_chart_of_det_ne_zero hA (X := e y) hy.1 hy.2
      refine ⟨φ.symm ⟨_, this.1⟩, ?_⟩
      have hψ : ψ (φ.symm ⟨_, this.1⟩) = chartInv A (e y) :=
        congrArg Subtype.val (φ.apply_symm_apply ⟨_, this.1⟩)
      simp only [hg, hψ, this.2, e.symm_apply_apply]

/-! ### The rank of the equations -/

/-- The entry `(i, j)` as a linear form. -/
def entryCLM (i j : Fin m) : Rn (m * m) →L[ℝ] ℝ := EuclideanSpace.proj (finProdFinEquiv (i, j))

/-- The derivative of a matrix entry. -/
lemma hasFDerivAt_entry (i j : Fin m) (x : Rn (m * m)) :
    HasFDerivAt (fun y ↦ toMatrix y i j) (entryCLM i j) x :=
  (entryCLM i j).hasFDerivAt

/-- The derivative of the equations `Aᵀ = A`. -/
lemma fderiv_grassmannianPoly_inl (k : ℕ) (i j : Fin m) (x v : Rn (m * m)) :
    fderiv ℝ (evalAt (grassmannianPoly k m (.inl (i, j)))) x v =
      toMatrix v j i - toMatrix v i j := by
  rw [evalAt_grassmannianPoly_inl, 
    ((hasFDerivAt_entry j i x).fun_sub (hasFDerivAt_entry i j x)).fderiv]
  rfl

/-- The derivative of the equations `A² = A`. -/
lemma fderiv_grassmannianPoly_inr_inl (k : ℕ) (i j : Fin m) (x v : Rn (m * m)) :
    fderiv ℝ (evalAt (grassmannianPoly k m (.inr (.inl (i, j))))) x v =
      (toMatrix x * toMatrix v + toMatrix v * toMatrix x) i j - toMatrix v i j := by
  have hd := (HasFDerivAt.fun_sum (u := Finset.univ) fun l _ ↦
    (hasFDerivAt_entry i l x).fun_mul (hasFDerivAt_entry l j x)).fun_sub (hasFDerivAt_entry i j x)
  rw [evalAt_grassmannianPoly_inr_inl, hd.fderiv]
  simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, add_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
  congr 2
  exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- The derivative of the equation `tr A = k`. -/
lemma fderiv_grassmannianPoly_inr_inr (k : ℕ) (x v : Rn (m * m)) :
    fderiv ℝ (evalAt (grassmannianPoly k m (.inr (.inr ())))) x v = (toMatrix v).trace := by
  have hd := (HasFDerivAt.fun_sum (u := Finset.univ) fun l _ ↦
    hasFDerivAt_entry l l x).sub_const (k : ℝ)
  rw [evalAt_grassmannianPoly_inr_inr, hd.fderiv, FunLike.coe_sum, Finset.sum_apply]
  rfl

/-- At the points of the Grassmannian the gradients of the equations span a space of dimension
`m² - k (m - k)`. -/
lemma finrank_span_gradient_grassmannianPoly {k m : ℕ} (hk : k ≤ m) {x : Rn (m * m)}
    (hx : x ∈ grassmannian k m) :
    Module.finrank ℝ (Submodule.span ℝ
      (range fun i ↦ gradient (evalAt (grassmannianPoly k m i)) x)) + k * (m - k) = m * m := by
  set S := Submodule.span ℝ (range fun i ↦ gradient (evalAt (grassmannianPoly k m i)) x) with hS
  set e := toMatrixEquiv (m := m)
  have hA : e x ∈ projMatrices k m := hx
  have hmem (v) : v ∈ Sᗮ ↔
      ∀ i, fderiv ℝ (evalAt (grassmannianPoly k m i)) x v = 0 := by
    rw [hS, ← Submodule.span_singleton_le_iff_mem, ← Submodule.isOrtho_iff_le,
      Submodule.isOrtho_comm, Submodule.isOrtho_span]
    simp only [mem_range, mem_singleton_iff, forall_exists_index, forall_apply_eq_imp_iff,
      forall_eq, inner_gradient_left]
  have hker : Sᗮ = (tangent (e x)).map (e.symm : _ →ₗ[ℝ] Rn (m * m)) := by
    ext v
    rw [hmem, Submodule.mem_map_equiv, e.symm_symm]
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · ext i j
        have := h (.inl (i, j))
        rw [fderiv_grassmannianPoly_inl] at this
        exact sub_eq_zero.1 this
      · ext i j
        have := h (.inr (.inl (i, j)))
        rw [fderiv_grassmannianPoly_inr_inl] at this
        exact sub_eq_zero.1 this
      · exact (fderiv_grassmannianPoly_inr_inr k x v).symm.trans (h (.inr (.inr ())))
    · rintro ⟨h1, h2, h3⟩ (⟨i, j⟩ | ⟨i, j⟩ | _)
      · rw [fderiv_grassmannianPoly_inl]
        exact sub_eq_zero.2 (congrFun (congrFun h1 i) j)
      · rw [fderiv_grassmannianPoly_inr_inl]
        exact sub_eq_zero.2 (congrFun (congrFun h2 i) j)
      · exact (fderiv_grassmannianPoly_inr_inr k x v).trans h3
  have h := Submodule.finrank_add_finrank_orthogonal S
  rwa [hker, LinearEquiv.finrank_map_eq, finrank_tangent hk hA, finrank_euclideanSpace_fin] at h

/-- The Grassmannian is an algebraic manifold of dimension `k (m - k)`. -/
theorem isAlgebraicManifold_grassmannian {k m : ℕ} (hk : k ≤ m) :
    IsAlgebraicManifold (k * (m - k)) (grassmannianPoly k m) (grassmannian k m) :=
  ⟨isCompact_grassmannian k m, isConnected_grassmannian hk, isSmoothSubmanifold_grassmannian hk,
    (grassmannian_eq_zeroSet k m).subset, fun _ hx ↦ finrank_span_gradient_grassmannianPoly hk hx⟩

/-- **Designs in the Grassmannian**: there are `t`-designs in `G(k, ℝᵐ)` with `N` points for all
`N ≥ C t^{k(m-k)}`, and a `t`-design has at least `c t^{k(m-k)}` points. -/
theorem exists_isDesign_grassmannian {k m : ℕ} (hk : k ≤ m) :
    (∃ C : ℝ, 0 < C ∧ ∀ t N : ℕ, 1 ≤ N → C * (t : ℝ) ^ (k * (m - k)) ≤ N →
      ∃ x : Fin N → grassmannian k m, IsDesign (k * (m - k)) (grassmannian k m) t x) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ (t N : ℕ) (x : Fin N → grassmannian k m),
      IsDesign (k * (m - k)) (grassmannian k m) t x → c * (t : ℝ) ^ (k * (m - k)) ≤ N := by
  have h := isAlgebraicManifold_grassmannian hk
  exact ⟨theorem2_2 h, proposition2_1 h.isCompact h.isConnected.nonempty h.isSmoothSubmanifold⟩

end AlgebraicDesigns
