/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.Defs
public import RealSampling.Geometry.Charts
public import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# The tangential gradient of a polynomial

The normal space at a point of an algebraic manifold is spanned by the gradients of the polynomials
that define it. The determinants of Gram and Schmidt give an orthogonal family of vectors of
polynomials, and with them the tangential gradient of a polynomial is, up to a positive polynomial
factor, a vector of polynomials. See `blueprint/M02_Normal.md`.

## Implementation notes

* SIMPLIFICATION: the description of the tangent space uses the tangent cones of the maps `p i`
  and of a parametrization of `M`; neither compactness nor a graph chart is needed.
* The properties of the determinants of Gram and Schmidt are proved for vectors of `ℝⁿ`, and
  transferred to polynomials with `RingHom.map_det`.
* SIMPLIFICATION: the dependent case of formula (7) is not treated through the dependence of the
  gradients: one splits on whether some `u_k` vanishes.
* SIMPLIFICATION (NOTEBOOK): the paper takes the supremum over the sets of `n - d` indices and
  compares it with the sum. The sum itself is a vector of polynomials, so it is used directly, and
  it runs over all the maps `Fin (n - d) → ι`.
-/

open MeasureTheory Metric Set Filter Topology RealSampling
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

variable {n d : ℕ} {ι : Type*} {p : ι → MvPolynomial (Fin n) ℝ} {M : Set (Rn n)}

/-- The derivative of the evaluation of a polynomial is given by its partial derivatives. -/
private lemma hasFDerivAt_evalAt (P : MvPolynomial (Fin n) ℝ) (x : Rn n) :
    HasFDerivAt (evalAt P) (∑ j, evalAt (MvPolynomial.pderiv j P) x •
      (EuclideanSpace.proj j : Rn n →L[ℝ] ℝ)) x := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : evalAt (MvPolynomial.C a : MvPolynomial (Fin n) ℝ) = fun _ ↦ a := by
      ext; simp [evalAt]
    rw [this]
    simpa using hasFDerivAt_const (𝕜 := ℝ) a x
  | add p q hp hq =>
    convert hp.add hq using 1
    · ext y; simp [evalAt]
    · simp [evalAt, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : HasFDerivAt (fun y : Rn n ↦ y i) (EuclideanSpace.proj i : Rn n →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj i : Rn n →L[ℝ] ℝ).hasFDerivAt
    convert hp.mul hX using 1
    · ext y; simp [evalAt]
    · ext v
      have h5 : ∀ j, evalAt (MvPolynomial.pderiv j (p * MvPolynomial.X i)) x =
          x i * evalAt (MvPolynomial.pderiv j p) x + if i = j then evalAt p x else 0 := by
        intro j
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
        simp only [evalAt, map_add, map_mul, MvPolynomial.eval_X, Pi.single_apply,
          apply_ite (MvPolynomial.eval fun k ↦ x k), map_zero, mul_ite, mul_one, mul_zero]
        ring
      have hs : ∀ c : Fin n → ℝ, (∑ j, c j • (EuclideanSpace.proj j : Rn n →L[ℝ] ℝ)) v =
          ∑ j, c j * v j := fun c ↦ by simp
      rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, hs, hs]
      simp only [h5, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, PiLp.proj_apply,
        smul_eq_mul]
      exact add_comm _ _

/-- The `j`-th coordinate of the gradient of a polynomial is its `j`-th partial derivative. -/
theorem gradient_evalAt_apply (P : MvPolynomial (Fin n) ℝ) (x : Rn n) (j : Fin n) :
    gradient (evalAt P) x j = evalAt (MvPolynomial.pderiv j P) x := by
  have h1 : gradient (evalAt P) x j =
      inner ℝ (gradient (evalAt P) x) (EuclideanSpace.single j 1) := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [h1, inner_gradient_left, (hasFDerivAt_evalAt P x).fderiv]
  simp

/-- The tangent space is orthogonal to the gradients of the polynomials that vanish on `M`. -/
private lemma tangentSpaceAt_le_orthogonal (hM : IsAlgebraicManifold d p M) {x : Rn n}
    (hx : x ∈ M) :
    tangentSpaceAt M x ≤ (Submodule.span ℝ (range fun i ↦ gradient (evalAt (p i)) x))ᗮ := by
  have hdiff : ∀ i, HasFDerivAt (evalAt (p i)) (fderiv ℝ (evalAt (p i)) x) x := fun i ↦
    ((contDiff_eval (p i)).differentiable (by simp) x).hasFDerivAt
  refine Submodule.span_le.2 fun y hy ↦ ?_
  refine (Submodule.mem_orthogonal _ _).2 fun w hw ↦ ?_
  have h2 : Submodule.span ℝ (range fun i ↦ gradient (evalAt (p i)) x) ≤ (ℝ ∙ y)ᗮ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    refine Submodule.mem_orthogonal_singleton_iff_inner_left.2 ?_
    rw [inner_gradient_left]
    have h3 := (hdiff i).hasFDerivWithinAt.mapsTo_tangent_cone (s := M) hy
    have h4 : evalAt (p i) '' M ⊆ {0} := by
      rintro _ ⟨z, hz, rfl⟩; exact hM.subset_zeroSet hz i
    have h5 := tangentConeAt_mono h4 h3
    rw [show evalAt (p i) x = 0 from hM.subset_zeroSet hx i] at h5
    simpa using tangentConeAt_subset_zero (fun h ↦ by
      obtain ⟨y, hy, hne⟩ := (accPt_iff_nhds.1 h) univ univ_mem
      exact hne hy.2) h5
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 (h2 hw)

/-- The tangent space of a `d`-dimensional submanifold has dimension at least `d`: it contains the
image of the differential of a parametrization. -/
private lemma le_finrank_tangentSpaceAt (hs : IsSmoothSubmanifold d M) {x : Rn n} (hx : x ∈ M) :
    d ≤ Module.finrank ℝ (tangentSpaceAt M x) := by
  obtain ⟨U, V, g, h, -, hxU, hV, hg, hinj, him, -, -⟩ := hs x hx
  obtain ⟨u, hu, rfl⟩ : x ∈ g '' V := him ▸ ⟨hx, hxU⟩
  have hgd : HasFDerivAt g (fderiv ℝ g u) u :=
    ((hg.contDiffAt (hV.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have h4 : LinearMap.range (fderiv ℝ g u : Rn d →ₗ[ℝ] Rn n) ≤ tangentSpaceAt M (g u) := by
    rintro _ ⟨w, rfl⟩
    refine Submodule.subset_span ?_
    have h5 : w ∈ tangentConeAt ℝ V u := by
      rw [tangentConeAt_of_mem_nhds (hV.mem_nhds hu)]; trivial
    exact tangentConeAt_mono (him.subset.trans inter_subset_left)
      (hgd.hasFDerivWithinAt.mapsTo_tangent_cone h5)
  have h6 := Submodule.finrank_mono h4
  rwa [LinearMap.finrank_range_of_inj (hinj u hu), finrank_euclideanSpace_fin] at h6

/-- At a point of `M` the orthogonal complement of the gradients of the polynomials `p i` has
dimension `d`. -/
theorem IsAlgebraicManifold.finrank_orthogonal_span_gradient (hM : IsAlgebraicManifold d p M)
    {x : Rn n} (hx : x ∈ M) :
    Module.finrank ℝ (Submodule.span ℝ (range fun i ↦ gradient (evalAt (p i)) x))ᗮ = d := by
  have h1 := (Submodule.span ℝ
    (range fun i ↦ gradient (evalAt (p i)) x)).finrank_add_finrank_orthogonal
  have h2 := hM.finrank_normal x hx
  rw [finrank_euclideanSpace_fin] at h1
  omega

/-- The tangent space is the orthogonal complement of the gradients of the polynomials `p i`. -/
theorem IsAlgebraicManifold.tangentSpaceAt_eq (hM : IsAlgebraicManifold d p M) {x : Rn n}
    (hx : x ∈ M) :
    tangentSpaceAt M x = (Submodule.span ℝ (range fun i ↦ gradient (evalAt (p i)) x))ᗮ := by
  refine Submodule.eq_of_le_of_finrank_le (tangentSpaceAt_le_orthogonal hM hx) ?_
  rw [hM.finrank_orthogonal_span_gradient hx]
  exact le_finrank_tangentSpaceAt hM.isSmoothSubmanifold hx

/-- The gradient of a polynomial, as a vector of polynomials. -/
def gradPoly (P : MvPolynomial (Fin n) ℝ) (j : Fin n) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.pderiv j P

/-- The inner product of two vectors of polynomials. -/
def dotPoly (U V : Fin n → MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ := ∑ j, U j * V j

/-- The vector `u_i` of the paper for the polynomials `q₀, …, q_{e-1}`: the determinant of Gram and
Schmidt, whose last row has the gradients of `q₀, …, q_i` and whose other rows have their inner
products. Its coordinates are polynomials. -/
def gramSchmidtDet {e : ℕ} (q : Fin e → MvPolynomial (Fin n) ℝ) (i : Fin e) (j : Fin n) :
    MvPolynomial (Fin n) ℝ :=
  Matrix.det (Matrix.of fun (a b : Fin (i + 1)) ↦
    if (a : ℕ) = i then gradPoly (q (Fin.castLE i.isLt b)) j
    else dotPoly (gradPoly (q (Fin.castLE i.isLt b))) (gradPoly (q (Fin.castLE i.isLt a))))

/-- The vector of polynomials (8): `(∏ᵢ |uᵢ|²) ∇P - ∑ᵢ ⟨∇P, uᵢ⟩ uᵢ ∏_{j ≠ i} |u_j|²`. -/
def tangentialPoly {e : ℕ} (q : Fin e → MvPolynomial (Fin n) ℝ) (P : MvPolynomial (Fin n) ℝ)
    (j : Fin n) : MvPolynomial (Fin n) ℝ :=
  (∏ i, dotPoly (gramSchmidtDet q i) (gramSchmidtDet q i)) * gradPoly P j -
    ∑ i, dotPoly (gradPoly P) (gramSchmidtDet q i) * gramSchmidtDet q i j *
      ∏ l ∈ Finset.univ.erase i, dotPoly (gramSchmidtDet q l) (gramSchmidtDet q l)

/-- The determinant of Gram and Schmidt for a family of vectors. -/
private def gsVec {e : ℕ} (v : Fin e → Rn n) (i : Fin e) : Rn n :=
  WithLp.toLp 2 fun j ↦ Matrix.det (Matrix.of fun (a b : Fin (i + 1)) ↦
    if (a : ℕ) = i then v (Fin.castLE i.isLt b) j
    else inner ℝ (v (Fin.castLE i.isLt b)) (v (Fin.castLE i.isLt a)))

/-- The cofactors of the last row of the determinant `gsVec`. They do not involve that row. -/
private def gsCoeff {e : ℕ} (v : Fin e → Rn n) (i : Fin e) (b : Fin (i + 1)) : ℝ :=
  (-1) ^ ((i : ℕ) + b) * Matrix.det (Matrix.of fun (a' b' : Fin i) ↦
    inner ℝ (v (Fin.castLE i.isLt (b.succAbove b'))) (v (Fin.castLE i.isLt a'.castSucc)))

/-- Expansion of the determinant of Gram and Schmidt along its last row `r`. -/
private lemma det_lastRow {e : ℕ} (v : Fin e → Rn n) (i : Fin e) (r : Fin (i + 1) → ℝ) :
    Matrix.det (Matrix.of fun (a b : Fin (i + 1)) ↦ if (a : ℕ) = i then r b
      else inner ℝ (v (Fin.castLE i.isLt b)) (v (Fin.castLE i.isLt a))) =
      ∑ b, gsCoeff v i b * r b := by
  rw [Matrix.det_succ_row _ (Fin.last i)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have h : (Matrix.of fun (a b : Fin (i + 1)) ↦ if (a : ℕ) = i then r b
      else inner ℝ (v (Fin.castLE i.isLt b)) (v (Fin.castLE i.isLt a))).submatrix
        (Fin.last i).succAbove b.succAbove = Matrix.of fun (a' b' : Fin i) ↦
    inner ℝ (v (Fin.castLE i.isLt (b.succAbove b'))) (v (Fin.castLE i.isLt a'.castSucc)) := by
    ext a' b'
    simp [Fin.succAbove_last, a'.isLt.ne]
  rw [h, gsCoeff]
  simp only [Matrix.of_apply, Fin.val_last, ite_true]
  ring

/-- `gsVec v i` is a linear combination of `v 0, …, v i`. -/
private lemma gsVec_eq_sum {e : ℕ} (v : Fin e → Rn n) (i : Fin e) :
    gsVec v i = ∑ b, gsCoeff v i b • v (Fin.castLE i.isLt b) := by
  ext j
  simp only [gsVec, det_lastRow v i fun b ↦ v (Fin.castLE i.isLt b) j]
  simp

/-- `gsVec v i` is orthogonal to the vectors `v k` with `k < i`. -/
private lemma inner_gsVec_of_lt {e : ℕ} (v : Fin e → Rn n) {i k : Fin e} (h : k < i) :
    inner ℝ (gsVec v i) (v k) = 0 := by
  rw [gsVec_eq_sum, sum_inner]
  simp only [inner_smul_left, RCLike.conj_to_real]
  rw [← det_lastRow v i fun b ↦ inner ℝ (v (Fin.castLE i.isLt b)) (v k)]
  have hk : (k : ℕ) < i := h
  refine Matrix.det_zero_of_row_eq (i := Fin.last i) (j := ⟨k, by omega⟩) ?_ ?_
  · intro h1
    have := congrArg Fin.val h1
    simp only [Fin.val_last] at this
    omega
  · ext b
    simp [hk.ne]

/-- `gsVec v i` belongs to every subspace that contains `v 0, …, v i`. -/
private lemma gsVec_mem {e : ℕ} (v : Fin e → Rn n) (i : Fin e) (S : Submodule ℝ (Rn n))
    (hS : ∀ k ≤ i, v k ∈ S) : gsVec v i ∈ S := by
  rw [gsVec_eq_sum]
  refine Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (hS _ ?_)
  exact Nat.lt_succ_iff.1 b.isLt

/-- The vectors `gsVec v i` are orthogonal to each other. -/
private lemma inner_gsVec_of_ne {e : ℕ} (v : Fin e → Rn n) {i l : Fin e} (h : i ≠ l) :
    inner ℝ (gsVec v i) (gsVec v l) = 0 := by
  have key : ∀ {i l : Fin e}, l < i → inner ℝ (gsVec v i) (gsVec v l) = 0 := fun {i l} hl ↦ by
    have := gsVec_mem v l (ℝ ∙ gsVec v i)ᗮ fun k hk ↦
      Submodule.mem_orthogonal_singleton_iff_inner_right.2 (inner_gsVec_of_lt v (hk.trans_lt hl))
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 this
  rcases h.lt_or_gt with h | h
  · rw [real_inner_comm]; exact key h
  · exact key h

/-- If the vectors `v` are independent then no `gsVec v i` vanishes. -/
private lemma gsVec_ne_zero {e : ℕ} {v : Fin e → Rn n} (hv : LinearIndependent ℝ v) (i : Fin e) :
    gsVec v i ≠ 0 := by
  intro h0
  rw [gsVec_eq_sum] at h0
  have hv' := hv.comp (Fin.castLE i.isLt : Fin (i + 1) → Fin e) (Fin.castLE_injective _)
  have h1 := Fintype.linearIndependent_iff.1 hv' _ h0 (Fin.last i)
  have hv2 := hv.comp (fun a : Fin i ↦ Fin.castLE i.isLt a.castSucc) fun a b hab ↦ by
    simpa [Fin.ext_iff] using hab
  have h2 := (Matrix.posDef_gram_of_linearIndependent hv2).det_pos
  rw [gsCoeff, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact absurd h1 (pow_ne_zero _ (by norm_num))
  · rw [← Matrix.det_transpose] at h1
    refine h2.ne' (Eq.trans ?_ h1)
    congr 1
    ext a b
    simp [Matrix.gram]

/-- If no `gsVec v i` vanishes then these vectors are a basis of the span of the `v i`. -/
private lemma span_gsVec {e : ℕ} {v : Fin e → Rn n} (hz : ∀ i, gsVec v i ≠ 0) :
    LinearIndependent ℝ (gsVec v) ∧
      Submodule.span ℝ (range (gsVec v)) = Submodule.span ℝ (range v) := by
  have hli : LinearIndependent ℝ (gsVec v) :=
    linearIndependent_of_ne_zero_of_inner_eq_zero hz fun _ _ h ↦ inner_gsVec_of_ne v h
  have hle : Submodule.span ℝ (range (gsVec v)) ≤ Submodule.span ℝ (range v) :=
    Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      exact gsVec_mem v i _ fun k _ ↦ Submodule.subset_span ⟨k, rfl⟩)
  refine ⟨hli, Submodule.eq_of_le_of_finrank_le hle ?_⟩
  rw [finrank_span_eq_card hli]
  exact finrank_range_le_card v

/-- The orthogonal projection on the span of the `v i`, in the orthogonal basis `gsVec v`. -/
private lemma starProjection_span_eq_sum {e : ℕ} {v : Fin e → Rn n} (hz : ∀ i, gsVec v i ≠ 0)
    (y : Rn n) :
    (Submodule.span ℝ (range v)).starProjection y =
      ∑ i, (inner ℝ y (gsVec v i) / inner ℝ (gsVec v i) (gsVec v i)) • gsVec v i := by
  rw [← (span_gsVec hz).2]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
  · exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨l, rfl⟩ := hw
    rw [inner_sub_left, sum_inner, Finset.sum_eq_single l]
    · rw [inner_smul_left]
      have := inner_self_ne_zero (𝕜 := ℝ).2 (hz l)
      simp only [RCLike.conj_to_real]
      field_simp; ring
    · intro i _ hi; rw [inner_smul_left, inner_gsVec_of_ne v hi, mul_zero]
    · simp
  | zero => simp
  | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
  | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]

/-- Formula (7) for vectors, multiplied by `∏ᵢ |uᵢ|²`. -/
private lemma gsVec_formula {e : ℕ} (v : Fin e → Rn n) (y : Rn n) :
    (∏ i, inner ℝ (gsVec v i) (gsVec v i)) • y - ∑ i, (inner ℝ y (gsVec v i) *
      ∏ l ∈ Finset.univ.erase i, inner ℝ (gsVec v l) (gsVec v l)) • gsVec v i =
      (∏ i, inner ℝ (gsVec v i) (gsVec v i)) •
        (Submodule.span ℝ (range v))ᗮ.starProjection y := by
  by_cases hz : ∃ k, gsVec v k = 0
  · obtain ⟨k, hk⟩ := hz
    have h1 : ∏ i, inner ℝ (gsVec v i) (gsVec v i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
    rw [h1, zero_smul, zero_smul, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hik : i = k
    · rw [hik, hk, smul_zero]
    · rw [Finset.prod_eq_zero (i := k) (by simp [Ne.symm hik]) (by simp [hk]), mul_zero,
        zero_smul]
  push Not at hz
  rw [Submodule.starProjection_orthogonal', _root_.sub_apply, one_apply_eq_self,
    starProjection_span_eq_sum hz, smul_sub, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have := inner_self_ne_zero (𝕜 := ℝ).2 (hz i)
  congr 1
  field_simp

/-- The evaluation of `dotPoly` is the inner product of the values. -/
private lemma evalAt_dotPoly (U V : Fin n → MvPolynomial (Fin n) ℝ) (x : Rn n) :
    evalAt (dotPoly U V) x = inner ℝ (WithLp.toLp 2 fun j ↦ evalAt (U j) x : Rn n)
      (WithLp.toLp 2 fun j ↦ evalAt (V j) x) := by
  simp [dotPoly, evalAt, PiLp.inner_apply, mul_comm]

/-- The value of `gradPoly` is the gradient. -/
private lemma toLp_evalAt_gradPoly (P : MvPolynomial (Fin n) ℝ) (x : Rn n) :
    (WithLp.toLp 2 fun j ↦ evalAt (gradPoly P j) x : Rn n) = gradient (evalAt P) x := by
  ext j; exact (gradient_evalAt_apply P x j).symm

/-- The value of `gramSchmidtDet` is `gsVec` of the gradients. -/
private lemma toLp_evalAt_gramSchmidtDet {e : ℕ} (q : Fin e → MvPolynomial (Fin n) ℝ) (i : Fin e)
    (x : Rn n) :
    (WithLp.toLp 2 fun j ↦ evalAt (gramSchmidtDet q i j) x : Rn n) =
      gsVec (fun b ↦ gradient (evalAt (q b)) x) i := by
  ext j
  simp only [gsVec, gramSchmidtDet, evalAt]
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs with h
  · exact (gradient_evalAt_apply _ x j).symm
  · refine (evalAt_dotPoly _ _ x).trans ?_
    rw [toLp_evalAt_gradPoly, toLp_evalAt_gradPoly]

/-- The value of the factor `∏ᵢ |uᵢ|²`. -/
private lemma evalAt_prod_gramSchmidtDet {e : ℕ} (q : Fin e → MvPolynomial (Fin n) ℝ) (x : Rn n) :
    evalAt (∏ i, dotPoly (gramSchmidtDet q i) (gramSchmidtDet q i)) x =
      ∏ i, inner ℝ (gsVec (fun b ↦ gradient (evalAt (q b)) x) i)
        (gsVec (fun b ↦ gradient (evalAt (q b)) x) i) := by
  rw [evalAt, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ (evalAt_dotPoly _ _ x).trans ?_
  rw [toLp_evalAt_gramSchmidtDet]

/-- The value of `tangentialPoly` is the left side of formula (7). -/
private lemma evalAt_tangentialPoly_eq_sub {e : ℕ} (q : Fin e → MvPolynomial (Fin n) ℝ)
    (P : MvPolynomial (Fin n) ℝ) (x : Rn n) (j : Fin n) (v : Fin e → Rn n)
    (hv : v = fun b ↦ gradient (evalAt (q b)) x) :
    evalAt (tangentialPoly q P j) x =
      ((∏ i, inner ℝ (gsVec v i) (gsVec v i)) • gradient (evalAt P) x - ∑ i,
        (inner ℝ (gradient (evalAt P) x) (gsVec v i) *
          ∏ l ∈ Finset.univ.erase i, inner ℝ (gsVec v l) (gsVec v l)) • gsVec v i) j := by
  have hU : ∀ i, evalAt (dotPoly (gramSchmidtDet q i) (gramSchmidtDet q i)) x =
      inner ℝ (gsVec v i) (gsVec v i) := fun i ↦ by
    rw [evalAt_dotPoly, toLp_evalAt_gramSchmidtDet, hv]
  have hu : ∀ i, evalAt (gramSchmidtDet q i j) x = gsVec v i j := fun i ↦ by
    rw [hv]
    exact congrFun (congrArg WithLp.ofLp (toLp_evalAt_gramSchmidtDet q i x)) j
  have h1 : ∀ i, evalAt (dotPoly (gradPoly P) (gramSchmidtDet q i)) x =
      inner ℝ (gradient (evalAt P) x) (gsVec v i) := fun i ↦ by
    rw [evalAt_dotPoly, toLp_evalAt_gradPoly, toLp_evalAt_gramSchmidtDet, hv]
  have h2 : evalAt (gradPoly P j) x = gradient (evalAt P) x j :=
    (gradient_evalAt_apply P x j).symm
  simp only [evalAt] at hU hu h1 h2 ⊢
  simp only [tangentialPoly, map_sub, map_mul, map_sum, map_prod, hU, hu, h1, h2]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Formula (7), multiplied by `∏ᵢ |uᵢ|²`: for each choice of `e = n - d` of the polynomials that
define `M`, the vector (8) is `(∏ᵢ |uᵢ|²) ∇_M P` at the points of `M`. This holds also where
the gradients of the chosen polynomials are dependent: both sides are zero. -/
theorem IsAlgebraicManifold.evalAt_tangentialPoly (hM : IsAlgebraicManifold d p M) {e : ℕ}
    (he : e + d = n) (σ : Fin e → ι) (P : MvPolynomial (Fin n) ℝ) (x : M) (j : Fin n) :
    evalAt (tangentialPoly (p ∘ σ) P j) x =
      evalAt (∏ i, dotPoly (gramSchmidtDet (p ∘ σ) i) (gramSchmidtDet (p ∘ σ) i)) x *
        tangentialGradient M P x j := by
  set v : Fin e → Rn n := fun b ↦ gradient (evalAt (p (σ b))) x with hv
  have hprod : evalAt (∏ i, dotPoly (gramSchmidtDet (p ∘ σ) i) (gramSchmidtDet (p ∘ σ) i)) x =
      ∏ i, inner ℝ (gsVec v i) (gsVec v i) := evalAt_prod_gramSchmidtDet (p ∘ σ) x
  rw [evalAt_tangentialPoly_eq_sub (p ∘ σ) P x j v hv, gsVec_formula, hprod, PiLp.smul_apply,
    smul_eq_mul]
  by_cases hz : ∃ k, gsVec v k = 0
  · obtain ⟨k, hk⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk]), zero_mul, zero_mul]
  push Not at hz
  -- the gradients of the chosen polynomials are independent and span the normal space
  have hle : Submodule.span ℝ (range v) ≤
      Submodule.span ℝ (range fun i ↦ gradient (evalAt (p i)) x) :=
    Submodule.span_mono (by rintro _ ⟨b, rfl⟩; exact ⟨σ b, rfl⟩)
  have hspan : Submodule.span ℝ (range v) =
      Submodule.span ℝ (range fun i ↦ gradient (evalAt (p i)) x) := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    have h1 := hM.finrank_normal x x.property
    have h2 := finrank_span_eq_card (span_gsVec hz).1
    rw [(span_gsVec hz).2, Fintype.card_fin] at h2
    omega
  rw [tangentialGradient, Submodule.starProjection_inj.2
    (hspan ▸ (hM.tangentSpaceAt_eq x.property).symm :
      (Submodule.span ℝ (range v))ᗮ = tangentSpaceAt M x)]

/-- The degree of `gradPoly P j` is at most the degree of `P`. -/
private lemma totalDegree_gradPoly_le (P : MvPolynomial (Fin n) ℝ) (j : Fin n) :
    (gradPoly P j).totalDegree ≤ P.totalDegree :=
  (MvPolynomial.totalDegree_pderiv_le j P).trans (Nat.sub_le _ _)

/-- The degree of the vector (8) exceeds the degree of `P` by a constant at most. -/
private lemma exists_totalDegree_tangentialPoly_le {e : ℕ}
    (q : Fin e → MvPolynomial (Fin n) ℝ) :
    ∃ k, ∀ P j, (tangentialPoly q P j).totalDegree ≤ P.totalDegree + k := by
  set U := ∏ i, dotPoly (gramSchmidtDet q i) (gramSchmidtDet q i) with hU
  set Z := fun i ↦ ∏ l ∈ Finset.univ.erase i, dotPoly (gramSchmidtDet q l) (gramSchmidtDet q l)
    with hZ
  set s := fun i ↦ ∑ j, (gramSchmidtDet q i j).totalDegree
  set D := U.totalDegree + ∑ i, ((Z i).totalDegree + 2 * s i)
  have hD : ∀ i, (Z i).totalDegree + 2 * s i ≤ D := fun i ↦
    (Finset.single_le_sum (f := fun i ↦ (Z i).totalDegree + 2 * s i) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
  refine ⟨D, fun P j ↦ (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)⟩
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [← hU]
    have h1 := totalDegree_gradPoly_le P j
    have h2 : U.totalDegree ≤ D := Nat.le_add_right _ _
    omega
  · refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
    have hu : ∀ j, (gramSchmidtDet q i j).totalDegree ≤ s i := fun j ↦
      Finset.single_le_sum (f := fun j ↦ (gramSchmidtDet q i j).totalDegree)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have h1 : (dotPoly (gradPoly P) (gramSchmidtDet q i)).totalDegree ≤ P.totalDegree + s i :=
      MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
        (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (totalDegree_gradPoly_le P j) (hu j))
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have := MvPolynomial.totalDegree_mul (dotPoly (gradPoly P) (gramSchmidtDet q i))
      (gramSchmidtDet q i j)
    have h3 : (Z i).totalDegree + 2 * s i ≤ D := hD i
    have h4 := hu j
    simp only [hZ] at h3
    omega

/-- The vector (8) is additive in `P`. -/
private lemma tangentialPoly_add {e : ℕ} (q : Fin e → MvPolynomial (Fin n) ℝ)
    (P Q : MvPolynomial (Fin n) ℝ) (j : Fin n) :
    tangentialPoly q (P + Q) j = tangentialPoly q P j + tangentialPoly q Q j := by
  simp only [tangentialPoly, dotPoly, gradPoly, map_add, add_mul, mul_add, Finset.sum_add_distrib]
  ring

/-- The vector (8) is homogeneous in `P`. -/
private lemma tangentialPoly_smul {e : ℕ} (q : Fin e → MvPolynomial (Fin n) ℝ) (c : ℝ)
    (P : MvPolynomial (Fin n) ℝ) (j : Fin n) :
    tangentialPoly q (c • P) j = c • tangentialPoly q P j := by
  have h1 : ∀ j, gradPoly (c • P) j = MvPolynomial.C c * gradPoly P j := fun j ↦ by
    rw [gradPoly, Derivation.map_smul, MvPolynomial.smul_eq_C_mul, gradPoly]
  have h2 : ∀ U, dotPoly (gradPoly (c • P)) U = MvPolynomial.C c * dotPoly (gradPoly P) U :=
    fun U ↦ by simp only [dotPoly, h1, Finset.mul_sum, mul_assoc]
  simp only [tangentialPoly, h1, h2]
  rw [MvPolynomial.smul_eq_C_mul, mul_sub, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- At each point of `M` some `n - d` of the gradients `∇p i` are independent. -/
private lemma exists_linearIndependent_gradient (hM : IsAlgebraicManifold d p M) {e : ℕ}
    (he : e + d = n) {x : Rn n} (hx : x ∈ M) :
    ∃ σ : Fin e → ι, LinearIndependent ℝ fun b ↦ gradient (evalAt (p (σ b))) x := by
  obtain ⟨b, hb, hbs, hbl⟩ :=
    exists_linearIndependent ℝ (range fun i ↦ gradient (evalAt (p i)) x)
  have : Finite b := hbl.finite
  have := Fintype.ofFinite b
  have hcard : Fintype.card b = e := by
    have h1 := finrank_span_eq_card hbl
    rw [Subtype.range_coe, hbs, ← Nat.card_eq_fintype_card] at h1
    have h2 := hM.finrank_normal x hx
    rw [← Nat.card_eq_fintype_card]
    exact h1.symm.trans (by omega)
  let f : Fin e ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  choose σ hσ using fun i ↦ hb (f i).property
  refine ⟨σ, ?_⟩
  convert hbl.comp f f.injective using 1
  funext i; exact hσ i

/-- The tangential gradients of all the polynomials are, up to the same positive polynomial factor
`W`, vectors of polynomials that depend linearly on `P` and have degree at most `deg P + k`. -/
theorem IsAlgebraicManifold.exists_polynomial_gradient [Finite ι]
    (hM : IsAlgebraicManifold d p M) :
    ∃ (k : ℕ) (W : MvPolynomial (Fin n) ℝ)
      (V : MvPolynomial (Fin n) ℝ →ₗ[ℝ] Fin n → MvPolynomial (Fin n) ℝ),
      (∀ x ∈ M, 0 < evalAt W x) ∧ (∀ P j, (V P j).totalDegree ≤ P.totalDegree + k) ∧
        ∀ P (x : M) j, evalAt (V P j) x = evalAt W x * tangentialGradient M P x j := by
  have := Fintype.ofFinite ι
  obtain ⟨x₀, hx₀⟩ := hM.isConnected.nonempty
  obtain ⟨e, he⟩ : ∃ e, e + d = n := ⟨_, hM.finrank_normal x₀ hx₀⟩
  choose k hk using fun σ : Fin e → ι ↦ exists_totalDegree_tangentialPoly_le (p ∘ σ)
  refine ⟨∑ σ, k σ,
    ∑ σ : Fin e → ι, ∏ i, dotPoly (gramSchmidtDet (p ∘ σ) i) (gramSchmidtDet (p ∘ σ) i),
    { toFun := fun P j ↦ ∑ σ : Fin e → ι, tangentialPoly (p ∘ σ) P j
      map_add' := fun P Q ↦ by
        ext1 j; simp only [tangentialPoly_add, Finset.sum_add_distrib, Pi.add_apply]
      map_smul' := fun c P ↦ by
        ext1 j
        simp only [tangentialPoly_smul, ← Finset.smul_sum, Pi.smul_apply, RingHom.id_apply] },
    fun x hx ↦ ?_, fun P j ↦ ?_, fun P x j ↦ ?_⟩
  · have hterm := fun σ : Fin e → ι ↦ evalAt_prod_gramSchmidtDet (p ∘ σ) x
    obtain ⟨σ, hσ⟩ := exists_linearIndependent_gradient hM he hx
    rw [evalAt, map_sum]
    refine Finset.sum_pos' (fun τ _ ↦ ?_) ⟨σ, Finset.mem_univ _, ?_⟩
    · exact (Finset.prod_nonneg fun i _ ↦ real_inner_self_nonneg).trans_eq (hterm τ).symm
    · exact (Finset.prod_pos fun i _ ↦
        real_inner_self_pos.2 (gsVec_ne_zero hσ i)).trans_eq (hterm σ).symm
  · refine MvPolynomial.totalDegree_finsetSum_le fun σ _ ↦ (hk σ P j).trans ?_
    exact Nat.add_le_add_left
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ σ)) _
  · simp only [LinearMap.coe_mk, AddHom.coe_mk, evalAt, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun σ _ ↦ hM.evalAt_tangentialPoly he σ P x j

end AlgebraicDesigns
