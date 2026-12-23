/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Derivatives of a root of a polynomial equation

A real polynomial `F (x', t, y)`, `x' ∈ ℝᵐ`, evaluated over `ℝ` or `ℂ`, and the recursion for the
derivatives in `σ` of a root `y (σ)` of `F (σ v, t, y) = 0`: they are
`R_l / (∂_y F) ^ (2 l)` with polynomials `R_l`. See `blueprint/M07_Geometry.md`.
-/

open MvPolynomial Filter Topology

@[expose] public noncomputable section

namespace RealSampling

variable {m : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]

/-- The point `(x', t, y)`, as a valuation of the variables. -/
def polyPoint {α : Type*} (x' : Fin m → α) (t y : α) : Fin m ⊕ Fin 2 → α := Sum.elim x' ![t, y]

/-- The evaluation of a real polynomial at a point with coordinates in `ℝ` or `ℂ` commutes with
the inclusion of `ℝ`. -/
theorem aeval_polyPoint_algebraMap (p : MvPolynomial (Fin m ⊕ Fin 2) ℝ) (x' : Fin m → ℝ)
    (t y : ℝ) :
    aeval (polyPoint (fun i ↦ algebraMap ℝ 𝕜 (x' i)) (algebraMap ℝ 𝕜 t) (algebraMap ℝ 𝕜 y)) p =
      algebraMap ℝ 𝕜 (aeval (polyPoint x' t y) p) := by
  rw [← aeval_algebraMap_apply]
  congr 2
  funext i
  rcases i with i | i
  · rfl
  · fin_cases i <;> rfl

/-- A polynomial evaluated at analytic functions is analytic. -/
theorem analyticAt_aeval_polyPoint {𝕂 E : Type*} [NontriviallyNormedField 𝕂]
    [NormedAddCommGroup E] [NormedSpace 𝕂 E] [NormedAlgebra 𝕂 𝕜]
    (p : MvPolynomial (Fin m ⊕ Fin 2) ℝ) {x' : Fin m → E → 𝕜} {t y : E → 𝕜} {z : E}
    (hx : ∀ i, AnalyticAt 𝕂 (x' i) z) (ht : AnalyticAt 𝕂 t z) (hy : AnalyticAt 𝕂 y z) :
    AnalyticAt 𝕂 (fun w ↦ aeval (polyPoint (fun i ↦ x' i w) (t w) (y w)) p) z := by
  refine AnalyticAt.aeval_mvPolynomial
    (f := fun w ↦ polyPoint (fun i ↦ x' i w) (t w) (y w)) (fun i ↦ ?_) p
  rcases i with i | i
  · exact hx i
  · fin_cases i
    exacts [ht, hy]

/-- A polynomial evaluation is continuous in the point `(x', t, y)`. -/
theorem continuous_aeval_polyPoint (p : MvPolynomial (Fin m ⊕ Fin 2) ℝ) :
    Continuous fun z : (Fin m → 𝕜) × 𝕜 × 𝕜 ↦ aeval (polyPoint z.1 z.2.1 z.2.2) p := by
  simp only [aeval_def, eval₂_eq_eval_map]
  refine (continuous_eval _).comp (f := fun z : (Fin m → 𝕜) × 𝕜 × 𝕜 ↦ polyPoint z.1 z.2.1 z.2.2)
    (continuous_pi fun j ↦ ?_)
  rcases j with j | j
  · exact (continuous_apply j).comp continuous_fst
  · fin_cases j
    exacts [continuous_fst.comp continuous_snd, continuous_snd.comp continuous_snd]

/-- The chain rule for a polynomial. -/
theorem hasDerivAt_aeval {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) {z : σ → 𝕜 → 𝕜}
    {z' : σ → 𝕜} {s : 𝕜} (hz : ∀ i, HasDerivAt (z i) (z' i) s) :
    HasDerivAt (fun s ↦ aeval (fun i ↦ z i s) p)
      (∑ i, aeval (fun i ↦ z i s) (pderiv i p) * z' i) s := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const s (algebraMap ℝ 𝕜 a)
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul, aeval_X]
    refine (hp.mul (hz j)).congr_deriv ?_
    simp only [pderiv_mul, pderiv_X, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
    · rw [Finset.sum_eq_single j]
      · simp
      · exact fun i _ hij ↦ by simp [Pi.single_eq_of_ne' hij]
      · simp

/-- The partial derivative in `y`. -/
theorem hasDerivAt_aeval_polyPoint (p : MvPolynomial (Fin m ⊕ Fin 2) ℝ) (x' : Fin m → 𝕜)
    (t y : 𝕜) :
    HasDerivAt (fun y ↦ aeval (polyPoint x' t y) p)
      (aeval (polyPoint x' t y) (pderiv (Sum.inr 1) p)) y := by
  set z' : Fin m ⊕ Fin 2 → 𝕜 := polyPoint (fun _ ↦ 0) 0 1
  have hz : ∀ i, HasDerivAt (fun y ↦ polyPoint x' t y i) (z' i) y := by
    rintro (i | i)
    · exact hasDerivAt_const y (x' i)
    · fin_cases i
      exacts [hasDerivAt_const y t, hasDerivAt_id y]
  refine (hasDerivAt_aeval p hz).congr_deriv ?_
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  have h0 : z' (Sum.inr 0) = 0 := rfl
  have h1 : z' (Sum.inr 1) = 1 := rfl
  have h2 : ∀ i, z' (Sum.inl i) = 0 := fun _ ↦ rfl
  simp only [h0, h1, h2, mul_zero, Finset.sum_const_zero, zero_add, mul_one]

/-- The derivative of a polynomial in the direction `v` of the variables `x'`. -/
def dirDeriv (v : Fin m → ℝ) (p : MvPolynomial (Fin m ⊕ Fin 2) ℝ) :
    MvPolynomial (Fin m ⊕ Fin 2) ℝ :=
  ∑ i, C (v i) * pderiv (Sum.inl i) p

/-- The chain rule along `σ ↦ (σ v, t, y σ)`. -/
theorem hasDerivAt_aeval_line (p : MvPolynomial (Fin m ⊕ Fin 2) ℝ) (v : Fin m → ℝ) (t : 𝕜)
    {y : 𝕜 → 𝕜} {y' s : 𝕜} (hy : HasDerivAt y y' s) :
    HasDerivAt (fun s ↦ aeval (polyPoint (fun i ↦ s * algebraMap ℝ 𝕜 (v i)) t (y s)) p)
      (aeval (polyPoint (fun i ↦ s * algebraMap ℝ 𝕜 (v i)) t (y s)) (dirDeriv v p) +
        aeval (polyPoint (fun i ↦ s * algebraMap ℝ 𝕜 (v i)) t (y s)) (pderiv (Sum.inr 1) p) * y')
      s := by
  set z : Fin m ⊕ Fin 2 → 𝕜 → 𝕜 :=
    fun i s ↦ polyPoint (fun i ↦ s * algebraMap ℝ 𝕜 (v i)) t (y s) i
  set z' : Fin m ⊕ Fin 2 → 𝕜 := polyPoint (fun i ↦ algebraMap ℝ 𝕜 (v i)) 0 y'
  have hz : ∀ i, HasDerivAt (z i) (z' i) s := by
    rintro (i | i)
    · exact hasDerivAt_mul_const (algebraMap ℝ 𝕜 (v i))
    · fin_cases i
      exacts [hasDerivAt_const s t, hy]
  refine (hasDerivAt_aeval p hz).congr_deriv ?_
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, dirDeriv, map_sum]
  have h0 : z' (Sum.inr 0) = 0 := rfl
  have h1 : z' (Sum.inr 1) = y' := rfl
  rw [h0, h1, mul_zero, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, aeval_C, mul_comm]
  rfl

/-- The numerators `R_l` of the derivatives of a root of `F = 0` along the direction `v`. -/
def rootNumerator (F : MvPolynomial (Fin m ⊕ Fin 2) ℝ) (v : Fin m → ℝ) :
    ℕ → MvPolynomial (Fin m ⊕ Fin 2) ℝ
  | 0 => X (Sum.inr 1)
  | l + 1 =>
    pderiv (Sum.inr 1) F * (pderiv (Sum.inr 1) F * dirDeriv v (rootNumerator F v l) -
        dirDeriv v F * pderiv (Sum.inr 1) (rootNumerator F v l)) -
      C (2 * l : ℝ) * rootNumerator F v l *
        (pderiv (Sum.inr 1) F * dirDeriv v (pderiv (Sum.inr 1) F) -
          dirDeriv v F * pderiv (Sum.inr 1) (pderiv (Sum.inr 1) F))

/-- The `l`-th derivative `R_l / (∂_y F) ^ (2 l)` of a root of `F = 0`, as a function of the
point. -/
def rootDeriv (F : MvPolynomial (Fin m ⊕ Fin 2) ℝ) (v : Fin m → ℝ) (l : ℕ) (x' : Fin m → 𝕜)
    (t y : 𝕜) : 𝕜 :=
  aeval (polyPoint x' t y) (rootNumerator F v l) /
    aeval (polyPoint x' t y) (pderiv (Sum.inr 1) F) ^ (2 * l)

/-- The derivative of order `0` of a root is the root. -/
@[simp]
theorem rootDeriv_zero (F : MvPolynomial (Fin m ⊕ Fin 2) ℝ) (v : Fin m → ℝ) (x' : Fin m → 𝕜)
    (t y : 𝕜) : rootDeriv F v 0 x' t y = y := by
  simp [rootDeriv, rootNumerator, polyPoint]

/-- The recursion: the derivative of `rootDeriv F v l` along a root is `rootDeriv F v (l + 1)`. -/
theorem hasDerivAt_rootDeriv (F : MvPolynomial (Fin m ⊕ Fin 2) ℝ) (v : Fin m → ℝ) (l : ℕ)
    (t : 𝕜) {y : 𝕜 → 𝕜} {s : 𝕜} (hy : DifferentiableAt 𝕜 y s)
    (hF : ∀ᶠ s' in 𝓝 s,
      aeval (polyPoint (fun i ↦ s' * algebraMap ℝ 𝕜 (v i)) t (y s')) F = 0)
    (hG : aeval (polyPoint (fun i ↦ s * algebraMap ℝ 𝕜 (v i)) t (y s))
      (pderiv (Sum.inr 1) F) ≠ 0) :
    HasDerivAt (fun s ↦ rootDeriv F v l (fun i ↦ s * algebraMap ℝ 𝕜 (v i)) t (y s))
      (rootDeriv F v (l + 1) (fun i ↦ s * algebraMap ℝ 𝕜 (v i)) t (y s)) s := by
  have hy' := hy.hasDerivAt
  have h0 := (hasDerivAt_aeval_line F v t hy').unique
    ((hasDerivAt_const s (0 : 𝕜)).congr_of_eventuallyEq hF)
  have hR := hasDerivAt_aeval_line (rootNumerator F v l) v t hy'
  have hD := hasDerivAt_aeval_line (pderiv (Sum.inr 1) F) v t hy'
  refine (hR.fun_div (hD.fun_pow (2 * l)) (pow_ne_zero _ hG)).congr_deriv ?_
  have hyd : deriv y s = -aeval (polyPoint (fun i ↦ s * algebraMap ℝ 𝕜 (v i)) t (y s))
        (dirDeriv v F) /
      aeval (polyPoint (fun i ↦ s * algebraMap ℝ 𝕜 (v i)) t (y s)) (pderiv (Sum.inr 1) F) := by
    rw [eq_div_iff hG]
    linear_combination h0
  simp only [rootDeriv, rootNumerator, map_sub, map_mul, hyd, map_natCast, map_ofNat]
  push_cast
  rcases l with _ | l
  · simp only [Nat.cast_zero, mul_zero, pow_zero, zero_mul, sub_zero, mul_one, div_one,
      one_pow]
    field_simp
    ring
  rw [show 2 * (l + 1 + 1) = 2 * (l + 1) + 2 by ring,
    show 2 * (l + 1) - 1 = 2 * l + 1 by omega, show 2 * (l + 1) = 2 * l + 2 by ring]
  push_cast
  field_simp
  ring

end RealSampling
