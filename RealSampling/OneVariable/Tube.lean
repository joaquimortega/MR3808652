/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit
public import RealSampling.OneVariable.Doubling

/-!
# The tube estimate in one variable

A function with exponential bounds in a disc is controlled in the strip `|Im z| < a / k` by its
values on the real line. `f` is replaced by its Taylor polynomial, the strip is parametrized by
`z = 3/4 sin θ`, and Bernstein's inequality for trigonometric polynomials is applied. It replaces
the theorems of Demailly and of Guillemin and Stenzel used by M. Berman and J. Ortega-Cerdà
(MR3805019). See `blueprint/M06_OneVariable.md`.

## Implementation notes

* SIMPLIFICATION: in the change of variables only `‖cos θ‖ ≤ 3` and `1 / 2 ≤ ‖cos θ‖` are used, not
  the sharper bounds of the blueprint. The constant is `(260 a + 2) · 8 e^{2a(A+1)}`.
* For `b > 0` in Bernstein's inequality we apply the case `b ≤ 0` to `θ ↦ T (-θ)`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

/-- The case `b ≤ 0` of `integral_norm_trigPoly_rpow_le`: dilation of polynomials. -/
private lemma integral_norm_trigPoly_rpow_le_of_nonpos {N : ℕ} {P : Polynomial ℂ}
    (hP : P.natDegree ≤ 2 * N) {T : ℂ → ℂ}
    (hT : ∀ θ, T θ = Complex.exp (-(N * θ * Complex.I)) * P.eval (Complex.exp (θ * Complex.I)))
    {q : ℝ} (hq : 1 ≤ q) {b : ℝ} (hb : b ≤ 0) :
    ∫ a in -Real.pi..Real.pi, ‖T (a + b * Complex.I)‖ ^ q ≤
      Real.exp (q * N * |b|) * ∫ a in -Real.pi..Real.pi, ‖T a‖ ^ q := by
  have hq0 : 0 < q := one_pos.trans_le hq
  have havg : ∀ ρ : ℝ, ∫ a in -Real.pi..Real.pi, ‖P.eval (circleMap 0 ρ a)‖ ^ q
      = 2 * Real.pi * Real.circleAverage (fun z ↦ ‖P.eval z‖ ^ q) 0 ρ := by
    intro ρ
    have hper : Function.Periodic (fun a ↦ ‖P.eval (circleMap 0 ρ a)‖ ^ q) (2 * Real.pi) :=
      fun a ↦ by simp only [periodic_circleMap 0 ρ a]
    have h := hper.intervalIntegral_add_eq (-Real.pi) 0
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
    rw [h, Real.circleAverage_def, smul_eq_mul, mul_inv_cancel_left₀ (by positivity)]
  have hnorm : ∀ (a c : ℝ), ‖T (a + c * Complex.I)‖ ^ q
      = Real.exp (q * N * c) * ‖P.eval (circleMap 0 (Real.exp (-c)) a)‖ ^ q := by
    intro a c
    have h1 : Complex.exp ((a + c * Complex.I) * Complex.I) = circleMap 0 (Real.exp (-c)) a := by
      rw [circleMap_zero, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      linear_combination (c : ℂ) * Complex.I_sq
    have h2 : ‖Complex.exp (-(N * (a + c * Complex.I) * Complex.I))‖ = Real.exp (N * c) := by
      rw [Complex.norm_exp]
      simp
    rw [hT, h1, norm_mul, h2, Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _), ← Real.exp_mul]
    congr 2
    ring
  have h0 : ∫ a in -Real.pi..Real.pi, ‖T a‖ ^ q
      = ∫ a in -Real.pi..Real.pi, ‖P.eval (circleMap 0 1 a)‖ ^ q := by
    refine intervalIntegral.integral_congr fun a _ ↦ ?_
    simpa using hnorm a 0
  simp only [hnorm, h0]
  rw [intervalIntegral.integral_const_mul, havg, havg]
  have hd := AnalysisToolkit.circleAverage_norm_eval_rpow_le_pow_mul hq0 hP
    (Real.one_le_exp (neg_nonneg.2 hb))
  have he : (Real.exp (-b) ^ (2 * N)) ^ q = Real.exp (-(2 * (q * N * b))) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_mul]
    congr 1
    push_cast
    ring
  rw [he] at hd
  have he2 : Real.exp (q * N * |b|) = Real.exp (q * N * b) * Real.exp (-(2 * (q * N * b))) := by
    rw [← Real.exp_add, abs_of_nonpos hb]
    congr 1
    ring
  rw [he2]
  calc Real.exp (q * N * b) *
        (2 * Real.pi * Real.circleAverage (fun z ↦ ‖P.eval z‖ ^ q) 0 (Real.exp (-b)))
      ≤ Real.exp (q * N * b) * (2 * Real.pi * (Real.exp (-(2 * (q * N * b))) *
          Real.circleAverage (fun z ↦ ‖P.eval z‖ ^ q) 0 1)) := by gcongr
    _ = _ := by ring

/-- Bernstein's inequality in `L^q` for trigonometric polynomials of degree `N`, on horizontal
lines: `‖T(· + i b)‖_q ≤ e^{N |b|} ‖T‖_q`. The polynomial is `T(θ) = e^{-iNθ} P(e^{iθ})`. -/
theorem integral_norm_trigPoly_rpow_le {N : ℕ} {P : Polynomial ℂ} (hP : P.natDegree ≤ 2 * N)
    {T : ℂ → ℂ}
    (hT : ∀ θ, T θ = Complex.exp (-(N * θ * Complex.I)) * P.eval (Complex.exp (θ * Complex.I)))
    {q : ℝ} (hq : 1 ≤ q) (b : ℝ) :
    ∫ a in -Real.pi..Real.pi, ‖T (a + b * Complex.I)‖ ^ q ≤
      Real.exp (q * N * |b|) * ∫ a in -Real.pi..Real.pi, ‖T a‖ ^ q := by
  rcases le_or_gt b 0 with hb | hb
  · exact integral_norm_trigPoly_rpow_le_of_nonpos hP hT hq hb
  -- reflect the polynomial
  have hP' : (P.reflect (2 * N)).natDegree ≤ 2 * N :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun m hm ↦ by
      rw [Polynomial.coeff_reflect, Polynomial.revAt_eq_self_of_lt hm]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (hP.trans_lt hm)
  have hT' : ∀ θ, T (-θ) = Complex.exp (-(N * θ * Complex.I)) *
      (P.reflect (2 * N)).eval (Complex.exp (θ * Complex.I)) := by
    intro θ
    set w : ℂ := Complex.exp (θ * Complex.I) with hw
    have hw0 : w ≠ 0 := Complex.exp_ne_zero _
    let := invertibleOfNonzero (inv_ne_zero hw0)
    have h := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) w⁻¹ (2 * N) P hP
    rw [invOf_eq_inv, inv_inv] at h
    simp only [Polynomial.eval₂_id] at h
    have h1 : Complex.exp (-θ * Complex.I) = w⁻¹ := by
      rw [hw, ← Complex.exp_neg, neg_mul]
    have h2 : Complex.exp (-(N * -θ * Complex.I)) = w ^ N := by
      rw [hw, ← Complex.exp_natCast_mul]
      congr 1
      ring
    have h3 : Complex.exp (-(N * θ * Complex.I)) = (w ^ N)⁻¹ := by
      rw [hw, ← Complex.exp_natCast_mul, ← Complex.exp_neg, mul_assoc]
    rw [hT, h1, h2, h3, ← h, inv_pow, two_mul, pow_add]
    field_simp
  have h := integral_norm_trigPoly_rpow_le_of_nonpos hP' (T := fun θ ↦ T (-θ)) hT' hq
    (neg_nonpos.2 hb.le)
  have h1 : ∫ a in -Real.pi..Real.pi, ‖T (-((a : ℂ) + ((-b : ℝ) : ℂ) * Complex.I))‖ ^ q
      = ∫ a in -Real.pi..Real.pi, ‖T (a + b * Complex.I)‖ ^ q := by
    have h2 := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
      fun a : ℝ ↦ ‖T (a + b * Complex.I)‖ ^ q
    rw [neg_neg] at h2
    rw [← h2]
    refine intervalIntegral.integral_congr fun a _ ↦ ?_
    push_cast
    ring_nf
  have h3 : ∫ a in -Real.pi..Real.pi, ‖T (-(a : ℂ))‖ ^ q
      = ∫ a in -Real.pi..Real.pi, ‖T a‖ ^ q := by
    have h2 := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
      fun a : ℝ ↦ ‖T a‖ ^ q
    rw [neg_neg] at h2
    simpa using h2
  rwa [h1, h3, abs_neg] at h

/-- `Q (3/4 sin θ) cos θ` is a trigonometric polynomial. -/
private lemma exists_trigPoly {Q : Polynomial ℂ} {N : ℕ} (hQ : Q.natDegree ≤ N) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ 2 * (N + 1) ∧ ∀ θ : ℂ,
      Q.eval (3 / 4 * Complex.sin θ) * Complex.cos θ =
        Complex.exp (-(((N + 1 : ℕ) : ℂ) * θ * Complex.I)) *
          P.eval (Complex.exp (θ * Complex.I)) := by
  set d : ℕ → ℂ := fun n ↦ Q.coeff n * (3 / 4 / (2 * Complex.I)) ^ n with hd
  refine ⟨∑ n ∈ Finset.range (N + 1), Polynomial.C (d n / 2) *
    ((Polynomial.X ^ 2 - 1) ^ n * Polynomial.X ^ (N - n) * (Polynomial.X ^ 2 + 1)), ?_, fun θ ↦ ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn ↦ ?_
    have hnN : n ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    have h1 : ((Polynomial.X ^ 2 - 1 : Polynomial ℂ) ^ n).natDegree ≤ 2 * n := by
      refine Polynomial.natDegree_pow_le.trans ?_
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (by compute_degree)
    have h2 : (Polynomial.X ^ 2 + 1 : Polynomial ℂ).natDegree ≤ 2 := by compute_degree
    refine Polynomial.natDegree_mul_le.trans ((add_le_add
      (Polynomial.natDegree_mul_le.trans (add_le_add h1 (Polynomial.natDegree_X_pow_le _)))
      h2).trans ?_)
    omega
  set w : ℂ := Complex.exp (θ * Complex.I) with hw
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hinv : Complex.exp (-θ * Complex.I) = w⁻¹ := by rw [hw, ← Complex.exp_neg, neg_mul]
  have hsin : 3 / 4 * Complex.sin θ = 3 / 4 / (2 * Complex.I) * ((w ^ 2 - 1) / w) := by
    rw [Complex.sin, hinv, ← hw]
    field_simp
    rw [Complex.I_sq]
    ring
  have hcos : Complex.cos θ = (w ^ 2 + 1) / (2 * w) := by
    rw [Complex.cos, hinv, ← hw]
    field_simp
  have hexp : Complex.exp (-(((N + 1 : ℕ) : ℂ) * θ * Complex.I)) = (w ^ (N + 1))⁻¹ := by
    rw [hw, ← Complex.exp_natCast_mul, ← Complex.exp_neg, mul_assoc]
  rw [hsin, hcos, hexp, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ),
    Polynomial.eval_finsetSum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnN : n ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  have hpow : w ^ (N + 1) = w ^ n * w ^ (N - n) * w := by
    rw [← pow_add, Nat.add_sub_cancel' hnN, pow_succ]
  simp only [hd, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  rw [hpow, mul_pow, div_pow (w ^ 2 - 1)]
  field_simp

/-- Change of variables `t = 3/4 sin θ` for the integral over a period. -/
private lemma integral_norm_sin_le {Q : Polynomial ℂ} {q : ℝ} (hq : 1 ≤ q) :
    ∫ θ in -Real.pi..Real.pi,
        ‖Q.eval (3 / 4 * Complex.sin (θ : ℂ)) * Complex.cos (θ : ℂ)‖ ^ q ≤
      8 / 3 * ∫ t in (-(3 / 4) : ℝ)..(3 / 4), ‖Q.eval (t : ℂ)‖ ^ q := by
  have hq0 : 0 < q := one_pos.trans_le hq
  have hπ := Real.pi_pos
  set F : ℝ → ℝ := fun t ↦ ‖Q.eval (t : ℂ)‖ ^ q
  have hFc : Continuous F :=
    (Q.continuous.comp Complex.continuous_ofReal).norm.rpow_const fun _ ↦ Or.inr hq0.le
  set G : ℝ → ℝ := fun θ ↦ F (3 / 4 * Real.sin θ) * |Real.cos θ| ^ q with hG
  have hGc : Continuous G :=
    (hFc.comp (continuous_const.mul Real.continuous_sin)).mul
      (Real.continuous_cos.abs.rpow_const fun _ ↦ Or.inr hq0.le)
  have hTG : ∀ θ : ℝ, ‖Q.eval (3 / 4 * Complex.sin (θ : ℂ)) * Complex.cos (θ : ℂ)‖ ^ q = G θ := by
    intro θ
    have h1 : (3 / 4 * Complex.sin (θ : ℂ)) = ((3 / 4 * Real.sin θ : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h1, ← Complex.ofReal_cos, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Real.mul_rpow (norm_nonneg _) (abs_nonneg _)]
  simp only [hTG]
  have hper : Function.Periodic G (2 * Real.pi) := fun θ ↦ by
    simp only [hG, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hsymm : ∀ θ, G (Real.pi - θ) = G θ := fun θ ↦ by
    simp only [hG, Real.sin_pi_sub, Real.cos_pi_sub, abs_neg]
  have h2 : ∫ θ in -Real.pi..Real.pi, G θ = 2 * ∫ θ in -(Real.pi / 2)..Real.pi / 2, G θ := by
    have h3 := hper.intervalIntegral_add_eq (-Real.pi) (-(Real.pi / 2))
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,
      show -(Real.pi / 2) + 2 * Real.pi = 3 * Real.pi / 2 by ring] at h3
    have h4 : ∫ θ in Real.pi / 2..3 * Real.pi / 2, G θ
        = ∫ θ in -(Real.pi / 2)..Real.pi / 2, G θ := by
      have h5 := intervalIntegral.integral_comp_sub_left (a := -(Real.pi / 2))
        (b := Real.pi / 2) G Real.pi
      simp only [hsymm] at h5
      rw [h5]
      congr 1 <;> ring
    rw [h3, ← intervalIntegral.integral_add_adjacent_intervals
      (hGc.intervalIntegrable (-(Real.pi / 2)) (Real.pi / 2)) (hGc.intervalIntegrable _ _), h4,
      two_mul]
  have h6 : ∫ θ in -(Real.pi / 2)..Real.pi / 2, G θ
      ≤ ∫ θ in -(Real.pi / 2)..Real.pi / 2, F (3 / 4 * Real.sin θ) * (3 / 4 * Real.cos θ)
          * (4 / 3) := by
    refine intervalIntegral.integral_mono_on (by linarith) (hGc.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ hθ ↦ ?_
    have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
    have h7 : |Real.cos θ| ^ q ≤ Real.cos θ := by
      rw [abs_of_nonneg hc]
      rcases hc.lt_or_eq with h | h
      · simpa using Real.rpow_le_rpow_of_exponent_ge h (Real.cos_le_one θ) hq
      · rw [← h, Real.zero_rpow hq0.ne']
    refine (mul_le_mul_of_nonneg_left h7 (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq ?_
    ring
  have h8 : ∫ θ in -(Real.pi / 2)..Real.pi / 2, F (3 / 4 * Real.sin θ) * (3 / 4 * Real.cos θ)
      = ∫ t in (-(3 / 4) : ℝ)..(3 / 4), F t := by
    have h := intervalIntegral.integral_comp_mul_deriv (a := -(Real.pi / 2)) (b := Real.pi / 2)
      (f := fun θ ↦ 3 / 4 * Real.sin θ) (f' := fun θ ↦ 3 / 4 * Real.cos θ) (g := F)
      (fun θ _ ↦ (Real.hasDerivAt_sin θ).const_mul _) (by fun_prop) hFc
    simp only [Function.comp_def, Real.sin_neg, Real.sin_pi_div_two, mul_one, mul_neg] at h
    exact h
  rw [intervalIntegral.integral_mul_const, h8] at h6
  rw [h2]
  linarith

/-- The parameters of the strip: every `z` with small real and imaginary parts is `3/4 sin θ` with
`θ` in a thin rectangle where `cos θ` does not vanish. -/
private lemma exists_sin_eq {z : ℂ} (hx : |z.re| < 1 / 2) :
    ∃ θ : ℂ, |θ.re| < Real.pi / 2 ∧ |θ.im| ≤ 2 * |z.im| ∧ √5 / 3 ≤ ‖Complex.cos θ‖ ∧
      3 / 4 * Complex.sin θ = z := by
  have hπ := Real.pi_pos
  obtain ⟨θ₀, h₀⟩ := Complex.sin_surjective (4 / 3 * z)
  -- reduce the real part of the preimage
  have hred : ∃ θ : ℂ, |θ.re| ≤ Real.pi / 2 ∧ Complex.sin θ = 4 / 3 * z := by
    set m : ℤ := round (θ₀.re / (2 * Real.pi))
    set θ₁ : ℂ := θ₀ - m * (2 * Real.pi) with hθ₁
    have h1 : Complex.sin θ₁ = 4 / 3 * z := by rw [hθ₁, Complex.sin_sub_int_mul_two_pi, h₀]
    have h2 : |θ₁.re| ≤ Real.pi := by
      have h3 := abs_sub_round (θ₀.re / (2 * Real.pi))
      have h4 : θ₁.re = (θ₀.re / (2 * Real.pi) - m) * (2 * Real.pi) := by
        have : θ₁.re = θ₀.re - m * (2 * Real.pi) := by simp [hθ₁]
        rw [this]
        field_simp
      rw [h4, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      calc |θ₀.re / (2 * Real.pi) - m| * (2 * Real.pi) ≤ 1 / 2 * (2 * Real.pi) := by
            gcongr
        _ = Real.pi := by ring
    rw [abs_le] at h2
    rcases le_or_gt θ₁.re (Real.pi / 2) with h3 | h3
    · rcases le_or_gt (-(Real.pi / 2)) θ₁.re with h4 | h4
      · exact ⟨θ₁, abs_le.2 ⟨h4, h3⟩, h1⟩
      · refine ⟨-Real.pi - θ₁, abs_le.2 ?_, ?_⟩
        · simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
          constructor <;> linarith [h2.1]
        · rw [show -(Real.pi : ℂ) - θ₁ = -(θ₁ + Real.pi) by ring, Complex.sin_neg,
            Complex.sin_add_pi, neg_neg, h1]
    · refine ⟨Real.pi - θ₁, abs_le.2 ?_, by rw [Complex.sin_pi_sub, h1]⟩
      simp only [Complex.sub_re, Complex.ofReal_re]
      constructor <;> linarith [h2.2]
  obtain ⟨θ, hθ, hsin⟩ := hred
  set α := θ.re
  set β := θ.im
  have hθαβ : θ = α + β * Complex.I := (Complex.re_add_im θ).symm
  have hre : Real.sin α * Real.cosh β = 4 / 3 * z.re := by
    have := congrArg Complex.re hsin
    rw [hθαβ, Complex.sin_add_mul_I] at this
    simpa [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh] using this
  have him : Real.cos α * Real.sinh β = 4 / 3 * z.im := by
    have := congrArg Complex.im hsin
    rw [hθαβ, Complex.sin_add_mul_I] at this
    simpa [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh] using this
  have hcos0 : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc (abs_le.1 hθ)
  have hsinα : |Real.sin α| ≤ 2 / 3 := by
    have h1 : |Real.sin α| * 1 ≤ |Real.sin α| * Real.cosh β :=
      mul_le_mul_of_nonneg_left (Real.one_le_cosh β) (abs_nonneg _)
    have h2 : |Real.sin α| * Real.cosh β = 4 / 3 * |z.re| := by
      rw [← abs_of_pos (Real.cosh_pos β), ← abs_mul, hre, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
    linarith
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hcosα : √5 / 3 ≤ Real.cos α := by
    refine (sq_le_sq₀ (by positivity) hcos0).1 ?_
    have h1 : Real.sin α ^ 2 ≤ (2 / 3) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hsinα 2
    rw [Real.cos_sq', div_pow, h5]
    linarith
  have hcospos : 0 < Real.cos α := lt_of_lt_of_le (by positivity) hcosα
  refine ⟨θ, lt_of_le_of_ne hθ fun h ↦ ?_, ?_, ?_, by rw [hsin]; ring⟩
  · have : Real.cos α = 0 := by
      rw [← Real.cos_abs, h, Real.cos_pi_div_two]
    exact hcospos.ne' this
  · have h1 : |β| ≤ |Real.sinh β| := by
      rw [Real.abs_sinh]
      exact Real.self_le_sinh_iff.2 (abs_nonneg _)
    have h2 : |Real.sinh β| * Real.cos α = 4 / 3 * |z.im| := by
      rw [← abs_of_nonneg hcos0, ← abs_mul, mul_comm, him, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
    have h3 : 2 / 3 ≤ Real.cos α := by
      refine le_trans ?_ hcosα
      have : 2 ≤ √5 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
      linarith
    have h4 : |Real.sinh β| * (2 / 3) ≤ |Real.sinh β| * Real.cos α :=
      mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    linarith
  · refine hcosα.trans (le_trans ?_ (Complex.abs_re_le_norm _))
    have h1 : (Complex.cos θ).re = Real.cos α * Real.cosh β := by
      rw [hθαβ, Complex.cos_add_mul_I]
      simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
        ← Complex.ofReal_cosh]
    rw [h1, abs_of_nonneg (mul_nonneg hcos0 (Real.cosh_pos _).le)]
    exact le_mul_of_one_le_right hcos0 (Real.one_le_cosh β)

/-- The integral over a rectangle of a function whose integrals on the horizontal segments are at
most `C`. -/
private lemma setIntegral_rectangle_le {G : ℂ → ℝ} {l b C : ℝ} (hl : 0 ≤ l) (hb : 0 ≤ b)
    (hG : Continuous G) (hG0 : ∀ z, 0 ≤ G z)
    (hline : ∀ y ∈ Icc (-b) b, ∫ x in -l..l, G (x + y * Complex.I) ≤ C) :
    ∫ z in {z : ℂ | z.re ∈ Icc (-l) l ∧ z.im ∈ Icc (-b) b}, G z ≤ 2 * b * C := by
  set F : ℝ × ℝ → ℝ := fun p ↦ G (p.1 + p.2 * Complex.I)
  have hFc : Continuous F := hG.comp (by fun_prop)
  have h1 : ∫ z in {z : ℂ | z.re ∈ Icc (-l) l ∧ z.im ∈ Icc (-b) b}, G z
      = ∫ p in Icc (-l) l ×ˢ Icc (-b) b, F p := by
    have h := Complex.volume_preserving_equiv_real_prod.symm.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding G
      {z : ℂ | z.re ∈ Icc (-l) l ∧ z.im ∈ Icc (-b) b}
    rw [← h]
    have hpre : Complex.measurableEquivRealProd.symm ⁻¹'
        {z : ℂ | z.re ∈ Icc (-l) l ∧ z.im ∈ Icc (-b) b} = Icc (-l) l ×ˢ Icc (-b) b := rfl
    rw [hpre]
    refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦ ?_
    simp only [F, Complex.measurableEquivRealProd_symm_apply]
    rw [Complex.mk_eq_add_mul_I]
  have hFint : IntegrableOn F (Icc (-l) l ×ˢ Icc (-b) b) (volume.prod volume) :=
    hFc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [h1, Measure.volume_eq_prod, ← setIntegral_prod_swap,
    setIntegral_prod _ (by exact hFint.swap)]
  have h2 : ∀ y ∈ Icc (-b) b, ‖∫ x in Icc (-l) l, F (x, y)‖ ≤ C := by
    intro y hy
    rw [Real.norm_of_nonneg (integral_nonneg fun x ↦ hG0 _), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
    exact hline y hy
  have h3 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (-b) b)
    measure_Icc_lt_top h2
  rw [Real.volume_real_Icc_of_le (by linarith)] at h3
  refine (le_abs_self _).trans (h3.trans_eq ?_)
  ring

/-- `sin` is injective on the strip `|Re θ| < π / 2`. -/
private lemma injOn_sin_three_quarters {R : Set ℂ} (hR : ∀ θ ∈ R, |θ.re| < Real.pi / 2) :
    InjOn (fun θ : ℂ ↦ 3 / 4 * Complex.sin θ) R := by
  have hπ := Real.pi_pos
  intro x hx y hy hxy
  have h1 : Complex.sin x = Complex.sin y := mul_left_cancel₀ (by norm_num) hxy
  have hx' := abs_lt.1 (hR x hx)
  have hy' := abs_lt.1 (hR y hy)
  obtain ⟨m, h | h⟩ := Complex.sin_eq_sin_iff.1 h1
  · have h2 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
      Complex.im_ofNat, mul_zero, zero_mul, sub_zero, add_zero] at h2
    have h3 : (-1 : ℝ) < m := by nlinarith
    have h4 : (m : ℝ) < 1 := by nlinarith
    have h5 : m = 0 := by
      have h6 : -1 < m := by exact_mod_cast h3
      have h7 : m < 1 := by exact_mod_cast h4
      omega
    rw [h5] at h
    simpa using h.symm
  · have h2 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.add_im,
      mul_zero, zero_mul, sub_zero, add_zero] at h2
    have h3 : (-1 : ℝ) < 2 * m + 1 := by nlinarith
    have h4 : (2 * m + 1 : ℝ) < 1 := by nlinarith
    have h6 : -1 < 2 * m + 1 := by exact_mod_cast h3
    have h7 : 2 * m + 1 < 1 := by exact_mod_cast h4
    omega

/-- The Jacobian of the change of variables `z = 3/4 sin θ` times `|Q z|^q` is controlled by the
trigonometric polynomial `Q (3/4 sin θ) cos θ`, where `cos θ` does not vanish. -/
private lemma normSq_mul_rpow_le {Q : Polynomial ℂ} {q : ℝ} (hq : 0 ≤ q) {θ : ℂ}
    (him : |θ.im| ≤ 1) (hcos : √5 / 3 ≤ ‖Complex.cos θ‖) :
    Complex.normSq (3 / 4 * Complex.cos θ) * ‖Q.eval (3 / 4 * Complex.sin θ)‖ ^ q ≤
      6 * 2 ^ q * ‖Q.eval (3 / 4 * Complex.sin θ) * Complex.cos θ‖ ^ q := by
  set T : ℂ → ℂ := fun θ ↦ Q.eval (3 / 4 * Complex.sin θ) * Complex.cos θ
  set ψ : ℂ → ℂ := fun θ ↦ 3 / 4 * Complex.sin θ
  change Complex.normSq (3 / 4 * Complex.cos θ) * ‖Q.eval (ψ θ)‖ ^ q ≤ 6 * 2 ^ q * ‖T θ‖ ^ q
  have hcos1 : 1 / 2 ≤ ‖Complex.cos θ‖ := by
    refine le_trans ?_ hcos
    have : 2 ≤ √5 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    linarith
  have hcos2 : ‖Complex.cos θ‖ ≤ 3 := by
    have hexp : ∀ w : ℂ, |w.re| ≤ 1 → ‖Complex.exp w‖ ≤ 3 := by
      intro w hw
      rw [Complex.norm_exp]
      refine (Real.exp_le_exp.2 ((le_abs_self _).trans hw)).trans ?_
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    have h1 := hexp (θ * Complex.I) (by simpa using him)
    have h2 := hexp (-θ * Complex.I) (by simpa using him)
    rw [Complex.cos, norm_div, RCLike.norm_ofNat]
    linarith [norm_add_le (Complex.exp (θ * Complex.I)) (Complex.exp (-θ * Complex.I))]
  have h1 : Complex.normSq (3 / 4 * Complex.cos θ) ≤ 6 := by
    rw [Complex.normSq_eq_norm_sq, norm_mul, mul_pow]
    have h2 : ‖Complex.cos θ‖ ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcos2 2
    have h3 : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by
      rw [norm_div, RCLike.norm_ofNat, RCLike.norm_ofNat]
    rw [h3]
    linarith
  have h4 : ‖Q.eval (ψ θ)‖ ≤ 2 * ‖T θ‖ := by
    have h6 : ‖T θ‖ = ‖Q.eval (ψ θ)‖ * ‖Complex.cos θ‖ := norm_mul _ _
    have h7 := mul_le_mul_of_nonneg_left hcos1 (norm_nonneg (Q.eval (ψ θ)))
    linarith
  calc Complex.normSq (3 / 4 * Complex.cos θ) * ‖Q.eval (ψ θ)‖ ^ q
      ≤ 6 * (2 * ‖T θ‖) ^ q := by
        gcongr
    _ = 6 * 2 ^ q * ‖T θ‖ ^ q := by
        rw [Real.mul_rpow zero_le_two (norm_nonneg _), mul_assoc]

/-- The integrals of the trigonometric polynomial `Q (3/4 sin θ) cos θ` on the horizontal lines of
a strip of width of order `1 / k`. -/
private lemma integral_norm_sin_line_le {Q : Polynomial ℂ} {A k : ℕ} {a q y : ℝ} (ha : 0 < a)
    (hk : 1 ≤ k) (hq : 1 ≤ q) (hQ : Q.natDegree ≤ A * k) (hy : |y| ≤ 2 * a / k) :
    ∫ x in -Real.pi..Real.pi, ‖Q.eval (3 / 4 * Complex.sin (x + y * Complex.I)) *
        Complex.cos (x + y * Complex.I)‖ ^ q ≤
      Real.exp ((A + 1) * (2 * a)) ^ q *
        (8 / 3 * ∫ t in (-(3 / 4) : ℝ)..(3 / 4), ‖Q.eval (t : ℂ)‖ ^ q) := by
  have hq0 : 0 < q := one_pos.trans_le hq
  have hπ := Real.pi_pos
  set T : ℂ → ℂ := fun θ ↦ Q.eval (3 / 4 * Complex.sin θ) * Complex.cos θ
  change ∫ x in -Real.pi..Real.pi, ‖T (x + y * Complex.I)‖ ^ q ≤ _
  obtain ⟨P, hPdeg, hPT⟩ := exists_trigPoly hQ
  have h1 := integral_norm_trigPoly_rpow_le hPdeg (T := T) hPT hq y
  refine h1.trans (mul_le_mul ?_ (integral_norm_sin_le hq)
    (intervalIntegral.integral_nonneg (by linarith) fun t _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (Real.exp_pos _).le _))
  rw [← Real.exp_mul, Real.exp_le_exp]
  have h2 : ((A * k + 1 : ℕ) : ℝ) * |y| ≤ (A + 1) * (2 * a) := by
    have h3 : ((A * k + 1 : ℕ) : ℝ) ≤ (A + 1) * k := by
      have : A * k + 1 ≤ (A + 1) * k := by rw [add_mul, one_mul]; omega
      exact_mod_cast this
    calc ((A * k + 1 : ℕ) : ℝ) * |y| ≤ (A + 1) * k * (2 * a / k) :=
          mul_le_mul h3 hy (abs_nonneg _) (by positivity)
      _ = (A + 1) * (2 * a) := by field_simp
  calc q * ((A * k + 1 : ℕ) : ℝ) * |y| = ((A * k + 1 : ℕ) : ℝ) * |y| * q := by ring
    _ ≤ (A + 1) * (2 * a) * q := mul_le_mul_of_nonneg_right h2 hq0.le

/-- The integral over the strip of a polynomial, in terms of its integral on the interval. -/
private lemma setIntegral_strip_polynomial_le {Q : Polynomial ℂ} {A k : ℕ} {a q : ℝ} (ha : 0 < a)
    (hk : 1 ≤ k) (hq : 1 ≤ q) (hQ : Q.natDegree ≤ A * k) :
    ∫ z in {z : ℂ | |z.re| < 1 / 2 ∧ |z.im| < 1 / 2 ∧ |z.im| < a / k}, ‖Q.eval z‖ ^ q ≤
      128 * a * (2 * Real.exp ((A + 1) * (2 * a))) ^ q / k *
        ∫ t in (-(3 / 4) : ℝ)..(3 / 4), ‖Q.eval (t : ℂ)‖ ^ q := by
  have hq0 : 0 < q := one_pos.trans_le hq
  have hπ := Real.pi_pos
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set X : ℝ := ∫ t in (-(3 / 4) : ℝ)..(3 / 4), ‖Q.eval (t : ℂ)‖ ^ q
  have hX0 : 0 ≤ X := intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦
    Real.rpow_nonneg (norm_nonneg _) _
  set T : ℂ → ℂ := fun θ ↦ Q.eval (3 / 4 * Complex.sin θ) * Complex.cos θ
  set ψ : ℂ → ℂ := fun θ ↦ 3 / 4 * Complex.sin θ
  set b₀ : ℝ := 2 * a / k with hb₀
  have hb₀0 : 0 < b₀ := by positivity
  set B : Set ℂ := {θ | θ.re ∈ Icc (-Real.pi) Real.pi ∧ θ.im ∈ Icc (-b₀) b₀}
  set R : Set ℂ := {θ | |θ.re| < Real.pi / 2 ∧ |θ.im| < b₀ ∧ |θ.im| ≤ 1 ∧
    √5 / 3 ≤ ‖Complex.cos θ‖}
  have hre : Measurable fun θ : ℂ ↦ |θ.re| := Complex.continuous_re.abs.measurable
  have him : Measurable fun θ : ℂ ↦ |θ.im| := Complex.continuous_im.abs.measurable
  have hRm : MeasurableSet R :=
    (measurableSet_lt hre measurable_const).inter
      ((measurableSet_lt him measurable_const).inter
      ((measurableSet_le him measurable_const).inter
      (measurableSet_le measurable_const Complex.continuous_cos.norm.measurable)))
  have hRB : R ⊆ B := by
    intro θ hθ
    have h1 := abs_lt.1 hθ.1
    have h2 := abs_lt.1 hθ.2.1
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨h2.1.le, h2.2.le⟩⟩
  have hBc : IsCompact B := by
    have : B = Icc (-Real.pi) Real.pi ×ℂ Icc (-b₀) b₀ := rfl
    rw [this]
    exact isCompact_Icc.reProdIm isCompact_Icc
  have hTc : Continuous fun θ ↦ ‖T θ‖ ^ q :=
    ((Q.continuous.comp (by fun_prop)).mul Complex.continuous_cos).norm.rpow_const
      fun _ ↦ Or.inr hq0.le
  have hQc : Continuous fun z ↦ ‖Q.eval z‖ ^ q :=
    Q.continuous.norm.rpow_const fun _ ↦ Or.inr hq0.le
  -- the change of variables
  have hderiv : ∀ θ ∈ R, HasFDerivWithinAt ψ
      ((ContinuousLinearMap.toSpanSingleton ℂ (3 / 4 * Complex.cos θ)).restrictScalars ℝ) R θ := by
    intro θ _
    exact (((Complex.hasDerivAt_sin θ).const_mul (3 / 4 : ℂ)).hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt
  have hinj : InjOn ψ R := injOn_sin_three_quarters fun θ hθ ↦ hθ.1
  have hcov : {z : ℂ | |z.re| < 1 / 2 ∧ |z.im| < 1 / 2 ∧ |z.im| < a / k} ⊆ ψ '' R := by
    rintro z ⟨hx, hy, hya⟩
    obtain ⟨θ, h1, h2, h3, h4⟩ := exists_sin_eq hx
    have h5 : b₀ = 2 * (a / k) := by rw [hb₀]; ring
    exact ⟨θ, ⟨h1, by linarith, by linarith, h3⟩, h4⟩
  have hdet : ∀ θ : ℂ, ((ContinuousLinearMap.toSpanSingleton ℂ
      (3 / 4 * Complex.cos θ)).restrictScalars ℝ).det
        = Complex.normSq (3 / 4 * Complex.cos θ) := by
    intro θ
    rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
      LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
    congr 1
    exact (ContinuousLinearMap.det_toSpanSingleton _)
  have himage : ∫ z in ψ '' R, ‖Q.eval z‖ ^ q
      = ∫ θ in R, Complex.normSq (3 / 4 * Complex.cos θ) * ‖Q.eval (ψ θ)‖ ^ q := by
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hRm hderiv hinj]
    refine setIntegral_congr_fun hRm fun θ _ ↦ ?_
    simp only [hdet, abs_of_nonneg (Complex.normSq_nonneg _), smul_eq_mul]
  have hptwise : ∀ θ ∈ R, Complex.normSq (3 / 4 * Complex.cos θ) * ‖Q.eval (ψ θ)‖ ^ q
      ≤ 6 * 2 ^ q * ‖T θ‖ ^ q := fun θ hθ ↦ normSq_mul_rpow_le hq0.le hθ.2.2.1 hθ.2.2.2
  -- the integral over the rectangle
  set E₀ : ℝ := Real.exp ((A + 1) * (2 * a))
  have hline : ∀ y ∈ Icc (-b₀) b₀,
      ∫ x in -Real.pi..Real.pi, ‖T (x + y * Complex.I)‖ ^ q ≤ E₀ ^ q * (8 / 3 * X) :=
    fun y hy ↦ integral_norm_sin_line_le ha hk hq hQ (abs_le.2 hy)
  have hbox : ∫ θ in B, ‖T θ‖ ^ q ≤ 2 * b₀ * (E₀ ^ q * (8 / 3 * X)) :=
    setIntegral_rectangle_le Real.pi_pos.le hb₀0.le hTc (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hline
  have hTB : IntegrableOn (fun θ ↦ ‖T θ‖ ^ q) B := hTc.continuousOn.integrableOn_compact hBc
  have hψint : IntegrableOn (fun z ↦ ‖Q.eval z‖ ^ q) (ψ '' R) := by
    refine (hQc.continuousOn.integrableOn_compact
      (hBc.image (show Continuous ψ by fun_prop))).mono_set (image_mono hRB)
  calc ∫ z in {z : ℂ | |z.re| < 1 / 2 ∧ |z.im| < 1 / 2 ∧ |z.im| < a / k}, ‖Q.eval z‖ ^ q
      ≤ ∫ z in ψ '' R, ‖Q.eval z‖ ^ q :=
        setIntegral_mono_set hψint (.of_forall fun z ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (Eventually.of_forall hcov)
    _ = ∫ θ in R, Complex.normSq (3 / 4 * Complex.cos θ) * ‖Q.eval (ψ θ)‖ ^ q := himage
    _ ≤ ∫ θ in R, 6 * 2 ^ q * ‖T θ‖ ^ q := by
        refine setIntegral_mono_on ?_ ((hTB.mono_set hRB).const_mul _) hRm hptwise
        refine (IntegrableOn.mono_set ?_ hRB)
        refine ContinuousOn.integrableOn_compact hBc (Continuous.continuousOn ?_)
        exact (Complex.continuous_normSq.comp (by fun_prop)).mul (hQc.comp (by fun_prop))
    _ = 6 * 2 ^ q * ∫ θ in R, ‖T θ‖ ^ q := integral_const_mul _ _
    _ ≤ 6 * 2 ^ q * (2 * b₀ * (E₀ ^ q * (8 / 3 * X))) := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ hbox) (by positivity)
        exact setIntegral_mono_set hTB (.of_forall fun z ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (Eventually.of_forall hRB)
    _ ≤ 128 * a * (2 * E₀) ^ q / k * X := by
        have h1 : 0 ≤ a * (2 * E₀) ^ q / k * X :=
          mul_nonneg (div_nonneg (mul_nonneg ha.le (Real.rpow_nonneg (by positivity) _)) hk0.le)
            hX0
        have h2 : 6 * 2 ^ q * (2 * b₀ * (E₀ ^ q * (8 / 3 * X)))
            = 64 * (a * (2 * E₀) ^ q / k * X) := by
          rw [Real.mul_rpow zero_le_two (show 0 ≤ E₀ from (Real.exp_pos _).le), hb₀]
          ring
        have h3 : 128 * a * (2 * E₀) ^ q / k * X = 128 * (a * (2 * E₀) ^ q / k * X) := by ring
        linarith

private lemma add_rpow_le_two_rpow {u v q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : 1 ≤ q) :
    (u + v) ^ q ≤ 2 ^ q * (u ^ q + v ^ q) := by
  lift u to ℝ≥0 using hu
  lift v to ℝ≥0 using hv
  have h : (u + v) ^ q ≤ 2 ^ (q - 1) * (u ^ q + v ^ q) :=
    NNReal.rpow_add_le_mul_rpow_add_rpow u v hq
  have h' : (u + v) ^ q ≤ 2 ^ q * (u ^ q + v ^ q) :=
    h.trans (mul_le_mul_left (NNReal.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) _)
  exact_mod_cast h'

/-- A subset of the strip `|x| ≤ 1/2`, `|y| ≤ b` has area at most `2 b`. -/
private lemma measureReal_le_two_mul {S : Set ℂ} {b : ℝ} (hb : 0 ≤ b)
    (hSB : S ⊆ Icc (-(1 / 2)) (1 / 2) ×ℂ Icc (-b) b) : volume.real S ≤ 2 * b := by
  have hBc : IsCompact (Icc (-(1 / 2) : ℝ) (1 / 2) ×ℂ Icc (-b) b) :=
    isCompact_Icc.reProdIm isCompact_Icc
  refine (measureReal_mono hSB hBc.measure_lt_top.ne).trans_eq ?_
  have h := Complex.volume_preserving_equiv_real_prod.symm.measure_preimage_equiv
    (Icc (-(1 / 2) : ℝ) (1 / 2) ×ℂ Icc (-b) b)
  have hpre : Complex.measurableEquivRealProd.symm ⁻¹'
      (Icc (-(1 / 2) : ℝ) (1 / 2) ×ℂ Icc (-b) b) = Icc (-(1 / 2)) (1 / 2) ×ˢ Icc (-b) b := rfl
  rw [hpre, Measure.volume_eq_prod, Measure.prod_prod] at h
  rw [Measure.real, ← h, ENNReal.toReal_mul, Real.volume_Icc, Real.volume_Icc,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by linarith)]
  ring

/-- The bookkeeping of the constants in `exists_setIntegral_tube_le`. -/
private lemma tube_constants_le {a q E₀ Y k : ℝ} (ha : 0 < a) (hq : 1 ≤ q) (hE₀1 : 1 ≤ E₀)
    (hk0 : 0 < k) (hY : 0 ≤ Y) :
    2 ^ q * (128 * a * (2 * E₀) ^ q / k * (2 ^ q * (2 * Y)) + 2 * a / k * Y) ≤
      ((260 * a + 2) * (8 * E₀)) ^ q / k * Y := by
  have hq0 : 0 < q := one_pos.trans_le hq
  have h11 : (1 : ℝ) ≤ (4 * E₀) ^ q := Real.one_le_rpow (by linarith) hq0.le
  have h12 : (2 * E₀) ^ q * 2 ^ q = (4 * E₀) ^ q := by
    rw [← Real.mul_rpow (by positivity) zero_le_two]
    ring_nf
  have h13 : (8 * E₀) ^ q = 2 ^ q * (4 * E₀) ^ q := by
    rw [← Real.mul_rpow zero_le_two (by positivity)]
    ring_nf
  have h14 : (260 * a + 2) * (8 * E₀) ^ q ≤ ((260 * a + 2) * (8 * E₀)) ^ q := by
    rw [Real.mul_rpow (x := 260 * a + 2) (y := 8 * E₀) (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le
      (show (1 : ℝ) ≤ 260 * a + 2 by linarith) hq)
      (Real.rpow_nonneg (by positivity) _)
  have hXI : 0 ≤ Y / k := div_nonneg hY hk0.le
  have h15 : 256 * a * (4 * E₀) ^ q + 2 * a ≤ (260 * a + 2) * (4 * E₀) ^ q := by
    have h16 := mul_le_mul_of_nonneg_left h11 (show (0 : ℝ) ≤ 2 * a by positivity)
    linarith [show (0 : ℝ) ≤ (2 * a + 2) * (4 * E₀) ^ q by positivity]
  calc 2 ^ q * (128 * a * (2 * E₀) ^ q / k * (2 ^ q * (2 * Y)) + 2 * a / k * Y)
      = 2 ^ q * (256 * a * (4 * E₀) ^ q + 2 * a) * (Y / k) := by
        rw [← h12]
        ring
    _ ≤ (260 * a + 2) * (8 * E₀) ^ q * (Y / k) := by
        refine mul_le_mul_of_nonneg_right ?_ hXI
        refine (mul_le_mul_of_nonneg_left h15 (Real.rpow_nonneg zero_le_two q)).trans_eq ?_
        rw [h13]
        ring
    _ ≤ ((260 * a + 2) * (8 * E₀)) ^ q * (Y / k) := mul_le_mul_of_nonneg_right h14 hXI
    _ = ((260 * a + 2) * (8 * E₀)) ^ q / k * Y := by ring

/-- The integral of `‖f‖ ^ q` on a set, if `f` is close to `g` there. -/
private lemma setIntegral_rpow_le_of_norm_sub_le {f g : ℂ → ℂ} {S : Set ℂ} {I q V : ℝ}
    (hSm : MeasurableSet S) (hSfin : volume S < ⊤) (hq : 1 ≤ q) (hI : 0 ≤ I)
    (hg : IntegrableOn (fun z ↦ ‖g z‖ ^ q) S) (hfg : ∀ z ∈ S, ‖f z - g z‖ ≤ I)
    (hV : volume.real S ≤ V) :
    ∫ z in S, ‖f z‖ ^ q ≤ 2 ^ q * ((∫ z in S, ‖g z‖ ^ q) + I ^ q * V) := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hIint : IntegrableOn (fun _ : ℂ ↦ I ^ q) S := integrableOn_const hSfin.ne
  have h2 : ∫ z in S, ‖f z‖ ^ q ≤ ∫ z in S, 2 ^ q * (‖g z‖ ^ q + I ^ q) := by
    refine integral_mono_of_nonneg (.of_forall fun z ↦ Real.rpow_nonneg (norm_nonneg _) _)
      ((hg.add hIint).const_mul _) ((ae_restrict_iff' hSm).2 (.of_forall fun z hz ↦ ?_))
    refine le_trans (Real.rpow_le_rpow (norm_nonneg _) ?_ hq0)
      (add_rpow_le_two_rpow (norm_nonneg _) hI hq)
    exact (norm_le_norm_add_norm_sub' (f z) (g z)).trans (add_le_add le_rfl (hfg z hz))
  rw [integral_const_mul, integral_add hg hIint, setIntegral_const, smul_eq_mul,
    mul_comm (volume.real S)] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hV (Real.rpow_nonneg hI _))) (Real.rpow_nonneg zero_le_two _))

/-- The integral of `‖Q‖ ^ q` on `[-3/4, 3/4]`, if the polynomial `Q` is close to `f` there. -/
private lemma integral_norm_eval_rpow_le {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    {Q : Polynomial ℂ} {I q : ℝ} (hq : 1 ≤ q) (hI : 0 ≤ I)
    (hfQ : ∀ t ∈ Icc (-(3 / 4) : ℝ) (3 / 4), ‖f t - Q.eval (t : ℂ)‖ ≤ I) :
    (∫ t in (-(3 / 4) : ℝ)..(3 / 4), ‖Q.eval (t : ℂ)‖ ^ q) ≤
      2 ^ q * (2 * ((∫ t in (-1 : ℝ)..1, ‖f t‖ ^ q) + I ^ q)) := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hfc : ContinuousOn (fun t : ℝ ↦ ‖f t‖ ^ q) (Icc (-1) 1) := by
    refine ContinuousOn.rpow_const ?_ fun _ _ ↦ Or.inr hq0
    refine (hf.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht ↦ ?_).norm
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨ht.1, ht.2⟩
  have hsub : Icc (-(3 / 4) : ℝ) (3 / 4) ⊆ Icc (-1) 1 := Icc_subset_Icc (by norm_num) (by norm_num)
  have hfint : IntervalIntegrable (fun t : ℝ ↦ ‖f t‖ ^ q) volume (-(3 / 4)) (3 / 4) :=
    (hfc.mono hsub).intervalIntegrable_of_Icc (by norm_num)
  have h4 := intervalIntegral.integral_mono_on (g := fun t : ℝ ↦ 2 ^ q * (‖f t‖ ^ q + I ^ q))
    (by norm_num : (-(3 / 4) : ℝ) ≤ 3 / 4)
    (((Q.continuous.comp Complex.continuous_ofReal).norm.rpow_const
      fun _ ↦ Or.inr hq0).intervalIntegrable (μ := volume) _ _)
    ((hfint.add intervalIntegrable_const).const_mul _) fun t ht ↦ by
      have h5 := hfQ t ht
      rw [norm_sub_rev] at h5
      refine le_trans (Real.rpow_le_rpow (norm_nonneg _) ?_ hq0)
        (add_rpow_le_two_rpow (norm_nonneg _) hI hq)
      exact (norm_le_norm_add_norm_sub' _ (f t)).trans (add_le_add le_rfl h5)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hfint intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at h4
  have h6 : (∫ t in (-(3 / 4) : ℝ)..(3 / 4), ‖f t‖ ^ q) ≤ ∫ t in (-1 : ℝ)..1, ‖f t‖ ^ q :=
    intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
      (.of_forall fun t ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (hfc.intervalIntegrable_of_Icc (by norm_num))
  have h7 : 0 ≤ I ^ q := Real.rpow_nonneg hI _
  have h8 : 0 ≤ ∫ t in (-1 : ℝ)..1, ‖f t‖ ^ q :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  refine h4.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _))
  linarith

/-- **The tube estimate in one variable.** Let `f` be holomorphic near the closed unit disc with
`|f| ≤ E ^ k I` there. Then the integral of `|f| ^ q` in the strip `|x| < 1/2`, `|y| < a/k` is at
most `(C ^ q / k) (∫_{-1}^1 |f| ^ q + I ^ q)`. -/
theorem exists_setIntegral_tube_le {E a : ℝ} (hE : 1 ≤ E) (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∀ q : ℝ, 1 ≤ q → ∀ (f : ℂ → ℂ) (I : ℝ), 0 ≤ I →
      AnalyticOnNhd ℂ f (closedBall 0 1) → (∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ E ^ k * I) →
      ∫ z in {z : ℂ | |z.re| < 1 / 2 ∧ |z.im| < 1 / 2 ∧ |z.im| < a / k}, ‖f z‖ ^ q ≤
        C ^ q / k * ((∫ t in (-1 : ℝ)..1, ‖f t‖ ^ q) + I ^ q) := by
  obtain ⟨A, hA⟩ := pow_unbounded_of_one_lt (4 * E) (show (1 : ℝ) < 5 / 4 by norm_num)
  set E₀ : ℝ := Real.exp ((A + 1) * (2 * a))
  have hE₀1 : 1 ≤ E₀ := Real.one_le_exp (by positivity)
  refine ⟨(260 * a + 2) * (8 * E₀), one_le_mul_of_one_le_of_one_le (by linarith) (by linarith),
    fun k hk q hq f I hI hf hfE ↦ ?_⟩
  have hq0 : 0 < q := one_pos.trans_le hq
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set S : Set ℂ := {z : ℂ | |z.re| < 1 / 2 ∧ |z.im| < 1 / 2 ∧ |z.im| < a / k}
  obtain ⟨Q, hQdeg, hQ'⟩ := exists_polynomial_norm_sub_le hf hfE (A * k)
  have hQ : ∀ z : ℂ, ‖z‖ ≤ 4 / 5 → ‖f z - Q.eval z‖ ≤ 4 * (E ^ k * I) * (4 / 5) ^ (A * k) := by
    intro z hz
    refine (hQ' (4 / 5) (by norm_num) z hz).trans_eq ?_
    rw [pow_succ]
    ring
  have hsmall : ∀ z : ℂ, ‖z‖ ≤ 4 / 5 → ‖f z - Q.eval z‖ ≤ I := by
    intro z hz
    refine (hQ z hz).trans ?_
    have h1 : 4 * E ^ k ≤ (5 / 4) ^ (A * k) := by
      rw [pow_mul]
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hA.le k)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega))
        (pow_nonneg (zero_le_one.trans hE) _)
    have h2 : 4 * E ^ k * (4 / 5) ^ (A * k) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
      rw [← mul_pow]
      norm_num
    calc 4 * (E ^ k * I) * (4 / 5) ^ (A * k) = 4 * E ^ k * (4 / 5) ^ (A * k) * I := by ring
      _ ≤ 1 * I := mul_le_mul_of_nonneg_right h2 hI
      _ = I := one_mul I
  have hSn : ∀ z ∈ S, ‖z‖ ≤ 4 / 5 := by
    intro z hz
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
    have h1 : z.re ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hz.1.le 2
    have h2 : z.im ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hz.2.1.le 2
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  have hre : Measurable fun z : ℂ ↦ |z.re| := Complex.continuous_re.abs.measurable
  have him : Measurable fun z : ℂ ↦ |z.im| := Complex.continuous_im.abs.measurable
  have hSm : MeasurableSet S :=
    (measurableSet_lt hre measurable_const).inter
      ((measurableSet_lt him measurable_const).inter (measurableSet_lt him measurable_const))
  have hak : 0 < a / k := div_pos ha hk0
  have hSB : S ⊆ Icc (-(1 / 2)) (1 / 2) ×ℂ Icc (-(a / k)) (a / k) := fun z hz ↦
    ⟨abs_le.1 hz.1.le, abs_le.1 hz.2.2.le⟩
  have hBc : IsCompact (Icc (-(1 / 2) : ℝ) (1 / 2) ×ℂ Icc (-(a / k)) (a / k)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hSfin : volume S < ⊤ := (measure_mono hSB).trans_lt hBc.measure_lt_top
  have hSvol : volume.real S ≤ 2 * a / k :=
    (measureReal_le_two_mul hak.le hSB).trans_eq (mul_div_assoc _ _ _).symm
  have hQc : Continuous fun z ↦ ‖Q.eval z‖ ^ q :=
    Q.continuous.norm.rpow_const fun _ ↦ Or.inr hq0.le
  have hQS : IntegrableOn (fun z ↦ ‖Q.eval z‖ ^ q) S :=
    (hQc.continuousOn.integrableOn_compact hBc).mono_set hSB
  -- from `f` to `Q` on the strip
  have h1 : ∫ z in S, ‖f z‖ ^ q ≤ 2 ^ q * ((∫ z in S, ‖Q.eval z‖ ^ q) + I ^ q * (2 * a / k)) :=
    setIntegral_rpow_le_of_norm_sub_le hSm hSfin hq hI hQS
      (fun z hz ↦ hsmall z (hSn z hz)) hSvol
  -- from `Q` to `f` on the interval
  set X : ℝ := ∫ t in (-1 : ℝ)..1, ‖f t‖ ^ q
  have hX0 : 0 ≤ X := intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦
    Real.rpow_nonneg (norm_nonneg _) _
  have h3 : (∫ t in (-(3 / 4) : ℝ)..(3 / 4), ‖Q.eval (t : ℂ)‖ ^ q) ≤ 2 ^ q * (2 * (X + I ^ q)) := by
    refine integral_norm_eval_rpow_le hf hq hI fun t ht ↦ hsmall t ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the constants
  have h8 := setIntegral_strip_polynomial_le ha hk hq hQdeg
  have h9 : (∫ z in S, ‖Q.eval z‖ ^ q)
      ≤ 128 * a * (2 * E₀) ^ q / k * (2 ^ q * (2 * (X + I ^ q))) :=
    h8.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have h10 : I ^ q * (2 * a / k) ≤ 2 * a / k * (X + I ^ q) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hX0) (by positivity)
  exact (h1.trans (mul_le_mul_of_nonneg_left (add_le_add h9 h10)
    (Real.rpow_nonneg zero_le_two _))).trans
    (tube_constants_le ha hq hE₀1 hk0 (add_nonneg hX0 (Real.rpow_nonneg hI _)))

end RealSampling
