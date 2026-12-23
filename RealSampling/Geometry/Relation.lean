/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Algebra.HilbertFunction

/-!
# Algebraic relations on a variety of dimension `n`

If the smallest algebraic set that contains `M ⊆ ℝᵐ` has dimension at most `n`, every polynomial
on `M` is algebraic over any `n` affine functions, with control of the degrees; the proof compares
the number of monomials with the bound `N_k = O(kⁿ)`. It is used for the local geometry of `M`
(Berman and Ortega-Cerdà, *Sampling of real multivariate polynomials and pluripotential theory*).
See `blueprint/M01_Hilbert.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ} {M : Set (Rn m)}

/-- The counting argument: if `N_k ≤ C₀ kⁿ` and `J` is large enough, the products `ℓ^β pʲ` with
`|β| ≤ J k` and `j ≤ J` are linearly dependent on `M`. -/
private theorem exists_linear_relation {C₀ : ℝ}
    (hC₀ : ∀ k : ℕ, 1 ≤ k → (dimPoly M k : ℝ) ≤ C₀ * (k : ℝ) ^ n) {J : ℕ} (hJ1 : 1 ≤ J)
    (hJ : (n.factorial : ℝ) * 2 ^ n * C₀ < J + 1) {ℓ : Fin n → MvPolynomial (Fin m) ℝ}
    (hℓ : ∀ i, (ℓ i).totalDegree ≤ 1) {k : ℕ} (hk : 1 ≤ k) {p : MvPolynomial (Fin m) ℝ}
    (hp : p.totalDegree ≤ k) :
    ∃ a : Fin (J + 1) → MvPolynomial.restrictTotalDegree (Fin n) ℝ (J * k), a ≠ 0 ∧
      polyFun M (∑ j : Fin (J + 1),
        MvPolynomial.aeval ℓ (a j : MvPolynomial (Fin n) ℝ) * p ^ (j : ℕ)) = 0 := by
  let V := Fin (J + 1) → MvPolynomial.restrictTotalDegree (Fin n) ℝ (J * k)
  let Ψ : V →ₗ[ℝ] MvPolynomial (Fin m) ℝ :=
    ∑ j : Fin (J + 1), LinearMap.mulRight ℝ (p ^ (j : ℕ)) ∘ₗ (MvPolynomial.aeval ℓ).toLinearMap ∘ₗ
      (MvPolynomial.restrictTotalDegree (Fin n) ℝ (J * k)).subtype ∘ₗ LinearMap.proj j
  have hΨ (a : V) : Ψ a = ∑ j : Fin (J + 1),
      MvPolynomial.aeval ℓ (a j : MvPolynomial (Fin n) ℝ) * p ^ (j : ℕ) := by
    rw [LinearMap.sum_apply]
    rfl
  have hdeg (a : V) : polyFun M (Ψ a) ∈ polySpace M (2 * (J * k)) := by
    refine mem_polySpace_iff.2 ⟨Ψ a, ?_, rfl⟩
    rw [hΨ]
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [two_mul]
    refine add_le_add ?_ ?_
    · refine (totalDegree_aeval_le hℓ _).trans ?_
      rw [one_mul]
      exact (MvPolynomial.mem_restrictTotalDegree _ _ _).1 (a j).property
    · exact (MvPolynomial.totalDegree_pow _ _).trans
        (Nat.mul_le_mul (Nat.lt_succ_iff.1 j.isLt) hp)
  let T : V →ₗ[ℝ] polySpace M (2 * (J * k)) :=
    LinearMap.codRestrict _ (polyFun M ∘ₗ Ψ) hdeg
  have hrank : Module.finrank ℝ (polySpace M (2 * (J * k))) < Module.finrank ℝ V := by
    have hV : Module.finrank ℝ V = (J + 1) * (J * k + n).choose n := by
      simp [V, Module.finrank_pi_fintype, TauCeti.finrank_restrictTotalDegree]
    have hJk : 1 ≤ J * k := Nat.mul_pos hJ1 hk
    have : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    have hchoose : ((J * k : ℕ) : ℝ) ^ n / n.factorial ≤ ((J * k + n).choose n : ℝ) := by
      refine le_trans ?_ (add_one_pow_div_factorial_le_choose n (J * k))
      gcongr
      exact le_add_of_nonneg_right zero_le_one
    have hpos : (0 : ℝ) < ((J * k : ℕ) : ℝ) ^ n / n.factorial := by
      have : (0 : ℝ) < ((J * k : ℕ) : ℝ) := by exact_mod_cast hJk
      positivity
    have h1 : (dimPoly M (2 * (J * k)) : ℝ) < ((J + 1) * (J * k + n).choose n : ℕ) := by
      calc (dimPoly M (2 * (J * k)) : ℝ) ≤ C₀ * ((2 * (J * k) : ℕ) : ℝ) ^ n :=
            hC₀ _ (by omega)
        _ = (n.factorial * 2 ^ n * C₀) * (((J * k : ℕ) : ℝ) ^ n / n.factorial) := by
            rw [Nat.cast_mul, mul_pow, Nat.cast_ofNat]
            field_simp
        _ < (J + 1) * (((J * k : ℕ) : ℝ) ^ n / n.factorial) := mul_lt_mul_of_pos_right hJ hpos
        _ ≤ (J + 1) * ((J * k + n).choose n : ℝ) := by gcongr
        _ = ((J + 1) * (J * k + n).choose n : ℕ) := by push_cast; ring
    rw [hV]
    exact_mod_cast h1
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt
    (f := T) hrank)
  refine ⟨a, ha0, ?_⟩
  rw [← hΨ]
  exact congrArg Subtype.val (LinearMap.mem_ker.1 ha)

/-- If the smallest algebraic set that contains `M` has dimension at most `n`, then for all affine
functions `ℓ₁, …, ℓₙ` and every polynomial `p` of degree at most `k` there is a relation `A(ℓ₁, …,
ℓₙ, p) = 0` on `M`, with `A ≠ 0` of degree at most `J` in `p` and at most `J k` in the other
variables. The number `J` depends only on `M`. -/
theorem HasAlgebraicDimLE.exists_relation (h : HasAlgebraicDimLE n M) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ (ℓ : Fin n → MvPolynomial (Fin m) ℝ), (∀ i, (ℓ i).totalDegree ≤ 1) →
      ∀ k : ℕ, 1 ≤ k → ∀ p : MvPolynomial (Fin m) ℝ, p.totalDegree ≤ k →
        ∃ A : Polynomial (MvPolynomial (Fin n) ℝ), A ≠ 0 ∧ A.natDegree ≤ J ∧
          (∀ j, (A.coeff j).totalDegree ≤ J * k) ∧
          ∀ x : M,
            (A.map (MvPolynomial.eval fun i ↦ polyFun M (ℓ i) x)).eval (polyFun M p x) = 0 := by
  obtain ⟨C₀, hC₀⟩ := hasAlgebraicDimLE_iff.1 h
  obtain ⟨J, hJ1, hJ⟩ : ∃ J : ℕ, 1 ≤ J ∧ (n.factorial : ℝ) * 2 ^ n * C₀ < J + 1 := by
    refine ⟨⌈(n.factorial : ℝ) * 2 ^ n * C₀⌉₊ + 1, by omega, ?_⟩
    have := Nat.le_ceil ((n.factorial : ℝ) * 2 ^ n * C₀)
    push_cast
    linarith
  refine ⟨J, hJ1, fun ℓ hℓ k hk p hp ↦ ?_⟩
  obtain ⟨a, ha0, ha⟩ := exists_linear_relation hC₀ hJ1 hJ hℓ hk hp
  let A : Polynomial (MvPolynomial (Fin n) ℝ) :=
    ∑ j : Fin (J + 1), Polynomial.monomial (j : ℕ) (a j : MvPolynomial (Fin n) ℝ)
  have hcoeff (j : Fin (J + 1)) : A.coeff j = a j := by
    simp only [A, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Finsupp.single_apply, Fin.val_inj,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hdegA : A.natDegree ≤ J := Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 j.isLt)
  refine ⟨A, fun hA ↦ ha0 (funext fun j ↦ Subtype.ext ?_), hdegA, fun j ↦ ?_, fun x ↦ ?_⟩
  · rw [← hcoeff j, hA]
    exact Polynomial.coeff_zero _
  · by_cases hj : j < J + 1
    · rw [hcoeff ⟨j, hj⟩]
      exact (MvPolynomial.mem_restrictTotalDegree _ _ _).1 (a _).property
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  · have hcomp : (MvPolynomial.eval fun i ↦ (x : Rn m) i).comp
        (MvPolynomial.aeval ℓ).toRingHom =
          MvPolynomial.eval fun i ↦ polyFun M (ℓ i) x :=
      MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun i ↦ by simp [polyFun_apply])
    have h0 := congrFun ha x
    rw [polyFun_apply, map_sum] at h0
    simp only [A, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.eval_finsetSum,
      Polynomial.eval_monomial]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h0
    rw [map_mul, map_pow, ← hcomp, polyFun_apply]
    rfl

end RealSampling
