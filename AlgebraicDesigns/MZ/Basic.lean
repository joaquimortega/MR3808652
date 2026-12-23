/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.MZ.Tube
public import AlgebraicDesigns.Geometry.Normal

/-!
# Marcinkiewicz–Zygmund inequalities

Theorem 2.4 and Corollaries 3.2 and 2.6 of the paper. See `blueprint/M06_MZ.md`.
-/

open MeasureTheory Metric Set Filter Topology RealSampling
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

variable {n d : ℕ} {ι : Type*} {p : ι → MvPolynomial (Fin n) ℝ} {M : Set (Rn n)}

/-- The sum of the gradients at one point near each set of an area regular partition: this is the
bound of (5) in the proof of Theorem 2.4. The points `x i` are at geodesic distance at most `1 / t`
of the sets, of diameter at most `1 / t`. -/
theorem IsAlgebraicManifold.exists_sum_gradient_le (hM : IsAlgebraicManifold d p M) :
    ∃ (C : ℝ) (t₀ : ℕ), 0 < C ∧ 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t → ∀ (N : ℕ) (R : Fin N → Set M),
      IsAreaRegularPartition d M R → ∀ x : Fin N → M,
        (∀ i, ∀ y ∈ R i, geodesicDist M (x i) y ≤ 1 / t) → ∀ P : MvPolynomial (Fin n) ℝ,
          P.totalDegree ≤ t → (N : ℝ)⁻¹ * ∑ i, ‖tangentialGradient M P (x i)‖ ≤
            C * t * ∫ y, |polyFun M P y| ∂normVol d M := by
  sorry

/-- **Theorem 2.4** (Marcinkiewicz–Zygmund inequalities). Only the outer balls of (2) are
needed. -/
theorem theorem2_4 (hM : IsAlgebraicManifold d p M) (hd : 0 < d) {c₂ : ℝ} (hc₂ : 0 < c₂) :
    ∃ A : ℝ, 0 < A ∧ ∀ t N : ℕ, A * (t : ℝ) ^ d ≤ N → ∀ R : Fin N → Set M,
      IsAreaRegularPartition d M R →
        (∀ i, ∃ y : M, R i ⊆ geodesicBall y (c₂ * (N : ℝ) ^ (-(1 / d : ℝ)))) →
          ∀ x : Fin N → M, (∀ i, x i ∈ R i) → ∀ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ t →
            1 / 2 * ∫ y, |polyFun M P y| ∂normVol d M ≤ (N : ℝ)⁻¹ * ∑ i, |polyFun M P (x i)| ∧
              (N : ℝ)⁻¹ * ∑ i, |polyFun M P (x i)| ≤
                3 / 2 * ∫ y, |polyFun M P y| ∂normVol d M := by
  sorry

/-- The vector `Q(x) = (Q₁(x), …, Q_m(x))`. -/
def polyVec {m : ℕ} (M : Set (Rn n)) (Q : Fin m → MvPolynomial (Fin n) ℝ) (x : M) : Rn m :=
  WithLp.toLp 2 fun j ↦ polyFun M (Q j) x

/-- **Corollary 3.2**, for vectors with any number `m` of components; the constant `A` does not
depend on `m`. -/
theorem corollary3_2 (hM : IsAlgebraicManifold d p M) (hd : 0 < d) (k : ℕ) {c₂ : ℝ}
    (hc₂ : 0 < c₂) :
    ∃ A : ℝ, 0 < A ∧ ∀ t N : ℕ, 1 ≤ t → A * (t : ℝ) ^ d ≤ N → ∀ R : Fin N → Set M,
      IsAreaRegularPartition d M R →
        (∀ i, ∃ y : M, R i ⊆ geodesicBall y (c₂ * (N : ℝ) ^ (-(1 / d : ℝ)))) →
          ∀ x : Fin N → M, (∀ i, x i ∈ R i) →
            ∀ (m : ℕ) (Q : Fin m → MvPolynomial (Fin n) ℝ), (∀ j, (Q j).totalDegree ≤ t + k) →
              1 / (2 * √m) * ∫ y, ‖polyVec M Q y‖ ∂normVol d M ≤
                  (N : ℝ)⁻¹ * ∑ i, ‖polyVec M Q (x i)‖ ∧
                (N : ℝ)⁻¹ * ∑ i, ‖polyVec M Q (x i)‖ ≤
                  3 / 2 * √m * ∫ y, ‖polyVec M Q y‖ ∂normVol d M := by
  sorry

/-- **Corollary 3.2** with the constants of the paper, for `m ≤ 2 d`. -/
theorem corollary3_2_of_le (hM : IsAlgebraicManifold d p M) (hd : 0 < d) (k : ℕ) {c₂ : ℝ}
    (hc₂ : 0 < c₂) :
    ∃ A : ℝ, 0 < A ∧ ∀ t N : ℕ, 1 ≤ t → A * (t : ℝ) ^ d ≤ N → ∀ R : Fin N → Set M,
      IsAreaRegularPartition d M R →
        (∀ i, ∃ y : M, R i ⊆ geodesicBall y (c₂ * (N : ℝ) ^ (-(1 / d : ℝ)))) →
          ∀ x : Fin N → M, (∀ i, x i ∈ R i) →
            ∀ m : ℕ, m ≤ 2 * d → ∀ Q : Fin m → MvPolynomial (Fin n) ℝ,
              (∀ j, (Q j).totalDegree ≤ t + k) →
                1 / (3 * √d) * ∫ y, ‖polyVec M Q y‖ ∂normVol d M ≤
                    (N : ℝ)⁻¹ * ∑ i, ‖polyVec M Q (x i)‖ ∧
                  (N : ℝ)⁻¹ * ∑ i, ‖polyVec M Q (x i)‖ ≤
                    3 * √d * ∫ y, ‖polyVec M Q y‖ ∂normVol d M := by
  sorry

/-- **Corollary 2.6** (Marcinkiewicz–Zygmund inequalities for the tangential gradient). The
constant `K` depends only on `M`, and not on the constant `c₂` of the partition. -/
theorem corollary2_6 [Finite ι] (hM : IsAlgebraicManifold d p M) (hd : 0 < d) :
    ∃ K : ℝ, 0 < K ∧ ∀ c₂ : ℝ, 0 < c₂ → ∃ A : ℝ, 0 < A ∧ ∀ t N : ℕ, A * (t : ℝ) ^ d ≤ N →
      ∀ R : Fin N → Set M, IsAreaRegularPartition d M R →
        (∀ i, ∃ y : M, R i ⊆ geodesicBall y (c₂ * (N : ℝ) ^ (-(1 / d : ℝ)))) →
          ∀ x : Fin N → M, (∀ i, x i ∈ R i) → ∀ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ t →
            1 / K * ∫ y, ‖tangentialGradient M P y‖ ∂normVol d M ≤
                (N : ℝ)⁻¹ * ∑ i, ‖tangentialGradient M P (x i)‖ ∧
              (N : ℝ)⁻¹ * ∑ i, ‖tangentialGradient M P (x i)‖ ≤
                K * ∫ y, ‖tangentialGradient M P y‖ ∂normVol d M := by
  sorry

end AlgebraicDesigns
