/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.Algebra.Dimension
public import AlgebraicDesigns.Geometry.Volume
public import RealSampling.Tube.Majorant
public import RealSampling.Tube.LocalComplexification

/-!
# The integral on a tubular domain of the complexification

Lemma 3.1 of the paper, which is Theorem 10 of R. J. Berman, J. Ortega-Cerdà, *Sampling of real
multivariate polynomials and pluripotential theory* (reference [5], MR3805019), and Cauchy's
inequality for the tangential gradient. The proofs of the tube estimates are adapted from the
formalization of that paper. See `blueprint/M05_Tube.md`.
-/

open MeasureTheory Metric Set Filter Topology RealSampling
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

variable {n d : ℕ} {ι : Type*} {p : ι → MvPolynomial (Fin n) ℝ} {M : Set (Rn n)}

/-- Near a point of `M` the complexification is the image of a complex chart. -/
theorem IsAlgebraicManifold.exists_complexZeroSet_subset (hM : IsAlgebraicManifold d p M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ a ∈ M, ∃ (P : Rn n →L[ℝ] Rn d) (g : Rn d → Rn n) (G : Cn d → Cn n),
      IsComplexChart M a ρ P g G ∧ G '' polydisc d ρ ⊆ complexZeroSet p ∧
        ∃ s : ℝ, 0 < s ∧ complexZeroSet p ∩ ball (toCn a) s ⊆ G '' polydisc d ρ := by
  sorry

/-- **Lemma 3.1.** For large `t`, the integral of `|P|` on the tubular domain of radius `1 / t` of
the complexification is at most `C t^{-d} ∫_M |P|`, for all the polynomials `P` of degree at most
`t`. The measure of `X` is the Hausdorff measure of dimension `2 d`. -/
theorem lemma3_1 (hM : IsAlgebraicManifold d p M) :
    ∃ (C : ℝ) (t₀ : ℕ), 0 < C ∧ 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t → ∀ P : MvPolynomial (Fin n) ℝ,
      P.totalDegree ≤ t →
        ∫⁻ z in complexTube p M (1 / t), ‖MvPolynomial.aeval (fun j ↦ z j) P‖ₑ
            ∂Measure.hausdorffMeasure (2 * d) ≤
          ENNReal.ofReal (C / (t : ℝ) ^ d * ∫ x, |polyFun M P x| ∂normVol d M) := by
  sorry

/-- **Cauchy's inequality** in the proof of Theorem 2.4: for large `t` the tangential gradient at a
point of `M` is at most `C t^{2d+1}` times the integral of `|P|` in the ball of `X` of radius
`1 / t`. -/
theorem IsAlgebraicManifold.exists_cauchy (hM : IsAlgebraicManifold d p M) :
    ∃ (C : ℝ) (t₀ : ℕ), 0 < C ∧ 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t → ∀ (P : MvPolynomial (Fin n) ℝ) (x : M),
      ENNReal.ofReal ‖tangentialGradient M P x‖ ≤
        ENNReal.ofReal (C * (t : ℝ) ^ (2 * d + 1)) *
          ∫⁻ z in complexZeroSet p ∩ closedBall (toCn (x : Rn n)) (1 / t),
            ‖MvPolynomial.aeval (fun j ↦ z j) P‖ₑ ∂Measure.hausdorffMeasure (2 * d) := by
  sorry

end AlgebraicDesigns
