/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.Flow.Viability
public import AlgebraicDesigns.MZ.Basic
public import AlgebraicDesigns.Partition.Basic

/-!
# Moving the points along the gradient

Lemma 3.3 of the paper: the points of an area regular partition are moved along the integral curves
of `∇_M P / U_ε(|∇_M P|)`. See `blueprint/M07_Flow.md`.
-/

open MeasureTheory Metric Set Filter Topology RealSampling
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

variable {n d : ℕ} {ι : Type*} {p : ι → MvPolynomial (Fin n) ℝ} {M : Set (Rn n)}

/-- The integral curves of the field `∇_M P / max(|∇_M P|, ε)` on `M` for the polynomials
`P ∈ 𝒫_t⁰`: they stay in `M`, have speed at most `1`, and at each time they depend continuously on
the polynomial. -/
theorem IsAlgebraicManifold.exists_gradientFlow [Finite ι] (hM : IsAlgebraicManifold d p M) (t : ℕ)
    {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) :
    ∃ y : meanZeroSpace d M t → M → ℝ → M,
      (∀ f x, y f x 0 = x) ∧ (∀ x, ∀ s ∈ Icc 0 T, Continuous fun f ↦ y f x s) ∧
        ∀ (f : meanZeroSpace d M t) (P : MvPolynomial (Fin n) ℝ), polyFun M P = f → ∀ x,
          LipschitzOnWith 1 (fun s ↦ (y f x s : Rn n)) (Icc 0 T) ∧
            ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ polyFun M P (y f x s))
              (‖tangentialGradient M P (y f x s)‖ ^ 2 /
                max ‖tangentialGradient M P (y f x s)‖ ε) (Icc 0 T) s := by
  sorry

/-- **Lemma 3.3.** For `N ≥ A t^d` there is a continuous map `P ↦ (x₁(P), …, x_N(P))` from `𝒫_t⁰` to
`M^N` such that `⟨P, ∑ᵢ K_{xᵢ(P)}⟩ = ∑ᵢ P(xᵢ(P)) > 0` if `∫_M |∇_M P| = 1`. -/
theorem lemma3_3 [Finite ι] (hM : IsAlgebraicManifold d p M) (hd : 0 < d) :
    ∃ A : ℝ, 0 < A ∧ ∀ t N : ℕ, 1 ≤ N → A * (t : ℝ) ^ d ≤ N →
      ∃ x : meanZeroSpace d M t → Fin N → M, Continuous x ∧
        ∀ (K : M → M → ℝ), IsKernel (meanZeroSpace d M t) (normVol d M) K →
          ∀ (f : meanZeroSpace d M t) (P : MvPolynomial (Fin n) ℝ), polyFun M P = f →
            ∫ y, ‖tangentialGradient M P y‖ ∂normVol d M = 1 →
              ∫ y, polyFun M P y * ∑ i, K (x f i) y ∂normVol d M = ∑ i, polyFun M P (x f i) ∧
                0 < ∑ i, polyFun M P (x f i) := by
  sorry

end AlgebraicDesigns
