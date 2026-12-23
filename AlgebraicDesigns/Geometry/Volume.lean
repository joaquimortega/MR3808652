/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.Geometry.Geodesic

/-!
# The normalized volume

The normalized volume is a probability measure, positive on open sets, and the measure of a ball of
radius `r` is comparable to `r^d`. See `blueprint/M03_Geodesic.md`.
-/

open MeasureTheory Metric Set Filter Topology RealSampling
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

variable {n d : ℕ} {M : Set (Rn n)}

/-- The normalized volume is a probability measure. -/
theorem isProbabilityMeasure_normVol (hM : IsCompact M) (hne : M.Nonempty)
    (hs : IsSmoothSubmanifold d M) : IsProbabilityMeasure (normVol d M) := by
  sorry

/-- The normalized volume is positive on the nonempty open sets. -/
theorem isOpenPosMeasure_normVol (hM : IsCompact M) (hne : M.Nonempty)
    (hs : IsSmoothSubmanifold d M) : (normVol d M).IsOpenPosMeasure := by
  sorry

/-- The normalized volume is a positive multiple of the volume. -/
theorem exists_normVol_eq_smul (hM : IsCompact M) (hne : M.Nonempty)
    (hs : IsSmoothSubmanifold d M) : ∃ κ : ℝ≥0, 0 < κ ∧ normVol d M = κ • vol d M := by
  sorry

/-- The normalized volume is Ahlfors regular: the measure of a ball of radius `r` is comparable to
`r^d`. -/
theorem exists_normVol_ball (hM : IsCompact M) (hne : M.Nonempty) (hs : IsSmoothSubmanifold d M) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ (x : M) (r : ℝ), 0 < r →
      (normVol d M).real (closedBall x r) ≤ b * r ^ d ∧
        (r ≤ 1 → a * r ^ d ≤ (normVol d M).real (ball x r)) := by
  sorry

end AlgebraicDesigns
