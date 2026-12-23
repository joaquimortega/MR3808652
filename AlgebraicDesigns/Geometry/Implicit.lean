/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.Defs

/-!
# Submanifolds given by equations

A set that is given, near each of its points, by `e` equations with independent differentials is a
smooth submanifold of codimension `e`. See `blueprint/M09_Examples.md`.
-/

open MeasureTheory Metric Set Filter Topology RealSampling
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

variable {n d : ℕ} {M : Set (Rn n)}

/-- Implicit function theorem: a set given locally by `e` smooth equations with surjective
differential is a submanifold of dimension `n - e`. -/
theorem isSmoothSubmanifold_of_equations {e : ℕ} (hed : e + d = n)
    (h : ∀ x ∈ M, ∃ (U : Set (Rn n)) (F : Rn n → Rn e), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ F U ∧
      Function.Surjective (fderiv ℝ F x) ∧ M ∩ U = {y | y ∈ U ∧ F y = 0}) :
    IsSmoothSubmanifold d M := by
  sorry

end AlgebraicDesigns
