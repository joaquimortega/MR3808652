/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Sets with null boundary and slices

For a finite measure without atoms on a subset of `ℝⁿ` there is a linear function whose level sets
are null. With it one can cut a set with null boundary into pieces with null boundary and given
measures. See `blueprint/M04_Partition.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

/-- For a finite measure without atoms on a Euclidean space there is a vector `v` such that all the
hyperplanes orthogonal to `v` are null. -/
theorem exists_null_hyperplanes {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    [NoAtoms μ] : ∃ v : E, ∀ c : ℝ, μ {x | inner ℝ v x = c} = 0 := by
  sorry

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [IsFiniteMeasure μ]

/-- If the level sets of a continuous function `g` are null, a set with null boundary can be cut
into pieces with null boundary and given measures `m i` whose sum is the measure of the set. -/
theorem exists_slices {g : X → ℝ} (hg : Continuous g) (hg0 : ∀ c, μ (g ⁻¹' {c}) = 0) {S : Set X}
    (hS : MeasurableSet S) (hS0 : μ (frontier S) = 0) {q : ℕ} (m : Fin q → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hsum : ∑ i, m i = μ.real S) :
    ∃ T : Fin q → Set X, (∀ i, MeasurableSet (T i) ∧ μ (frontier (T i)) = 0 ∧ T i ⊆ S ∧
      μ.real (T i) = m i) ∧ Pairwise (Function.onFun Disjoint T) ∧ μ (S \ ⋃ i, T i) = 0 := by
  sorry

end AlgebraicDesigns
