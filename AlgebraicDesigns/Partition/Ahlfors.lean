/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.Partition.Tree
public import AlgebraicDesigns.Partition.Slices

/-!
# Area regular partitions of Ahlfors regular spaces

The theorem of Gigante and Leopardi (reference [18] of the paper) for the compact connected metric
spaces with a probability measure that is Ahlfors regular of dimension `d`, under the additional
hypothesis that some continuous function has null level sets. See `blueprint/M04_Partition.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

/-- Existence of partitions into closed sets of measure `1 / N` with inner and outer balls of
radius comparable to `N^{-1/d}`. -/
theorem exists_partition_of_ahlfors {X : Type*} [MetricSpace X] [CompactSpace X]
    [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {g : X → ℝ} (hg : Continuous g) (hg0 : ∀ c, μ (g ⁻¹' {c}) = 0) {d : ℕ} (hd : 0 < d)
    {a b : ℝ} (ha : 0 < a) (hub : ∀ (x : X) (r : ℝ), 0 < r → μ.real (closedBall x r) ≤ b * r ^ d)
    (hlb : ∀ (x : X) (r : ℝ), 0 < r → r ≤ 1 → a * r ^ d ≤ μ.real (ball x r)) :
    ∃ (c₁ c₂ : ℝ) (N₀ : ℕ), 0 < c₁ ∧ 0 < c₂ ∧ ∀ N : ℕ, N₀ ≤ N → ∃ R : Fin N → Set X,
      (∀ i, IsClosed (R i) ∧ μ (R i) = (N : ℝ≥0∞)⁻¹) ∧ ⋃ i, R i = univ ∧
        (∀ i j, i ≠ j → μ (R i ∩ R j) = 0) ∧
          ∀ i, ∃ x : X, ball x (c₁ * (N : ℝ) ^ (-(1 / d : ℝ))) ⊆ R i ∧
            R i ⊆ closedBall x (c₂ * (N : ℝ) ^ (-(1 / d : ℝ))) := by
  sorry

end AlgebraicDesigns
