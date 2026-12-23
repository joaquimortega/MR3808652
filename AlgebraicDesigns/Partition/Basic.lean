/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.Partition.Ahlfors
public import AlgebraicDesigns.Geometry.Volume

/-!
# Area regular partitions of an algebraic manifold

Proposition 2.3 of the paper. See `blueprint/M04_Partition.md`.
-/

open MeasureTheory Metric Set Filter Topology RealSampling
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

variable {n d : ℕ} {M : Set (Rn n)}

/-- **Proposition 2.3.** For all large `N` there is an area regular partition of `M` in `N` sets,
each of which contains a geodesic ball of radius `c₁ N^{-1/d}` and is contained in the geodesic ball
with the same centre and radius `c₂ N^{-1/d}`. -/
theorem proposition2_3 (hM : IsCompact M) (hc : IsConnected M) (hs : IsSmoothSubmanifold d M)
    (hd : 0 < d) :
    ∃ (c₁ c₂ : ℝ) (N₀ : ℕ), 0 < c₁ ∧ 0 < c₂ ∧ ∀ N : ℕ, N₀ ≤ N → ∃ R : Fin N → Set M,
      IsAreaRegularPartition d M R ∧ ∀ i, ∃ x : M,
        geodesicBall x (c₁ * (N : ℝ) ^ (-(1 / d : ℝ))) ⊆ R i ∧
          R i ⊆ geodesicBall x (c₂ * (N : ℝ) ^ (-(1 / d : ℝ))) := by
  sorry

end AlgebraicDesigns
