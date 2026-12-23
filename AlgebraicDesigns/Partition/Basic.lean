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

Proposition 2.3 of the paper. The normalized volume is Ahlfors regular for the distance of `ℝⁿ`,
so `exists_partition_of_ahlfors` applies with a generic linear function; the Euclidean balls are
then compared with the geodesic balls. See `blueprint/M04_Partition.md`.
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
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  have : ConnectedSpace M := isConnected_iff_connectedSpace.1 hc
  have := isProbabilityMeasure_normVol hM hc.nonempty hs
  have := nullSingletonClass_normVol hM hc.nonempty hs hd
  have : NullSingletonClass ((normVol d M).map (Subtype.val : M → Rn n)) := by
    refine ⟨fun y => ?_⟩
    rw [Measure.map_apply measurable_subtypeVal (measurableSet_singleton y)]
    exact (subsingleton_singleton.preimage Subtype.val_injective).measure_zero _
  obtain ⟨v, hv⟩ := exists_null_hyperplanes ((normVol d M).map (Subtype.val : M → Rn n))
  have hg : Continuous fun x : M => inner ℝ v (x : Rn n) :=
    continuous_const.inner continuous_subtypeVal
  have hg0 : ∀ c, normVol d M ((fun x : M => inner ℝ v (x : Rn n)) ⁻¹' {c}) = 0 := by
    intro c
    have hm : MeasurableSet {x : Rn n | inner ℝ v x = c} :=
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet
    have h := hv c
    rw [Measure.map_apply measurable_subtypeVal hm] at h
    exact h
  obtain ⟨a, b, ha, -, hab⟩ := exists_normVol_ball hM hc.nonempty hs
  obtain ⟨c₁, c₂, N₀, hc₁, hc₂, H⟩ := exists_partition_of_ahlfors (μ := normVol d M) hg hg0 hd ha
    (fun x r hr => (hab x r hr).1) (fun x r hr => (hab x r hr).2)
  obtain ⟨C, hC, hgeo⟩ := exists_geodesicDist_le hM hc hs
  have hC0 : 0 < C := one_pos.trans_le hC
  refine ⟨c₁, 2 * C * c₂, max N₀ 1, hc₁, by positivity, fun N hN => ?_⟩
  obtain ⟨R, hR, hcov, hint, hballs⟩ := H N ((le_max_left _ _).trans hN)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 ((le_max_right _ _).trans hN)
  refine ⟨R, ⟨fun i => (hR i).1, fun i => (hR i).2, hcov, hint⟩, fun i => ?_⟩
  obtain ⟨x, hin, hout⟩ := hballs i
  refine ⟨x, fun y hy => hin ?_, fun y hy => ?_⟩
  · rw [mem_ball, dist_comm]
    exact (hgeo x y).1.trans_lt hy
  · have h1 := mem_closedBall'.1 (hout hy)
    have h2 : 0 < c₂ * (N : ℝ) ^ (-(1 / d : ℝ)) := mul_pos hc₂ (Real.rpow_pos_of_pos hN0 _)
    refine (hgeo x y).2.trans_lt ((mul_le_mul_of_nonneg_left h1 hC0.le).trans_lt ?_)
    have := mul_pos hC0 h2
    linarith

end AlgebraicDesigns
