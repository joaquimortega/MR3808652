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

/-- The points of a manifold of positive dimension are null. -/
theorem nullSingletonClass_normVol (hM : IsCompact M) (hne : M.Nonempty)
    (hs : IsSmoothSubmanifold d M) (hd : 0 < d) : NullSingletonClass (normVol d M) := by
  obtain ⟨a, b, -, -, h⟩ := exists_normVol_ball hM hne hs
  have := isProbabilityMeasure_normVol hM hne hs
  refine ⟨fun x ↦ ?_⟩
  rw [← measureReal_eq_zero_iff]
  refine le_antisymm (ge_of_tendsto (f := fun r : ℝ ↦ b * r ^ d) (x := 𝓝[>] 0) ?_ ?_)
    measureReal_nonneg
  · have : Tendsto (fun r : ℝ ↦ b * r ^ d) (𝓝 0) (𝓝 (b * 0 ^ d)) :=
      (continuous_const.mul (continuous_pow d)).tendsto 0
    simpa [hd.ne'] using this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (measureReal_mono
      (singleton_subset_iff.2 (mem_closedBall_self (le_of_lt hr)))).trans (h x r hr).1

/-- One point can be added to each set of an area regular partition. -/
theorem IsAreaRegularPartition.union_singleton [NullSingletonClass (normVol d M)] {N : ℕ}
    {R : Fin N → Set M} (h : IsAreaRegularPartition d M R) (x : Fin N → M) :
    IsAreaRegularPartition d M fun i ↦ R i ∪ {x i} where
  isClosed i := (h.isClosed i).union isClosed_singleton
  measure_eq i := by
    refine le_antisymm ((measure_union_le _ _).trans
      (by rw [h.measure_eq i, measure_singleton, add_zero])) ?_
    rw [← h.measure_eq i]
    exact measure_mono subset_union_left
  iUnion_eq := eq_univ_of_subset (iUnion_mono fun i ↦ subset_union_left) h.iUnion_eq
  measure_inter i j hij := by
    refine measure_mono_null (t := (R i ∩ R j) ∪ ({x i} ∪ {x j})) ?_ ?_
    · rintro y ⟨h1 | h1, h2 | h2⟩
      · exact .inl ⟨h1, h2⟩
      · exact .inr (.inr h2)
      · exact .inr (.inl h1)
      · exact .inr (.inl h1)
    · rw [measure_union_null_iff, measure_union_null_iff]
      exact ⟨h.measure_inter i j hij, measure_singleton _, measure_singleton _⟩

end AlgebraicDesigns
