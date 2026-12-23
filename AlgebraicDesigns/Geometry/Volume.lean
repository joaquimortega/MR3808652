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

/-- The volume of a nonempty compact submanifold is positive and finite. -/
private theorem vol_univ_ne (hM : IsCompact M) (hne : M.Nonempty)
    (hs : IsSmoothSubmanifold d M) : vol d M univ ≠ 0 ∧ vol d M univ ≠ (∞ : ℝ≥0∞) := by
  have := isFiniteMeasure_vol hM hs
  have := isOpenPosMeasure_vol hM hs
  have := hne.to_subtype
  exact ⟨isOpen_univ.measure_ne_zero _ univ_nonempty, measure_ne_top _ _⟩

/-- The normalized volume is a probability measure. -/
theorem isProbabilityMeasure_normVol (hM : IsCompact M) (hne : M.Nonempty)
    (hs : IsSmoothSubmanifold d M) : IsProbabilityMeasure (normVol d M) := by
  obtain ⟨h0, h1⟩ := vol_univ_ne hM hne hs
  exact ⟨by rw [normVol, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 h1]⟩

/-- The normalized volume is positive on the nonempty open sets. -/
theorem isOpenPosMeasure_normVol (hM : IsCompact M) (hne : M.Nonempty)
    (hs : IsSmoothSubmanifold d M) : (normVol d M).IsOpenPosMeasure := by
  have := isOpenPosMeasure_vol hM hs
  exact Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.2 (vol_univ_ne hM hne hs).2)

/-- The normalized volume is a positive multiple of the volume. -/
theorem exists_normVol_eq_smul (hM : IsCompact M) (hne : M.Nonempty)
    (hs : IsSmoothSubmanifold d M) : ∃ κ : ℝ≥0, 0 < κ ∧ normVol d M = κ • vol d M := by
  obtain ⟨h0, h1⟩ := vol_univ_ne hM hne hs
  have hV : (vol d M univ).toNNReal ≠ 0 := (ENNReal.toNNReal_pos h0 h1).ne'
  refine ⟨(vol d M univ).toNNReal⁻¹, inv_pos.2 (pos_iff_ne_zero.2 hV), ?_⟩
  have h2 : ((vol d M univ).toNNReal⁻¹ : ℝ≥0∞) = (vol d M univ)⁻¹ := by
    rw [ENNReal.coe_toNNReal h1]
  rw [normVol, ← h2, ← ENNReal.coe_inv hV]
  rfl

/-- The normalized volume is Ahlfors regular: the measure of a ball of radius `r` is comparable to
`r^d`. -/
theorem exists_normVol_ball (hM : IsCompact M) (hne : M.Nonempty) (hs : IsSmoothSubmanifold d M) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ (x : M) (r : ℝ), 0 < r →
      (normVol d M).real (closedBall x r) ≤ b * r ^ d ∧
        (r ≤ 1 → a * r ^ d ≤ (normVol d M).real (ball x r)) := by
  obtain ⟨κ, hκ, h⟩ := exists_normVol_eq_smul hM hne hs
  obtain ⟨C, hC, hup⟩ := exists_vol_ball_le hM hs
  obtain ⟨c, hc, hlo⟩ := exists_le_vol_ball hM hs
  have hκ' : (0 : ℝ) < κ := NNReal.coe_pos.2 hκ
  refine ⟨κ * c, κ * C, mul_pos hκ' hc, mul_pos hκ' hC, fun x r hr ↦ ?_⟩
  rw [h, measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply, mul_assoc, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (hup x r hr) hκ'.le,
    fun hr1 ↦ mul_le_mul_of_nonneg_left (hlo x r hr hr1) hκ'.le⟩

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
