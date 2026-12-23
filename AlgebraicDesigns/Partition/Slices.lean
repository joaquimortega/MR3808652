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

## Implementation notes

* `NoAtoms` is Mathlib's class "there is no atom", which gives `μ {x} = 0` by
  `Measure.isAtom_singleton_iff`. It is not the class `NullSingletonClass` of measures whose points
  are null, so a user of `exists_null_hyperplanes` has to provide `NoAtoms μ` itself.
* The proof of `exists_null_hyperplanes` needs no separate case for the trivial space.
* In `exists_slices` the continuity of `c ↦ μ (S ∩ {g ≤ c})` follows from dominated convergence,
  and the three cases of the first cut are in the private lemma `exists_slice`.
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
  set κ : Measure E := volume.restrict (ball 0 1) with hκ
  have hκ0 : κ ≠ 0 := by
    rw [hκ, Ne, Measure.restrict_eq_zero]
    exact (measure_ball_pos volume (0 : E) one_pos).ne'
  have : IsFiniteMeasure κ := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  set T : Set (E × E × E) := {p | inner ℝ p.1 (p.2.1 - p.2.2) = 0} with hT
  have hTm : MeasurableSet T :=
    (isClosed_eq (continuous_fst.inner ((continuous_fst.comp continuous_snd).sub
      (continuous_snd.comp continuous_snd))) continuous_const).measurableSet
  have hdiag : (μ.prod μ) (diagonal E) = 0 := by
    rw [Measure.prod_apply measurableSet_diagonal]
    have (x : E) : Prod.mk x ⁻¹' diagonal E = {x} := by
      ext y
      simp [eq_comm]
    exact lintegral_eq_zero_of_ae_eq_zero <| Eventually.of_forall fun x => by
      have hx : μ {x} = 0 := by_contra fun h =>
        NoAtoms.not_isAtom {x} (Measure.isAtom_singleton_iff.2 (pos_iff_ne_zero.2 h))
      simpa [this] using hx
  have h0 : (κ.prod (μ.prod μ)) T = 0 := by
    rw [Measure.prod_apply_symm hTm]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hdiag] with p hp
    have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.2 hp
    have hsub : (fun v => (v, p)) ⁻¹' T ⊆ ((ℝ ∙ (p.1 - p.2))ᗮ : Submodule ℝ E) := fun v hv =>
      Submodule.mem_orthogonal_singleton_iff_inner_left.2 hv
    have htop : (ℝ ∙ (p.1 - p.2))ᗮ ≠ ⊤ := by
      rw [Ne, Submodule.orthogonal_eq_top_iff, Submodule.span_singleton_eq_bot]
      exact hne
    exact nonpos_iff_eq_zero.1 <| (measure_mono hsub).trans <|
      (Measure.restrict_le_self _).trans (Measure.addHaar_submodule volume _ htop).le
  rw [Measure.prod_apply hTm] at h0
  have : (ae κ).NeBot := ae_neBot.2 hκ0
  obtain ⟨v, hv⟩ := ((lintegral_eq_zero_iff (measurable_measure_prodMk_left hTm)).1 h0).exists
  refine ⟨v, fun c => ?_⟩
  have hsub : {x | inner ℝ v x = c} ×ˢ {x | inner ℝ v x = c} ⊆ Prod.mk v ⁻¹' T := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only [mem_ofPred_eq] at hx hy
    simp [hT, inner_sub_right, hx, hy]
  have := measure_mono_null hsub hv
  rwa [Measure.prod_prod, mul_self_eq_zero] at this

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [IsFiniteMeasure μ]

omit [TopologicalSpace X] [BorelSpace X] in
/-- If the level sets of `g` are null, the measure of `S ∩ {g ≤ c}` depends continuously on
`c`. -/
private theorem continuous_measureReal_inter_Iic {g : X → ℝ} (hg : Measurable g)
    (hg0 : ∀ c, μ (g ⁻¹' {c}) = 0) (S : Set X) :
    Continuous fun c => μ.real (S ∩ g ⁻¹' Iic c) := by
  have heq : (fun c => μ.real (S ∩ g ⁻¹' Iic c))
      = fun c => ∫ x in S, (g ⁻¹' Iic c).indicator (fun _ => (1 : ℝ)) x ∂μ := by
    funext c
    rw [setIntegral_indicator (hg measurableSet_Iic), setIntegral_const, smul_eq_mul, mul_one]
  rw [heq, continuous_iff_continuousAt]
  intro c₀
  refine continuousAt_of_dominated (bound := fun _ => 1)
    (Eventually.of_forall fun c => ?_) (Eventually.of_forall fun c => ?_) (integrable_const _) ?_
  · exact (measurable_const.indicator (hg measurableSet_Iic)).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    exact (norm_indicator_le_norm_self _ _).trans norm_one.le
  · refine ae_restrict_of_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hg0 c₀)] with x hx
    rcases lt_or_gt_of_ne (show g x ≠ c₀ from hx) with h | h
    · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      filter_upwards [Ioi_mem_nhds h] with c hc
      exact (indicator_of_mem (show x ∈ g ⁻¹' Iic c from (mem_Ioi.1 hc).le) (fun _ => (1 : ℝ))).symm
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Iio_mem_nhds h] with c hc
      exact (indicator_of_notMem (show x ∉ g ⁻¹' Iic c from not_le.2 hc) (fun _ => (1 : ℝ))).symm

/-- One cut: a set with null boundary contains a piece of any given smaller measure, such that the
piece and its complement in the set have null boundaries. -/
private theorem exists_slice {g : X → ℝ} (hg : Continuous g) (hg0 : ∀ c, μ (g ⁻¹' {c}) = 0)
    {S : Set X} (hS : MeasurableSet S) (hS0 : μ (frontier S) = 0) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ μ.real S) :
    ∃ A ⊆ S, MeasurableSet A ∧ μ (frontier A) = 0 ∧ μ (frontier (S \ A)) = 0 ∧ μ.real A = t := by
  rcases ht0.eq_or_lt with rfl | ht0
  · exact ⟨∅, empty_subset _, .empty, by simp, by simpa using hS0, measureReal_empty⟩
  rcases ht.eq_or_lt with rfl | ht
  · exact ⟨S, Subset.rfl, hS, hS0, by simp, rfl⟩
  have hbot : Tendsto (fun c => μ (S ∩ g ⁻¹' Iic c)) atBot (𝓝 0) := by
    have h := tendsto_measure_iInter_atBot (μ := μ) (s := fun c => S ∩ g ⁻¹' Iic c)
      (fun c => (hS.inter (hg.measurable measurableSet_Iic)).nullMeasurableSet)
      (fun _ _ h => inter_subset_inter_right _ (preimage_mono (Iic_subset_Iic.2 h)))
      ⟨0, measure_ne_top _ _⟩
    have he : ⋂ c, S ∩ g ⁻¹' Iic c = ∅ :=
      eq_empty_of_forall_notMem fun x hx => by
        have := (mem_iInter.1 hx (g x - 1)).2
        simp only [mem_preimage, mem_Iic] at this
        linarith
    rwa [he, measure_empty] at h
  have htop : Tendsto (fun c => μ (S ∩ g ⁻¹' Iic c)) atTop (𝓝 (μ S)) := by
    have h := tendsto_measure_iUnion_atTop (μ := μ) (s := fun c => S ∩ g ⁻¹' Iic c)
      (fun _ _ h => inter_subset_inter_right _ (preimage_mono (Iic_subset_Iic.2 h)))
    have he : ⋃ c, S ∩ g ⁻¹' Iic c = S := by
      rw [← inter_iUnion, ← preimage_iUnion, iUnion_Iic, preimage_univ, inter_univ]
    rwa [he] at h
  obtain ⟨c₁, hc₁⟩ := (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hbot).eventually
    (gt_mem_nhds (show (0 : ℝ≥0∞).toReal < t by simpa using ht0))).exists
  obtain ⟨c₂, hc₂⟩ := (((ENNReal.tendsto_toReal (measure_ne_top μ S)).comp htop).eventually
    (lt_mem_nhds (show t < (μ S).toReal from ht))).exists
  obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge
    (continuous_measureReal_inter_Iic hg.measurable hg0 S) ⟨c₁, hc₁.le⟩ ⟨c₂, hc₂.le⟩
  have hfr : μ (frontier (g ⁻¹' Iic c)) = 0 :=
    measure_mono_null (frontier_le_subset_eq hg continuous_const) (hg0 c)
  refine ⟨S ∩ g ⁻¹' Iic c, inter_subset_left, hS.inter (hg.measurable measurableSet_Iic),
    ?_, ?_, hc⟩
  · refine measure_mono_null ((frontier_inter_subset _ _).trans ?_) (measure_union_null hS0 hfr)
    exact union_subset_union inter_subset_left inter_subset_right
  · rw [sdiff_self_inter, sdiff_eq]
    refine measure_mono_null ((frontier_inter_subset _ _).trans ?_) (measure_union_null hS0 hfr)
    rw [frontier_compl]
    exact union_subset_union inter_subset_left inter_subset_right

/-- If the level sets of a continuous function `g` are null, a set with null boundary can be cut
into pieces with null boundary and given measures `m i` whose sum is the measure of the set. -/
theorem exists_slices {g : X → ℝ} (hg : Continuous g) (hg0 : ∀ c, μ (g ⁻¹' {c}) = 0) {S : Set X}
    (hS : MeasurableSet S) (hS0 : μ (frontier S) = 0) {q : ℕ} (m : Fin q → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hsum : ∑ i, m i = μ.real S) :
    ∃ T : Fin q → Set X, (∀ i, MeasurableSet (T i) ∧ μ (frontier (T i)) = 0 ∧ T i ⊆ S ∧
      μ.real (T i) = m i) ∧ Pairwise (Function.onFun Disjoint T) ∧ μ (S \ ⋃ i, T i) = 0 := by
  induction q generalizing S with
  | zero =>
    have h : μ S = 0 := (measureReal_eq_zero_iff).1 (by simpa using hsum.symm)
    exact ⟨fun _ => ∅, fun i => i.elim0, fun i => i.elim0, measure_mono_null sdiff_subset h⟩
  | succ q ih =>
    rw [Fin.sum_univ_succ] at hsum
    have h0 : m 0 ≤ μ.real S := by
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hm (Fin.succ i)
      linarith
    obtain ⟨A, hAS, hAm, hA0, hA0', hA⟩ := exists_slice hg hg0 hS hS0 (hm 0) h0
    obtain ⟨T, hT, hTd, hTc⟩ := ih (hS.diff hAm) hA0' (fun i => m i.succ) (fun i => hm _)
      (by rw [measureReal_sdiff hAS hAm]; linarith)
    have hdisj : ∀ i, Disjoint A (T i) := fun i =>
      disjoint_sdiff_self_right.mono_right (hT i).2.2.1
    refine ⟨Fin.cons A T, fun i => ?_, fun i j hij => ?_, measure_mono_null ?_ hTc⟩
    · cases i using Fin.cases with
      | zero => exact ⟨hAm, hA0, hAS, hA⟩
      | succ i => exact ⟨(hT i).1, (hT i).2.1, (hT i).2.2.1.trans sdiff_subset, (hT i).2.2.2⟩
    · cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j => exact hdisj j
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (hdisj i).symm
        | succ j => exact hTd (ne_of_apply_ne Fin.succ hij)
    · rintro x ⟨hxS, hx⟩
      rw [mem_iUnion, not_exists] at hx
      refine ⟨⟨hxS, hx 0⟩, ?_⟩
      rw [mem_iUnion, not_exists]
      exact fun i => hx i.succ

end AlgebraicDesigns
