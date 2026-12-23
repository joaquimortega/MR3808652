/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Analytic.Inverse

/-!
# An analytic implicit function along a compact set

The local implicit functions of `Φ ((x, ζ), v) = 0` at the points `((0, ζ), 0)`, `ζ` in a compact
set `K ⊆ ℂ`, glue to one function for `x` near `0`. See `blueprint/M07_Geometry.md`.
-/

open Set Filter Topology Metric

@[expose] public section

namespace RealSampling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A local form of the analytic implicit root theorem with explicit radii. -/
theorem exists_radius_implicit {Φ : (E × ℂ) × ℂ → ℂ} {w₀ : E × ℂ} (hΦ : AnalyticAt ℂ Φ (w₀, 0))
    (h0 : Φ (w₀, 0) = 0) (hd : deriv (fun v ↦ Φ (w₀, v)) 0 ≠ 0) :
    ∃ g : E × ℂ → ℂ, ∃ ρ > 0, ∃ e > 0, ∀ w ∈ ball w₀ ρ, AnalyticAt ℂ g w ∧ ‖g w‖ < e ∧
      Φ (w, g w) = 0 ∧ ∀ v : ℂ, ‖v‖ < e → Φ (w, v) = 0 → g w = v := by
  obtain ⟨g, hg, hg0, hgΦ, hiff⟩ := hΦ.exists_analyticAt_eventually_eq_zero_iff h0 hd
  change g w₀ = 0 at hg0
  obtain ⟨e, he, h1⟩ := Metric.eventually_nhds_iff.1 hiff
  have h2 : ∀ᶠ w in 𝓝 w₀, AnalyticAt ℂ g w ∧ ‖g w‖ < e ∧ Φ (w, g w) = 0 ∧ dist w w₀ < e := by
    refine hg.eventually_analyticAt.and (Filter.Eventually.and ?_
      (hgΦ.and (Metric.ball_mem_nhds _ he)))
    exact hg.continuousAt.norm.eventually_lt_const (by simpa [hg0] using he)
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨g, ρ, hρ, e, he, fun w hw ↦ ?_⟩
  obtain ⟨hw1, hw2, hw3, hw4⟩ := h2 (mem_ball.1 hw)
  refine ⟨hw1, hw2, hw3, fun v hv hΦv ↦ (h1 (y := (w, v)) ?_).1 hΦv⟩
  rw [Prod.dist_eq]
  exact max_lt hw4 (by simpa using hv)

/-- **Implicit function along a compact set.** -/
theorem exists_implicit_on_compact {Φ : (E × ℂ) × ℂ → ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hΦ : ∀ ζ ∈ K, AnalyticAt ℂ Φ ((0, ζ), 0))
    (h0 : ∀ ζ ∈ K, Φ ((0, ζ), 0) = 0) (hd : ∀ ζ ∈ K, deriv (fun v ↦ Φ ((0, ζ), v)) 0 ≠ 0) :
    ∃ ε > 0, ∃ g : E × ℂ → ℂ, (∀ ζ ∈ K, g (0, ζ) = 0) ∧ ∀ᶠ x in 𝓝 (0 : E), ∀ ζ ∈ K,
      (ζ ∈ interior K → AnalyticAt ℂ g (x, ζ)) ∧ ‖g (x, ζ)‖ < ε ∧ Φ ((x, ζ), g (x, ζ)) = 0 ∧
        ∀ v : ℂ, ‖v‖ < ε → Φ ((x, ζ), v) = 0 → v = g (x, ζ) := by
  classical
  have hloc : ∀ ζ : K, ∃ g : E × ℂ → ℂ, ∃ ρ > 0, ∃ e > 0, ∀ w ∈ ball ((0 : E), (ζ : ℂ)) ρ,
      AnalyticAt ℂ g w ∧ ‖g w‖ < e ∧ Φ (w, g w) = 0 ∧
        ∀ v : ℂ, ‖v‖ < e → Φ (w, v) = 0 → g w = v := fun ζ ↦
    exists_radius_implicit (hΦ _ ζ.property) (h0 _ ζ.property) (hd _ ζ.property)
  choose g ρ hρ e he hg using hloc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun ζ : K ↦ ball (ζ : ℂ) (ρ ζ / 2))
    (fun _ ↦ isOpen_ball) fun ζ hζ ↦ mem_iUnion.2 ⟨⟨ζ, hζ⟩, mem_ball_self (half_pos (hρ _))⟩
  obtain ⟨ε, hε, hεe⟩ : ∃ ε > (0 : ℝ), ∀ i ∈ t, ε ≤ e i := by
    have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i ∈ t, ε ≤ e i := by
      rw [eventually_all_finset]
      exact fun i _ ↦ Filter.Eventually.mono (Ioo_mem_nhdsGT (he i)) fun x hx ↦ hx.2.le
    obtain ⟨ε, hε⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ε, hε.2, hε.1⟩
  have hmem : ∀ i, ∀ x : E, ∀ ζ : ℂ, ‖x‖ < ρ i → ζ ∈ closedBall (i : ℂ) (ρ i / 2) →
      (x, ζ) ∈ ball ((0 : E), (i : ℂ)) (ρ i) := by
    intro i x ζ hx hζ
    rw [← ball_prod_same]
    exact ⟨by simpa using hx, closedBall_subset_ball (half_lt_self (hρ i)) hζ⟩
  have hgood : ∀ᶠ x in 𝓝 (0 : E), ∀ i ∈ t, ‖x‖ < ρ i ∧
      ∀ ζ ∈ K ∩ closedBall (i : ℂ) (ρ i / 2), ‖g i (x, ζ)‖ < ε := by
    rw [eventually_all_finset]
    intro i _
    have hx : ∀ᶠ x in 𝓝 (0 : E), ‖x‖ < ρ i :=
      continuous_norm.continuousAt.eventually_lt_const (by simpa using hρ i)
    refine hx.and ((hK.inter_right isClosed_closedBall).eventually_forall_of_forall_eventually
      fun ζ hζ ↦ ?_)
    have hw := hmem i 0 ζ (by simpa using hρ i) hζ.2
    have hz : g i (0, ζ) = 0 :=
      (hg i _ hw).2.2.2 0 (by simpa using he i) (h0 ζ hζ.1)
    exact (hg i _ hw).1.continuousAt.norm.eventually_lt_const (by simpa [hz] using hε)
  set G : E × ℂ → ℂ := fun w ↦
    if h : ∃ i ∈ t, w.2 ∈ ball (i : ℂ) (ρ i / 2) then g h.choose w else 0
  have hG : ∀ x : E, (∀ i ∈ t, ‖x‖ < ρ i ∧
      ∀ ζ ∈ K ∩ closedBall (i : ℂ) (ρ i / 2), ‖g i (x, ζ)‖ < ε) →
      ∀ ζ ∈ K, ∀ i ∈ t, ζ ∈ ball (i : ℂ) (ρ i / 2) → G (x, ζ) = g i (x, ζ) := by
    intro x hx ζ hζ i hi hζi
    have hex : ∃ j ∈ t, (x, ζ).2 ∈ ball (j : ℂ) (ρ j / 2) := ⟨i, hi, hζi⟩
    obtain ⟨hj, hζj⟩ := hex.choose_spec
    simp only [G, dite_eq_left hex]
    set j := hex.choose
    have hwi := hmem i x ζ (hx i hi).1 (ball_subset_closedBall hζi)
    have hwj := hmem j x ζ (hx j hj).1 (ball_subset_closedBall hζj)
    exact (hg j _ hwj).2.2.2 _
      (((hx i hi).2 ζ ⟨hζ, ball_subset_closedBall hζi⟩).trans_le (hεe j hj)) (hg i _ hwi).2.2.1
  have hcover : ∀ ζ ∈ K, ∃ i ∈ t, ζ ∈ ball (i : ℂ) (ρ i / 2) := fun ζ hζ ↦ by
    simpa using ht hζ
  refine ⟨ε, hε, G, fun ζ hζ ↦ ?_, ?_⟩
  · obtain ⟨i, hi, hζi⟩ := hcover ζ hζ
    rw [hG 0 hgood.self_of_nhds ζ hζ i hi hζi]
    exact (hg i _ (hmem i 0 ζ (by simpa using hρ i) (ball_subset_closedBall hζi))).2.2.2 0
      (by simpa using he i) (h0 ζ hζ)
  filter_upwards [hgood.eventually_nhds] with x hxn ζ hζ
  have hx := hxn.self_of_nhds
  obtain ⟨i, hi, hζi⟩ := hcover ζ hζ
  have hw := hmem i x ζ (hx i hi).1 (ball_subset_closedBall hζi)
  rw [hG x hx ζ hζ i hi hζi]
  refine ⟨fun hζint ↦ ?_, (hx i hi).2 ζ ⟨hζ, ball_subset_closedBall hζi⟩, (hg i _ hw).2.2.1,
    fun v hv hΦv ↦ ((hg i _ hw).2.2.2 v (hv.trans_le (hεe i hi)) hΦv).symm⟩
  refine (hg i _ hw).1.congr ?_
  have h1 : ∀ᶠ w : E × ℂ in 𝓝 (x, ζ), ∀ i ∈ t, ‖w.1‖ < ρ i ∧
      ∀ ζ ∈ K ∩ closedBall (i : ℂ) (ρ i / 2), ‖g i (w.1, ζ)‖ < ε :=
    (continuous_fst.tendsto (x, ζ)).eventually hxn
  have h2 : ∀ᶠ w : E × ℂ in 𝓝 (x, ζ), w.2 ∈ K ∧ w.2 ∈ ball (i : ℂ) (ρ i / 2) :=
    (continuous_snd.tendsto (x, ζ)).eventually
      (Filter.Eventually.and (mem_interior_iff_mem_nhds.1 hζint) (isOpen_ball.mem_nhds hζi))
  filter_upwards [h1, h2] with w hw1 hw2
  exact (hG w.1 hw1 w.2 hw2.1 i hi hw2.2).symm

end RealSampling
