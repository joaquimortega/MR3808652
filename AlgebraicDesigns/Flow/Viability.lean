/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Integral curves in a closed set

A bounded Lipschitz vector field on a closed subset `S` of a finite-dimensional normed space,
tangent to `S`, has integral curves in `S` for all times, and they depend continuously on the field
(used in the proof of Lemma 3.3 of the paper). The field is extended to the whole space
(McShane extension followed by the radial retraction on the unit ball), Picard–Lindelöf gives the
curve, and Grönwall's inequality for the distance to `S` shows that it stays in `S`.
See `blueprint/M07_Flow.md`.
-/

open Metric Set Filter Topology
open scoped NNReal

@[expose] public noncomputable section

namespace AlgebraicDesigns

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The map `v ↦ v / max(|v|, ε)` takes values in the unit ball. -/
theorem norm_inv_max_smul_le_one {ε : ℝ} (hε : 0 < ε) (v : E) :
    ‖(max ‖v‖ ε)⁻¹ • v‖ ≤ 1 := by
  have hm : 0 < max ‖v‖ ε := lt_max_of_lt_right hε
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hm.le, inv_mul_le_iff₀ hm, mul_one]
  exact le_max_left _ _

/-- The map `v ↦ v / max(|v|, ε)` is `2 / ε`-Lipschitz. -/
theorem norm_inv_max_smul_sub_le {ε : ℝ} (hε : 0 < ε) (v w : E) :
    ‖(max ‖v‖ ε)⁻¹ • v - (max ‖w‖ ε)⁻¹ • w‖ ≤ 2 / ε * ‖v - w‖ := by
  set a := max ‖v‖ ε
  set b := max ‖w‖ ε
  have ha0 : 0 < a := lt_max_of_lt_right hε
  have hb0 : 0 < b := lt_max_of_lt_right hε
  have haε : ε ≤ a := le_max_right _ _
  have hab : |b - a| ≤ ‖v - w‖ := by
    rw [abs_sub_comm]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_norm_sub_norm_le _ _)
  have h1 : ‖a⁻¹ • (v - w)‖ ≤ ‖v - w‖ / ε := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ha0.le, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hε haε
  have h2 : ‖(a⁻¹ - b⁻¹) • w‖ ≤ ‖v - w‖ / ε := by
    have e : a⁻¹ - b⁻¹ = (b - a) / a / b := by
      have := ha0.ne'
      have := hb0.ne'
      field_simp
    rw [norm_smul, e, Real.norm_eq_abs, abs_div, abs_div, abs_of_pos ha0, abs_of_pos hb0]
    calc |b - a| / a / b * ‖w‖ ≤ |b - a| / a / b * b :=
          mul_le_mul_of_nonneg_left (le_max_left _ _)
            (div_nonneg (div_nonneg (abs_nonneg _) ha0.le) hb0.le)
      _ = |b - a| / a := div_mul_cancel₀ _ hb0.ne'
      _ ≤ ‖v - w‖ / ε := div_le_div₀ (norm_nonneg _) hab hε haε
  have hsplit : a⁻¹ • v - b⁻¹ • w = a⁻¹ • (v - w) + (a⁻¹ - b⁻¹) • w := by
    rw [smul_sub, sub_smul]; abel
  rw [hsplit, show 2 / ε * ‖v - w‖ = ‖v - w‖ / ε + ‖v - w‖ / ε by ring]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

variable [FiniteDimensional ℝ E]

/-- A Lipschitz field on `S` with values in the unit ball extends to a globally Lipschitz field
with values in the unit ball. -/
private theorem exists_lipschitz_extension_norm_le_one {S : Set E} {F : E → E} {L : ℝ≥0}
    (hF : LipschitzOnWith L F S) (hF1 : ∀ x ∈ S, ‖F x‖ ≤ 1) :
    ∃ (G : E → E) (K : ℝ≥0), LipschitzWith K G ∧ EqOn F G S ∧ ∀ x, ‖G x‖ ≤ 1 := by
  obtain ⟨g, hg, heq⟩ := hF.extend_finite_dimension
  set K := lipschitzExtensionConstant E * L
  refine ⟨fun x ↦ (max ‖g x‖ 1)⁻¹ • g x, 2 * K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_,
    fun x hx ↦ ?_, fun x ↦ norm_inv_max_smul_le_one one_pos (g x)⟩
  · have hxy : ‖g x - g y‖ ≤ K * dist x y := by
      simpa only [dist_eq_norm] using hg.dist_le_mul x y
    rw [dist_eq_norm, NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc]
    refine (norm_inv_max_smul_sub_le one_pos (g x) (g y)).trans ?_
    rw [div_one]
    exact mul_le_mul_of_nonneg_left hxy zero_le_two
  · simp only [max_eq_right (heq hx ▸ hF1 x hx), inv_one, one_smul, heq hx]

/-- A solution of `γ' = G(γ)` on `[0, T]` that starts in a closed set `S` stays in `S` if the
globally Lipschitz field `G` is equal on `S` to a field `F` tangent to `S`: Grönwall's inequality
for the distance to `S`. -/
private theorem mem_of_hasDerivWithinAt_of_tangent {S : Set E} (hS : IsClosed S) {F G : E → E}
    {K : ℝ≥0} (hG : LipschitzWith K G) (hFG : EqOn F G S)
    (htan : ∀ x ∈ S, Tendsto (fun h : ℝ ↦ infDist (x + h • F x) S / h) (𝓝[>] 0) (𝓝 0))
    {T : ℝ} {γ : ℝ → E} (h0 : γ 0 ∈ S)
    (hγ : ∀ s ∈ Icc 0 T, HasDerivWithinAt γ (G (γ s)) (Icc 0 T) s) :
    ∀ s ∈ Icc 0 T, γ s ∈ S := by
  have hγc : ContinuousOn γ (Icc 0 T) := fun s hs ↦ (hγ s hs).continuousWithinAt
  have hδ : ∀ s ∈ Icc 0 T, infDist (γ s) S ≤ gronwallBound 0 K 0 (s - 0) := by
    refine le_gronwallBound_of_liminf_deriv_right_le
      (f' := fun s ↦ K * infDist (γ s) S)
      ((continuous_infDist_pt S).comp_continuousOn hγc) (fun s hs r hr ↦ ?_)
      (by rw [infDist_zero_of_mem h0]) (fun s _ ↦ (add_zero _).ge)
    obtain ⟨z, hz, hzd⟩ := hS.exists_infDist_eq_dist ⟨_, h0⟩ (γ s)
    have hsub : Tendsto (fun t ↦ t - s) (𝓝[>] s) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun t ht ↦ sub_pos.2 ht⟩
      exact ((continuous_sub_right s).tendsto' s 0 (sub_self s)).mono_left nhdsWithin_le_nhds
    have h1 := (htan z hz).comp hsub
    have hd : HasDerivWithinAt γ (G (γ s)) (Ici s) s :=
      (hγ s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
    have h2 := tendsto_iff_norm_sub_tendsto_zero.1
      (hasDerivWithinAt_iff_tendsto_slope.1 hd.Ioi_of_Ici)
    rw [sdiff_singleton_eq_self self_notMem_Ioi] at h2
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine Eventually.frequently ?_
    filter_upwards [h3.eventually_lt_const (sub_pos.2 hr), self_mem_nhdsWithin] with t ht hts
    have hh : 0 < t - s := sub_pos.2 hts
    set h := t - s with hh'
    have hslope : ‖γ t - γ s - h • G (γ s)‖ = h * ‖slope γ s t - G (γ s)‖ := by
      have e : γ t - γ s - h • G (γ s) = h • (slope γ s t - G (γ s)) := by
        rw [smul_sub, hh', sub_smul_slope, vsub_eq_sub]
      rw [e, norm_smul, Real.norm_of_nonneg hh.le]
    have hGz : ‖G (γ s) - F z‖ ≤ K * infDist (γ s) S := by
      rw [hFG hz, hzd]
      simpa only [dist_eq_norm] using hG.dist_le_mul (γ s) z
    have hdist : dist (γ t) (z + h • F z) ≤
        h * ‖slope γ s t - G (γ s)‖ + infDist (γ s) S + h * (K * infDist (γ s) S) := by
      have e : γ t - (z + h • F z) =
          (γ t - γ s - h • G (γ s)) + (γ s - z) + h • (G (γ s) - F z) := by
        rw [smul_sub]; abel
      rw [dist_eq_norm, e]
      refine norm_add₃_le.trans (add_le_add (add_le_add hslope.le ?_) ?_)
      · rw [hzd, dist_eq_norm]
      · rw [norm_smul, Real.norm_of_nonneg hh.le]
        exact mul_le_mul_of_nonneg_left hGz hh.le
    have hmain := (infDist_le_infDist_add_dist (s := S) (x := γ t) (y := z + h • F z)).trans
      (add_le_add le_rfl hdist)
    simp only [Function.comp_apply, ← hh'] at ht
    rw [inv_mul_lt_iff₀ hh]
    have := mul_lt_mul_of_pos_left ht hh
    rw [mul_add, mul_div_cancel₀ _ hh.ne', mul_sub] at this
    linarith
  intro s hs
  refine (hS.mem_iff_infDist_zero ⟨_, h0⟩).2 (le_antisymm ?_ infDist_nonneg)
  simpa only [gronwallBound_ε0_δ0] using hδ s hs

/-- Existence of integral curves in a closed set `S`, for a Lipschitz field `F` on `S` with values
in the unit ball and tangent to `S`: `d(x + h F(x), S) = o(h)`. -/
theorem exists_integralCurve_of_tangent {S : Set E} (hS : IsClosed S) {F : E → E} {L : ℝ≥0}
    (hF : LipschitzOnWith L F S) (hF1 : ∀ x ∈ S, ‖F x‖ ≤ 1)
    (htan : ∀ x ∈ S, Tendsto (fun h : ℝ ↦ infDist (x + h • F x) S / h) (𝓝[>] 0) (𝓝 0))
    {T : ℝ} (hT : 0 ≤ T) {x : E} (hx : x ∈ S) :
    ∃ γ : ℝ → E, γ 0 = x ∧ (∀ s ∈ Icc 0 T, γ s ∈ S) ∧
      (∀ s ∈ Icc 0 T, HasDerivWithinAt γ (F (γ s)) (Icc 0 T) s) ∧
        LipschitzOnWith 1 γ (Icc 0 T) := by
  obtain ⟨G, K, hG, hFG, hG1⟩ := exists_lipschitz_extension_norm_le_one hF hF1
  have hPL : IsPicardLindelof (fun _ ↦ G) (tmin := 0) (tmax := T) ⟨0, le_rfl, hT⟩ x
      T.toNNReal 0 1 K := by
    refine IsPicardLindelof.of_time_independent (fun y _ ↦ by simpa using hG1 y)
      hG.lipschitzOnWith ?_
    simp [hT]
  obtain ⟨γ, hγ0, hγ⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hγ0' : γ 0 = x := hγ0
  have hγS := mem_of_hasDerivWithinAt_of_tangent hS hG hFG htan (hγ0'.symm ▸ hx) hγ
  refine ⟨γ, hγ0', hγS, fun s hs ↦ hFG (hγS s hs) ▸ hγ s hs, ?_⟩
  exact (convex_Icc 0 T).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hγ
    fun s _ ↦ by exact_mod_cast hG1 (γ s)

omit [FiniteDimensional ℝ E] in
/-- Two integral curves in `S` with the same origin, of two fields that differ by at most `ε`,
differ at time `s` by at most `gronwallBound 0 L ε s`. -/
theorem dist_integralCurve_le {S : Set E} {F F' : E → E} {L : ℝ≥0} (hF : LipschitzOnWith L F S)
    {ε : ℝ} (hε : ∀ x ∈ S, ‖F x - F' x‖ ≤ ε) {T : ℝ} {γ γ' : ℝ → E} (h0 : γ 0 = γ' 0)
    (hγS : ∀ s ∈ Icc 0 T, γ s ∈ S) (hγ'S : ∀ s ∈ Icc 0 T, γ' s ∈ S)
    (hγ : ∀ s ∈ Icc 0 T, HasDerivWithinAt γ (F (γ s)) (Icc 0 T) s)
    (hγ' : ∀ s ∈ Icc 0 T, HasDerivWithinAt γ' (F' (γ' s)) (Icc 0 T) s) :
    ∀ s ∈ Icc 0 T, dist (γ s) (γ' s) ≤ gronwallBound 0 L ε s := by
  intro s hs
  have hIci : ∀ (c : ℝ → E) (c' : ℝ → E), (∀ t ∈ Icc 0 T, HasDerivWithinAt c (c' t) (Icc 0 T) t) →
      ∀ t ∈ Ico 0 T, HasDerivWithinAt c (c' t) (Ici t) t := fun c c' hc t ht ↦
    (hc t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have key := dist_le_of_approx_trajectories_ODE_of_mem (v := fun _ ↦ F) (s := fun _ ↦ S)
    (K := L) (f := γ) (g := γ') (a := 0) (b := T) (εf := 0) (εg := ε) (δ := 0)
    (f' := fun t ↦ F (γ t)) (g' := fun t ↦ F' (γ' t)) (fun _ _ ↦ hF)
    (fun t ht ↦ (hγ t ht).continuousWithinAt) (hIci γ _ hγ) (fun _ _ ↦ (dist_self _).le)
    (fun t ht ↦ hγS t (Ico_subset_Icc_self ht))
    (fun t ht ↦ (hγ' t ht).continuousWithinAt) (hIci γ' _ hγ')
    (fun t ht ↦ by
      rw [dist_comm, dist_eq_norm]
      exact hε _ (hγ'S t (Ico_subset_Icc_self ht)))
    (fun t ht ↦ hγ'S t (Ico_subset_Icc_self ht)) (by rw [h0, dist_self]) s hs
  rwa [zero_add, sub_zero] at key

end AlgebraicDesigns
