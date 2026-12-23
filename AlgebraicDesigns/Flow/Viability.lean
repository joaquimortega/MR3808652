/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Integral curves in a closed set

A bounded Lipschitz vector field on a closed set of a Euclidean space, tangent to the set, has
integral curves in the set for all times, and they depend continuously on the field. See
`blueprint/M07_Flow.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Existence of integral curves in a closed set `S`, for a Lipschitz field `F` on `S` with values
in the unit ball and tangent to `S`: `d(x + h F(x), S) = o(h)`. -/
theorem exists_integralCurve_of_tangent {S : Set E} (hS : IsClosed S) {F : E → E} {L : ℝ≥0}
    (hF : LipschitzOnWith L F S) (hF1 : ∀ x ∈ S, ‖F x‖ ≤ 1)
    (htan : ∀ x ∈ S, Tendsto (fun h : ℝ ↦ infDist (x + h • F x) S / h) (𝓝[>] 0) (𝓝 0))
    {T : ℝ} (hT : 0 ≤ T) {x : E} (hx : x ∈ S) :
    ∃ γ : ℝ → E, γ 0 = x ∧ (∀ s ∈ Icc 0 T, γ s ∈ S) ∧
      (∀ s ∈ Icc 0 T, HasDerivWithinAt γ (F (γ s)) (Icc 0 T) s) ∧
        LipschitzOnWith 1 γ (Icc 0 T) := by
  sorry

/-- Two integral curves in `S` with the same origin, of two fields that differ by at most `ε`,
differ at time `s` by at most `gronwallBound 0 L ε s`. -/
theorem dist_integralCurve_le {S : Set E} {F F' : E → E} {L : ℝ≥0} (hF : LipschitzOnWith L F S)
    {ε : ℝ} (hε : ∀ x ∈ S, ‖F x - F' x‖ ≤ ε) {T : ℝ} {γ γ' : ℝ → E} (h0 : γ 0 = γ' 0)
    (hγS : ∀ s ∈ Icc 0 T, γ s ∈ S) (hγ'S : ∀ s ∈ Icc 0 T, γ' s ∈ S)
    (hγ : ∀ s ∈ Icc 0 T, HasDerivWithinAt γ (F (γ s)) (Icc 0 T) s)
    (hγ' : ∀ s ∈ Icc 0 T, HasDerivWithinAt γ' (F' (γ' s)) (Icc 0 T) s) :
    ∀ s ∈ Icc 0 T, dist (γ s) (γ' s) ≤ gronwallBound 0 L ε s := by
  sorry

end AlgebraicDesigns
