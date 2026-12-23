/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.Defs
public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# A consequence of Brouwer's theorem

Theorem 2.7 of the paper (reference [10], Theorem 1.2.9), for an arbitrary bounded open set. See
`blueprint/M07_Flow.md`.
-/

open MeasureTheory Metric Set Filter Topology RealSampling
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

variable {n : ℕ}

/-- **Theorem 2.7.** If `⟨x, f(x)⟩ > 0` on the boundary of a bounded open set `Ω` that contains `0`,
the continuous map `f` has a zero in `Ω`. -/
theorem theorem2_7 {f : Rn n → Rn n} (hf : Continuous f) {Ω : Set (Rn n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (h0 : 0 ∈ Ω)
    (h : ∀ x ∈ frontier Ω, 0 < inner ℝ x (f x)) : ∃ x ∈ Ω, f x = 0 := by
  sorry

end AlgebraicDesigns
