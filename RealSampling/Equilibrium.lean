/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Defs

/-!
# The complexification of a set of `ℝᵐ`

The inclusion of `ℝᵐ` in `ℂᵐ` and the complexification of a set. Copied from the first part of
`RealSampling/Equilibrium.lean` of the formalization of R. J. Berman, J. Ortega-Cerdà (MR3805019);
the part on the equilibrium measure is not needed here.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexOrder

@[expose] public noncomputable section

namespace RealSampling

variable {m n : ℕ}

/-- The inclusion of `ℝᵐ` in `ℂᵐ`. -/
def toCn (x : Rn m) : Cn m := WithLp.toLp 2 fun i ↦ (x i : ℂ)

/-- The complexification `X` of `M`: the common zeros in `ℂᵐ` of the polynomials that vanish on
`M`. -/
def complexification (M : Set (Rn m)) : Set (Cn m) :=
  {z | ∀ p ∈ idealOf M, MvPolynomial.aeval (fun i ↦ z i) p = 0}

end RealSampling
