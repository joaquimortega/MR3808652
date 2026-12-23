/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.Designs.Basic
public import AlgebraicDesigns.Examples.Hypersurface

/-!
# Lower bounds for spherical designs

The remark after Proposition 2.1: the dimension of the space of polynomials on the sphere and the
bounds of Delsarte, Goethals and Seidel. See `blueprint/M09_Examples.md`.
-/

open MeasureTheory Metric Set Filter Topology RealSampling
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

/-- The dimension of the space of polynomials of degree at most `s` on the sphere `S^d`,
`d ≥ 1`. -/
theorem dimPoly_sphere {d : ℕ} (hd : 0 < d) (s : ℕ) : dimPoly (sphere (0 : Rn (d + 1)) 1) s =
    (d + s).choose d + (d + s - 1).choose d := by
  sorry

/-- A spherical `2s`-design has at least `binom(d+s, d) + binom(d+s-1, d)` points. -/
theorem le_card_sphere_even {d : ℕ} (hd : 0 < d) {s N : ℕ} {x : Fin N → sphere (0 : Rn (d + 1)) 1}
    (h : IsDesign d (sphere (0 : Rn (d + 1)) 1) (2 * s) x) :
    (d + s).choose d + (d + s - 1).choose d ≤ N := by
  sorry

/-- A spherical `(2s+1)`-design has at least `2 binom(d+s, d)` points. -/
theorem le_card_sphere_odd {d : ℕ} (hd : 0 < d) {s N : ℕ} {x : Fin N → sphere (0 : Rn (d + 1)) 1}
    (h : IsDesign d (sphere (0 : Rn (d + 1)) 1) (2 * s + 1) x) : 2 * (d + s).choose d ≤ N := by
  sorry

end AlgebraicDesigns
