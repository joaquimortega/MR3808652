/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.Geometry.Implicit
public import AlgebraicDesigns.Designs.Main
public import RealSampling.Examples.Oval

/-!
# Hypersurfaces: ellipsoids, spheres and an oval

The ellipsoids (the introduction of the paper mentions the ellipses), the spheres, and the bounded
component of the curve `y² = x³ - x`, which has `t`-designs with `O(t)` points but is not the set
of zeros of polynomials. See `blueprint/M09_Examples.md`.
-/

open MeasureTheory Metric Set Filter Topology RealSampling
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

/-- The ellipsoid with semiaxes `a i` in `ℝ^{d+1}`. -/
def ellipsoid {d : ℕ} (a : Fin (d + 1) → ℝ) : Set (Rn (d + 1)) := {x | ∑ i, (x i / a i) ^ 2 = 1}

/-- The equation of the ellipsoid. -/
def ellipsoidPoly {d : ℕ} (a : Fin (d + 1) → ℝ) : MvPolynomial (Fin (d + 1)) ℝ :=
  ∑ i, (MvPolynomial.C (a i)⁻¹ * MvPolynomial.X i) ^ 2 - 1

/-- An ellipsoid of dimension `d ≥ 1` is an algebraic manifold. -/
theorem isAlgebraicManifold_ellipsoid {d : ℕ} (hd : 0 < d) {a : Fin (d + 1) → ℝ}
    (ha : ∀ i, 0 < a i) :
    IsAlgebraicManifold d (fun _ : Unit ↦ ellipsoidPoly a) (ellipsoid a) := by
  sorry

/-- The unit sphere is an ellipsoid. -/
theorem sphere_eq_ellipsoid (d : ℕ) :
    sphere (0 : Rn (d + 1)) 1 = ellipsoid fun _ : Fin (d + 1) ↦ (1 : ℝ) := by
  sorry

/-- An ellipsoid of dimension `d ≥ 1` has `t`-designs of `N` points for all `N ≥ C t^d`. For `d = 1`
these are the Chebyshev-type quadrature formulas on the ellipses mentioned in the introduction. -/
theorem exists_isDesign_ellipsoid {d : ℕ} (hd : 0 < d) {a : Fin (d + 1) → ℝ} (ha : ∀ i, 0 < a i) :
    ∃ C : ℝ, 0 < C ∧ ∀ t N : ℕ, 1 ≤ N → C * (t : ℝ) ^ d ≤ N →
      ∃ x : Fin N → ellipsoid a, IsDesign d (ellipsoid a) t x := by
  sorry

/-- **The converse of Theorem 2.2 as stated in the paper is false**: the bounded component of the
curve `y² = x³ - x` has `t`-designs of `N` points for all `N ≥ C t`, but it is not cut out by
polynomial equations. -/
theorem exists_isDesign_oval :
    (∃ C : ℝ, 0 < C ∧ ∀ t N : ℕ, 1 ≤ N → C * (t : ℝ) ≤ N →
      ∃ x : Fin N → oval, IsDesign 1 oval t x) ∧ ¬ IsAlgebraicSet oval := by
  sorry

end AlgebraicDesigns
