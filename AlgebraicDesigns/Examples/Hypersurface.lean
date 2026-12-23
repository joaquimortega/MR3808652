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
  ext x
  simp [ellipsoid, EuclideanSpace.norm_eq]

/-- An ellipsoid is the set of the zeros of its equation. -/
theorem ellipsoid_eq_zeroSet {d : ℕ} (a : Fin (d + 1) → ℝ) :
    ellipsoid a = zeroSet fun _ : Unit ↦ ellipsoidPoly a := by
  ext x
  simp [ellipsoid, zeroSet, ellipsoidPoly, sub_eq_zero, div_eq_inv_mul]

/-- An ellipsoid of dimension `d ≥ 1` has `t`-designs of `N` points for all `N ≥ C t^d`, and
this is the right order: a `t`-design has at least `c t^d` points. For `d = 1` these are the
Chebyshev-type quadrature formulas on the ellipses mentioned in the introduction. -/
theorem exists_isDesign_ellipsoid {d : ℕ} (hd : 0 < d) {a : Fin (d + 1) → ℝ} (ha : ∀ i, 0 < a i) :
    (∃ C : ℝ, 0 < C ∧ ∀ t N : ℕ, 1 ≤ N → C * (t : ℝ) ^ d ≤ N →
      ∃ x : Fin N → ellipsoid a, IsDesign d (ellipsoid a) t x) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ (t N : ℕ) (x : Fin N → ellipsoid a),
      IsDesign d (ellipsoid a) t x → c * (t : ℝ) ^ d ≤ N := by
  sorry

/-- **The conjecture of Korevaar and Meyers** (theorem of Bondarenko, Radchenko and Viazovska,
reference [6]): there are spherical `t`-designs of `N` points for all `N ≥ C t^d`. -/
theorem exists_isDesign_sphere {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ t N : ℕ, 1 ≤ N → C * (t : ℝ) ^ d ≤ N →
      ∃ x : Fin N → sphere (0 : Rn (d + 1)) 1, IsDesign d (sphere (0 : Rn (d + 1)) 1) t x := by
  rw [sphere_eq_ellipsoid]
  exact (exists_isDesign_ellipsoid hd fun _ ↦ one_pos).1

/-- **The converse of Theorem 2.2 as stated in the paper is false**: the bounded component of the
curve `y² = x³ - x` has `t`-designs of `N` points for all `N ≥ C t`, but it is not cut out by
polynomial equations. -/
theorem exists_isDesign_oval :
    (∃ C : ℝ, 0 < C ∧ ∀ t N : ℕ, 1 ≤ N → C * (t : ℝ) ≤ N →
      ∃ x : Fin N → oval, IsDesign 1 oval t x) ∧ ¬ IsAlgebraicSet oval := by
  sorry

end AlgebraicDesigns
