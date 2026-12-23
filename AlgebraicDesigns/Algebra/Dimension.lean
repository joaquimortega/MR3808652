/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.Defs
public import RealSampling.Algebra.HilbertFunction
public import RealSampling.Geometry.Volume

/-!
# The dimension of the space of polynomials on an algebraic manifold

The smallest algebraic set that contains an algebraic manifold of dimension `d` has dimension `d`,
and `dim 𝒫_t(M)` is `δ t^d / d! + O(t^{d-1})`, where `δ` is a positive integer, the degree. (In the
paper the factor `1 / d!` is missing.) See `blueprint/M01_Dimension.md`.
-/

open MeasureTheory Metric Set Filter Topology RealSampling
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

variable {n d : ℕ} {ι : Type*} {p : ι → MvPolynomial (Fin n) ℝ} {M : Set (Rn n)}

/-- An algebraic manifold of dimension `d` is contained in an algebraic set of dimension `d`. -/
theorem IsAlgebraicManifold.hasAlgebraicDimLE (hM : IsAlgebraicManifold d p M) :
    HasAlgebraicDimLE d M := by
  sorry

/-- The polynomials in `d` local coordinates are independent on a `d`-dimensional manifold. -/
theorem choose_le_dimPoly (hs : IsSmoothSubmanifold d M) (hne : M.Nonempty) (t : ℕ) :
    (t + d).choose d ≤ dimPoly M t := by
  sorry

/-- **The dimension of `𝒫_t(M)`** (Section 2): `dim 𝒫_t(M) = δ t^d / d! + O(t^{d-1})`, where the
positive integer `δ` is the degree of `M`. -/
theorem IsAlgebraicManifold.exists_degree (hM : IsAlgebraicManifold d p M) :
    ∃ (δ : ℕ) (C : ℝ), 0 < δ ∧ ∀ t : ℕ, 1 ≤ t →
      |(dimPoly M t : ℝ) - δ / d.factorial * (t : ℝ) ^ d| ≤ C * ((t : ℝ) ^ d / t) := by
  sorry

end AlgebraicDesigns
