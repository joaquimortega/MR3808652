/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.Algebra.Dimension
public import AlgebraicDesigns.Geometry.Volume
public import RealSampling.Hilbert.Kernel

/-!
# Designs: reproducing kernels and the lower bound

The reproducing kernel of `𝒫_t⁰`, the characterization (1) of the designs, the lower bound of
Proposition 2.1 and the remark on tight designs. See `blueprint/M08_Designs.md`.
-/

open MeasureTheory Metric Set Filter Topology RealSampling
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

variable {n d : ℕ} {ι : Type*} {p : ι → MvPolynomial (Fin n) ℝ} {M : Set (Rn n)}

/-- `𝒫_t⁰` with the inner product of `L²(μ_M)` has a unique reproducing kernel. -/
theorem existsUnique_isKernel_meanZeroSpace (hM : IsCompact M) (hne : M.Nonempty)
    (hs : IsSmoothSubmanifold d M) (t : ℕ) :
    ∃! K : M → M → ℝ, IsKernel (meanZeroSpace d M t) (normVol d M) K := by
  sorry

/-- **(1)**: the points `x₁, …, x_N` are a `t`-design if and only if `∑ᵢ K_{xᵢ} = 0`. -/
theorem isDesign_iff_sum_kernel_eq_zero (hM : IsCompact M) (hne : M.Nonempty)
    (hs : IsSmoothSubmanifold d M) {t N : ℕ} (hN : 1 ≤ N) {K : M → M → ℝ}
    (hK : IsKernel (meanZeroSpace d M t) (normVol d M) K) (x : Fin N → M) :
    IsDesign d M t x ↔ ∑ i, K (x i) = 0 := by
  sorry

/-- The bound in the proof of Proposition 2.1: a `t`-design has at least `dim 𝒫_s(M)` points if
`2 s ≤ t`. -/
theorem IsDesign.dimPoly_le (hM : IsCompact M) (hs : IsSmoothSubmanifold d M) {s t N : ℕ}
    (hst : 2 * s ≤ t) {x : Fin N → M} (h : IsDesign d M t x) : dimPoly M s ≤ N := by
  sorry

/-- **Proposition 2.1.** The number of points of a `t`-design is at least `c t^d`. -/
theorem proposition2_1 (hM : IsCompact M) (hne : M.Nonempty) (hs : IsSmoothSubmanifold d M) :
    ∃ c : ℝ, 0 < c ∧ ∀ (t N : ℕ) (x : Fin N → M), IsDesign d M t x → c * (t : ℝ) ^ d ≤ N := by
  sorry

/-- **Remark on tight designs**: if a `2s`-design has `N = dim 𝒫_s(M)` points, the kernels
of `𝒫_s(M)` at the points of the design are an orthogonal basis of `𝒫_s(M)`, and
`K_s(x_j, x_j) = N`. -/
theorem IsDesign.tight (hM : IsCompact M) (hs : IsSmoothSubmanifold d M) {s N : ℕ}
    {x : Fin N → M} (h : IsDesign d M (2 * s) x) (hN : N = dimPoly M s) {K : M → M → ℝ}
    (hK : IsKernel (polySpace M s) (normVol d M) K) :
    (∀ i j, ∫ y, K (x i) y * K (x j) y ∂normVol d M = if i = j then (N : ℝ) else 0) ∧
      (∀ j, K (x j) (x j) = N) ∧ LinearIndependent ℝ (fun j ↦ K (x j)) ∧
        Submodule.span ℝ (range fun j ↦ K (x j)) = polySpace M s := by
  sorry

/-- **The converse of Theorem 2.2** (remark after the theorem), corrected: if a compact submanifold
has `t`-designs with `O(t^d)` points for all `t`, it is contained in an algebraic set of the same
dimension. -/
theorem hasAlgebraicDimLE_of_isDesign (hM : IsCompact M) (hs : IsSmoothSubmanifold d M) {C : ℝ}
    (h : ∀ t : ℕ, 1 ≤ t → ∃ (N : ℕ) (x : Fin N → M), (N : ℝ) ≤ C * (t : ℝ) ^ d ∧ IsDesign d M t x) :
    HasAlgebraicDimLE d M := by
  sorry

end AlgebraicDesigns
