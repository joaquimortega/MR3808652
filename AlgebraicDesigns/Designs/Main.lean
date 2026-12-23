/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.Designs.Basic
public import AlgebraicDesigns.Flow.Moving
public import AlgebraicDesigns.Flow.Brouwer

/-!
# The main theorem

Theorem 2.2 of the paper: existence of `t`-designs with `N` points for all `N ≥ C t^d`. See
`blueprint/M08_Designs.md`.
-/

open MeasureTheory Metric Set Filter Topology RealSampling
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

variable {n d : ℕ} {ι : Type*} {p : ι → MvPolynomial (Fin n) ℝ} {M : Set (Rn n)}

/-- **Theorem 2.2.** Let `M` be a smooth, connected and compact algebraic manifold of dimension `d`.
There is a constant `C`, that depends only on `M`, such that for each `N ≥ C t^d` there are
`t`-designs in `M` with `N` points. (The condition `N ≥ 1` matters only for `t = 0`.) -/
theorem theorem2_2 [Finite ι] (hM : IsAlgebraicManifold d p M) :
    ∃ C : ℝ, 0 < C ∧ ∀ t N : ℕ, 1 ≤ N → C * (t : ℝ) ^ d ≤ N →
      ∃ x : Fin N → M, IsDesign d M t x := by
  sorry

/-- **Theorem 2.2** in terms of the dimension of `𝒫_t(M)`: there are `t`-designs with `N` points
for all `N ≥ C dim 𝒫_t(M)`. -/
theorem exists_isDesign_of_dimPoly_le [Finite ι] (hM : IsAlgebraicManifold d p M) :
    ∃ C : ℝ, 0 < C ∧ ∀ t N : ℕ, C * dimPoly M t ≤ N → ∃ x : Fin N → M, IsDesign d M t x := by
  sorry

/-- **Theorem 2.2** with the hypotheses as in the paper: `M` is the set of all the common zeros of
`p₁, …, p_r`. -/
theorem theorem2_2_zeroSet {r : ℕ} (p : Fin r → MvPolynomial (Fin n) ℝ)
    (hcompact : IsCompact (zeroSet p)) (hconn : IsConnected (zeroSet p))
    (hsmooth : IsSmoothSubmanifold d (zeroSet p))
    (hnormal : ∀ x ∈ zeroSet p,
      Module.finrank ℝ (Submodule.span ℝ (range fun i ↦ gradient (evalAt (p i)) x)) + d = n) :
    ∃ C : ℝ, 0 < C ∧ ∀ t N : ℕ, 1 ≤ N → C * (t : ℝ) ^ d ≤ N →
      ∃ x : Fin N → zeroSet p, IsDesign d (zeroSet p) t x :=
  theorem2_2 ⟨hcompact, hconn, hsmooth, subset_rfl, hnormal⟩

end AlgebraicDesigns
