/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.Geometry.Implicit
public import AlgebraicDesigns.Designs.Main

/-!
# Designs in Grassmannians

The Grassmannian `G(k, ℝᵐ)`, as the set of the orthogonal projections of rank `k` in the space of
matrices, is an algebraic manifold of dimension `k (m - k)`. The paper's theorem gives the
conjecture of Kane (reference [21]). See `blueprint/M10_Grassmannian.md`.
-/

open MeasureTheory Metric Set Filter Topology RealSampling
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

variable {m : ℕ}

/-- A point of `ℝ^{m²}` as a matrix. -/
def toMatrix (x : Rn (m * m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ x (finProdFinEquiv (i, j))

/-- The Grassmannian of the subspaces of dimension `k` of `ℝᵐ`: the matrices of the orthogonal
projections of rank `k`. -/
def grassmannian (k m : ℕ) : Set (Rn (m * m)) :=
  {x | (toMatrix x).transpose = toMatrix x ∧ toMatrix x * toMatrix x = toMatrix x ∧
    (toMatrix x).trace = k}

/-- The entry `(i, j)` of the generic matrix. -/
def entryPoly (i j : Fin m) : MvPolynomial (Fin (m * m)) ℝ :=
  MvPolynomial.X (finProdFinEquiv (i, j))

/-- The equations of the Grassmannian: `Aᵀ = A`, `A² = A`, `tr A = k`. -/
def grassmannianPoly (k m : ℕ) :
    (Fin m × Fin m) ⊕ (Fin m × Fin m) ⊕ Unit → MvPolynomial (Fin (m * m)) ℝ
  | .inl (i, j) => entryPoly j i - entryPoly i j
  | .inr (.inl (i, j)) => ∑ l, entryPoly i l * entryPoly l j - entryPoly i j
  | .inr (.inr _) => ∑ l, entryPoly l l - MvPolynomial.C (k : ℝ)

/-- The Grassmannian is an algebraic manifold of dimension `k (m - k)`. -/
theorem isAlgebraicManifold_grassmannian {k m : ℕ} (hk : k ≤ m) :
    IsAlgebraicManifold (k * (m - k)) (grassmannianPoly k m) (grassmannian k m) := by
  sorry

/-- The Grassmannian is the set of all the common zeros of its equations. -/
theorem grassmannian_eq_zeroSet (k m : ℕ) :
    grassmannian k m = zeroSet (grassmannianPoly k m) := by
  ext x
  constructor
  · rintro ⟨h1, h2, h3⟩ i
    rcases i with ⟨i, j⟩ | ⟨i, j⟩ | u
    · have := congrFun (congrFun h1 i) j
      simp [grassmannianPoly, entryPoly, toMatrix] at this ⊢; linarith
    · have := congrFun (congrFun h2 i) j
      simp [grassmannianPoly, entryPoly, toMatrix, Matrix.mul_apply] at this ⊢; linarith
    · simp [grassmannianPoly, entryPoly, toMatrix, Matrix.trace] at h3 ⊢; linarith
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · ext i j; have := h (.inl (i, j))
      simp [grassmannianPoly, entryPoly, toMatrix] at this ⊢; linarith
    · ext i j; have := h (.inr (.inl (i, j)))
      simp [grassmannianPoly, entryPoly, toMatrix, Matrix.mul_apply] at this ⊢; linarith
    · have := h (.inr (.inr ()))
      simp [grassmannianPoly, entryPoly, toMatrix, Matrix.trace] at this ⊢; linarith

/-- **Designs in the Grassmannian**: there are `t`-designs in `G(k, ℝᵐ)` with `N` points for all
`N ≥ C t^{k(m-k)}`, and a `t`-design has at least `c t^{k(m-k)}` points. -/
theorem exists_isDesign_grassmannian {k m : ℕ} (hk : k ≤ m) :
    (∃ C : ℝ, 0 < C ∧ ∀ t N : ℕ, 1 ≤ N → C * (t : ℝ) ^ (k * (m - k)) ≤ N →
      ∃ x : Fin N → grassmannian k m, IsDesign (k * (m - k)) (grassmannian k m) t x) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ (t N : ℕ) (x : Fin N → grassmannian k m),
      IsDesign (k * (m - k)) (grassmannian k m) t x → c * (t : ℝ) ^ (k * (m - k)) ≤ N := by
  sorry

end AlgebraicDesigns
