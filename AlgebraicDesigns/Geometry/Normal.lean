/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.Defs
public import RealSampling.Geometry.Volume

/-!
# The tangential gradient of a polynomial

The normal space at a point of an algebraic manifold is spanned by the gradients of the polynomials
that define it. The determinants of Gram and Schmidt give an orthogonal family of vectors of
polynomials, and with them the tangential gradient of a polynomial is, up to a positive polynomial
factor, a vector of polynomials. See `blueprint/M02_Normal.md`.
-/

open MeasureTheory Metric Set Filter Topology RealSampling
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

variable {n d : ℕ} {ι : Type*} {p : ι → MvPolynomial (Fin n) ℝ} {M : Set (Rn n)}

/-- The tangent space is the orthogonal complement of the gradients of the polynomials `p i`. -/
theorem IsAlgebraicManifold.tangentSpaceAt_eq (hM : IsAlgebraicManifold d p M) {x : Rn n}
    (hx : x ∈ M) :
    tangentSpaceAt M x = (Submodule.span ℝ (range fun i ↦ gradient (evalAt (p i)) x))ᗮ := by
  sorry

/-- The gradient of a polynomial, as a vector of polynomials. -/
def gradPoly (P : MvPolynomial (Fin n) ℝ) (j : Fin n) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.pderiv j P

/-- The inner product of two vectors of polynomials. -/
def dotPoly (U V : Fin n → MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ := ∑ j, U j * V j

/-- The vector `u_i` of the paper for the polynomials `q₀, …, q_{e-1}`: the determinant of Gram and
Schmidt, whose last row has the gradients of `q₀, …, q_i` and whose other rows have their inner
products. Its coordinates are polynomials. -/
def gramSchmidtDet {e : ℕ} (q : Fin e → MvPolynomial (Fin n) ℝ) (i : Fin e) (j : Fin n) :
    MvPolynomial (Fin n) ℝ :=
  Matrix.det (Matrix.of fun (a b : Fin (i + 1)) ↦
    if (a : ℕ) = i then gradPoly (q (Fin.castLE i.isLt b)) j
    else dotPoly (gradPoly (q (Fin.castLE i.isLt b))) (gradPoly (q (Fin.castLE i.isLt a))))

/-- The vector of polynomials (8): `(∏ᵢ |uᵢ|²) ∇P - ∑ᵢ ⟨∇P, uᵢ⟩ uᵢ ∏_{j ≠ i} |u_j|²`. -/
def tangentialPoly {e : ℕ} (q : Fin e → MvPolynomial (Fin n) ℝ) (P : MvPolynomial (Fin n) ℝ)
    (j : Fin n) : MvPolynomial (Fin n) ℝ :=
  (∏ i, dotPoly (gramSchmidtDet q i) (gramSchmidtDet q i)) * gradPoly P j -
    ∑ i, dotPoly (gradPoly P) (gramSchmidtDet q i) * gramSchmidtDet q i j *
      ∏ l ∈ Finset.univ.erase i, dotPoly (gramSchmidtDet q l) (gramSchmidtDet q l)

/-- Formula (7), multiplied by `∏ᵢ |uᵢ|²`: for each choice of `e = n - d` of the polynomials that
define `M`, the vector (8) is `(∏ᵢ |uᵢ|²) ∇_M P` at the points of `M`. This holds also where
the gradients of the chosen polynomials are dependent: both sides are zero. -/
theorem IsAlgebraicManifold.evalAt_tangentialPoly (hM : IsAlgebraicManifold d p M) {e : ℕ}
    (he : e + d = n) (σ : Fin e → ι) (P : MvPolynomial (Fin n) ℝ) (x : M) (j : Fin n) :
    evalAt (tangentialPoly (p ∘ σ) P j) x =
      evalAt (∏ i, dotPoly (gramSchmidtDet (p ∘ σ) i) (gramSchmidtDet (p ∘ σ) i)) x *
        tangentialGradient M P x j := by
  sorry

/-- The tangential gradients of all the polynomials are, up to the same positive polynomial factor
`W`, vectors of polynomials that depend linearly on `P` and have degree at most `deg P + k`. -/
theorem IsAlgebraicManifold.exists_polynomial_gradient [Finite ι]
    (hM : IsAlgebraicManifold d p M) :
    ∃ (k : ℕ) (W : MvPolynomial (Fin n) ℝ)
      (V : MvPolynomial (Fin n) ℝ →ₗ[ℝ] Fin n → MvPolynomial (Fin n) ℝ),
      (∀ x ∈ M, 0 < evalAt W x) ∧ (∀ P j, (V P j).totalDegree ≤ P.totalDegree + k) ∧
        ∀ P (x : M) j, evalAt (V P j) x = evalAt W x * tangentialGradient M P x j := by
  sorry

end AlgebraicDesigns
