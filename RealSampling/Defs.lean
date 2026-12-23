/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Statement-level definitions

R. J. Berman, J. Ortega-Cerdà, *Sampling of real multivariate polynomials and pluripotential
theory*, Amer. J. Math. **140** (2018), 789–820 (MR3805019).

This file imports only `Mathlib` and contains the definitions of the statements that do not need
pluripotential theory; those are in `RealSampling.Equilibrium`.

## Conventions

* `M` is a subset of `ℝᵐ` with the distance of `ℝᵐ`; functions and measures live on the subtype `M`.
* `polySpace M k` is the space `H_k(M)` of the restrictions to `M` of the real polynomials of total
  degree at most `k`, and `dimPoly M k` is its dimension `N_k`.
* The reproducing kernel is not chosen: `IsKernel V ν K` says that `K` is the reproducing kernel of
  `V` in `L²(ν)`. It exists and is unique (`exists_isKernel`, `IsKernel.unique`).
* The volume of an `n`-dimensional submanifold is its `n`-dimensional Hausdorff measure `vol n M`.
* "`M` is algebraic" (Theorem 3) means that `M` is contained in an algebraic set of the same
  dimension, `HasAlgebraicDimLE n M`. With the zero set of polynomials instead, Theorem 3 is false.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

/-- The space `ℝᵐ` with its Euclidean norm. -/
abbrev Rn (m : ℕ) : Type := EuclideanSpace ℝ (Fin m)

/-- The space `ℂᵐ` with its Euclidean norm. -/
abbrev Cn (m : ℕ) : Type := EuclideanSpace ℂ (Fin m)

variable {m : ℕ}

/-! ## Polynomials on a set -/

/-- The restriction to `M` of a polynomial, as a linear map. -/
def polyFun (M : Set (Rn m)) : MvPolynomial (Fin m) ℝ →ₗ[ℝ] (M → ℝ) where
  toFun p x := MvPolynomial.eval (fun i ↦ (x : Rn m) i) p
  map_add' p q := by ext x; simp
  map_smul' c p := by ext x; simp

/-- The space `H_k(M)` of the restrictions to `M` of the polynomials of total degree `≤ k`. -/
def polySpace (M : Set (Rn m)) (k : ℕ) : Submodule ℝ (M → ℝ) :=
  (MvPolynomial.restrictTotalDegree (Fin m) ℝ k).map (polyFun M)

/-- The dimension `N_k` of `H_k(M)`. -/
def dimPoly (M : Set (Rn m)) (k : ℕ) : ℕ := Module.finrank ℝ (polySpace M k)

/-- The ideal of the polynomials that vanish on `M`. -/
def idealOf (M : Set (Rn m)) : Ideal (MvPolynomial (Fin m) ℝ) where
  carrier := {p | ∀ x ∈ M, MvPolynomial.eval (fun i ↦ x i) p = 0}
  add_mem' hp hq x hx := by simp [hp x hx, hq x hx]
  zero_mem' x _ := by simp
  smul_mem' c p hp x hx := by simp [hp x hx]

/-- `M` is an affine real algebraic variety: the set of common zeros of finitely many polynomials.
-/
def IsAlgebraicSet (M : Set (Rn m)) : Prop :=
  ∃ S : Finset (MvPolynomial (Fin m) ℝ),
    M = {x | ∀ p ∈ S, MvPolynomial.eval (fun i ↦ x i) p = 0}

/-- The smallest algebraic set that contains `M` has dimension at most `n`: the Krull dimension of
the ring of the polynomial functions on `M` is at most `n`. -/
def HasAlgebraicDimLE (n : ℕ) (M : Set (Rn m)) : Prop :=
  ringKrullDim (MvPolynomial (Fin m) ℝ ⧸ idealOf M) ≤ n

/-! ## Submanifolds of `ℝᵐ` -/

/-- `M` is a smooth `n`-dimensional submanifold of `ℝᵐ` (without boundary): near each of its points
it has a regular parametrization by an open set of `ℝⁿ`, with continuous inverse. -/
def IsSmoothSubmanifold (n : ℕ) (M : Set (Rn m)) : Prop :=
  ∀ x ∈ M, ∃ (U : Set (Rn m)) (V : Set (Rn n)) (g : Rn n → Rn m) (h : Rn m → Rn n),
    IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ ContDiffOn ℝ ∞ g V ∧ (∀ u ∈ V, Function.Injective (fderiv ℝ g
    u)) ∧ g '' V = M ∩ U ∧ ContinuousOn h (M ∩ U) ∧ ∀ u ∈ V, h (g u) = u

/-- `M` is an `n`-dimensional affine real algebraic variety without singular points: an algebraic
set of dimension `n` which is a smooth `n`-dimensional submanifold, and such that at each point the
differentials of the polynomials that vanish on `M` have rank `m - n`. -/
structure IsNonsingularVariety (n : ℕ) (M : Set (Rn m)) : Prop where
  isAlgebraicSet : IsAlgebraicSet M
  hasAlgebraicDimLE : HasAlgebraicDimLE n M
  isSmoothSubmanifold : IsSmoothSubmanifold n M
  rank_eq : ∀ x ∈ M, Module.finrank ℝ (Submodule.span ℝ {v : Rn m | ∃ p ∈ idealOf M,
    v = gradient (fun y : Rn m ↦ MvPolynomial.eval (fun i ↦ y i) p) x}) + n = m

/-- The volume `dV_M` of an `n`-dimensional submanifold: the Hausdorff measure of dimension `n`,
which is the Riemannian volume up to a constant factor that depends only on `n`. -/
def vol (n : ℕ) (M : Set (Rn m)) : Measure M := Measure.hausdorffMeasure n

/-- The tangent space of `M` at `x`, spanned by the tangent cone. -/
def tangentSpaceAt (M : Set (Rn m)) (x : Rn m) : Submodule ℝ (Rn m) :=
  Submodule.span ℝ (tangentConeAt ℝ M x)

/-- The tangential gradient `∇ₜ p` along `M`: the orthogonal projection of the gradient of `p` on
the tangent space. -/
def tangentialGradient (M : Set (Rn m)) (p : MvPolynomial (Fin m) ℝ) (x : M) : Rn m :=
  (tangentSpaceAt M x).starProjection
    (gradient (fun y : Rn m ↦ MvPolynomial.eval (fun i ↦ y i) p) x)

/-- The Bernstein inequality `‖∇ₜ p‖_q ≤ C deg(p) ‖p‖_q` on `M`. -/
def BernsteinInequality (n : ℕ) (M : Set (Rn m)) (q : ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, ∀ p : MvPolynomial (Fin m) ℝ,
    eLpNorm (tangentialGradient M p) q (vol n M) ≤
      C * p.totalDegree * eLpNorm (polyFun M p) q (vol n M)

/-- `μ` is a volume form on `M`: it has a continuous positive density with respect to `dV_M`. -/
def IsVolumeForm (n : ℕ) (M : Set (Rn m)) (μ : Measure M) : Prop :=
  ∃ w : M → ℝ, Continuous w ∧ (∀ x, 0 < w x) ∧
    μ = (vol n M).withDensity fun x ↦ ENNReal.ofReal (w x)

/-! ## Weighted measures and reproducing kernels -/

/-- The measure `e^{-kφ} μ`. -/
def weightedMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X) (φ : X → ℝ) (k : ℕ) :
    Measure X :=
  μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-(k * φ x)))

/-- `(μ, φ)` is a weighted measure on `M` (Section 1.2): `μ` is finite, with compact support and
non-degenerate, and the weight `φ` is continuous. -/
structure IsWeightedMeasure (M : Set (Rn m)) (μ : Measure M) (φ : M → ℝ) : Prop where
  isFiniteMeasure : IsFiniteMeasure μ
  exists_isCompact : ∃ K : Set M, IsCompact K ∧ μ Kᶜ = 0
  continuous : Continuous φ
  nondegenerate : ∀ p : MvPolynomial (Fin m) ℝ, polyFun M p =ᵐ[μ] 0 → polyFun M p = 0

/-- `K` is the reproducing kernel of the space of functions `V` in `L²(ν)`. -/
structure IsKernel {X : Type*} [MeasurableSpace X] (V : Submodule ℝ (X → ℝ)) (ν : Measure X)
    (K : X → X → ℝ) : Prop where
  mem : ∀ x, K x ∈ V
  reproducing : ∀ f ∈ V, ∀ x, ∫ y, K x y * f y ∂ν = f x

/-- `K k` is the reproducing kernel of `H_k(M)` with the norm of `L²(e^{-kφ} μ)`, for all `k`. -/
def IsPolyKernel (M : Set (Rn m)) (μ : Measure M) (φ : M → ℝ) (K : ℕ → M → M → ℝ) : Prop :=
  ∀ k, IsKernel (polySpace M k) (weightedMeasure μ φ k) (K k)

/-- The Bernstein–Markov property (2.1): `B_k(x) = K_k(x, x) e^{-kφ(x)}` has subexponential growth,
uniformly on the support of `μ`. -/
def BernsteinMarkov {M : Set (Rn m)} (μ : Measure M) (φ : M → ℝ) (K : ℕ → M → M → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ k : ℕ, ∀ x ∈ μ.support,
    K k x x * Real.exp (-(k * φ x)) ≤ C * Real.exp (ε * k)

/-- Moderate growth (2.2) of the reproducing kernels, with a constant. -/
def ModerateGrowth {M : Set (Rn m)} (μ : Measure M) (K : ℕ → M → M → ℝ) : Prop :=
  ∃ C : ℝ, ∀ k : ℕ, ∀ x ∈ μ.support, K (k + 1) x x ≤ C * K k x x

/-! ## Sampling and interpolation -/

/-- `Λ` is sampling: the inequalities (1.1), with a constant that does not depend on `k`. -/
def IsSampling (M : Set (Rn m)) (μ : Measure M) (φ : M → ℝ) (K : ℕ → M → M → ℝ)
    (Λ : ℕ → Finset M) : Prop :=
  ∃ C > (0 : ℝ), ∀ k : ℕ, 1 ≤ k → ∀ f ∈ polySpace M k,
    C⁻¹ * ∫ x, f x ^ 2 ∂weightedMeasure μ φ k ≤ ∑ a ∈ Λ k, f a ^ 2 / K k a a ∧
      ∑ a ∈ Λ k, f a ^ 2 / K k a a ≤ C * ∫ x, f x ^ 2 ∂weightedMeasure μ φ k

/-- `Λ` is interpolating (Definition 1): the normalized reproducing kernels are a Riesz sequence,
with a constant that does not depend on `k`. -/
def IsInterpolating (M : Set (Rn m)) (μ : Measure M) (φ : M → ℝ) (K : ℕ → M → M → ℝ)
    (Λ : ℕ → Finset M) : Prop :=
  ∃ C > (0 : ℝ), ∀ k : ℕ, 1 ≤ k → ∀ c : M → ℝ,
    C⁻¹ * ∑ a ∈ Λ k, c a ^ 2 ≤
        ∫ x, (∑ a ∈ Λ k, c a * (K k a x / √(K k a a))) ^ 2 ∂weightedMeasure μ φ k ∧
      ∫ x, (∑ a ∈ Λ k, c a * (K k a x / √(K k a a))) ^ 2 ∂weightedMeasure μ φ k ≤
        C * ∑ a ∈ Λ k, c a ^ 2

/-- `Λ` is uniformly separated: distinct points of `Λ k` are at distance at least `ε / k`. -/
def UniformlySeparated {X : Type*} [MetricSpace X] (Λ : ℕ → Finset X) : Prop :=
  ∃ ε > (0 : ℝ), ∀ k : ℕ, 1 ≤ k → ∀ a ∈ Λ k, ∀ b ∈ Λ k, a ≠ b → ε / k ≤ dist a b

/-- `Λ` is an `ε`-net with constant `C` (Definition 4): it is uniformly separated and every point of
`M` is in at least one and at most `C` of the balls `B(a, ε / k)`, `a ∈ Λ k`. -/
def IsNet {X : Type*} [MetricSpace X] (ε : ℝ) (C : ℕ) (Λ : ℕ → Finset X) : Prop :=
  UniformlySeparated Λ ∧ ∀ k : ℕ, 1 ≤ k → ∀ x : X, (∃ a ∈ Λ k, dist x a < ε / k) ∧
    {a | a ∈ Λ k ∧ dist x a < ε / k}.ncard ≤ C

/-- The Marcinkiewicz–Zygmund inequalities of Theorem 3 in `L^q`, `q < ∞`. -/
def IsMZ (n : ℕ) (M : Set (Rn m)) (q : ℝ) (Λ : ℕ → Finset M) : Prop :=
  ∃ C > (0 : ℝ), ∀ k : ℕ, 1 ≤ k → ∀ f ∈ polySpace M k,
    ∫ x, |f x| ^ q ∂vol n M ≤ C * ((k : ℝ) ^ n)⁻¹ * ∑ a ∈ Λ k, |f a| ^ q ∧
      ((k : ℝ) ^ n)⁻¹ * ∑ a ∈ Λ k, |f a| ^ q ≤ C * ∫ x, |f x| ^ q ∂vol n M

/-- A sequence of Carleson measures (Definition 5). -/
def IsCarlesonSeq (n : ℕ) (M : Set (Rn m)) (ν : ℕ → Measure M) : Prop :=
  ∃ C : ℝ≥0, ∀ k : ℕ, 1 ≤ k → ∀ f ∈ polySpace M k,
    ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂ν k ≤ C * ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂vol n M

/-- The measure `N⁻¹ ∑_{a ∈ S} δ_a`. -/
def countingMeasure {X : Type*} [MeasurableSpace X] (N : ℕ) (S : Finset X) : Measure X :=
  (N : ℝ≥0∞)⁻¹ • ∑ a ∈ S, Measure.dirac a

/-- `lim inf σ_k ≥ σ` in the weak topology, as in (1.2). -/
def LiminfGE {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (σ : ℕ → Measure X)
    (σ₀ : Measure X) : Prop :=
  ∀ f : X → ℝ≥0, Continuous f → ∫⁻ x, f x ∂σ₀ ≤ liminf (fun k ↦ ∫⁻ x, f x ∂σ k) atTop

/-- `lim sup σ_k ≤ σ` in the weak topology, as in (1.6); the test functions are bounded. -/
def LimsupLE {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (σ : ℕ → Measure X)
    (σ₀ : Measure X) : Prop :=
  ∀ f : X → ℝ≥0, Continuous f → (∃ B, ∀ x, f x ≤ B) →
    limsup (fun k ↦ ∫⁻ x, f x ∂σ k) atTop ≤ ∫⁻ x, f x ∂σ₀

/-! ## Convex domains -/

/-- `Ω` is a smoothly bounded convex domain of `ℝⁿ`. -/
structure IsSmoothConvexDomain {n : ℕ} (Ω : Set (Rn n)) : Prop where
  convex : Convex ℝ Ω
  isBounded : Bornology.IsBounded Ω
  nonempty : Ω.Nonempty
  exists_defining : ∃ ρ : Rn n → ℝ, ContDiff ℝ ∞ ρ ∧ Ω = {x | ρ x < 0} ∧
    ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0

/-- Lebesgue measure on `Ω`, as a measure on the variety `M = ℝⁿ`. -/
def domainMeasure {n : ℕ} (Ω : Set (Rn n)) : Measure (univ : Set (Rn n)) :=
  (volume.restrict Ω).comap Subtype.val

end RealSampling
