/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Defs
public import RealSampling.Equilibrium

/-!
# Statement-level definitions

U. Etayo, J. Marzo, J. Ortega-Cerdà, *Asymptotically optimal designs on compact algebraic
manifolds*, Monatsh. Math. **186** (2018), 235–248 (MR3808652).

This file, together with `RealSampling.Defs`, has all the definitions of the main statements.

## Conventions

* `M` is a subset of `ℝⁿ`; functions and measures live on the subtype `M`. The space `polySpace M t`
  is the space `𝒫_t(M)` of the restrictions to `M` of the polynomials of total degree at most `t`.
* `vol d M` is the `d`-dimensional Hausdorff measure on `M`, and `normVol d M` is the same measure
  divided by its mass, the measure `μ_M` of the paper.
* `tangentialGradient M P x` is the orthogonal projection of `∇P(x)` on the tangent space of `M`
  at `x` (Definition 2.5).
* In the paper `M` is the set of all the common zeros of `p₁, …, p_r`. The proofs only use that the
  polynomials vanish on `M` and that their gradients span the normal space at the points of `M`,
  and `IsAlgebraicManifold` asks only this; so a connected component of a smooth compact algebraic
  set is included.
-/

open MeasureTheory Metric Set Filter Topology RealSampling
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

variable {n : ℕ}

/-- The value of a polynomial at a point of `ℝⁿ`. -/
abbrev evalAt (P : MvPolynomial (Fin n) ℝ) (x : Rn n) : ℝ := MvPolynomial.eval (fun i ↦ x i) P

/-- The set of the common zeros in `ℝⁿ` of a family of polynomials. -/
def zeroSet {ι : Type*} (p : ι → MvPolynomial (Fin n) ℝ) : Set (Rn n) :=
  {x | ∀ i, evalAt (p i) x = 0}

/-- `M` is a smooth, connected and compact algebraic manifold of dimension `d` in `ℝⁿ`: the
polynomials `p i` vanish on `M` and their gradients span the normal space of `M`, of dimension
`n - d`, at each point of `M`. -/
structure IsAlgebraicManifold {ι : Type*} (d : ℕ) (p : ι → MvPolynomial (Fin n) ℝ)
    (M : Set (Rn n)) : Prop where
  isCompact : IsCompact M
  isConnected : IsConnected M
  isSmoothSubmanifold : IsSmoothSubmanifold d M
  subset_zeroSet : M ⊆ zeroSet p
  finrank_normal : ∀ x ∈ M,
    Module.finrank ℝ (Submodule.span ℝ (range fun i ↦ gradient (evalAt (p i)) x)) + d = n

/-- The normalized Lebesgue measure `μ_M` of a `d`-dimensional manifold. -/
def normVol (d : ℕ) (M : Set (Rn n)) : Measure M := (vol d M univ)⁻¹ • vol d M

/-- The points `x₁, …, x_N` of `M` are a `t`-design. -/
def IsDesign (d : ℕ) (M : Set (Rn n)) (t : ℕ) {N : ℕ} (x : Fin N → M) : Prop :=
  ∀ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ t →
    ∫ y, polyFun M P y ∂normVol d M = (N : ℝ)⁻¹ * ∑ i, polyFun M P (x i)

/-- The space `𝒫_t⁰` of the polynomials of degree at most `t` on `M` with mean zero. (On a compact
`M` all the polynomials are integrable.) -/
def meanZeroSpace (d : ℕ) (M : Set (Rn n)) (t : ℕ) : Submodule ℝ (M → ℝ) where
  carrier := {f | f ∈ polySpace M t ∧ Integrable f (normVol d M) ∧ ∫ y, f y ∂normVol d M = 0}
  add_mem' := by
    rintro f g ⟨hf, hfi, hf0⟩ ⟨hg, hgi, hg0⟩
    refine ⟨Submodule.add_mem _ hf hg, hfi.add hgi, ?_⟩
    simp only [Pi.add_apply]
    rw [integral_add hfi hgi, hf0, hg0, add_zero]
  zero_mem' := ⟨Submodule.zero_mem _, integrable_zero _ _ _, by simp⟩
  smul_mem' := by
    rintro c f ⟨hf, hfi, hf0⟩
    refine ⟨Submodule.smul_mem _ c hf, hfi.smul c, ?_⟩
    simp only [Pi.smul_apply]
    rw [integral_smul, hf0, smul_zero]

/-- The geodesic distance of `M`: the infimum of the lengths of the curves in `M` between two
points (and `0` if there is no curve of finite length between them). -/
def geodesicDist (M : Set (Rn n)) (x y : M) : ℝ :=
  (⨅ (γ : ℝ → Rn n) (_ : ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) M ∧ γ 0 = x ∧ γ 1 = y),
    eVariationOn γ (Icc 0 1)).toReal

/-- The geodesic ball of `M` with centre `x` and radius `r`. -/
def geodesicBall {M : Set (Rn n)} (x : M) (r : ℝ) : Set M := {y | geodesicDist M x y < r}

/-- The closed sets `R₁, …, R_N` are an area regular partition of `M`. -/
structure IsAreaRegularPartition (d : ℕ) (M : Set (Rn n)) {N : ℕ} (R : Fin N → Set M) : Prop where
  isClosed : ∀ i, IsClosed (R i)
  measure_eq : ∀ i, normVol d M (R i) = (N : ℝ≥0∞)⁻¹
  iUnion_eq : ⋃ i, R i = univ
  measure_inter : ∀ i j, i ≠ j → normVol d M (R i ∩ R j) = 0

/-- The complexification `X`: the common zeros in `ℂⁿ` of a family of real polynomials. -/
def complexZeroSet {ι : Type*} (p : ι → MvPolynomial (Fin n) ℝ) : Set (Cn n) :=
  {z | ∀ i, MvPolynomial.aeval (fun j ↦ z j) (p i) = 0}

/-- The tubular domain `U(r) = {z ∈ X : d(z, M) ≤ r}`. -/
def complexTube {ι : Type*} (p : ι → MvPolynomial (Fin n) ℝ) (M : Set (Rn n)) (r : ℝ) :
    Set (Cn n) :=
  complexZeroSet p ∩ cthickening r (toCn '' M)

end AlgebraicDesigns
