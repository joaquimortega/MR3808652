/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Defs
public import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# The spaces `H_k(M)`

Elementary properties of the spaces `H_k(M)` of restrictions of polynomials to `M ⊆ ℝᵐ`
(Section 1 of Berman and Ortega-Cerdà, *Sampling of real multivariate polynomials and
pluripotential theory*): they are finite-dimensional spaces of continuous functions, increasing in
`k` and multiplicative in the degree. See `blueprint/M01_Hilbert.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m : ℕ} {M : Set (Rn m)}

/-- The value of the restriction of `p` at `x` is the value of `p` at the coordinates of `x`. -/
theorem polyFun_apply (p : MvPolynomial (Fin m) ℝ) (x : M) :
    polyFun M p x = MvPolynomial.eval (fun i ↦ (x : Rn m) i) p := rfl

/-- The restriction of a polynomial to `M` is continuous. -/
@[fun_prop]
theorem continuous_polyFun (p : MvPolynomial (Fin m) ℝ) : Continuous (polyFun M p) :=
  (MvPolynomial.continuous_eval p).comp (by fun_prop)

/-- The restriction of `p` as a linear combination of the monomial functions. -/
theorem polyFun_eq_sum (p : MvPolynomial (Fin m) ℝ) :
    polyFun M p = ∑ α ∈ p.support, p.coeff α • fun x : M ↦ ∏ i, (x : Rn m) i ^ α i := by
  ext x
  simp [polyFun_apply, MvPolynomial.eval_eq']

/-- Restriction to `M` is multiplicative. -/
theorem polyFun_mul (p q : MvPolynomial (Fin m) ℝ) :
    polyFun M (p * q) = polyFun M p * polyFun M q := by
  ext x; simp [polyFun_apply]

/-- Substituting polynomials of degree `≤ D` multiplies the total degree at most by `D`. -/
theorem totalDegree_aeval_le {σ τ : Type*} {q : σ → MvPolynomial τ ℝ} {D : ℕ}
    (hq : ∀ i, (q i).totalDegree ≤ D) (f : MvPolynomial σ ℝ) :
    (MvPolynomial.aeval q f).totalDegree ≤ D * f.totalDegree :=
  (MvPolynomial.totalDegree_aeval_le f fun i _ ↦ hq i).trans_eq (mul_comm _ _)

/-- The functions of `H_k(M)` are the restrictions of the polynomials of degree at most `k`. -/
theorem mem_polySpace_iff {k : ℕ} {f : M → ℝ} :
    f ∈ polySpace M k ↔ ∃ p : MvPolynomial (Fin m) ℝ, p.totalDegree ≤ k ∧ polyFun M p = f := by
  simp [polySpace, Submodule.mem_map, MvPolynomial.mem_restrictTotalDegree]

/-- `H_k(M)` is finite-dimensional. -/
instance finiteDimensional_polySpace (k : ℕ) : FiniteDimensional ℝ (polySpace M k) := by
  unfold polySpace
  infer_instance

/-- The spaces `H_k(M)` increase with `k`. -/
theorem polySpace_mono : Monotone (polySpace M) := by
  intro j k hjk f hf
  obtain ⟨p, hp, rfl⟩ := mem_polySpace_iff.1 hf
  exact mem_polySpace_iff.2 ⟨p, hp.trans hjk, rfl⟩

/-- The constants belong to every `H_k(M)`. -/
theorem const_mem_polySpace (c : ℝ) (k : ℕ) : (fun _ : M ↦ c) ∈ polySpace M k := by
  refine mem_polySpace_iff.2 ⟨MvPolynomial.C c, by simp, ?_⟩
  ext x; simp [polyFun_apply]

/-- The product of functions of `H_j(M)` and `H_k(M)` belongs to `H_{j+k}(M)`. -/
theorem mul_mem_polySpace {j k : ℕ} {f g : M → ℝ} (hf : f ∈ polySpace M j)
    (hg : g ∈ polySpace M k) : f * g ∈ polySpace M (j + k) := by
  obtain ⟨p, hp, rfl⟩ := mem_polySpace_iff.1 hf
  obtain ⟨q, hq, rfl⟩ := mem_polySpace_iff.1 hg
  exact mem_polySpace_iff.2
    ⟨p * q, (MvPolynomial.totalDegree_mul p q).trans (add_le_add hp hq), polyFun_mul p q⟩

/-- The coordinate functions belong to `H_1(M)`. -/
theorem coord_mem_polySpace (i : Fin m) : (fun x : M ↦ (x : Rn m) i) ∈ polySpace M 1 := by
  refine mem_polySpace_iff.2 ⟨MvPolynomial.X i, (MvPolynomial.totalDegree_X i).le, ?_⟩
  ext x; simp [polyFun_apply]

/-- The functions of `H_k(M)` are continuous. -/
theorem continuous_of_mem_polySpace {k : ℕ} {f : M → ℝ} (hf : f ∈ polySpace M k) :
    Continuous f := by
  obtain ⟨p, -, rfl⟩ := mem_polySpace_iff.1 hf
  exact (MvPolynomial.continuous_eval p).comp <| continuous_pi fun i ↦
    (PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal

/-- `N_k` is positive if `M` is not empty. -/
theorem dimPoly_pos (hM : M.Nonempty) (k : ℕ) : 0 < dimPoly M k := by
  obtain ⟨x, hx⟩ := hM
  have : Nontrivial (polySpace M k) := by
    refine ⟨⟨_, const_mem_polySpace 1 k⟩, 0, fun h ↦ ?_⟩
    exact one_ne_zero (congrFun (congrArg Subtype.val h) ⟨x, hx⟩)
  exact Module.finrank_pos

/-- `N_k` increases with `k`. -/
theorem dimPoly_mono : Monotone (dimPoly M) :=
  fun _ _ hjk ↦ Submodule.finrank_mono (polySpace_mono hjk)

/-- The exponents of the monomials of a polynomial of degree at most `k` have sum at most `k`. -/
theorem sum_exponents_le {σ R : Type*} [Fintype σ] [CommSemiring R] {p : MvPolynomial σ R}
    {k : ℕ} (hp : p.totalDegree ≤ k) {α : σ →₀ ℕ} (hα : α ∈ p.support) : ∑ i, α i ≤ k := by
  refine le_trans ?_ ((MvPolynomial.le_totalDegree hα).trans hp)
  rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]

end RealSampling
