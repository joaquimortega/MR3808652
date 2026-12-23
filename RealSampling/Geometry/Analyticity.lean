/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Defs
public import RealSampling.Geometry.Analyticity.Algebra
public import RealSampling.Geometry.Analyticity.OneVariable
public import RealSampling.Geometry.Analyticity.Several

/-!
# Smooth functions that satisfy a polynomial relation are analytic

A smooth function `h` of `n` real variables with `P (x, h x) = 0`, `P ≠ 0`, is real analytic
(Bochnak–Coste–Roy, Proposition 8.1.8). See `blueprint/M07_Geometry.md`.

## Main results

* `analyticAt_of_relation_one`: the case of one variable.
* `analyticOnNhd_of_relation`: several variables.

## Implementation notes

* SIMPLIFICATION: no polynomial of minimal degree on a neighbourhood and no density argument. The
  relations of `h` on `U` form a radical ideal of `R[y]`, `R = ℝ[x]`; a nonzero element of minimal
  degree in it is squarefree over `ℝ(x)` (`exists_mem_bezout`).
* SIMPLIFICATION: in several variables, the direction `e` is `z - x₀` for a point `z` with
  `D z ≠ 0`; the leading form of `D` is not needed.
* SIMPLIFICATION: the moments `c_j` are shown to vanish at real `x'` only, and the Cauchy integral
  extension is compared with `h` only there (review rv3, F5).
-/

open Set Filter Topology Polynomial
open scoped ContDiff Polynomial

@[expose] public noncomputable section

namespace RealSampling

variable {n : ℕ}

/-- The relations of a function on a set form a radical ideal. -/
theorem isRadical_iInf_ker {α R S : Type*} [CommRing R] [CommRing S] [IsReduced S] (U : Set α)
    (φ : α → R →+* S) : (⨅ x ∈ U, RingHom.ker (φ x)).IsRadical :=
  Ideal.isRadical_iInf _ fun x ↦ Ideal.isRadical_iInf _ fun _ ↦ Ideal.isRadical_bot.comap (φ x)

/-- The one-dimensional case. -/
theorem analyticAt_of_relation_one {h : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {a : ℝ} (ha : a ∈ U)
    (hh : ContDiffOn ℝ ∞ h U) {P : Polynomial (Polynomial ℝ)} (hP : P ≠ 0)
    (hrel : ∀ x ∈ U, (P.map (Polynomial.evalRingHom x)).eval (h x) = 0) : AnalyticAt ℝ h a := by
  set I : Ideal ℝ[X][X] := ⨅ x ∈ U, RingHom.ker (evalEvalRingHom x (h x))
  have hPI : P ∈ I := by
    simp only [I, Submodule.mem_iInf, RingHom.mem_ker]
    intro x hx
    rw [coe_evalEvalRingHom, ← map_evalRingHom_eval]
    exact hrel x hx
  obtain ⟨Q, hQ, A, B, D, hD, hbez⟩ := exists_mem_bezout (isRadical_iInf_ker U _)
    (Submodule.ne_bot_iff I |>.2 ⟨P, hPI, hP⟩)
  refine analyticAt_of_bezout hU ha hh hD hbez fun x hx ↦ ?_
  simp only [Submodule.mem_iInf, RingHom.mem_ker] at hQ
  exact hQ x hx

/-- A linear change of coordinates of `ℝᵐ⁺¹` that sends the last basis vector to `e ≠ 0`. -/
theorem exists_continuousLinearEquiv_apply_eq {m : ℕ} {e : Rn (m + 1)} (he : e ≠ 0) :
    ∃ L : ((Fin m → ℝ) × ℝ) ≃L[ℝ] Rn (m + 1), L (0, 1) = e := by
  let L₀ : ((Fin m → ℝ) × ℝ) ≃L[ℝ] Rn (m + 1) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have h1 : ((0 : Fin m → ℝ), (1 : ℝ)) ≠ 0 := by simp [Prod.ext_iff]
  obtain ⟨A, hA⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
    (L₀.map_eq_zero_iff.not.2 h1) he
  exact ⟨L₀.trans A, hA⟩

/-- The substitution `x = x₀ + L (x', t)`, `y = y` in the polynomials `q (x) y ^ j`: it
evaluates correctly at the real points, commutes with `∂_y`, and the image of a polynomial in `x`
does not depend on `y`. -/
private lemma exists_change_of_variables {m : ℕ} (x₀ e : Rn (m + 1))
    (L : ((Fin m → ℝ) × ℝ) ≃L[ℝ] Rn (m + 1)) (hL : L (0, 1) = e) :
    ∃ Ψ : Polynomial (MvPolynomial (Fin (m + 1)) ℝ) →+* MvPolynomial (Fin m ⊕ Fin 2) ℝ,
      (∀ (p : (Fin m → ℝ) × ℝ) (y : ℝ) (P : Polynomial (MvPolynomial (Fin (m + 1)) ℝ)),
        MvPolynomial.aeval (polyPoint p.1 p.2 y) (Ψ P) =
          P.eval₂ (MvPolynomial.eval fun i ↦ (x₀ + L p) i) y) ∧
      (∀ P, Ψ (derivative P) = MvPolynomial.pderiv (Sum.inr 1) (Ψ P)) ∧
      ∀ (q : MvPolynomial (Fin (m + 1)) ℝ) (x' : Fin m → ℂ) (t y y' : ℂ),
        MvPolynomial.aeval (polyPoint x' t y) (Ψ (C q)) =
          MvPolynomial.aeval (polyPoint x' t y') (Ψ (C q)) := by
  -- the polynomials in the new coordinates
  set c : Fin m → Rn (m + 1) := fun j ↦ L (Pi.single j 1, 0) with hc
  set ρ : MvPolynomial (Fin (m + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin m ⊕ Fin 2) ℝ :=
    MvPolynomial.aeval fun i ↦ MvPolynomial.C (x₀ i) +
      MvPolynomial.C (e i) * MvPolynomial.X (Sum.inr 0) +
      ∑ j, MvPolynomial.C (c j i) * MvPolynomial.X (Sum.inl j) with hρ
  set Ψ : Polynomial (MvPolynomial (Fin (m + 1)) ℝ) →+* MvPolynomial (Fin m ⊕ Fin 2) ℝ :=
    eval₂RingHom (ρ : MvPolynomial (Fin (m + 1)) ℝ →+* MvPolynomial (Fin m ⊕ Fin 2) ℝ)
      (MvPolynomial.X (Sum.inr 1)) with hΨ
  have hΨC : ∀ q, Ψ (C q) = ρ q := fun q ↦ by simp [hΨ]
  have hΨX : Ψ X = MvPolynomial.X (Sum.inr 1) := by simp [hΨ]
  have hρ_eval : ∀ (𝕜 : Type) [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
      (x' : Fin m → 𝕜) (t y : 𝕜) (q : MvPolynomial (Fin (m + 1)) ℝ),
      MvPolynomial.aeval (polyPoint x' t y) (ρ q) =
        MvPolynomial.aeval (fun i ↦ algebraMap ℝ 𝕜 (x₀ i) + algebraMap ℝ 𝕜 (e i) * t +
          ∑ j, algebraMap ℝ 𝕜 (c j i) * x' j) q := by
    intro 𝕜 _ _ x' t y q
    rw [hρ, MvPolynomial.comp_aeval_apply]
    congr 2
    funext i
    simp [polyPoint]
  have hρ_real : ∀ (p : (Fin m → ℝ) × ℝ) (y : ℝ) (q : MvPolynomial (Fin (m + 1)) ℝ),
      MvPolynomial.aeval (polyPoint p.1 p.2 y) (ρ q) =
        MvPolynomial.eval (fun i ↦ (x₀ + L p) i) q := by
    intro p y q
    have hp : p = p.2 • ((0 : Fin m → ℝ), (1 : ℝ)) + ∑ j, p.1 j • (Pi.single j 1, (0 : ℝ)) := by
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum, ← Pi.single_smul', Finset.univ_sum_single]
      · simp [Prod.snd_sum]
    have hcoord : ∀ i, (x₀ + L p) i = x₀ i + e i * p.2 + ∑ j, c j i * p.1 j := by
      intro i
      have : L p = p.2 • e + ∑ j, p.1 j • c j := by
        conv_lhs => rw [hp]
        rw [map_add, map_smul, map_sum, hL]
        simp only [map_smul, hc]
      simp [this, mul_comm, add_assoc]
    rw [hρ_eval ℝ, funext hcoord]
    rfl
  have hΨ_real : ∀ (p : (Fin m → ℝ) × ℝ) (y : ℝ) (P : Polynomial (MvPolynomial (Fin (m + 1)) ℝ)),
      MvPolynomial.aeval (polyPoint p.1 p.2 y) (Ψ P) =
        P.eval₂ (MvPolynomial.eval fun i ↦ (x₀ + L p) i) y := by
    intro p y P
    have : (MvPolynomial.aeval (R := ℝ) (polyPoint p.1 p.2 y)).toRingHom.comp Ψ =
        eval₂RingHom (MvPolynomial.eval fun i ↦ (x₀ + L p) i) y := by
      refine Polynomial.ringHom_ext (fun q ↦ ?_) ?_
      · simp only [RingHom.comp_apply, hΨC, AlgHom.toRingHom_eq_coe, coe_eval₂RingHom, eval₂_C]
        exact hρ_real p y q
      · simp [hΨX, polyPoint]
    exact DFunLike.congr_fun this P
  have hpd : ∀ q, MvPolynomial.pderiv (Sum.inr 1) (ρ q) = 0 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp only [map_add, hp, hq, add_zero]
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.pderiv_mul, hp, zero_mul, zero_add, hρ, MvPolynomial.aeval_X]
      simp
  have hΨd : ∀ P, Ψ (derivative P) = MvPolynomial.pderiv (Sum.inr 1) (Ψ P) := by
    intro P
    induction P using Polynomial.induction_on with
    | C a => rw [derivative_C, map_zero, hΨC, hpd]
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial k a ih =>
      rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X, mul_one, map_add,
        map_mul Ψ (derivative _), ih, map_mul Ψ (C a * X ^ k), MvPolynomial.pderiv_mul, hΨX,
        MvPolynomial.pderiv_X_self, mul_one]
  refine ⟨Ψ, hΨ_real, hΨd, fun q x' t y y' ↦ ?_⟩
  rw [hΨC, hρ_eval ℂ, hρ_eval ℂ]

/-- The several-variable case at one point, for a relation with a Bezout identity. -/
theorem analyticAt_of_bezout_mv {m : ℕ} {h : Rn (m + 1) → ℝ} {U : Set (Rn (m + 1))}
    (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U)
    {Q A B : Polynomial (MvPolynomial (Fin (m + 1)) ℝ)} {D : MvPolynomial (Fin (m + 1)) ℝ}
    (hD : D ≠ 0) (hbez : A * Q + B * derivative Q = C D)
    (hrel : ∀ x ∈ U, Q.eval₂ (MvPolynomial.eval fun i ↦ x i) (h x) = 0)
    {x₀ : Rn (m + 1)} (hx₀ : x₀ ∈ U) : AnalyticAt ℝ h x₀ := by
  -- a direction `e` along which `D` does not vanish identically
  obtain ⟨e, t₀, he, ht₀⟩ : ∃ e : Rn (m + 1), ∃ t₀ : ℝ, e ≠ 0 ∧
      MvPolynomial.eval (fun i ↦ (x₀ + t₀ • e) i) D ≠ 0 := by
    obtain ⟨z, hz⟩ : ∃ z : Fin (m + 1) → ℝ, MvPolynomial.eval z D ≠ 0 := by
      by_contra h
      push Not at h
      exact hD (MvPolynomial.funext fun z ↦ by rw [h z, map_zero])
    set z' : Rn (m + 1) := WithLp.toLp 2 z
    rcases eq_or_ne z' x₀ with hzx | hzx
    · refine ⟨EuclideanSpace.single 0 1, 0, by simp, ?_⟩
      simpa [← hzx, z'] using hz
    · refine ⟨z' - x₀, 1, sub_ne_zero.2 hzx, ?_⟩
      simpa [z'] using hz
  obtain ⟨L, hL⟩ := exists_continuousLinearEquiv_apply_eq he
  -- the polynomials in the new coordinates
  set aff : (Fin m → ℝ) × ℝ → Rn (m + 1) := fun p ↦ x₀ + L p with haff
  obtain ⟨Ψ, hΨ_real, hΨd, hΨy⟩ := exists_change_of_variables x₀ e L hL
  have haffc : ContDiff ℝ ∞ aff := contDiff_const.add L.contDiff
  have hf : AnalyticAt ℝ (fun p ↦ h (aff p)) 0 := by
    refine analyticAt_zero_of_bezout (F := Ψ Q) (A := Ψ A) (B := Ψ B) (D := Ψ (C D))
      (W := aff ⁻¹' U) ?_ (fun x' t y ↦ hΨy D x' t y 0) ?_ (hU.preimage haffc.continuous)
      (by simpa [haff] using hx₀) (hh.comp haffc.contDiffOn (mapsTo_preimage _ _)) fun p hp ↦ ?_
    · rw [← hΨd, ← map_mul, ← map_mul, ← map_add, hbez]
    · refine ⟨t₀, ?_⟩
      have h0 : L (0, t₀) = t₀ • e := by
        have h01 : ((0 : Fin m → ℝ), t₀) = t₀ • ((0 : Fin m → ℝ), (1 : ℝ)) := by simp
        rw [h01, map_smul, hL]
      have h := hΨ_real (0, t₀) 0 (C D)
      rw [h0, eval₂_C] at h
      rwa [h]
    · rw [hΨ_real]
      exact hrel _ hp
  have hinv : AnalyticAt ℝ (fun x ↦ L.symm (x - x₀)) x₀ :=
    (L.symm.analyticAt _).comp (analyticAt_id.fun_sub analyticAt_const)
  have h0 : L.symm (x₀ - x₀) = 0 := by rw [sub_self, map_zero]
  refine (hf.comp_of_eq hinv h0).congr (Eventually.of_forall fun x ↦ ?_)
  simp [haff]

/-- A smooth function on an open set of `ℝⁿ` that satisfies a nontrivial polynomial relation is
real analytic. -/
theorem analyticOnNhd_of_relation {h : Rn n → ℝ} {U : Set (Rn n)} (hU : IsOpen U)
    (hh : ContDiffOn ℝ ∞ h U) {P : Polynomial (MvPolynomial (Fin n) ℝ)} (hP : P ≠ 0)
    (hrel : ∀ x ∈ U, (P.map (MvPolynomial.eval fun i ↦ x i)).eval (h x) = 0) :
    AnalyticOnNhd ℝ h U := by
  intro x₀ hx₀
  cases n with
  | zero =>
    have : h = fun _ ↦ h x₀ := funext fun x ↦ congrArg h (Subsingleton.elim _ _)
    rw [this]
    exact analyticAt_const
  | succ m =>
    set I : Ideal (Polynomial (MvPolynomial (Fin (m + 1)) ℝ)) :=
      ⨅ x ∈ U, RingHom.ker (eval₂RingHom (MvPolynomial.eval fun i ↦ x i) (h x))
    have hPI : P ∈ I := by
      simp only [I, Submodule.mem_iInf, RingHom.mem_ker, coe_eval₂RingHom, ← eval_map]
      exact hrel
    obtain ⟨Q, hQ, A, B, D, hD, hbez⟩ := exists_mem_bezout (isRadical_iInf_ker U _)
      (Submodule.ne_bot_iff I |>.2 ⟨P, hPI, hP⟩)
    simp only [Submodule.mem_iInf, RingHom.mem_ker, coe_eval₂RingHom] at hQ
    exact analyticAt_of_bezout_mv hU hh hD hbez hQ hx₀

end RealSampling
