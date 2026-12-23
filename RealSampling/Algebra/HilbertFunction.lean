/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Algebra.PolySpace
public import TauCeti.Algebra.Module.GradedModule.HilbertSerre
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# The Hilbert function of a real algebraic variety

The dimension `N_k` of `H_k(M)` is a polynomial in `k` for large `k` (Hilbert–Serre, applied to
the Rees algebra of the filtration by the spaces `H_k(M)`), and the smallest algebraic set that
contains `M` has dimension at most `n` if and only if `N_k = O(kⁿ)` (by Noether normalization).
Consequences: estimates of the increments `N_{k+1} - N_k` and `N_{k+1} / N_k → 1`. These are the
facts on `N_k` used by Berman and Ortega-Cerdà, *Sampling of real multivariate polynomials and
pluripotential theory* (Section 1). See `blueprint/M01_Hilbert.md`.
-/

open MeasureTheory Metric Set Filter Topology Polynomial
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

variable {m : ℕ} {M : Set (Rn m)}

/-- The Rees algebra of the filtration of the functions on `M` by the spaces `H_k(M)`. -/
private def rees (M : Set (Rn m)) : Subalgebra ℝ (M → ℝ)[X] where
  carrier := {p | ∀ d, p.coeff d ∈ polySpace M d}
  mul_mem' {p q} hp hq d := by
    rw [coeff_mul]
    refine Submodule.sum_mem _ fun x hx ↦ ?_
    have h : x.1 + x.2 = d := by simpa using hx
    exact h ▸ mul_mem_polySpace (hp x.1) (hq x.2)
  add_mem' hp hq d := by
    rw [coeff_add]
    exact Submodule.add_mem _ (hp d) (hq d)
  algebraMap_mem' r d := by
    rw [Polynomial.algebraMap_apply, coeff_C]
    split_ifs
    · exact const_mem_polySpace r d
    · exact Submodule.zero_mem _

private theorem monomial_mem_rees {d : ℕ} {c : M → ℝ} (hc : c ∈ polySpace M d) :
    monomial d c ∈ rees M := fun e ↦ by
  rw [coeff_monomial, Finsupp.single_apply]
  split_ifs with h
  · exact h ▸ hc
  · exact Submodule.zero_mem _

/-- The generators `X` and `x_i X` of the Rees algebra. -/
private def reesGen (M : Set (Rn m)) : Option (Fin m) → (M → ℝ)[X]
  | none => X
  | some i => C (fun x : M ↦ (x : Rn m) i) * X

private theorem reesGen_mem (i : Option (Fin m)) : reesGen M i ∈ rees M := by
  cases i with
  | none =>
    rw [reesGen, ← monomial_one_one_eq_X]
    exact monomial_mem_rees (const_mem_polySpace 1 1)
  | some i =>
    rw [reesGen, C_mul_X_eq_monomial]
    exact monomial_mem_rees (coord_mem_polySpace i)

private theorem rees_le_adjoin : rees M ≤ Algebra.adjoin ℝ (Set.range (reesGen M)) := by
  intro q hq
  rw [q.as_sum_support]
  refine Subalgebra.sum_mem _ fun d _ ↦ ?_
  obtain ⟨p, hp, hpq⟩ := mem_polySpace_iff.1 (hq d)
  have hgen (i : Option (Fin m)) : reesGen M i ∈ Algebra.adjoin ℝ (Set.range (reesGen M)) :=
    Algebra.subset_adjoin ⟨i, rfl⟩
  have key : monomial d (q.coeff d) = ∑ α ∈ p.support, p.coeff α •
      ((∏ i, reesGen M (some i) ^ α i) * reesGen M none ^ (d - ∑ i, α i)) := by
    have hsum : q.coeff d =
        ∑ α ∈ p.support, p.coeff α • ∏ i, (fun x : M ↦ (x : Rn m) i) ^ α i := by
      rw [← hpq]
      ext x
      simp [polyFun_apply, MvPolynomial.eval_eq']
    rw [hsum, map_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hα' : ∑ i, α i ≤ d := sum_exponents_le hp hα
    rw [← smul_monomial]
    congr 1
    simp only [reesGen]
    rw [Finset.prod_congr rfl fun i _ ↦ mul_pow _ X (α i), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, mul_assoc, ← pow_add, Nat.add_sub_cancel' hα',
      ← C_mul_X_pow_eq_monomial, map_prod]
    simp only [map_pow]
  rw [key]
  exact Subalgebra.sum_mem _ fun α _ ↦ Subalgebra.smul_mem _ (Subalgebra.mul_mem _
    (Subalgebra.prod_mem _ fun i _ ↦ Subalgebra.pow_mem _ (hgen _) _)
    (Subalgebra.pow_mem _ (hgen _) _)) _

/-- The generators, as elements of the Rees algebra. -/
private def reesGen' (M : Set (Rn m)) (i : Option (Fin m)) : rees M := ⟨reesGen M i, reesGen_mem i⟩

private theorem adjoin_reesGen' : Algebra.adjoin ℝ (Set.range (reesGen' M)) = ⊤ := by
  apply Subalgebra.map_injective (f := (rees M).val) Subtype.val_injective
  rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top, Subalgebra.range_val]
  exact le_antisymm (Algebra.adjoin_le (Set.range_subset_iff.2 reesGen_mem)) rees_le_adjoin

/-- The homogeneous components of the Rees algebra. -/
private def reesPiece (M : Set (Rn m)) (d : ℤ) : Submodule ℝ (rees M) where
  carrier := {p | ∀ n : ℕ, (n : ℤ) ≠ d → (p : (M → ℝ)[X]).coeff n = 0}
  add_mem' hp hq n hn := by simp [hp n hn, hq n hn]
  zero_mem' n _ := by simp
  smul_mem' c p hp n hn := by simp [hp n hn]

private theorem iSupIndep_reesPiece : iSupIndep (reesPiece M) := by
  intro d
  rw [Submodule.disjoint_def]
  intro p hp hp'
  have h : ∀ n : ℕ, (n : ℤ) = d → (p : (M → ℝ)[X]).coeff n = 0 := by
    intro n hn
    have hle : (⨆ (e : ℤ) (_ : e ≠ d), reesPiece M e) ≤ LinearMap.ker
        ((lcoeff (M → ℝ) n).restrictScalars ℝ ∘ₗ (rees M).val.toLinearMap) := by
      refine iSup₂_le fun e he q hq ↦ ?_
      exact hq n (hn ▸ he.symm)
    exact hle hp'
  refine Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_))
  by_cases hn : (n : ℤ) = d
  · simpa using h n hn
  · simpa using hp n hn

private theorem iSup_reesPiece : ⨆ d, reesPiece M d = ⊤ := by
  refine eq_top_iff.2 fun p _ ↦ ?_
  have hp : p = ∑ n ∈ (p : (M → ℝ)[X]).support,
      (⟨monomial n ((p : (M → ℝ)[X]).coeff n), monomial_mem_rees (p.property n)⟩ : rees M) := by
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    exact (p : (M → ℝ)[X]).as_sum_support
  rw [hp]
  refine Submodule.sum_mem _ fun n _ ↦ Submodule.mem_iSup_of_mem (n : ℤ) fun e he ↦ ?_
  exact coeff_monomial_of_ne _ (by omega)

private theorem isInternal_reesPiece : DirectSum.IsInternal (reesPiece M) := by
  -- declaring the additive group first avoids an expensive unification of instances
  let : AddCommGroup (rees M) := inferInstance
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (R := ℝ) (M := rees M)
    iSupIndep_reesPiece iSup_reesPiece

/-- The component of degree `k` of the Rees algebra is `H_k(M)`. -/
private def reesPieceEquiv (M : Set (Rn m)) (k : ℕ) : polySpace M k ≃ₗ[ℝ] reesPiece M k where
  toFun c := ⟨⟨monomial k (c : M → ℝ), monomial_mem_rees c.property⟩,
    fun _ hn ↦ coeff_monomial_of_ne _ (by omega)⟩
  map_add' c c' := by
    refine Subtype.ext (Subtype.ext ?_)
    simp
  map_smul' r c := by
    refine Subtype.ext (Subtype.ext ?_)
    exact (smul_monomial _ _ _).symm
  invFun p := ⟨(p.val : (M → ℝ)[X]).coeff k, p.val.property k⟩
  left_inv c := by simp
  right_inv p := by
    refine Subtype.ext (Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)))
    by_cases hn : n = k
    · simp [hn]
    · rw [coeff_monomial_of_ne _ hn, p.property n (by omega)]

/-- **Hilbert–Serre**: `N_k` is a polynomial in `k` for large `k`. -/
theorem exists_hilbertPolynomial (M : Set (Rn m)) :
    ∃ P : Polynomial ℚ, ∀ᶠ k : ℕ in atTop, (dimPoly M k : ℚ) = P.eval (k : ℚ) := by
  let : DirectSum.Decomposition (reesPiece M) := isInternal_reesPiece.chooseDecomposition
  have hf (i : Option (Fin m)) (j : ℤ) (p : rees M) (hp : p ∈ reesPiece M j) :
      reesGen' M i • p ∈ reesPiece M (j + 1) := by
    intro n hn
    have hX : (X * (p : (M → ℝ)[X])).coeff n = 0 := by
      cases n with
      | zero => simp
      | succ n => rw [coeff_X_mul, hp n (by omega)]
    cases i with
    | none => simpa [reesGen', reesGen] using hX
    | some i => simp [reesGen', reesGen, mul_assoc, hX]
  obtain ⟨-, -, -, P, N, -, -, -, hP⟩ :=
    TauCeti.GradedModule.hilbertSerre_of_adjoin_eq_top (A := ℝ) (B := rees M)
      (M := rees M) (f := reesGen' M) adjoin_reesGen' (reesPiece M) hf
  refine ⟨P, eventually_atTop.2 ⟨N.toNat, fun k hk ↦ ?_⟩⟩
  have h := hP k (by omega)
  let : AddCommGroup (reesPiece M k) := Module.addCommMonoidToAddCommGroup ℝ
  have : Module.Finite ℝ (reesPiece M k) := Module.Finite.equiv (reesPieceEquiv M k)
  erw [Module.length_eq_finrank] at h
  rw [← (reesPieceEquiv M k).finrank_eq] at h
  simpa [dimPoly] using h.symm

/-- A quotient of real polynomials with numerator of smaller or equal degree has a limit. -/
private theorem exists_tendsto_eval_div {A B : ℝ[X]} (h : A.degree ≤ B.degree) :
    ∃ L : ℝ, Tendsto (fun x ↦ A.eval x / B.eval x) atTop (𝓝 L) := by
  rcases h.lt_or_eq with h | h
  · exact ⟨0, div_tendsto_atTop_zero_of_degree_lt h⟩
  · exact ⟨_, div_tendsto_atTop_leadingCoeff_div_of_degree_eq h⟩

/-- A positive sequence dominates, up to a constant, a sequence if both are eventually polynomials
and the degrees are in the right order. -/
private theorem exists_le_mul_of_eventually_eval {u v : ℕ → ℝ} (hv : ∀ k, 0 < v k) {A B : ℝ[X]}
    (h : A.degree ≤ B.degree) (hA : ∀ᶠ k : ℕ in atTop, u k = A.eval (k : ℝ))
    (hB : ∀ᶠ k : ℕ in atTop, v k = B.eval (k : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, u k ≤ C * v k := by
  obtain ⟨L, hL⟩ := exists_tendsto_eval_div h
  have : Tendsto (fun k ↦ u k / v k) atTop (𝓝 L) := by
    refine (hL.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [hA, hB] with k hAk hBk
    simp [hAk, hBk]
  obtain ⟨b, hb⟩ := this.bddAbove_range
  refine ⟨max b 1, by positivity, fun k ↦ ?_⟩
  rw [← div_le_iff₀ (hv k)]
  exact (hb ⟨k, rfl⟩).trans (le_max_left _ _)

/-- The difference `P(X + 1) - P(X)` has degree less than the degree of `P`. -/
private theorem degree_comp_X_add_one_sub {P : ℝ[X]} (hP : P ≠ 0) :
    (P.comp (X + 1)).degree = P.degree ∧ (P.comp (X + 1) - P).degree + 1 ≤ P.degree := by
  have h : P.comp (X + 1) = taylor 1 P := by rw [taylor_apply, C_1]
  rw [h]
  refine ⟨degree_taylor P 1, Nat.WithBot.add_one_le_of_lt ?_⟩
  refine (degree_sub_lt_left (degree_taylor P 1) ?_ (leadingCoeff_taylor 1 P)).trans_eq
    (degree_taylor P 1)
  rwa [Ne, taylor_eq_zero]

/-- `N_k` is a real polynomial in `k` for large `k`. -/
private theorem exists_realHilbertPolynomial (M : Set (Rn m)) :
    ∃ P : ℝ[X], ∀ᶠ k : ℕ in atTop, (dimPoly M k : ℝ) = P.eval (k : ℝ) := by
  obtain ⟨P, hP⟩ := exists_hilbertPolynomial M
  refine ⟨P.map (algebraMap ℚ ℝ), hP.mono fun k hk ↦ ?_⟩
  rw [eval_natCast_map, ← hk, map_natCast]

private theorem dimPoly_empty (k : ℕ) : dimPoly (∅ : Set (Rn m)) k = 0 :=
  Module.finrank_zero_of_subsingleton

/-- The increments of the Hilbert function are `O(N_k / k)`. -/
theorem exists_dimPoly_succ_sub_le (M : Set (Rn m)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, (dimPoly M (k + 1) : ℝ) - dimPoly M k ≤
      C * (dimPoly M (k + 1) / (k + 1)) := by
  rcases M.eq_empty_or_nonempty with rfl | hM
  · exact ⟨1, one_pos, fun k ↦ by simp [dimPoly_empty]⟩
  obtain ⟨P, hP⟩ := exists_realHilbertPolynomial M
  have hpos (k : ℕ) : (0 : ℝ) < dimPoly M k := by exact_mod_cast dimPoly_pos hM k
  have hP0 : P ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hP.exists
    exact (hpos k).ne' (by simpa using hk)
  obtain ⟨hd, hd'⟩ := degree_comp_X_add_one_sub hP0
  have hP' : ∀ᶠ k : ℕ in atTop, (dimPoly M (k + 1) : ℝ) = (P.comp (X + 1)).eval (k : ℝ) :=
    ((tendsto_add_atTop_nat 1).eventually hP).mono fun k hk ↦ by simpa using hk
  obtain ⟨C, hC, h⟩ := exists_le_mul_of_eventually_eval
    (u := fun k ↦ ((dimPoly M (k + 1) : ℝ) - dimPoly M k) * (k + 1))
    (v := fun k ↦ (dimPoly M (k + 1) : ℝ)) (fun k ↦ hpos _)
    (A := (P.comp (X + 1) - P) * (X + 1)) (B := P.comp (X + 1))
    (by rw [degree_mul, hd, ← C_1, degree_X_add_C]; exact hd')
    (by
      filter_upwards [hP, hP'] with k h1 h2
      simp [h1, h2])
    hP'
  refine ⟨C, hC, fun k ↦ ?_⟩
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  exact h k

/-- The quotients `N_{k+1} / N_k` have limit `1`. -/
theorem tendsto_dimPoly_succ_div (hM : M.Nonempty) :
    Tendsto (fun k : ℕ ↦ (dimPoly M (k + 1) : ℝ) / dimPoly M k) atTop (𝓝 1) := by
  obtain ⟨C, -, h⟩ := exists_dimPoly_succ_sub_le M
  have hpos (k : ℕ) : (0 : ℝ) < dimPoly M k := by exact_mod_cast dimPoly_pos hM k
  have h0 : Tendsto (fun k : ℕ ↦ ((dimPoly M (k + 1) : ℝ) - dimPoly M k) / dimPoly M (k + 1))
      atTop (𝓝 0) := by
    have hC : Tendsto (fun k : ℕ ↦ C / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
    refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_) hC
    · have : (dimPoly M k : ℝ) ≤ dimPoly M (k + 1) := by exact_mod_cast dimPoly_mono k.le_succ
      exact div_nonneg (sub_nonneg.2 this) (hpos _).le
    · rw [div_le_iff₀ (hpos _)]
      exact (h k).trans_eq (by ring)
  have h1 : Tendsto (fun k : ℕ ↦ (dimPoly M k : ℝ) / dimPoly M (k + 1)) atTop (𝓝 1) := by
    have := h0.const_sub 1
    rw [sub_zero] at this
    refine this.congr fun k ↦ ?_
    rw [sub_div, div_self (hpos _).ne', sub_sub_cancel]
  simpa using h1.inv₀ one_ne_zero

/-- The evaluation of a polynomial as a function on `M`, as a morphism of algebras. -/
private def polyFunAlg (M : Set (Rn m)) : MvPolynomial (Fin m) ℝ →ₐ[ℝ] (M → ℝ) :=
  MvPolynomial.aeval fun i (x : M) ↦ (x : Rn m) i

private theorem polyFunAlg_apply (p : MvPolynomial (Fin m) ℝ) :
    polyFunAlg M p = polyFun M p := by
  have h : (polyFunAlg M).toLinearMap = polyFun M := by
    refine LinearMap.ext fun q ↦ funext fun x ↦ ?_
    have : (Pi.evalAlgHom ℝ (fun _ : M ↦ ℝ) x).comp (polyFunAlg M) =
        MvPolynomial.aeval fun i ↦ (x : Rn m) i :=
      MvPolynomial.algHom_ext fun i ↦ by simp [polyFunAlg]
    exact DFunLike.congr_fun this q
  exact DFunLike.congr_fun h p

/-- The polynomial functions on `M`, as functions: the map from the coordinate ring. -/
private def coordFun (M : Set (Rn m)) : MvPolynomial (Fin m) ℝ ⧸ idealOf M →ₐ[ℝ] (M → ℝ) :=
  Ideal.Quotient.liftₐ (idealOf M) (polyFunAlg M) fun p hp ↦ by
    rw [polyFunAlg_apply]
    exact funext fun x ↦ hp x x.property

private theorem coordFun_mk (p : MvPolynomial (Fin m) ℝ) :
    coordFun M (Ideal.Quotient.mk (idealOf M) p) = polyFun M p :=
  polyFunAlg_apply p

private theorem coordFun_injective : Function.Injective (coordFun M) := by
  refine (injective_iff_map_eq_zero _).2 fun r hr ↦ ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [coordFun_mk] at hr
  exact Ideal.Quotient.eq_zero_iff_mem.2 fun x hx ↦ congrFun hr ⟨x, hx⟩

/-- A finite algebra is spanned by finitely many elements. -/
private theorem exists_fin_sum_mul {P R : Type*} [CommRing P] [CommRing R] [Algebra ℝ P]
    [Algebra ℝ R] (g : P →ₐ[ℝ] R) (hg : g.Finite) :
    ∃ (J : ℕ) (b : Fin J → R), ∀ r : R, ∃ c : Fin J → P, ∑ l, g (c l) * b l = r := by
  let : Algebra P R := g.toRingHom.toAlgebra
  have : Module.Finite P R := hg
  obtain ⟨J, b, hb⟩ := Module.Finite.exists_fin (R := P) (M := R)
  exact ⟨J, b, fun r ↦ (Submodule.mem_span_range_iff_exists_fun _).1 (hb ▸ Submodule.mem_top)⟩

/-- A filtration of the coordinate ring that contains `1` in degree `0`, and such that
multiplication by a coordinate raises the degree by one, contains `H_k(M)` in degree `k`. -/
private theorem polySpace_le_map_of_filtration
    (W : ℕ → Submodule ℝ (MvPolynomial (Fin m) ℝ ⧸ idealOf M)) (hW : Monotone W) (hone : 1 ∈ W 0)
    (hstep : ∀ (i : Fin m) (k : ℕ), ∀ r ∈ W k,
      Ideal.Quotient.mk (idealOf M) (MvPolynomial.X i) * r ∈ W (k + 1)) (k : ℕ) :
    polySpace M k ≤ (W k).map (coordFun M).toLinearMap := by
  set x : Fin m → MvPolynomial (Fin m) ℝ ⧸ idealOf M :=
    fun i ↦ Ideal.Quotient.mk (idealOf M) (MvPolynomial.X i) with hx
  have hpow (i : Fin m) (t k : ℕ) (r) (hr : r ∈ W k) : x i ^ t * r ∈ W (k + t) := by
    induction t with
    | zero => simpa using hr
    | succ t ih =>
      rw [pow_succ', mul_assoc]
      exact hstep i _ _ ih
  have hprod (α : Fin m → ℕ) (s : Finset (Fin m)) : ∏ i ∈ s, x i ^ α i ∈ W (∑ i ∈ s, α i) := by
    induction s using Finset.induction with
    | empty => simpa using hone
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, add_comm (α i)]
      exact hpow i _ _ _ ih
  intro f hf
  obtain ⟨p, hp, rfl⟩ := mem_polySpace_iff.1 hf
  refine ⟨Ideal.Quotient.mk (idealOf M) p, ?_, coordFun_mk p⟩
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun α hα ↦ ?_
  have : Ideal.Quotient.mk (idealOf M) (MvPolynomial.monomial α (p.coeff α)) =
      p.coeff α • ∏ i, x i ^ α i := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _,
      ← MvPolynomial.smul_eq_C_mul, ← Ideal.Quotient.mkₐ_eq_mk ℝ, map_smul, map_prod]
    simp only [map_pow, Ideal.Quotient.mkₐ_eq_mk, hx]
  rw [this]
  exact Submodule.smul_mem _ _ (hW (sum_exponents_le hp hα) (hprod α Finset.univ))

/-- Upper bound of the Hilbert function, for a coordinate ring finite over `d` variables. -/
private theorem exists_dimPoly_le {d : ℕ}
    (g : MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin m) ℝ ⧸ idealOf M) (hg : g.Finite) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → (dimPoly M k : ℝ) ≤ C * (k : ℝ) ^ d := by
  obtain ⟨J, b, hrep⟩ := exists_fin_sum_mul g hg
  let x : Fin m → MvPolynomial (Fin m) ℝ ⧸ idealOf M :=
    fun i ↦ Ideal.Quotient.mk (idealOf M) (MvPolynomial.X i)
  choose a ha using fun (i : Fin m) (j : Fin J) ↦ hrep (x i * b j)
  obtain ⟨c, hc⟩ := hrep 1
  obtain ⟨D, haD, hcD⟩ : ∃ D : ℕ, (∀ i j l, (a i j l).totalDegree ≤ D) ∧
      ∀ l, (c l).totalDegree ≤ D := by
    refine ⟨(Finset.univ.sup fun t : Fin m × Fin J × Fin J ↦
      (a t.1 t.2.1 t.2.2).totalDegree) + Finset.univ.sup fun l ↦ (c l).totalDegree,
      fun i j l ↦ ?_, fun l ↦ ?_⟩
    · have := Finset.le_sup (f := fun t : Fin m × Fin J × Fin J ↦
        (a t.1 t.2.1 t.2.2).totalDegree) (Finset.mem_univ (i, j, l))
      simp only at this
      omega
    · have := Finset.le_sup (f := fun l ↦ (c l).totalDegree) (Finset.mem_univ l)
      omega
  let Φ (N : ℕ) : (Fin J → MvPolynomial.restrictTotalDegree (Fin d) ℝ N) →ₗ[ℝ]
      MvPolynomial (Fin m) ℝ ⧸ idealOf M :=
    ∑ l, LinearMap.mulRight ℝ (b l) ∘ₗ g.toLinearMap ∘ₗ
      (MvPolynomial.restrictTotalDegree (Fin d) ℝ N).subtype ∘ₗ LinearMap.proj l
  have hmem (N : ℕ) (r : MvPolynomial (Fin m) ℝ ⧸ idealOf M) : r ∈ LinearMap.range (Φ N) ↔
      ∃ e : Fin J → MvPolynomial (Fin d) ℝ, (∀ l, (e l).totalDegree ≤ N) ∧
        ∑ l, g (e l) * b l = r := by
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨fun l ↦ e l, fun l ↦ (MvPolynomial.mem_restrictTotalDegree _ _ _).1 (e l).property,
        by simp [Φ]⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨fun l ↦ ⟨e l, (MvPolynomial.mem_restrictTotalDegree _ _ _).2 (he l)⟩, by simp [Φ]⟩
  let W (k : ℕ) := LinearMap.range (Φ (D * (k + 1)))
  have hWmono : Monotone W := by
    intro j k hjk r hr
    obtain ⟨e, he, rfl⟩ := (hmem _ _).1 hr
    exact (hmem _ _).2 ⟨e, fun l ↦ (he l).trans (by gcongr), rfl⟩
  have hone : 1 ∈ W 0 := (hmem _ _).2 ⟨c, fun l ↦ (hcD l).trans (by omega), hc⟩
  have hstep (i : Fin m) (k : ℕ) (r) (hr : r ∈ W k) : x i * r ∈ W (k + 1) := by
    obtain ⟨e, he, rfl⟩ := (hmem _ _).1 hr
    refine (hmem _ _).2 ⟨fun l ↦ ∑ j, e j * a i j l, fun l ↦ ?_, ?_⟩
    · refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
        (MvPolynomial.totalDegree_mul _ _).trans ?_
      exact (add_le_add (he j) (haD i j l)).trans_eq (by ring)
    · simp only [Finset.mul_sum, mul_left_comm (x i), ← ha, map_sum, map_mul, Finset.sum_mul,
        mul_assoc]
      exact Finset.sum_comm
  have hle (k : ℕ) : polySpace M k ≤ (W k).map (coordFun M).toLinearMap :=
    polySpace_le_map_of_filtration W hWmono hone hstep k
  refine ⟨J * ((2 * D + d : ℕ) : ℝ) ^ d, fun k hk ↦ ?_⟩
  have hfin : dimPoly M k ≤ J * (D * (k + 1) + d).choose d := by
    have h1 : dimPoly M k ≤ Module.finrank ℝ ((W k).map (coordFun M).toLinearMap) :=
      Submodule.finrank_mono (hle k)
    refine h1.trans ((Submodule.finrank_map_le _ _).trans
      ((LinearMap.finrank_range_le _).trans_eq ?_))
    simp [Module.finrank_pi_fintype, TauCeti.finrank_restrictTotalDegree]
  have hN : D * (k + 1) + d ≤ (2 * D + d) * k := by
    have h1 : D ≤ D * k := Nat.le_mul_of_pos_right _ hk
    have h2 : d ≤ d * k := Nat.le_mul_of_pos_right _ hk
    nlinarith
  have := hfin.trans (Nat.mul_le_mul_left J
    ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hN d)))
  rw [mul_pow, ← mul_assoc] at this
  exact_mod_cast this

/-- The lower bound `(t + 1)ᵈ / d! ≤ binom (t + d) d`. -/
theorem add_one_pow_div_factorial_le_choose (d t : ℕ) :
    ((t : ℝ) + 1) ^ d / d.factorial ≤ ((t + d).choose d : ℝ) := by
  have := Nat.pow_le_choose (α := ℝ) d (t + d)
  rw [show t + d + 1 - d = t + 1 by rw [add_right_comm, Nat.add_sub_cancel]] at this
  exact_mod_cast this

/-- Lower bound of the Hilbert function, for a coordinate ring that contains `d` variables. -/
private theorem exists_le_dimPoly {d : ℕ}
    (g : MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin m) ℝ ⧸ idealOf M)
    (hg : Function.Injective g) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → c * (k : ℝ) ^ d ≤ dimPoly M k := by
  choose q hq using fun i : Fin d ↦ Ideal.Quotient.mk_surjective (g (MvPolynomial.X i))
  obtain ⟨D, hD1, hD⟩ : ∃ D : ℕ, 1 ≤ D ∧ ∀ i, (q i).totalDegree ≤ D :=
    ⟨1 + Finset.univ.sup fun i ↦ (q i).totalDegree, by omega, fun i ↦
      (Finset.le_sup (f := fun i ↦ (q i).totalDegree) (Finset.mem_univ i)).trans (by omega)⟩
  have hfac : (Ideal.Quotient.mkₐ ℝ (idealOf M)).comp (MvPolynomial.aeval q) = g :=
    MvPolynomial.algHom_ext fun i ↦ by simp [hq]
  have hdim (t : ℕ) : (t + d).choose d ≤ dimPoly M (D * t) := by
    let F : MvPolynomial.restrictTotalDegree (Fin d) ℝ t →ₗ[ℝ] (M → ℝ) :=
      (coordFun M).toLinearMap ∘ₗ g.toLinearMap ∘ₗ
        (MvPolynomial.restrictTotalDegree (Fin d) ℝ t).subtype
    have hF : Function.Injective F := fun _ _ h ↦
      Subtype.ext (hg (coordFun_injective h))
    have hr : LinearMap.range F ≤ polySpace M (D * t) := by
      rintro _ ⟨f, rfl⟩
      refine mem_polySpace_iff.2 ⟨MvPolynomial.aeval q (f : MvPolynomial (Fin d) ℝ),
        (totalDegree_aeval_le hD _).trans ?_, ?_⟩
      · exact Nat.mul_le_mul_left _ ((MvPolynomial.mem_restrictTotalDegree _ _ _).1 f.property)
      · rw [← coordFun_mk]
        exact congrArg (coordFun M) (DFunLike.congr_fun hfac (f : MvPolynomial (Fin d) ℝ))
    have h1 := Submodule.finrank_mono hr
    rw [LinearMap.finrank_range_of_inj hF, TauCeti.finrank_restrictTotalDegree,
      Fintype.card_fin] at h1
    exact h1
  have : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD1
  refine ⟨((D : ℝ) ^ d * d.factorial)⁻¹, by positivity, fun k _ ↦ ?_⟩
  have h1 : (k : ℝ) / D ≤ ((k / D : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hD0]
    have : k ≤ (k / D + 1) * D := by
      rw [add_mul, one_mul]
      exact (Nat.lt_div_mul_add hD1).le
    exact_mod_cast this
  have h2 : (((k / D : ℕ) : ℝ) + 1) ^ d / d.factorial ≤ ((k / D + d).choose d : ℝ) :=
    add_one_pow_div_factorial_le_choose d (k / D)
  have h3 : (k / D + d).choose d ≤ dimPoly M k :=
    (hdim _).trans (dimPoly_mono (Nat.mul_div_le k D))
  calc ((D : ℝ) ^ d * d.factorial)⁻¹ * (k : ℝ) ^ d = ((k : ℝ) / D) ^ d / d.factorial := by
        rw [div_pow]
        field_simp
    _ ≤ (((k / D : ℕ) : ℝ) + 1) ^ d / d.factorial := by gcongr
    _ ≤ ((k / D + d).choose d : ℝ) := h2
    _ ≤ dimPoly M k := by exact_mod_cast h3

/-- The Hilbert function grows like `k^d`, where `d` is the dimension of the coordinate ring. -/
private theorem exists_dim_bounds (hM : M.Nonempty) :
    ∃ d : ℕ, ringKrullDim (MvPolynomial (Fin m) ℝ ⧸ idealOf M) = d ∧
      (∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → (dimPoly M k : ℝ) ≤ C * (k : ℝ) ^ d) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → c * (k : ℝ) ^ d ≤ dimPoly M k := by
  obtain ⟨x, hx⟩ := hM
  have : Nontrivial (MvPolynomial (Fin m) ℝ ⧸ idealOf M) := by
    refine Ideal.Quotient.nontrivial_iff.2 ((Ideal.ne_top_iff_one _).2 fun h ↦ ?_)
    simpa using h x hx
  obtain ⟨d, g, hinj, hfin⟩ :=
    exists_finite_inj_algHom_of_fg ℝ (MvPolynomial (Fin m) ℝ ⧸ idealOf M)
  refine ⟨d, ?_, exists_dimPoly_le g hfin, exists_le_dimPoly g hinj⟩
  simpa using TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial g.toRingHom hinj
    hfin.to_isIntegral

/-- The smallest algebraic set that contains `M` has dimension at most `n` if and only if `N_k =
O(kⁿ)`. -/
theorem hasAlgebraicDimLE_iff {n : ℕ} :
    HasAlgebraicDimLE n M ↔ ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → (dimPoly M k : ℝ) ≤ C * (k : ℝ) ^ n := by
  rcases M.eq_empty_or_nonempty with rfl | hM
  · refine iff_of_true ?_ ⟨0, fun k _ ↦ by simp [dimPoly_empty]⟩
    have : Subsingleton (MvPolynomial (Fin m) ℝ ⧸ idealOf (∅ : Set (Rn m))) :=
      Ideal.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun p _ x hx ↦ hx.elim)
    rw [HasAlgebraicDimLE, ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le
  obtain ⟨d, hd, ⟨C, hC⟩, c, hc, hlow⟩ := exists_dim_bounds hM
  rw [HasAlgebraicDimLE, hd, Nat.cast_le]
  constructor
  · intro hdn
    refine ⟨max C 0, fun k hk ↦ (hC k hk).trans ?_⟩
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ h1 hdn) (by positivity)
      (le_max_right _ _)
  · rintro ⟨C', hC'⟩
    by_contra! hnd
    obtain ⟨k, hk⟩ := exists_nat_gt (max (C' / c) 1)
    have h1 : (1 : ℝ) ≤ k := (le_max_right _ _).trans hk.le
    have hk1 : 1 ≤ k := by exact_mod_cast h1
    have h2 : c * (k : ℝ) ^ (n + 1) ≤ C' * (k : ℝ) ^ n :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hnd) hc.le).trans
        ((hlow k hk1).trans (hC' k hk1))
    have h3 : c * k ≤ C' := by
      refine le_of_mul_le_mul_right ?_ (pow_pos (one_pos.trans_le h1) n)
      rwa [mul_assoc, ← pow_succ']
    have h4 : C' < c * k := by
      rw [mul_comm, ← div_lt_iff₀ hc]
      exact (le_max_left _ _).trans_lt hk
    exact h4.not_ge h3

/-- The increments of the Hilbert function are `O(k^{n-1})`. -/
theorem HasAlgebraicDimLE.exists_dimPoly_succ_sub_le {n : ℕ} (h : HasAlgebraicDimLE n M) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      (dimPoly M (k + 1) : ℝ) - dimPoly M k ≤ C * ((k + 1 : ℝ) ^ n / (k + 1)) := by
  rcases M.eq_empty_or_nonempty with rfl | hM
  · exact ⟨1, one_pos, fun k ↦ by
      simp only [dimPoly_empty, Nat.cast_zero, sub_self, one_mul]
      positivity⟩
  obtain ⟨C₀, hC₀⟩ := hasAlgebraicDimLE_iff.1 h
  obtain ⟨P, hP⟩ := exists_realHilbertPolynomial M
  have hP0 : P ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hP.exists
    have : (0 : ℝ) < dimPoly M k := by exact_mod_cast dimPoly_pos hM k
    exact this.ne' (by simpa using hk)
  have hdeg : P.degree ≤ n := by
    by_contra! hlt
    have ht := (abs_div_tendsto_atTop_atTop_of_degree_gt (P := P) (Q := X ^ n)
      (by rwa [degree_X_pow])
      (pow_ne_zero _ X_ne_zero)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    obtain ⟨k, hk, hPk, hk1⟩ :=
      ((ht.eventually_gt_atTop C₀).and (hP.and (eventually_ge_atTop 1))).exists
    have hkn : (0 : ℝ) < (k : ℝ) ^ n := by
      have : (0 : ℝ) < k := by exact_mod_cast hk1
      positivity
    simp only [Function.comp_apply, eval_pow, eval_X, ← hPk] at hk
    rw [abs_of_nonneg (by positivity), lt_div_iff₀ hkn] at hk
    exact hk.not_ge (hC₀ k hk1)
  obtain ⟨-, hd'⟩ := degree_comp_X_add_one_sub hP0
  have hP' : ∀ᶠ k : ℕ in atTop, (dimPoly M (k + 1) : ℝ) = (P.comp (X + 1)).eval (k : ℝ) :=
    ((tendsto_add_atTop_nat 1).eventually hP).mono fun k hk ↦ by simpa using hk
  obtain ⟨C, hC, hle⟩ := exists_le_mul_of_eventually_eval
    (u := fun k ↦ ((dimPoly M (k + 1) : ℝ) - dimPoly M k) * (k + 1))
    (v := fun k ↦ ((k : ℝ) + 1) ^ n) (fun k ↦ by positivity)
    (A := (P.comp (X + 1) - P) * (X + 1)) (B := (X + 1) ^ n)
    (by
      rw [degree_mul, degree_pow, ← C_1, degree_X_add_C, nsmul_one]
      exact hd'.trans hdeg)
    (by
      filter_upwards [hP, hP'] with k h1 h2
      simp [h1, h2])
    (Eventually.of_forall fun k ↦ by simp)
  refine ⟨C, hC, fun k ↦ ?_⟩
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  exact hle k

end RealSampling
