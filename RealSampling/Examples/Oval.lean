/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RealSampling.Algebra.HilbertFunction

/-!
# An oval of an elliptic curve

The bounded component of `y² = x³ - x` is a compact smooth curve contained in an algebraic curve,
so it satisfies the Bernstein inequality, but it is not the set of zeros of polynomials. This shows
that in Theorem 3 of Berman and Ortega-Cerdà, *Sampling of real multivariate polynomials and
pluripotential theory*, "algebraic" cannot mean "set of zeros of polynomials". The charts are
`x` as parameter where `y ≠ 0`, and `y` as parameter at the three points with `y = 0`; a
polynomial that vanishes on the oval vanishes on the whole curve. See `blueprint/M15_Examples.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace RealSampling

/-- The bounded component of the real elliptic curve `y² = x³ - x`. -/
def oval : Set (Rn 2) := {x | x 1 ^ 2 = x 0 ^ 3 - x 0 ∧ x 0 ≤ 0}

/-- The cubic `t³ - t` is positive on `(-1, 0)`. -/
private theorem cubic_pos {t : ℝ} (h1 : -1 < t) (h2 : t < 0) : 0 < t ^ 3 - t := by
  have : 0 < -t * ((1 - t) * (1 + t)) :=
    mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
  linear_combination this

/-- The points of the oval have `x ≥ -1`. -/
private theorem neg_one_le_of_mem_oval {z : Rn 2} (hz : z ∈ oval) : -1 ≤ z 0 := by
  obtain ⟨h2, -⟩ := hz
  by_contra h
  have h5 : 0 < -z 0 * ((-1 - z 0) * (1 - z 0)) :=
    mul_pos (by linarith) (mul_pos (by linarith [not_le.1 h]) (by linarith))
  have : -z 0 * ((-1 - z 0) * (1 - z 0)) = -(z 0 ^ 3 - z 0) := by ring
  linarith [sq_nonneg (z 1)]

/-- A parametrization with a linear left inverse has an injective differential. -/
private theorem injective_fderiv_of_leftInverse {g : Rn 1 → Rn 2} {V : Set (Rn 1)}
    (hV : IsOpen V) (hg : ContDiffOn ℝ ∞ g V) (L : Rn 2 →L[ℝ] Rn 1) (h : ∀ u ∈ V, L (g u) = u)
    {u : Rn 1} (hu : u ∈ V) : Function.Injective (fderiv ℝ g u) := by
  have hd : DifferentiableAt ℝ g u :=
    ((hg u hu).contDiffAt (hV.mem_nhds hu)).differentiableAt (by simp)
  have h1 : HasFDerivAt (fun v ↦ L (g v)) (L.comp (fderiv ℝ g u)) u :=
    L.hasFDerivAt.comp u hd.hasFDerivAt
  have h2 : HasFDerivAt (fun v ↦ L (g v)) (ContinuousLinearMap.id ℝ (Rn 1)) u :=
    (hasFDerivAt_id u).congr_of_eventuallyEq <|
      Filter.eventuallyEq_of_mem (hV.mem_nhds hu) h
  have h3 := h1.unique h2
  intro a b hab
  have := congrArg L hab
  rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, h3] at this

/-- The coordinate `i` of `ℝ²`, as a linear map to `ℝ¹`. -/
private def proj (i : Fin 2) : Rn 2 →L[ℝ] Rn 1 :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).symm : (Fin 1 → ℝ) →L[ℝ] Rn 1).comp
    (ContinuousLinearMap.pi fun _ ↦ EuclideanSpace.proj i)

private theorem proj_apply (i : Fin 2) (x : Rn 2) (j : Fin 1) : proj i x j = x i := rfl

private theorem contDiff_coord : ContDiff ℝ ∞ fun u : Rn 1 ↦ u 0 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff

private theorem contDiff_pair {V : Set (Rn 1)} {a b : Rn 1 → ℝ} (ha : ContDiffOn ℝ ∞ a V)
    (hb : ContDiffOn ℝ ∞ b V) : ContDiffOn ℝ ∞ (fun u ↦ (!₂[a u, b u] : Rn 2)) V := by
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · simpa using ha
  · simpa using hb

/-- A chart of the oval at the points with `y ≠ 0`: the parameter is `x`. -/
private theorem chart_x {x : Rn 2} (hx : x ∈ oval) (hy : x 1 ≠ 0) :
    ∃ (U : Set (Rn 2)) (V : Set (Rn 1)) (g : Rn 1 → Rn 2) (h : Rn 2 → Rn 1),
      IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ ContDiffOn ℝ ∞ g V ∧
      (∀ u ∈ V, Function.Injective (fderiv ℝ g u)) ∧ g '' V = oval ∩ U ∧
      ContinuousOn h (oval ∩ U) ∧ ∀ u ∈ V, h (g u) = u := by
  obtain ⟨s, hs, hsx⟩ : ∃ s : ℝ, s * s = 1 ∧ 0 < s * x 1 := by
    rcases hy.lt_or_gt with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  set U : Set (Rn 2) := {z | -1 < z 0 ∧ z 0 < 0 ∧ 0 < s * z 1}
  set V : Set (Rn 1) := {u | -1 < u 0 ∧ u 0 < 0}
  set g : Rn 1 → Rn 2 := fun u ↦ !₂[u 0, s * √(u 0 ^ 3 - u 0)] with hg
  have hVo : IsOpen V :=
    (isOpen_lt continuous_const contDiff_coord.continuous).inter
      (isOpen_lt contDiff_coord.continuous continuous_const)
  have hgd : ContDiffOn ℝ ∞ g V := by
    refine contDiff_pair contDiff_coord.contDiffOn (contDiffOn_const.mul ?_)
    exact (((contDiff_coord.pow 3).sub contDiff_coord).contDiffOn).sqrt fun u hu ↦
      (cubic_pos hu.1 hu.2).ne'
  have hinv : ∀ u ∈ V, proj 0 (g u) = u := by
    intro u _
    ext j
    rw [proj_apply, Subsingleton.elim j 0]
    simp [hg]
  have hxU : x ∈ U := by
    have h3 : 0 < x 1 ^ 2 := by positivity
    have h4 : x 0 < 0 := by
      refine hx.2.lt_of_ne fun h ↦ ?_
      rw [hx.1, h] at h3
      norm_num at h3
    refine ⟨(neg_one_le_of_mem_oval hx).lt_of_ne fun h ↦ ?_, h4, hsx⟩
    rw [hx.1, ← h] at h3
    norm_num at h3
  have hUo : IsOpen U := by
    have h0 : Continuous fun z : Rn 2 ↦ z 0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
    have h1 : Continuous fun z : Rn 2 ↦ z 1 := (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
    exact (isOpen_lt continuous_const h0).inter
      ((isOpen_lt h0 continuous_const).inter (isOpen_lt continuous_const (h1.const_mul s)))
  refine ⟨U, V, g, proj 0, hUo, hxU, hVo, hgd,
    fun u hu ↦ injective_fderiv_of_leftInverse hVo hgd _ hinv hu, ?_,
    (proj 0).continuous.continuousOn, hinv⟩
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hpos := cubic_pos hu.1 hu.2
    have h0 : g u 0 = u 0 := by simp [hg]
    have h1 : g u 1 = s * √(u 0 ^ 3 - u 0) := by simp [hg]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [h0, h1, mul_pow, Real.sq_sqrt hpos.le, sq s, hs, one_mul]
    · rw [h0]
      exact hu.2.le
    · rw [h0]
      exact hu.1
    · rw [h0]
      exact hu.2
    · rw [h1, ← mul_assoc, hs, one_mul]
      exact Real.sqrt_pos.2 hpos
  · rintro ⟨⟨h1, -⟩, hz1, hz2, hz3⟩
    have hz0 : proj 0 z 0 = z 0 := rfl
    refine ⟨proj 0 z, ⟨hz1, hz2⟩, ?_⟩
    have hsq : √(z 0 ^ 3 - z 0) = s * z 1 := by
      rw [← h1, ← Real.sqrt_sq hz3.le, mul_pow, sq s, hs, one_mul]
    ext i
    fin_cases i
    · simp [hg, hz0]
    · simp only [hg, hz0, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, hsq]
      rw [← mul_assoc, hs, one_mul]

/-- A chart of the oval at the points `(a, 0)`: the parameter is `y`. -/
private theorem chart_y {x : Rn 2} {a : ℝ} (hx0 : x 0 = a)
    (ha' : 3 * a ^ 2 - 1 ≠ 0) {I : Set ℝ} (hI : IsOpen I) (haI : a ∈ I)
    (hIder : ∀ t ∈ I, 3 * t ^ 2 - 1 ≠ 0) (hIneg : ∀ t ∈ I, 0 ≤ t ^ 3 - t → t ≤ 0) :
    ∃ (U : Set (Rn 2)) (V : Set (Rn 1)) (g : Rn 1 → Rn 2) (h : Rn 2 → Rn 1),
      IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ ContDiffOn ℝ ∞ g V ∧
      (∀ u ∈ V, Function.Injective (fderiv ℝ g u)) ∧ g '' V = oval ∩ U ∧
      ContinuousOn h (oval ∩ U) ∧ ∀ u ∈ V, h (g u) = u := by
  set φ : ℝ → ℝ := fun t ↦ t ^ 3 - t
  have hφd : ContDiff ℝ ∞ φ := (contDiff_id.pow 3).sub contDiff_id
  have hder : ∀ t : ℝ, HasDerivAt φ (3 * t ^ 2 - 1) t := fun t ↦ by
    have := (hasDerivAt_pow 3 t).sub (hasDerivAt_id t)
    exact this.congr_deriv (by norm_num)
  have hfder : ∀ t : ℝ, ∀ h : 3 * t ^ 2 - 1 ≠ 0,
      HasFDerivAt φ (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ h) : ℝ →L[ℝ] ℝ) t :=
    fun t h ↦ (hder t).hasFDerivAt_equiv h
  set e := hφd.contDiffAt.toOpenPartialHomeomorph φ (hfder a ha') (n := ∞) (by simp)
  have hae : a ∈ e.source :=
    hφd.contDiffAt.mem_toOpenPartialHomeomorph_source (hfder a ha') (by simp)
  set S : Set ℝ := e.source ∩ I
  have hSo : IsOpen S := e.open_source.inter hI
  set W : Set ℝ := e '' S
  have hWo : IsOpen W := e.isOpen_image_of_subset_source hSo inter_subset_left
  have hsymm : ∀ w ∈ W, e.symm w ∈ S ∧ φ (e.symm w) = w := by
    rintro w ⟨t, ht, rfl⟩
    rw [e.left_inv ht.1]
    exact ⟨ht, rfl⟩
  have hsd : ∀ w ∈ W, ContDiffAt ℝ ∞ e.symm w := by
    intro w hw
    have hwt : w ∈ e.target := by
      obtain ⟨t, ht, rfl⟩ := hw
      exact e.map_source ht.1
    have h := hIder _ (hsymm w hw).1.2
    exact e.contDiffAt_symm hwt (hfder _ h) hφd.contDiffAt
  set U : Set (Rn 2) := {z | z 0 ∈ S}
  set V : Set (Rn 1) := {u | u 0 ^ 2 ∈ W}
  set g : Rn 1 → Rn 2 := fun u ↦ !₂[e.symm (u 0 ^ 2), u 0] with hg
  have hVo : IsOpen V := hWo.preimage (contDiff_coord.continuous.pow 2)
  have hgd : ContDiffOn ℝ ∞ g V := by
    refine contDiff_pair (fun u hu ↦ ?_) contDiff_coord.contDiffOn
    exact ((hsd _ hu).comp u (contDiff_coord.pow 2).contDiffAt).contDiffWithinAt
  have hinv : ∀ u ∈ V, proj 1 (g u) = u := by
    intro u _
    ext j
    rw [proj_apply, Subsingleton.elim j 0]
    simp [hg]
  have hUo : IsOpen U := hSo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hxU : x ∈ U := by
    change x 0 ∈ S
    rw [hx0]
    exact ⟨hae, haI⟩
  refine ⟨U, V, g, proj 1, hUo, hxU, hVo, hgd,
    fun u hu ↦ injective_fderiv_of_leftInverse hVo hgd _ hinv hu, ?_,
    (proj 1).continuous.continuousOn, hinv⟩
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨h1, h2⟩ := hsymm _ hu
    have g0 : g u 0 = e.symm (u 0 ^ 2) := by simp [hg]
    have g1 : g u 1 = u 0 := by simp [hg]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [g0, g1]
      exact h2.symm
    · rw [g0]
      refine hIneg _ h1.2 ?_
      change 0 ≤ φ (e.symm (u 0 ^ 2))
      rw [h2]
      positivity
    · change g u 0 ∈ S
      rwa [g0]
  · rintro ⟨⟨h1, -⟩, hz⟩
    have hz1 : proj 1 z 0 = z 1 := rfl
    have hW : z 1 ^ 2 ∈ W := ⟨z 0, hz, h1.symm⟩
    refine ⟨proj 1 z, hW, ?_⟩
    have hinvz : e.symm (z 1 ^ 2) = z 0 := by
      rw [h1]
      exact e.left_inv hz.1
    ext i
    fin_cases i
    · simp [hg, hz1, hinvz]
    · simp [hg, hz1]

/-- The functions `x^i y^j` on the oval with `i ≤ 2` and `i + j ≤ k`. -/
private def gens (k : ℕ) : Finset (oval → ℝ) :=
  open Classical in
  ((Finset.range 3 ×ˢ Finset.range (k + 1)).filter fun d ↦ d.1 + d.2 ≤ k).image
    fun d x ↦ (x : Rn 2) 0 ^ d.1 * (x : Rn 2) 1 ^ d.2

private theorem monomial_mem_span (k a b : ℕ) (h : a + b ≤ k) :
    (fun x : oval ↦ (x : Rn 2) 0 ^ a * (x : Rn 2) 1 ^ b) ∈
      Submodule.span ℝ (gens k : Set (oval → ℝ)) := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    by_cases ha : a ≤ 2
    · refine Submodule.subset_span ?_
      classical
      rw [gens, Finset.coe_image]
      refine ⟨(a, b), ?_, rfl⟩
      rw [Finset.coe_filter]
      refine ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, Finset.mem_range.2 ?_⟩, h⟩
      · change a < 3
        omega
      · change b < k + 1
        omega
    obtain ⟨c, rfl⟩ : ∃ c, a = c + 3 := ⟨a - 3, by omega⟩
    have heq : (fun x : oval ↦ (x : Rn 2) 0 ^ (c + 3) * (x : Rn 2) 1 ^ b) =
        (fun x : oval ↦ (x : Rn 2) 0 ^ c * (x : Rn 2) 1 ^ (b + 2)) +
          fun x : oval ↦ (x : Rn 2) 0 ^ (c + 1) * (x : Rn 2) 1 ^ b := by
      funext x
      obtain ⟨h1, -⟩ := x.property
      rw [Pi.add_apply, pow_add (x.val 1) b 2, h1]
      ring
    rw [heq]
    exact add_mem (ih c (by omega) (b + 2) (by omega)) (ih (c + 1) (by omega) b (by omega))

/-- Every polynomial is `a(x) + b(x) y` on the curve `y² = x³ - x`. -/
private theorem exists_reduction (p : MvPolynomial (Fin 2) ℝ) :
    ∃ a b : Polynomial ℝ, ∀ v : Fin 2 → ℝ, v 1 ^ 2 = v 0 ^ 3 - v 0 →
      MvPolynomial.eval v p = a.eval (v 0) + b.eval (v 0) * v 1 := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C c, 0, fun v _ ↦ by simp⟩
  | add p q hp hq =>
    obtain ⟨a, b, h⟩ := hp
    obtain ⟨c, d, h'⟩ := hq
    refine ⟨a + c, b + d, fun v hv ↦ ?_⟩
    rw [map_add, h v hv, h' v hv, Polynomial.eval_add, Polynomial.eval_add]
    ring
  | mul_X p i hp =>
    obtain ⟨a, b, h⟩ := hp
    fin_cases i
    · refine ⟨a * Polynomial.X, b * Polynomial.X, fun v hv ↦ ?_⟩
      simp only [map_mul, MvPolynomial.eval_X, h v hv, Polynomial.eval_mul, Polynomial.eval_X,
        Fin.zero_eta]
      ring
    · refine ⟨b * (Polynomial.X ^ 3 - Polynomial.X), a, fun v hv ↦ ?_⟩
      simp only [map_mul, MvPolynomial.eval_X, h v hv, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Fin.mk_one]
      rw [← hv]
      ring

/-- The oval, the bounded component of the cubic `y² = x³ - x`, is compact. -/
theorem isCompact_oval : IsCompact oval := by
  have h0 : Continuous fun z : Rn 2 ↦ z 0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  have h1 : Continuous fun z : Rn 2 ↦ z 1 := (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_eq (h1.pow 2) ((h0.pow 3).sub h0)).inter (isClosed_le h0 continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : Rn 2)) (r := 2)).subset fun z hz ↦ ?_
    have h4 := neg_one_le_of_mem_oval hz
    obtain ⟨h2, h3⟩ := hz
    have h7 : z 0 ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_le]
      exact ⟨h4, by linarith⟩
    have h8 : z 0 ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) h3
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left zero_le_two,
      Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, h2]
    linarith

/-- The oval is a smooth submanifold of dimension one of the plane. -/
theorem isSmoothSubmanifold_oval : IsSmoothSubmanifold 1 oval := by
  intro x hx
  by_cases hy : x 1 = 0
  swap
  · exact chart_x hx hy
  have h1 : x 0 ^ 3 - x 0 = 0 := by
    rw [← hx.1, hy]
    ring
  have h2 : x 0 * ((x 0 - 1) * (x 0 + 1)) = 0 := by linear_combination h1
  have h3 : x 0 = 0 ∨ x 0 = -1 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact Or.inl h
    rcases mul_eq_zero.1 h with h | h
    · linarith [hx.2]
    · exact Or.inr (by linarith)
  rcases h3 with h | h
  · refine chart_y h (by norm_num) (I := Ioo (-(1 / 2)) (1 / 2)) isOpen_Ioo
      (by constructor <;> norm_num) (fun t ht ↦ ?_) (fun t ht h0 ↦ ?_)
    · have : t ^ 2 < (1 / 2) ^ 2 := sq_lt_sq' ht.1 ht.2
      exact (by linarith : 3 * t ^ 2 - 1 < 0).ne
    · by_contra hc
      have : t ^ 2 < (1 / 2) ^ 2 := sq_lt_sq' ht.1 ht.2
      have h4 : 0 < t * (1 - t ^ 2) := mul_pos (not_le.1 hc) (by linarith)
      exact h0.not_gt (by linear_combination h4)
  · refine chart_y h (by norm_num) (I := Iio (-(3 / 5))) isOpen_Iio
      (by norm_num) (fun t ht ↦ ?_) (fun t ht _ ↦ ?_)
    · have ht' : t < -(3 / 5) := ht
      have : (3 / 5) ^ 2 < (-t) ^ 2 := by gcongr; linarith
      exact (by linarith : 0 < 3 * t ^ 2 - 1).ne'
    · have ht' : t < -(3 / 5) := ht
      linarith

/-- The dimension of the space of polynomials of degree `≤ k` on the oval is `O(k)`: the oval has
algebraic dimension at most one. -/
theorem hasAlgebraicDimLE_oval : HasAlgebraicDimLE 1 oval := by
  refine hasAlgebraicDimLE_iff.2 ⟨6, fun k hk ↦ ?_⟩
  have hle : polySpace oval k ≤ Submodule.span ℝ (gens k : Set (oval → ℝ)) := by
    intro f hf
    obtain ⟨p, hp, rfl⟩ := mem_polySpace_iff.1 hf
    rw [polyFun_eq_sum]
    refine sum_mem fun d hd ↦ Submodule.smul_mem _ _ ?_
    simp only [Fin.prod_univ_two]
    exact monomial_mem_span k _ _ (by simpa only [Fin.sum_univ_two] using sum_exponents_le hp hd)
  have hcard : (gens k).card ≤ 3 * (k + 1) := by
    classical
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have hdim : dimPoly oval k ≤ 3 * (k + 1) := by
    have : FiniteDimensional ℝ (Submodule.span ℝ (gens k : Set (oval → ℝ))) :=
      FiniteDimensional.span_finset ℝ (gens k)
    exact (Submodule.finrank_mono hle).trans ((finrank_span_finset_le_card _).trans hcard)
  have h6 : dimPoly oval k ≤ 6 * k := by omega
  rw [pow_one]
  exact_mod_cast h6

/-- The oval is not the zero set of a family of polynomials: a polynomial that vanishes on it
vanishes on the whole cubic. -/
theorem not_isAlgebraicSet_oval : ¬ IsAlgebraicSet oval := by
  rintro ⟨S, hS⟩
  set z : Rn 2 := !₂[2, √6] with hz
  have hz0 : z 0 = 2 := by simp [hz]
  have hz1 : z 1 = √6 := by simp [hz]
  have hzmem : z ∈ oval := by
    rw [hS]
    intro p hp
    obtain ⟨a, b, hab⟩ := exists_reduction p
    have hvan : ∀ t ∈ Ioo (-1 : ℝ) 0, a.eval t = 0 ∧ b.eval t = 0 := by
      intro t ht
      have hpos := cubic_pos ht.1 ht.2
      have key : ∀ y : ℝ, y ^ 2 = t ^ 3 - t → a.eval t + b.eval t * y = 0 := by
        intro y hy
        have hmem : (!₂[t, y] : Rn 2) ∈ oval := ⟨by simpa using hy, by simpa using ht.2.le⟩
        rw [hS] at hmem
        have h := hab ![t, y] (by simpa using hy)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
        rw [← h]
        exact hmem p hp
      have h1 := key (√(t ^ 3 - t)) (Real.sq_sqrt hpos.le)
      have h2 := key (-√(t ^ 3 - t)) (by rw [neg_sq, Real.sq_sqrt hpos.le])
      have ha : a.eval t = 0 := by linarith
      rw [ha, zero_add] at h1
      exact ⟨ha, (mul_eq_zero.1 h1).resolve_right (Real.sqrt_pos.2 hpos).ne'⟩
    have hinf : (Ioo (-1 : ℝ) 0).Infinite := Ioo_infinite (by norm_num)
    have ha : a = 0 := Polynomial.eq_zero_of_infinite_isRoot a
      (hinf.mono fun t ht ↦ (hvan t ht).1)
    have hb : b = 0 := Polynomial.eq_zero_of_infinite_isRoot b
      (hinf.mono fun t ht ↦ (hvan t ht).2)
    have h := hab (fun i ↦ z i) (by
      rw [hz0, hz1, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num)
    rw [h, ha, hb]
    simp
  have := hzmem.2
  rw [hz0] at this
  norm_num at this

end RealSampling
