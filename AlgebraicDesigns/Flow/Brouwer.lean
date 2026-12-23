/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.Defs
public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# A consequence of Brouwer's theorem

Theorem 2.7 of the paper (reference [10], Theorem 1.2.9), for an arbitrary bounded open set. If
`f` has no zero in `Ω`, an Urysohn function glues `f` with the identity outside `Ω` into a field
`g` without zeros, and Brouwer's theorem applied to `-r g / |g|` on a large ball gives a
contradiction. See `blueprint/M07_Flow.md`.
-/

open MeasureTheory Metric Set Filter Topology RealSampling
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

variable {n : ℕ}

/-- **Theorem 2.7.** If `⟨x, f(x)⟩ > 0` on the boundary of a bounded open set `Ω` that contains `0`,
the continuous map `f` has a zero in `Ω`. -/
theorem theorem2_7 {f : Rn n → Rn n} (hf : Continuous f) {Ω : Set (Rn n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (h0 : 0 ∈ Ω)
    (h : ∀ x ∈ frontier Ω, 0 < inner ℝ x (f x)) : ∃ x ∈ Ω, f x = 0 := by
  by_contra! hne
  set Z : Set (Rn n) := closure Ω ∩ {x | inner ℝ x (f x) ≤ 0}
  have hZc : IsClosed Z :=
    isClosed_closure.inter (isClosed_le (continuous_id.inner hf) continuous_const)
  have hZΩ : Z ⊆ Ω := by
    rintro x ⟨hx, hx0⟩
    by_contra hxΩ
    exact absurd (h x (hΩ.frontier_eq ▸ ⟨hx, hxΩ⟩)) (not_lt.2 hx0)
  obtain ⟨φ, hφ0, hφ1, hφ⟩ := exists_continuous_zero_one_of_isClosed hZc hΩ.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hZΩ)
  set g : Rn n → Rn n := fun x ↦ (1 - φ x) • f x + φ x • x with hg
  have hgc : Continuous g :=
    ((continuous_const.sub φ.continuous).smul hf).add (φ.continuous.smul continuous_id)
  have hgout : ∀ x ∉ Ω, g x = x := by
    intro x hx
    have : φ x = 1 := hφ1 hx
    simp [hg, this]
  have hg0 : ∀ x, g x ≠ 0 := by
    intro x hgx
    by_cases hxΩ : x ∈ Ω
    · by_cases hxZ : x ∈ Z
      · have : φ x = 0 := hφ0 hxZ
        exact hne x hxΩ (by simpa [hg, this] using hgx)
      · have hpos : 0 < inner ℝ x (f x) :=
          not_le.1 fun hle ↦ hxZ ⟨subset_closure hxΩ, hle⟩
        have hx0 : x ≠ 0 := by
          rintro rfl
          simp at hpos
        have hsq : 0 < inner ℝ x x := real_inner_self_pos.2 hx0
        have hi : inner ℝ x (g x) = (1 - φ x) * inner ℝ x (f x) + φ x * inner ℝ x x := by
          simp only [hg, inner_add_right, real_inner_smul_right]
        rw [hgx, inner_zero_right] at hi
        obtain ⟨h1, h2⟩ := hφ x
        rcases h2.lt_or_eq with hlt | heq
        · have := mul_pos (sub_pos.2 hlt) hpos
          have := mul_nonneg h1 hsq.le
          linarith
        · rw [heq] at hi
          linarith
    · rw [hgout x hxΩ] at hgx
      exact hxΩ (hgx ▸ h0)
  obtain ⟨r, hr, hΩr⟩ := hb.subset_ball_lt 0 0
  set k : Rn n → Rn n := fun x ↦ -((r / ‖g x‖) • g x) with hk
  have hkc : Continuous k :=
    ((continuous_const.div hgc.norm fun x ↦ norm_ne_zero_iff.2 (hg0 x)).smul hgc).neg
  have hkn : ∀ x, ‖k x‖ = r := by
    intro x
    have : ‖g x‖ ≠ 0 := norm_ne_zero_iff.2 (hg0 x)
    rw [hk, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ this]
  have hmaps : MapsTo k (closedBall 0 r) (closedBall 0 r) := fun x _ ↦
    mem_closedBall_zero_iff.2 (hkn x).le
  obtain ⟨y, hy⟩ := TauCeti.brouwerFixedPoint_closedBall (0 : Rn n) hr.le
    ⟨hmaps.restrict k _ _, hkc.continuousOn.mapsToRestrict hmaps⟩
  have hky : k y = y := congrArg Subtype.val hy
  have hyr : ‖(y : Rn n)‖ = r := by
    conv_lhs => rw [← hky]
    exact hkn y
  have hyΩ : (y : Rn n) ∉ Ω := fun hmem ↦
    (mem_ball_zero_iff.1 (hΩr hmem)).ne hyr
  have hneg : -(y : Rn n) = y := by
    simpa [hk, hgout _ hyΩ, hyr, div_self hr.ne'] using hky
  have h2y : (2 : ℝ) • (y : Rn n) = 0 := by
    rw [two_smul]
    nth_rw 1 [← hneg]
    exact neg_add_cancel _
  have hy0 : (y : Rn n) = 0 := (smul_eq_zero.1 h2y).resolve_left two_ne_zero
  exact hyΩ (by rwa [hy0])

end AlgebraicDesigns
