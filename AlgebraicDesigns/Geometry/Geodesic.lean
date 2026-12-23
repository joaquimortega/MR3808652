/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.Defs
public import RealSampling.Geometry.Volume

/-!
# The geodesic distance

On a compact connected submanifold the geodesic distance is finite and comparable to the distance
of `ℝⁿ`, and a polynomial satisfies the mean value inequality with its tangential gradient along
the curves of `M`. See `blueprint/M03_Geodesic.md`.
-/

open MeasureTheory Metric Set Filter Topology RealSampling
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

variable {n d : ℕ} {M : Set (Rn n)}

/-- The geodesic distance is comparable to the distance of `ℝⁿ`. -/
theorem exists_geodesicDist_le (hM : IsCompact M) (hc : IsConnected M)
    (hs : IsSmoothSubmanifold d M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : M, dist x y ≤ geodesicDist M x y ∧
      geodesicDist M x y ≤ C * dist x y := by
  sorry

/-- The tangential gradient of a polynomial depends only on its restriction to `M`. -/
theorem tangentialGradient_congr (hM : IsCompact M) (hs : IsSmoothSubmanifold d M)
    {P Q : MvPolynomial (Fin n) ℝ} (h : polyFun M P = polyFun M Q) :
    tangentialGradient M P = tangentialGradient M Q := by
  sorry

/-- The geodesic distance of a point to itself is zero. -/
theorem geodesicDist_self (x : M) : geodesicDist M x x = 0 := by
  have : (⨅ (γ : ℝ → Rn n) (_ : ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) M ∧ γ 0 = x ∧
      γ 1 = x), eVariationOn γ (Icc 0 1)) = 0 :=
    le_antisymm (iInf₂_le_of_le (fun _ ↦ (x : Rn n))
      ⟨continuousOn_const, fun _ _ ↦ x.property, rfl, rfl⟩
      (eVariationOn.constant_on (by rintro a ⟨_, _, h⟩ b ⟨_, _, h'⟩; exact h.symm.trans h')).le)
      bot_le
  rw [geodesicDist, this, ENNReal.toReal_zero]

/-- The geodesic distance is symmetric. -/
theorem geodesicDist_comm (x y : M) : geodesicDist M x y = geodesicDist M y x := by
  sorry

/-- The triangle inequality for the geodesic distance. -/
theorem geodesicDist_triangle (hM : IsCompact M) (hc : IsConnected M)
    (hs : IsSmoothSubmanifold d M) (x y z : M) :
    geodesicDist M x z ≤ geodesicDist M x y + geodesicDist M y z := by
  sorry

/-- The end points of a curve of `M` with speed at most `1`, defined in `[0, s]`, are at geodesic
distance at most `s`. -/
theorem geodesicDist_le_of_lipschitzOnWith {s : ℝ} (hs : 0 ≤ s) {γ : ℝ → Rn n}
    (hγ : LipschitzOnWith 1 γ (Icc 0 s)) (hγM : MapsTo γ (Icc 0 s) M) {x y : M} (hx : γ 0 = x)
    (hy : γ s = y) : geodesicDist M x y ≤ s := by
  sorry

/-- **Mean value inequality**: if `|∇_M P| ≤ B` in the geodesic ball of centre `x` and radius
`r`, then `|P(x) - P(y)| ≤ B d(x, y)` in this ball. -/
theorem abs_polyFun_sub_le (hM : IsCompact M) (hc : IsConnected M) (hs : IsSmoothSubmanifold d M)
    (P : MvPolynomial (Fin n) ℝ) {x y : M} {r B : ℝ} (hy : y ∈ geodesicBall x r)
    (hB : ∀ z ∈ geodesicBall x r, ‖tangentialGradient M P z‖ ≤ B) :
    |polyFun M P x - polyFun M P y| ≤ B * geodesicDist M x y := by
  sorry

end AlgebraicDesigns
