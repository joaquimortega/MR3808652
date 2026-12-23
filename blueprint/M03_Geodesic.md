# M03 `Geometry/Geodesic`, `Geometry/Volume`

`ℓ(γ) = eVariationOn γ (Icc 0 1)`. The curves are continuous on `[0,1]`, with values in `M`.
**`geodesicDist_self`**: constant curve, `eVariationOn.constant_on`. **`geodesicDist_comm`**: `γ(1-s)`, `eVariationOn.comp_eq_of_antitoneOn` (the infima are equal by a bijection, or `le_antisymm`).
**Lower bound**: `|x-y| ≤ ℓ(γ)` (`eVariationOn.edist_le`), so `edist x y ≤ ⨅ ℓ`; after `toReal` one needs that the infimum is finite.
**`exists_geodesicDist_le`**. Work with the infimum `D(x,y) ∈ [0,∞]` first.
1. *Local*: `ρ` of `exists_graphChart`. If `|x-y| ≤ ρ`, `y = g_x(u)`, `u = P(y-x)`, `|u| ≤ |y-x|`; the curve `s ↦ g_x(su)` is in `M` (the cube is convex), `2|u|`-Lipschitz, so `D(x,y) ≤ 2|x-y|` (`LipschitzOnWith.comp_eVariationOn_le` with the identity, or `eVariationOn` of a Lipschitz curve).
2. *Triangle inequality for `D`*: concatenate `γ_1(2s)`, `γ_2(2s-1)`; `eVariationOn.Icc_add_Icc` (or `eVariationOn.union`) and the change of variables `eVariationOn.comp_eq_of_monotoneOn`.
3. *`D < ∞`*: `{y ∈ M : D(x,y) < ∞}` is open and closed in `M` by 1 and 2, contains `x`, and `M` is connected. *Uniform bound*: cover `M` with finitely many balls `B(a_i, ρ/2)`, `D(x,y) ≤ 2ρ + max_{i,j}D(a_i,a_j) =: D_0`.
4. If `|x-y| > ρ`: `D ≤ D_0 ≤ (D_0/ρ)|x-y|`. `C = max(2, D_0/ρ)`.
**`geodesicDist_triangle`**: from 2 and finiteness.
**`geodesicDist_le_of_lipschitzOnWith`**: `γ̃(τ) = γ(sτ)`, `s`-Lipschitz on `[0,1]`: `ℓ ≤ s`.
**`abs_polyFun_sub_le`** (mean value inequality; in the paper it is the second line of (5)).
1. *Infinitesimal version*: for `x ∈ M`, `η > 0` there is `δ > 0` with `|P(y) - P(z)| ≤ (|∇_MP(x)| + η)|y - z|` for `y,z ∈ M ∩ B(x,δ)`. Proof: `P` is `C¹`, so strictly differentiable at `x`: `P(y) - P(z) = ⟨∇P(x), y-z⟩ + o(|y-z|)`. With the chart at `x`, `y = g(u)`, `z = g(v)`, `y - z = Dg(0)(u-v) + o(|u-v|)`, `|u-v| ≤ |y-z|`, and `Dg(0)(u-v) ∈ T_xM`: `⟨∇P(x), Dg(0)w⟩ = ⟨∇_MP(x), Dg(0)w⟩`. So `P(y)-P(z) = ⟨∇_MP(x), y-z⟩ + o(|y-z|)`.
2. Let `y ∈ geodesicBall x r`, `η > 0`; choose a curve `γ` from `x` to `y` with `ℓ(γ) < min(r, geodesicDist x y + η)`. All its points are in `geodesicBall x r`: the piece `γ|[0,s]` has length `≤ ℓ(γ) < r` (reparametrize). For each `s` the point `γ(s)` has `δ_s` by 1; by the Lebesgue number lemma on the compact `[0,1]` and the continuity of `γ`, there is a partition `0=s_0<…<s_k=1` such that `γ(s_j), γ(s_{j+1})` are in one ball `B(γ(s'),δ_{s'})`. So
   `|P(x)-P(y)| ≤ Σ_j(B+η)|γ(s_{j+1})-γ(s_j)| ≤ (B+η)ℓ(γ) ≤ (B+η)(geodesicDist x y+η)` (`eVariationOn.sum_le`). Let `η → 0`. (`B ≥ 0` because `x` is in the ball: `r > 0`.)
**`tangentialGradient_congr`**: `(P-Q)∘g = 0` on the cube at each `x`, so `D((P-Q)∘g)(0) = 0` and `∇_M(P-Q)(x) = 0` by `IsGraphChart.norm_tangentialGradient_le`; `tangentialGradient` is linear in `P`.
The lemmas on `Dg` (`tangentSpaceAt_eq`, `hasFDerivAt`, `proj_fderiv`, `fderiv_eval`) are in `RealSampling/Geometry/Charts`.
NOTEBOOK: in (5) the inequality `|∇_MP(x_i')| ≥ |∇_MP|` is needed on a geodesic between points of `R_i`, not only on `R_i`. The maximum on the ball that contains `R_i` is enough if its radius is below the convexity radius; we take a ball three times larger, and convexity is not needed.

## Volume
`isFiniteMeasure_vol`, `isOpenPosMeasure_vol`, `exists_vol_ball_le`, `exists_le_vol_ball` are in `RealSampling/Geometry/Volume`. `0 < vol M < ∞` (nonempty open set `univ`), `κ = (vol univ)⁻¹`. All the statements are immediate. The two balls of `exists_normVol_ball` are for the distance of `ℝⁿ`. `nullSingletonClass_normVol` and `IsAreaRegularPartition.union_singleton` are proved in the scaffold.

## Implementation notes
* The infimum `D` is the private `pathDist`; `geodesicDist` is its real part.
* SIMPLIFICATION: `tangentialGradient_congr` compares the differentials of `P ∘ g` and `Q ∘ g` in
  the chart directly, without linearity of `tangentialGradient` or
  `IsGraphChart.norm_tangentialGradient_le`.
* The uniform bound in step 3 uses balls of radius `ρ` and `D₀ = 4ρ + Σ_{i,j} D(a_i, a_j)`.
* The paper's convexity radius is not needed: `abs_polyFun_sub_le` asks for the bound on the whole
  geodesic ball.
