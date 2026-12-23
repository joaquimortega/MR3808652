# M07 `Flow/*`: Theorem 2.7 and Lemma 3.3
## `Flow/Brouwer`: `theorem2_7`
Suppose `f ≠ 0` in `Ω`. On `∂Ω` also `f(x) ≠ 0`. The set `Z = {x ∈ closure Ω : ⟨x,f(x)⟩ ≤ 0}` is compact and disjoint from `∂Ω`, so `Z ⊆ Ω` (and `0 ∈ Z`). By Urysohn (`exists_continuous_zero_one_of_isClosed`) there is `φ : ℝⁿ → [0,1]` continuous, `φ = 0` on `Z`, `φ = 1` on `Ωᶜ`. `h(x) = (1-φ(x))f(x) + φ(x)x`. If `h(x) = 0`: `x ∉ Ω` gives `h(x) = x ≠ 0` (`0 ∈ Ω`); `x ∈ Z` gives `h = f ≠ 0`;
`x ∈ Ω \ Z`: `⟨x,h(x)⟩ = (1-φ)⟨x,f⟩ + φ|x|²` is `> 0`, since `⟨x,f(x)⟩ > 0` (so `x ≠ 0`). So `h` has no zero, and `h(x) = x` for `|x| ≥ r`, where `Ω ⊆ B(0,r)`, `r > 0`. The map `x ↦ -r h(x)/|h(x)|` of the closed ball of radius `r` to itself has a fixed point (`TauCeti.brouwerFixedPoint_closedBall`): `|x| = r`, so `h(x) = x` and `x = -x`, `x = 0`: contradiction.
## `Flow/Viability`
**`exists_integralCurve_of_tangent`.** 1. *Extension*: `F` extends to `F̃ : E → E` Lipschitz (`LipschitzOnWith.extend_finite_dimension`), and `F̂ = π∘F̃`, `π` the metric projection on the closed unit ball (`x ↦ x/max(1,|x|)`, `2`-Lipschitz is enough), so `F̂ = F` on `S`, `|F̂| ≤ 1`, `L'`-Lipschitz.
2. *Global solution*: `IsPicardLindelof` for the autonomous field on `[0,T]`, radius `a = T` (`L·T ≤ a - 0` with bound `1`): `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt` gives `γ` on `Icc 0 T`.
3. *`γ` stays in `S`* (Bony–Brezis). `δ(s) = infDist(γ(s),S)`, continuous, `δ(0) = 0`. Fix `s ∈ [0,T)`, `z ∈ S` with `|γ(s)-z| = δ(s)` (`IsClosed.exists_infDist_eq_dist`). For `h > 0`: `δ(s+h) ≤ |γ(s+h) - z - hF(z)| + infDist(z+hF(z),S)`, and `|γ(s+h)-z-hF(z)| ≤ |γ(s)-z| + h|F̂(γ(s))-F(z)| + o(h) ≤ δ(s) + hL'δ(s) + o(h)`. So the upper right Dini derivative of `δ` is `≤ L'δ(s)`, and
`le_gronwallBound_of_liminf_deriv_right_le` with `δ = 0`, `K = L'`, `ε = 0` gives `δ ≤ gronwallBound 0 L' 0 = 0`. `S` closed: `γ(s) ∈ S`. The derivative is `F̂(γ(s)) = F(γ(s))`, of norm `≤ 1`, so `γ` is `1`-Lipschitz on `[0,T]` (`Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le`).
**`dist_integralCurve_le`**: `dist_le_of_approx_trajectories_ODE_of_mem` with `v = F`, `s = S`, `f = γ`, `g = γ'`, `ε_f = 0`, `ε_g = ε`.
## `Flow/Moving`
**`exists_gradientFlow`.** For `f ∈ 𝒫_t⁰` let `s(f)` be a polynomial of degree `≤ t` with restriction `f`, linear in `f` (a linear right inverse of the restriction, `LinearMap.exists_rightInverse_of_surjective`). `H_f(x) = ∇_M s(f)(x)`, `x ∈ M`; by M02 it is `V(s(f))(x)/W(x)`.
1. *`∇_MP` depends only on `P|_M`*: `tangentialGradient_congr` (M03).
2. *Field*: `X_f(x) = H_f(x)/max(|H_f(x)|,ε)` on `M` (extended by `0`, as a function on `ℝⁿ`). `|X_f| ≤ 1`. The map `v ↦ v/max(|v|,ε)` is Lipschitz with constant `2/ε`: (`|v/m - v'/m'| ≤ |v-v'|/m + |v'||1/m-1/m'| ≤ |v-v'|/ε + |m-m'|/m`). `H_f` is Lipschitz on the compact `M`: polynomials are Lipschitz on bounded convex sets and `W ≥ w_0 > 0`.
   (SIMPLIFICATION: in the paper `U_ε` is smooth; `max(·,ε)` is enough, because Lipschitz fields have unique integral curves.)
3. *Tangency*: `X_f(x) ∈ T_xM = range Dg(0)`: `X_f(x) = Dg(0)w`, `g(hw) ∈ M` for small `h`, `|x + hX_f(x) - g(hw)| = o(h)`.
4. *Curves*: `exists_integralCurve_of_tangent` with `S = M`; `y f x s ∈ M`; for `s ∉ [0,T]` put `y f x s = x`.
5. *Continuity in `f`* at `f_0`: `sup_M|X_f-X_{f_0}| ≤ (2/ε)sup_M|H_f-H_{f_0}| ≤ C sup_M|V(s(f-f_0))| → 0` as `f → f_0`: `f ↦ s(f)` is linear on a finite-dimensional space and the values and coefficients are bounded by a norm (the coordinates in a basis of `𝒫_t⁰` are continuous for the topology of `M → ℝ`: a linear map from a finite-dimensional Hausdorff topological vector space is continuous, `LinearMap.continuous_of_finiteDimensional`).
   Then `dist_integralCurve_le` with the Lipschitz constant of `X_{f_0}`: `dist(y_f(s),y_{f_0}(s)) ≤ gronwallBound 0 L ε' s → 0` when `ε' → 0`.
6. *Derivative of `P` along the curve*: `d/ds P(y(s)) = ⟨∇P(y),X_f(y)⟩ = ⟨∇_MP(y),X_f(y)⟩` (as `X_f(y) ∈ T_yM`) `= |∇_MP|²/max(|∇_MP|,ε)`.
**`lemma3_3`.** `K` of `corollary2_6`, `c_1,c_2,N_0` of `proposition2_3`. `ε = 1/(2K)`. `c_2' = (6K²+4)c_2`, `A_1` the constant `A` of `corollary2_6` for `c_2'`. `A = max(A_1,N_0,1)`. `t = 0`: `𝒫_0⁰ = 0`, `∇_MP = 0`, so the hypothesis `∫ = 1` is false; take `x` constant (continuous). `t ≥ 1`: `N ≥ A ≥ N_0`; partition `R` with `R_i ⊆ B(z_i,ρ)`, `ρ = c_2N^{-1/d}`; `x_i = z_i` (`z_i ∈ R_i`, by the inner ball).
`s_0 = 6K²ρ`, `x_i(f) = y_f(z_i,s_0)` with `T = s_0`. Continuity: `continuous_pi`.
Let `∫|∇_MP| = 1`, `P|_M = f`. `P` has no bound for its degree: replace it by `s(f)`, of degree `≤ t`, with the same restriction and the same `∇_M` (`tangentialGradient_congr`).
1. *Start*: as in (5), `|(1/N)ΣP(z_i)| = |(1/N)Σ_i P(z_i) - ∫P| ≤ (1/N)Σ_i 2ρ|∇_MP(x_i')|` with `x_i'` at distance `≤ 3ρ` from `z_i` (`exists_sum_integral_sub_le`). `R_i' = R_i ∪ {x_i'}` is an area regular partition (`IsAreaRegularPartition.union_singleton`, `nullSingletonClass_normVol`), contained in `B(z_i,c_2'N^{-1/d})`: `corollary2_6` for `R'` gives `≤ 2ρK`.
2. *Speed*: for `s ∈ [0,s_0]`, `y_i(s)` is at geodesic distance `≤ s ≤ s_0` from `z_i` (`geodesicDist_le_of_lipschitzOnWith`), so `R_i'' = R_i ∪ {y_i(s)} ⊆ B(z_i,(6K²+1)ρ + …)`, and `corollary2_6` gives `(1/N)Σ|∇_MP(y_i(s))| ≥ 1/K`. As `v²/max(v,ε) ≥ v - ε` for `v ≥ 0`: `d/ds[(1/N)ΣP(y_i(s))] ≥ 1/K - ε = 1/(2K)`.
3. *Conclusion*: `(1/N)ΣP(x_i(f)) ≥ s_0/(2K) - 2ρK = 3Kρ - 2Kρ = Kρ > 0` (mean value inequality for the function of `s`: `image_le_of_deriv…`, `Convex.mul_sub_le_image_sub_of_le_deriv` or the version with `HasDerivWithinAt`).
4. *Kernel*: `∫P·Σ_iK(x_i(f),·) = Σ_iP(x_i(f))` from the reproducing property (`IsKernel.reproducing`, after exchanging sum and integral; `polyFun M P = f ∈ 𝒫_t⁰`, integrability by continuity on the compact `M`).
NOTEBOOK: the paper removes from `R_i` the points `x_j'` (then `R_i'` is not closed and the ball `B(c_1')` must avoid them). It is enough to add `x_i'` to `R_i`. Also, `A` must be the constant of Corollary 2.6 for `c_2'`, which depends on `K_M`; this is possible because `K_M` does not depend on `c_2`.

## Implementation notes

* `Flow/Viability.lean` works in a finite-dimensional normed space; no inner product is needed.
* SIMPLIFICATION: the extension of the field to the whole space and the field
  `∇_M P / max(|∇_M P|, ε)` use the same two lemmas on `v ↦ v / max(|v|, ε)`
  (`norm_inv_max_smul_le_one`, `norm_inv_max_smul_sub_le`).
* The reproducing identity in Lemma 3.3 is `integral_mul_sum_kernel` of `Designs/Basic.lean`.
