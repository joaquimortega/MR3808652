# M06 `MZ/Basic`: Theorem 2.4, Corollaries 3.2 and 2.6
**`exists_sum_gradient_le`** (the bound of (5)). `t ≥ t_0` (of `lemma3_1`), `B_i = X ∩ closedBall(toCn(x_i),1/t)`. All integrals of `|P|` in `[0,∞]`.
1. `Σ_i‖∇_MP(x_i)‖ ≤ Ct^{2d+1}Σ_i∫_{B_i}|P|dμ_X`.
2. *Bounded overlap*: `Σ_i∫_{B_i}|P| = ∫_X(Σ_i1_{B_i})|P| ≤ m∫_{U(1/t)}|P|`, `m = max_z#{i : z ∈ B_i}` (`B_i ⊆ U(1/t)`, `lintegral_finsetSum`). Let `z ∈ ∩_{i∈I}B_i`, `I ≠ ∅`, `i_0 ∈ I`. For `i ∈ I`: `|x_i - x_{i_0}| ≤ 2/t`, and `R_i ⊆ closedBall(x_i,1/t)` (geodesic distance `≥` distance), so `R_i ⊆ closedBall(x_{i_0},3/t)`. The sets `R_i` have measure `1/N` and null intersections, so `|I|/N = μ_M(∪_IR_i) ≤ b(3/t)^d`
   (`measure_biUnion_finset₀`, with `AEDisjoint`), `m ≤ b3^dNt^{-d}`. (The paper uses the disjoint inner balls of the `R_i`; the measure of `R_i` is enough. SIMPLIFICATION.)
3. `lemma3_1`: `∫_{U(1/t)}|P| ≤ C't^{-d}∫_M|P|`. Product: `(1/N)Σ_i ≤ C·b3^dC'·t^{2d+1}·t^{-d}·t^{-d}∫|P| = C''t∫|P|`.
**`exists_sum_integral_sub_le`** is the estimate `|∫_{R_i}(P(x_i)-P)| ≤ ∫_{R_i}|P(x_i)-P| ≤ (1/N)2r‖∇_MP(x_i')‖` explained in the next proof; it holds for all `r` (if some `R_i ≠ ∅`, `r > 0`; `N = 0` is trivial or impossible).
**`theorem2_4`.** `C, t_0` of the previous lemma. *Large `t ≥ t_0`*: `r = c_2N^{-1/d}`. If `A ≥ (4c_2)^d` and `N ≥ At^d`, `N^{-1/d} ≤ A^{-1/d}/t`, so `4r ≤ 1/t` (`Real.rpow` algebra: put it in one lemma: `c·N^{-1/d} ≤ 1/t ↔ (c t)^d ≤ N`). `R_i ⊆ geodesicBall(y_i,r)`. For each `i` let `x_i'` be a point of the closed set `{z : geodesicDist y_i z ≤ 3r}` where `‖∇_MP‖` is maximal
(compact: `geodesicDist` is continuous in `z` because `|D(y,z)-D(y,z')| ≤ D(z,z') ≤ C|z-z'|`; `continuous_tangentialGradient`). For `y ∈ R_i`: `geodesicDist(x_i,y) < 2r`, and the geodesic ball of centre `x_i` and radius `2r` is in the ball of centre `y_i` and radius `3r`: `| |P(x_i)| - |P(y)| | ≤ |P(x_i)-P(y)| ≤ 2r‖∇_MP(x_i')‖` (`abs_polyFun_sub_le`). Also `geodesicDist(x_i',y) ≤ 4r ≤ 1/t` for `y ∈ R_i`.
 `|(1/N)Σ|P(x_i)| - ∫|P|| = |Σ_i∫_{R_i}(|P(x_i)|-|P|)dμ_M| ≤ Σ_i(1/N)2r‖∇_MP(x_i')‖ ≤ 2rCt∫|P|` (the integral on `M` is the sum over the `R_i`: `integral_iUnion_ae`, null measurable sets and `AEDisjoint`, with `iUnion_eq`). If moreover `A ≥ (4Cc_2)^d` this is `≤ ½∫|P|`. ✓
 *Small `t`*: for `1 ≤ t < t_0`, `P` has degree `≤ t_0` and `N ≥ At^d ≥ A` ; take `A = A_0t_0^d`, `A_0` the constant for large degrees: `N ≥ A_0t_0^d`, apply the case `t_0`. For `t = 0`: `P` is a constant `c` and `N ≥ 1` (else `M = ∅`): `½|c| ≤ |c| ≤ (3/2)|c|`, `μ_M` is a probability measure.
**`corollary3_2`.** `A = A_{2.4}(1+k)^d`: for `t ≥ 1`, `(t+k)^d ≤ (1+k)^dt^d`. `|Q| ≤ Σ_j|Q_j| ≤ √m|Q|` (Cauchy–Schwarz). Upper: `(1/N)Σ_i|Q(x_i)| ≤ Σ_j(1/N)Σ_i|Q_j(x_i)| ≤ (3/2)Σ_j∫|Q_j| ≤ (3/2)√m∫|Q|`. Lower: `∫|Q| ≤ Σ_j∫|Q_j| ≤ 2Σ_j(1/N)Σ_i|Q_j(x_i)| ≤ 2√m(1/N)Σ_i|Q(x_i)|`.
**`corollary3_2_of_le`.** `m ≤ 2d`: `2√m ≤ 2√2√d ≤ 3√d`, `(3/2)√m ≤ (3/√2)√d ≤ 3√d`; the integrals are `≥ 0`. (`m = 0`: `Q = 0`.)
NOTEBOOK: the paper needs `m = n` in Corollary 2.6, and `n` can be larger than `2d` (a curve in `ℝ³`); so Corollary 3.2 must be stated for all `m`, with `√m` in the constant, and in Corollary 2.6 `√d` must be `√n`. For `t = 0`, `k ≥ 1` the corollary is false (all `N` would be allowed).
**`corollary2_6`.** `k, W, V` of `exists_polynomial_gradient`; `0 < w_0 ≤ W ≤ w_1` on the compact `M`. `polyVec M (V P)(x) = W(x)∇_MP(x)`, of degree `≤ t + k`. `corollary3_2` with `m = n`: with `K = max(2√n, (3/2)√n)·w_1/w_0` (plus `1`, to have `K > 0` for `n = 0`; `d > 0` gives `n > 0`):
`(1/N)Σ|∇_MP(x_i)| ≤ w_0^{-1}(1/N)Σ|V| ≤ w_0^{-1}(3/2)√n∫|V| ≤ K∫|∇_MP|`, and the same for the other one. `K` does not depend on `c_2`; `A` does. For `t = 0`: `P` is constant, `∇_MP = 0`.

## Implementation notes

* `Continuous (polyFun M P)` is `RealSampling.continuous_polyFun`.
* `MZ/Basic.lean` has public helpers used by the later modules: `integrable_normVol_of_continuous`
  (a continuous function is integrable for `μ_M`), the linear map `tangentialGradientₗ` and
  `tangentialGradient_C`.
