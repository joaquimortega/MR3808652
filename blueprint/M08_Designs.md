# M08 `Designs/*`
## `Designs/Basic`
`μ = normVol d M`. `IsL2Space (polySpace M t) μ` from `isL2Space_vol` and `exists_normVol_eq_smul`; `IsL2Space.mono` for `𝒫_t⁰`.
**`existsUnique_isKernel_meanZeroSpace`**: `exists_isKernel`, `IsKernel.unique`.
**`isDesign_iff_sum_kernel_eq_zero`.** `S = Σ_iK(x_i) ∈ 𝒫_t⁰`, `⟨f,S⟩ = Σ_if(x_i)` for `f ∈ 𝒫_t⁰`. (⇒) `Σf(x_i) = N∫f = 0`, so `⟨S,S⟩ = 0`, `S = 0` (`IsL2Space.integral_sq_pos`). (⇐) For `P` of degree `≤ t`, `f = P|_M - ∫P ∈ 𝒫_t⁰`; `0 = Σf(x_i) = ΣP(x_i) - N∫P`; divide by `N ≥ 1`.
**`IsDesign.dimPoly_le`.** The proof of the paper: `P, Q ∈ 𝒫_s` implies `PQ ∈ 𝒫_{2s}` (`mul_mem_polySpace`), so `∫PQ = (1/N)ΣP(x_i)Q(x_i)`. If `P(x_i) = 0` for all `i`, `∫P² = 0`, `P = 0`: the evaluation `𝒫_s → ℝ^N` is injective, `dim 𝒫_s ≤ N`. (SIMPLIFICATION: the determinants and the dual basis `Q_j` of the paper are not needed.) `M = ∅`: `𝒫_s = 0`.
**`proposition2_1`.** `s = ⌊t/2⌋`, `N ≥ binom(s+d,d) ≥ (s+1)^d/d! ≥ (t/2)^d/d!` (`choose_le_dimPoly`; `Nat.pow_le_choose`-type lemma or `add_one_pow_div_factorial_le_choose` in `RealSampling/Algebra/HilbertFunction`). `c = 1/(2^dd!)`.
**`IsDesign.tight`.** Evaluation `𝒫_s → ℝ^N` is injective between spaces of the same dimension, so it is surjective. For `f ∈ 𝒫_s`: `f(x_j) = ⟨f,K_{x_j}⟩ = (1/N)Σ_if(x_i)K(x_j,x_i)`. Choose `f` with `f(x_i) = δ_{il}`: `δ_{jl} = (1/N)K(x_j,x_l)`. `∫K(x_i,·)K(x_j,·) = K(x_i,x_j)` (reproducing property and symmetry `IsKernel.symm`). Independence: orthogonal nonzero vectors (`N ≥ 1` if there is an index); `N = dim` of them: they span (`LinearIndependent.span_eq_top_of_card_eq_finrank`, inside the submodule).
**`hasAlgebraicDimLE_of_isDesign`.** `hasAlgebraicDimLE_iff`: for `s ≥ 1`, `dim 𝒫_s ≤ N ≤ C(2s)^d = C2^ds^d` with `t = 2s`.
NOTEBOOK: the paper concludes that `M` is "cut out by a system of polynomial equations". This is false (`Examples/Hypersurface`, the oval); the right conclusion is that `M` is contained in an algebraic set of dimension `d`.
## `Designs/Main`: `theorem2_2`
`d = 0`: `M` is a point: each `x ∈ M` is isolated in `M` (in `IsSmoothSubmanifold 0 M`, `V ⊆ ℝ⁰` is a point, so `M ∩ U = {x}`), and `M` is connected (`IsPreconnected.subsingleton` of a discrete space). Any constant family is a design (`N ≥ 1`): `P` is constant on `M` and `μ_M` is a probability measure.
`d > 0`: `A` of `lemma3_3`. `N ≥ 1`, `N ≥ At^d`. `K` the kernel of `𝒫_t⁰`. Orthonormal basis `e_1..e_m` of `𝒫_t⁰` in `L²(μ)` (`IsL2Space.exists_isONB`), `f_v = Σ_jv_je_j` for `v ∈ ℝ^m` (continuous in `v` for the topology of `M → ℝ`). `F(v)_j = Σ_ie_j(x_i(f_v)) = ⟨e_j,Σ_iK_{x_i(f_v)}⟩`, continuous (`x` continuous, `e_j` continuous on `M`).
`Ω = {v : ∫|∇_Mf_v| < 1}`. `n(v) = ∫|∇_Mf_v|`, with a linear choice of the polynomials `P_v = Σv_jP_j`, `P_j|_M = e_j`; `∇_MP_v = Σv_j∇_MP_j` (the projection is linear). `n` is continuous (`|n(v)-n(w)| ≤ Σ_j|v_j-w_j|∫|∇_MP_j|`; `frontier Ω ⊆ {n = 1}`: `frontier_lt_subset_eq`), `n(sv) = |s|n(v)`, and `n(v) = 0` implies `v = 0`: `∇_MP_v = 0` everywhere (continuous, `μ` positive on open sets), so `f_v` is constant (`abs_polyFun_sub_le` with `B = 0`, `r = geodesicDist x y + 1`), and has mean zero. So `n ≥ c|v|`, `c > 0` (minimum on the unit sphere; for `m = 0` `Ω` is everything and its frontier is empty), `Ω` is open, bounded, contains `0`;
on `∂Ω`, `n(v) = 1` (continuity). There `⟨v,F(v)⟩ = Σ_if_v(x_i(f_v)) > 0` by `lemma3_3`. `theorem2_7`: `F(v) = 0` for some `v`. So `Σ_if(x_i) = 0` for all `f ∈ 𝒫_t⁰` (the `e_j` span), that is `Σ_iK_{x_i} = 0`, and by (1) the `x_i(f_v)` are a design.
**`exists_isDesign_of_dimPoly_le`**: `dimPoly M t ≥ binom(t+d,d) ≥ max(1, t^d/d!)` (`choose_le_dimPoly`, `RealSampling.add_one_pow_div_factorial_le_choose`); take `C' = max(1, d!C)`.

## Implementation notes
* SIMPLIFICATION (`IsDesign.tight`): with `(1/N)K(x_j, x_l) = δ_{jl}` the orthogonality is the reproducing property alone (symmetry of `K` is not needed), and linear independence follows by evaluation at the points `x_l`.
* `Designs/Basic` exports two helpers for `Designs/Main`: `isL2Space_meanZeroSpace` and `isDesign_of_sum_eq_zero` (if every `f ∈ 𝒫_t⁰` has `∑ᵢ f(xᵢ) = 0`, the points are a design); so `Main` does not go through `∑ᵢ K_{xᵢ} = 0`.
* `integral_mul_sum_kernel` (`Designs/Basic.lean`) is public: Lemma 3.3 uses it too.
* In the proof of Theorem 2.2 the continuity of the tangential gradient is
  `continuous_tangentialGradient` and its linearity is `tangentialGradientₗ`, so the polynomial
  representation of the gradient is not used there.
