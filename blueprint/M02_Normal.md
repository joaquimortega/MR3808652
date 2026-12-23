# M02 `Geometry/Normal`: tangential gradient and the determinants of Gram and Schmidt

**Gradient of a polynomial.** `(gradient (evalAt P) x) j = evalAt (pderiv j P) x` (shared lemma with M01; put it here, public, `gradient_evalAt_apply`; if M01 needs it first, copy it as private and tell the coordinator). So `⟨∇P(x), ∇Q(x)⟩ = evalAt (dotPoly (gradPoly P) (gradPoly Q)) x`.

**`tangentSpaceAt_eq`.** Take the graph chart `(P,g)` at `x` (`exists_graphChart`; `M` is compact). `tangentSpaceAt M x = range (Dg(0))` (`IsGraphChart.tangentSpaceAt_eq` in `RealSampling/Geometry/Charts`, public now, as are `hasFDerivAt`, `proj_fderiv`, `fderiv_mem_tangentConeAt`, `fderiv_eval`; dimension `d` since `P ∘ Dg(0) = id`, `proj_fderiv`). `p_i(g(u)) = 0` for `u` in the cube, so `⟨∇p_i(x), Dg(0)w⟩ = 0`: `range Dg(0) ≤ Nᗮ`, `N` the span of the gradients. `finrank Nᗮ = n - (n-d) = d`. Equality by dimension
(`Submodule.eq_of_le_of_finrank_le`). The proof of `eq_zero_of_inner_gradient` in `RealSampling/Tube/LocalComplexification` is a model.

**Properties of `u_i = gramSchmidtDet q i`** at a point `x` (write `v_b = ∇q_b(x)`, `u_i` for the value at `x`). The evaluation is a ring homomorphism, so it commutes with `det` (`RingHom.map_det`).
1. *`u_i ∈ span(v_0..v_i)` and `u_i = D_{i}·v_i + (combination of v_0..v_{i-1})`*, where `D_i = det(⟨v_b,v_a⟩)_{a,b<i}`: expand along the last row (`Matrix.det_succ_row` with `Fin.last i`): `u_i(j) = Σ_b (-1)^{i+b}·minor_b·v_b(j)`; the minor for `b = i` is `D_i` (`(-1)^{2i} = 1`).
2. *`⟨u_i, v_k⟩ = 0` for `k < i`*: `Σ_j u_i(j)v_k(j)` is, by linearity in the last row (`Matrix.det_updateRow_sum`/expansion of 1), the determinant with last row `⟨v_b, v_k⟩`, equal to row `k`: zero (`Matrix.det_zero_of_row_eq`).
3. *Orthogonality*: `⟨u_i, u_l⟩ = 0` for `l < i`, from 1 and 2.
4. *If `v_0..v_{e-1}` are independent, all `u_i ≠ 0` and `span(u_0..u_{e-1}) = span(v_0..v_{e-1})`*: `D_i ≠ 0`, because a Gram matrix of independent vectors is positive definite (`Matrix.PosDef`/`gram` in Mathlib: search `Matrix.gram`), so `u_i` is not in `span(v_0..v_{i-1})`. The `u_i` are `e` nonzero orthogonal vectors in a space of dimension `e`.
5. *If they are dependent, some `u_i = 0`*: otherwise `e` nonzero orthogonal vectors would be in `span(v)`, of dimension `< e`.

**`evalAt_tangentialPoly`.** `q = p ∘ σ`, `x ∈ M`, `U_i = |u_i|²`.
*Independent case*: `dim span(v) = e = n - d`, and `span(v) ≤ N`, so `span(u) = N`, the normal space. The orthogonal projection on `N` is `y ↦ Σ_i ⟨y,u_i⟩u_i/U_i` (orthogonal basis), so the projection of `∇P` on `Nᗮ = T_xM` is `∇P - Σ⟨∇P,u_i⟩u_i/U_i`, formula (7) (`Submodule.eq_starProjection_of_mem_of_inner_eq_zero`, or `starProjection` on the orthogonal complement `= id - …`). Multiply by `∏U_i`.
*Dependent case*: some `u_k = 0`. The left side: `∏U_i = 0`; in the sum the term `i = k` has the factor `u_k(j) = 0` and the terms `i ≠ k` have the factor `U_k = 0`. The right side has the factor `∏U_i = 0`.

**`exists_polynomial_gradient`.** `e = n - d` (`finrank_normal` at a point of `M ≠ ∅` gives `d ≤ n`). `W = Σ_σ ∏_iU_i^σ`, `V P j = Σ_σ tangentialPoly (p∘σ) P j`, sums over all `σ : Fin e → ι` (finite, `Fintype.ofFinite`). Identity: sum of `evalAt_tangentialPoly`. *`W > 0` on `M`*: every term is `≥ 0`; at `x ∈ M` choose among the gradients `∇p_i(x)` a basis of their span
(`exists_linearIndependent` for the family, `e` elements), this gives `σ` with `∏U_i > 0` by 4. *Linear in `P`*: `gradPoly` is linear and `dotPoly` bilinear. *Degree*: `deg(tangentialPoly q P j) ≤ deg P + k_σ`: `totalDegree_mul`, `totalDegree_finset_sum`, `totalDegree (pderiv j P) ≤ totalDegree P`; `k` = maximum over `σ`. The bound for `P = 0` is trivial.
NOTEBOOK (SIMPLIFICATION): the paper takes the supremum over the sets `I` of `n - d` indices, and compares it with the sum. The sum itself, `Σ_I v_I = (Σ_I∏|u_i^I|²)∇_M P`, is a vector of polynomials, so Corollary 3.2 is applied only once. All the maps `σ : {1..n-d} → {1..r}` are used instead of the subsets; the maps that are not injective contribute zero.

## Implementation notes
* `tangentSpaceAt_eq`: no graph chart. The tangent cones of the `p_i` give `T_xM ≤ N^⊥`, and a parametrization gives `d ≤ dim T_xM`.
* New public lemma `IsAlgebraicManifold.finrank_orthogonal_span_gradient` (`dim N^⊥ = d`).
* The dependent case of formula (7) splits on whether some `u_k` vanishes. `gradient_evalAt_apply` is here.
* `exists_polynomial_gradient`: the constant `k` of the degree bound is the sum over `σ` of the `k_σ`, not the maximum.
