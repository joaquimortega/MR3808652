# Notebook: U. Etayo, J. Marzo, J. Ortega-Cerdà, *Asymptotically optimal designs on compact algebraic manifolds*

Pages are those of the printed version (Monatsh. Math. 186 (2018), 235–248), which is the authoritative source. The main theorem (Theorem 2.2) is correct. The names in parentheses are those of the Lean declarations.

## 1. Mistakes, gaps and points that need a precision

1. **Section 2: the dimension of `𝒫_t`.** `dim 𝒫_t = deg(M) t^d + O(t^{d-1})` lacks a factor: it is `deg(M) t^d / d! + O(t^{d-1})` (for the circle, `2t+1`; for the sphere `S²`, `(t+1)²`, and its degree is `2`). Only the order of growth is used. (`IsAlgebraicManifold.exists_degree`.)
2. **Remark after Theorem 2.2: the converse.** If a smooth compact submanifold has `t`-designs with `O(t^d)` points, it need not be "cut out by a system of polynomial equations". The bounded component of `y² = x³ - x` has designs with `O(t)` points, and every polynomial that vanishes on it vanishes on the whole cubic (`exists_isDesign_oval`).
   *Fix*: `M` is contained in an algebraic set of the same dimension (`hasAlgebraicDimLE_of_isDesign`). For the same reason Theorem 2.2 is proved for sets `M` on which the polynomials `p_i` vanish and their gradients span the normal space, without asking that `M` is the set of all the common zeros.
3. **Lemma 3.1: large `t`.** For small `t` the neighbourhood of radius `1/t` of `M` in `X` can meet other components of `X`, and the lemma is false. Example: `p₁ = z(z² + ε²)`, `p₂ = x² + y² - 1` in `ℝ³`, `0 < ε < 1`: `M` is a circle in the plane `z = 0` and `X` contains also the points with `z = ±iε`; for `P = z` and `t < 1/ε` the left side is positive and the right side is zero.
   It fails also when `X` is smooth of pure dimension `d`: `p = q(q² + ε²)`, `q = x² + y² - 1`, in the plane, `P = q`, `t = 2`, `ε` small.
   *Fix*: the lemma holds for `t ≥ t₀(M)` (`lemma3_1`), and this is enough: Theorem 2.4 for `t < t₀` follows from the case `t₀`, with a larger `A`.
4. **Corollary 3.2: the number of components.** It is stated for vectors with `m ≤ 2d` components, and it is applied to `∇_M P`, which has `n` components; `n > 2d` is possible (a curve in `ℝ³`). *Fix*: for all `m`, with the constants `1/(2√m)` and `(3/2)√m`; `A` does not depend on `m` (`corollary3_2`). The statement of Corollary 2.6 is not affected, since `C_M` can absorb the factor `√(n/d)`. Also `t ≥ 1` is needed if `k ≥ 1`: for `t = 0` the condition `N ≥ A t^d` is empty.
5. **Theorem 2.4, (5): the points `x_i'`.** The inequality `|∇_M P(x_i')| ≥ |∇_M P(x)|` is needed for the points `x` of a geodesic between two points of `R_i`, not only for `x ∈ R_i`. It is enough to take the maximum on the ball that contains `R_i` if its radius is less than the convexity radius (`A` large). We take a ball with a radius three times larger, and convexity is not needed (`exists_sum_integral_sub_le`).
6. **Lemma 3.3: the order of the constants.** Corollary 2.6 is applied to modified partitions, whose constant `c₂'` depends on `K_M`, because the points move a distance `3K_M²‖R‖`. So `A` must be the constant for `c₂'`, not the one for the partition (2). This is not circular because `K_M` does not depend on `c₂` (`corollary2_6`: first `K`, then `c₂`, then `A`).
7. **Lemma 3.3: the modified partition.** `R_i' = (R_i ∖ ∪{x_j'}) ∪ {x_i'}` is not closed, and it need not contain the inner ball if some `x_j'` is in it. *Fix*: `R_i' = R_i ∪ {x_i'}`; the sets may have more common points, but the intersections are still null.
8. **The case `d = 0`.** Proposition 2.3 is false for a point; `d ≥ 1` is needed. Theorem 2.2 is true also for `d = 0`.
9. **The hypothesis on the normal space** (a comment, not a mistake). The paper assumes that `M` is smooth of dimension `d`. This does not follow from the rank condition: for `y = 0`, `y + x² = 0` in the plane the rank is `1` at the only point, `(0,0)`. So it is a separate field of `IsAlgebraicManifold`.
10. **Misprints.** In the Grassmannian example `t^{2k(nk)}` and `t^{k(nk)}` must be `t^{2k(n-k)}` and `t^{k(n-k)}`; "algrebraic" in the keywords.

## 2. What is proved in another way, and why

1. **Proposition 2.3** is quoted from Gigante and Leopardi [18]. We give a direct proof: cells of a maximal separated set, an integer flow on the graph of neighbours that corrects the measures of the cells, and slices by a linear function with null level sets (`exists_partition_of_ahlfors`).
2. **Lemma 3.1** is quoted from [5]; its proof is adapted from the formalization of that paper (MR3805019), for the common zeros of the given `p_i`.
3. **The examples.** The paper says that its results apply to Grassmannians and ellipses. We prove that they satisfy the hypotheses (`isAlgebraicManifold_grassmannian`, `isAlgebraicManifold_ellipsoid`).

## 3. Simplifications

1. **Proposition 2.1.** The evaluation of `𝒫_s` at the points of a `2s`-design is injective, because `∫P² = (1/N)∑P(x_i)²`; so `dim 𝒫_s ≤ N` without determinants (`IsDesign.dimPoly_le`).
2. **Theorem 2.4.** The number of balls that contain a point is bounded with `μ_M(R_i) = 1/N`; the inner balls of the partition are not used.
3. **Corollary 2.6.** Instead of the supremum over the sets `I` of `n - d` indices one can add over them: `∑_I v_I = (∑_I ∏ᵢ|uᵢ|²) ∇_M P` is one vector of polynomials (`IsAlgebraicManifold.exists_polynomial_gradient`).
4. **Lemma 3.3.** `U_ε(s) = max(s, ε)` is enough: Lipschitz fields have unique integral curves that depend continuously on the field.
5. **Remark on tight designs.** If a `2s`-design has `N = dim 𝒫_s` points, the evaluation at them is a bijection of `𝒫_s` onto `ℝ^N`; this gives `K_s(x_i, x_j) = N δ_{ij}`, and the orthogonality of the kernels is the reproducing property (`IsDesign.tight`).
