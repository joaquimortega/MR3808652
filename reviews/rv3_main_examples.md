# rv3: Defs, M06, M08, M09, M10, NOTEBOOK, coverage of the paper

Read: the whole PDF (pages 2, 4, 10 also as images), the two `Defs.lean`, the Lean files of M06, M08, M09, M10, these blueprints, and M07 where it uses M06. M01, M02, M03 only for interfaces; M04, M05 not refereed.
Checked in Lean (`scratch/rv3_main.lean`): `grassmannian = zeroSet grassmannianPoly`, `ellipsoid = zeroSet ellipsoidPoly`, `sphere = ellipsoid 1` (all three proved, so the precedence of `∑ … - …` is right), no partition with `N = 0`, and the type of the lemma of finding 1.
Checked numerically: `dimPoly_sphere` for `d ≤ 3`, `s ≤ 4`; the rank `m² - k(m-k)` for all `0 ≤ k ≤ m ≤ 5`; the constants of Corollary 3.2; the chart of finding 4; the identity in the odd bound (`d = 1`, `s ≤ 4`).

## Verdicts
| Module | Statements | Written proofs |
|---|---|---|
| `Defs.lean` | correct, faithful | - |
| M06 | correct; one lemma is missing (1) | correct |
| M08 | correct | correct, small additions (5, 6) |
| M09 | correct | correct, small additions (7, 8) |
| M10 | correct, all degenerate cases included | correct; a much shorter chart is proposed (4) |
| NOTEBOOK | items 1, 2, 7, 8, 9 of Section 1 right | items 3, 4, 5, 6 must be reworded (2, 3, 9, 10) |

No blocker. Major: 1, 2.

## Findings
1. **major** (interface M06/M07). `blueprint/M06_MZ.md` says "record in a separate lemma … M07 uses it", but there is no such declaration in `MZ/Basic.lean`; M07 (step 1 of `lemma3_3`) cannot be written without it. Add to `MZ/Basic.lean` (it elaborates; true for every `r > 0`, with the proof of M06):
```lean
theorem exists_abs_average_sub_integral_le (hM : IsCompact M) (hc : IsConnected M)
    (hs : IsSmoothSubmanifold d M) {N : ℕ} {R : Fin N → Set M}
    (hR : IsAreaRegularPartition d M R) {r : ℝ} (hr : 0 < r) {z : Fin N → M}
    (hz : ∀ i, R i ⊆ geodesicBall (z i) r) {x : Fin N → M} (hx : ∀ i, x i ∈ R i)
    (P : MvPolynomial (Fin n) ℝ) :
    ∃ x' : Fin N → M, (∀ i, geodesicDist M (z i) (x' i) ≤ 3 * r) ∧
      |(N : ℝ)⁻¹ * ∑ i, polyFun M P (x i) - ∫ y, polyFun M P y ∂normVol d M| ≤
        2 * r * ((N : ℝ)⁻¹ * ∑ i, ‖tangentialGradient M P (x' i)‖) ∧
      |(N : ℝ)⁻¹ * ∑ i, |polyFun M P (x i)| - ∫ y, |polyFun M P y| ∂normVol d M| ≤
        2 * r * ((N : ℝ)⁻¹ * ∑ i, ‖tangentialGradient M P (x' i)‖)
```
2. **major** (NOTEBOOK 1.6, accuracy about the paper). "A geodesic between two points of `R_i` can leave `R_i`, and also the ball that contains `R_i`" is not a mistake of the paper as written. The paper says that `x_i'` can be taken in the ball `B(ac₂t⁻¹)`, and in Lemma 3.3 it is the maximum on the ball. Geodesic balls of a compact manifold with radius below the convexity radius are geodesically convex (Whitehead), and the radius is as small as we want if `A` is large. What is true: with `|∇_M P(x_i')| ≥ |∇_M P(x)|` only for `x ∈ R_i`, (5) is not justified; one must take the maximum on the ball.
   *Proposed text*: "The inequality `|∇_M P(x_i')| ≥ |∇_M P(x)|` is needed on a geodesic between two points of `R_i`, not only on `R_i`. It is enough to take the maximum on the ball that contains `R_i` if its radius is less than the convexity radius (`A` large). We take a ball with a radius three times larger, and convexity is not needed." The last NOTEBOOK line of M03 ("or over the ball that contains `R_i`, is not enough") needs the same change.
3. **minor** (NOTEBOOK 1.4). (a) The claim on Lemma 3.1 is right, and an explicit example is better than "can meet": `p₁ = z(z² + ε²)`, `p₂ = x² + y² - 1` in `ℝ³`, `0 < ε < 1`. `M` is the unit circle in `z = 0`, the gradients have rank 2 on `M`, and `X` contains `(circle) × {± iε}`. For `P = z` and `1 ≤ t < 1/ε` the left side is positive and the right side is `0`: no constant `C` is possible.
   (b) Cauchy's inequality does *not* need large `t`. If it holds for `t₀` and `1 ≤ t < t₀`, then `deg P ≤ t₀`, `B_X(x,1/t₀) ⊆ B_X(x,1/t)` and `t₀^{2d+1} ≤ t₀^{2d+1}t^{2d+1}`. Delete "and Cauchy's inequality" from the item; `exists_cauchy` can be stated for all `t ≥ 1` (optional; for the referee of M05).
4. **minor, simplification** (M10, step 5 and 6). The block charts in `Fin m` (`A₁₁`, `A₂₁`, casts) and the transport from `E_k` are not needed. For any `A ∈ G` let `H_A = {B : B = (1-A)BA}`. For `B ∈ H_A` put `J = A + B`, `S = 1 + BᵀB`, `g(B) = J S⁻¹ Jᵀ`.
   - `AB = 0`, so `JᵀJ = A + BᵀB = SA = AS`; hence `g(B)² = g(B)`, `g(B)ᵀ = g(B)`, `tr g(B) = tr(S⁻¹SA) = k`.
   - `U = {X : det(AXA + 1 - A) ≠ 0}`, `h(X) = (1-A)XA(AXA + 1 - A)⁻¹`; `h(g(B)) = B`, `g(0) = A`, `A ∈ U`.
   - *Image*: let `X ∈ G ∩ U`, `T = AXA + 1 - A`, `B = h(X)`. Then `JT = XA`, so `XJ = J` and `X g(B) = g(B) = g(B) X`. So `X - g(B)` is symmetric and idempotent with trace `0`; the sum of the squares of its entries is its trace, so `X = g(B)`. No ranks, no ranges.
   - *Dimension*: `B ↦ (1-A)BA` is idempotent, with trace `tr(1-A)·tr(A) = (m-k)k`; use `LinearMap.IsProj.trace`. Choose a linear isomorphism of `H_A` with `ℝ^d`.
   - *Step 6*: `H ↦ (1-A)HA` is a bijection of `T = {H = Hᵀ : AH + HA = H}` with `H_A`, inverse `B ↦ B + Bᵀ` (`AHA = 0`, `(1-A)H(1-A) = 0`). Same dimension count.
   The formulas for `g`, `h` and `g(h(X)) = X` were tested numerically for `m ≤ 6`. The normal form 3 is then used only for the connectedness. There, instead of the spectral theorem: two elements of `G` have ranges of the same dimension `k` (trace), and an isometry between the ranges extends to `ℝᵐ` (`LinearIsometry.extend`), so `C = OAOᵀ`.
   If the text of M10 is kept, a lemma "`IsSmoothSubmanifold` is preserved by a linear isomorphism of `ℝⁿ`" must be added to the skeleton: step 5 uses it and it is not in `RealSampling`.
5. **minor** (M08, `theorem2_2`). Say how `n(v)` is continuous (`|n(v) - n(w)| ≤ Σ_j|v_j - w_j|∫|∇_MP_j|`) and that `frontier Ω ⊆ {n = 1}` is `frontier_lt_subset_eq`. For `m = 0` `theorem2_7` applies directly (`Ω = univ`, empty frontier), so no separate case. In "`n(v) = 0 ⇒ f_v` constant" use `r = geodesicDist x y + 1`. The end does not need (1): `Σ_i f(x_i) = 0` for all `f ∈ 𝒫_t⁰`, applied to `P|_M - ∫P`, is the design property.
6. **minor** (M08, `proposition2_1`). `t = 0`, `d = 0` gives `0^0 = 1`, so `c ≤ N` is needed: true because a design in `M ≠ ∅` has `N ≥ 1`. The written inequality `N ≥ (s+1)^d/d! ≥ (t/2)^d/d!` covers it. Name of the lemma: `RealSampling.add_one_pow_div_factorial_le_choose d t`.
7. **minor** (names). `ContDiffAt.contDiffAt_localInverse` (M09) does not exist: `ContDiffAt.to_localInverse`. `integral_finset_biUnion` (M06) does not exist: `integral_iUnion_ae` is the right one (null measurable sets, `AEDisjoint`). The other names that I searched exist (`measure_biUnion_finset₀`, `lintegral_finsetSum`, `isConnected_sphere`, `LinearIsometryEquiv.reflections_generate`, `LinearIndependent.span_eq_top_of_card_eq_finrank`, `OpenPartialHomeomorph.contDiffAt_symm`, `RealSampling.IsKernel.integral_diag`).
8. **minor** (M09, `dimPoly_sphere`). Name the lemma for `dim H_s`: `finrank_homogeneousSubmodule_eq_multichoose` of Tau Ceti, with `Nat.multichoose_eq` (`multichoose (d+1) s = binom(d+s,s)`), then `Nat.choose_symm_add`. The hypothesis `0 < d` is necessary (`d = 0`, `s = 0`: the formula gives `2`, the dimension is `1`).
9. **minor** (NOTEBOOK 1.3). The paper does assume "a smooth … manifold of dimension `d`", so this is not a gap. The example is right, but the item should say: "the rank condition alone does not imply it, so in Lean it is a separate field; this is also the hypothesis of the paper". Better in the conventions than in the list of mistakes.
10. **minor** (NOTEBOOK 1.5). Right about Corollary 3.2 (`m = n > 2d`). Add that the *statement* of Corollary 2.6 is not affected: `C_M` is any constant that depends on `M`, and it absorbs `√(n/d)`.
11. **minor** (NOTEBOOK, new item). *Order of the constants in Lemma 3.3.* The paper takes `A` from Corollary 2.6 for the partition (2), and applies the corollary to modified partitions, whose constant `c₂'` depends on `K_M` (the points move a distance `3K_M²‖R‖`). This is not circular only because `K_M` does not depend on `c₂`; `A` must be the constant for `c₂'`. `corollary2_6` has the right order: `∃ K, ∀ c₂, ∃ A`.
12. **minor** (NOTEBOOK, new item). *`t = 0`.* Corollary 3.2 needs `t ≥ 1` if `k ≥ 1`: with `t = 0` the condition `N ≥ At^d` is empty, and `N = 1`, `R₁ = M` (`c₂` large), `Q` a polynomial of degree `1` with `Q(x₁) = 0` is a counterexample. In Theorem 2.2 `t = 0` needs `N ≥ 1`.
13. **minor** (docstring of `exists_sum_gradient_le`). "of the sets, of diameter at most `1/t`" is not the hypothesis. Write: "each `x i` is at geodesic distance at most `1/t` from all the points of `R i`".
14. **minor** (docstring of `IsAlgebraicManifold`). One can say more: by the rank condition `M` is open in `zeroSet p`, so `M` is exactly a connected component of `zeroSet p`.
15. **minor** (hypothesis). `[Finite ι]` is not necessary in `corollary2_6`, `lemma3_3`, `theorem2_2` (`M` is compact and independence is an open condition, so finitely many `p i` are enough). The paper has `r` polynomials; keep it.

## Special checks
- **`IsAlgebraicManifold`**: compact, connected, smooth of dimension `d`, `p i = 0` on `M`, and span of the gradients of dimension `n - d`. The gradients are normal to `M`, so equality of dimensions is "the normal space is generated by the gradients". `finrank + d = n` has no subtraction in `ℕ`. `theorem2_2_zeroSet` has exactly the hypotheses of the paper. `M ⊆ zeroSet p` is more general, and it is needed for the oval.
- **`IsDesign`**: definition of the paper. `N = 0`: the right side is `0`, the left side is `1` for `P = 1`, so it is false for `M ≠ ∅`. `normVol` is a probability measure for `M` compact, nonempty and smooth; for `d = 0` it is the counting measure.
- **Theorem 2.4**: `A` depends on `M` and `c₂`, not on `t, N, R, x, P`. Constants verified: `4r ≤ 1/t` from `A ≥ (4c₂)^d`, error `≤ ½∫|P|` from `A ≥ (4Cc₂)^d`; `t < t₀` from `A = A₀t₀^d`; `t = 0` with `N ≥ 1`; `N = 0` impossible (`iUnion_eq`).
- **Corollary 3.2**: `(t+k)^d ≤ (1+k)^d t^d` for `t ≥ 1`; `m = 0` gives `1/0 = 0` and `0 ≤ 0`; `2√(2d) ≤ 3√d`. `A` does not depend on `m`: right.
- **Corollary 2.6**: `K` before `c₂`, as needed in Lemma 3.3. `t = 0`: all is `0`.
- **Theorem 2.2**: the constant is before `t, N`; `d = 0` and `t = 0` right. `Ω` open and bounded (a norm in finite dimension), `0 ∈ Ω`, `n = 1` on the boundary: right.
- **Odd spherical bound**: the proof is right and short. `1 + ⟨x_j,y⟩ ≥ 0`, degree `2s+1`, `∫K(x,x) = D`, `N ≥ 2K(x_j,x_j) ≥ 2D`; `s = 0` gives `N ≥ 2`.
- **`isSmoothSubmanifold_of_equations`**: true, also for `e = 0` and `d = 0`.
- **Grassmannian**: `k = 0` (`{0}`), `k = m` (`{1}`), `m = 0` (one point in `ℝ⁰`, rank `0`): dimension `0`, true. `k ≤ m` is necessary (else empty). The path `A_θ` and the reflections are right.

## Coverage of the paper
| Paper | Lean | Comment |
|---|---|---|
| Definition of `t`-design (p. 236) | `IsDesign` | |
| Kane's conjecture for `G(k, ℝⁿ)`, "we confirm the conjecture" (Intro) | `exists_isDesign_grassmannian`, `isAlgebraicManifold_grassmannian`, `grassmannian_eq_zeroSet` | the paper gives no proof that `G` satisfies the hypotheses |
| "right order of quadrature formulas on ellipses" (Intro) | `exists_isDesign_ellipsoid` | only the upper bound. **Fill**: add the conjunct `∃ c > 0, … c t^d ≤ N`, as for the Grassmannian (`proposition2_1`) |
| Spheres, Korevaar–Meyers, [6] (Intro, after Theorem 2.2) | `exists_isDesign_ellipsoid` + `sphere_eq_ellipsoid` | **Fill** (one line): `exists_isDesign_sphere` |
| Section 2: hypotheses on `M`; `μ_M`; geodesic distance; `X`; `𝒫_t`; `𝒫_t⁰` | `IsAlgebraicManifold`, `normVol`, `geodesicDist`, `complexZeroSet`, `polySpace`, `meanZeroSpace` | |
| `dim 𝒫_t = deg(M)t^d + O(t^{d-1})` | `IsAlgebraicManifold.exists_degree` | corrected, with `1/d!` |
| Reproducing kernel | `existsUnique_isKernel_meanZeroSpace` | |
| (1) | `isDesign_iff_sum_kernel_eq_zero` | |
| Proposition 2.1 | `IsDesign.dimPoly_le`, `proposition2_1` | |
| Remark on tight designs | `IsDesign.tight` | |
| Lower bounds on `S^d`, `= dim 𝒫_s(S^d)` | `dimPoly_sphere`, `le_card_sphere_even`, `le_card_sphere_odd` | |
| Tight designs on `S²¹` (275) and `S²³` (196560) | not covered | cited results. The two numbers are the bounds (`253+22`, `2·98280`, checked). No need |
| "for all `N ≳ dim 𝒫_t(M)`" (before Theorem 2.2) | not covered | optional corollary of `theorem2_2` and `choose_le_dimPoly`: `∃ C > 0, ∀ t N, C·dimPoly M t ≤ N → ∃ design`; it does not need `1 ≤ N` |
| Theorem 2.2 | `theorem2_2`, `theorem2_2_zeroSet` | |
| Torus (Kuijlaars), `N ≳ t^{2d}` (Kane) | not covered | cited; the second is weaker than Theorem 2.2. No need (the torus would be a nice extra example) |
| Converse of Theorem 2.2 | `hasAlgebraicDimLE_of_isDesign`, `exists_isDesign_oval` | corrected |
| Area regular partition; diameter `‖R‖` | `IsAreaRegularPartition`; the diameter is not defined | (2) gives `‖R‖ ≤ 2c₂N^{-1/d}`. No need |
| Proposition 2.3 | `proposition2_3` | |
| Theorem 2.4 | `theorem2_4` | only the outer balls: stronger |
| Definition 2.5 | `RealSampling.tangentialGradient` | for polynomials; enough |
| Corollary 2.6 | `corollary2_6` | |
| Theorem 2.7 | `theorem2_7` | |
| Lemma 3.1; Cauchy's inequality | `lemma3_1`; `IsAlgebraicManifold.exists_cauchy` | |
| (5) | `exists_sum_gradient_le` and the missing lemma of finding 1 | **Fill** |
| Corollary 3.2, (6) | `corollary3_2`, `corollary3_2_of_le` | |
| (7), (8) | `gramSchmidtDet`, `tangentialPoly`, `evalAt_tangentialPoly` | |
| Lemma 3.3, (9), (10), (11) | `exists_gradientFlow`, `lemma3_3` | |

`comparator/challenge.json`: add `grassmannian_eq_zeroSet` and `sphere_eq_ellipsoid`.

## NOTEBOOK: the other claims
1.1 right (`2t+1` for the circle, `(t+1)²` for `S²`). 1.2 right: the cubic is irreducible and the oval is infinite. 1.7 right; points are null because `d ≥ 1`. 1.8 right (for a point only `N = 1` has a partition). 1.9 right, seen on the page image (`t^{2k(nk)}`, `t^{k(nk)}`). Section 3: the four simplifications are right. Section 2 could add that the paper does not prove that Grassmannians and ellipses satisfy the hypotheses, and that we do.
