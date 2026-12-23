# Review rv1: M01 `Algebra/Dimension`, M02 `Geometry/Normal`, M05 `MZ/Tube`

Read: the PDF (Section 2, Section 3 up to (8)), `Defs.lean` (both), the three blueprints and Lean files (state of commit 9483f1a), the vendored `RealSampling/{Geometry/Charts, Tube/LocalComplexification, Algebra/HilbertFunction}`, the statements of `Tube/{Polydisc,TubeEstimate}`, and `Tube/Complexification.lean` of MR3805019.
Method: besides reading, I wrote Lean proofs of all the statements of the three modules, in `scratch/`.

## Verdicts
| Module | Verdict |
|---|---|
| M01 | **accept**: the three statements are true and proved in scratch; the commutative algebra is correct and can be shortened |
| M02 | **accept**: the three statements are true and proved in scratch |
| M05 | **accept**: the three statements (with `exists_cauchy` for all `t ≥ 1`) are proved in scratch from M01 and `exists_normVol_eq_smul` (M03); the adaptation works with the weaker hypotheses |

No blockers, no majors. No statement has to be changed.

## Reusable proofs
Each file ends with `example : type_of% <scaffold statement> := <scratch proof>`, so the statements are those of the scaffold. No scratch proof has a `sorry` of its own.

| Scaffold statement | File `scratch/` | Lemma | `sorry` that remains |
|---|---|---|---|
| `IsAlgebraicManifold.hasAlgebraicDimLE` | `rv1_alg.lean` | `assembled` (with `heightBound`, `reduceMin`, `realPoint`, `locDim`, `gradient_evalAt_apply`, `ptIdeal`, `X_sub_mem`, `taylor`) | none |
| `choose_le_dimPoly` | `rv1_dim.lean` | `choose_le` | none |
| `IsAlgebraicManifold.exists_degree` | `rv1_dim.lean` | `degree_thm` (about a sequence `ℕ → ℕ`), `exists_degree'` | only the scaffold's `hasAlgebraicDimLE`, proved in `rv1_alg` |
| `IsAlgebraicManifold.tangentSpaceAt_eq` | `rv1_gs.lean` (also alone in `rv1_normal.lean`) | `tangentSpace_eq` | none |
| `IsAlgebraicManifold.evalAt_tangentialPoly` | `rv1_gs.lean` | `tangentialPoly_eval` (with `gsv`, `gsc`, `det_last`, `gsv_eq`, `inner_gsv_of_lt`, `gsv_mem_span`, `inner_gsv_gsv`, `gsv_ne_zero`, `gsv_formula`, `eval_dotPoly`, `toLp_gradPoly`, `toLp_gramSchmidtDet`, `starProjection_congr`) | none |
| `IsAlgebraicManifold.exists_polynomial_gradient` | `rv1_gs.lean` | `exists_poly_gradient` | none |
| `IsAlgebraicManifold.exists_complexZeroSet_subset` | `rv1_loc.lean` | `RV1.exists_complexZeroSet_subset` | only `hasAlgebraicDimLE` |
| `lemma3_1` | `rv1_loc.lean` | `RV1.theorem10`, `RV1.lemma3_1` | `hasAlgebraicDimLE`, `exists_normVol_eq_smul` (M03) |
| `IsAlgebraicManifold.exists_cauchy` | `rv1_loc.lean` | `RV1.exists_cauchy` (`t ≥ t₀`), `RV1.exists_cauchy_all` (`t ≥ 1`) | only `hasAlgebraicDimLE` |

To port them: `module`/`public import` headers, `private`, docstrings, two deprecated names (`Submodule.le_of_le_smul_of_le_jacobson_bot`, `SetLike.not_le_iff_exists`), long lines, unused `simp` arguments. `rv1_loc.lean` copies lemmas of MR3805019 (`exists_cover`, `setLIntegral_hausdorff_image_le`, `exists_hausdorffMeasure_eq_smul_volume_complex`, `continuous_cEval`, `setLIntegral_image_tube_le`, `theorem10`, `setLIntegral_chart_le_image`) and private lemmas of the vendored `LocalComplexification`: keep the provenance line.

## Findings
1. **M01, `hasAlgebraicDimLE`, steps 1 and 3 — minor (simplification).** Two library lemmas replace most of the text. Step 1: `PrimeSpectrum.exists_le_and_le_ringKrullDim_quotient` (Tau Ceti, `KrullDimension/Quotient`) with `Ideal.exists_minimalPrimes_le` (`reduceMin`, 10 lines). Step 3: `TauCeti.height_eq_ringKrullDim_of_isMaximal` gives `𝔪.height = ringKrullDim B` directly; no Noether normalization (`locDim`, 2 lines).
   *Fix*: replace the text of the two steps by these names. The other lemmas named in M01 exist, with the stated form.
2. **M01/M02, `gradient_evalAt_apply` — minor (interface).** `Dimension.lean` and `Normal.lean` do not import each other and both need this lemma; I did not find it in Mathlib or Tau Ceti. A private copy would be a duplicate. *Fix*: put it, public, in `Geometry/Normal.lean` and add `public import AlgebraicDesigns.Geometry.Normal` to `Dimension.lean` (there is no cycle: `Normal` imports only `Defs` and `RealSampling.Geometry.Volume`).
3. **M01, Nakayama — minor.** `Submodule.le_of_le_smul_of_le_jacobson_bot` is deprecated. *Fix*: `Submodule.le_of_le_smul_of_le_jacobson` (hypothesis `I ≤ Ring.jacobson R`).
4. **M02, names — minor.** `MvPolynomial.totalDegree_finset_sum` does not exist: use `totalDegree_finsetSum_le`. `MvPolynomial.totalDegree_pderiv_le` is in `TauCeti.Algebra.MvPolynomial.PDeriv`, which must be imported in `Normal.lean`. `Matrix.posDef_gram_of_linearIndependent` is the lemma for item 4; `HasFDerivWithinAt.mapsTo_tangent_cone` is the name for tangent cones.
5. **M02, `tangentSpaceAt_eq` — minor (simplification).** Compactness and the graph chart are not needed. `tangentSpaceAt ≤ Nᗮ`: `mapsTo_tangent_cone` for `p_i : M → {0}`. `finrank ≥ d`: the same lemma for the parametrization of `IsSmoothSubmanifold`. So it does not depend on the lemmas of `Charts.lean` that were made public.
6. **M02, `gramSchmidtDet` — remark.** It is best to work with vectors of `ℝⁿ` (`gsv`), and to pass to polynomials only at the end with `RingHom.map_det`. Item 5 of the list (dependent gradients) is not needed as a separate step: split on whether some `u_k = 0`; if all are nonzero, they are orthogonal, so independent, and the dimension gives `span u = span v = N`.
7. **M05, `exists_complexZeroSet_subset` — minor (precision).** The vendored theorem cannot be applied to the present case: `IsNonsingularVariety` asks that `M` is algebraic, false for a component, and its conclusion is about `complexification M`, which can be smaller than `complexZeroSet p`. The proof must be copied, with its private lemmas (`fderiv_cEval_toCn`, `proj_comp_fderiv_zero`, `inner_gradient_fderiv_zero`, `eq_zero_of_inner_gradient`, `exists_injOn_ball`, `exists_injective_fderiv_coordinates`, and four on real and imaginary parts).
   The only changes are: the set of gradients is `{∇q : q ∈ range p}`, `rank_eq` becomes `finrank_normal`, and `p_i = 0` on `M` is `subset_zeroSet`. *Fix*: list these lemmas in the blueprint.
8. **M05, `exists_cauchy` — minor (text).** "`|w| ≤ 2(d+1)η·…`, use" is a fragment. *Fix*: delete it; `‖w‖ ≤ (d+1)η = 1/(4t)` is what is used. In step 3 name the lemma: `setLIntegral_chart_le_image` of MR3805019 (for measurable `S`, in the polydisc). For `d = 0` there is no unit vector: use `ContinuousLinearMap.opNorm_le_bound` and, for `v ≠ 0`, the disc of radius `(η/2)/‖v‖`.
9. **M05, `lemma3_1` — minor (text).** For `vol = vol(M)·normVol` cite `exists_normVol_eq_smul` (M03, imported).

## Checks asked for
* *Zeros of the given `p_i`, `M` only contained in the zero set*: correct (finding 7). Near `M` the set `X` is exactly the image of the charts, because `(P_ℂ, p_{i_1}, …, p_{i_{n-d}})` has injective differential at `a`; the part of `X` far from `M` is excluded by `t ≥ t₀`. `ι` may be infinite: at each point finitely many gradients are used. `[Finite ι]` is needed only in `exists_polynomial_gradient`, where it is assumed.
* *Closed neighbourhood*: `IsCompact.cthickening_eq_biUnion_closedBall` gives a point of `M` at distance `≤ 1/t`; then `|Im w_j| ≤ 1/t < 2/t`, inside the tube with `b = 2`. The strict inequality `|z - a| < σ_a` comes from `x ∈ ball a (σ_a/2)`.
* *Large `t` in Lemma 3.1 is necessary also when `X` is smooth of dimension `d`*: `n = 2`, `p = (x²+y²-1)((x²+y²-1)²+ε²)`, `M` the unit circle (the whole real zero set, `∇p ≠ 0` on it), `P = x²+y²-1`, `t = 2`. `X` contains `x²+y² = 1+iε`, at distance about `ε/2` from `M` (`0.04995` for `ε = 0.1`), where `|P| = ε`, and `∫_M|P| = 0`. The example in NOTEBOOK is also correct.
* *Degenerate cases*. `d = n`: `M` is open and compact in `ℝⁿ`, so `n = 0` and `M` is the point; hence `e = 0` and empty `ι` occur only for `n = 0`, and the statements are true (empty products are `1`). `d = 0`: `M` is one point, `dim 𝒫_t = 1`, `δ = 1`; `vol` is the counting measure and both statements of M05 are true. `t = 0`: excluded in M01 and M05, except in `choose_le_dimPoly`, where it is `1 ≤ dim 𝒫_0`.
* *Definitions*: `zeroSet`, `IsAlgebraicManifold`, `normVol`, `complexZeroSet`, `complexTube` agree with the paper. `finrank_normal` gives only the dimension of the span of the gradients; that the span is normal to `M` follows from `subset_zeroSet` (`tangentSpaceAt_eq`), so the docstring is right. The Hausdorff measure on `X` differs from the Lebesgue measure by a constant factor, absorbed by `C`.
* *(7) and (8)*: also checked numerically for random gradients, `(n,e) = (4,2), (5,3), (3,3), (4,0)` and a dependent family; the error is below `10⁻¹⁴`.

## NOTEBOOK
No new mistake of the paper in these parts. Optional addition to the item on Lemma 3.1: the example above, in which `X` has pure dimension `d` and is defined by one polynomial.
