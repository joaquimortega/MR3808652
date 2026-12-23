# Formalization of Etayo–Marzo–Ortega-Cerdà, *Asymptotically optimal designs on compact algebraic manifolds* (2018)

A Lean 4 / Mathlib formalization of

> U. Etayo, J. Marzo, J. Ortega-Cerdà, *Asymptotically optimal designs on compact algebraic manifolds*, Monatsh. Math. 186 (2018), 235–248. MR3808652.

The formalization was directed by one of the authors (J. Ortega-Cerdà).

## What is proved

`M ⊆ ℝⁿ` is a smooth, connected and compact algebraic manifold of dimension `d`: some polynomials vanish on `M` and their gradients span the normal space at each point of `M`. The points `x₁, …, x_N` of `M` are a `t`-*design* if `∫_M P dμ_M = (1/N) ∑ P(xᵢ)` for all the polynomials `P` of degree at most `t`, where `μ_M` is the normalized Lebesgue measure.

> **Theorem 2.2.** There is a constant `C`, that depends only on `M`, such that for each `N ≥ C t^d` there are `t`-designs in `M` with `N` points.

| Paper | Lean (namespace `AlgebraicDesigns`) |
|---|---|
| **Theorem 2.2** | `theorem2_2`; with the hypotheses as printed, `theorem2_2_zeroSet`; for `N ≥ C dim 𝒫_t(M)`, `exists_isDesign_of_dimPoly_le` |
| Dimension of `𝒫_t(M)`: `δ t^d / d! + O(t^{d-1})` | `IsAlgebraicManifold.hasAlgebraicDimLE`, `IsAlgebraicManifold.exists_degree` |
| Reproducing kernel of `𝒫_t⁰`; (1) | `existsUnique_isKernel_meanZeroSpace`, `isDesign_iff_sum_kernel_eq_zero` |
| **Proposition 2.1**: a `t`-design has at least `c t^d` points | `proposition2_1`, `IsDesign.dimPoly_le` |
| Remark on tight designs; bounds for the sphere | `IsDesign.tight`; `dimPoly_sphere`, `le_card_sphere_even`, `le_card_sphere_odd` |
| Converse of Theorem 2.2, corrected; counterexample to the printed one | `hasAlgebraicDimLE_of_isDesign`; `exists_isDesign_oval` |
| **Proposition 2.3**: area regular partitions | `proposition2_3`; for Ahlfors regular spaces `exists_partition_of_ahlfors` |
| **Theorem 2.4**: Marcinkiewicz–Zygmund inequalities | `theorem2_4` |
| **Corollary 2.6**: the same for the tangential gradient | `corollary2_6` |
| **Theorem 2.7**: consequence of Brouwer's theorem | `theorem2_7` |
| **Lemma 3.1**: integral on a tube of the complexification | `lemma3_1` |
| **Corollary 3.2** | `corollary3_2`; with the constants of the paper, `corollary3_2_of_le` |
| (7), (8): tangential gradient and Gram–Schmidt determinants | `IsAlgebraicManifold.evalAt_tangentialPoly` |
| **Lemma 3.3** | `lemma3_3` |
| Spheres, ellipses and ellipsoids | `exists_isDesign_sphere`, `exists_isDesign_ellipsoid` |
| Grassmannians (conjecture of Kane) | `isAlgebraicManifold_grassmannian`, `exists_isDesign_grassmannian` |

There are no hypotheses from the literature. The results that the paper quotes are proved: the area regular partitions (Gigante–Leopardi), the tube estimate (Theorem 10 of Berman–Ortega-Cerdà) and Theorem 2.7. Brouwer's fixed point theorem is in Tau Ceti.

Not formalized: the comments on work of other authors (the tight designs with 275 and 196560 points, the torus of Kuijlaars, the result of Kane for path-connected spaces).

## What the formalization found

The main theorem is correct. [`NOTEBOOK.md`](NOTEBOOK.md) lists the points that need a correction or a precision; the main ones:

- **Remark after Theorem 2.2** (2): a manifold with `t`-designs of `O(t^d)` points need not be cut out by polynomial equations; it is contained in an algebraic set of the same dimension.
- **Lemma 3.1** (3) holds only for large `t`. This is enough for the paper.
- **Corollary 3.2** (4) is stated for vectors with at most `2d` components and is used for `n` components.
- **Lemma 3.3** (6, 7): the order of the constants, and the definition of the modified partitions.
- **Dimension of `𝒫_t`** (1): the factor `1/d!` is missing.

A corrected version of the paper is [`fixed/designs_algebraic_manifolds_fixed.pdf`](fixed/designs_algebraic_manifolds_fixed.pdf).

## Status

**No `sorry`, no hypotheses from the literature.** The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. 31 theorems are accepted by [comparator](https://github.com/leanprover/comparator) against the self-contained file
[`AlgebraicDesignsChallenge.lean`](AlgebraicDesignsChallenge.lean) (see [`comparator/README.md`](comparator/README.md)). The library `AlgebraicDesigns` (7138 lines, 23 files) builds without warnings with the Mathlib standard linter set; see [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).

The folder `RealSampling/` (9707 lines, 25 files) is copied from the formalization of reference [5] of the paper (MR3805019); see [`RealSampling/VENDORED.md`](RealSampling/VENDORED.md).

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893` (Brouwer's fixed point theorem, Hilbert–Serre theorem, Krull dimension of algebras of finite type, complexification of real analytic maps), and the library `AnalysisToolkit` `v0.3.0` ([`joaquimortega/AnalysisToolkit`](https://github.com/joaquimortega/AnalysisToolkit), which fixes the versions of the other two).

```sh
lake exe cache get
lake build AlgebraicDesigns
```

## Repository

| Path | Content |
|---|---|
| `AlgebraicDesigns/` | the formalization: `Defs.lean`; `Algebra/` (dimension), `Geometry/` (normal space, geodesic distance, volume), `Partition/`, `MZ/`, `Flow/`, `Designs/` (main theorem), `Examples/` |
| `RealSampling/` | vendored files of MR3805019 |
| `AlgebraicDesignsChallenge.lean`, `AlgebraicDesignsSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | one detailed proof document per module, guides, quality pass |
| `reviews/` | independent reviews of the statements and proofs before the implementation |
| `NOTEBOOK.md` | errors, gaps, choices and simplifications |
| `fixed/` | the corrected paper (the TeX and the version with changes in red are kept locally) |

Made with Claude Code: design by Claude Opus 5.6, independent reviews by agents, implementation by Claude Sonnet 5.6. License: Apache-2.0.
