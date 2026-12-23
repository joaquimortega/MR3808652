# Blueprint: designs on compact algebraic manifolds (MR3808652)

U. Etayo, J. Marzo, J. Ortega-Cerdà, *Asymptotically optimal designs on compact algebraic manifolds*, Monatsh. Math. 186 (2018), 235–248. The PDF in `literature/` is authoritative.

| Document | Lean files (`AlgebraicDesigns/`) | Paper | Depends on |
|---|---|---|---|
| `M01_Dimension.md` | `Algebra/Dimension` | dimension of `𝒫_t(M)` (Section 2) | `RealSampling/Algebra`, charts |
| `M02_Normal.md` | `Geometry/Normal` | Def. 2.5, formulas (7), (8) | charts |
| `M03_Geodesic.md` | `Geometry/Geodesic`, `Geometry/Volume` | geodesic distance, `μ_M`, mean value inequality used in (5) | charts, volume |
| `M04_Partition.md` | `Partition/{Tree,Slices,Ahlfors,Basic}` | Proposition 2.3 (Gigante–Leopardi) | M03 |
| `M05_Tube.md` | `MZ/Tube` | Lemma 3.1 (Berman–Ortega-Cerdà), Cauchy's inequality | M01, `RealSampling/Tube` |
| `M06_MZ.md` | `MZ/Basic` | Theorem 2.4, Corollaries 3.2 and 2.6 | M02, M03, M05 |
| `M07_Flow.md` | `Flow/{Brouwer,Viability,Moving}` | Theorem 2.7, Lemma 3.3 | M04, M06 |
| `M08_Designs.md` | `Designs/{Basic,Main}` | (1), Proposition 2.1, remarks, Theorem 2.2 | M01, M07 |
| `M09_Examples.md` | `Geometry/Implicit`, `Examples/{Hypersurface,SphereBounds}` | ellipses, spheres, the converse remark | M08 |
| `M10_Grassmannian.md` | `Examples/Grassmannian` | Grassmannians | M08, `Geometry/Implicit` |

## Notation
`Rn n = EuclideanSpace ℝ (Fin n)`, `Cn n = EuclideanSpace ℂ (Fin n)`; `d` is the dimension of `M ⊆ ℝⁿ`. `polyFun M P` is the restriction of `P` to `M`, `polySpace M t = 𝒫_t(M)`, `dimPoly M t` its dimension, `vol d M` the Hausdorff measure on the subtype `M`,
`normVol d M = μ_M`, `meanZeroSpace d M t = 𝒫_t⁰`, `cEval P z = P(z)` for `z ∈ ℂⁿ`, `toCn : ℝⁿ → ℂⁿ` the inclusion.
**Charts** (`RealSampling/Geometry/Charts.lean`): `exists_graphChart`: a compact submanifold has a radius `ρ ≤ 1` such that at each `a ∈ M` there are `P : ℝⁿ → ℝ^d` linear, `‖P‖ ≤ 1`, and `g`, smooth near `cube d ρ = {|u_i| ≤ ρ}`, with `g 0 = a`, `P(g u - a) = u`, `|g u - g v| ≤ 2|u - v|`, `g u ∈ M`, and every
`y ∈ M` with `|y - a| ≤ ρ` is `g u` for some `u` in the cube (then `u = P(y - a)`, `|u| ≤ |y-a|`). `exists_complexChart`: if moreover `HasAlgebraicDimLE d M`, `g` extends to `G`, holomorphic near the polydisc `|z_i| ≤ ρ`, `2`-Lipschitz there.

The folder `RealSampling/` is copied from the formalization of reference [5] (see `RealSampling/VENDORED.md`); do not change it.
