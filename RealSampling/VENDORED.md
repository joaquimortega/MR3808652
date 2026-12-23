# Vendored files
Copied from the formalization of R. J. Berman, J. Ortega-Cerdà, *Sampling of real multivariate polynomials and pluripotential theory* (MR3805019),
repository `joaquimortega/MR3805019`, commit `e215645` (Apache-2.0, same author of the direction). This paper uses its Theorem 10 (reference [5]).
Only the files needed here are copied, without changes, except `Equilibrium.lean`, reduced to the two definitions that are used (`toCn`, `complexification`), and `Geometry/Charts.lean`, where six lemmas on the differential of a chart (from `isOpen_openCube` to `IsGraphChart.fderiv_eval`) are no longer `private`.
