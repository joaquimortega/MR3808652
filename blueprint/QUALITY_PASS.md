# Quality pass (Tau Ceti filters)

Pass of 23 December 2026 on the finished modules (tags `quality-base` and `proved`), with the guide `GUIDE_quality.md`: four agents on disjoint groups of modules, and the checks below on the merged tree.

Mechanical checks on the final tree:

* No `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint` or `maxHeartbeats` in `AlgebraicDesigns/` and `RealSampling/`.
* The 31 theorems of `comparator/challenge.json` depend only on `propext`, `Classical.choice` and `Quot.sound`.
* The library builds without warnings with the Mathlib standard linter set.
* `#lint in AlgebraicDesigns` (14 linters): 0 errors in 356 declarations, plus 252 automatically generated ones.
* No line of `AlgebraicDesigns/` is longer than 100 characters. `scripts/long_proofs.py 60` lists five declarations, of 65 to 79 lines: `theorem2_7`, `exists_abs_evalAt_sub_le`, `isSmoothSubmanifold_of_equations`, `exists_flow`, `exists_integer_flow_aux`.
* `scripts/check_binders.py AlgebraicDesigns`: no binder to review. `NatBinders` on the 31 theorems: all the variables in `ℕ` are dimensions, degrees, indices or numbers of points.
* `scripts/check_statements.py scaffold-reviewed .`: the statements of the reviewed scaffold did not change.
* `lake comparator` accepts the 31 theorems in one run (`comparator/last_run.log`).

What changed:

- **Q1, library duplicates.** Replaced by library lemmas: the smoothness of the local inverse in `isSmoothSubmanifold_of_equations` (Tau Ceti `OpenPartialHomeomorph.contDiffOn_symm_of_isInvertible_fderiv`), the continuity of the evaluation of a polynomial, `1 - P` for an idempotent `P`, the positivity of `x ⬝ᵥ x`, the matrix of a linear isometry (Mathlib), the continuity of a polynomial on `M` (`RealSampling`). `exact?` was tried on part of the general statements only, with timeouts: 1 in the group of the flow and the designs (integrability of a continuous function on a compact space) and 3 in the examples (trace of `B ↦ P B Q`, the angle with given cosine and sine, and a positivity that was then found by hand). So other duplicates cannot be excluded. In the modules ported from the referee's proofs: Taylor's formula modulo the square of the ideal of a point and that ideal itself (`MvPolynomial.eval_sub_eval_sub_sum_pderiv_mem_sq`, `MvPolynomial.vanishingIdeal`), equality of orthogonal projections, and the growth of a polynomial of given degree. `exact?` found nothing for six other statements there, without timeouts. The private `exists_injOn_ball` (`MZ/LocalComplexification`) could be replaced by Tau Ceti's `ContDiffWithinAt.exists_nhdsWithin_injOn`, in `Analysis.Calculus.ContDiff.LocalInjectivity`, which is not compiled in the shared store.
- **Q2, project duplicates.** One version each of: the linear reparametrization of a curve (`Geodesic`), the integrability of continuous functions for the normalized volume, the linearity of the tangential gradient (`tangentialGradientₗ`), the map `v ↦ v / max(|v|, ε)`, the integral of a polynomial against a sum of kernels, the equations of the Grassmannian. The description of the tangent space is proved once, in `Geometry/Normal`, and `MZ/LocalComplexification` uses it. Three private lemmas on real and imaginary parts copy private lemmas of the vendored `RealSampling`; the module docstring says so.
- **Q3, hypotheses and imports.** The integral curves in a closed set are now in a normed space, not only in a Euclidean one; `[Finite ι]` was dropped from two lemmas. `import Mathlib` was replaced by precise imports in `Flow/Viability`; it remains in `Partition/Tree` and `Partition/Slices`. The other imports were not checked one by one. In `Flow/Moving`, `#lint` found three unused arguments, now removed.
- **Q4, proofs.** The proofs of more than 80 lines were divided or shortened. Those between 60 and 80 lines are listed above.
- **Q5, names and docstrings.** The module docstrings say what is proved, how, and where it is in the paper. The lemmas on the derivative of the equations of the Grassmannian have new names.
- **Q6, blueprint.** Section "Implementation notes" in the documents, with the differences between the final proofs and the plan.
