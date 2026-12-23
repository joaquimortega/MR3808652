/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Integer flows on a connected graph

The combinatorial part of the construction of area regular partitions: on a finite connected graph
with real weights of integer total one can move from each vertex to a neighbour an amount in
`[0, 1)` so that all the new weights are integers. See `blueprint/M04_Partition.md`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

/-- Let `a` be a real function on the vertices of a finite connected graph, with integer sum. There
are amounts `φ v ∈ [0, 1)`, that go from `v` to `par v`, where `par v` is a neighbour of `v` or `v`
itself if `φ v = 0`, such that all the new weights are integers. -/
theorem exists_integer_flow {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (a : V → ℝ) (ha : ∃ N : ℤ, ∑ v, a v = N) :
    ∃ (par : V → V) (φ : V → ℝ), (∀ v, 0 ≤ φ v ∧ φ v < 1) ∧
      (∀ v, G.Adj v (par v) ∨ (par v = v ∧ φ v = 0)) ∧
        ∀ v, ∃ q : ℤ, a v - φ v + ∑ u with par u = v, φ u = q := by
  sorry

end AlgebraicDesigns
