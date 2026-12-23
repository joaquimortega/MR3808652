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

/-- The statement of `exists_integer_flow` for graphs with `n` vertices, proved by induction
on `n`: one removes a vertex whose complement stays connected. -/
private theorem exists_integer_flow_aux.{u} (n : ℕ) :
    ∀ (V : Type u) [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ G : SimpleGraph V, G.Connected → ∀ a : V → ℝ, (∃ N : ℤ, ∑ v, a v = N) →
        ∃ (par : V → V) (φ : V → ℝ), (∀ v, 0 ≤ φ v ∧ φ v < 1) ∧
          (∀ v, G.Adj v (par v) ∨ (par v = v ∧ φ v = 0)) ∧
            ∀ v, ∃ q : ℤ, a v - φ v + ∑ u with par u = v, φ u = q := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ hn G hG a ⟨N, hN⟩
    rcases subsingleton_or_nontrivial V with hV | hV
    · refine ⟨id, fun _ => 0, fun _ => ⟨le_rfl, one_pos⟩, fun _ => Or.inr ⟨rfl, rfl⟩,
        fun v => ⟨N, ?_⟩⟩
      rw [Fintype.sum_subsingleton a v] at hN
      simpa using hN
    · obtain ⟨v, hv⟩ := hG.exists_connected_induce_compl_singleton_of_finite_nontrivial
      obtain ⟨w, hvw⟩ := hG.preconnected.exists_adj_of_nontrivial v
      have hwv : w ≠ v := hvw.ne'
      let W := ({v}ᶜ : Set V)
      let w' : W := ⟨w, hwv⟩
      let a' : W → ℝ := fun u => a u + if u = w' then Int.fract (a v) else 0
      have hsumW : ∀ f : V → ℝ, ∑ u : W, f u = ∑ u, f u - f v := by
        intro f
        rw [← Finset.sum_erase_eq_sub (Finset.mem_univ v)]
        exact (Finset.sum_subtype (p := fun u => u ∈ W) (Finset.univ.erase v) (by simp [W]) f).symm
      have ha' : ∃ M : ℤ, ∑ u, a' u = M := by
        refine ⟨N - ⌊a v⌋, ?_⟩
        simp only [a', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hsumW a, hN, Int.cast_sub, ← Int.self_sub_fract (a v)]
        ring
      have hcard : Fintype.card W < n := hn ▸ Fintype.card_subtype_lt (x := v) (fun h => h rfl)
      obtain ⟨par', φ', hφ', hpar', hq'⟩ := ih _ hcard W rfl (G.induce W) hv a' ha'
      let par : V → V := fun u => if h : u = v then w else par' ⟨u, h⟩
      let φ : V → ℝ := fun u => if h : u = v then Int.fract (a v) else φ' ⟨u, h⟩
      have hparv : par v = w := dite_eq_left rfl
      have hφv : φ v = Int.fract (a v) := dite_eq_left rfl
      have hparW : ∀ u : W, par u = par' u := fun u => dite_eq_right u.property
      have hφW : ∀ u : W, φ u = φ' u := fun u => dite_eq_right u.property
      refine ⟨par, φ, fun u => ?_, fun u => ?_, fun u => ?_⟩
      · by_cases h : u = v
        · rw [h, hφv]
          exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        · rw [hφW ⟨u, h⟩]
          exact hφ' _
      · by_cases h : u = v
        · rw [h, hparv]
          exact Or.inl hvw
        · rw [hparW ⟨u, h⟩, hφW ⟨u, h⟩]
          rcases hpar' ⟨u, h⟩ with h1 | ⟨h1, h2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨congrArg Subtype.val h1, h2⟩
      · by_cases h : u = v
        · subst u
          have hno : ({x | par x = v} : Finset V) = ∅ := by
            refine Finset.filter_eq_empty_iff.2 fun x _ hx => ?_
            by_cases hxv : x = v
            · rw [hxv, hparv] at hx
              exact hwv hx
            · rw [hparW ⟨x, hxv⟩] at hx
              exact (par' ⟨x, hxv⟩).property hx
          exact ⟨⌊a v⌋, by rw [hno, Finset.sum_empty, add_zero, hφv, Int.self_sub_fract]⟩
        · obtain ⟨q, hq⟩ := hq' ⟨u, h⟩
          refine ⟨q, ?_⟩
          have key : ∑ x with par x = u, φ x = (∑ x with par' x = ⟨u, h⟩, φ' x)
              + if (⟨u, h⟩ : W) = w' then Int.fract (a v) else 0 := by
            rw [Finset.sum_filter, Finset.sum_filter]
            have h1 := hsumW (fun x => if par x = u then φ x else 0)
            have h2 : ∑ x : W, (if par x = u then φ x else 0)
                = ∑ x : W, if par' x = ⟨u, h⟩ then φ' x else 0 :=
              Finset.sum_congr rfl fun x _ => by
                simp only [hparW, hφW, Subtype.ext_iff]
            have h3 : (if par v = u then φ v else 0)
                = if (⟨u, h⟩ : W) = w' then Int.fract (a v) else 0 := by
              have : (⟨u, h⟩ : W) = w' ↔ w = u := Subtype.ext_iff.trans eq_comm
              simp only [this, hparv, hφv]
            linarith
          rw [← hq, key, hφW ⟨u, h⟩]
          simp only [a']
          ring

/-- Let `a` be a real function on the vertices of a finite connected graph, with integer sum. There
are amounts `φ v ∈ [0, 1)`, that go from `v` to `par v`, where `par v` is a neighbour of `v` or `v`
itself if `φ v = 0`, such that all the new weights are integers. -/
theorem exists_integer_flow {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (a : V → ℝ) (ha : ∃ N : ℤ, ∑ v, a v = N) :
    ∃ (par : V → V) (φ : V → ℝ), (∀ v, 0 ≤ φ v ∧ φ v < 1) ∧
      (∀ v, G.Adj v (par v) ∨ (par v = v ∧ φ v = 0)) ∧
        ∀ v, ∃ q : ℤ, a v - φ v + ∑ u with par u = v, φ u = q := by
  exact exists_integer_flow_aux _ V rfl G hG a ha

end AlgebraicDesigns
