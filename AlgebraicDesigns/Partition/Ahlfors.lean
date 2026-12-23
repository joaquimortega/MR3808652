/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AlgebraicDesigns.Partition.Tree
public import AlgebraicDesigns.Partition.Slices

/-!
# Area regular partitions of Ahlfors regular spaces

The theorem of Gigante and Leopardi (reference [18] of the paper) for the compact connected metric
spaces with a probability measure that is Ahlfors regular of dimension `d`, under the additional
hypothesis that some continuous function has null level sets. See `blueprint/M04_Partition.md`.

## Implementation notes

The construction follows the blueprint, with these small changes (SIMPLIFICATION).

* The bound `D` for the degrees of the graph is `b 6^d / a` (balls of radius `δ / 2` around the
  neighbours of a point lie in the closed ball of radius `3 δ`).
* It is not used that the pieces `W k` cover the space up to a null set: the `N` final sets are
  disjoint of measure `1 / N`, so their union has full measure.
* It is not used that the integers `q k` are positive.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace AlgebraicDesigns

/-! ### Good sets -/

section Good

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

/-- A measurable set with null boundary. -/
private def Good (μ : Measure X) (s : Set X) : Prop := MeasurableSet s ∧ μ (frontier s) = 0

private theorem Good.union {s t : Set X} (hs : Good μ s) (ht : Good μ t) : Good μ (s ∪ t) :=
  ⟨hs.1.union ht.1, measure_mono_null
    ((frontier_union_subset s t).trans (union_subset_union inter_subset_left inter_subset_right))
    (measure_union_null hs.2 ht.2)⟩

private theorem Good.compl {s : Set X} (hs : Good μ s) : Good μ sᶜ :=
  ⟨hs.1.compl, by rw [frontier_compl]; exact hs.2⟩

private theorem Good.inter {s t : Set X} (hs : Good μ s) (ht : Good μ t) : Good μ (s ∩ t) :=
  ⟨hs.1.inter ht.1, measure_mono_null
    ((frontier_inter_subset s t).trans (union_subset_union inter_subset_left inter_subset_right))
    (measure_union_null hs.2 ht.2)⟩

private theorem Good.diff {s t : Set X} (hs : Good μ s) (ht : Good μ t) : Good μ (s \ t) := by
  rw [sdiff_eq]
  exact hs.inter ht.compl

private theorem Good.empty : Good μ (∅ : Set X) := ⟨.empty, by simp⟩

private theorem Good.biUnion {ι : Type*} (I : Finset ι) {s : ι → Set X}
    (hs : ∀ i ∈ I, Good μ (s i)) : Good μ (⋃ i ∈ I, s i) := by
  classical
  induction I using Finset.induction with
  | empty => simpa using Good.empty
  | insert a I _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hs a (Finset.mem_insert_self _ _)).union
      (ih fun i hi => hs i (Finset.mem_insert_of_mem hi))

private theorem Good.iUnion {ι : Type*} [Finite ι] {s : ι → Set X} (hs : ∀ i, Good μ (s i)) :
    Good μ (⋃ i, s i) := by
  have := Fintype.ofFinite ι
  simpa using Good.biUnion Finset.univ fun i _ => hs i

end Good

/-! ### Cuts -/

section Cuts

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [IsFiniteMeasure μ] {g : X → ℝ}

/-- A good set contains a good subset of any given smaller measure. -/
private theorem exists_good_subset (hg : Continuous g) (hg0 : ∀ c, μ (g ⁻¹' {c}) = 0)
    {S : Set X} (hS : Good μ S) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ μ.real S) :
    ∃ A ⊆ S, Good μ A ∧ μ.real A = t := by
  obtain ⟨T, hT, -, -⟩ := exists_slices hg hg0 hS.1 hS.2 ![t, μ.real S - t]
    (fun i => by fin_cases i <;> simp [ht0, ht]) (by simp)
  exact ⟨T 0, (hT 0).2.2.1, ⟨(hT 0).1, (hT 0).2.1⟩, by simpa using (hT 0).2.2.2⟩

/-- A good set of measure `q t`, which contains `q` disjoint good sets of measure at most `t`, can
be cut into `q` good sets of measure `t`, each containing one of the given sets. -/
private theorem exists_cut_with_nuclei (hg : Continuous g) (hg0 : ∀ c, μ (g ⁻¹' {c}) = 0)
    {W : Set X} (hW : Good μ W) {q : ℕ} {K : Fin q → Set X} (hK : ∀ l, Good μ (K l))
    (hKd : Pairwise (Function.onFun Disjoint K)) (hKW : ∀ l, K l ⊆ W) {t : ℝ}
    (hKt : ∀ l, μ.real (K l) ≤ t) (hWt : μ.real W = q * t) :
    ∃ A : Fin q → Set X, (∀ l, Good μ (A l) ∧ K l ⊆ A l ∧ A l ⊆ W ∧ μ.real (A l) = t) ∧
      Pairwise (Function.onFun Disjoint A) := by
  have hU : Good μ (⋃ l, K l) := Good.iUnion hK
  have hUW : (⋃ l, K l) ⊆ W := iUnion_subset hKW
  have hsum : ∑ l, (t - μ.real (K l)) = μ.real (W \ ⋃ l, K l) := by
    rw [measureReal_sdiff hUW hU.1, measureReal_iUnion_fintype hKd fun l => (hK l).1, hWt,
      Finset.sum_sub_distrib]
    simp
  obtain ⟨T, hT, hTd, -⟩ := exists_slices hg hg0 (hW.diff hU).1 (hW.diff hU).2
    (fun l => t - μ.real (K l)) (fun l => sub_nonneg.2 (hKt l)) hsum
  have hKT : ∀ l l', Disjoint (K l) (T l') := fun l l' =>
    disjoint_sdiff_self_right.mono (subset_iUnion K l) (hT l').2.2.1
  refine ⟨fun l => K l ∪ T l, fun l => ⟨(hK l).union ⟨(hT l).1, (hT l).2.1⟩,
    subset_union_left, union_subset (hKW l) ((hT l).2.2.1.trans sdiff_subset), ?_⟩,
    fun l l' h => ?_⟩
  · rw [measureReal_union (hKT l l) (hT l).1, (hT l).2.2.2]
    ring
  · exact disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨hKd h, hKT l l'⟩,
      disjoint_union_right.2 ⟨(hKT l' l).symm, hTd h⟩⟩

end Cuts

/-! ### Constants, net, radii -/

/-- The constants of the construction: `c₃` for the net, `c₁` for the nuclei, the bound `D` for the
degrees of the graph and the bound `Q` for the number of pieces of a cell. -/
private theorem exists_constants {d : ℕ} (hd : 0 < d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ (c₁ c₃ : ℝ) (D Q : ℕ), 0 < c₁ ∧ 1 ≤ c₃ ∧ c₁ ≤ c₃ / 100 ∧ 2 ≤ a * (c₃ / 8) ^ d ∧
      b * 6 ^ d / a ≤ D ∧ b * (2 * c₃) ^ d + D ≤ Q ∧ Q * b * (4 * c₁) ^ d ≤ a * (c₃ / 16) ^ d ∧
        Q * b * (2 * c₁) ^ d ≤ 1 / 2 := by
  obtain ⟨c₃, hc₃def⟩ : ∃ c : ℝ, c = 8 * max 1 (2 / a) := ⟨_, rfl⟩
  have hc₃ : 1 ≤ c₃ := by rw [hc₃def]; linarith [le_max_left 1 (2 / a)]
  have h2 : 2 ≤ a * (c₃ / 8) ^ d := by
    have h1 : 2 / a ≤ (c₃ / 8) ^ d := by
      rw [hc₃def, mul_div_cancel_left₀ _ (by norm_num : (8 : ℝ) ≠ 0)]
      exact (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) hd.ne')
    rwa [div_le_iff₀' ha] at h1
  obtain ⟨D, hD⟩ : ∃ D : ℕ, b * 6 ^ d / a ≤ D := ⟨_, Nat.le_ceil _⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, b * (2 * c₃) ^ d + D ≤ Q := ⟨_, Nat.le_ceil _⟩
  have hQ0 : (0 : ℝ) < Q := by
    have : 0 < b * (2 * c₃) ^ d := mul_pos hb (pow_pos (by linarith) _)
    linarith [Nat.cast_nonneg (α := ℝ) D]
  obtain ⟨E, hE1, hE⟩ : ∃ E : ℝ, 1 ≤ E ∧ Q * b / a ≤ E :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨F, hF1, hF⟩ : ∃ F : ℝ, 1 ≤ F ∧ 2 * (Q * b) ≤ F :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hE0 : 0 < E := one_pos.trans_le hE1
  have hF0 : 0 < F := one_pos.trans_le hF1
  obtain ⟨c₁, hc₁0, h100, h64, h2F⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ c₃ / 100 ∧ c ≤ c₃ / (64 * E) ∧
      c ≤ 1 / (2 * F) := by
    refine ⟨min (c₃ / 100) (min (c₃ / (64 * E)) (1 / (2 * F))), ?_, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨c₁, c₃, D, Q, hc₁0, hc₃, h100, h2, hD, hQ, ?_, ?_⟩
  · have h1 : 4 * c₁ ≤ c₃ / 16 / E := by
      rw [show c₃ / 16 / E = 4 * (c₃ / (64 * E)) by ring]
      linarith
    have h3 : (4 * c₁) ^ d ≤ (c₃ / 16) ^ d / E := by
      refine (pow_le_pow_left₀ (by positivity) h1 d).trans ?_
      rw [div_pow]
      exact div_le_div_of_nonneg_left (by positivity) hE0 (le_self_pow₀ hE1 hd.ne')
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ hE0]
    rw [div_le_iff₀ ha] at hE
    exact (mul_le_mul_of_nonneg_right hE (by positivity)).trans_eq (by ring)
  · have h1 : 2 * c₁ ≤ 1 / F := by
      rw [show 1 / F = 2 * (1 / (2 * F)) by ring]
      linarith
    have h3 : (2 * c₁) ^ d ≤ 1 / F :=
      (pow_le_of_le_one (by positivity) (h1.trans (div_le_self zero_le_one hF1)) hd.ne').trans h1
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
    rw [mul_one_div, div_le_iff₀ hF0]
    linarith

/-- A maximal `δ`-separated family of points of a compact space. The first part of the proof is
copied from `RealSampling.exists_finset_separated_cover` of the project MR3805019 (Apache-2.0). -/
private theorem exists_net (X : Type*) [MetricSpace X] [CompactSpace X] {δ : ℝ} (hδ : 0 < δ)
    (s : Set X) : ∃ t : Finset X, ↑t ⊆ s ∧ (∀ a ∈ t, ∀ b ∈ t, a ≠ b → δ ≤ dist a b) ∧
      ∀ y ∈ s, ∃ a ∈ t, dist y a < δ := by
  classical
  obtain ⟨u, -, hu, hcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X)) (half_pos hδ)
  let P : ℕ → Prop := fun j ↦ ∃ t : Finset X, ↑t ⊆ s ∧
    (∀ a ∈ t, ∀ b ∈ t, a ≠ b → δ ≤ dist a b) ∧ t.card = j
  have hbound : ∀ j, P j → j ≤ hu.toFinset.card := by
    rintro j ⟨t, -, ht, rfl⟩
    have h : ∀ a : X, ∃ c ∈ hu.toFinset, a ∈ ball c (δ / 2) := fun a ↦ by
      have := hcov (mem_univ a)
      simpa only [mem_iUnion, exists_prop, Finite.mem_toFinset] using this
    choose c hc hac using h
    refine Finset.card_le_card_of_injOn c (fun a _ ↦ hc a) fun a ha b hb hab ↦ ?_
    by_contra hne
    have h1 := hac b
    rw [← hab, mem_ball] at h1
    have h2 := dist_triangle_right a b (c a)
    have h3 := mem_ball.1 (hac a)
    exact (ht a ha b hb hne).not_gt (by linarith)
  have h0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
  obtain ⟨t, hts, ht, hcard⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le hu.toFinset.card) h0
  refine ⟨t, hts, ht, fun y hy ↦ ?_⟩
  by_contra! hfar
  have hyt : y ∉ t := fun h ↦ hδ.not_ge (by simpa using hfar y h)
  have hP : P (t.card + 1) := by
    refine ⟨insert y t, ?_, fun a ha b hb hab ↦ ?_, Finset.card_insert_of_notMem hyt⟩
    · rw [Finset.coe_insert]
      exact insert_subset hy hts
    · rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact absurd rfl hab
      · exact hfar b hb'
      · rw [dist_comm]; exact hfar a ha'
      · exact ht a ha' b hb' hab
  have := Nat.le_findGreatest (hbound _ hP) hP
  omega

section Metric

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [IsFiniteMeasure μ]

/-- Some radius in any interval gives null spheres around countably many points. -/
private theorem exists_radius {ι : Type*} [Countable ι] (z : ι → X) {u v : ℝ} (huv : u < v) :
    ∃ r ∈ Ioo u v, ∀ i, μ (sphere (z i) r) = 0 := by
  have h : (⋃ i, {t : ℝ | 0 < μ {x | dist x (z i) = t}}).Countable :=
    countable_iUnion fun i => Measure.countable_meas_level_set_pos
      (continuous_id.dist continuous_const).measurable
  obtain ⟨r, hr, hr'⟩ : ∃ r ∈ Ioo u v, r ∉ ⋃ i, {t : ℝ | 0 < μ {x | dist x (z i) = t}} := by
    by_contra! H
    exact (Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 huv)) (h.mono H)
  refine ⟨r, hr, fun i => ?_⟩
  by_contra hne
  exact hr' (mem_iUnion.2 ⟨i, pos_iff_ne_zero.2 hne⟩)

omit [IsFiniteMeasure μ] in
private theorem good_ball {x : X} {r : ℝ} (h : μ (sphere x r) = 0) : Good μ (ball x r) :=
  ⟨measurableSet_ball, measure_mono_null frontier_ball_subset_sphere h⟩

/-! ### Cells -/

/-- Step 2: a partition of the space into good cells around the points of a net. -/
private theorem exists_cells {K : ℕ} (y : Fin K → X) {δ : ℝ} (hδ : 0 < δ)
    (hsep : Pairwise fun k j => δ ≤ dist (y k) (y j)) (hcov : ∀ x, ∃ k, dist x (y k) < δ) :
    ∃ V : Fin K → Set X, (∀ k, Good μ (V k)) ∧ Pairwise (Function.onFun Disjoint V) ∧
      (∀ x, ∃ k, x ∈ V k) ∧ (∀ k, ball (y k) (δ / 8) ⊆ V k) ∧
        ∀ k, V k ⊆ ball (y k) (2 * δ) := by
  obtain ⟨r, hr, hr0⟩ := exists_radius (μ := μ) y (show δ < 2 * δ by linarith)
  obtain ⟨s, hs, hs0⟩ := exists_radius (μ := μ) y (show δ / 8 < δ / 4 by linarith)
  have hcore : Pairwise (Function.onFun Disjoint fun k => ball (y k) s) := fun k j h =>
    ball_disjoint_ball (by linarith [hsep h, hs.2])
  set C := ⋃ j, ball (y j) s
  set V : Fin K → Set X := fun k =>
    ball (y k) s ∪ (ball (y k) r \ (C ∪ ⋃ j ∈ Finset.Iio k, ball (y j) r))
  have hCk : ∀ k, ball (y k) s ⊆ C := fun k => subset_iUnion (fun j => ball (y j) s) k
  have hlt : ∀ k j, k < j → Disjoint (V k) (V j) := by
    intro k j h
    refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨hcore h.ne, ?_⟩,
      disjoint_union_right.2 ⟨?_, ?_⟩⟩
    · exact disjoint_sdiff_self_right.mono_left ((hCk k).trans subset_union_left)
    · exact disjoint_sdiff_self_left.mono_right ((hCk j).trans subset_union_left)
    · refine disjoint_sdiff_self_right.mono_left (sdiff_subset.trans (subset_union_of_subset_right
        ?_ _))
      exact subset_biUnion_of_mem (u := fun i => ball (y i) r) (Finset.mem_Iio.2 h)
  refine ⟨V, fun k => ?_, fun k j h => ?_, fun x => ?_, fun k => ?_, fun k => ?_⟩
  · exact (good_ball (hs0 k)).union ((good_ball (hr0 k)).diff
      ((Good.iUnion fun j => good_ball (hs0 j)).union
        (Good.biUnion _ fun j _ => good_ball (hr0 j))))
  · rcases lt_or_gt_of_ne h with h | h
    exacts [hlt k j h, (hlt j k h).symm]
  · by_cases hx : x ∈ C
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      exact ⟨k, Or.inl hk⟩
    classical
    set I := Finset.univ.filter fun k => x ∈ ball (y k) r with hI
    have hmem : ∀ k, k ∈ I ↔ x ∈ ball (y k) r := fun k => by simp [hI]
    have hne : I.Nonempty := by
      obtain ⟨k, hk⟩ := hcov x
      exact ⟨k, (hmem k).2 (mem_ball.2 (hk.trans hr.1))⟩
    refine ⟨I.min' hne, Or.inr ⟨(hmem _).1 (I.min'_mem hne), ?_⟩⟩
    rintro (h | h)
    · exact hx h
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
    exact (Finset.mem_Iio.1 hj).not_ge (I.min'_le j ((hmem j).2 hxj))
  · exact (ball_subset_ball hs.1.le).trans subset_union_left
  · exact union_subset (ball_subset_ball (by linarith [hs.2]))
      (sdiff_subset.trans (ball_subset_ball hr.2.le))

/-! ### Graph -/

omit [MeasurableSpace X] [BorelSpace X] in
/-- Step 3: the graph of the points of a net which are closer than `2δ` is connected. -/
private theorem exists_graph [ConnectedSpace X] {K : ℕ} (y : Fin K → X) {δ : ℝ} (hδ : 0 < δ)
    (hcov : ∀ x, ∃ k, dist x (y k) < δ) :
    ∃ G : SimpleGraph (Fin K), G.Connected ∧
      ∀ k j, G.Adj k j ↔ k ≠ j ∧ dist (y k) (y j) < 2 * δ := by
  let G : SimpleGraph (Fin K) :=
    { Adj := fun k j => k ≠ j ∧ dist (y k) (y j) < 2 * δ
      symm := ⟨fun k j h => ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
      loopless := ⟨fun k h => h.1 rfl⟩ }
  have hne : Nonempty (Fin K) := by
    obtain ⟨x⟩ : Nonempty X := inferInstance
    exact (hcov x).nonempty
  refine ⟨G, ⟨fun k j => ?_⟩, fun _ _ => Iff.rfl⟩
  by_contra hkj
  set U := ⋃ i ∈ {i | G.Reachable k i}, ball (y i) δ
  set W := ⋃ i ∈ {i | ¬G.Reachable k i}, ball (y i) δ
  have hUW : Disjoint U W := by
    refine disjoint_left.2 fun x hxU hxW => ?_
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hxU
    obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hxW
    have hil : i ≠ l := fun h => hl (h ▸ hi)
    have hd : dist (y i) (y l) < 2 * δ := by
      have := dist_triangle_left (y i) (y l) x
      linarith [mem_ball.1 hxi, mem_ball.1 hxl]
    exact hl (SimpleGraph.Reachable.trans hi (SimpleGraph.Adj.reachable (show G.Adj i l from
      ⟨hil, hd⟩)))
  have hsub : univ ⊆ U := by
    refine isPreconnected_univ.subset_left_of_subset_union
      (isOpen_biUnion fun _ _ => isOpen_ball) (isOpen_biUnion fun _ _ => isOpen_ball) hUW
      (fun x _ => ?_) ⟨y k, mem_univ _, mem_biUnion (x := k) (SimpleGraph.Reachable.refl k)
        (mem_ball_self hδ)⟩
    obtain ⟨i, hi⟩ := hcov x
    by_cases h : G.Reachable k i
    exacts [Or.inl (mem_biUnion h (mem_ball.2 hi)), Or.inr (mem_biUnion h (mem_ball.2 hi))]
  exact disjoint_left.1 hUW (hsub (mem_univ (y j)))
    (mem_biUnion (x := j) hkj (mem_ball_self hδ))

/-- Packing: a point of a net has boundedly many neighbours. -/
private theorem card_neighbours_le {d : ℕ} {a b : ℝ} (ha : 0 < a)
    (hub : ∀ (x : X) (r : ℝ), 0 < r → μ.real (closedBall x r) ≤ b * r ^ d)
    (hlb : ∀ (x : X) (r : ℝ), 0 < r → r ≤ 1 → a * r ^ d ≤ μ.real (ball x r))
    {K : ℕ} (y : Fin K → X) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : Pairwise fun k j => δ ≤ dist (y k) (y j)) (k : Fin K) (S : Finset (Fin K))
    (hS : ∀ u ∈ S, dist (y u) (y k) < 2 * δ) : (S.card : ℝ) ≤ b * 6 ^ d / a := by
  have hdisj : (S : Set (Fin K)).PairwiseDisjoint fun u => ball (y u) (δ / 2) :=
    fun u _ v _ h => ball_disjoint_ball (by linarith [hsep h])
  have hsub : (⋃ u ∈ S, ball (y u) (δ / 2)) ⊆ closedBall (y k) (3 * δ) := by
    refine iUnion₂_subset fun u hu x hx => mem_closedBall.2 ?_
    have := dist_triangle x (y u) (y k)
    linarith [mem_ball.1 hx, hS u hu]
  have h1 : S.card * (a * (δ / 2) ^ d) ≤ b * (3 * δ) ^ d := by
    calc S.card * (a * (δ / 2) ^ d) = ∑ _u ∈ S, a * (δ / 2) ^ d := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ S, μ.real (ball (y u) (δ / 2)) :=
          Finset.sum_le_sum fun u _ => hlb _ _ (by positivity) (by linarith)
      _ = μ.real (⋃ u ∈ S, ball (y u) (δ / 2)) :=
          (measureReal_biUnion_finset hdisj fun _ _ => measurableSet_ball).symm
      _ ≤ μ.real (closedBall (y k) (3 * δ)) := measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ b * (3 * δ) ^ d := hub _ _ (by positivity)
  have h2 : b * (3 * δ) ^ d = b * 6 ^ d * (δ / 2) ^ d := by
    rw [mul_assoc, ← mul_pow]
    ring
  rw [h2, ← mul_assoc] at h1
  rw [le_div_iff₀ ha]
  exact le_of_mul_le_mul_right h1 (by positivity)

/-! ### Nuclei -/

omit [BorelSpace X] in
/-- A ball contains many separated points. -/
private theorem exists_sep_points [CompactSpace X] {d : ℕ} {a b : ℝ} (hb : 0 < b)
    (hub : ∀ (x : X) (r : ℝ), 0 < r → μ.real (closedBall x r) ≤ b * r ^ d)
    (hlb : ∀ (x : X) (r : ℝ), 0 < r → r ≤ 1 → a * r ^ d ≤ μ.real (ball x r))
    (x : X) {r s : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hs : 0 < s) (Q : ℕ)
    (hQ : Q * b * s ^ d ≤ a * r ^ d) :
    ∃ z : Fin Q → X, (∀ l, z l ∈ ball x r) ∧ Pairwise fun l l' => s ≤ dist (z l) (z l') := by
  obtain ⟨t, hts, htsep, htcov⟩ := exists_net X hs (ball x r)
  have hsub : ball x r ⊆ ⋃ c ∈ t, closedBall c s := fun w hw => by
    obtain ⟨c, hc, h⟩ := htcov w hw
    exact mem_biUnion hc (mem_closedBall.2 h.le)
  have h1 : a * r ^ d ≤ t.card * (b * s ^ d) := by
    calc a * r ^ d ≤ μ.real (ball x r) := hlb _ _ hr hr1
      _ ≤ μ.real (⋃ c ∈ t, closedBall c s) := measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ c ∈ t, μ.real (closedBall c s) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _c ∈ t, b * s ^ d := Finset.sum_le_sum fun c _ => hub _ _ hs
      _ = t.card * (b * s ^ d) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hQt : Q ≤ t.card := by
    have : (Q : ℝ) * (b * s ^ d) ≤ t.card * (b * s ^ d) := by
      rw [← mul_assoc]
      exact hQ.trans h1
    exact_mod_cast le_of_mul_le_mul_right this (mul_pos hb (pow_pos hs _))
  let e : Fin Q → t := fun l => t.equivFin.symm (Fin.castLE hQt l)
  have he : Function.Injective e := t.equivFin.symm.injective.comp (Fin.castLE_injective hQt)
  exact ⟨fun l => e l, fun l => hts (e l).property, fun l l' h =>
    htsep _ (e l).property _ (e l').property fun hc => h (he (Subtype.ext hc))⟩

/-- Step 5: in the cell of each point of the net, disjoint balls of radius comparable to the
distance of the points, with small total measure. -/
private theorem exists_nuclei [CompactSpace X] {d : ℕ} {a b : ℝ} (hb : 0 < b)
    (hub : ∀ (x : X) (r : ℝ), 0 < r → μ.real (closedBall x r) ≤ b * r ^ d)
    (hlb : ∀ (x : X) (r : ℝ), 0 < r → r ≤ 1 → a * r ^ d ≤ μ.real (ball x r))
    {c₁ c₃ ν : ℝ} (hc₁ : 0 < c₁) (hν : 0 < ν) (hc13 : c₁ ≤ c₃ / 100) (hδ1 : c₃ * ν ≤ 1)
    {Q : ℕ} (hQ1 : Q * b * (4 * c₁) ^ d ≤ a * (c₃ / 16) ^ d)
    (hQ2 : Q * b * (2 * c₁) ^ d ≤ 1 / 2)
    {K : ℕ} (y : Fin K → X) (q : Fin K → ℕ) (hq : ∀ k, q k ≤ Q) :
    ∃ (z : (k : Fin K) → Fin (q k) → X) (B : (k : Fin K) → Fin (q k) → Set X),
      (∀ k l, Good μ (B k l)) ∧ (∀ k, Pairwise (Function.onFun Disjoint (B k))) ∧
      (∀ k l, ball (z k l) (c₁ * ν) ⊆ B k l) ∧ (∀ k l, B k l ⊆ ball (y k) (c₃ * ν / 8)) ∧
      (∀ k l, dist (z k l) (y k) < c₃ * ν / 16) ∧ (∀ k, ∑ l, μ.real (B k l) ≤ ν ^ d / 2) := by
  have hc₃ : 0 < c₃ := by linarith
  have h : ∀ k, ∃ z : Fin Q → X, (∀ l, z l ∈ ball (y k) (c₃ * ν / 16)) ∧
      Pairwise fun l l' => 4 * c₁ * ν ≤ dist (z l) (z l') := fun k => by
    refine exists_sep_points hb hub hlb (y k) (by positivity) (by linarith) (by positivity) Q ?_
    have := mul_le_mul_of_nonneg_right hQ1 (pow_nonneg hν.le d)
    rwa [mul_assoc, ← mul_pow, mul_assoc a, ← mul_pow, div_mul_eq_mul_div] at this
  choose z hz hzsep using h
  have hν1 : c₁ * ν < 2 * c₁ * ν := by
    have := mul_pos hc₁ hν
    linarith
  obtain ⟨ρ, hρ, hρ0⟩ := exists_radius (μ := μ) (fun p : Fin K × Fin Q => z p.1 p.2) hν1
  have hρ0' : 0 < ρ := (mul_pos hc₁ hν).trans hρ.1
  have h13 : c₁ * ν ≤ c₃ / 100 * ν := mul_le_mul_of_nonneg_right hc13 hν.le
  refine ⟨fun k l => z k (Fin.castLE (hq k) l), fun k l => ball (z k (Fin.castLE (hq k) l)) ρ,
    fun k l => good_ball (hρ0 (k, _)), fun k l l' h => ?_, fun k l => ball_subset_ball hρ.1.le,
    fun k l => ?_, fun k l => hz _ _, fun k => ?_⟩
  · refine ball_disjoint_ball ?_
    have := hzsep k ((Fin.castLE_injective (hq k)).ne h)
    linarith [hρ.2]
  · refine ball_subset_ball' ?_
    have := mem_ball.1 (hz k (Fin.castLE (hq k) l))
    have := mul_pos hc₃ hν
    linarith [hρ.2]
  · have h1 : ∀ l : Fin (q k), μ.real (ball (z k (Fin.castLE (hq k) l)) ρ)
        ≤ b * (2 * c₁) ^ d * ν ^ d := fun l => by
      rw [mul_assoc, ← mul_pow]
      exact (measureReal_mono (ball_subset_closedBall.trans
        (closedBall_subset_closedBall hρ.2.le))).trans (hub _ _ (hρ0'.trans hρ.2))
    refine (Finset.sum_le_sum fun l _ => h1 l).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : (q k : ℝ) * (b * (2 * c₁) ^ d) ≤ 1 / 2 := by
      rw [← mul_assoc]
      refine le_trans ?_ hQ2
      have : (q k : ℝ) ≤ Q := by exact_mod_cast hq k
      gcongr
    exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right h2 (pow_nonneg hν.le d)).trans
      (le_of_eq (by ring)))

/-! ### Flow -/

/-- Only the neighbours of a vertex send something to it. -/
private theorem sum_children_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {par : V → V} {φ : V → ℝ} (hφ : ∀ u, φ u < 1)
    (hpar : ∀ u, G.Adj u (par u) ∨ (par u = u ∧ φ u = 0)) (k : V) :
    ∑ u with par u = k, φ u ≤ (Finset.univ.filter fun u => G.Adj u k).card := by
  rw [Finset.cast_card, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases hu : par u = k
  · rcases hpar u with h | ⟨-, h⟩
    · rw [hu] at h
      rw [ite_eq_left hu, ite_eq_left h]
      exact (hφ u).le
    · rw [ite_eq_left hu, h]
      split_ifs <;> norm_num
  · rw [ite_eq_right hu]
    split_ifs <;> norm_num

/-- Step 4: integers `q k`, obtained from the measures `N μ(V k)` of the cells by moving amounts in
`[0, 1)` along the edges of the graph. -/
private theorem exists_flow [IsProbabilityMeasure μ] {d : ℕ} {a b : ℝ} (ha : 0 < a)
    (hub : ∀ (x : X) (r : ℝ), 0 < r → μ.real (closedBall x r) ≤ b * r ^ d)
    (hlb : ∀ (x : X) (r : ℝ), 0 < r → r ≤ 1 → a * r ^ d ≤ μ.real (ball x r))
    {K N : ℕ} (hN : 0 < N) (y : Fin K → X) {c₃ ν : ℝ} (hδ : 0 < c₃ * ν) (hδ1 : c₃ * ν ≤ 1)
    (hνN : (N : ℝ) * ν ^ d = 1) (hsep : Pairwise fun k j => c₃ * ν ≤ dist (y k) (y j))
    {G : SimpleGraph (Fin K)} (hG : G.Connected)
    (hadj : ∀ k j, G.Adj k j ↔ k ≠ j ∧ dist (y k) (y j) < 2 * (c₃ * ν))
    {V : Fin K → Set X} (hVm : ∀ k, MeasurableSet (V k))
    (hVd : Pairwise (Function.onFun Disjoint V)) (hVc : ∀ x, ∃ k, x ∈ V k)
    (hVsub : ∀ k, V k ⊆ ball (y k) (2 * (c₃ * ν))) (hVlow : ∀ k, 2 / (N : ℝ) ≤ μ.real (V k))
    {D Q : ℕ} (hD : b * 6 ^ d / a ≤ D) (hQ : b * (2 * c₃) ^ d + D ≤ Q) :
    ∃ (par : Fin K → Fin K) (φ : Fin K → ℝ) (q : Fin K → ℕ), (∀ k, 0 ≤ φ k ∧ φ k < 1) ∧
      (∀ k, par k = k → φ k = 0) ∧ (∀ k, dist (y k) (y (par k)) < 2 * (c₃ * ν)) ∧
      (∀ k, q k ≤ Q) ∧ ∑ k, q k = N ∧
      ∀ k, (q k : ℝ) = N * μ.real (V k) - φ k + ∑ u with par u = k, φ u := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have htot : ∑ k, (N : ℝ) * μ.real (V k) = N := by
    rw [← Finset.mul_sum, ← measureReal_iUnion_fintype hVd hVm,
      iUnion_eq_univ_iff.2 hVc, probReal_univ, mul_one]
  obtain ⟨par, φ, hφ, hpar, hq⟩ := exists_integer_flow hG (fun k => (N : ℝ) * μ.real (V k))
    ⟨N, by rw [htot, Int.cast_natCast]⟩
  choose q hq using hq
  have hφpar : ∀ k, par k = k → φ k = 0 := fun k h => by
    rcases hpar k with h' | h'
    exacts [absurd h.symm h'.ne, h'.2]
  have hlow : ∀ k, (2 : ℝ) ≤ N * μ.real (V k) := fun k => by
    have := hVlow k
    rwa [div_le_iff₀' hNR] at this
  have hq0 : ∀ k, 0 ≤ q k := fun k => by
    have h1 : (0 : ℝ) ≤ q k := by
      rw [← hq k]
      have := Finset.sum_nonneg fun u (_ : u ∈ Finset.univ.filter fun u => par u = k) => (hφ u).1
      linarith [hlow k, (hφ k).2]
    exact_mod_cast h1
  have hcast : ∀ k, (((q k).toNat : ℕ) : ℝ) = q k := fun k => by
    exact_mod_cast Int.toNat_of_nonneg (hq0 k)
  have hrel : ∀ k, (((q k).toNat : ℕ) : ℝ)
      = N * μ.real (V k) - φ k + ∑ u with par u = k, φ u := fun k => by rw [hcast, hq k]
  have hdist : ∀ k, dist (y k) (y (par k)) < 2 * (c₃ * ν) := fun k => by
    rcases hpar k with h | ⟨h, -⟩
    · exact ((hadj _ _).1 h).2
    · rw [h, dist_self]
      positivity
  refine ⟨par, φ, fun k => (q k).toNat, hφ, hφpar, hdist, fun k => ?_, ?_, hrel⟩
  · have hchild : ∑ u with par u = k, φ u ≤ D := by
      classical
      refine (sum_children_le (fun u => (hφ u).2) hpar k).trans
        ((card_neighbours_le ha hub hlb y hδ hδ1 hsep k _ fun u hu => ?_).trans hD)
      exact ((hadj _ _).1 (Finset.mem_filter.1 hu).2).2
    have hup : (N : ℝ) * μ.real (V k) ≤ b * (2 * c₃) ^ d := by
      have h1 : μ.real (V k) ≤ b * (2 * (c₃ * ν)) ^ d :=
        (measureReal_mono ((hVsub k).trans ball_subset_closedBall)).trans
          (hub _ _ (by positivity))
      refine (mul_le_mul_of_nonneg_left h1 hNR.le).trans_eq ?_
      rw [← mul_assoc 2, mul_pow]
      linear_combination (b * (2 * c₃) ^ d) * hνN
    have : (((q k).toNat : ℕ) : ℝ) ≤ Q := by
      rw [hrel k]
      linarith [(hφ k).1]
    exact_mod_cast this
  · have : ∑ k, (((q k).toNat : ℕ) : ℝ) = N := by
      simp only [hrel, Finset.sum_add_distrib, Finset.sum_sub_distrib, htot,
        Finset.sum_fiberwise]
      ring
    exact_mod_cast this

/-! ### Pieces -/

/-- Steps 6 and 7: after the flow, good disjoint sets `W k` of measure `q k / N` which contain the
nuclei and stay close to the cells. -/
private theorem exists_moved_cells {g : X → ℝ} (hg : Continuous g) (hg0 : ∀ c, μ (g ⁻¹' {c}) = 0)
    {K N : ℕ} {V S : Fin K → Set X} (hV : ∀ k, Good μ (V k))
    (hVd : Pairwise (Function.onFun Disjoint V)) (hS : ∀ k, Good μ (S k)) (hSV : ∀ k, S k ⊆ V k)
    {par : Fin K → Fin K} {φ : Fin K → ℝ} {q : Fin K → ℕ} (hφ : ∀ k, 0 ≤ φ k)
    (hφpar : ∀ k, par k = k → φ k = 0) (hroom : ∀ k, φ k / N ≤ μ.real (V k \ S k))
    (hrel : ∀ k, (q k : ℝ) = N * μ.real (V k) - φ k + ∑ u with par u = k, φ u)
    (hN : 0 < N) :
    ∃ W : Fin K → Set X, (∀ k, Good μ (W k)) ∧ Pairwise (Function.onFun Disjoint W) ∧
      (∀ k, S k ⊆ W k) ∧ (∀ k x, x ∈ W k → x ∈ V k ∨ ∃ u, par u = k ∧ x ∈ V u) ∧
        ∀ k, μ.real (W k) = q k / N := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h : ∀ k, ∃ L ⊆ V k \ S k, Good μ L ∧ μ.real L = φ k / N := fun k =>
    exists_good_subset hg hg0 ((hV k).diff (hS k)) (div_nonneg (hφ k) hNR.le) (hroom k)
  choose L hLsub hL hLμ using h
  have hLV : ∀ k, L k ⊆ V k := fun k => (hLsub k).trans sdiff_subset
  have hLd : Pairwise (Function.onFun Disjoint L) := fun i j h => (hVd h).mono (hLV i) (hLV j)
  set I : Fin K → Finset (Fin K) := fun k => Finset.univ.filter fun u => par u = k ∧ u ≠ k with hI
  have hmem : ∀ k u, u ∈ I k ↔ par u = k ∧ u ≠ k := fun k u => by simp [hI]
  have heq : ∀ u v x, x ∈ V u → x ∈ V v → u = v := fun u v x hu hv => by
    by_contra h
    exact disjoint_left.1 (hVd h) hu hv
  set W : Fin K → Set X := fun k => (V k \ L k) ∪ ⋃ u ∈ I k, L u
  have hchar : ∀ k x, x ∈ W k → (x ∈ V k ∧ x ∉ L k) ∨
      ∃ u, par u = k ∧ u ≠ k ∧ x ∈ L u := by
    rintro k x (h | h)
    · exact Or.inl h
    · obtain ⟨u, hu, hx⟩ := mem_iUnion₂.1 h
      exact Or.inr ⟨u, ((hmem _ _).1 hu).1, ((hmem _ _).1 hu).2, hx⟩
  refine ⟨W, fun k => ((hV k).diff (hL k)).union (Good.biUnion _ fun u _ => hL u),
    fun k j h => disjoint_left.2 fun x hk hj => ?_, fun k x hx => ?_,
    fun k x hx => ?_, fun k => ?_⟩
  · rcases hchar k x hk with ⟨h1, h1'⟩ | ⟨u, hu, -, hxu⟩ <;>
      rcases hchar j x hj with ⟨h2, h2'⟩ | ⟨v, hv, -, hxv⟩
    · exact h (heq _ _ _ h1 h2)
    · obtain rfl := heq _ _ _ h1 (hLV _ hxv)
      exact h1' hxv
    · obtain rfl := heq _ _ _ h2 (hLV _ hxu)
      exact h2' hxu
    · obtain rfl := heq _ _ _ (hLV _ hxu) (hLV _ hxv)
      exact h (hu.symm.trans hv)
  · exact mem_union_left _ (mem_sdiff_of_mem (hSV k hx) fun h => (hLsub k h).2 hx)
  · rcases hchar k x hx with ⟨h1, -⟩ | ⟨u, hu, -, hxu⟩
    exacts [Or.inl h1, Or.inr ⟨u, hu, hLV _ hxu⟩]
  · have hdisj : Disjoint (V k \ L k) (⋃ u ∈ I k, L u) :=
      disjoint_iUnion₂_right.2 fun u hu =>
        (hVd ((hmem _ _).1 hu).2.symm).mono sdiff_subset (hLV u)
    have hsum : ∑ u ∈ I k, φ u = ∑ u with par u = k, φ u := by
      simp only [hI, ← Finset.filter_filter]
      refine Finset.sum_filter_of_ne fun u hu h huk => h (hφpar u ?_)
      rw [(Finset.mem_filter.1 hu).2, huk]
    rw [measureReal_union hdisj (Good.biUnion _ fun u _ => hL u).1 (measure_ne_top _ _)
        (measure_ne_top _ _),
      measureReal_sdiff (hLV k) (hL k).1,
      measureReal_biUnion_finset (hLd.set_pairwise _) fun u _ => (hL u).1, hLμ]
    simp only [hLμ]
    rw [← Finset.sum_div, hsum, hrel k]
    field_simp

/-- Steps 6 and 7: the good disjoint sets of measure `1 / N`, each containing a nucleus. -/
private theorem exists_pieces {g : X → ℝ} (hg : Continuous g) (hg0 : ∀ c, μ (g ⁻¹' {c}) = 0)
    {K N : ℕ} (hN : 0 < N) {V : Fin K → Set X} (hV : ∀ k, Good μ (V k))
    (hVd : Pairwise (Function.onFun Disjoint V)) (hVlow : ∀ k, 2 / (N : ℝ) ≤ μ.real (V k))
    {par : Fin K → Fin K} {φ : Fin K → ℝ} {q : Fin K → ℕ} (hφ : ∀ k, 0 ≤ φ k ∧ φ k < 1)
    (hφpar : ∀ k, par k = k → φ k = 0)
    (hrel : ∀ k, (q k : ℝ) = N * μ.real (V k) - φ k + ∑ u with par u = k, φ u)
    {B : (k : Fin K) → Fin (q k) → Set X} (hB : ∀ k l, Good μ (B k l))
    (hBd : ∀ k, Pairwise (Function.onFun Disjoint (B k))) (hBV : ∀ k l, B k l ⊆ V k)
    (hBμ : ∀ k, ∑ l, μ.real (B k l) ≤ 1 / (2 * N)) :
    ∃ A : (Σ k, Fin (q k)) → Set X, (∀ i, Good μ (A i) ∧ B i.1 i.2 ⊆ A i ∧ μ.real (A i) = 1 / N ∧
      ∀ x ∈ A i, x ∈ V i.1 ∨ ∃ u, par u = i.1 ∧ x ∈ V u) ∧
        Pairwise (Function.onFun Disjoint A) := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hS : ∀ k, Good μ (⋃ l, B k l) := fun k => Good.iUnion (hB k)
  have hSV : ∀ k, (⋃ l, B k l) ⊆ V k := fun k => iUnion_subset (hBV k)
  have hroom : ∀ k, φ k / N ≤ μ.real (V k \ ⋃ l, B k l) := fun k => by
    rw [measureReal_sdiff (hSV k) (hS k).1, measureReal_iUnion_fintype (hBd k) fun l => (hB k l).1]
    have h1 : φ k / N ≤ 1 / N := div_le_div_of_nonneg_right (hφ k).2.le hNR.le
    have h2 : (1 : ℝ) / (2 * N) ≤ 1 / N :=
      one_div_le_one_div_of_le hNR (by linarith)
    have h3 : (2 : ℝ) / N = 1 / N + 1 / N := by ring
    linarith [hVlow k, hBμ k]
  obtain ⟨W, hW, hWd, hSW, hWV, hWμ⟩ := exists_moved_cells hg hg0 hV hVd hS hSV
    (fun k => (hφ k).1) hφpar hroom hrel hN
  have hBt : ∀ k l, μ.real (B k l) ≤ 1 / N := fun k l =>
    (Finset.single_le_sum (f := fun l => μ.real (B k l)) (fun _ _ => measureReal_nonneg)
      (Finset.mem_univ l)).trans ((hBμ k).trans (one_div_le_one_div_of_le hNR (by linarith)))
  have h : ∀ k, ∃ A : Fin (q k) → Set X,
      (∀ l, Good μ (A l) ∧ B k l ⊆ A l ∧ A l ⊆ W k ∧ μ.real (A l) = 1 / N) ∧
        Pairwise (Function.onFun Disjoint A) := fun k =>
    exists_cut_with_nuclei hg hg0 (hW k) (hB k) (hBd k)
      (fun l => (subset_iUnion (B k) l).trans (hSW k)) (hBt k) (by rw [hWμ, mul_one_div])
  choose A hA hAd using h
  refine ⟨fun i => A i.1 i.2, fun i => ⟨(hA _ _).1, (hA _ _).2.1, (hA _ _).2.2.2,
    fun x hx => hWV _ _ ((hA _ _).2.2.1 hx)⟩, ?_⟩
  rintro ⟨k, l⟩ ⟨j, m⟩ h
  by_cases hkj : k = j
  · subst hkj
    exact hAd k fun hlm => h (congrArg (Sigma.mk k) hlm)
  · exact (hWd hkj).mono (hA k l).2.2.1 (hA j m).2.2.1

omit [MeasurableSpace X] [BorelSpace X] in
/-- A point of the cell `k`, or of a cell which sends something to `k`, is close to `y k`. -/
private theorem dist_le_of_mem_cells {K : ℕ} {y : Fin K → X} {δ : ℝ} {V : Fin K → Set X}
    (hVsub : ∀ k, V k ⊆ ball (y k) (2 * δ)) {par : Fin K → Fin K}
    (hpar : ∀ k, dist (y k) (y (par k)) < 2 * δ) (k : Fin K) {x : X}
    (hx : x ∈ V k ∨ ∃ u, par u = k ∧ x ∈ V u) : dist x (y k) ≤ 4 * δ := by
  have hδ : 0 < 2 * δ := dist_nonneg.trans_lt (hpar k)
  rcases hx with h | ⟨u, hu, h⟩
  · have := mem_ball.1 (hVsub _ h)
    linarith
  · have h1 := mem_ball.1 (hVsub _ h)
    have h2 := hpar u
    rw [hu] at h2
    linarith [dist_triangle x (y u) (y k)]

/-! ### Closures -/

omit [BorelSpace X] in
/-- Step 8: the closures of `N` disjoint good sets of measure `1 / N` form a partition. -/
private theorem closure_partition [OpensMeasurableSpace X] [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] {N : ℕ} (hN : 0 < N) {A : Fin N → Set X} (hA : ∀ i, Good μ (A i))
    (hAd : Pairwise (Function.onFun Disjoint A)) (hAμ : ∀ i, μ.real (A i) = 1 / N) :
    (∀ i, IsClosed (closure (A i)) ∧ μ (closure (A i)) = (N : ℝ≥0∞)⁻¹) ∧
      ⋃ i, closure (A i) = univ ∧ ∀ i j, i ≠ j → μ (closure (A i) ∩ closure (A j)) = 0 := by
  have hcl : ∀ i, μ (closure (A i)) = μ (A i) := fun i =>
    measure_closure_of_null_frontier (hA i).2
  refine ⟨fun i => ⟨isClosed_closure, ?_⟩, ?_, fun i j h => ?_⟩
  · rw [hcl, ← ofReal_measureReal, hAμ, one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hN),
      ENNReal.ofReal_natCast]
  · have hclosed : IsClosed (⋃ i, closure (A i)) := isClosed_iUnion_of_finite fun _ =>
      isClosed_closure
    have h1 : μ.real (⋃ i, A i) = 1 := by
      rw [measureReal_iUnion_fintype hAd fun i => (hA i).1]
      simp [hAμ, (Nat.cast_pos.2 hN : (0 : ℝ) < N).ne']
    have h2 : μ (⋃ i, closure (A i))ᶜ = 0 := by
      rw [← measureReal_eq_zero_iff, probReal_compl_eq_one_sub hclosed.measurableSet, sub_eq_zero]
      exact le_antisymm (h1.ge.trans (measureReal_mono (iUnion_mono fun _ => subset_closure)))
        measureReal_le_one
    exact compl_empty_iff.1 ((hclosed.isOpen_compl.measure_eq_zero_iff μ).1 h2)
  · have hsub : closure (A i) ∩ closure (A j)
        ⊆ (A i ∩ A j) ∪ (frontier (A i) ∪ frontier (A j)) := by
      rintro x ⟨hi, hj⟩
      rw [closure_eq_self_union_frontier] at hi hj
      rcases hi with hi | hi
      · rcases hj with hj | hj
        exacts [Or.inl ⟨hi, hj⟩, Or.inr (Or.inr hj)]
      · exact Or.inr (Or.inl hi)
    refine measure_mono_null hsub (measure_union_null ?_ (measure_union_null (hA i).2 (hA j).2))
    rw [(hAd h).inter_eq, measure_empty]

end Metric

/-! ### The partition -/

section Main

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {d : ℕ} {a b : ℝ}

omit [BorelSpace X] in
/-- A lower Ahlfors bound makes the measure positive on open sets. -/
private theorem isOpenPosMeasure_of_lower (ha : 0 < a)
    (hlb : ∀ (x : X) (r : ℝ), 0 < r → r ≤ 1 → a * r ^ d ≤ μ.real (ball x r)) :
    μ.IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x, hx⟩ h0 => ?_⟩
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU x hx
  have h1 := hlb x (min ε 1) (lt_min hε one_pos) (min_le_right _ _)
  have h2 : μ.real (ball x (min ε 1)) = 0 := (measureReal_eq_zero_iff).2
    (measure_mono_null ((ball_subset_ball (min_le_left _ _)).trans hsub) h0)
  exact (mul_pos ha (pow_pos (lt_min hε one_pos) d)).not_ge (h2 ▸ h1)

/-- The scale `ν = N^{-1/d}`. -/
private theorem scale_spec {c₃ : ℝ} (hc₃ : 0 < c₃) (hd : 0 < d) {N : ℕ} (hN0 : 0 < N)
    (hN : (4 * c₃) ^ d ≤ N) {ν : ℝ} (hν : ν = (N : ℝ) ^ (-(1 / d : ℝ))) :
    0 < ν ∧ (N : ℝ) * ν ^ d = 1 ∧ 4 * c₃ * ν ≤ 1 := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have hν0 : 0 < ν := hν ▸ Real.rpow_pos_of_pos hNR _
  have hνN : (N : ℝ) * ν ^ d = 1 := by
    have : ν ^ d = (N : ℝ)⁻¹ := by
      rw [hν, ← Real.rpow_natCast, ← Real.rpow_mul hNR.le, neg_mul,
        one_div_mul_cancel (Nat.cast_ne_zero.2 hd.ne'), Real.rpow_neg_one]
    rw [this, mul_inv_cancel₀ hNR.ne']
  refine ⟨hν0, hνN, (pow_le_one_iff_of_nonneg (by positivity) hd.ne').1 ?_⟩
  rw [mul_pow, ← hνN]
  exact mul_le_mul_of_nonneg_right hN (pow_nonneg hν0.le d)

/-- Step 1: a maximal `δ`-separated set, numbered. -/
private theorem exists_indexed_net (X : Type*) [MetricSpace X] [CompactSpace X] {δ : ℝ}
    (hδ : 0 < δ) : ∃ (K : ℕ) (y : Fin K → X), (Pairwise fun k j => δ ≤ dist (y k) (y j)) ∧
      ∀ x, ∃ k, dist x (y k) < δ := by
  obtain ⟨t, -, htsep, htcov⟩ := exists_net X hδ univ
  refine ⟨t.card, fun k => t.equivFin.symm k, fun k j h => ?_, fun x => ?_⟩
  · exact htsep _ (t.equivFin.symm k).property _ (t.equivFin.symm j).property fun hc =>
      h (t.equivFin.symm.injective (Subtype.ext hc))
  · obtain ⟨c, hc, h⟩ := htcov x (mem_univ _)
    exact ⟨t.equivFin ⟨c, hc⟩, by simpa using h⟩

/-- Steps 1 to 9 for a given `N`, with the constants of `exists_constants` and `ν = N^{-1/d}`. -/
private theorem exists_partition_at_scale [CompactSpace X] [ConnectedSpace X] {g : X → ℝ}
    (hg : Continuous g) (hg0 : ∀ c, μ (g ⁻¹' {c}) = 0) (ha : 0 < a) (hb : 0 < b)
    (hub : ∀ (x : X) (r : ℝ), 0 < r → μ.real (closedBall x r) ≤ b * r ^ d)
    (hlb : ∀ (x : X) (r : ℝ), 0 < r → r ≤ 1 → a * r ^ d ≤ μ.real (ball x r))
    {c₁ c₃ ν : ℝ} {D Q N : ℕ} (hc₁ : 0 < c₁) (hc₃ : 0 < c₃) (h13 : c₁ ≤ c₃ / 100)
    (h2 : 2 ≤ a * (c₃ / 8) ^ d) (hD : b * 6 ^ d / a ≤ D) (hQ : b * (2 * c₃) ^ d + D ≤ Q)
    (hQ1 : Q * b * (4 * c₁) ^ d ≤ a * (c₃ / 16) ^ d) (hQ2 : Q * b * (2 * c₁) ^ d ≤ 1 / 2)
    (hN0 : 0 < N) (hν : 0 < ν) (hνN : (N : ℝ) * ν ^ d = 1) (h4 : 4 * c₃ * ν ≤ 1) :
    ∃ R : Fin N → Set X,
      (∀ i, IsClosed (R i) ∧ μ (R i) = (N : ℝ≥0∞)⁻¹) ∧ ⋃ i, R i = univ ∧
        (∀ i j, i ≠ j → μ (R i ∩ R j) = 0) ∧
          ∀ i, ∃ x : X, ball x (c₁ * ν) ⊆ R i ∧ R i ⊆ closedBall x (5 * c₃ * ν) := by
  have := isOpenPosMeasure_of_lower ha hlb
  have hNR : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have hδ : 0 < c₃ * ν := mul_pos hc₃ hν
  have hδ1 : c₃ * ν ≤ 1 := by linarith
  obtain ⟨K, y, hsep, hcov⟩ := exists_indexed_net X hδ
  obtain ⟨V, hV, hVd, hVc, hVin, hVsub⟩ := exists_cells (μ := μ) y hδ hsep hcov
  have hVlow : ∀ k, 2 / (N : ℝ) ≤ μ.real (V k) := fun k => by
    refine le_trans ?_ ((hlb (y k) (c₃ * ν / 8) (by positivity) (by linarith)).trans
      (measureReal_mono (hVin k)))
    rw [div_le_iff₀ hNR, mul_div_right_comm, mul_pow]
    exact h2.trans_eq (by linear_combination (-(a * (c₃ / 8) ^ d)) * hνN)
  obtain ⟨G, hG, hadj⟩ := exists_graph y hδ hcov
  obtain ⟨par, φ, q, hφ, hφpar, hpar, hqQ, hqN, hrel⟩ := exists_flow ha hub hlb hN0 y hδ hδ1
    hνN hsep hG hadj (fun k => (hV k).1) hVd hVc hVsub hVlow hD hQ
  obtain ⟨z, B, hB, hBd, hBin, hBV, hz, hBμ⟩ := exists_nuclei (μ := μ) hb hub hlb hc₁ hν h13 hδ1
    hQ1 hQ2 y q hqQ
  have hBμ' : ∀ k, ∑ l, μ.real (B k l) ≤ 1 / (2 * N) := fun k => by
    refine (hBμ k).trans_eq ?_
    rw [eq_div_iff (by positivity)]
    linear_combination hνN
  obtain ⟨A, hA, hAd⟩ := exists_pieces hg hg0 hN0 hV hVd hVlow hφ hφpar hrel hB hBd
    (fun k l => (hBV k l).trans (hVin k)) hBμ'
  have e : Fin N ≃ Σ k, Fin (q k) := (Fintype.equivFinOfCardEq (by simp [hqN])).symm
  obtain ⟨hR, hRc, hRd⟩ := closure_partition (μ := μ) hN0 (A := fun i => A (e i))
    (fun i => (hA _).1) (fun i j h => hAd (e.injective.ne h)) (fun i => (hA _).2.2.1)
  refine ⟨fun i => closure (A (e i)), hR, hRc, hRd, fun i => ?_⟩
  refine ⟨z (e i).1 (e i).2, ((hBin _ _).trans (hA _).2.1).trans subset_closure,
    closure_minimal (fun x hx => mem_closedBall.2 ?_) isClosed_closedBall⟩
  have hxy := dist_le_of_mem_cells hVsub hpar _ ((hA (e i)).2.2.2 x hx)
  have := hz (e i).1 (e i).2
  rw [dist_comm] at this
  linarith [dist_triangle x (y (e i).1) (z (e i).1 (e i).2)]

end Main

/-- Existence of partitions into closed sets of measure `1 / N` with inner and outer balls of
radius comparable to `N^{-1/d}`. -/
theorem exists_partition_of_ahlfors {X : Type*} [MetricSpace X] [CompactSpace X]
    [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {g : X → ℝ} (hg : Continuous g) (hg0 : ∀ c, μ (g ⁻¹' {c}) = 0) {d : ℕ} (hd : 0 < d)
    {a b : ℝ} (ha : 0 < a) (hub : ∀ (x : X) (r : ℝ), 0 < r → μ.real (closedBall x r) ≤ b * r ^ d)
    (hlb : ∀ (x : X) (r : ℝ), 0 < r → r ≤ 1 → a * r ^ d ≤ μ.real (ball x r)) :
    ∃ (c₁ c₂ : ℝ) (N₀ : ℕ), 0 < c₁ ∧ 0 < c₂ ∧ ∀ N : ℕ, N₀ ≤ N → ∃ R : Fin N → Set X,
      (∀ i, IsClosed (R i) ∧ μ (R i) = (N : ℝ≥0∞)⁻¹) ∧ ⋃ i, R i = univ ∧
        (∀ i j, i ≠ j → μ (R i ∩ R j) = 0) ∧
          ∀ i, ∃ x : X, ball x (c₁ * (N : ℝ) ^ (-(1 / d : ℝ))) ⊆ R i ∧
            R i ⊆ closedBall x (c₂ * (N : ℝ) ^ (-(1 / d : ℝ))) := by
  have hb : 0 < b := by
    obtain ⟨x⟩ : Nonempty X := inferInstance
    have h1 := (hlb x 1 one_pos le_rfl).trans
      ((measureReal_mono ball_subset_closedBall).trans (hub x 1 one_pos))
    rw [one_pow, mul_one, mul_one] at h1
    exact ha.trans_le h1
  obtain ⟨c₁, c₃, D, Q, hc₁, hc₃, h13, h2, hD, hQ, hQ1, hQ2⟩ := exists_constants hd ha hb
  have hc₃0 : 0 < c₃ := one_pos.trans_le hc₃
  refine ⟨c₁, 5 * c₃, max 1 ⌈(4 * c₃) ^ d⌉₊, hc₁, by positivity, fun N hN => ?_⟩
  have hN0 : 0 < N := (le_max_left _ _).trans hN
  have hbig : (4 * c₃) ^ d ≤ N :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans hN))
  obtain ⟨hν, hνN, h4⟩ := scale_spec hc₃0 hd hN0 hbig rfl
  exact exists_partition_at_scale hg hg0 ha hb hub hlb hc₁ hc₃0 h13 h2 hD hQ hQ1 hQ2 hN0 hν hνN h4

end AlgebraicDesigns
