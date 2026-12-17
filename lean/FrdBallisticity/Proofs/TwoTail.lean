-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FrdBallisticity.Defs
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Order.Interval.Finset.Defs

/-!
# Proposition 8.6, first paragraph: the two-tail maximizer

Paper, Section 8, proof of Prop. 8.6. For a finite measure `w` on `ℤ` with full support and
`w(ℤ) ≤ 1`, put `g_L(j) = min (w(-∞, j], w[j + L, ∞))`.

* For fixed `L`, `g_L(j) → 0` as `j → ±∞` (continuity from above of a finite measure), while
  `g_L(0) > 0` by full support. So `g_L < g_L(0)` outside a finite integer interval `[M, N]`,
  and a maximizer of `g_L` on `[M, N]` maximizes `g_L` on all of `ℤ`. Also `0 < g_L ≤ w(ℤ) ≤ 1`.
* For any choice of maximizers `j_L`: if `j_L > c` for a large `L`, moving the cut one step left
  strictly raises both tails above `w[j_L + L, ∞)` (the left tail stays `≥ w(-∞, c]`, which beats
  the vanishing right tail; the right tail gains the atom at `j_L + L - 1`), contradicting
  maximality. Hence `j_L → -∞`. Symmetrically (move the cut one step right) `j_L + L → +∞`.
-/

public section

namespace FrdBallisticity

open Filter Topology MeasureTheory
open scoped RealInnerProductSpace

/-- Right tail: `w[k, ∞) → 0` as `k → +∞`. -/
lemma twoTail_right_tendsto (w : Measure ℤ) [IsFiniteMeasure w] :
    Tendsto (fun k : ℤ => w (Set.Ici k)) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := w) (s := fun k : ℤ => Set.Ici k)
    (fun _ => MeasurableSet.of_discrete.nullMeasurableSet)
    (fun _ _ hab => Set.Ici_subset_Ici.2 hab) ⟨0, measure_ne_top w _⟩
  have he : (⋂ k : ℤ, Set.Ici k) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_Ici, Set.mem_empty_iff_false, iff_false, not_forall,
      not_le]
    exact ⟨x + 1, by omega⟩
  rw [he, measure_empty] at h
  exact h

/-- Left tail: `w(-∞, k] → 0` as `k → -∞`. -/
lemma twoTail_left_tendsto (w : Measure ℤ) [IsFiniteMeasure w] :
    Tendsto (fun k : ℤ => w (Set.Iic k)) atBot (𝓝 0) := by
  have h := tendsto_measure_iInter_atBot (μ := w) (s := fun k : ℤ => Set.Iic k)
    (fun _ => MeasurableSet.of_discrete.nullMeasurableSet)
    (fun _ _ hab => Set.Iic_subset_Iic.2 hab) ⟨0, measure_ne_top w _⟩
  have he : (⋂ k : ℤ, Set.Iic k) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_forall,
      not_le]
    exact ⟨x - 1, by omega⟩
  rw [he, measure_empty] at h
  exact h

/-- The right tail is eventually below any positive level. -/
lemma twoTail_right_small (w : Measure ℤ) [IsFiniteMeasure w] {a : ENNReal} (ha : 0 < a) :
    ∃ K : ℤ, ∀ k : ℤ, K ≤ k → w (Set.Ici k) < a :=
  eventually_atTop.1 ((tendsto_order.1 (twoTail_right_tendsto w)).2 a ha)

/-- The left tail is eventually (towards `-∞`) below any positive level. -/
lemma twoTail_left_small (w : Measure ℤ) [IsFiniteMeasure w] {a : ENNReal} (ha : 0 < a) :
    ∃ K : ℤ, ∀ k : ℤ, k ≤ K → w (Set.Iic k) < a :=
  eventually_atBot.1 ((tendsto_order.1 (twoTail_left_tendsto w)).2 a ha)

/-- Full support makes every left tail positive. -/
lemma twoTail_Iic_pos (w : Measure ℤ) (hfull : ∀ z : ℤ, w {z} ≠ 0) (k : ℤ) :
    0 < w (Set.Iic k) :=
  (pos_iff_ne_zero.2 (hfull k)).trans_le
    (measure_mono (Set.singleton_subset_iff.2 (Set.mem_Iic.2 le_rfl)))

/-- Full support makes every right tail positive. -/
lemma twoTail_Ici_pos (w : Measure ℤ) (hfull : ∀ z : ℤ, w {z} ≠ 0) (k : ℤ) :
    0 < w (Set.Ici k) :=
  (pos_iff_ne_zero.2 (hfull k)).trans_le
    (measure_mono (Set.singleton_subset_iff.2 (Set.mem_Ici.2 le_rfl)))

/-- Extending a right tail by one atom strictly increases its mass. -/
lemma twoTail_Ici_pred (w : Measure ℤ) [IsFiniteMeasure w] (hfull : ∀ z : ℤ, w {z} ≠ 0)
    (k : ℤ) : w (Set.Ici k) < w (Set.Ici (k - 1)) := by
  have hset : Set.Ici (k - 1) = {k - 1} ∪ Set.Ici k := by
    ext x
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff]
    omega
  have hdisj : Disjoint ({k - 1} : Set ℤ) (Set.Ici k) := by
    rw [Set.disjoint_singleton_left]
    simp
  rw [hset, measure_union hdisj MeasurableSet.of_discrete, add_comm]
  exact ENNReal.lt_add_right (measure_ne_top w _) (hfull _)

/-- Extending a left tail by one atom strictly increases its mass. -/
lemma twoTail_Iic_succ (w : Measure ℤ) [IsFiniteMeasure w] (hfull : ∀ z : ℤ, w {z} ≠ 0)
    (k : ℤ) : w (Set.Iic k) < w (Set.Iic (k + 1)) := by
  have hset : Set.Iic (k + 1) = Set.Iic k ∪ {k + 1} := by
    ext x
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff]
    omega
  have hdisj : Disjoint (Set.Iic k) ({k + 1} : Set ℤ) := by
    rw [Set.disjoint_singleton_right]
    simp
  rw [hset, measure_union hdisj MeasurableSet.of_discrete]
  exact ENNReal.lt_add_right (measure_ne_top w _) (hfull _)

/-- For each `L`, the two-tail function `g_L` attains its maximum, which lies in `(0, 1]`. -/
lemma twoTail_exists_max (w : Measure ℤ) [IsFiniteMeasure w] (hw1 : w Set.univ ≤ 1)
    (hfull : ∀ z : ℤ, w {z} ≠ 0) (L : ℕ) :
    ∃ j : ℤ,
      (∀ i : ℤ, min (w (Set.Iic i)) (w (Set.Ici (i + L))) ≤
        min (w (Set.Iic j)) (w (Set.Ici (j + L)))) ∧
      0 < min (w (Set.Iic j)) (w (Set.Ici (j + L))) ∧
      min (w (Set.Iic j)) (w (Set.Ici (j + L))) ≤ 1 := by
  set g : ℤ → ENNReal := fun i => min (w (Set.Iic i)) (w (Set.Ici (i + L))) with hg
  have hpos : ∀ i, 0 < g i := fun i =>
    lt_min (twoTail_Iic_pos w hfull i) (twoTail_Ici_pos w hfull _)
  have hle1 : ∀ i, g i ≤ 1 := fun i =>
    (min_le_left _ _).trans ((measure_mono (Set.subset_univ _)).trans hw1)
  obtain ⟨N, hN⟩ := twoTail_right_small w (hpos 0)
  obtain ⟨M, hM⟩ := twoTail_left_small w (hpos 0)
  have hout : ∀ i, i ∉ Finset.Icc M N → g i < g 0 := by
    intro i hi
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
    rcases hi with hi | hi
    · exact (min_le_left _ _).trans_lt (hM i hi.le)
    · exact (min_le_right _ _).trans_lt (hN (i + L) (by omega))
  have h0 : (0 : ℤ) ∈ Finset.Icc M N := by
    by_contra h
    exact lt_irrefl _ (hout 0 h)
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.Icc M N) g ⟨0, h0⟩
  have hmax : ∀ i, g i ≤ g j := by
    intro i
    by_cases hi : i ∈ Finset.Icc M N
    · exact hj i hi
    · exact (hout i hi).le.trans (hj 0 h0)
  exact ⟨j, hmax, hpos j, hle1 j⟩

/-- Any choice of maximizers `j_L` tends to `-∞`. -/
lemma twoTail_tendsto_atBot (w : Measure ℤ) [IsFiniteMeasure w] (hfull : ∀ z : ℤ, w {z} ≠ 0)
    (jL : ℕ → ℤ) (hjL : ∀ L : ℕ, 1 ≤ L → ∀ i : ℤ,
      min (w (Set.Iic i)) (w (Set.Ici (i + L))) ≤
        min (w (Set.Iic (jL L))) (w (Set.Ici (jL L + L)))) :
    Tendsto jL atTop atBot := by
  rw [tendsto_atBot]
  intro c
  obtain ⟨K, hK⟩ := twoTail_right_small w (twoTail_Iic_pos w hfull c)
  rw [eventually_atTop]
  refine ⟨max 1 (K - c).toNat, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_of_max_le_left hL
  have hLK : ((K - c).toNat : ℤ) ≤ (L : ℤ) := by exact_mod_cast le_of_max_le_right hL
  have hKc := Int.self_le_toNat (K - c)
  by_contra hlt
  have hcj : c < jL L := not_le.1 hlt
  -- the right tail at the maximizer is below `w(-∞, c]`
  have hr : w (Set.Ici (jL L + L)) < w (Set.Iic c) := hK _ (by omega)
  -- moving the cut one step left: the left tail stays above `w(-∞, c]`
  have h1 : w (Set.Ici (jL L + L)) < w (Set.Iic (jL L - 1)) :=
    hr.trans_le (measure_mono (Set.Iic_subset_Iic.2 (by omega)))
  -- and the right tail gains the atom at `j_L + L - 1`
  have h2 : w (Set.Ici (jL L + L)) < w (Set.Ici (jL L - 1 + L)) := by
    have h := twoTail_Ici_pred w hfull (jL L + L)
    rwa [show jL L + (L : ℤ) - 1 = jL L - 1 + L by ring] at h
  have hmax := hjL L hL1 (jL L - 1)
  exact absurd hmax (not_le.2 ((min_le_right _ _).trans_lt (lt_min h1 h2)))

/-- Any choice of maximizers satisfies `j_L + L → +∞`. -/
lemma twoTail_tendsto_atTop (w : Measure ℤ) [IsFiniteMeasure w] (hfull : ∀ z : ℤ, w {z} ≠ 0)
    (jL : ℕ → ℤ) (hjL : ∀ L : ℕ, 1 ≤ L → ∀ i : ℤ,
      min (w (Set.Iic i)) (w (Set.Ici (i + L))) ≤
        min (w (Set.Iic (jL L))) (w (Set.Ici (jL L + L)))) :
    Tendsto (fun L : ℕ => jL L + (L : ℤ)) atTop atTop := by
  rw [tendsto_atTop]
  intro c
  obtain ⟨K, hK⟩ := twoTail_left_small w (twoTail_Ici_pos w hfull c)
  rw [eventually_atTop]
  refine ⟨max 1 (c - K).toNat, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_of_max_le_left hL
  have hLK : ((c - K).toNat : ℤ) ≤ (L : ℤ) := by exact_mod_cast le_of_max_le_right hL
  have hKc := Int.self_le_toNat (c - K)
  by_contra hlt
  have hcj : jL L + L < c := not_le.1 hlt
  -- the left tail at the maximizer is below `w[c, ∞)`
  have hr : w (Set.Iic (jL L)) < w (Set.Ici c) := hK _ (by omega)
  -- moving the cut one step right: the left tail gains the atom at `j_L + 1`
  have h1 : w (Set.Iic (jL L)) < w (Set.Iic (jL L + 1)) := twoTail_Iic_succ w hfull (jL L)
  -- and the right tail stays above `w[c, ∞)`
  have h2 : w (Set.Iic (jL L)) < w (Set.Ici (jL L + 1 + L)) :=
    hr.trans_le (measure_mono (Set.Ici_subset_Ici.2 (by omega)))
  have hmax := hjL L hL1 (jL L + 1)
  exact absurd hmax (not_le.2 ((min_le_left _ _).trans_lt (lt_min h1 h2)))

/-- Proposition 8.6, first paragraph: the two-tail maximizer exists, has value in `(0, 1]`, and
any choice of maximizers satisfies `j_L → -∞` and `j_L + L → +∞`. -/
theorem prop_8_6_two_tail_proof (w : Measure ℤ) [IsFiniteMeasure w] (hw1 : w Set.univ ≤ 1)
    (hfull : ∀ z : ℤ, w {z} ≠ 0) :
    (∀ L : ℕ, 1 ≤ L → ∃ j : ℤ,
      (∀ i : ℤ, min (w (Set.Iic i)) (w (Set.Ici (i + L))) ≤
        min (w (Set.Iic j)) (w (Set.Ici (j + L)))) ∧
      0 < min (w (Set.Iic j)) (w (Set.Ici (j + L))) ∧
      min (w (Set.Iic j)) (w (Set.Ici (j + L))) ≤ 1) ∧
    ∀ jL : ℕ → ℤ, (∀ L : ℕ, 1 ≤ L → ∀ i : ℤ,
        min (w (Set.Iic i)) (w (Set.Ici (i + L))) ≤
          min (w (Set.Iic (jL L))) (w (Set.Ici (jL L + L)))) →
      Tendsto jL atTop atBot ∧ Tendsto (fun L : ℕ => jL L + (L : ℤ)) atTop atTop := by
  refine ⟨fun L _ => twoTail_exists_max w hw1 hfull L, fun jL hjL => ?_⟩
  exact ⟨twoTail_tendsto_atBot w hfull jL hjL, twoTail_tendsto_atTop w hfull jL hjL⟩

end FrdBallisticity
