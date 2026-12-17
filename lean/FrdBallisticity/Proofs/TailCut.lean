-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FrdBallisticity.Defs
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Order.Interval.Set.Disjoint
public import Mathlib.Order.Int.LeastGreatest

/-!
# (8.10): the tail cut in the proof of Proposition 8.6

Paper, Section 8, proof of Prop. 8.6. Let `Q = (ν₋ ⊗ ν₊){v - u ≥ L} > 0`. Take the minimal
integer `j` with `ν₋(u ≤ j) ≥ Q/2` (it exists: `ν₋(Iic j)` tends to `ν₋(ℤ) ≥ Q > Q/2` as
`j → +∞` and to `0 < Q/2` as `j → -∞`). Then `ν₋(u < j) < Q/2`, and splitting
`{v - u ≥ L} ⊆ {u ≤ j - 1} ∪ {v ≥ j + L}` gives `Q ≤ ν₋(u ≤ j - 1) + ν₊(v ≥ j + L)`, which
forces `ν₊(v ≥ j + L) ≥ Q/2`.
-/

public section

namespace FrdBallisticity

open Filter Topology MeasureTheory
open scoped RealInnerProductSpace

/-- The event `{v - u ≥ L}` lies in `{u ≤ j - 1} ∪ {v ≥ j + L}`. -/
lemma tailCut_subset (L j : ℤ) :
    {p : ℤ × ℤ | L ≤ p.2 - p.1} ⊆
      (Set.Iic (j - 1) ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Ici (j + L)) := by
  intro p hp
  have hp' : L ≤ p.2 - p.1 := hp
  by_cases h : p.1 ≤ j - 1
  · exact Or.inl ⟨h, Set.mem_univ _⟩
  · refine Or.inr ⟨Set.mem_univ _, ?_⟩
    simp only [Set.mem_Ici]
    omega

/-- The tail-cut bound `Q ≤ ν₋(Iic (j - 1)) + ν₊(Ici (j + L))` for sub-probability measures. -/
lemma tailCut_le_add (νm νp : Measure ℤ) [IsFiniteMeasure νm] [IsFiniteMeasure νp]
    (hm : νm Set.univ ≤ 1) (hp : νp Set.univ ≤ 1) (L j : ℤ) :
    (νm.prod νp) {p : ℤ × ℤ | L ≤ p.2 - p.1} ≤
      νm (Set.Iic (j - 1)) + νp (Set.Ici (j + L)) := by
  calc (νm.prod νp) {p : ℤ × ℤ | L ≤ p.2 - p.1}
      ≤ (νm.prod νp) ((Set.Iic (j - 1) ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Ici (j + L))) :=
        measure_mono (tailCut_subset L j)
    _ ≤ (νm.prod νp) (Set.Iic (j - 1) ×ˢ Set.univ) +
          (νm.prod νp) (Set.univ ×ˢ Set.Ici (j + L)) := measure_union_le _ _
    _ = νm (Set.Iic (j - 1)) * νp Set.univ + νm Set.univ * νp (Set.Ici (j + L)) := by
        rw [Measure.prod_prod, Measure.prod_prod]
    _ ≤ νm (Set.Iic (j - 1)) + νp (Set.Ici (j + L)) := by
        gcongr
        · exact mul_le_of_le_one_right' hp
        · exact mul_le_of_le_one_left' hm

/-- `Q ≤ ν₋(ℤ)` for sub-probability `ν₊`. -/
lemma tailCut_le_univ (νm νp : Measure ℤ) [IsFiniteMeasure νm] [IsFiniteMeasure νp]
    (hp : νp Set.univ ≤ 1) (L : ℤ) :
    (νm.prod νp) {p : ℤ × ℤ | L ≤ p.2 - p.1} ≤ νm Set.univ := by
  calc (νm.prod νp) {p : ℤ × ℤ | L ≤ p.2 - p.1}
      ≤ (νm.prod νp) (Set.univ ×ˢ Set.univ) := measure_mono (fun _ _ => ⟨trivial, trivial⟩)
    _ = νm Set.univ * νp Set.univ := Measure.prod_prod _ _
    _ ≤ νm Set.univ := mul_le_of_le_one_right' hp

/-- Some initial segment `Iic j` carries `ν₋`-mass strictly above any `c < ν₋(ℤ)`. -/
lemma exists_lt_measure_Iic (νm : Measure ℤ) {c : ENNReal} (hc : c < νm Set.univ) :
    ∃ j : ℤ, c < νm (Set.Iic j) := by
  have ht : Tendsto (fun j : ℤ => νm (Set.Iic j)) atTop (𝓝 (νm (⋃ j : ℤ, Set.Iic j))) :=
    tendsto_measure_iUnion_atTop (s := fun j : ℤ => Set.Iic j) monotone_Iic
  rw [Set.iUnion_Iic] at ht
  exact ((ht.eventually (lt_mem_nhds hc)).exists)

/-- Far-left initial segments `Iic j` carry `ν₋`-mass strictly below any `c > 0`. -/
lemma exists_measure_Iic_lt (νm : Measure ℤ) [IsFiniteMeasure νm] {c : ENNReal} (hc : 0 < c) :
    ∃ b : ℤ, ∀ j ≤ b, νm (Set.Iic j) < c := by
  have hempty : (⋂ j : ℤ, Set.Iic j) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_forall,
      not_le]
    exact ⟨x - 1, by omega⟩
  have ht : Tendsto (fun j : ℤ => νm (Set.Iic j)) atBot (𝓝 (νm (⋂ j : ℤ, Set.Iic j))) :=
    tendsto_measure_iInter_atBot (s := fun j : ℤ => Set.Iic j)
      (fun _ => MeasurableSet.of_discrete.nullMeasurableSet) monotone_Iic
      ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at ht
  exact (eventually_atBot.1 (ht.eventually (gt_mem_nhds hc)))

theorem eq_8_10_tail_cut_proof (νm νp : Measure ℤ) [IsFiniteMeasure νm] [IsFiniteMeasure νp]
    (hm : νm Set.univ ≤ 1) (hp : νp Set.univ ≤ 1) (L : ℤ)
    (hQ : 0 < (νm.prod νp) {p : ℤ × ℤ | L ≤ p.2 - p.1}) :
    ∃ j : ℤ, (νm.prod νp) {p : ℤ × ℤ | L ≤ p.2 - p.1} / 2 ≤ νm (Set.Iic j) ∧
      (∀ i < j, νm (Set.Iic i) < (νm.prod νp) {p : ℤ × ℤ | L ≤ p.2 - p.1} / 2) ∧
      (νm.prod νp) {p : ℤ × ℤ | L ≤ p.2 - p.1} / 2 ≤ νp (Set.Ici (j + L)) := by
  set Q := (νm.prod νp) {p : ℤ × ℤ | L ≤ p.2 - p.1} with hQdef
  have hQuniv : Q ≤ νm Set.univ := tailCut_le_univ νm νp hp L
  have hQtop : Q ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top νm _) hQuniv
  have hhalf : Q / 2 < Q := ENNReal.half_lt_self hQ.ne' hQtop
  have hhalf_pos : 0 < Q / 2 := ENNReal.half_pos hQ.ne'
  obtain ⟨j0, hj0⟩ := exists_lt_measure_Iic νm (hhalf.trans_le hQuniv)
  obtain ⟨b, hb⟩ := exists_measure_Iic_lt νm hhalf_pos
  have hbdd : ∃ b : ℤ, ∀ z : ℤ, Q / 2 ≤ νm (Set.Iic z) → b ≤ z := by
    refine ⟨b, fun z hz => ?_⟩
    by_contra hlt
    exact absurd hz (not_le.2 (hb z (le_of_lt (not_le.1 hlt))))
  obtain ⟨j, hj, hjmin⟩ := Int.exists_least_of_bdd hbdd ⟨j0, hj0.le⟩
  have hbelow : ∀ i < j, νm (Set.Iic i) < Q / 2 := by
    intro i hi
    by_contra hge
    exact absurd (hjmin i (not_lt.1 hge)) (not_le.2 hi)
  refine ⟨j, hj, hbelow, ?_⟩
  by_contra hlt
  have hsplit := tailCut_le_add νm νp hm hp L j
  have hsum : νm (Set.Iic (j - 1)) + νp (Set.Ici (j + L)) < Q / 2 + Q / 2 :=
    ENNReal.add_lt_add (hbelow (j - 1) (by omega)) (not_le.1 hlt)
  rw [ENNReal.add_halves] at hsum
  exact absurd (hsplit.trans_lt hsum) (lt_irrefl Q)

end FrdBallisticity
