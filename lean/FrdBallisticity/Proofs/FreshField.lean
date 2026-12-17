-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib

/-! Independence beyond a collar at a random layer. -/
open MeasureTheory ProbabilityTheory Set
public section
namespace FrdBallisticity

private lemma measure_partition {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (T : Ω → ℕ) (hT : Measurable T) (s : Set Ω) (hs : MeasurableSet s) :
    Q s = ∑' i : ℕ, Q ({ω | T ω = i} ∩ s) := by
  have hu : (⋃ i : ℕ, {ω | T ω = i} ∩ s) = s := by
    ext ω
    simp
  have hd : Pairwise (Function.onFun Disjoint (fun i : ℕ => {ω | T ω = i} ∩ s)) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj => hij (hi.1.symm.trans hj.1)
  calc
    Q s = Q (⋃ i : ℕ, {ω | T ω = i} ∩ s) := congrArg Q hu.symm
    _ = _ := measure_iUnion hd fun i => (hT (measurableSet_singleton i)).inter hs

/-- Reference law of the shifted upper field after exact conditional
extension, in the proof of Lemma 8.2. The far history H can contain more
information than the stopped datum a and the near stopping layer t.
Only the latter two, sliced at t = i, must be observable in the lower
sigma-algebra at i. The upper field U j begins at j and has law ν. -/
theorem lemma_8_2_fresh_field_proof {Ω α β γ : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (ν : Measure γ) [IsProbabilityMeasure ν]
    (R : ℕ) (lower upper : ℕ → MeasurableSpace Ω)
    (hfrd : ∀ i j, i + R < j → Indep (lower i) (upper j) Q)
    (H : Ω → α) (t : α → ℕ) (a : α → β) (U : ℕ → Ω → γ)
    (hH : Measurable H) (ht : Measurable t) (ha : Measurable a)
    (hU : ∀ j, Measurable (U j)) (hlaw : ∀ j, Q.map (U j) = ν)
    (hrows : ∀ j, Measurable[upper j] (U j))
    (hpast : ∀ i (s : Set β), MeasurableSet s →
      MeasurableSet[lower i] ({ω | t (H ω) = i} ∩ (a ∘ H) ⁻¹' s)) :
    (Q.map H ⊗ₘ condDistrib id H Q).map
      (fun p => (a p.1, U (t p.1 + R + 1) p.2)) =
    (Q.map (a ∘ H)).prod ν := by
  have hprod : Measurable (fun p : ℕ × Ω => U p.1 p.2) :=
    measurable_from_prod_countable_right hU
  have hi : Measurable (fun p : α × Ω => t p.1 + R + 1) :=
    ((ht.comp measurable_fst).add_const R).add_const 1
  have hmap : Measurable (fun p : α × Ω => (a p.1, U (t p.1 + R + 1) p.2)) :=
    (ha.comp measurable_fst).prodMk (hprod.comp (hi.prodMk measurable_snd))
  have hpair := hH.prodMk (measurable_id (α := Ω))
  rw [compProd_map_condDistrib hH.aemeasurable measurable_id.aemeasurable, Measure.map_map hmap hpair]
  refine (Measure.prod_eq fun s b hs hb => ?_).symm
  rw [Measure.map_apply (hmap.comp hpair) (hs.prod hb), Measure.map_apply (ha.comp hH) hs]
  rw [measure_partition Q (t ∘ H) (ht.comp hH) _ ((hmap.comp hpair) (hs.prod hb)),
    measure_partition Q (t ∘ H) (ht.comp hH) _ ((ha.comp hH) hs), ← ENNReal.tsum_mul_right]
  refine tsum_congr fun i => ?_
  let j := i + R + 1
  have hsplit := ((hfrd i j (Nat.lt_succ_self _)).indepSet_of_measurableSet
    (hpast i s hs) (hrows j hb)).measure_inter_eq_mul
  rw [← Measure.map_apply (hU j) hb, hlaw j] at hsplit
  refine Eq.trans (congrArg Q ?_) hsplit
  ext ω
  change (t (H ω) = i ∧ a (H ω) ∈ s ∧ U (t (H ω) + R + 1) ω ∈ b) ↔
    (t (H ω) = i ∧ a (H ω) ∈ s) ∧ U (i + R + 1) ω ∈ b
  by_cases h : t (H ω) = i <;> simp [h]

end FrdBallisticity
