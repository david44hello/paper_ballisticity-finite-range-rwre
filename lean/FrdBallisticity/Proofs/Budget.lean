-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.RadonNikodym

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

public section
namespace FrdBallisticity

/-- Restriction can only remove nonnegative terms of the divergence integral. -/
private lemma restrict_kl_le {γ : Type*} [MeasurableSpace γ]
    (μ ν : Measure γ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {s : Set γ} (hs : MeasurableSet s) :
    klDiv (μ.restrict s) (ν.restrict s) ≤ klDiv μ ν := by
  by_cases hac : μ ≪ ν
  · have he := Measure.rnDeriv_withDensity (ν.restrict s) (Measure.measurable_rnDeriv μ ν)
    rw [← restrict_withDensity hs, Measure.withDensity_rnDeriv_eq _ _ hac] at he
    rw [klDiv_eq_lintegral_klFun_of_ac (hac.restrict s), klDiv_eq_lintegral_klFun_of_ac hac]
    refine le_trans ?_ (lintegral_mono' (μ := ν.restrict s) Measure.restrict_le_self le_rfl)
    exact le_of_eq (lintegral_congr_ae (he.mono fun _ h => by simp only [h]))
  · rw [klDiv_of_not_ac hac]
    exact le_top

/-- Keep the index as an additional observable to compute the divergence
exactly, before forgetting it by data processing. -/
private lemma tagged_kl {N : ℕ} {γ : Type*} [MeasurableSpace γ]
    (κ η : Kernel (Fin N) γ) [IsMarkovKernel κ] [IsMarkovKernel η]
    (hac : ∀ i, κ i ≪ η i) :
    klDiv (Measure.count ⊗ₘ κ) (Measure.count ⊗ₘ η) = ∑ i, klDiv (κ i) (η i) := by
  have h : Measure.count ⊗ₘ κ ≪ Measure.count ⊗ₘ η :=
    Measure.absolutelyContinuous_compProd_right_iff.mpr (ae_of_all _ hac)
  rw [klDiv_eq_lintegral_klFun_of_ac h]
  let F (z : ℝ≥0∞) := ENNReal.ofReal (klFun z.toReal)
  calc
    _ = ∫⁻ p, F (κ.rnDeriv η p.1 p.2) ∂Measure.count ⊗ₘ η := by
      refine lintegral_congr_ae ?_
      filter_upwards [rnDeriv_measure_compProd_right Measure.count κ η] with p hp
      rw [hp]
    _ = _ := by
      have hm : Measurable (fun p : Fin N × γ => F (κ.rnDeriv η p.1 p.2)) := by
        exact (show Measurable F by unfold F; fun_prop).comp (Kernel.measurable_rnDeriv κ η)
      rw [Measure.lintegral_compProd hm, lintegral_count, tsum_fintype]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [klDiv_eq_lintegral_klFun_of_ac (hac i)]
      exact lintegral_congr_ae
        ((Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := i)).mono
          fun _ h => congrArg F h)

private lemma mix_eq {N : ℕ} {γ : Type*} [MeasurableSpace γ]
    (μ : ℕ → Measure γ) :
    (Kernel.ofFunOfCountable (fun i : Fin N => μ i) ∘ₘ Measure.count) =
      ∑ i ∈ Finset.range N, μ i := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_count, tsum_fintype,
    Measure.finsetSum_apply]
  exact Fin.sum_univ_eq_sum_range (fun i => μ i s) N

private lemma mix_kl_le {γ : Type*} [MeasurableSpace γ]
    (N : ℕ) (μ ν : ℕ → Measure γ) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] (hac : ∀ i, μ i ≪ ν i) :
    klDiv (∑ i ∈ Finset.range N, μ i) (∑ i ∈ Finset.range N, ν i) ≤
      ∑ i ∈ Finset.range N, klDiv (μ i) (ν i) := by
  let κ := Kernel.ofFunOfCountable (fun i : Fin N => μ i)
  let η := Kernel.ofFunOfCountable (fun i : Fin N => ν i)
  let : IsMarkovKernel κ := ⟨fun i => show IsProbabilityMeasure (μ i) from inferInstance⟩
  let : IsMarkovKernel η := ⟨fun i => show IsProbabilityMeasure (ν i) from inferInstance⟩
  have hd := klDiv_map_le (Measure.count ⊗ₘ κ) (Measure.count ⊗ₘ η) measurable_snd
  change klDiv (Measure.count ⊗ₘ κ).snd (Measure.count ⊗ₘ η).snd ≤ _ at hd
  rw [Measure.snd_compProd, Measure.snd_compProd, tagged_kl κ η (fun i => hac i)] at hd
  rw [← mix_eq μ, ← mix_eq ν, ← Fin.sum_univ_eq_sum_range (fun i => klDiv (μ i) (ν i))]
  exact hd

/-- A common randomization of the window costs at most the increase of
relative entropy from the near history to the far history. -/
private lemma window_cost {Ω α γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] [MeasurableSpace γ]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X Y : Ω → α) (hX : Measurable X) (hY : Measurable Y)
    (hnested : ∃ r : α → α, Measurable r ∧ X = r ∘ Y)
    (K : Kernel (α × α) γ) [IsMarkovKernel K] :
    klDiv (P.map X) (Q.map X) +
      klDiv (K ∘ₘ P.map (fun ω => (X ω, Y ω)))
        (K ∘ₘ (P.map X ⊗ₘ condDistrib Y X Q)) ≤ klDiv (P.map Y) (Q.map Y) := by
  have hstep := klDiv_compProd_eq_add (P.map X) (Q.map X)
    (condDistrib Y X P) (condDistrib Y X Q)
  rw [compProd_map_condDistrib hX.aemeasurable hY.aemeasurable,
    compProd_map_condDistrib hX.aemeasurable hY.aemeasurable] at hstep
  refine (add_le_add_right (klDiv_comp_right_le _ _ K) _).trans ?_
  rw [← hstep]
  obtain ⟨r, hr, rfl⟩ := hnested
  have hm : Measurable (fun a => (r a, a)) := hr.prodMk measurable_id
  have h := klDiv_map_le (P.map Y) (Q.map Y) hm
  rw [Measure.map_map hm hY, Measure.map_map hm hY] at h
  exact h

private lemma window_sum {e w : ℕ → ℝ≥0∞} {b : ℝ≥0∞}
    (hb : b ≠ ∞) (he : ∀ i, e i ≤ b)
    (N m : ℕ) (hw : ∀ i, e i + w i ≤ e (i+m)) :
    ∑ i ∈ Finset.range N, w i ≤ (m : ℝ≥0∞) * b := by
  have hf : ∑ i ∈ Finset.range N, e i ≠ ∞ := ENNReal.sum_ne_top.mpr
    (fun i _ => ne_top_of_le_ne_top hb (he i))
  apply (ENNReal.add_le_add_iff_left hf).mp
  calc
    _ = ∑ i ∈ Finset.range N, (e i + w i) := (Finset.sum_add_distrib).symm
    _ ≤ ∑ i ∈ Finset.range N, e (m+i) := Finset.sum_le_sum fun i _ => by
      rw [add_comm m i]
      exact hw i
    _ ≤ ∑ i ∈ Finset.range (m+N), e i := by
      rw [Finset.sum_range_add]
      exact le_add_self
    _ = (∑ i ∈ Finset.range N, e i) + ∑ i ∈ Finset.range m, e (N+i) := by
      rw [add_comm m N, Finset.sum_range_add]
    _ ≤ _ := by
      refine add_le_add_right ?_ _
      exact (Finset.sum_le_sum (s := Finset.range m) fun i _ => he (N+i)).trans_eq
        (by simp)

private lemma scale_bound {N m : ℕ} (hN : 1 < N) {D c : ℝ} (hD : 0 ≤ D) (hc : 0 < c)
    {L : ℝ≥0} (hL : c * Real.log N ≤ (L : ℝ)) :
    (↑(L⁻¹) : ℝ≥0∞) * (m * ENNReal.ofReal (D * Real.log N)) ≤
      ENNReal.ofReal (m * D / c) := by
  have hp : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hl : L ≠ 0 := by
    intro he
    rw [he, NNReal.coe_zero] at hL
    exact (mul_pos hc hp).not_ge hL
  rw [ENNReal.coe_inv hl, mul_comm, ← div_eq_mul_inv]
  refine (ENNReal.div_le_div_left (show ENNReal.ofReal (c * Real.log N) ≤ (L : ℝ≥0∞) by
    rw [ENNReal.coe_nnreal_eq]; exact ENNReal.ofReal_le_ofReal hL) _).trans_eq ?_
  rw [ENNReal.ofReal_mul hD, ENNReal.ofReal_mul hc.le, ← mul_assoc,
    ENNReal.mul_div_mul_right _ _ (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- Normalized entropy budget in the finite-window argument of Lemma 8.2.
The observations X are nested, so the observation at the far end of a
window determines the one at its start. K may jointly perform the extension
and projection, recording a flag for whether the episode is active. Restrict
to the outputs S and divide by L. These scaled measures are probability
laws in the application, where the flag depends on the initial history
and L is the common mass of active episodes. -/
theorem lemma_8_2_occupation_proof {Ω α γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] [MeasurableSpace γ]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (N m : ℕ) (hN : 1 < N) (D c : ℝ) (hD : 0 ≤ D) (hc : 0 < c)
    (L : NNReal) (hL : c * Real.log N ≤ (L : ℝ))
    (hbudget : InformationTheory.klDiv P Q ≤ ENNReal.ofReal (D * Real.log N))
    (X : ℕ → Ω → α) (hX : ∀ i, Measurable (X i))
    (hnested : ∀ i, ∃ r : α → α, Measurable r ∧ X i = r ∘ X (i+m))
    (K : ℕ → Kernel (α × α) γ) [∀ i, IsMarkovKernel (K i)]
    (S : Set γ) (hS : MeasurableSet S) :
    InformationTheory.klDiv
      (L⁻¹ • (∑ i ∈ Finset.range N, K i ∘ₘ P.map (fun ω => (X i ω, X (i+m) ω))).restrict S)
      (L⁻¹ • (∑ i ∈ Finset.range N, K i ∘ₘ
        (P.map (X i) ⊗ₘ condDistrib (X (i+m)) (X i) Q)).restrict S) ≤
      ENNReal.ofReal (m * D / c) := by
  let μ (i : ℕ) := K i ∘ₘ P.map (fun ω => (X i ω, X (i+m) ω))
  let ν (i : ℕ) := K i ∘ₘ (P.map (X i) ⊗ₘ condDistrib (X (i+m)) (X i) Q)
  have hμ (i : ℕ) : IsProbabilityMeasure (μ i) := by
    have : IsProbabilityMeasure (P.map (fun ω => (X i ω, X (i+m) ω))) :=
      (Measure.isProbabilityMeasure_map_iff ((hX i).prodMk (hX (i+m))).aemeasurable).mpr inferInstance
    unfold μ
    infer_instance
  have hν (i : ℕ) : IsProbabilityMeasure (ν i) := by
    have : IsProbabilityMeasure (P.map (X i)) := (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).mpr inferInstance
    unfold ν
    infer_instance
  let e (i : ℕ) := klDiv (P.map (X i)) (Q.map (X i))
  have he (i : ℕ) : e i ≤ ENNReal.ofReal (D * Real.log N) :=
    (klDiv_map_le P Q (hX i)).trans hbudget
  have hw (i : ℕ) : e i + klDiv (μ i) (ν i) ≤ e (i+m) :=
    window_cost P Q _ _ (hX i) (hX (i+m)) (hnested i) (K i)
  have hac (i : ℕ) : μ i ≪ ν i := by
    have hle : klDiv (μ i) (ν i) ≤ ENNReal.ofReal (D * Real.log N) :=
      le_add_self.trans ((hw i).trans (he (i+m)))
    exact (klDiv_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)).1
  change klDiv (L⁻¹ • (∑ i ∈ Finset.range N, μ i).restrict S)
    (L⁻¹ • (∑ i ∈ Finset.range N, ν i).restrict S) ≤ _
  rw [klDiv_smul_same]
  apply le_trans _ (scale_bound hN hD hc hL)
  exact mul_le_mul_right ((restrict_kl_le _ _ hS).trans ((mix_kl_le N μ ν hac).trans
    (window_sum ENNReal.ofReal_ne_top he N m hw))) _

end FrdBallisticity
