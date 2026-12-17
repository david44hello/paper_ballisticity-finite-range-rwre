-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FrdBallisticity.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Equation (8.4): the event test lower bound for the Kullback–Leibler divergence

For probability measures `P₁, P₂` and a measurable event `E` with `t = P₂ E ∈ (0,1)` and
`s = P₁ E`, we have `KL(P₁ ‖ P₂) ≥ s log (1/t) - log 2`.

Proof (Donsker–Varadhan with the test function `F = log (1/t) · 1_E`): if `KL = ∞` there is
nothing to prove. Otherwise Gibbs' inequality for `P₁` against the tilted measure `P₂.tilted F`
gives `∫ llr P₁ P₂ dP₁ ≥ ∫ F dP₁ - log ∫ exp F dP₂ = s log (1/t) - log (2 - t)`,
and `log (2 - t) ≤ log 2`.
-/

public section

namespace FrdBallisticity

open Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

/-- `exp` of a constant indicator is `1` plus a constant indicator. -/
lemma exp_indicator_const_eq {α : Type*} (E : Set α) (c : ℝ) :
    (fun x => Real.exp (E.indicator (fun _ => c) x)) =
      fun x => E.indicator (fun _ => Real.exp c - 1) x + 1 := by
  funext x
  by_cases hx : x ∈ E <;> simp [hx]

/-- The Donsker–Varadhan lower bound for a test function `F`, in integral form. -/
lemma integral_llr_ge_of_tilted {α : Type*} [MeasurableSpace α] (P₁ P₂ : Measure α)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (F : α → ℝ)
    (hac : P₁ ≪ P₂) (hint : Integrable (llr P₁ P₂) P₁)
    (hF₁ : Integrable F P₁) (hF₂ : Integrable (fun x => Real.exp (F x)) P₂) :
    ∫ x, F x ∂P₁ - Real.log (∫ x, Real.exp (F x) ∂P₂) ≤ ∫ x, llr P₁ P₂ x ∂P₁ := by
  have : IsProbabilityMeasure (P₂.tilted F) := isProbabilityMeasure_tilted hF₂
  have hac' : P₁ ≪ P₂.tilted F := hac.trans (absolutelyContinuous_tilted hF₂)
  have hint' : Integrable (llr P₁ (P₂.tilted F)) P₁ :=
    integrable_llr_tilted_right hac hF₁ hint hF₂
  have hgibbs := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hac' hint'
  rw [integral_llr_tilted_right hac hF₁ hF₂ hint] at hgibbs
  simp only [probReal_univ] at hgibbs
  linarith

theorem eq_8_4_event_test_proof {α : Type*} [MeasurableSpace α] (P₁ P₂ : Measure α)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (E : Set α) (hE : MeasurableSet E)
    (ht0 : 0 < (P₂ E).toReal) (ht1 : (P₂ E).toReal < 1) :
    ENNReal.ofReal ((P₁ E).toReal * Real.log (1 / (P₂ E).toReal) - Real.log 2) ≤
      InformationTheory.klDiv P₁ P₂ := by
  by_cases hac : P₁ ≪ P₂
  swap
  · simp [hac]
  by_cases hint : Integrable (llr P₁ P₂) P₁
  swap
  · simp [InformationTheory.klDiv_of_not_integrable hint]
  rw [InformationTheory.klDiv_of_ac_of_integrable hac hint]
  apply ENNReal.ofReal_le_ofReal
  simp only [probReal_univ, add_sub_cancel_right]
  set t := (P₂ E).toReal with ht
  set c := Real.log (1 / t) with hc
  set F : α → ℝ := E.indicator (fun _ => c) with hF
  have hF₁ : Integrable F P₁ := (integrable_const c).indicator hE
  have hexp := exp_indicator_const_eq E c
  have hF₂ : Integrable (fun x => Real.exp (F x)) P₂ := by
    rw [hF, hexp]
    exact ((integrable_const _).indicator hE).add (integrable_const _)
  have hDV := integral_llr_ge_of_tilted P₁ P₂ F hac hint hF₁ hF₂
  have hint₁ : ∫ x, F x ∂P₁ = (P₁ E).toReal * c := by
    rw [hF, integral_indicator_const _ hE, smul_eq_mul, measureReal_def]
  have hexpc : Real.exp c = 1 / t := by
    rw [hc, Real.exp_log (by positivity)]
  have hint₂ : ∫ x, Real.exp (F x) ∂P₂ = 2 - t := by
    rw [hF, hexp, integral_add ((integrable_const _).indicator hE) (integrable_const _),
      integral_indicator_const _ hE, smul_eq_mul, measureReal_def, integral_const,
      probReal_univ, one_smul, hexpc, ← ht]
    field_simp
    ring
  rw [hint₁, hint₂] at hDV
  have hlog : Real.log (2 - t) ≤ Real.log 2 :=
    Real.log_le_log (by linarith) (by linarith)
  linarith

end FrdBallisticity
