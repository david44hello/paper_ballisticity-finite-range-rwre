-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

open Filter MeasureTheory ProbabilityTheory InformationTheory

public section
namespace FrdBallisticity

/-- Extension and projection in the proof of Lemma 8.2. Under Q, X records
the observed prefix up to the right endpoint of the window and Y the hidden
field. The same conditional kernel is used with the tilted prefix law μ.
The projection f may discard a collar and change the frame of reference. -/
theorem lemma_8_2_window_entropy_proof {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (X : Ω → α) (Y : Ω → β) (hX : Measurable X) (hY : Measurable Y)
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α × β → γ) (hf : Measurable f) :
    Q.map X ⊗ₘ condDistrib Y X Q = Q.map (fun ω => (X ω, Y ω)) ∧
    (μ ⊗ₘ condDistrib Y X Q).rnDeriv (Q.map (fun ω => (X ω, Y ω))) =ᵐ[Q.map (fun ω => (X ω, Y ω))]
      (fun p => μ.rnDeriv (Q.map X) p.1) ∧
    InformationTheory.klDiv (μ ⊗ₘ condDistrib Y X Q) (Q.map (fun ω => (X ω, Y ω))) =
      InformationTheory.klDiv μ (Q.map X) ∧
    InformationTheory.klDiv ((μ ⊗ₘ condDistrib Y X Q).map f)
      (Q.map (fun ω => f (X ω, Y ω))) ≤ InformationTheory.klDiv μ (Q.map X) := by
  have he := compProd_map_condDistrib hX.aemeasurable hY.aemeasurable (μ := Q)
  refine ⟨he, ?_, ?_, ?_⟩
  · rw [← he]
    exact rnDeriv_measure_compProd_left μ (Q.map X) (condDistrib Y X Q)
  · rw [← he, klDiv_compProd_left]
  · have hmap : Q.map (fun ω => f (X ω, Y ω)) = (Q.map (fun ω => (X ω, Y ω))).map f :=
      (Measure.map_map hf (hX.prodMk hY)).symm
    rw [hmap, ← he]
    exact (klDiv_map_le _ _ hf).trans_eq (klDiv_compProd_left _ _ _)

end FrdBallisticity
