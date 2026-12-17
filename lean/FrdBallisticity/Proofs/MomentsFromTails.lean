-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FrdBallisticity.Proofs.TailMoments

/-!
# Theorem 1.3(1): all positive moments from super-polynomial tails

The statement-shaped form of `finite_moments_of_tail`, with the probability measure explicit.
-/

public section

namespace FrdBallisticity

open Filter Topology MeasureTheory

theorem thm_1_3_moments_from_tails_proof {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : AEMeasurable X P) (hnn : ∀ᵐ ω ∂P, 0 ≤ X ω)
    (ht : ∀ J : ℝ, 0 < J →
      Tendsto (fun t : ℝ => t ^ J * (P {ω | t < X ω}).toReal) atTop (𝓝 0)) :
    ∀ p : ℝ, 0 < p → Integrable (fun ω => X ω ^ p) P :=
  finite_moments_of_tail (P := P) X hX hnn ht

end FrdBallisticity
