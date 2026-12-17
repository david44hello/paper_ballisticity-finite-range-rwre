-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FrdBallisticity.Proofs.SlabExit
public import FrdBallisticity.Proofs.Moments
public import FrdBallisticity.Proofs.Radius

/-!
# Theorem 1.3(2) from independent, identically distributed blocks

The slab-exit deduction `thm_1_3_slab_exit_proof` with its centered-sum moment hypothesis supplied by
`centered_block_moments`, proved from independence and equal laws of the increments, with their moments
bounded through the block radii (`radius_moments_for_blocks`).
-/

public section

namespace FrdBallisticity

open Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

theorem thm_1_3_slab_exit_iid_proof {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → Site d) (u : EuclideanSpace ℝ (Fin d))
    (hu : u ∈ UnitSphere d) (τ : ℕ → Ω → ℕ) (Δ R : ℕ → Ω → ℝ) (R0 : Ω → ℝ) (μ : ℝ)
    (hμ : 0 < μ)
    (hstruct : ∀ᵐ ω ∂P, StrictMono (fun k => τ k ω) ∧
      (∀ n ≤ τ 1 ω, (‖X n ω‖ : ℝ) ≤ R0 ω) ∧
      ∀ k, 1 ≤ k →
        Δ k ω = ⟪toR (X (τ (k + 1) ω) ω) - toR (X (τ k ω) ω), u⟫ ∧
        ∀ n, τ k ω ≤ n → n ≤ τ (k + 1) ω → (‖X n ω - X (τ k ω) ω‖ : ℝ) ≤ R k ω)
    (hR0 : ∀ J : ℕ, Tendsto (fun t : ℝ => t ^ J * (P {ω | t ≤ R0 ω}).toReal) atTop (𝓝 0))
    (hRmom : ∀ q : ℕ, ∃ C : ℝ, ∀ k, 1 ≤ k →
      Integrable (fun ω => R k ω ^ q) P ∧ ∫ ω, |R k ω| ^ q ∂P ≤ C)
    (hΔmean : ∀ k, 1 ≤ k → Integrable (Δ k) P ∧ ∫ ω, Δ k ω ∂P = μ)
    (hind : iIndepFun (fun i => Δ (i + 1)) P)
    (hlaw : ∀ i, 1 ≤ i → IdentDistrib (Δ i) (Δ 1) P P) :
    ∀ b : ℝ, 0 < b → ∀ J : ℝ, 0 < J →
      Tendsto (fun L : ℝ => L ^ J * (P {ω | ∃ n, ⟪toR (X n ω), u⟫ ≤ -(b * L) ∧
        ∀ m ≤ n, ⟪toR (X m ω), u⟫ < L}).toReal) atTop (𝓝 0) :=
  thm_1_3_slab_exit_proof P X u hu τ Δ R R0 μ hμ hstruct hR0 hRmom hΔmean
    (centered_block_moments P Δ μ hind hlaw (hΔmean 1 le_rfl).2
      (radius_moments_for_blocks P X u hu τ Δ R R0 hstruct hRmom (hΔmean 1 le_rfl).1.aemeasurable))

end FrdBallisticity
