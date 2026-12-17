-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FrdBallisticity.Proofs.Interpolation
public import FrdBallisticity.Proofs.TailMoments

open Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

public section
namespace FrdBallisticity

/-- The last step of Proposition 2.5(3), given the raw regeneration structure,
the duration tail and the limiting ray. The duration tail supplies the two
integrability assertions. The limiting ray identifies the direction of the
nonzero velocity, including positivity in the original direction. -/
theorem prop_2_5_speed_from_tail_proof {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (j : Fin d) (r ℓ : EuclideanSpace ℝ (Fin d))
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (T : ℕ → Ω → ℕ)
    (U : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (D : ℕ → Ω → ℝ)
    (hindU : Pairwise (fun i k => IndepFun (U i) (U k) P))
    (hlawU : ∀ i, IdentDistrib (U i) (U 0) P P)
    (hindD : Pairwise (fun i k => IndepFun (D i) (D k) P))
    (hlawD : ∀ i, IdentDistrib (D i) (D 0) P P)
    (htail : ∀ J : ℝ, 0 < J →
      Tendsto (fun t : ℝ => t ^ J * (P {ω | t < D 0 ω}).toReal) atTop (𝓝 0))
    (hdir : 0 < ⟪r, ℓ⟫)
    (hray : ∀ᵐ ω ∂P, Tendsto (fun n => ‖X n ω‖⁻¹ • X n ω) atTop (𝓝 r))
    (hcuts : ∀ᵐ ω ∂P, StrictMono (fun k => T k ω) ∧
      (∀ k, U k ω = X (T (k+1) ω) ω - X (T k ω) ω) ∧
      (∀ k, D k ω = (T (k+1) ω : ℝ) - T k ω) ∧
      (∀ n, ‖X (n+1) ω - X n ω‖ ≤ 1) ∧ 1 ≤ U 0 ω j) :
    ∃ v : EuclideanSpace ℝ (Fin d),
      v = (∫ ω, D 0 ω ∂P)⁻¹ • (∫ ω, U 0 ω ∂P) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • X n ω) atTop (𝓝 v)) ∧
      v j = (∫ ω, U 0 ω j ∂P) / (∫ ω, D 0 ω ∂P) ∧ 0 < v j ∧
      v = ‖v‖ • r ∧ 0 < ⟪v, ℓ⟫ := by
  have hn : ∀ᵐ ω ∂P, 0 ≤ D 0 ω := by
    filter_upwards [hcuts] with ω hw
    rw [hw.2.2.1, sub_nonneg]
    exact Nat.cast_le.mpr (hw.1.monotone (Nat.zero_le _))
  have hi : Integrable (D 0) P := by
    simpa using finite_moments_of_tail _ (hlawD 0).aemeasurable_fst hn htail 1 one_pos
  have hu : Integrable (U 0) P := by
    apply hi.mono' (hlawU 0).aemeasurable_fst.aestronglyMeasurable
    filter_upwards [hcuts] with ω hw
    obtain ⟨ht, hu, hd, hs, _⟩ := hw
    have he : T 0 ω ≤ T (0+1) ω := ht.monotone (Nat.zero_le _)
    rw [hu 0, hd 0, ← dist_eq_norm, dist_comm]
    apply le_trans (dist_le_Ico_sum_of_dist_le (f := fun n => X n ω)
      (d := fun _ => 1) he (fun _ _ => by rw [dist_comm, dist_eq_norm]; exact hs _))
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub he, mul_one]
    exact le_rfl
  obtain ⟨v, hratio, hv, hj, hpos⟩ :=
    prop_2_5_speed_proof P j X T U D hu hindU hlawU hi hindD hlawD hcuts
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hpos
  obtain ⟨ω, hω, hω'⟩ := (hv.and hray).exists
  have hvdir : v = ‖v‖ • r := by
    refine tendsto_nhds_unique hω ((hω.norm.smul hω').congr fun n => ?_)
    by_cases hz : X n ω = 0
    · simp [hz]
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹), smul_smul,
      mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), mul_one]
  refine ⟨v, hratio, hv, hj, hpos, hvdir, ?_⟩
  rw [hvdir, real_inner_smul_left]
  exact mul_pos (norm_pos_iff.mpr hv0) hdir

end FrdBallisticity
