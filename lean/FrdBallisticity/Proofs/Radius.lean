-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FrdBallisticity.Defs
public import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic.Positivity

open Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

public section
namespace FrdBallisticity

private lemma proj_bound {d : ℕ} (x y : Site d) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ UnitSphere d) : ‖⟪toR x - toR y, u⟫‖ ≤ d * ‖x - y‖ := by
  have hnorm : ‖u‖ = 1 := by simpa [UnitSphere, Metric.mem_sphere] using hu
  rw [PiLp.inner_apply]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin d, ‖x - y‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply (norm_inner_le_norm _ _).trans
      have h1 : ‖(toR x - toR y) i‖ ≤ ‖x-y‖ := by
        change ‖(x i : ℝ) - (y i : ℝ)‖ ≤ ‖x-y‖
        rw [← Int.cast_sub, Int.norm_cast_real]
        exact norm_le_pi_norm (x-y) i
      have h2 := (PiLp.norm_apply_le u i).trans_eq hnorm
      exact (mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    _ = _ := by simp

/-- A projected displacement inherits all its moments from a bound on the
block radius. The sites need not be measured separately. -/
theorem moments_from_radius {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ UnitSphere d)
    (x y : Ω → Site d) {Z R : Ω → ℝ} (hz : AEMeasurable Z P)
    (hbound : ∀ᵐ ω ∂P, Z ω = ⟪toR (x ω) - toR (y ω), u⟫ ∧ ‖x ω - y ω‖ ≤ R ω)
    (hmom : ∀ q : ℕ, Integrable (fun ω => R ω ^ q) P) :
    ∀ p : ℕ, MemLp Z p P := by
  intro p
  by_cases hp : p = 0
  · rw [hp, Nat.cast_zero, memLp_zero_iff_aestronglyMeasurable]
    exact hz.aestronglyMeasurable
  have hr : Integrable R P := by simpa using hmom 1
  have hm : MemLp R p P := by
    apply (integrable_norm_rpow_iff hr.aestronglyMeasurable
      (by exact_mod_cast hp) (ENNReal.natCast_ne_top p)).mp
    simp only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs, ← abs_pow]
    exact (hmom p).abs
  refine hm.of_le_mul (c := (d : ℝ)) hz.aestronglyMeasurable ?_
  filter_upwards [hbound] with ω hw
  rw [hw.1, Real.norm_eq_abs (R ω)]
  exact (proj_bound _ _ hu).trans
    (mul_le_mul_of_nonneg_left (hw.2.trans (le_abs_self _)) (Nat.cast_nonneg _))

/-- The radius bound and its moments already give all moments of the
projected displacement in the slab-exit argument. -/
theorem radius_moments_for_blocks {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → Site d) (u : EuclideanSpace ℝ (Fin d))
    (hu : u ∈ UnitSphere d) (τ : ℕ → Ω → ℕ) (Δ R : ℕ → Ω → ℝ) (R0 : Ω → ℝ)
    (hstruct : ∀ᵐ ω ∂P, StrictMono (fun k => τ k ω) ∧
      (∀ n ≤ τ 1 ω, (‖X n ω‖ : ℝ) ≤ R0 ω) ∧
      ∀ k, 1 ≤ k →
        Δ k ω = ⟪toR (X (τ (k + 1) ω) ω) - toR (X (τ k ω) ω), u⟫ ∧
        ∀ n, τ k ω ≤ n → n ≤ τ (k + 1) ω → (‖X n ω - X (τ k ω) ω‖ : ℝ) ≤ R k ω)
    (hRmom : ∀ q : ℕ, ∃ C : ℝ, ∀ k, 1 ≤ k →
      Integrable (fun ω => R k ω ^ q) P ∧ ∫ ω, |R k ω| ^ q ∂P ≤ C)
    (hΔ : AEMeasurable (Δ 1) P) : ∀ p : ℕ, MemLp (Δ 1) p P := by
  apply moments_from_radius hu (fun ω => X (τ (1+1) ω) ω) (fun ω => X (τ 1 ω) ω)
    (R := R 1) hΔ
  · filter_upwards [hstruct] with ω hω
    obtain ⟨h1, h2⟩ := hω.2.2 1 le_rfl
    exact ⟨h1, h2 _ (hω.1.monotone (Nat.le_succ 1)) le_rfl⟩
  · intro q
    obtain ⟨_, hq⟩ := hRmom q
    exact (hq 1 le_rfl).1

end FrdBallisticity
