-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Positivity

/-! Integrating a super-polynomial tail, as in Theorem 1.3, item 1. -/
open Filter Topology MeasureTheory Set
open scoped ENNReal

public section
namespace FrdBallisticity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma finite_of_quadratic_tail {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (hnn : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (ht : ∀ᶠ t : ℝ in atTop, P {ω | t < Y ω} ≤ ENNReal.ofReal (t ^ (-2 : ℝ))) :
    Integrable Y P := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 (ht.and (eventually_gt_atTop 0))
  have ha0 := (ha a le_rfl).2
  refine ⟨hY.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr ?_⟩
  rw [lintegral_eq_lintegral_meas_lt P hnn hY]
  have hset : Ioi (0 : ℝ) ⊆ Ioc 0 a ∪ Ioi a :=
    fun t ht => (le_or_gt t a).imp (fun h => ⟨ht, h⟩) id
  apply lt_of_le_of_lt (lintegral_mono_set hset)
  apply lt_of_le_of_lt (lintegral_union_le _ _ _)
  rw [ENNReal.add_lt_top]
  constructor
  · apply lt_of_le_of_lt (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) (fun _ => prob_le_one))
    rw [setLIntegral_const, one_mul, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  · have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha0
    apply lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi
      (g := fun t : ℝ => ENNReal.ofReal (t ^ (-2 : ℝ))) (fun t ht => (ha t (le_of_lt ht)).1))
    apply (hasFiniteIntegral_iff_ofReal _).mp hi.hasFiniteIntegral
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (ha0.trans (show a < t from ht)).le _

/-- For any nonnegative observable with super-polynomial upper tail,
all positive real moments are finite. The tail of order `2p` alone
suffices for the moment of order `p`. -/
theorem finite_moments_of_tail (X : Ω → ℝ) (hX : AEMeasurable X P)
    (hnn : ∀ᵐ ω ∂P, 0 ≤ X ω)
    (ht : ∀ J : ℝ, 0 < J →
      Tendsto (fun t : ℝ => t ^ J * (P {ω | t < X ω}).toReal) atTop (𝓝 0)) :
    ∀ p : ℝ, 0 < p → Integrable (fun ω => X ω ^ p) P := by
  intro p hp
  apply finite_of_quadratic_tail (by fun_prop) (hnn.mono fun _ h => Real.rpow_nonneg h p)
  have hl := (ht (p*2) (by positivity)).comp (tendsto_rpow_atTop (inv_pos.mpr hp))
  filter_upwards [hl.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop 0] with t h ht0
  have hsub : {ω | t < X ω ^ p} ≤ᵐ[P] {ω | t ^ p⁻¹ < X ω} := by
    filter_upwards [hnn] with ω hw
    intro hw'
    have hlt : t < X ω ^ p := hw'
    simpa only [Real.rpow_rpow_inv hw hp.ne'] using
      (Real.rpow_lt_rpow ht0.le hlt (inv_pos.mpr hp))
  refine (measure_mono_ae hsub).trans ?_
  change (t ^ p⁻¹) ^ (p*2) * (P {ω | t ^ p⁻¹ < X ω}).toReal < 1 at h
  rw [Real.rpow_mul (by positivity), Real.rpow_inv_rpow ht0.le hp.ne'] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top P {ω | t ^ p⁻¹ < X ω}), Real.rpow_neg ht0.le]
  exact ENNReal.ofReal_le_ofReal
    ((le_inv_mul_iff₀ (by positivity : 0 < t ^ (2 : ℝ))).mpr h.le |>.trans_eq (mul_one _))

end FrdBallisticity
