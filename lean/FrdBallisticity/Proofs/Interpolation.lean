-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.StrongLaw
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Interpolation between successive regeneration times. The time before the first cut may
be arbitrary and finite. Only the mean duration, not its second moment, is needed. -/

open Filter Topology MeasureTheory ProbabilityTheory

public section

namespace FrdBallisticity
section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma shifted_time_limit {T : ℕ → ℕ} {a : ℝ}
    (hT : Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * T k) atTop (𝓝 a)) :
    Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * T (k+1)) atTop (𝓝 a) := by
  have hi : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hr := (tendsto_const_nhds (x := (1 : ℝ)) |>.add hi).mul
    (hT.comp (tendsto_add_atTop_nat 1))
  rw [add_zero, one_mul] at hr
  refine hr.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  field_simp

/-- A path with bounded speed between cuts inherits the ratio limit at the cuts. -/
theorem interpolate {T : ℕ → ℕ} {X : ℕ → E} {a : ℝ} {v : E}
    (hstrict : StrictMono T) (ha : 0 < a)
    (hpath : ∀ k n, T k ≤ n → n < T (k+1) →
      ‖X n - X (T k)‖ ≤ (T (k+1) : ℝ) - T k)
    (hT : Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * T k) atTop (𝓝 a))
    (hX : Tendsto (fun k : ℕ => (k : ℝ)⁻¹ • X (T k)) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • X n) atTop (𝓝 (a⁻¹ • v)) := by
  let K (n : ℕ) := Nat.findGreatest (fun j => T j ≤ n) n
  have hK : Tendsto K atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (T k)] with n hn
    exact Nat.le_findGreatest ((hstrict.id_le k).trans hn) hn
  have hbetween : ∀ᶠ n in atTop, T (K n) ≤ n ∧ n < T (K n + 1) := by
    filter_upwards [eventually_ge_atTop (T 0)] with n hn
    refine ⟨Nat.findGreatest_spec (P := fun k => T k ≤ n) (Nat.zero_le n) hn, ?_⟩
    by_contra! h
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self (K n))
      ((hstrict.id_le _).trans h) h
  have hlo := hT.comp hK
  have hhi := (shifted_time_limit hT).comp hK
  have hratio : Tendsto (fun n => (K n : ℝ)⁻¹ * n) atTop (𝓝 a) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hbetween] with n hn
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn.1) (by positivity)
    · filter_upwards [hbetween] with n hn
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn.2.le) (by positivity)
  have herr : Tendsto (fun n => (K n : ℝ)⁻¹ • (X n - X (T (K n)))) atTop (𝓝 0) := by
    have hgap := hhi.sub hlo
    rw [sub_self] at hgap
    refine squeeze_zero_norm' ?_ hgap
    filter_upwards [hbetween] with n hn
    simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast,
      ← mul_sub]
    exact mul_le_mul_of_nonneg_left (hpath (K n) n hn.1 hn.2) (by positivity)
  have hres := (hratio.inv₀ ha.ne').smul (herr.add (hX.comp hK))
  rw [zero_add] at hres
  refine hres.congr' ?_
  filter_upwards [hK.eventually (eventually_gt_atTop 0)] with n hn
  have hn' : (K n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Function.comp_apply, ← smul_add, sub_add_cancel, smul_smul,
    mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel₀ hn', mul_one]

private lemma add_initial {Y : ℕ → E} {v : E} (x : E)
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • (Y n - x)) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • Y n) atTop (𝓝 v) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [← smul_add, sub_add_cancel, zero_smul, add_zero] using h.add (hi.smul_const x)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The regenerative strong law. The two sequences need not be independent of one another. -/
theorem word_speed (X : ℕ → Ω → E) (T : ℕ → Ω → ℕ) (U : ℕ → Ω → E) (D : ℕ → Ω → ℝ)
    (hintU : Integrable (U 0) P) (hindU : Pairwise (fun i j => IndepFun (U i) (U j) P))
    (hlawU : ∀ i, IdentDistrib (U i) (U 0) P P)
    (hintD : Integrable (D 0) P) (hindD : Pairwise (fun i j => IndepFun (D i) (D j) P))
    (hlawD : ∀ i, IdentDistrib (D i) (D 0) P P)
    (hmean : 0 < ∫ ω, D 0 ω ∂P)
    (hcuts : ∀ᵐ ω ∂P, StrictMono (fun k => T k ω) ∧
      (∀ k, U k ω = X (T (k+1) ω) ω - X (T k ω) ω) ∧
      (∀ k, D k ω = (T (k+1) ω : ℝ) - T k ω) ∧
      ∀ k n, T k ω ≤ n → n < T (k+1) ω →
        ‖X n ω - X (T k ω) ω‖ ≤ (T (k+1) ω : ℝ) - T k ω) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • X n ω) atTop
      (𝓝 ((∫ ω, D 0 ω ∂P)⁻¹ • (∫ ω, U 0 ω ∂P))) := by
  filter_upwards [hcuts, strong_law_ae U hintU hindU hlawU,
    strong_law_ae D hintD hindD hlawD] with ω hw hu hd
  obtain ⟨ht, hU, hD, hp⟩ := hw
  apply interpolate (T := fun k => T k ω) (X := fun n => X n ω) ht hmean hp
  · change Tendsto (fun k : ℕ => (k : ℝ)⁻¹ • (T k ω : ℝ)) atTop _
    apply add_initial (T 0 ω : ℝ)
    refine hd.congr fun k => ?_
    simp_rw [hD]
    rw [Finset.sum_range_sub (fun j => (T j ω : ℝ))]
  · apply add_initial (X (T 0 ω) ω)
    refine hu.congr fun k => ?_
    simp_rw [hU]
    rw [Finset.sum_range_sub (fun j => X (T j ω) ω)]

omit [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
private lemma unit_steps {X : ℕ → E} (h : ∀ n, ‖X (n+1) - X n‖ ≤ 1)
    {a b : ℕ} (hab : a ≤ b) :
    ‖X b - X a‖ ≤ (b : ℝ) - a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    have ht := dist_triangle (X (b+1)) (X b) (X a)
    simp only [dist_eq_norm] at ht
    rw [Nat.cast_add, Nat.cast_one]
    linarith [h b]

variable [IsProbabilityMeasure P]

private lemma mean_pos {f : Ω → ℝ} (hf : Integrable f P) (h : ∀ᵐ ω ∂P, 1 ≤ f ω) :
    0 < ∫ ω, f ω ∂P := by
  have hm := integral_mono_ae (integrable_const (1 : ℝ)) hf h
  simp only [integral_const, probReal_univ, one_smul] at hm
  exact one_pos.trans_le hm

end

/-- Regenerative velocity for a bounded-step path, including the positive
component along the chosen coordinate. The first cut `T 0` is a finite delay.
The laws of the displacement and duration sequences need not be independent
of each other. -/
theorem prop_2_5_speed_proof {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (j : Fin d)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (T : ℕ → Ω → ℕ)
    (U : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (D : ℕ → Ω → ℝ)
    (hintU : Integrable (U 0) P) (hindU : Pairwise (fun i k => IndepFun (U i) (U k) P))
    (hlawU : ∀ i, IdentDistrib (U i) (U 0) P P)
    (hintD : Integrable (D 0) P) (hindD : Pairwise (fun i k => IndepFun (D i) (D k) P))
    (hlawD : ∀ i, IdentDistrib (D i) (D 0) P P)
    (hcuts : ∀ᵐ ω ∂P, StrictMono (fun k => T k ω) ∧
      (∀ k, U k ω = X (T (k+1) ω) ω - X (T k ω) ω) ∧
      (∀ k, D k ω = (T (k+1) ω : ℝ) - T k ω) ∧
      (∀ n, ‖X (n+1) ω - X n ω‖ ≤ 1) ∧ 1 ≤ U 0 ω j) :
    ∃ v : EuclideanSpace ℝ (Fin d),
      v = (∫ ω, D 0 ω ∂P)⁻¹ • (∫ ω, U 0 ω ∂P) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • X n ω) atTop (𝓝 v)) ∧
      v j = (∫ ω, U 0 ω j ∂P) / (∫ ω, D 0 ω ∂P) ∧ 0 < v j := by
  have hmean : 0 < ∫ ω, D 0 ω ∂P := by
    apply mean_pos hintD
    filter_upwards [hcuts] with ω hw
    rw [hw.2.2.1 0, le_sub_iff_add_le, add_comm]
    exact_mod_cast (show T 0 ω + 1 ≤ T (0+1) ω from hw.1 (Nat.lt_succ_self 0))
  have hu : ∀ i, Integrable (fun ω => U 0 ω i) P := hintU.eval_piLp
  have hw : 0 < ∫ ω, U 0 ω j ∂P := mean_pos (hu j) (hcuts.mono fun _ h => h.2.2.2.2)
  refine ⟨_, rfl, word_speed X T U D hintU hindU hlawU hintD hindD hlawD hmean ?_, ?_, ?_⟩
  · filter_upwards [hcuts] with ω hω
    obtain ⟨ht, hu', hd, hs, _⟩ := hω
    refine ⟨ht, hu', hd, fun k n hkn hnk => ?_⟩
    exact (unit_steps (X := fun n => X n ω) hs hkn).trans
      (sub_le_sub (Nat.cast_le.mpr hnk.le) le_rfl)
  · rw [PiLp.smul_apply, smul_eq_mul, eval_integral_piLp hu, div_eq_inv_mul]
  · rw [PiLp.smul_apply, smul_eq_mul, eval_integral_piLp hu]
    exact mul_pos (inv_pos.mpr hmean) hw

end FrdBallisticity
