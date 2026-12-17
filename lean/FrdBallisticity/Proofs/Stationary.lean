-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Expectation bounds for stationary profiles. No moment of the log of the
two-tail statistic is imposed. -/
open Filter MeasureTheory ProbabilityTheory Topology Real

public section
namespace FrdBallisticity
section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma cap_integrable {x : Ω → ℝ} (hx : AEMeasurable x P)
    (hs : ∀ᵐ ω ∂P, x ω ≤ 0) (n : ℕ) :
    Integrable (fun ω => max (x ω) (-(n : ℝ))) P := by
  apply (integrable_const (μ := P) (n : ℝ)).mono'
  · exact (hx.max aemeasurable_const).aestronglyMeasurable
  filter_upwards [hs] with ω hω
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_right _ _, max_le (hω.trans (by positivity)) (by linarith)⟩

/-- If two nonpositive variables have the same law, their difference cannot
dominate an integrable function of strictly positive mean. -/
theorem stationary_drift {x y g : Ω → ℝ}
    (hlaw : IdentDistrib x y P P) (hx : ∀ᵐ ω ∂P, x ω ≤ 0) (hy : ∀ᵐ ω ∂P, y ω ≤ 0)
    (hg : Integrable g P) (hgap : ∀ᵐ ω ∂P, g ω ≤ y ω - x ω) :
    (∫ ω, g ω ∂P) ≤ 0 := by
  let diff (n : ℕ) (ω : Ω) := max (y ω) (-(n : ℝ)) - max (x ω) (-(n : ℝ))
  let lo (n : ℕ) (ω : Ω) := min (g ω) (diff n ω)
  have hxi := cap_integrable hlaw.aemeasurable_fst hx
  have hyi := cap_integrable hlaw.aemeasurable_snd hy
  have hdi (n : ℕ) : Integrable (diff n) P := (hyi n).sub (hxi n)
  have hli (n : ℕ) : Integrable (lo n) P := hg.inf (hdi n)
  have hz (n : ℕ) : (∫ ω, diff n ω ∂P) = 0 := by
    unfold diff
    rw [integral_sub (hyi n) (hxi n)]
    exact sub_eq_zero.mpr (hlaw.comp (u := fun t => max t (-(n : ℝ))) (by fun_prop)).integral_eq.symm
  have hb (n : ℕ) : ∀ᵐ ω ∂P, ‖lo n ω‖ ≤ |g ω| := by
    filter_upwards [hgap] with ω hω
    rw [Real.norm_eq_abs, abs_le]
    have hg' := neg_abs_le (g ω)
    refine ⟨le_min hg' ?_, (min_le_left _ _).trans (le_abs_self _)⟩
    unfold diff
    rw [le_sub_iff_add_le, add_max]
    apply max_le
    · exact le_trans (by linarith : -|g ω| + x ω ≤ y ω) (le_max_left _ _)
    · exact le_trans (by linarith [abs_nonneg (g ω)] : -|g ω| + -(n : ℝ) ≤ -(n : ℝ))
        (le_max_right _ _)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => lo n ω) atTop (𝓝 (g ω)) := by
    filter_upwards [hgap] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-x ω)),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-y ω))] with n hxn hyn
    have h1 : -(n : ℝ) ≤ x ω := by linarith
    have h2 : -(n : ℝ) ≤ y ω := by linarith
    simp only [lo, diff, max_eq_left h1, max_eq_left h2, min_eq_left hω]
  apply le_of_tendsto (tendsto_integral_of_dominated_convergence _ (fun n =>
    (hli n).aestronglyMeasurable) hg.abs hb hlim)
  exact Eventually.of_forall fun n =>
    (integral_mono (hli n) (hdi n) (fun _ => min_le_right _ _)).trans_eq (hz n)

private lemma log_sum_bound {m : ℕ} (hm : 0 < m) (t : ℝ) (h : ℕ → ℝ)
    (hn : ∀ i, 0 ≤ h i) :
    log (1 + ∑ i ∈ Finset.range m, h i) ≤
      log (m : ℝ) + t + ∑ i ∈ Finset.range m, max (log (1 + h i) - t) 0 := by
  let s := Finset.range m
  let u (i : ℕ) := max (log (1 + h i) - t) 0
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hle (i : ℕ) (hi : i ∈ s) : 1 + h i ≤ exp (t + ∑ j ∈ s, u j) := by
    have hu := Finset.single_le_sum (f := u) (fun j _ => le_max_right _ _) hi
    apply (log_le_iff_le_exp (by linarith [hn i] : 0 < 1 + h i)).mp
    exact sub_le_iff_le_add'.mp ((le_max_left _ _).trans hu)
  have hbound := Finset.sum_le_sum hle
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, s, Finset.card_range,
    mul_one] at hbound
  have hpos : 0 < 1 + ∑ i ∈ s, h i :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => hn i)
  rw [add_assoc, ← log_exp (t + ∑ i ∈ Finset.range m, max (log (1 + h i) - t) 0),
    ← log_mul (by positivity) (exp_pos _).ne']
  apply log_le_log hpos
  exact (add_le_add_left hm' _).trans hbound

private lemma mean_excess_zero (f : Ω → ℝ) (hf : Integrable f P) :
    Tendsto (fun n : ℕ => ∫ ω, max (f ω - (n : ℝ)) 0 ∂P) atTop (𝓝 0) := by
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => max (f ω - (n : ℝ)) 0) atTop (𝓝 0) := by
    refine ae_of_all P fun ω => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f ω))] with n hn
    exact (max_eq_right (sub_nonpos.mpr hn)).symm
  have hi (n : ℕ) : Integrable (fun ω => max (f ω - (n : ℝ)) 0) P :=
    (hf.sub (integrable_const _)).sup (integrable_const _)
  have hd (n : ℕ) : ∀ᵐ ω ∂P, ‖max (f ω - (n : ℝ)) 0‖ ≤ |f ω| := by
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le ((sub_le_self _ (by positivity)).trans (le_abs_self _)) (abs_nonneg _)
  simpa using tendsto_integral_of_dominated_convergence (F := fun n ω =>
    max (f ω - (n : ℝ)) 0) (f := fun _ => 0) _ (fun n => (hi n).aestronglyMeasurable)
    hf.abs hd hlim

omit [IsProbabilityMeasure P] in
private lemma mean_sum {f : ℕ → Ω → ℝ}
    (hf : ∀ i, IdentDistrib (f i) (f 0) P P) (hi : Integrable (f 0) P) (m : ℕ) :
    Integrable (fun ω => ∑ i ∈ Finset.range m, f i ω) P ∧
    (∫ ω, ∑ i ∈ Finset.range m, f i ω ∂P) = m * (∫ ω, f 0 ω ∂P) := by
  have hint (i : ℕ) : Integrable (f i) P := (hf i).integrable_iff.mpr hi
  refine ⟨integrable_finsetSum _ (fun i _ => hint i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hint i)]
  simp_rw [fun i => (hf i).integral_eq]
  simp

private lemma linear_growth_bound {a b t c e : ℝ}
    (h : ∀ m : ℕ, 0 < m → (m : ℝ) * c ≤ b + a * (log m + t + m * e)) :
    c ≤ a * e := by
  have hlog : Tendsto (fun m : ℕ => log m / (m : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hdiv (d : ℝ) : Tendsto (fun m : ℕ => d / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop d
  have hlim := (hdiv b).add (((hlog.add (hdiv t)).add
    (tendsto_const_nhds (x := e))).const_mul a)
  simp only [zero_add] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  apply (mul_le_mul_iff_right₀ hm').mp
  convert h m hm using 1
  field_simp

end

/-- No positive stationary normalization rate under the two-tail drift bound (8.10)
and the asymptotic bias bound (8.11). The logs of the two-tail statistics at
the beginning and end of each window need not be integrable. The constant
`B` includes the single collar loss and the logarithm of two. -/
theorem prop_8_6_no_growth_proof {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c h : ℕ → Ω → ℝ) (A B M : ℝ) (hA : 0 ≤ A)
    (hc : ∀ i, IdentDistrib (c i) (c 0) P P)
    (hh : ∀ i, IdentDistrib (h i) (h 0) P P)
    (hc0 : ∀ᵐ ω ∂P, 0 ≤ c 0 ω) (hh0 : ∀ i, ∀ᵐ ω ∂P, 0 ≤ h i ω)
    (hcint : Integrable (c 0) P)
    (hhint : Integrable (fun ω => Real.log (1 + h 0 ω)) P)
    (hwindow : ∀ m : ℕ, 0 < m → ∃ x y z : ℕ → Ω → ℝ,
      (∀ l : ℕ, 0 < l →
        IdentDistrib (x l) (y l) P P ∧ (∀ᵐ ω ∂P, x l ω ≤ 0) ∧ (∀ᵐ ω ∂P, y l ω ≤ 0) ∧
        Integrable (z l) P ∧
        ∀ᵐ ω ∂P, (∑ i ∈ Finset.range m, c i ω) - B -
          A * Real.log (1 + ∑ i ∈ Finset.range m, h i ω) - z l ω ≤ y l ω - x l ω) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, (∫ ω, z l ω ∂P) ≤ M + ε) :
    (∫ ω, c 0 ω ∂P) = 0 := by
  refine le_antisymm ?_ (integral_nonneg_of_ae hc0)
  let excess (t : ℕ) (i : ℕ) (ω : Ω) := max (log (1 + h i ω) - t) 0
  have hlim := (mean_excess_zero _ hhint).const_mul A
  rw [mul_zero] at hlim
  apply ge_of_tendsto hlim
  refine Eventually.of_forall fun t => ?_
  have heid (i : ℕ) : IdentDistrib (excess t i) (excess t 0) P P :=
    (hh i).comp (u := fun x => max (log (1 + x) - t) 0) (by fun_prop)
  have hei : Integrable (excess t 0) P :=
    (hhint.sub (integrable_const _)).sup (integrable_const _)
  apply linear_growth_bound (b := B + M + 1) (t := t)
  intro m hm
  obtain ⟨x, y, z, hprop, hb⟩ := hwindow m hm
  obtain ⟨l, hl, hz⟩ := ((eventually_gt_atTop 0).and (hb 1 one_pos)).exists
  obtain ⟨hlaw, hx, hy, hzi, hdrift⟩ := hprop l hl
  obtain ⟨hci, hcm⟩ := mean_sum hc hcint m
  obtain ⟨hei', hem⟩ := mean_sum heid hei m
  have hi1 : Integrable (fun ω => (∑ i ∈ Finset.range m, c i ω) - B) P :=
    hci.sub (integrable_const _)
  have hi2 : Integrable (fun ω => A * (log m + (t : ℝ) + ∑ i ∈ Finset.range m, excess t i ω)) P :=
    ((integrable_const _).add hei').const_mul A
  have hgi := (hi1.sub hi2).sub hzi
  have hgap := stationary_drift hlaw hx hy hgi (by
    filter_upwards [hdrift, ae_all_iff.mpr hh0] with ω hw hn
    have hle := mul_le_mul_of_nonneg_left (log_sum_bound hm t (fun i => h i ω) hn) hA
    exact (sub_le_sub (sub_le_sub_left hle ((∑ i ∈ Finset.range m, c i ω) - B))
      (le_refl (z l ω))).trans hw)
  simp only [Pi.sub_apply] at hgap
  rw [integral_sub _ hzi, integral_sub hi1 hi2,
    integral_sub hci (integrable_const _), integral_const_mul,
    integral_add (integrable_const _) hei', hcm, hem] at hgap
  · simp only [integral_const, probReal_univ, one_smul] at hgap
    change (∫ ω, z l ω ∂P) ≤ M + 1 at hz
    change (m : ℝ) * _ ≤ B + M + 1 + A * (log m + t + m * ∫ ω, excess t 0 ω ∂P)
    linarith
  · exact hi1.sub hi2

end FrdBallisticity
