-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Remark 1.4: the parameter choice `κ_GVV = κ / 4`

Elementary inequalities showing that `κ_GVV := κ / 4` meets the hypotheses of [GVV22, Theorem 1.1]
quoted in Remark 1.4.
-/

public section

namespace FrdBallisticity

/-- `4 / κ > 1` when `0 < κ ≤ 1 / (2d)` and `d ≥ 2`. -/
theorem one_lt_four_div_kappa (d : ℕ) (hd : 2 ≤ d) (κ : ℝ) (hκ : 0 < κ)
    (hκd : κ ≤ 1 / (2 * (d : ℝ))) : 1 < 4 / κ := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hκ1 : κ ≤ 1 / 4 := by
    calc κ ≤ 1 / (2 * (d : ℝ)) := hκd
      _ ≤ 1 / (2 * 2) := by gcongr
      _ = 1 / 4 := by norm_num
  rw [lt_div_iff₀ hκ]
  linarith

theorem remark_1_4_parameters_proof (d : ℕ) (hd : 2 ≤ d) (κ g : ℝ) (hκ : 0 < κ)
    (hκd : κ ≤ 1 / (2 * (d : ℝ))) (hg : 2 * Real.log (4 / κ) < g) :
    (0 < κ / 4 ∧ κ / 4 < 1 / (4 * (d : ℝ))) ∧ 2 * (κ / 4) ≤ κ ∧ 0 < g ∧
      2 * Real.log (1 / (κ / 4)) < g := by
  have hd0 : (0 : ℝ) < d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hlog : 0 < Real.log (4 / κ) := Real.log_pos (one_lt_four_div_kappa d hd κ hκ hκd)
  refine ⟨⟨by positivity, ?_⟩, by linarith, by linarith, ?_⟩
  · have h1 : κ / 4 ≤ 1 / (8 * (d : ℝ)) := by
      calc κ / 4 ≤ (1 / (2 * (d : ℝ))) / 4 := by gcongr
        _ = 1 / (8 * (d : ℝ)) := by field_simp; ring
    have h2 : 1 / (8 * (d : ℝ)) < 1 / (4 * (d : ℝ)) := by
      apply one_div_lt_one_div_of_lt (by positivity)
      linarith
    linarith
  · rwa [one_div_div]

end FrdBallisticity
