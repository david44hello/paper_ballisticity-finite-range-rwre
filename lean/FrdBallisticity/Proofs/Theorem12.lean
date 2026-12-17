-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FrdBallisticity.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated

/-!
# Theorem 1.2 from Theorem 1.1 (Section 2.4, "Proof of Theorem 1.2 (assuming Theorem 1.1)")

From the zero-one law for directional transience and the ballisticity conclusion of Theorem 1.1:
`P(A_ℓ) > 0` forces `P(A_ℓ) = 1` and an almost-sure velocity `v` with `v · ℓ > 0`; the velocity is
unique (two almost-sure limits of `X_n / n` agree), and the escape-direction sets satisfy (1.6):
`{u : P(A_u) = 1} = {u : P(A_u) > 0} = {u : v · u > 0}`.
-/

public section

namespace FrdBallisticity

open Filter Topology MeasureTheory
open scoped RealInnerProductSpace

/-- The velocity event `{X_n / n → v}` is measurable for the product σ-algebra on paths. -/
theorem measurableSet_velocityEvent {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (velocityEvent (d := d) v) := by
  have hset : velocityEvent (d := d) v =
      {X : Path d | Tendsto (fun n : ℕ => dist ((n : ℝ)⁻¹ • toR (X n)) v) atTop (𝓝 0)} := by
    ext X
    exact tendsto_iff_dist_tendsto_zero
  rw [hset]
  exact measurableSet_tendsto (𝓝 (0 : ℝ))
    (f := fun (n : ℕ) (X : Path d) => dist ((n : ℝ)⁻¹ • toR (X n)) v)
    fun n => (measurable_of_countable (fun x : Site d => dist ((n : ℝ)⁻¹ • toR x) v)).comp
      (measurable_pi_apply n)

/-- A real sequence with `a_n / n → c > 0` tends to `+∞`. -/
theorem tendsto_atTop_of_inv_mul_tendsto_pos {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * a n) atTop (𝓝 c)) :
    Tendsto a atTop atTop := by
  have hev : ∀ᶠ n : ℕ in atTop, c / 2 * (n : ℝ) ≤ a n := by
    filter_upwards [h.eventually (lt_mem_nhds (half_lt_self hc)), eventually_ge_atTop 1]
      with n hn hn1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have key : (n : ℝ) * ((n : ℝ)⁻¹ * a n) = a n := mul_inv_cancel_left₀ hnpos.ne' (a n)
    nlinarith
  exact tendsto_atTop_mono' atTop hev
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hc))

/-- If `v · u > 0`, then `X_n / n → v` implies `X_n · u → +∞`. -/
theorem velocityEvent_subset_transienceEvent {d : ℕ} {v u : EuclideanSpace ℝ (Fin d)}
    (hvu : 0 < ⟪v, u⟫) : velocityEvent v ⊆ transienceEvent u := by
  intro X hX
  have hX' : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toR (X n)) atTop (𝓝 v) := hX
  have h1 : Tendsto (fun n : ℕ => ⟪(n : ℝ)⁻¹ • toR (X n), u⟫) atTop (𝓝 ⟪v, u⟫) :=
    hX'.inner tendsto_const_nhds
  have h2 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ⟪toR (X n), u⟫) atTop (𝓝 ⟪v, u⟫) := by
    simpa only [real_inner_smul_left] using h1
  exact tendsto_atTop_of_inv_mul_tendsto_pos hvu h2

/-- Two almost-sure velocities of the same probability measure on paths coincide. -/
theorem eq_of_velocityEvent_eq_one {d : ℕ} (P : Measure (Path d)) [IsProbabilityMeasure P]
    {v w : EuclideanSpace ℝ (Fin d)} (hv : P (velocityEvent v) = 1)
    (hw : P (velocityEvent w) = 1) : v = w := by
  by_contra hne
  have hdisj : Disjoint (velocityEvent (d := d) v) (velocityEvent w) := by
    rw [Set.disjoint_left]
    intro X hXv hXw
    exact hne (tendsto_nhds_unique hXv hXw)
  have hunion := measure_union (μ := P) hdisj (measurableSet_velocityEvent w)
  have hle : P (velocityEvent v ∪ velocityEvent w) ≤ 1 := prob_le_one
  rw [hunion, hv, hw] at hle
  norm_num at hle

theorem thm_1_2_from_thm_1_1_proof {d : ℕ} (P : Measure (Path d)) [IsProbabilityMeasure P]
    (zero_one : ∀ u ∈ UnitSphere d,
      P (transienceEvent u) = 0 ∨ P (transienceEvent u) = 1)
    (ballistic : ∀ u ∈ UnitSphere d, P (transienceEvent u) = 1 →
      ∃ v : EuclideanSpace ℝ (Fin d), 0 < ⟪v, u⟫ ∧ P (velocityEvent v) = 1)
    (ℓ : EuclideanSpace ℝ (Fin d)) (hℓ : ℓ ∈ UnitSphere d)
    (hpos : 0 < P (transienceEvent ℓ)) :
    P (transienceEvent ℓ) = 1 ∧
      ∃ v : EuclideanSpace ℝ (Fin d), v ≠ 0 ∧ 0 < ⟪v, ℓ⟫ ∧ P (velocityEvent v) = 1 ∧
        {u | u ∈ UnitSphere d ∧ P (transienceEvent u) = 1} =
          {u | u ∈ UnitSphere d ∧ 0 < P (transienceEvent u)} ∧
        {u | u ∈ UnitSphere d ∧ 0 < P (transienceEvent u)} =
          {u | u ∈ UnitSphere d ∧ 0 < ⟪v, u⟫} ∧
        ∀ u ∈ UnitSphere d, ⟪v, u⟫ ≤ 0 → P (transienceEvent u) = 0 := by
  have hℓ1 : P (transienceEvent ℓ) = 1 := (zero_one ℓ hℓ).resolve_left hpos.ne'
  obtain ⟨v, hvℓ, hv1⟩ := ballistic ℓ hℓ hℓ1
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hvℓ
  -- A direction of positive transience probability has positive drift `v · u > 0`.
  have hdrift : ∀ u ∈ UnitSphere d, 0 < P (transienceEvent u) → 0 < ⟪v, u⟫ := by
    intro u hu hupos
    have hu1 : P (transienceEvent u) = 1 := (zero_one u hu).resolve_left hupos.ne'
    obtain ⟨w, hwu, hw1⟩ := ballistic u hu hu1
    rwa [eq_of_velocityEvent_eq_one P hv1 hw1]
  -- A direction of positive drift is almost surely transient.
  have htrans : ∀ u, 0 < ⟪v, u⟫ → P (transienceEvent u) = 1 := by
    intro u hvu
    apply le_antisymm prob_le_one
    rw [← hv1]
    exact measure_mono (velocityEvent_subset_transienceEvent hvu)
  refine ⟨hℓ1, v, hv0, hvℓ, hv1, ?_, ?_, ?_⟩
  · ext u
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hu, h1⟩
      exact ⟨hu, by rw [h1]; exact zero_lt_one⟩
    · rintro ⟨hu, hupos⟩
      exact ⟨hu, (zero_one u hu).resolve_left hupos.ne'⟩
  · ext u
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hu, hupos⟩
      exact ⟨hu, hdrift u hu hupos⟩
    · rintro ⟨hu, hvu⟩
      exact ⟨hu, by rw [htrans u hvu]; exact zero_lt_one⟩
  · intro u hu hvu
    refine (zero_one u hu).resolve_right fun h1 => ?_
    have hpos' := hdrift u hu (by rw [h1]; exact zero_lt_one)
    linarith

end FrdBallisticity
