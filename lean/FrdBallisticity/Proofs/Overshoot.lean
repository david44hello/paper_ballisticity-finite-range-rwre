-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FrdBallisticity.Defs
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Sqrt

/-!
# The overshoot tail bound (2.9)

Paper, Section 2.4, (2.8)–(2.9). Route: for a level `n`, on
`D ∩ {K ≤ n} ∩ {O_j ≤ n for all 1 ≤ j < n}` the bound (2.8) gives `L ≤ M + n (M + 1 + n)`.
A union bound then gives `P(D ∩ {M + n (M + 1 + n) < L}) ≤ (1 - q)^n + n P(n < O_1)`, and both
terms decay faster than any power of `n`. Choosing `n = ⌊√N⌋ - (M + 1)` makes
`M + n (M + 1 + n) ≤ N ≤ (M + 3)^2 n^2`, which converts decay in `n` into decay in `N`.
-/

public section

namespace FrdBallisticity

open Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

/-- Deterministic form of (2.8): if `K ≤ n` and all overshoots `O_j` with `1 ≤ j < n` are at most
`n`, then `L ≤ M + n (M + 1 + n)`. -/
lemma overshoot_L_le_of_good {M n Kω Lω : ℕ} {Oω : ℕ → ℕ}
    (h28 : Lω ≤ M + ∑ j ∈ Finset.Ico 1 Kω, (M + 1 + Oω j))
    (hK : Kω ≤ n) (hO : ∀ j ∈ Finset.Ico 1 n, Oω j ≤ n) :
    Lω ≤ M + n * (M + 1 + n) := by
  have hsum : ∑ j ∈ Finset.Ico 1 Kω, (M + 1 + Oω j) ≤
      (Finset.Ico 1 Kω).card • (M + 1 + n) := by
    apply Finset.sum_le_card_nsmul
    intro j hj
    have hj' : j ∈ Finset.Ico 1 n := by
      simp only [Finset.mem_Ico] at hj ⊢
      omega
    have := hO j hj'
    omega
  have hcard : (Finset.Ico 1 Kω).card ≤ n := by
    simp only [Nat.card_Ico]
    omega
  have hmul : (Finset.Ico 1 Kω).card • (M + 1 + n) ≤ n * (M + 1 + n) := by
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ hcard
  calc Lω ≤ M + ∑ j ∈ Finset.Ico 1 Kω, (M + 1 + Oω j) := h28
    _ ≤ M + n * (M + 1 + n) := Nat.add_le_add_left (hsum.trans hmul) M

/-- The bad event at level `n` is covered by `{n < K}` and the events `{n < O_j}`, `1 ≤ j < n`. -/
lemma overshoot_bad_subset {Ω : Type*} (M n : ℕ) (K : Ω → ℕ) (O : ℕ → Ω → ℕ) (L : Ω → ℕ)
    (D : Set Ω)
    (h_2_8 : ∀ ω ∈ D, L ω ≤ M + ∑ j ∈ Finset.Ico 1 (K ω), (M + 1 + O j ω)) :
    D ∩ {ω | M + n * (M + 1 + n) < L ω} ⊆
      {ω | n < K ω} ∪ ⋃ j ∈ Finset.Ico 1 n, {ω | n < O j ω} := by
  rintro ω ⟨hωD, hωL⟩
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists,
    not_lt] at hcon
  obtain ⟨hK, hO⟩ := hcon
  have hle := overshoot_L_le_of_good (h_2_8 ω hωD) hK (fun j hj => hO j hj)
  exact absurd hωL (not_lt.mpr hle)

/-- Union bound at level `n`: `P(D ∩ {M + n (M + 1 + n) < L}) ≤ (1 - q)^n + n P(n < O_1)`. -/
lemma overshoot_measure_bad_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (M : ℕ) (q : ℝ)
    (K : Ω → ℕ) (O : ℕ → Ω → ℕ) (L : Ω → ℕ) (D : Set Ω)
    (h_2_8 : ∀ ω ∈ D, L ω ≤ M + ∑ j ∈ Finset.Ico 1 (K ω), (M + 1 + O j ω))
    (hK : ∀ k : ℕ, P {ω | k < K ω} ≤ ENNReal.ofReal ((1 - q) ^ k))
    (hOlaw : ∀ j : ℕ, 1 ≤ j → ∀ t : ℕ, P {ω | t < O j ω} = P {ω | t < O 1 ω}) (n : ℕ) :
    P (D ∩ {ω | M + n * (M + 1 + n) < L ω}) ≤
      ENNReal.ofReal ((1 - q) ^ n) + (n : ℝ≥0∞) * P {ω | n < O 1 ω} := by
  calc P (D ∩ {ω | M + n * (M + 1 + n) < L ω})
      ≤ P ({ω | n < K ω} ∪ ⋃ j ∈ Finset.Ico 1 n, {ω | n < O j ω}) :=
        measure_mono (overshoot_bad_subset M n K O L D h_2_8)
    _ ≤ P {ω | n < K ω} + P (⋃ j ∈ Finset.Ico 1 n, {ω | n < O j ω}) := measure_union_le _ _
    _ ≤ ENNReal.ofReal ((1 - q) ^ n) + ∑ j ∈ Finset.Ico 1 n, P {ω | n < O j ω} :=
        add_le_add (hK n) (measure_biUnion_finset_le _ _)
    _ = ENNReal.ofReal ((1 - q) ^ n) + ∑ j ∈ Finset.Ico 1 n, P {ω | n < O 1 ω} := by
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        exact hOlaw j (Finset.mem_Ico.mp hj).1 n
    _ ≤ ENNReal.ofReal ((1 - q) ^ n) + (n : ℝ≥0∞) * P {ω | n < O 1 ω} := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
        gcongr
        exact_mod_cast Nat.sub_le n 1

/-- Real-valued form: for any level `n` with `M + n (M + 1 + n) ≤ N`, the conditional tail
`P[N < L | D]` is at most `(P D)⁻¹ ((1 - q)^n + n P(n < O_1))`. -/
lemma overshoot_cond_toReal_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (M : ℕ) (q : ℝ) (hq1 : q ≤ 1)
    (K : Ω → ℕ) (O : ℕ → Ω → ℕ) (L : Ω → ℕ) (D : Set Ω) (hD : MeasurableSet D)
    (hDpos : P D ≠ 0)
    (h_2_8 : ∀ ω ∈ D, L ω ≤ M + ∑ j ∈ Finset.Ico 1 (K ω), (M + 1 + O j ω))
    (hK : ∀ k : ℕ, P {ω | k < K ω} ≤ ENNReal.ofReal ((1 - q) ^ k))
    (hOlaw : ∀ j : ℕ, 1 ≤ j → ∀ t : ℕ, P {ω | t < O j ω} = P {ω | t < O 1 ω})
    (N n : ℕ) (hnN : M + n * (M + 1 + n) ≤ N) :
    ((P[|D]) {ω | N < L ω}).toReal ≤
      ((P D)⁻¹).toReal * ((1 - q) ^ n + (n : ℝ) * (P {ω | n < O 1 ω}).toReal) := by
  have hsub : D ∩ {ω | N < L ω} ⊆ D ∩ {ω | M + n * (M + 1 + n) < L ω} := by
    rintro ω ⟨hωD, hωL⟩
    refine ⟨hωD, ?_⟩
    simp only [Set.mem_ofPred_eq] at hωL ⊢
    omega
  have hle : (P[|D]) {ω | N < L ω} ≤
      (P D)⁻¹ * (ENNReal.ofReal ((1 - q) ^ n) + (n : ℝ≥0∞) * P {ω | n < O 1 ω}) := by
    rw [cond_apply hD P]
    gcongr
    exact (measure_mono hsub).trans
      (overshoot_measure_bad_le P M q K O L D h_2_8 hK hOlaw n)
  have hinv : (P D)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hDpos
  have hO1 : P {ω | n < O 1 ω} ≠ ∞ := measure_ne_top P _
  have hfin : (P D)⁻¹ * (ENNReal.ofReal ((1 - q) ^ n) + (n : ℝ≥0∞) * P {ω | n < O 1 ω}) ≠ ∞ :=
    ENNReal.mul_ne_top hinv (ENNReal.add_ne_top.mpr
      ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hO1⟩)
  have hpow : 0 ≤ (1 - q) ^ n := pow_nonneg (sub_nonneg.mpr hq1) n
  refine (ENNReal.toReal_mono hfin hle).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hO1), ENNReal.toReal_ofReal hpow,
    ENNReal.toReal_mul, ENNReal.toReal_natCast]

/-- Both terms of the union bound decay faster than every power of the level `n`. -/
lemma overshoot_level_decay {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (q : ℝ)
    (hq : 0 < q) (hq1 : q ≤ 1) (O : ℕ → Ω → ℕ)
    (hOtail : ∀ J : ℕ,
      Tendsto (fun t : ℕ => (t : ℝ) ^ J * (P {ω | t < O 1 ω}).toReal) atTop (𝓝 0))
    (m : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ m * ((1 - q) ^ n + (n : ℝ) * (P {ω | n < O 1 ω}).toReal))
      atTop (𝓝 0) := by
  have habs : |1 - q| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one m habs
  have h2 := hOtail (m + 1)
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine hsum.congr (fun n => ?_)
  ring

/-- The level `n(N) = ⌊√N⌋ - (M + 1)` tends to infinity with `N`. -/
lemma overshoot_level_tendsto (M : ℕ) :
    Tendsto (fun N : ℕ => Nat.sqrt N - (M + 1)) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨(b + M + 1) * (b + M + 1), fun N hN => ?_⟩
  have hs : b + M + 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr hN
  omega

/-- The level `n(N) = ⌊√N⌋ - (M + 1)` is admissible: `M + n (M + 1 + n) ≤ N` once `n ≥ 1`. -/
lemma overshoot_level_admissible (M N : ℕ) (hn : 1 ≤ Nat.sqrt N - (M + 1)) :
    M + (Nat.sqrt N - (M + 1)) * (M + 1 + (Nat.sqrt N - (M + 1))) ≤ N := by
  set n := Nat.sqrt N - (M + 1) with hn_def
  have hs : Nat.sqrt N = n + (M + 1) := by omega
  have hsq : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
  rw [hs] at hsq
  nlinarith

/-- The level `n(N) = ⌊√N⌋ - (M + 1)` is not too small: `N ≤ (M + 3)^2 n^2` once `n ≥ 1`. -/
lemma overshoot_level_large (M N : ℕ) (hn : 1 ≤ Nat.sqrt N - (M + 1)) :
    (N : ℝ) ≤ ((M : ℝ) + 3) ^ 2 * ((Nat.sqrt N - (M + 1) : ℕ) : ℝ) ^ 2 := by
  set n := Nat.sqrt N - (M + 1) with hn_def
  have hs : Nat.sqrt N = n + (M + 1) := by omega
  have hlt : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
  rw [hs] at hlt
  have hlin : n + (M + 1) + 1 ≤ (M + 3) * n := by nlinarith
  have hsq : N ≤ ((M + 3) * n) * ((M + 3) * n) :=
    hlt.le.trans (Nat.mul_le_mul hlin hlin)
  have hcast : (N : ℝ) ≤ (((M + 3) * n * ((M + 3) * n) : ℕ) : ℝ) := by exact_mod_cast hsq
  calc (N : ℝ) ≤ (((M + 3) * n * ((M + 3) * n) : ℕ) : ℝ) := hcast
    _ = ((M : ℝ) + 3) ^ 2 * (n : ℝ) ^ 2 := by push_cast; ring

/-- (2.9) with natural exponents. -/
lemma overshoot_tail_nat {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (M : ℕ) (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1)
    (K : Ω → ℕ) (O : ℕ → Ω → ℕ) (L : Ω → ℕ) (D : Set Ω) (hD : MeasurableSet D)
    (hDpos : P D ≠ 0)
    (h_2_8 : ∀ ω ∈ D, L ω ≤ M + ∑ j ∈ Finset.Ico 1 (K ω), (M + 1 + O j ω))
    (hK : ∀ k : ℕ, P {ω | k < K ω} ≤ ENNReal.ofReal ((1 - q) ^ k))
    (hOlaw : ∀ j : ℕ, 1 ≤ j → ∀ t : ℕ, P {ω | t < O j ω} = P {ω | t < O 1 ω})
    (hOtail : ∀ J : ℕ,
      Tendsto (fun t : ℕ => (t : ℝ) ^ J * (P {ω | t < O 1 ω}).toReal) atTop (𝓝 0))
    (m : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ m * ((P[|D]) {ω | N < L ω}).toReal) atTop (𝓝 0) := by
  set c : ℝ := ((P D)⁻¹).toReal with hc
  set A : ℝ := (((M : ℝ) + 3) ^ 2) ^ m with hA
  set h : ℕ → ℝ := fun n => (n : ℝ) ^ (2 * m) *
    ((1 - q) ^ n + (n : ℝ) * (P {ω | n < O 1 ω}).toReal) with hh
  have hlev := overshoot_level_tendsto M
  have hupper : Tendsto (fun N : ℕ => c * A * h (Nat.sqrt N - (M + 1))) atTop (𝓝 0) := by
    have := ((overshoot_level_decay P q hq hq1 O hOtail (2 * m)).comp hlev).const_mul (c * A)
    rw [mul_zero] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun N => mul_nonneg (pow_nonneg (Nat.cast_nonneg N) m)
      ENNReal.toReal_nonneg) ?_
  filter_upwards [hlev.eventually_ge_atTop 1] with N hN
  set n := Nat.sqrt N - (M + 1) with hn_def
  have hq1' : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hbound := overshoot_cond_toReal_le P M q hq1 K O L D hD hDpos h_2_8 hK hOlaw N n
    (overshoot_level_admissible M N hN)
  have hNle : (N : ℝ) ≤ ((M : ℝ) + 3) ^ 2 * (n : ℝ) ^ 2 := overshoot_level_large M N hN
  have hpowN : (N : ℝ) ^ m ≤ (((M : ℝ) + 3) ^ 2 * (n : ℝ) ^ 2) ^ m :=
    pow_le_pow_left₀ (Nat.cast_nonneg N) hNle m
  have hgnn : 0 ≤ (1 - q) ^ n + (n : ℝ) * (P {ω | n < O 1 ω}).toReal :=
    add_nonneg (pow_nonneg hq1' n) (mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg)
  have hcnn : 0 ≤ c := ENNReal.toReal_nonneg
  have hsplit : (((M : ℝ) + 3) ^ 2 * (n : ℝ) ^ 2) ^ m =
      (((M : ℝ) + 3) ^ 2) ^ m * (n : ℝ) ^ (2 * m) := by
    rw [mul_pow, pow_mul]
  calc (N : ℝ) ^ m * ((P[|D]) {ω | N < L ω}).toReal
      ≤ (((M : ℝ) + 3) ^ 2 * (n : ℝ) ^ 2) ^ m *
          (c * ((1 - q) ^ n + (n : ℝ) * (P {ω | n < O 1 ω}).toReal)) :=
        mul_le_mul hpowN hbound ENNReal.toReal_nonneg
          (pow_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) m)
    _ = c * A * h n := by
        rw [hsplit]
        simp only [hh, hA]
        ring

/-- The tail bound with the domination (2.8) holding at every point of `D`. -/
theorem eq_2_9_overshoot_tail_pointwise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (M : ℕ) (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1)
    (K : Ω → ℕ) (O : ℕ → Ω → ℕ) (L : Ω → ℕ) (D : Set Ω) (hD : MeasurableSet D)
    (hDpos : P D ≠ 0)
    (h_2_8 : ∀ ω ∈ D, L ω ≤ M + ∑ j ∈ Finset.Ico 1 (K ω), (M + 1 + O j ω))
    (hK : ∀ k : ℕ, P {ω | k < K ω} ≤ ENNReal.ofReal ((1 - q) ^ k))
    (hOlaw : ∀ j : ℕ, 1 ≤ j → ∀ t : ℕ, P {ω | t < O j ω} = P {ω | t < O 1 ω})
    (hOtail : ∀ J : ℕ,
      Tendsto (fun t : ℕ => (t : ℝ) ^ J * (P {ω | t < O 1 ω}).toReal) atTop (𝓝 0)) :
    ∀ J : ℝ, 0 < J →
      Tendsto (fun N : ℕ => (N : ℝ) ^ J * ((P[|D]) {ω | N < L ω}).toReal) atTop (𝓝 0) := by
  intro J _hJ
  have hnat := overshoot_tail_nat P M q hq hq1 K O L D hD hDpos h_2_8 hK hOlaw hOtail ⌈J⌉₊
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnat
    (Eventually.of_forall fun N => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) J)
      ENNReal.toReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hrpow : (N : ℝ) ^ J ≤ (N : ℝ) ^ ⌈J⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (Nat.le_ceil J)
  exact mul_le_mul_of_nonneg_right hrpow ENNReal.toReal_nonneg

/-- The tail bound with the domination (2.8) holding almost surely on `D`: modify `L` on the null
exception set (where it is set to `0`) and apply the pointwise version; the two conditioned tail
probabilities agree because the modification changes `L` only on a `P`-null set. -/
theorem eq_2_9_overshoot_tail_proof {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (M : ℕ) (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1)
    (K : Ω → ℕ) (O : ℕ → Ω → ℕ) (L : Ω → ℕ) (D : Set Ω) (hD : MeasurableSet D)
    (hDpos : P D ≠ 0)
    (h_2_8 : ∀ᵐ ω ∂P, ω ∈ D → L ω ≤ M + ∑ j ∈ Finset.Ico 1 (K ω), (M + 1 + O j ω))
    (hK : ∀ k : ℕ, P {ω | k < K ω} ≤ ENNReal.ofReal ((1 - q) ^ k))
    (hOlaw : ∀ j : ℕ, 1 ≤ j → ∀ t : ℕ, P {ω | t < O j ω} = P {ω | t < O 1 ω})
    (hOtail : ∀ J : ℕ,
      Tendsto (fun t : ℕ => (t : ℝ) ^ J * (P {ω | t < O 1 ω}).toReal) atTop (𝓝 0)) :
    ∀ J : ℝ, 0 < J →
      Tendsto (fun N : ℕ => (N : ℝ) ^ J * ((P[|D]) {ω | N < L ω}).toReal) atTop (𝓝 0) := by
  classical
  set L' : Ω → ℕ := fun ω =>
    if (ω ∈ D → L ω ≤ M + ∑ j ∈ Finset.Ico 1 (K ω), (M + 1 + O j ω)) then L ω else 0 with hL'def
  have hL' : ∀ ω ∈ D, L' ω ≤ M + ∑ j ∈ Finset.Ico 1 (K ω), (M + 1 + O j ω) := by
    intro ω hω
    simp only [hL'def]
    split_ifs with h
    · exact h hω
    · exact Nat.zero_le _
  have hae : ∀ᵐ ω ∂P, L' ω = L ω := by
    filter_upwards [h_2_8] with ω h
    simp only [hL'def]
    split_ifs
    rfl
  have key := eq_2_9_overshoot_tail_pointwise P M q hq hq1 K O L' D hD hDpos hL' hK hOlaw hOtail
  intro J hJ
  refine (key J hJ).congr fun N => ?_
  have hset : {ω | N < L' ω} =ᵐ[P[|D]] {ω | N < L ω} := by
    refine cond_absolutelyContinuous.ae_le ?_
    filter_upwards [hae] with ω h
    simp only [h]
  rw [measure_congr hset]

end FrdBallisticity
