-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FrdBallisticity.Defs
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.Notation

/-! Lemma 2.4, the inverse moment (2.5): a geometric lower tail `Q(Y < δ^j) ≤ ρ^{j-1}` gives a
finite negative moment `E_Q[Y^{-λ₀}]` whenever `ρ δ^{-λ₀} < 1`. Pointwise, `Y^{-λ₀}` is bounded by
`δ^{-λ₀} + ∑_k δ^{-(k+2)λ₀} 1{Y < δ^{k+1}}` on `{Y > 0}` (the shell `δ^{k+2} ≤ Y < δ^{k+1}` is
found by `Nat.find`); integrating gives a geometric series in `ρ δ^{-λ₀}`. -/

public section
namespace FrdBallisticity
open Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

/-- A small positive `λ₀` makes `ρ δ^{-λ₀} < 1`: the map `λ ↦ ρ δ^{-λ}` is continuous with value
`ρ < 1` at `λ = 0`. -/
private lemma exists_small_lam (δ ρ : ℝ) (hδ0 : 0 < δ) (hρ1 : ρ < 1) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ρ * δ ^ (-lam₀) < 1 := by
  have hcont : ContinuousAt (fun lam : ℝ => ρ * δ ^ (-lam)) 0 :=
    continuousAt_const.mul
      ((Real.continuousAt_const_rpow (b := -0) hδ0.ne').comp continuousAt_neg)
  have hlim : ∀ᶠ lam in 𝓝 (0 : ℝ), ρ * δ ^ (-lam) < 1 :=
    hcont.tendsto.eventually_lt_const (by simpa using hρ1)
  obtain ⟨lam, hlt, hpos⟩ :=
    ((hlim.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨lam, hpos, hlt⟩

/-- `(δ^n)^{-λ} = (δ^{-λ})^n` for `δ ≥ 0`. -/
private lemma pow_rpow_neg (δ lam : ℝ) (hδ0 : 0 ≤ δ) (n : ℕ) :
    (δ ^ n) ^ (-lam) = (δ ^ (-lam)) ^ n :=
  (Real.rpow_pow_comm hδ0 (-lam) n).symm

/-- The pointwise shell bound: for `0 < y`,
`ENNReal.ofReal (y^{-λ}) ≤ ofReal a + ∑' k, 1{y < δ^{k+1}} · (ofReal a)^{k+2}` with `a = δ^{-λ}`. -/
private lemma shell_bound (δ lam y : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hlam : 0 < lam)
    (hy : 0 < y) :
    ENNReal.ofReal (y ^ (-lam)) ≤ ENNReal.ofReal (δ ^ (-lam)) +
      ∑' k : ℕ, Set.indicator {x : ℝ | x < δ ^ (k + 1)}
        (fun _ => ENNReal.ofReal (δ ^ (-lam)) ^ (k + 2)) y := by
  have hex : ∃ n : ℕ, δ ^ n ≤ y := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hy hδ1
    exact ⟨n, hn.le⟩
  set n := Nat.find hex with hn_def
  have hspec : δ ^ n ≤ y := Nat.find_spec hex
  have hnonpos : -lam ≤ 0 := by linarith
  have hδpow : ∀ m : ℕ, 0 < δ ^ m := fun m => pow_pos hδ0 m
  rcases Nat.lt_or_ge n 2 with hsmall | hbig
  · -- Shell `y ≥ δ`: bounded by `δ^{-λ}`.
    have hδy : δ ≤ y := by
      have : δ ^ 1 ≤ δ ^ n ∨ n = 0 := by
        rcases Nat.lt_or_ge n 1 with h0 | h1
        · right; omega
        · left; exact pow_le_pow_of_le_one hδ0.le hδ1.le (by omega)
      rcases this with h | h
      · simpa using h.trans hspec
      · rw [h, pow_zero] at hspec; linarith
    have hle : y ^ (-lam) ≤ δ ^ (-lam) := Real.rpow_le_rpow_of_nonpos hδ0 hδy hnonpos
    exact (ENNReal.ofReal_le_ofReal hle).trans le_self_add
  · -- Shell `δ^{k+2} ≤ y < δ^{k+1}` with `n = k + 2`.
    obtain ⟨k, hk⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hlt : y < δ ^ (k + 1) := by
      have := Nat.find_min hex (show k + 1 < n by omega)
      exact lt_of_not_ge this
    rw [hk] at hspec
    have hle : y ^ (-lam) ≤ (δ ^ (-lam)) ^ (k + 2) := by
      rw [← pow_rpow_neg δ lam hδ0.le]
      exact Real.rpow_le_rpow_of_nonpos (hδpow _) hspec hnonpos
    have hterm : ENNReal.ofReal (y ^ (-lam)) ≤
        Set.indicator {x : ℝ | x < δ ^ (k + 1)}
          (fun _ => ENNReal.ofReal (δ ^ (-lam)) ^ (k + 2)) y := by
      rw [Set.indicator_of_mem (show y ∈ {x : ℝ | x < δ ^ (k + 1)} from hlt),
        ← ENNReal.ofReal_pow (Real.rpow_nonneg hδ0.le _)]
      exact ENNReal.ofReal_le_ofReal hle
    exact hterm.trans ((ENNReal.le_tsum (f := fun j : ℕ => Set.indicator {x : ℝ | x < δ ^ (j + 1)}
      (fun _ => ENNReal.ofReal (δ ^ (-lam)) ^ (j + 2)) y) k).trans le_add_self)

theorem eq_2_5_inverse_moment_proof {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] (Y : Ω → ℝ) (hY : Measurable Y) (hpos : ∀ᵐ ω ∂Q, 0 < Y ω)
    (δ ρ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (htail : ∀ j : ℕ, 1 ≤ j → Q {ω | Y ω < δ ^ j} ≤ ENNReal.ofReal (ρ ^ (j - 1))) :
    (∃ lam₀ : ℝ, 0 < lam₀ ∧ ρ * δ ^ (-lam₀) < 1) ∧
      ∀ lam₀ : ℝ, 0 < lam₀ → ρ * δ ^ (-lam₀) < 1 → Integrable (fun ω => Y ω ^ (-lam₀)) Q := by
  refine ⟨exists_small_lam δ ρ hδ0 hρ1, fun lam hlam hr => ?_⟩
  set A : ENNReal := ENNReal.ofReal (δ ^ (-lam)) with hA
  have hmeasS : ∀ k : ℕ, MeasurableSet {ω | Y ω < δ ^ (k + 1)} :=
    fun k => measurableSet_lt hY measurable_const
  -- Pointwise domination, almost surely.
  have hdom : ∀ᵐ ω ∂Q, ENNReal.ofReal (Y ω ^ (-lam)) ≤
      A + ∑' k : ℕ, Set.indicator {ω | Y ω < δ ^ (k + 1)} (fun _ => A ^ (k + 2)) ω := by
    filter_upwards [hpos] with ω hω
    exact shell_bound δ lam (Y ω) hδ0 hδ1 hlam hω
  -- Integrate the domination.
  have hint : ∫⁻ ω, ENNReal.ofReal (Y ω ^ (-lam)) ∂Q ≤
      A + ∑' k : ℕ, A ^ (k + 2) * ENNReal.ofReal ρ ^ k := by
    refine (lintegral_mono_ae hdom).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_tsum fun k => (measurable_const.indicator (hmeasS k)).aemeasurable]
    gcongr with k
    rw [lintegral_indicator_const (hmeasS k)]
    gcongr
    have := htail (k + 1) (by omega)
    simpa [ENNReal.ofReal_pow hρ0] using this
  -- The geometric series is finite.
  have hgeom : ∑' k : ℕ, A ^ (k + 2) * ENNReal.ofReal ρ ^ k < ⊤ := by
    have hsplit : ∀ k : ℕ, A ^ (k + 2) * ENNReal.ofReal ρ ^ k =
        A ^ 2 * (A * ENNReal.ofReal ρ) ^ k := fun k => by ring
    simp_rw [hsplit, ENNReal.tsum_mul_left]
    refine ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ?_
    rw [tsum_geometric_lt_top, hA, ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ0.le _),
      ENNReal.ofReal_lt_one, mul_comm]
    exact hr
  have hfin : ∫⁻ ω, ENNReal.ofReal (Y ω ^ (-lam)) ∂Q < ⊤ :=
    hint.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hgeom⟩)
  have hnonneg : 0 ≤ᵐ[Q] fun ω => Y ω ^ (-lam) := by
    filter_upwards [hpos] with ω hω
    exact Real.rpow_nonneg hω.le _
  exact ⟨(hY.pow_const (-lam)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hnonneg).mpr hfin⟩

end FrdBallisticity
