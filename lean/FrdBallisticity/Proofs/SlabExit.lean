-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FrdBallisticity.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Notation
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Theorem 1.3 item 2: slab exit through the back face has super-polynomially small probability

Proof route (paper, Section 2.4). On the full-measure set where the regeneration structure holds,
if `X_n · u ≤ -A` then either `R_0 ≥ A / (3D)`, or for the bracketing index `k = j + 1`
(`τ_k ≤ n ≤ τ_{k+1}`) one has `R_k ≥ (A + jμ)/(3D)` or `|S_k| ≥ (A + jμ)/3`, where
`S_k = ∑_{i ∈ [1, k)} (Δ_i - μ)` and `D = d + 1` bounds `|⟪x, u⟫| ≤ D ‖x‖_∞`.
A union bound plus Markov's inequality with the `2(r+2)`-th moment gives
`P(event) ≤ P(R_0 ≥ A/(3D)) + K A^{-r}`, and `hR0` handles the first term.
-/

public section

namespace FrdBallisticity

open Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

/-! ### Deterministic lemmas -/

/-- `|⟪x, u⟫| ≤ (d + 1) ‖x‖_∞` for a lattice site `x` and a unit vector `u`. -/
theorem slab_inner_le {d : ℕ} (x : Site d) (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
    |⟪toR x, u⟫| ≤ ((d : ℝ) + 1) * ‖x‖ := by
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hsq : ‖toR x‖ ^ 2 ≤ (((d : ℝ) + 1) * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i, ‖(toR x) i‖ ^ 2 ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          have h1 : ‖(toR x) i‖ = ‖x i‖ := by simp [toR, Int.norm_eq_abs]
          rw [h1]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
      _ = (d : ℝ) * ‖x‖ ^ 2 := by simp
      _ ≤ (((d : ℝ) + 1) * ‖x‖) ^ 2 := by
          nlinarith [sq_nonneg ‖x‖, mul_nonneg (mul_nonneg hd hd) (sq_nonneg ‖x‖),
            mul_nonneg hd (sq_nonneg ‖x‖)]
  have hnorm : ‖toR x‖ ≤ ((d : ℝ) + 1) * ‖x‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
  calc |⟪toR x, u⟫| ≤ ‖toR x‖ * ‖u‖ := abs_real_inner_le_norm _ _
    _ = ‖toR x‖ := by rw [hu, mul_one]
    _ ≤ _ := hnorm

/-- `toR` commutes with subtraction. -/
theorem slab_toR_sub {d : ℕ} (x y : Site d) : toR (x - y) = toR x - toR y := by
  ext i
  simp [toR]

/-- For a strictly increasing `τ` and `n ≥ τ 1`, some `k ≥ 1` has `τ k ≤ n ≤ τ (k + 1)`. -/
theorem slab_bracket (τ : ℕ → ℕ) (hτ : StrictMono τ) (n : ℕ) (hn : τ 1 ≤ n) :
    ∃ k, 1 ≤ k ∧ τ k ≤ n ∧ n ≤ τ (k + 1) := by
  have hex : ∃ k, n < τ k := ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (hτ.id_le (n + 1))⟩
  have hk0 : n < τ (Nat.find hex) := Nat.find_spec hex
  have hmin : ∀ k < Nat.find hex, ¬ n < τ k := fun k hk => Nat.find_min hex hk
  have h1 : 1 < Nat.find hex := by
    by_contra h
    push Not at h
    have : τ (Nat.find hex) ≤ τ 1 := hτ.monotone h
    omega
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
  refine ⟨k, by omega, ?_, ?_⟩
  · have := hmin k (by omega)
    omega
  · rw [← hk]
    exact hk0.le

/-- Telescoping: if `Δ k = f (k+1) - f k` for `k ≥ 1`, then `f k = f 1 + ∑_{[1,k)} Δ`. -/
theorem slab_telescope (f Δ : ℕ → ℝ) (hΔ : ∀ k, 1 ≤ k → Δ k = f (k + 1) - f k) :
    ∀ k, 1 ≤ k → f k = f 1 + ∑ j ∈ Finset.Ico 1 k, Δ j := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, hΔ k hk]
    linarith

/-- Deterministic containment: on the regeneration structure, a visit to `{⟪x, u⟫ ≤ -A}` forces
`R_0`, some `R_{j+1}`, or some centered partial sum `S_{j+1}` to be large. -/
theorem slab_contain {d : ℕ} (X : ℕ → Site d) (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1)
    (τ : ℕ → ℕ) (Δ R : ℕ → ℝ) (R0 : ℝ) (μ : ℝ) (hμ : 0 < μ)
    (hτ : StrictMono τ) (h0 : ∀ n ≤ τ 1, (‖X n‖ : ℝ) ≤ R0)
    (hk : ∀ k, 1 ≤ k → Δ k = ⟪toR (X (τ (k + 1))) - toR (X (τ k)), u⟫ ∧
        ∀ n, τ k ≤ n → n ≤ τ (k + 1) → (‖X n - X (τ k)‖ : ℝ) ≤ R k)
    (A : ℝ) (hA : 0 < A) (n : ℕ) (hn : ⟪toR (X n), u⟫ ≤ -A) :
    A / (3 * ((d : ℝ) + 1)) ≤ R0 ∨ ∃ j : ℕ, (A + j * μ) / (3 * ((d : ℝ) + 1)) ≤ R (j + 1) ∨
      (A + j * μ) / 3 ≤ |∑ i ∈ Finset.Ico 1 (j + 1), (Δ i - μ)| := by
  have hDpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hinner : ∀ x : Site d, -(((d : ℝ) + 1) * ‖x‖) ≤ ⟪toR x, u⟫ :=
    fun x => neg_le_of_abs_le (slab_inner_le x u hu)
  by_cases hcase : n ≤ τ 1
  · left
    have h1 := h0 n hcase
    have h2 := hinner (X n)
    rw [div_le_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left h1 hDpos.le
    have h4 : 0 ≤ ((d : ℝ) + 1) * R0 := mul_nonneg hDpos.le (le_trans (norm_nonneg _) h1)
    nlinarith
  · push Not at hcase
    obtain ⟨k, hk1, hkn, hnk⟩ := slab_bracket τ hτ n hcase.le
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have htel : ⟪toR (X (τ (j + 1))), u⟫ =
        ⟪toR (X (τ 1)), u⟫ + ∑ i ∈ Finset.Ico 1 (j + 1), Δ i :=
      slab_telescope (fun i => ⟪toR (X (τ i)), u⟫) Δ
        (fun i hi => by rw [(hk i hi).1, inner_sub_left]) (j + 1) hk1
    have hsum : ∑ i ∈ Finset.Ico 1 (j + 1), (Δ i - μ) =
        ∑ i ∈ Finset.Ico 1 (j + 1), Δ i - j * μ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        Nat.add_sub_cancel]
    have hsplit : ⟪toR (X n), u⟫ =
        ⟪toR (X (τ (j + 1))), u⟫ + ⟪toR (X n - X (τ (j + 1))), u⟫ := by
      rw [slab_toR_sub, inner_sub_left]
      ring
    have hf1 : -(((d : ℝ) + 1) * R0) ≤ ⟪toR (X (τ 1)), u⟫ := by
      have h5 := hinner (X (τ 1))
      have h6 := mul_le_mul_of_nonneg_left (h0 (τ 1) le_rfl) hDpos.le
      linarith
    have hRk : -(((d : ℝ) + 1) * R (j + 1)) ≤ ⟪toR (X n - X (τ (j + 1))), u⟫ := by
      have h5 := hinner (X n - X (τ (j + 1)))
      have h6 := mul_le_mul_of_nonneg_left ((hk (j + 1) hk1).2 n hkn hnk) hDpos.le
      linarith
    have hS := neg_abs_le (∑ i ∈ Finset.Ico 1 (j + 1), (Δ i - μ))
    have hjμ : 0 ≤ (j : ℝ) * μ := by positivity
    by_contra hcon
    push Not at hcon
    obtain ⟨hc0, hcj⟩ := hcon
    obtain ⟨hcR, hcS⟩ := hcj j
    rw [lt_div_iff₀ (by positivity)] at hc0 hcR
    rw [lt_div_iff₀ (by norm_num)] at hcS
    nlinarith

/-! ### Probability lemmas -/

/-- Markov's inequality with a `p`-th absolute moment. -/
theorem slab_markov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (f : Ω → ℝ) (p : ℕ) (hint : Integrable (fun ω => |f ω| ^ p) P) (M : ℝ)
    (hM : ∫ ω, |f ω| ^ p ∂P ≤ M) (t : ℝ) (ht : 0 < t) :
    (P {ω | t ≤ |f ω|}).toReal ≤ M / t ^ p := by
  have hsub : {ω | t ≤ |f ω|} ⊆ {ω | t ^ p ≤ |f ω| ^ p} := by
    intro ω hω
    exact pow_le_pow_left₀ ht.le hω p
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (ae_of_all _ fun ω => by positivity) hint (t ^ p)
  have htp : 0 < t ^ p := pow_pos ht p
  rw [le_div_iff₀ htp]
  calc (P {ω | t ≤ |f ω|}).toReal * t ^ p
      ≤ (P {ω | t ^ p ≤ |f ω| ^ p}).toReal * t ^ p :=
        mul_le_mul_of_nonneg_right
          (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)) htp.le
    _ = t ^ p * P.real {ω | t ^ p ≤ |f ω| ^ p} := by rw [mul_comm, measureReal_def]
    _ ≤ ∫ ω, |f ω| ^ p ∂P := hmk
    _ ≤ M := hM

/-- The elementary decay estimate `(j+1)^{r+2} / (A + jμ)^{2(r+2)} ≤ 1 / (A^r m^{r+4} (j+1)^2)`,
`m = min 1 μ`, valid for `A ≥ 1`. -/
theorem slab_elem (A μ : ℝ) (hA : 1 ≤ A) (hμ : 0 < μ) (r j : ℕ) :
    ((j : ℝ) + 1) ^ (r + 2) / (A + j * μ) ^ (2 * (r + 2)) ≤
      1 / (A ^ r * (min 1 μ) ^ (r + 4) * ((j : ℝ) + 1) ^ 2) := by
  have hm : 0 < min 1 μ := lt_min one_pos hμ
  have hm1 : min 1 μ ≤ 1 := min_le_left _ _
  have hmμ : min 1 μ ≤ μ := min_le_right _ _
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hjm : (j : ℝ) * min 1 μ ≤ j * μ := mul_le_mul_of_nonneg_left hmμ hj
  have hjμ : 0 ≤ (j : ℝ) * μ := by positivity
  have hB1 : A ≤ A + j * μ := by linarith
  have hB2 : min 1 μ * ((j : ℝ) + 1) ≤ A + j * μ := by nlinarith
  have hBpos : 0 < A + j * μ := by linarith
  have hApos : 0 < A := by linarith
  have key : A ^ r * (min 1 μ * ((j : ℝ) + 1)) ^ (r + 4) ≤
      (A + j * μ) ^ r * (A + j * μ) ^ (r + 4) :=
    mul_le_mul (pow_le_pow_left₀ hApos.le hB1 r) (pow_le_pow_left₀ (by positivity) hB2 _)
      (by positivity) (pow_nonneg hBpos.le _)
  have hden : 0 < A ^ r * (min 1 μ) ^ (r + 4) * ((j : ℝ) + 1) ^ 2 :=
    mul_pos (mul_pos (pow_pos hApos r) (pow_pos hm _)) (by positivity)
  rw [div_le_div_iff₀ (pow_pos hBpos _) hden]
  calc ((j : ℝ) + 1) ^ (r + 2) * (A ^ r * (min 1 μ) ^ (r + 4) * ((j : ℝ) + 1) ^ 2)
      = A ^ r * (min 1 μ * ((j : ℝ) + 1)) ^ (r + 4) := by rw [mul_pow]; ring
    _ ≤ (A + j * μ) ^ r * (A + j * μ) ^ (r + 4) := key
    _ = 1 * (A + j * μ) ^ (2 * (r + 2)) := by ring

/-- Combining the two Markov bounds for one index `j` into a summable majorant. -/
theorem slab_term_le (CR CS D A μ : ℝ) (hCR : 0 ≤ CR) (hCS : 0 ≤ CS) (hD : 0 < D)
    (hA : 1 ≤ A) (hμ : 0 < μ) (r j : ℕ) (x y : ℝ)
    (hx : x ≤ CR / ((A + j * μ) / (3 * D)) ^ (2 * (r + 2)))
    (hy : y ≤ CS * ((j + 1 : ℕ) : ℝ) ^ (r + 2) / ((A + j * μ) / 3) ^ (2 * (r + 2))) :
    x + y ≤ (CR * (3 * D) ^ (2 * (r + 2)) + CS * 3 ^ (2 * (r + 2))) /
      (A ^ r * (min 1 μ) ^ (r + 4)) * (1 / ((j : ℝ) + 1) ^ 2) := by
  have hW := slab_elem A μ hA hμ r j
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hjμ : 0 ≤ (j : ℝ) * μ := by positivity
  have hBpos : 0 < A + j * μ := by linarith
  have hW1 : 1 / (A + j * μ) ^ (2 * (r + 2)) ≤
      ((j : ℝ) + 1) ^ (r + 2) / (A + j * μ) ^ (2 * (r + 2)) := by
    apply div_le_div_of_nonneg_right _ (pow_nonneg hBpos.le _)
    exact one_le_pow₀ (by linarith)
  have e1 : CR / ((A + j * μ) / (3 * D)) ^ (2 * (r + 2)) =
      CR * (3 * D) ^ (2 * (r + 2)) * (1 / (A + j * μ) ^ (2 * (r + 2))) := by
    rw [div_pow, div_div_eq_mul_div]
    ring
  have e2 : CS * ((j + 1 : ℕ) : ℝ) ^ (r + 2) / ((A + j * μ) / 3) ^ (2 * (r + 2)) =
      CS * 3 ^ (2 * (r + 2)) * (((j : ℝ) + 1) ^ (r + 2) / (A + j * μ) ^ (2 * (r + 2))) := by
    rw [div_pow, div_div_eq_mul_div]
    push_cast
    ring
  have e3 : (CR * (3 * D) ^ (2 * (r + 2)) + CS * 3 ^ (2 * (r + 2))) /
      (A ^ r * (min 1 μ) ^ (r + 4)) * (1 / ((j : ℝ) + 1) ^ 2) =
      (CR * (3 * D) ^ (2 * (r + 2)) + CS * 3 ^ (2 * (r + 2))) *
        (1 / (A ^ r * (min 1 μ) ^ (r + 4) * ((j : ℝ) + 1) ^ 2)) := by
    rw [div_mul_div_comm, mul_one, mul_one_div]
  rw [e1] at hx
  rw [e2] at hy
  rw [e3]
  have hP1 : 0 ≤ CR * (3 * D) ^ (2 * (r + 2)) := by positivity
  have hP2 : 0 ≤ CS * 3 ^ (2 * (r + 2)) := by positivity
  calc x + y ≤ CR * (3 * D) ^ (2 * (r + 2)) * (1 / (A + j * μ) ^ (2 * (r + 2))) +
        CS * 3 ^ (2 * (r + 2)) * (((j : ℝ) + 1) ^ (r + 2) / (A + j * μ) ^ (2 * (r + 2))) :=
        add_le_add hx hy
    _ ≤ CR * (3 * D) ^ (2 * (r + 2)) *
          (((j : ℝ) + 1) ^ (r + 2) / (A + j * μ) ^ (2 * (r + 2))) +
        CS * 3 ^ (2 * (r + 2)) * (((j : ℝ) + 1) ^ (r + 2) / (A + j * μ) ^ (2 * (r + 2))) :=
        add_le_add (mul_le_mul_of_nonneg_left hW1 hP1) le_rfl
    _ = (CR * (3 * D) ^ (2 * (r + 2)) + CS * 3 ^ (2 * (r + 2))) *
          (((j : ℝ) + 1) ^ (r + 2) / (A + j * μ) ^ (2 * (r + 2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hW (add_nonneg hP1 hP2)

/-- `∑ 1/(j+1)^2` converges. -/
theorem slab_summable_sq : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  simpa [Nat.cast_add, Nat.cast_one] using h

/-- The union bound: for `A ≥ 1`,
`P(∃ n, X_n·u ≤ -A) ≤ P(R_0 ≥ A/(3D)) + K_0 / (A^r m^{r+4}) · ∑ 1/(j+1)^2`. -/
theorem slab_prob_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → Site d) (u : EuclideanSpace ℝ (Fin d))
    (hu : ‖u‖ = 1) (τ : ℕ → Ω → ℕ) (Δ R : ℕ → Ω → ℝ) (R0 : Ω → ℝ) (μ : ℝ) (hμ : 0 < μ)
    (hstruct : ∀ᵐ ω ∂P, StrictMono (fun k => τ k ω) ∧
      (∀ n ≤ τ 1 ω, (‖X n ω‖ : ℝ) ≤ R0 ω) ∧
      ∀ k, 1 ≤ k →
        Δ k ω = ⟪toR (X (τ (k + 1) ω) ω) - toR (X (τ k ω) ω), u⟫ ∧
        ∀ n, τ k ω ≤ n → n ≤ τ (k + 1) ω → (‖X n ω - X (τ k ω) ω‖ : ℝ) ≤ R k ω)
    (r : ℕ) (CR CS : ℝ) (hCR0 : 0 ≤ CR) (hCS0 : 0 ≤ CS)
    (hR : ∀ k, 1 ≤ k → Integrable (fun ω => R k ω ^ (2 * (r + 2))) P ∧
      ∫ ω, |R k ω| ^ (2 * (r + 2)) ∂P ≤ CR)
    (hS : ∀ k, 1 ≤ k →
      Integrable (fun ω => |∑ j ∈ Finset.Ico 1 k, (Δ j ω - μ)| ^ (2 * (r + 2))) P ∧
      ∫ ω, |∑ j ∈ Finset.Ico 1 k, (Δ j ω - μ)| ^ (2 * (r + 2)) ∂P ≤ CS * (k : ℝ) ^ (r + 2))
    (A : ℝ) (hA : 1 ≤ A) :
    (P {ω | ∃ n, ⟪toR (X n ω), u⟫ ≤ -A}).toReal ≤
      (P {ω | A / (3 * ((d : ℝ) + 1)) ≤ R0 ω}).toReal +
      (CR * (3 * ((d : ℝ) + 1)) ^ (2 * (r + 2)) + CS * 3 ^ (2 * (r + 2))) /
        (A ^ r * (min 1 μ) ^ (r + 4)) * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2 := by
  have hDpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  set K0 : ℝ := (CR * (3 * ((d : ℝ) + 1)) ^ (2 * (r + 2)) + CS * 3 ^ (2 * (r + 2))) /
    (A ^ r * (min 1 μ) ^ (r + 4)) with hK0
  have hK0pos : 0 ≤ K0 := by
    have hm : 0 < min 1 μ := lt_min one_pos hμ
    have hApos : 0 < A := by linarith
    apply div_nonneg (by positivity)
    exact (mul_pos (pow_pos hApos r) (pow_pos hm _)).le
  let A0 : Set Ω := {ω | A / (3 * ((d : ℝ) + 1)) ≤ R0 ω}
  let B : ℕ → Set Ω := fun j => {ω | (A + j * μ) / (3 * ((d : ℝ) + 1)) ≤ R (j + 1) ω}
  let C : ℕ → Set Ω :=
    fun j => {ω | (A + j * μ) / 3 ≤ |∑ i ∈ Finset.Ico 1 (j + 1), (Δ i ω - μ)|}
  have hcont : {ω | ∃ n, ⟪toR (X n ω), u⟫ ≤ -A} ≤ᵐ[P] (A0 ∪ ⋃ j, (B j ∪ C j) : Set Ω) := by
    filter_upwards [hstruct] with ω hω
    intro hmem
    obtain ⟨n, hn⟩ := hmem
    show ω ∈ A0 ∪ ⋃ j, (B j ∪ C j)
    rcases slab_contain (fun n => X n ω) u hu (fun k => τ k ω) (fun k => Δ k ω)
      (fun k => R k ω) (R0 ω) μ hμ hω.1 hω.2.1 hω.2.2 A (by linarith) n hn with h | ⟨j, h | h⟩
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion.mpr ⟨j, Or.inl h⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨j, Or.inr h⟩)
  have hj : ∀ j : ℕ, (P (B j ∪ C j)).toReal ≤ K0 * (1 / ((j : ℝ) + 1) ^ 2) := by
    intro j
    have hjμ : 0 ≤ (j : ℝ) * μ := by positivity
    have hBpos : 0 < A + j * μ := by linarith
    have hBj : (P (B j)).toReal ≤ CR / ((A + j * μ) / (3 * ((d : ℝ) + 1))) ^ (2 * (r + 2)) := by
      have hsub : B j ⊆ {ω | (A + j * μ) / (3 * ((d : ℝ) + 1)) ≤ |R (j + 1) ω|} := by
        intro ω hω
        have hω' : (A + j * μ) / (3 * ((d : ℝ) + 1)) ≤ R (j + 1) ω := hω
        show _ ≤ |R (j + 1) ω|
        exact le_trans hω' (le_abs_self _)
      refine le_trans (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)) ?_
      have hRj := hR (j + 1) (by omega)
      refine slab_markov P (R (j + 1)) (2 * (r + 2)) ?_ CR hRj.2 _ (by positivity)
      have hfun : (fun ω => |R (j + 1) ω| ^ (2 * (r + 2))) =
          fun ω => R (j + 1) ω ^ (2 * (r + 2)) :=
        funext fun ω => (even_two_mul (r + 2)).pow_abs _
      rw [hfun]
      exact hRj.1
    have hCj : (P (C j)).toReal ≤
        CS * ((j + 1 : ℕ) : ℝ) ^ (r + 2) / ((A + j * μ) / 3) ^ (2 * (r + 2)) := by
      have hSj := hS (j + 1) (by omega)
      exact slab_markov P (fun ω => ∑ i ∈ Finset.Ico 1 (j + 1), (Δ i ω - μ)) (2 * (r + 2))
        hSj.1 _ hSj.2 _ (by positivity)
    have hU : (P (B j ∪ C j)).toReal ≤ (P (B j)).toReal + (P (C j)).toReal := by
      have := measureReal_union_le (μ := P) (B j) (C j)
      simpa only [measureReal_def] using this
    exact hU.trans (slab_term_le CR CS ((d : ℝ) + 1) A μ hCR0 hCS0 hDpos hA hμ r j _ _ hBj hCj)
  have hsumm := slab_summable_sq
  have hg_nonneg : ∀ j : ℕ, 0 ≤ K0 * (1 / ((j : ℝ) + 1) ^ 2) := fun j => by positivity
  have htsum : ∑' j, P (B j ∪ C j) ≤
      ENNReal.ofReal (K0 * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2) := by
    rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg hg_nonneg (hsumm.mul_left _)]
    refine ENNReal.tsum_le_tsum fun j => ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (B j ∪ C j))]
    exact ENNReal.ofReal_le_ofReal (hj j)
  have hT : 0 ≤ K0 * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2 :=
    mul_nonneg hK0pos (tsum_nonneg fun j => by positivity)
  apply ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg hT)
  calc P {ω | ∃ n, ⟪toR (X n ω), u⟫ ≤ -A}
      ≤ P (A0 ∪ ⋃ j, (B j ∪ C j)) := measure_mono_ae hcont
    _ ≤ P A0 + P (⋃ j, (B j ∪ C j)) := measure_union_le _ _
    _ ≤ P A0 + ∑' j, P (B j ∪ C j) := by gcongr; exact measure_iUnion_le _
    _ ≤ ENNReal.ofReal (P A0).toReal +
          ENNReal.ofReal (K0 * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2) := by
        rw [ENNReal.ofReal_toReal (measure_ne_top P _)]
        gcongr
    _ = ENNReal.ofReal ((P A0).toReal + K0 * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2) :=
        (ENNReal.ofReal_add ENNReal.toReal_nonneg hT).symm

/-! ### Main theorem -/

theorem thm_1_3_slab_exit_proof {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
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
    (hRosenthal : ∀ q : ℕ, 1 ≤ q → ∃ C : ℝ, ∀ k, 1 ≤ k →
      Integrable (fun ω => |∑ j ∈ Finset.Ico 1 k, (Δ j ω - μ)| ^ (2 * q)) P ∧
      ∫ ω, |∑ j ∈ Finset.Ico 1 k, (Δ j ω - μ)| ^ (2 * q) ∂P ≤ C * (k : ℝ) ^ q) :
    ∀ b : ℝ, 0 < b → ∀ J : ℝ, 0 < J →
      Tendsto (fun L : ℝ => L ^ J * (P {ω | ∃ n, ⟪toR (X n ω), u⟫ ≤ -(b * L) ∧
        ∀ m ≤ n, ⟪toR (X m ω), u⟫ < L}).toReal) atTop (𝓝 0) := by
  intro b hb J hJ
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hDpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = ⌈J⌉₊ + 1 := ⟨_, rfl⟩
  have hrJ : J < (r : ℝ) := by
    have := Nat.le_ceil J
    rw [hr]
    push_cast
    linarith
  obtain ⟨CR, hCR⟩ := hRmom (2 * (r + 2))
  obtain ⟨CS, hCS⟩ := hRosenthal (r + 2) (by omega)
  have hCR0 : 0 ≤ CR :=
    le_trans (integral_nonneg fun ω => by positivity) (hCR 1 le_rfl).2
  have hCS0 : 0 ≤ CS := by
    have h := (hCS 1 le_rfl).2
    have h0 : 0 ≤ ∫ ω, |∑ j ∈ Finset.Ico 1 1, (Δ j ω - μ)| ^ (2 * (r + 2)) ∂P :=
      integral_nonneg fun ω => by positivity
    simp only [Nat.cast_one, one_pow, mul_one] at h
    linarith
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ,
      K0 = CR * (3 * ((d : ℝ) + 1)) ^ (2 * (r + 2)) + CS * 3 ^ (2 * (r + 2)) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = K0 / (b ^ r * (min 1 μ) ^ (r + 4)) * Z := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = b / (3 * ((d : ℝ) + 1)) := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hc]; positivity
  -- the eventual upper bound
  have hbound : ∀ᶠ L in atTop, L ^ J * (P {ω | ∃ n, ⟪toR (X n ω), u⟫ ≤ -(b * L) ∧
      ∀ m ≤ n, ⟪toR (X m ω), u⟫ < L}).toReal ≤
      L ^ J * (P {ω | c * L ≤ R0 ω}).toReal + K * L ^ (-((r : ℝ) - J)) := by
    filter_upwards [eventually_ge_atTop (max 1 (1 / b))] with L hL
    have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
    have hLpos : 0 < L := by linarith
    have hbL : 1 ≤ b * L := by
      have h := (div_le_iff₀ hb).mp (le_trans (le_max_right _ _) hL)
      linarith
    have hmain := slab_prob_bound P X u hu1 τ Δ R R0 μ hμ hstruct r CR CS hCR0 hCS0
      (fun k hk => hCR k hk) (fun k hk => hCS k hk) (b * L) hbL
    have hsub : {ω | ∃ n, ⟪toR (X n ω), u⟫ ≤ -(b * L) ∧ ∀ m ≤ n, ⟪toR (X m ω), u⟫ < L} ⊆
        {ω | ∃ n, ⟪toR (X n ω), u⟫ ≤ -(b * L)} := fun ω ⟨n, hn, _⟩ => ⟨n, hn⟩
    have hle := (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)).trans hmain
    have hset : b * L / (3 * ((d : ℝ) + 1)) = c * L := by rw [hc]; ring
    rw [hset, ← hK0, ← hZ] at hle
    have hT : L ^ J * (K0 / ((b * L) ^ r * (min 1 μ) ^ (r + 4)) * Z) =
        K * L ^ (-((r : ℝ) - J)) := by
      rw [neg_sub, Real.rpow_sub hLpos, Real.rpow_natCast, mul_pow, hK]
      ring
    calc L ^ J * (P {ω | ∃ n, ⟪toR (X n ω), u⟫ ≤ -(b * L) ∧
          ∀ m ≤ n, ⟪toR (X m ω), u⟫ < L}).toReal
        ≤ L ^ J * ((P {ω | c * L ≤ R0 ω}).toReal +
            K0 / ((b * L) ^ r * (min 1 μ) ^ (r + 4)) * Z) :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hLpos.le J)
      _ = L ^ J * (P {ω | c * L ≤ R0 ω}).toReal + K * L ^ (-((r : ℝ) - J)) := by
          rw [mul_add, hT]
  -- the `R_0` term
  have hA0lim : Tendsto (fun L : ℝ => L ^ J * (P {ω | c * L ≤ R0 ω}).toReal) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => (c * L) ^ r * (P {ω | c * L ≤ R0 ω}).toReal) atTop (𝓝 0) :=
      (hR0 r).comp (tendsto_id.const_mul_atTop hcpos)
    have h2 : Tendsto (fun L : ℝ => L ^ r * (P {ω | c * L ≤ R0 ω}).toReal) atTop (𝓝 0) := by
      have h3 := h1.const_mul (c ^ r)⁻¹
      rw [mul_zero] at h3
      refine Tendsto.congr (fun L => ?_) h3
      have hcr : c ^ r ≠ 0 := pow_ne_zero _ hcpos.ne'
      rw [mul_pow]
      field_simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with L hL
      exact mul_nonneg (Real.rpow_nonneg hL J) ENNReal.toReal_nonneg
    · filter_upwards [eventually_ge_atTop 1] with L hL
      apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hL hrJ.le
  -- the polynomial term
  have hTlim : Tendsto (fun L : ℝ => K * L ^ (-((r : ℝ) - J))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by linarith : 0 < (r : ℝ) - J)).const_mul K
    rwa [mul_zero] at h
  have hsum := hA0lim.add hTlim
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ hbound
  filter_upwards [eventually_ge_atTop 0] with L hL
  exact mul_nonneg (Real.rpow_nonneg hL J) ENNReal.toReal_nonneg

end FrdBallisticity
