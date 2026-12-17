-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FrdBallisticity.Defs
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Theorem 1.3 (3): the covariance of the regeneration displacement is positive definite

Paper, Section 2.4, proof of Theorem 1.3 item 3. If `Var(θ · Y) = 0` for `Y = E - T v`, then
`θ · Y` is almost surely constant; each of the four listed word events has positive probability,
so it meets the full-measure set where `θ · Y` equals that constant. The resulting linear
equations force `θ · v = 0`, `θ_0 = 0` and `θ_j = 0` for `j ≠ 0`, so `θ = 0`.
-/

public section

namespace FrdBallisticity

open Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

/-- `toR` is additive. -/
lemma toR_add {d : ℕ} (x y : Site d) : toR (x + y) = toR x + toR y := by
  ext i
  simp [toR]

/-- `toR` commutes with natural-number scaling. -/
lemma toR_nsmul {d : ℕ} (k : ℕ) (x : Site d) : toR (k • x) = (k : ℝ) • toR x := by
  ext i
  simp [toR]

/-- The real vector of the lattice unit vector `e_j` is the Euclidean unit vector. -/
lemma toR_unitSite {d : ℕ} (j : Fin d) : toR (unitSite j) = EuclideanSpace.single j (1 : ℝ) := by
  ext i
  by_cases hij : i = j
  · subst hij
    simp [toR, unitSite]
  · simp [toR, unitSite, Pi.single_apply, hij]

/-- Pairing with `e_j` reads off coordinate `j`. -/
lemma inner_toR_unitSite {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ⟪θ, toR (unitSite j)⟫ = θ j := by
  rw [toR_unitSite, EuclideanSpace.inner_single_right]
  simp

/-- Pairing with `k • e_j` gives `k θ_j`. -/
lemma inner_toR_nsmul_unitSite {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (j : Fin d) :
    ⟪θ, toR (k • unitSite j)⟫ = (k : ℝ) * θ j := by
  rw [toR_nsmul, real_inner_smul_right, inner_toR_unitSite]

/-- Evaluation of `θ · (x - n v)`. -/
lemma inner_sub_smul {d : ℕ} (θ v : EuclideanSpace ℝ (Fin d)) (x : Site d) (n : ℕ) :
    ⟪θ, toR x - (n : ℝ) • v⟫ = ⟪θ, toR x⟫ - (n : ℝ) * ⟪θ, v⟫ := by
  rw [inner_sub_right, real_inner_smul_right]

/-- A set of nonzero measure meets every full-measure set. -/
lemma exists_of_measure_ne_zero_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p q : Ω → Prop} (hp : P {ω | p ω} ≠ 0) (hq : ∀ᵐ ω ∂P, q ω) : ∃ ω, p ω ∧ q ω :=
  ((frequently_ae_iff.mpr hp).and_eventually hq).exists

/-- On a word event `{E = x, T = n}` of nonzero probability, an a.s. constant `θ · Y = c`
gives the deterministic equation `θ · x - n (θ · v) = c`. -/
lemma word_equation {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Ω → Site d} {T : Ω → ℕ} {θ v : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hae : ∀ᵐ ω ∂P, ⟪θ, toR (E ω) - (T ω : ℝ) • v⟫ = c) (x : Site d) (n : ℕ)
    (hpos : P {ω | E ω = x ∧ T ω = n} ≠ 0) :
    ⟪θ, toR x⟫ - (n : ℝ) * ⟪θ, v⟫ = c := by
  obtain ⟨ω, ⟨hE, hT⟩, hω⟩ := exists_of_measure_ne_zero_of_ae hpos hae
  rw [hE, hT, inner_sub_smul] at hω
  exact hω

/-- The deterministic core: the four word equations force `θ = 0`. -/
lemma theta_eq_zero_of_word_equations {d : ℕ} [NeZero d] (θ v : EuclideanSpace ℝ (Fin d))
    (M : ℕ) (c : ℝ)
    (h0 : ⟪θ, toR ((M + 1) • unitSite 0)⟫ - ((M + 1 : ℕ) : ℝ) * ⟪θ, v⟫ = c)
    (h0' : ⟪θ, toR ((M + 2) • unitSite 0)⟫ - ((M + 2 : ℕ) : ℝ) * ⟪θ, v⟫ = c)
    (hback : ⟪θ, toR ((M + 2) • unitSite 0)⟫ - ((M + 4 : ℕ) : ℝ) * ⟪θ, v⟫ = c)
    (hj : ∀ j : Fin d, j ≠ 0 →
      ⟪θ, toR (unitSite j + (M + 1) • unitSite 0)⟫ - ((M + 2 : ℕ) : ℝ) * ⟪θ, v⟫ = c) :
    θ = 0 := by
  rw [inner_toR_nsmul_unitSite] at h0 h0' hback
  push_cast at h0 h0' hback
  have ht : ⟪θ, v⟫ = 0 := by linear_combination (h0' - hback) / 2
  have hθ0 : θ 0 = 0 := by linear_combination (h0' - h0) + (h0' - hback) / 2
  ext j
  by_cases hj0 : j = 0
  · subst hj0
    simpa using hθ0
  · have hjj := hj j hj0
    rw [toR_add, inner_add_right, inner_toR_unitSite, inner_toR_nsmul_unitSite] at hjj
    push_cast at hjj
    have : θ j = 0 := by linear_combination hjj - h0 + (h0' - hback) / 2
    simpa using this

theorem thm_1_3_covariance_pos_proof {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (M : ℕ) (E : Ω → Site d) (T : Ω → ℕ)
    (v : EuclideanSpace ℝ (Fin d)) (hL2 : MemLp (fun ω => toR (E ω) - (T ω : ℝ) • v) 2 P)
    (hγ0 : P {ω | E ω = (M + 1) • unitSite 0 ∧ T ω = M + 1} ≠ 0)
    (hγ0' : P {ω | E ω = (M + 2) • unitSite 0 ∧ T ω = M + 2} ≠ 0)
    (hγback : P {ω | E ω = (M + 2) • unitSite 0 ∧ T ω = M + 4} ≠ 0)
    (hγj : ∀ j : Fin d, j ≠ 0 →
      P {ω | E ω = unitSite j + (M + 1) • unitSite 0 ∧ T ω = M + 2} ≠ 0) :
    ∀ θ : EuclideanSpace ℝ (Fin d), θ ≠ 0 →
      0 < variance (fun ω => ⟪θ, toR (E ω) - (T ω : ℝ) • v⟫) P := by
  intro θ hθ
  refine lt_of_le_of_ne (variance_nonneg _ _) ?_
  intro hvar
  apply hθ
  have hae := ae_eq_integral_of_variance_eq_zero (hL2.const_inner θ) hvar.symm
  set c := P[fun ω => ⟪θ, toR (E ω) - (T ω : ℝ) • v⟫] with hc
  exact theta_eq_zero_of_word_equations θ v M c
    (word_equation hae _ _ hγ0) (word_equation hae _ _ hγ0')
    (word_equation hae _ _ hγback) (fun j hj0 => word_equation hae _ _ (hγj j hj0))

end FrdBallisticity
