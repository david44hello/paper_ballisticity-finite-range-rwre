-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FrdBallisticity.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
# Equation (3.6): the mean width of a renewal sequence (Lemma 3.2)

Write `f(t) = ∑ a_k t^k`. The renewal identity `∑ c_h t^h = (1 - f(t))⁻¹` with `c_h ≥ β` for
`h ≥ M` gives, for `t ∈ (0,1)`, `0 < 1 - f(t)` and `(1 - f(t)) β t^M ≤ 1 - t`. Letting `t ↑ 1`
forces `∑ a_k = 1`; dividing by `1 - t` and letting `t ↑ 1` termwise bounds every partial sum of
`k a_k` by `β⁻¹`. The lower bound `M ≤ ∑ k a_k` uses `a_k = 0` for `k < M`.
-/

public section
namespace FrdBallisticity
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace

/-- Termwise domination by `a` gives summability of `a k * t ^ k` for `t ∈ [0, 1]`. -/
private lemma mw_summable_pow_mul {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hsum : Summable a)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Summable (fun k => a k * t ^ k) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (ha k) (pow_nonneg ht0 k))
    (fun k => mul_le_of_le_one_right (ha k) (pow_le_one₀ ht0 ht1)) hsum

/-- The renewal lower bound `β t^M / (1 - t) ≤ ∑ c_h t^h` for `t ∈ (0, 1)`. -/
private lemma mw_renewal_lower {M : ℕ} {c : ℕ → ℝ} {β t S : ℝ} (hc : ∀ h, 0 ≤ c h)
    (hcM : ∀ h, M ≤ h → β ≤ c h) (ht0 : 0 < t) (ht1 : t < 1)
    (hS : HasSum (fun h => c h * t ^ h) S) : β * t ^ M * (1 - t)⁻¹ ≤ S := by
  have hshift : HasSum (fun h => c (h + M) * t ^ (h + M))
      (S - ∑ i ∈ Finset.range M, c i * t ^ i) := (hasSum_nat_add_iff' M).mpr hS
  have hgeom : HasSum (fun h : ℕ => β * t ^ M * t ^ h) (β * t ^ M * (1 - t)⁻¹) :=
    (hasSum_geometric_of_lt_one ht0.le ht1).mul_left (β * t ^ M)
  have hterm : ∀ h : ℕ, β * t ^ M * t ^ h ≤ c (h + M) * t ^ (h + M) := by
    intro h
    rw [mul_assoc, ← pow_add, add_comm M h]
    exact mul_le_mul_of_nonneg_right (hcM _ (Nat.le_add_left M h)) (pow_nonneg ht0.le _)
  have hle := hasSum_le hterm hgeom hshift
  have hfin : 0 ≤ ∑ i ∈ Finset.range M, c i * t ^ i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hc i) (pow_nonneg ht0.le i))
  linarith

/-- Key inequality (*): for `t ∈ (0, 1)`, `(1 - f(t)) β t^M ≤ 1 - t` and `0 < 1 - f(t)`. -/
private lemma mw_key_bound {M : ℕ} {a c : ℕ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hc : ∀ h, 0 ≤ c h) (hcM : ∀ h, M ≤ h → β ≤ c h)
    (hrenew : ∀ t : ℝ, 0 < t → t < 1 →
      HasSum (fun h => c h * t ^ h) (1 - ∑' k, a k * t ^ k)⁻¹)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (1 - ∑' k, a k * t ^ k) * (β * t ^ M) ≤ 1 - t := by
  have hlow := mw_renewal_lower hc hcM ht0 ht1 (hrenew t ht0 ht1)
  generalize 1 - ∑' k, a k * t ^ k = y at hlow ⊢
  have h1t : 0 < 1 - t := by linarith
  have hx : 0 < β * t ^ M * (1 - t)⁻¹ := by positivity
  have hypos : 0 < y := by
    by_contra hneg
    have := inv_nonpos.mpr (not_lt.mp hneg)
    linarith
  rw [← div_eq_mul_inv, div_le_iff₀ h1t] at hlow
  calc y * (β * t ^ M) ≤ y * (y⁻¹ * (1 - t)) := mul_le_mul_of_nonneg_left hlow hypos.le
    _ = 1 - t := by rw [← mul_assoc, mul_inv_cancel₀ hypos.ne', one_mul]

/-- Pass an inequality between continuous functions on `(0, 1)` to the endpoint `t = 1`. -/
private lemma mw_le_at_one {P Q : ℝ → ℝ} (hP : Continuous P) (hQ : Continuous Q)
    (h : ∀ t, 0 < t → t < 1 → P t ≤ Q t) : P 1 ≤ Q 1 := by
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), P t ≤ Q t := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact h t ht.1 ht.2
  exact le_of_tendsto_of_tendsto (hP.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hQ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev

/-- Part (i): the renewal identity forces `∑ a_k = 1`. -/
private lemma mw_total_mass {M : ℕ} {a c : ℕ → ℝ} {β : ℝ} (hβ : 0 < β) (ha : ∀ k, 0 ≤ a k)
    (hsum : Summable a) (hle : ∑' k, a k ≤ 1)
    (hc : ∀ h, 0 ≤ c h) (hcM : ∀ h, M ≤ h → β ≤ c h)
    (hrenew : ∀ t : ℝ, 0 < t → t < 1 →
      HasSum (fun h => c h * t ^ h) (1 - ∑' k, a k * t ^ k)⁻¹) :
    ∑' k, a k = 1 := by
  have hopen : ∀ t : ℝ, 0 < t → t < 1 →
      (1 - ∑' k, a k) * (β * t ^ M) ≤ 1 - t := by
    intro t ht0 ht1
    have hf : ∑' k, a k * t ^ k ≤ ∑' k, a k :=
      (mw_summable_pow_mul ha hsum ht0.le ht1.le).tsum_le_tsum
        (fun k => mul_le_of_le_one_right (ha k) (pow_le_one₀ ht0.le ht1.le)) hsum
    have hk := mw_key_bound (a := a) hβ hc hcM hrenew ht0 ht1
    have hX : 0 ≤ β * t ^ M := by positivity
    nlinarith
  have hlim : (1 - ∑' k, a k) * (β * 1 ^ M) ≤ 1 - 1 :=
    mw_le_at_one (P := fun t => (1 - ∑' k, a k) * (β * t ^ M)) (Q := fun t => 1 - t)
      (by fun_prop) (by fun_prop) hopen
  rw [one_pow, mul_one, sub_self] at hlim
  have hnp : 1 - ∑' k, a k ≤ 0 := by
    by_contra hpos
    have := mul_pos (not_le.mp hpos) hβ
    linarith
  linarith

/-- `a k (1 - t^k) = (1 - t) (a k ∑_{j<k} t^j)`. -/
private lemma mw_term_geom (x t : ℝ) (k : ℕ) :
    x - x * t ^ k = (1 - t) * (x * ∑ j ∈ Finset.range k, t ^ j) := by
  have := geom_sum_mul t k
  linear_combination x * this

/-- Part (ii), finite level: `β ∑_{k<K} k a_k ≤ 1` once `∑ a_k = 1`. -/
private lemma mw_partial_bound {M : ℕ} {a c : ℕ → ℝ} {β : ℝ} (hβ : 0 < β)
    (ha : ∀ k, 0 ≤ a k) (hsum : Summable a) (hA : ∑' k, a k = 1)
    (hc : ∀ h, 0 ≤ c h) (hcM : ∀ h, M ≤ h → β ≤ c h)
    (hrenew : ∀ t : ℝ, 0 < t → t < 1 →
      HasSum (fun h => c h * t ^ h) (1 - ∑' k, a k * t ^ k)⁻¹) (K : ℕ) :
    ∑ k ∈ Finset.range K, (k : ℝ) * a k ≤ β⁻¹ := by
  have hopen : ∀ t : ℝ, 0 < t → t < 1 →
      (∑ k ∈ Finset.range K, a k * ∑ j ∈ Finset.range k, t ^ j) * (β * t ^ M) ≤ 1 := by
    intro t ht0 ht1
    have hst := mw_summable_pow_mul ha hsum ht0.le ht1.le
    have hdiff : 1 - ∑' k, a k * t ^ k = ∑' k, (a k - a k * t ^ k) := by
      rw [hsum.tsum_sub hst, hA]
    have hnn : ∀ k, 0 ≤ a k - a k * t ^ k := fun k =>
      sub_nonneg.mpr (mul_le_of_le_one_right (ha k) (pow_le_one₀ ht0.le ht1.le))
    have hfin : ∑ k ∈ Finset.range K, (a k - a k * t ^ k) ≤ 1 - ∑' k, a k * t ^ k := by
      rw [hdiff]
      exact (hsum.sub hst).sum_le_tsum _ (fun k _ => hnn k)
    simp_rw [mw_term_geom, ← Finset.mul_sum] at hfin
    have hk := mw_key_bound (a := a) hβ hc hcM hrenew ht0 ht1
    have hX : 0 ≤ β * t ^ M := by positivity
    have h1t : 0 < 1 - t := by linarith
    have hmul := mul_le_mul_of_nonneg_right hfin hX
    have hcomb : (1 - t) * ((∑ k ∈ Finset.range K, a k * ∑ j ∈ Finset.range k, t ^ j) *
        (β * t ^ M)) ≤ (1 - t) * 1 := by
      rw [mul_one, ← mul_assoc]
      linarith
    exact le_of_mul_le_mul_left hcomb h1t
  have hlim : (∑ k ∈ Finset.range K, a k * ∑ j ∈ Finset.range k, (1 : ℝ) ^ j) *
      (β * 1 ^ M) ≤ 1 :=
    mw_le_at_one (P := fun t => (∑ k ∈ Finset.range K, a k * ∑ j ∈ Finset.range k, t ^ j) *
      (β * t ^ M)) (Q := fun _ => 1) (by fun_prop) (by fun_prop) hopen
  have hval : ∑ k ∈ Finset.range K, a k * ∑ j ∈ Finset.range k, (1 : ℝ) ^ j =
      ∑ k ∈ Finset.range K, (k : ℝ) * a k := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp [mul_comm]
  rw [hval, one_pow, mul_one] at hlim
  calc ∑ k ∈ Finset.range K, (k : ℝ) * a k
      = β⁻¹ * ((∑ k ∈ Finset.range K, (k : ℝ) * a k) * β) := by
        rw [mul_comm _ β, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul]
    _ ≤ β⁻¹ * 1 := mul_le_mul_of_nonneg_left hlim (inv_nonneg.mpr hβ.le)
    _ = β⁻¹ := mul_one _

/-- Part (iii): `M ∑ a_k ≤ ∑ k a_k` since `a_k = 0` for `k < M`. -/
private lemma mw_lower {M : ℕ} {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (haM : ∀ k, k < M → a k = 0) (hsum : Summable a) (hA : ∑' k, a k = 1)
    (hsk : Summable (fun k : ℕ => (k : ℝ) * a k)) :
    (M : ℝ) ≤ ∑' k : ℕ, (k : ℝ) * a k := by
  have hterm : ∀ k : ℕ, (M : ℝ) * a k ≤ (k : ℝ) * a k := by
    intro k
    rcases lt_or_ge k M with hk | hk
    · simp [haM k hk]
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (ha k)
  have := (hsum.mul_left (M : ℝ)).tsum_le_tsum hterm hsk
  rwa [hsum.tsum_mul_left, hA, mul_one] at this

theorem eq_3_6_mean_width_proof (M : ℕ) (a c : ℕ → ℝ) (β : ℝ) (hβ : 0 < β) (ha : ∀ k, 0 ≤ a k)
    (haM : ∀ k, k < M → a k = 0) (hsum : Summable a) (hle : ∑' k, a k ≤ 1)
    (hc : ∀ h, 0 ≤ c h) (hcM : ∀ h, M ≤ h → β ≤ c h)
    (hrenew : ∀ t : ℝ, 0 < t → t < 1 →
      HasSum (fun h => c h * t ^ h) (1 - ∑' k, a k * t ^ k)⁻¹) :
    ∑' k, a k = 1 ∧ Summable (fun k : ℕ => (k : ℝ) * a k) ∧
      (M : ℝ) ≤ ∑' k : ℕ, (k : ℝ) * a k ∧ ∑' k : ℕ, (k : ℝ) * a k ≤ β⁻¹ := by
  have hA := mw_total_mass hβ ha hsum hle hc hcM hrenew
  have hpart := mw_partial_bound hβ ha hsum hA hc hcM hrenew
  have hnn : ∀ k : ℕ, 0 ≤ (k : ℝ) * a k := fun k => mul_nonneg (Nat.cast_nonneg k) (ha k)
  have hsk : Summable (fun k : ℕ => (k : ℝ) * a k) := summable_of_sum_range_le hnn hpart
  exact ⟨hA, hsk, mw_lower ha haM hsum hA hsk, Real.tsum_le_of_sum_range_le hnn hpart⟩

end FrdBallisticity
