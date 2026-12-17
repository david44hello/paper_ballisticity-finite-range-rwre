-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.IdentDistrib
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A direct bound for even moments of sums of independent centered increments.
Subtract the term linear in the new increment before estimating the remainder. -/
open MeasureTheory ProbabilityTheory
public section
namespace FrdBallisticity
section

private lemma power_difference (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ,
      |(x+y)^(p+2) - x^(p+2) - (p+2 : ℝ)*x^(p+1)*y| ≤
        C * max |x| |y| ^ p * |y|^2 := by
  induction p with
  | zero =>
    refine ⟨1, zero_le_one, fun x y => ?_⟩
    norm_num
    rw [show (x+y)^2 - x^2 - 2*x*y = y^2 by ring, abs_of_nonneg (sq_nonneg y)]
  | succ p ih =>
    obtain ⟨C, hC, hd⟩ := ih
    refine ⟨2*C + p + 2, by positivity, fun x y => ?_⟩
    let b := max |x| |y|
    have hb : 0 ≤ b := (abs_nonneg x).trans (le_max_left _ _)
    have hxy : |x+y| ≤ 2*b := (abs_add_le _ _).trans (by
      rw [two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _))
    have hx : |x|^(p+1) ≤ b^(p+1) := pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _
    let r := (x+y)^(p+2) - x^(p+2) - (p+2 : ℝ)*x^(p+1)*y
    rw [show (x+y)^(p.succ+2) - x^(p.succ+2) - (p.succ+2 : ℝ)*x^(p.succ+1)*y =
      (x+y)*r + (p+2 : ℝ)*x^(p+1)*y^2 by
        unfold r
        rw [Nat.succ_eq_add_one]
        push_cast
        ring]
    apply (abs_add_le _ _).trans
    simp only [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ p + 2)]
    calc
      _ ≤ 2*b * (C * b^p * |y|^2) + (p+2 : ℝ) * b^(p+1) * |y|^2 := by
        exact add_le_add (mul_le_mul hxy (hd x y) (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity)) (by positivity))
      _ = (2*C + (p : ℝ) + 2) * b^p.succ * |y|^2 := by rw [Nat.succ_eq_add_one]; ring

private lemma even_difference (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ,
      |x+y|^(2*(q+1)) ≤ |x|^(2*(q+1)) +
        (2*q+2 : ℝ) * (x^(2*q+1)*y) + C * (|x|^(2*q)*|y|^2 + |y|^(2*(q+1))) := by
  obtain ⟨C, hC, hd⟩ := power_difference (2*q)
  refine ⟨C, hC, fun x y => ?_⟩
  have hmax : max |x| |y| ^ (2*q) ≤ |x|^(2*q) + |y|^(2*q) := by
    rcases le_total |x| |y| with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
  have e := (le_abs_self _).trans (hd x y)
  push_cast at e
  have e' := e.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax hC)
    (sq_nonneg _))
  rw [(even_two_mul (q+1)).pow_abs (x+y), (even_two_mul (q+1)).pow_abs x,
    show 2*(q+1) = 2*q+2 by ring, pow_add |y| (2*q) 2]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma int_pow {X : Ω → ℝ} {p : ℕ} (h : MemLp X p P) :
    Integrable (fun ω => X ω ^ p) P := by
  have hm : AEMeasurable X P := h.aemeasurable
  apply h.integrable_norm_pow'.mono' (show AEStronglyMeasurable (fun ω => X ω ^ p) P by fun_prop)
  exact ae_of_all P fun ω => (norm_pow _ _).le

private lemma abs_moment {X : Ω → ℝ} {p : ℕ} (h : MemLp X p P) :
    Integrable (fun ω => |X ω| ^ p) P := by
  simpa only [Real.norm_eq_abs] using h.integrable_norm_pow'

private lemma moment_step {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hY : (∫ ω, Y ω ∂P) = 0)
    (hx : ∀ p : ℕ, MemLp X p P) (hy : ∀ p : ℕ, MemLp Y p P)
    (q : ℕ) (C : ℝ)
    (hd : ∀ x y : ℝ, |x+y|^(2*(q+1)) ≤ |x|^(2*(q+1)) +
        (2*q+2 : ℝ) * (x^(2*q+1)*y) + C * (|x|^(2*q)*|y|^2 + |y|^(2*(q+1)))) :
    (∫ ω, |X ω + Y ω|^(2*(q+1)) ∂P) ≤
      (∫ ω, |X ω|^(2*(q+1)) ∂P) +
      C * ((∫ ω, |X ω|^(2*q) ∂P) * (∫ ω, |Y ω|^2 ∂P) +
        ∫ ω, |Y ω|^(2*(q+1)) ∂P) := by
  have hp : IndepFun (fun ω => X ω^(2*q+1)) Y P :=
    hXY.comp (φ := fun x : ℝ => x^(2*q+1)) (ψ := id) (by fun_prop) measurable_id
  have hq : IndepFun (fun ω => |X ω|^(2*q)) (fun ω => |Y ω|^2) P :=
    hXY.comp (φ := fun x : ℝ => |x|^(2*q)) (ψ := fun y => |y|^2) (by fun_prop) (by fun_prop)
  have hix := int_pow (hx (2*q+1))
  have hiy : Integrable Y P := (hy 1).integrable (by simp)
  have hip := hp.integrable_mul hix hiy
  have hip' := hp.integral_mul_eq_mul_integral hix.aestronglyMeasurable hiy.aestronglyMeasurable
  have hix' := abs_moment (hx (2*q))
  have hiy' : Integrable (fun ω => |Y ω|^2) P := abs_moment (hy 2)
  have hiq := hq.integrable_mul hix' hiy'
  have hiq' := hq.integral_mul_eq_mul_integral hix'.aestronglyMeasurable hiy'.aestronglyMeasurable
  have h1 := abs_moment (hx (2*(q+1)))
  have h2 := hip.const_mul (2*q+2 : ℝ)
  have h3 := abs_moment (hy (2*(q+1)))
  have h4 := (hiq.add h3).const_mul C
  apply le_trans (integral_mono_of_nonneg (ae_of_all P fun _ => by
    change 0 ≤ |_ + _| ^ _
    positivity) ((h1.add h2).add h4) (ae_of_all P fun ω => hd (X ω) (Y ω)))
  rw [integral_add' (h1.add h2) h4, integral_add' h1 h2, integral_const_mul,
    integral_const_mul, integral_add' hiq h3, hip', hiq', hY, mul_zero, mul_zero, add_zero]

private lemma moment_growth (X : ℕ → Ω → ℝ)
    (hind : iIndepFun X P) (hlaw : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hme : ∀ i, (∫ ω, X i ω ∂P) = 0)
    (hm : ∀ i (p : ℕ), MemLp (X i) p P) (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (∫ ω, |∑ i ∈ Finset.range n, X i ω| ^ (2*q) ∂P) ≤ C * (n : ℝ)^q := by
  let S (n : ℕ) (ω : Ω) := ∑ i ∈ Finset.range n, X i ω
  let M (p : ℕ) := ∫ ω, |X 0 ω|^p ∂P
  have hm0 (p : ℕ) : 0 ≤ M p := integral_nonneg (fun ω => by positivity)
  have hm1 (i p : ℕ) : (∫ ω, |X i ω|^p ∂P) = M p :=
    ((hlaw i).comp (u := fun x => |x|^p) (by fun_prop)).integral_eq
  have hs (n p : ℕ) : MemLp (S n) p P :=
    memLp_finsetSum _ (fun i _ => hm i p)
  have hstep (n : ℕ) : IndepFun (S n) (X n) P := by
    have h := hind.indepFun_finsetSum_of_notMem₀
      (fun i => (hlaw i).aemeasurable_fst) (show n ∉ Finset.range n from Finset.notMem_range_self)
    have he : (∑ i ∈ Finset.range n, X i) = S n := by
      funext ω
      exact Finset.sum_apply _ _ _
    rwa [he] at h
  induction q with
  | zero => exact ⟨1, zero_le_one, fun n => by simp⟩
  | succ q ih =>
    obtain ⟨C, hC, hprev⟩ := ih
    obtain ⟨B, hB, hd⟩ := even_difference q
    let p := 2*(q+1)
    let W (n : ℕ) := ∫ ω, |S n ω|^p ∂P
    let K := B * (C * M 2 + M p)
    have hm2 := hm0 2
    have hmp := hm0 p
    have hk : 0 ≤ K := by unfold K; positivity
    refine ⟨K, hk, fun n => ?_⟩
    have hinc (i : ℕ) (hi : i ∈ Finset.range n) : W (i+1) - W i ≤ K * (n : ℝ)^q := by
      have hz := moment_step (hstep i) (hme i) (hs i) (hm i) q B hd
      rw [hm1 i 2, hm1 i (2*(q+1))] at hz
      have hplus : S (i+1) = fun ω => S i ω + X i ω := by
        funext ω
        exact Finset.sum_range_succ _ _
      have hw : W (i+1) = ∫ ω, |S i ω + X i ω|^p ∂P := by unfold W; rw [hplus]
      rw [hw]
      have hi' := Finset.mem_range.mp hi
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.zero_lt_of_lt hi'
      have hprior : (∫ ω, |S i ω|^(2*q) ∂P) ≤ C * (n : ℝ)^q :=
        (hprev i).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hi'.le) _) hC)
      refine (sub_le_iff_le_add'.mpr hz).trans ?_
      unfold K
      rw [mul_assoc B, add_mul, mul_right_comm C]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hprior hm2)
          (le_mul_of_one_le_right hmp (one_le_pow₀ hn))) hB
    have ht := Finset.sum_le_sum hinc
    have hz : W 0 = 0 := by simp [W, S, p]
    rw [Finset.sum_range_sub W, hz, sub_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at ht
    exact ht.trans_eq (by rw [pow_succ]; ring)

end
/-- The even-moment estimate used in the slab-exit argument of Theorem 1.3.
The increment with index zero is unused. -/
theorem centered_block_moments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Δ : ℕ → Ω → ℝ) (μ : ℝ)
    (hind : iIndepFun (fun i => Δ (i+1)) P)
    (hlaw : ∀ i, 1 ≤ i → IdentDistrib (Δ i) (Δ 1) P P)
    (hmean : (∫ ω, Δ 1 ω ∂P) = μ)
    (hmom : ∀ p : ℕ, MemLp (Δ 1) p P) :
    ∀ q : ℕ, 1 ≤ q → ∃ C : ℝ, ∀ k, 1 ≤ k →
      Integrable (fun ω => |∑ j ∈ Finset.Ico 1 k, (Δ j ω - μ)| ^ (2 * q)) P ∧
      ∫ ω, |∑ j ∈ Finset.Ico 1 k, (Δ j ω - μ)| ^ (2 * q) ∂P ≤ C * (k : ℝ) ^ q := by
  let X (i : ℕ) (ω : Ω) := Δ (i+1) ω - μ
  have hi : iIndepFun X P := hind.comp (fun _ (x : ℝ) => x - μ) (by intro; fun_prop)
  have hid (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    (hlaw (i+1) (Nat.succ_pos i)).comp (u := fun x => x - μ) (by fun_prop)
  have hint : Integrable (Δ 1) P := (hmom 1).integrable (by simp)
  have he (i : ℕ) : (∫ ω, X i ω ∂P) = 0 := by
    rw [(hid i).integral_eq]
    change (∫ ω, Δ 1 ω - μ ∂P) = 0
    rw [integral_sub hint (integrable_const _), hmean]
    simp
  have hm (i p : ℕ) : MemLp (X i) p P :=
    (hid i).memLp_iff.mpr ((hmom p).sub (memLp_const μ))
  intro q _
  obtain ⟨C, hC, hb⟩ := moment_growth X hi hid he hm q
  refine ⟨C, fun k _ => ?_⟩
  have hs (ω : Ω) : ∑ j ∈ Finset.Ico 1 k, (Δ j ω - μ) = ∑ i ∈ Finset.range (k-1), X i ω := by
    rw [Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [add_comm 1]
  simp_rw [hs]
  exact ⟨abs_moment (memLp_finsetSum _ (fun i _ => hm i (2*q))),
    (hb _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr (Nat.sub_le k 1)) q) hC)⟩

end FrdBallisticity
