-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FrdBallisticity.Defs
public import FrdBallisticity.Proofs.TwoTail
public import FrdBallisticity.Proofs.FreshField
public import FrdBallisticity.Proofs.MeanWidth
public import FrdBallisticity.Proofs.InverseMoment
public import FrdBallisticity.Proofs.Ray
public import FrdBallisticity.Proofs.SlabExitIid
public import FrdBallisticity.Proofs.SlabExit
public import FrdBallisticity.Proofs.MomentsFromTails
public import FrdBallisticity.Proofs.TailCut
public import FrdBallisticity.Proofs.EventTest
public import FrdBallisticity.Proofs.Budget
public import FrdBallisticity.Proofs.Overshoot
public import FrdBallisticity.Proofs.Theorem12
public import FrdBallisticity.Proofs.Stationary
public import FrdBallisticity.Proofs.Interpolation
public import FrdBallisticity.Proofs.Extension
public import FrdBallisticity.Proofs.Covariance
public import FrdBallisticity.Proofs.Remark14
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Paper statements for "The Ballisticity Conjecture Holds for Finite-Range-Dependent Random Walks
in Random Environments"

One declaration per formalized claim, named by the theorem, proposition, remark or equation of
the paper and citing its place in the paper.

The three main theorems (Theorems 1.1, 1.2 and 1.3) rest on the super-polynomial crossing estimate
(2.6), whose proof (Sections 3 to 8) uses multiscale estimates for random walks in random
environments and Gaussian scaling limits of paths; they are not formalized here. The declarations
below are deduction steps and self-contained probabilistic arguments of the paper, each stated in
the generality its argument allows. Where a step uses an input proved elsewhere in the paper or in
a cited work, that input is an explicit hypothesis of the statement, named in its docstring; Lean
proves that the hypotheses imply the conclusion and does not prove the hypotheses.
-/

@[expose] public section

namespace FrdBallisticity

open Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

/-- **Remark 1.4 (parameters).** For `d ≥ 2`, an ellipticity constant `κ ∈ (0, (2d)⁻¹]` and a mixing
rate `g > 2 ln(4/κ)`, the choice `κ_GVV := κ / 4` lies in `(0, 1/(4d))`, satisfies
`2 κ_GVV ≤ κ`, and meets the requirements `g > 0` and `g > 2 ln(1/κ_GVV)` of [GVV22, Theorem 1.1]
as quoted in Remark 1.4. -/
theorem remark_1_4_parameters (d : ℕ) (hd : 2 ≤ d) (κ g : ℝ) (hκ : 0 < κ)
    (hκd : κ ≤ 1 / (2 * (d : ℝ))) (hg : 2 * Real.log (4 / κ) < g) :
    (0 < κ / 4 ∧ κ / 4 < 1 / (4 * (d : ℝ))) ∧ 2 * (κ / 4) ≤ κ ∧ 0 < g ∧
      2 * Real.log (1 / (κ / 4)) < g :=
  remark_1_4_parameters_proof d hd κ g hκ hκd hg

/-- **Proof of Theorem 1.2 assuming Theorem 1.1** (Section 2.4). Let `P` be any probability measure
on paths in `ℤ^d` (for the paper, the annealed law `P_0` of the walk). Assume the two inputs used
in the paper's proof of Theorem 1.2:
* `zero_one`: the directional zero-one law `P(A_u) ∈ {0, 1}` for every direction `u ∈ S^{d-1}`
  ([Ope26b, Theorem 1.1], for finite-range-dependent uniformly elliptic environments in `d ≥ 3`);
* `ballistic`: the conclusion of Theorem 1.1 in every direction: if `P(A_u) = 1` then there is a
  deterministic `v` with `v · u > 0` and `X_n / n → v` almost surely.

Then, if `P(A_ℓ) > 0` for a direction `ℓ`, one has `P(A_ℓ) = 1` and a deterministic nonzero `v`
with `v · ℓ > 0` and `X_n / n → v` almost surely, and the escape-direction sets satisfy (1.6):
`{u : P(A_u) = 1} = {u : P(A_u) > 0} = {u : v · u > 0}`; in particular `P(A_u) = 0` whenever
`v · u ≤ 0`. -/
theorem thm_1_2_from_thm_1_1 {d : ℕ} (P : Measure (Path d)) [IsProbabilityMeasure P]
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
        ∀ u ∈ UnitSphere d, ⟪v, u⟫ ≤ 0 → P (transienceEvent u) = 0 :=
  thm_1_2_from_thm_1_1_proof P zero_one ballistic ℓ hℓ hpos

/-- **Super-polynomial tail of `L_s` under `P_0^+`, the conditioned-tail consequence of (2.8) and
(2.9)** (Section 2.4, proof of Proposition 2.5, "Tails of `L_s` and `R_s`"). On a probability
space, let `K` be the index of the first successful cut-detection trial, with geometric tail
`P(K > k) ≤ (1 - q)^k` (`K ~ Geom(ξ p)`, `q = ξ p ∈ (0, 1]`), let the overshoots `Õ_j`
(`j ≥ 1`) have the same tail probabilities, decaying super-polynomially, and let the height `L_s`
of the first cut obey the domination (2.8), `L_s ≤ M + ∑_{j=1}^{K-1} (M + 1 + Õ_j)`, almost
surely on the no-drop event `D` of positive probability. Then under the conditioned law
`P_0^+ = P(· | D)`, `N^J P_0^+(L_s > N) → 0` for every `J > 0`. (No independence between `K` and
the `Õ_j` is needed for this step.) -/
theorem eq_2_9_overshoot_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (M : ℕ) (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1)
    (K : Ω → ℕ) (O : ℕ → Ω → ℕ) (L : Ω → ℕ) (D : Set Ω) (hD : MeasurableSet D)
    (hDpos : P D ≠ 0)
    (h_2_8 : ∀ᵐ ω ∂P, ω ∈ D → L ω ≤ M + ∑ j ∈ Finset.Ico 1 (K ω), (M + 1 + O j ω))
    (hK : ∀ k : ℕ, P {ω | k < K ω} ≤ ENNReal.ofReal ((1 - q) ^ k))
    (hOlaw : ∀ j : ℕ, 1 ≤ j → ∀ t : ℕ, P {ω | t < O j ω} = P {ω | t < O 1 ω})
    (hOtail : ∀ J : ℕ,
      Tendsto (fun t : ℕ => (t : ℝ) ^ J * (P {ω | t < O 1 ω}).toReal) atTop (𝓝 0)) :
    ∀ J : ℝ, 0 < J →
      Tendsto (fun N : ℕ => (N : ℝ) ^ J * ((P[|D]) {ω | N < L ω}).toReal) atTop (𝓝 0) :=
  eq_2_9_overshoot_tail_proof P M q hq hq1 K O L D hD hDpos h_2_8 hK hOlaw hOtail

/-- **Proposition 2.5(3), the regenerative strong law of large numbers** (Section 2.4, proof of
Proposition 2.5, "Duration tail and ballisticity": "By Lemma 2.1(3) and the strong law of large
numbers, `X_n / n → v := E_0^+[X_{τ_s}] / E_0^+[τ_s]` almost surely, with
`v_1 = E_0^+[L_s] / E_0^+[τ_s] > 0`"). Let `X_n` be a path in `ℝ^d` with steps of length at most
`1`, let `T_0 < T_1 < ⋯` be cut times (`T_0` the first cut, a finite delay), and let the block
displacements `U_k = X_{T_{k+1}} - X_{T_k}` and durations `D_k = T_{k+1} - T_k` each be pairwise
independent and identically distributed (Lemma 2.1(3)), with `U_0` and `D_0` integrable and the
`j`-th coordinate of `U_0` (the height `L_s` of a regeneration word) at least `1`. Then
`X_n / n → v = E[D_0]⁻¹ E[U_0]` almost surely, and `v_j = E[(U_0)_j] / E[D_0] > 0`. -/
theorem prop_2_5_speed {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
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
      v j = (∫ ω, U 0 ω j ∂P) / (∫ ω, D 0 ω ∂P) ∧ 0 < v j :=
  prop_2_5_speed_proof P j X T U D hintU hindU hlawU hintD hindD hlawD hcuts

/-- **Proposition 2.5(3), the full ballisticity conclusion** (Section 2.4, end of the proof of
Proposition 2.5: "Hence `E_0^+[τ_s] < ∞`. By Lemma 2.1(3) and the strong law of large numbers,
`X_n / n → v` … with `v_1 > 0`. Since `v` is a positive multiple of the ray `r` from Corollary 2.3, one
gets `v · ℓ > 0`"). The setting of `prop_2_5_speed`, with the integrability hypotheses replaced by the
super-polynomial tail (1.7) of the duration `D_0 = τ_s`, and with the limiting ray of Corollary 2.3,
`X_n / ‖X_n‖ → r` almost surely with `r · ℓ > 0`, as hypotheses. Then `X_n / n → v = E[D_0]⁻¹ E[U_0]`
almost surely, `v_j > 0`, `v = ‖v‖ r`, and `v · ℓ > 0`. -/
theorem prop_2_5_speed_from_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (j : Fin d) (r ℓ : EuclideanSpace ℝ (Fin d))
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (T : ℕ → Ω → ℕ)
    (U : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (D : ℕ → Ω → ℝ)
    (hindU : Pairwise (fun i k => IndepFun (U i) (U k) P))
    (hlawU : ∀ i, IdentDistrib (U i) (U 0) P P)
    (hindD : Pairwise (fun i k => IndepFun (D i) (D k) P))
    (hlawD : ∀ i, IdentDistrib (D i) (D 0) P P)
    (htail : ∀ J : ℝ, 0 < J →
      Tendsto (fun t : ℝ => t ^ J * (P {ω | t < D 0 ω}).toReal) atTop (𝓝 0))
    (hdir : 0 < ⟪r, ℓ⟫)
    (hray : ∀ᵐ ω ∂P, Tendsto (fun n => ‖X n ω‖⁻¹ • X n ω) atTop (𝓝 r))
    (hcuts : ∀ᵐ ω ∂P, StrictMono (fun k => T k ω) ∧
      (∀ k, U k ω = X (T (k+1) ω) ω - X (T k ω) ω) ∧
      (∀ k, D k ω = (T (k+1) ω : ℝ) - T k ω) ∧
      (∀ n, ‖X (n+1) ω - X n ω‖ ≤ 1) ∧ 1 ≤ U 0 ω j) :
    ∃ v : EuclideanSpace ℝ (Fin d),
      v = (∫ ω, D 0 ω ∂P)⁻¹ • (∫ ω, U 0 ω ∂P) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • X n ω) atTop (𝓝 v)) ∧
      v j = (∫ ω, U 0 ω j ∂P) / (∫ ω, D 0 ω ∂P) ∧ 0 < v j ∧
      v = ‖v‖ • r ∧ 0 < ⟪v, ℓ⟫ :=
  prop_2_5_speed_from_tail_proof P j r ℓ X T U D hindU hlawU hindD hlawD htail hdir hray hcuts

/-- **Theorem 1.3(1), "Hence `E_0^+[L_s^p + R_s^p + τ_s^p] < ∞` for every `p ∈ (0, ∞)`"** (the
moments from the tails). A nonnegative random variable whose upper tail decays super-polynomially,
`t^J P(X > t) → 0` as `t → ∞` for every `J > 0` (as in (1.7)), has `E[X^p] < ∞` for every `p > 0`.
Applied to each of `L_s`, `R_s` and `τ_s` under `P_0^+`; the tails themselves are not formalized. -/
theorem thm_1_3_moments_from_tails {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : AEMeasurable X P) (hnn : ∀ᵐ ω ∂P, 0 ≤ X ω)
    (ht : ∀ J : ℝ, 0 < J →
      Tendsto (fun t : ℝ => t ^ J * (P {ω | t < X ω}).toReal) atTop (𝓝 0)) :
    ∀ p : ℝ, 0 < p → Integrable (fun ω => X ω ^ p) P :=
  thm_1_3_moments_from_tails_proof P X hX hnn ht

/-- **Theorem 1.3(3), nondegeneracy `Γ ≻ 0`** (Section 2.4, proof of Theorem 1.3, item 3). Let
`(E, T) = (X_{τ_s}, τ_s)` be the endpoint and length of the first conditioned regeneration word
under `P_0^+`, let `v ∈ ℝ^d`, and let `Y = E - T v` be square integrable. Suppose the `d + 2`
marked regeneration words of the paper have positive probability: `γ_0` (endpoint `(M+1) e_1`,
length `M+1`), `γ_0'` (endpoint `(M+2) e_1`, length `M+2`), `γ_1^back` (endpoint `(M+2) e_1`,
length `M+4`) and, for each `j ∈ {2, …, d}`, `γ_j` (endpoint `e_j + (M+1) e_1`, length `M+2`).
Then the covariance matrix `Γ = Cov(Y)` is positive definite: `θᵀ Γ θ = Var(θ · Y) > 0` for every
`θ ≠ 0`. (Lean's `e_1` is `unitSite 0`; the paper's `e_j` is `unitSite (j - 1)`.) -/
theorem thm_1_3_covariance_pos {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (M : ℕ) (E : Ω → Site d) (T : Ω → ℕ)
    (v : EuclideanSpace ℝ (Fin d)) (hL2 : MemLp (fun ω => toR (E ω) - (T ω : ℝ) • v) 2 P)
    (hγ0 : P {ω | E ω = (M + 1) • unitSite 0 ∧ T ω = M + 1} ≠ 0)
    (hγ0' : P {ω | E ω = (M + 2) • unitSite 0 ∧ T ω = M + 2} ≠ 0)
    (hγback : P {ω | E ω = (M + 2) • unitSite 0 ∧ T ω = M + 4} ≠ 0)
    (hγj : ∀ j : Fin d, j ≠ 0 →
      P {ω | E ω = unitSite j + (M + 1) • unitSite 0 ∧ T ω = M + 2} ≠ 0) :
    ∀ θ : EuclideanSpace ℝ (Fin d), θ ≠ 0 →
      0 < variance (fun ω => ⟪θ, toR (E ω) - (T ω : ℝ) • v⟫) P :=
  thm_1_3_covariance_pos_proof P M E T v hL2 hγ0 hγ0' hγback hγj

/-- **Theorem 1.3(2), the polynomial slab-exit condition `(P_J^*)_u`, from the regeneration
structure** (Section 2.4, proof of Theorem 1.3, item 2). Let `X_n ∈ ℤ^d` be a path, `u ∈ S^{d-1}`,
`τ_1 < τ_2 < ⋯` regeneration times, `R_0 ≥ max_{n ≤ τ_1} ‖X_n‖_∞`,
`Δ_k = (X_{τ_{k+1}} - X_{τ_k}) · u` and `R_k ≥ max_{τ_k ≤ n ≤ τ_{k+1}} ‖X_n - X_{τ_k}‖_∞`
(`k ≥ 1`). Assume the inputs the paper uses: `R_0` has a super-polynomial upper tail (item 1);
the `R_k` have uniformly bounded moments of every order (i.i.d. with all moments, item 1 and
Lemma 2.1(3)); every `Δ_k` has mean `μ > 0` (`μ = E_0^+[τ_s] (v · u)`); and the centered sums obey
the moment bound of Rosenthal's inequality, `E|∑_{j=1}^{k-1} (Δ_j - μ)|^{2q} ≤ C_q k^q`. Then for
every `b > 0` and `J > 0`, `L^J P(T̃^u_{-bL} < T^u_L) → 0` as `L → ∞` (1.8), where the event
`{T̃^u_{-bL} < T^u_L}` is that `X_n · u ≤ -bL` at some time `n` before `X · u` first reaches `L`. -/
theorem thm_1_3_slab_exit {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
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
        ∀ m ≤ n, ⟪toR (X m ω), u⟫ < L}).toReal) atTop (𝓝 0) :=
  thm_1_3_slab_exit_proof P X u hu τ Δ R R0 μ hμ hstruct hR0 hRmom hΔmean hRosenthal

/-- **Theorem 1.3(2), the polynomial slab-exit condition `(P_J^*)_u`, with the moment bound proved**
(Section 2.4, proof of Theorem 1.3, item 2). The same statement as `thm_1_3_slab_exit`, with the moment
bound of Rosenthal's inequality replaced by its source in the paper: the block increments `Δ_k` (`k ≥ 1`)
are independent and identically distributed (Lemma 2.1(3)). Their moments of every order follow from those
of the block radii, since `|Δ_k| ≤ d R_k`. Lean proves the centered-sum bound
`E|∑_{j=1}^{k-1} (Δ_j - μ)|^{2q} ≤ C_q k^q` from these hypotheses, so no cited inequality is assumed. -/
theorem thm_1_3_slab_exit_iid {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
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
    (hind : iIndepFun (fun i => Δ (i + 1)) P)
    (hlaw : ∀ i, 1 ≤ i → IdentDistrib (Δ i) (Δ 1) P P) :
    ∀ b : ℝ, 0 < b → ∀ J : ℝ, 0 < J →
      Tendsto (fun L : ℝ => L ^ J * (P {ω | ∃ n, ⟪toR (X n ω), u⟫ ≤ -(b * L) ∧
        ∀ m ≤ n, ⟪toR (X m ω), u⟫ < L}).toReal) atTop (𝓝 0) :=
  thm_1_3_slab_exit_iid_proof P X u hu τ Δ R R0 μ hμ hstruct hR0 hRmom hΔmean hind hlaw

/-- **Lemma 2.4, the inverse moment (2.5) from the geometric tail** (Section 2.3, proof of Lemma 2.4:
"Iterating gives `Q(q(0) < δ^j) ≤ ρ^{j-1}`. Picking `λ_0 > 0` with `ρ δ^{-λ_0} < 1` and summing over
`δ^{j+1} ≤ q(0) < δ^j` proves (2.5)"). Let `Y = q(0) > 0` almost surely, `δ ∈ (0, 1)`, `0 ≤ ρ < 1`, and
`Q(Y < δ^j) ≤ ρ^{j-1}` for every `j ≥ 1`. Then some `λ_0 > 0` has `ρ δ^{-λ_0} < 1`, and every such
`λ_0` gives `E_Q[Y^{-λ_0}] < ∞`. -/
theorem eq_2_5_inverse_moment {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] (Y : Ω → ℝ) (hY : Measurable Y) (hpos : ∀ᵐ ω ∂Q, 0 < Y ω)
    (δ ρ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (htail : ∀ j : ℕ, 1 ≤ j → Q {ω | Y ω < δ ^ j} ≤ ENNReal.ofReal (ρ ^ (j - 1))) :
    (∃ lam₀ : ℝ, 0 < lam₀ ∧ ρ * δ ^ (-lam₀) < 1) ∧
      ∀ lam₀ : ℝ, 0 < lam₀ → ρ * δ ^ (-lam₀) < 1 → Integrable (fun ω => Y ω ^ (-lam₀)) Q :=
  eq_2_5_inverse_moment_proof Q Y hY hpos δ ρ hδ0 hδ1 hρ0 hρ1 htail

/-- **Lemma 3.2, the mean width bound `M ≤ E[L] ≤ (ξ p)^{-2}` in (3.6)** (Section 3.1, proof of
Lemma 3.2). Let `a_k = Pr(L = k)` be the law of the width `L` of a common marked word (`a_k ≥ 0`,
`a_k = 0` for `k < M`, total mass at most `1`), `f(t) = ∑_k a_k t^k`, and let the renewal masses
`c_h ≥ 0` satisfy the renewal identity `∑_h c_h t^h = (1 - f(t))^{-1}` for `t ∈ (0, 1)` and the lower
bound `c_h ≥ β = (ξ p)^2 > 0` for `h ≥ M`. Then `f(1) = 1`, `E[L] = ∑_k k a_k` is finite, and
`M ≤ E[L] ≤ β^{-1}`. -/
theorem eq_3_6_mean_width (M : ℕ) (a c : ℕ → ℝ) (β : ℝ) (hβ : 0 < β) (ha : ∀ k, 0 ≤ a k)
    (haM : ∀ k, k < M → a k = 0) (hsum : Summable a) (hle : ∑' k, a k ≤ 1)
    (hc : ∀ h, 0 ≤ c h) (hcM : ∀ h, M ≤ h → β ≤ c h)
    (hrenew : ∀ t : ℝ, 0 < t → t < 1 →
      HasSum (fun h => c h * t ^ h) (1 - ∑' k, a k * t ^ k)⁻¹) :
    ∑' k, a k = 1 ∧ Summable (fun k : ℕ => (k : ℝ) * a k) ∧
      (M : ℝ) ≤ ∑' k : ℕ, (k : ℝ) * a k ∧ ∑' k : ℕ, (k : ℝ) * a k ≤ β⁻¹ :=
  eq_3_6_mean_width_proof M a c β hβ ha haM hsum hle hc hcM hrenew

/-- **The two-tail statistic in the proof of Proposition 8.6** (Section 8, first paragraph of the proof).
For a full-support measure `w` on `ℤ` (the paper's `z_2`-marginal of a full-support subprobability
measure) of mass at most `1` and a tail separation `L ≥ 1`, the statistic
`T_L(w) = max_j min{w(z ≤ j), w(z ≥ j + L)}` is attained, and `0 < T_L(w) ≤ 1`. Moreover, for any
choice of maximizing cuts `j_L`, `j_L → -∞` and `j_L + L → +∞` as `L → ∞`. -/
theorem prop_8_6_two_tail (w : Measure ℤ) [IsFiniteMeasure w] (hw1 : w Set.univ ≤ 1)
    (hfull : ∀ z : ℤ, w {z} ≠ 0) :
    (∀ L : ℕ, 1 ≤ L → ∃ j : ℤ,
      (∀ i : ℤ, min (w (Set.Iic i)) (w (Set.Ici (i + L))) ≤
        min (w (Set.Iic j)) (w (Set.Ici (j + L)))) ∧
      0 < min (w (Set.Iic j)) (w (Set.Ici (j + L))) ∧
      min (w (Set.Iic j)) (w (Set.Ici (j + L))) ≤ 1) ∧
    ∀ jL : ℕ → ℤ, (∀ L : ℕ, 1 ≤ L → ∀ i : ℤ,
        min (w (Set.Iic i)) (w (Set.Ici (i + L))) ≤
          min (w (Set.Iic (jL L))) (w (Set.Ici (jL L + L)))) →
      Tendsto jL atTop atBot ∧ Tendsto (fun L : ℕ => jL L + (L : ℤ)) atTop atTop :=
  prop_8_6_two_tail_proof w hw1 hfull

/-- **The tail cut in the proof of (8.10)** (Section 8, proof of Proposition 8.6). Let `ν_-` and
`ν_+` be measures on `ℤ` of total mass at most `1` (the second-coordinate laws of the paper's
`ν_± = α_± K^{Ω_m}`), let `L ∈ ℤ`, and let `Q = (ν_- ⊗ ν_+){(u, v) : v - u ≥ L} > 0`. Then the
minimal integer `j` with `ν_-(u ≤ j) ≥ Q/2` exists, and for it `ν_+(v ≥ j + L) ≥ Q/2`. -/
theorem eq_8_10_tail_cut (νm νp : Measure ℤ) [IsFiniteMeasure νm] [IsFiniteMeasure νp]
    (hm : νm Set.univ ≤ 1) (hp : νp Set.univ ≤ 1) (L : ℤ)
    (hQ : 0 < (νm.prod νp) {p : ℤ × ℤ | L ≤ p.2 - p.1}) :
    ∃ j : ℤ, (νm.prod νp) {p : ℤ × ℤ | L ≤ p.2 - p.1} / 2 ≤ νm (Set.Iic j) ∧
      (∀ i < j, νm (Set.Iic i) < (νm.prod νp) {p : ℤ × ℤ | L ≤ p.2 - p.1} / 2) ∧
      (νm.prod νp) {p : ℤ × ℤ | L ≤ p.2 - p.1} / 2 ≤ νp (Set.Ici (j + L)) :=
  eq_8_10_tail_cut_proof νm νp hm hp L hQ

/-- **Testing an event in the variational formula (8.4)** (Section 8.2, the second of the "three
standard consequences" of (8.4)). For probability measures `P_1`, `P_2` and a measurable event `E`
with `s = P_1(E)` and `t = P_2(E) ∈ (0, 1)`, `KL(P_1 | P_2) ≥ s log(1/t) - log 2`. -/
theorem eq_8_4_event_test {α : Type*} [MeasurableSpace α] (P₁ P₂ : Measure α)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (E : Set α) (hE : MeasurableSet E)
    (ht0 : 0 < (P₂ E).toReal) (ht1 : (P₂ E).toReal < 1) :
    ENNReal.ofReal ((P₁ E).toReal * Real.log (1 / (P₂ E).toReal) - Real.log 2) ≤
      InformationTheory.klDiv P₁ P₂ :=
  eq_8_4_event_test_proof P₁ P₂ E hE ht0 ht1

/-- **Lemma 8.2, the exact-extension and projection step** (Section 8, proof of Lemma 8.2). Under a
reference law `Q`, let `X` be the observed data (the stopped prefix, which may encode the stopping
time) and `Y` the hidden field, and let `μ` be a tilted law of the observed data (the paper's
`Q_N`-law). Extending both `μ` and the `Q`-law of `X` by the same exact conditional law of `Y`
given `X` under `Q` (the full-past regular conditional extension kernel `𝒦_ext`): (i) the
`Q`-extension reconstructs the joint `Q`-law of `(X, Y)` exactly; (ii) the extension keeps the
exact likelihood ratio, `d(μ ⊗ 𝒦)/d(Q-law of (X, Y)) = (dμ/d(Q-law of X))(x)` almost everywhere;
(iii) it preserves relative entropy, `KL(μ ⊗ 𝒦 | Q-law of (X, Y)) = KL(μ | Q-law of X)`; and
(iv) any measurable projection `f` (dropping a collar, changing the frame) does not raise it
(data processing with zero additive error). The stopped prefix, the conditional likelihood ratio
of the paper and the finite-range identification of the reference kernel are not formalized. -/
theorem lemma_8_2_window_entropy {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (X : Ω → α) (Y : Ω → β) (hX : Measurable X) (hY : Measurable Y)
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α × β → γ) (hf : Measurable f) :
    Q.map X ⊗ₘ condDistrib Y X Q = Q.map (fun ω => (X ω, Y ω)) ∧
    (μ ⊗ₘ condDistrib Y X Q).rnDeriv (Q.map (fun ω => (X ω, Y ω))) =ᵐ[Q.map (fun ω => (X ω, Y ω))]
      (fun p => μ.rnDeriv (Q.map X) p.1) ∧
    InformationTheory.klDiv (μ ⊗ₘ condDistrib Y X Q) (Q.map (fun ω => (X ω, Y ω))) =
      InformationTheory.klDiv μ (Q.map X) ∧
    InformationTheory.klDiv ((μ ⊗ₘ condDistrib Y X Q).map f)
      (Q.map (fun ω => f (X ω, Y ω))) ≤ InformationTheory.klDiv μ (Q.map X) :=
  lemma_8_2_window_entropy_proof Q X Y hX hY μ f hf

/-- **Lemma 8.2, the fresh upper field at a random stopping layer** (Section 8, proof of Lemma 8.2:
"Letting `G` depend only on rows at heights `≥ s + M` shows that under `Q` given `ℋ_i`, the shifted field
… has the exact unconditioned law `Q^↑`, independent of `ℋ_i`"). Let `lower i` and `upper j` be the
σ-algebras of the rows at heights `≤ i` and `≥ j`, independent under `Q` whenever `j > i + R` (finite-range
dependence), let `U_j` be the upper field from layer `j`, `upper j`-measurable with the same law `ν` for
every `j` (stationarity), and let the observed history `H` determine a random layer `t(H)` and a near datum
`a(H)` such that `{t(H) = i, a(H) ∈ s}` is in `lower i` for every `i`. Reconstructing the full state from
its exact conditional law given `H` and reading off the near datum together with the upper field from
layer `t + R + 1 = t + M` gives the product law `(law of a(H)) ⊗ ν`. No Markov property and no
independence from `H` itself is assumed. -/
theorem lemma_8_2_fresh_field {Ω α β γ : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (ν : Measure γ) [IsProbabilityMeasure ν]
    (R : ℕ) (lower upper : ℕ → MeasurableSpace Ω)
    (hfrd : ∀ i j, i + R < j → Indep (lower i) (upper j) Q)
    (H : Ω → α) (t : α → ℕ) (a : α → β) (U : ℕ → Ω → γ)
    (hH : Measurable H) (ht : Measurable t) (ha : Measurable a)
    (hU : ∀ j, Measurable (U j)) (hlaw : ∀ j, Q.map (U j) = ν)
    (hrows : ∀ j, Measurable[upper j] (U j))
    (hpast : ∀ i (s : Set β), MeasurableSet s →
      MeasurableSet[lower i] ({ω | t (H ω) = i} ∩ (a ∘ H) ⁻¹' s)) :
    (Q.map H ⊗ₘ condDistrib id H Q).map
      (fun p => (a p.1, U (t p.1 + R + 1) p.2)) =
    (Q.map (a ∘ H)).prod ν :=
  lemma_8_2_fresh_field_proof Q ν R lower upper hfrd H t a U hH ht ha hU hlaw hrows hpast

/-- **Lemma 8.2, the finite-`N` entropy budget `C_E m`** (Section 8, proof of Lemma 8.2: "The relative
entropy of the `L_N`-law of `(A_0, Φ_0^{(R)})` against its own `A_0`-marginal followed by
`ℛ_N(A_0, dφ)` is bounded by `m KL(Q_N | Q) / E_{Q_N}[M_ep] ≤ m D_0 log N / (c log N) =: C_E m`").
Let `P` (the paper's `Q_N`) and `Q` be probability laws with `KL(P | Q) ≤ D log N`, let
`X_0, X_1, …` be nested observations (the stopped histories through `t_i`; `X_i` is a measurable
function of `X_{i+m}`), let `K_i` be Markov kernels (anchor sampling, exact extension and
projection; an activity flag may be recorded in the output and selected by `S`), and let
`L ≥ c log N` (the paper's expected episode count `E_{Q_N}[M_ep]`). Then the normalized
occupation measure `L⁻¹ ∑_{i<N} K_i(P-law of (X_i, X_{i+m}))` restricted to `S` has relative
entropy at most `m D / c` with respect to `L⁻¹ ∑_{i<N} K_i(P-law of X_i, followed by the
Q-conditional law of X_{i+m} given X_i)` restricted to `S`. Lean states this for these scaled
finite measures (Mathlib's `klDiv` for finite measures); in the paper's application the activity
flag is determined by `X_i` and `L` is the common active mass, so both are probability laws. The
stopped-environment realization, the finite-range identification of the reference kernel and
the weak-limit passage are not formalized. -/
theorem lemma_8_2_occupation {Ω α γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] [MeasurableSpace γ]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (N m : ℕ) (hN : 1 < N) (D c : ℝ) (hD : 0 ≤ D) (hc : 0 < c)
    (L : NNReal) (hL : c * Real.log N ≤ (L : ℝ))
    (hbudget : InformationTheory.klDiv P Q ≤ ENNReal.ofReal (D * Real.log N))
    (X : ℕ → Ω → α) (hX : ∀ i, Measurable (X i))
    (hnested : ∀ i, ∃ r : α → α, Measurable r ∧ X i = r ∘ X (i+m))
    (K : ℕ → Kernel (α × α) γ) [∀ i, IsMarkovKernel (K i)]
    (S : Set γ) (hS : MeasurableSet S) :
    InformationTheory.klDiv
      (L⁻¹ • (∑ i ∈ Finset.range N, K i ∘ₘ P.map (fun ω => (X i ω, X (i+m) ω))).restrict S)
      (L⁻¹ • (∑ i ∈ Finset.range N, K i ∘ₘ
        (P.map (X i) ⊗ₘ condDistrib (X (i+m)) (X i) Q)).restrict S) ≤
      ENNReal.ofReal (m * D / c) :=
  lemma_8_2_occupation_proof P Q N m hN D c hD hc L hL hbudget X hX hnested K S hS

/-- **Proposition 8.6 (No positive stationary normalization rate)**, deduced from (8.10) and
(8.11) (Section 8, proof of Proposition 8.6). Under a probability law (the paper's stationary
marked law `L^*`), let the normalization increments `c_i ≥ 0` and the heights `h_i ≥ 0` have
identical one-time marginals (each `c_i` distributed as `c_0`, each `h_i` as `h_0`), with `c_0` and
`log(1 + h_0)` integrable (Lemma 8.1). Assume for every window length `m ≥ 1` and every
tail-separation parameter `l ≥ 1` the two-tail drift bound (8.10),
`y_l - x_l ≥ ∑_{i<m} c_i - B - A log(1 + ∑_{i<m} h_i) - z_l`, where `x_l = log T_l(w_0)` and
`y_l = log T_l(w_m)` are nonpositive and identically distributed (no integrability assumed),
`z_l` (the paper's `Z_{L_tail}`) is integrable, `A = A_→ ≥ 0`, and
`B = (R + 1) log(1/κ) + log 2` is one constant for all `m`; and assume the bias bound (8.11),
`limsup_{l → ∞} E[z_l] ≤ M_Z` (in the form: for every `ε > 0`, eventually `E[z_l] ≤ M_Z + ε`).
Then `E[c_0] = 0`. -/
theorem prop_8_6_no_growth {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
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
    (∫ ω, c 0 ω ∂P) = 0 :=
  prop_8_6_no_growth_proof P c h A B M hA hc hh hc0 hh0 hcint hhint hwindow

end FrdBallisticity
