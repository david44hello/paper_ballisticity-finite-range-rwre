# What to read

This folder proves in Lean 4 deduction steps and self-contained arguments of the paper *The Ballisticity
Conjecture Holds for Finite-Range-Dependent Random Walks in Random Environments*. Each result is listed with its
place in the paper in [CLAIM_MAP.tsv](CLAIM_MAP.tsv). The statements are in
`FrdBallisticity/Paper/Statements.lean`; the objects they use (lattice sites and paths in `ℤ^d`, the unit sphere,
the transience event `A_ℓ` of (1.4) and the velocity event of (1.5)) are in `FrdBallisticity/Defs.lean`.

## What is not formalized

Theorems 1.1, 1.2 and 1.3 themselves are not formalized. They rest on the super-polynomial crossing estimate
(2.6), whose proof in Sections 3 to 8 uses multiscale estimates for random walks in random environments and
Gaussian scaling limits of paths. The annealed functional central limit theorem of Theorem 1.3(3) is not
formalized: Lean's library has no Skorokhod space `D([0, ∞), ℝ^d)` and no invariance principle of Donsker type.
The construction of the marked regeneration structure (Lemma 2.1) is not formalized; where a step uses it, its
consequences are hypotheses.

## What is proved

Every declaration in `Paper/Statements.lean` is proved. Only Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`) are used. Statements with explicit premises prove implications and do not
establish those premises.

- **Theorem 1.2 from Theorem 1.1 (Section 2.4).** For any probability law of paths in `ℤ^d` that satisfies the
  directional zero-one law and the conclusion of Theorem 1.1 in every direction, positive escape probability in a
  direction `ℓ` gives escape probability `1`, a deterministic velocity `v ≠ 0` with `v · ℓ > 0`, and the identity
  (1.6) of the three escape-direction sets, with `P(A_u) = 0` whenever `v · u ≤ 0`.
- **The inverse moment (2.5) (Lemma 2.4).** If `q(0) > 0` almost surely and `Q(q(0) < δ^j) ≤ ρ^{j-1}` for every
  `j ≥ 1`, with `δ ∈ (0, 1)` and `0 ≤ ρ < 1`, then `E_Q[q(0)^{-λ_0}] < ∞` for every `λ_0 > 0` with
  `ρ δ^{-λ_0} < 1`, and such `λ_0` exist.
- **The regenerative strong law (Proposition 2.5(3)).** From pairwise independent, identically distributed
  regeneration blocks after a finite delay, with integrable displacement and duration, steps of length at most
  one, and each block rising by at least one level in the chosen coordinate:
  `X_n / n → v = E[displacement] / E[duration]` almost surely, and `v_1 > 0`. With the same unit-step and
  unit-rise assumptions, the integrability hypotheses can be replaced by the super-polynomial tail of the
  duration; given also the limiting ray `r` of Corollary 2.3 with `r · ℓ > 0`, one gets `v = ‖v‖ r` and
  `v · ℓ > 0`.
- **The tail of `L_s` (Section 2.4, (2.8) and (2.9)).** If the cut height is dominated as in (2.8) almost surely on
  the no-drop event, with a geometric number of trials and overshoots of equal, super-polynomially decaying tails,
  then `N^J P_0^+(L_s > N) → 0` for every `J > 0`.
- **Theorem 1.3(1), moments from tails.** A nonnegative random variable whose upper tail decays
  super-polynomially has finite moments of every positive order.
- **Theorem 1.3(2), the slab-exit condition (1.8).** From the regeneration structure: a super-polynomial tail for
  the initial radius `R_0`, uniformly bounded moments of all orders for the block radii `R_k`, and block increments
  of mean `μ > 0` along `u`, together with either (a) the moment bound for their centered sums given by Rosenthal's
  inequality, or (b) independence and equal laws of the block increments, from which Lean proves that moment
  bound. Then `L^J P(T̃^u_{-bL} < T^u_L) → 0` for every `b > 0` and `J > 0`.
- **Theorem 1.3(3), positive-definite covariance.** If `X_{τ_s} - τ_s v` is square integrable and the `d + 2`
  marked regeneration words named in the proof have positive probability, then
  `Var(θ · (X_{τ_s} - τ_s v)) > 0` for every `θ ≠ 0`, that is, `Γ` is positive definite. The scaling to `Σ` is
  on paper.
- **The mean width (3.6) (Lemma 3.2).** For a subprobability law on integer widths `≥ M` with generating
  function `f`, and nonnegative renewal masses `c_h` with the renewal identity `∑_h c_h t^h = (1 - f(t))^{-1}`
  and the lower bound `c_h ≥ (ξ p)^2` for `h ≥ M`: `f(1) = 1` and `M ≤ E[L] ≤ (ξ p)^{-2}`.
- **Lemma 8.2.** Extending the reference law of the observed data by the exact conditional law of the hidden
  field reconstructs the reference joint law. Extending a tilted law of the observed data by that same kernel
  preserves the likelihood ratio and the relative entropy, and a projection cannot increase the divergence. Under
  the reference law `Q`, at a random stopping layer `t`, the near data and the upper field starting at
  `t + R + 1` have the product law, given lower-measurable near-data slices, the common upper-field law, and
  independence of the separated σ-fields. For
  nested observed histories, the normalized occupation measure over `N` windows of length `m` then has relative
  entropy at most `m D / c` when `KL(Q_N | Q) ≤ D log N` and the expected number of episodes is at least
  `c log N`.
- **The two-tail statistic (proof of Proposition 8.6).** For a full-support measure on `ℤ` of mass at most one,
  `T_L(w) = max_j min{w(z ≤ j), w(z ≥ j + L)}` is attained with `0 < T_L(w) ≤ 1`, and every choice of maximizing
  cuts `j_L` has `j_L → -∞` and `j_L + L → +∞`.
- **The variational formula (8.4), testing an event.** `KL(P_1 | P_2) ≥ s log(1/t) - log 2` when an event has
  probability `s` under `P_1` and `t ∈ (0, 1)` under `P_2`.
- **The tail cut in the proof of (8.10).** For two measures on `ℤ` of mass at most one whose product gives mass
  `Q > 0` to `{v - u ≥ L}`, the least `j` with `ν_-(u ≤ j) ≥ Q/2` has `ν_+(v ≥ j + L) ≥ Q/2`.
- **Proposition 8.6 from (8.10) and (8.11).** With identically distributed `c_i ≥ 0` and heights `h_i ≥ 0`,
  `c_0` and `log(1 + h_0)` integrable, the two-tail drift bound (8.10) for every window and the bias bound (8.11),
  `E[c_0] = 0`.
- **Remark 1.4.** The choice `κ_GVV = κ/4` lies in `(0, 1/(4d))` and meets the parameter requirements quoted there.

## What each implication takes as given

These are direct hypotheses of the Lean statements. Lean proves that they imply the conclusion; it does not prove
them.

- The directional zero-one law for finite-range-dependent, uniformly elliptic environments in `d ≥ 3`
  ([Ope26b] OpenAI, *A directional zero–one law for finite-range-dependent random environments*, October 5,
  2026, Theorem 1.1), and the conclusion of Theorem 1.1 in every direction (Theorem 1.2 row).
- The moment bound `E|∑_{j=1}^{k-1}(Δ_j - μ)|^{2q} ≤ C_q k^q` given by Rosenthal's inequality for the
  independent, identically distributed centered block increments; see, for example, Chen, Raič and Thành,
  Bernoulli 27 (2021), Proposition 2.2. Only the first of the two Theorem 1.3(2) rows assumes this bound; the
  second derives it in Lean from independence and equal laws of the increments.
- Consequences of the regeneration structure of Lemma 2.1(3) and of Theorem 1.3(1): independence and equal laws
  of the regeneration blocks, their integrability and moments, the domination (2.8), the geometric number of
  trials, the overshoot tails, and the positive probability of the marked words.
- The drift bound (8.10) and the bias bound (8.11), and the integrability from Lemma 8.1 (Proposition 8.6 row).
- The limiting ray of Corollary 2.3 with positive projection on `ℓ`, and the super-polynomial tail (1.7) of the
  regeneration duration (ballisticity conclusion of Proposition 2.5(3)).
- The renewal identity and the lower bound on the renewal masses (Lemma 3.2 row); the geometric small-value
  bound for `q(0)` (Lemma 2.4 row).
- Independence under `Q` of rows more than `R` apart, a common law of the upper fields, and lower measurability
  of `{t = i, a ∈ B}` for every `i` and every measurable `B` (fresh-field row of Lemma 8.2).

## Where a Lean proof takes another route

- The tail of `L_s`: the Lean proof chooses the number of trials as `⌊√N⌋ - (M + 1)` in place of `⌊(log N)²⌋`;
  both make the two terms of (2.9) decay faster than every power of `N`.
- The positive-definite covariance: the Lean proof shows that `θ · (X_{τ_s} - τ_s v)` cannot be almost surely
  constant, which does not need the mean-zero property used in the paper.
- The variational formula (8.4): the Lean proof applies Gibbs' inequality against the exponentially tilted law
  with the test function `log(1/t)` on the event.

## How the release was checked

The Lean and comparator files of this release were checked as follows, with Lean 4.35.0 and the pinned Mathlib.

- From an empty project, `lake build` and the command in [README.md](README.md): the library builds, and each of
  the 18 lines printed by `PrintAxioms.lean` lists exactly `propext`, `Classical.choice` and `Quot.sound`.
- Lean's `leanchecker` replayed all 23 modules with declarations; the root module declares none. The exported
  proofs were checked in seven runs: Lean's kernel
  in default and in paranoid mode, Lean4Lean, the NanoDa bundled with `lake comparator`, NanoDa 0.4.32,
  con-leche and con-ron. All seven checker runs passed.
- `lake comparator` with the files in `comparator/`, in standard mode, with `--paranoid`, and with NanoDa 0.4.32
  as external kernel: each run compared all 18 statements and accepted the solution.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
