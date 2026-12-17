# The Ballisticity Conjecture Holds for Finite-Range-Dependent Random Walks in Random Environments

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)  
**Preprint (Zenodo Concept DOI):** [10.5281/zenodo.25324412](https://doi.org/10.5281/zenodo.25324412) ([v1 record `10.5281/zenodo.25324413`](https://zenodo.org/records/25324413))

This repository contains the frozen manuscript (`v1`), public LaTeX source with figures, and Lean 4 formalization companion (`lean/` and `comparator/`) for *The Ballisticity Conjecture Holds for Finite-Range-Dependent Random Walks in Random Environments*.

## Summary

We prove that Sznitman's ballisticity conjecture, recently resolved for i.i.d. environments, also holds for nearest-neighbor random walks `(X_n)` in stationary, ergodic, uniformly elliptic, finite-range-dependent random environments on `ℤ^d` for all `d ≥ 2` and every dependence range `R ≥ 0`, assuming no Kalikow, Markovian, Gibbs, or a priori slab-exit condition. When the walk is almost surely transient in a fixed nonzero direction `ℓ`, we show that there is a deterministic velocity `v ∈ ℝ^d` with `v · ℓ > 0` such that `X_n / n → v` almost surely under the annealed law. In dimensions `d ≥ 3` we combine this result with the finite-range directional zero–one law, so that positive probability of transience along `ℓ` already forces ballisticity and the set of escape directions is the open hemisphere `{u ∈ S^(d−1) : v · u > 0}`. For all `d ≥ 2` we also prove superpolynomial regeneration tails, finiteness of all positive regeneration moments, the polynomial slab-exit condition of every order across the velocity hemisphere, and a self-contained annealed functional central limit theorem whose limiting covariance is nondegenerate.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/ballisticity_finite_range_rwre_v1.pdf` | Frozen `v1` manuscript PDF (52 pages) |
| `paper/ballisticity_finite_range_rwre.tex` | Public LaTeX source for `v1` |
| `paper/fig1_frd_ballisticity_landscape.pdf` | Figure 1 vector PDF |
| `paper/fig2_frd_mechanisms.pdf` | Figure 2 vector PDF |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`FrdBallisticity`, `16` unconditional `PROVED` + `2` conditional `PROVED GIVEN` = `18` mapped declarations across `25` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`16` unconditional `PROVED` + `2` conditional `PROVED GIVEN` = `18` mapped declarations, `0` custom axioms; Theorems 1.1–1.3 as wholes, crossing estimate (2.6), and annealed FCLT kept in paper):** We verify in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and check with `lake comparator` using `nanoda 0.4.32` the following steps of the proofs: Theorem 1.2 from Theorem 1.1 and the finite-range directional zero–one law; the ballisticity step of Proposition 2.5 from the regeneration structure, duration tail, and limiting ray of Corollary 2.3; Theorem 1.3(2) (both from Rosenthal's inequality and unconditionally from i.i.d. regeneration blocks) along with the moments in Theorem 1.3(1) from the regeneration tails; strict positivity of the block covariance in Theorem 1.3(3) given the moment and support hypotheses; the inverse moment (2.5) of Lemma 2.4; the mean-width bounds in (3.6) of Lemma 3.2; the entropy and fresh-field steps of Lemma 8.2; Proposition 8.6 from (8.10) and (8.11); and the parameter check of Remark 1.4. Theorems 1.1–1.3 as wholes, the crossing estimate (2.6), and the functional central limit theorem remain outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && lake build && lake env lean PrintAxioms.lean)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
