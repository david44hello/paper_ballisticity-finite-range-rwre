# The Ballisticity Conjecture Holds for Finite-Range-Dependent Random Walks in Random Environments

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/VHDBT.VGTYX  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25549159  
**Preprint (Zenodo Concept DOI):** [10.5281/zenodo.25324412](https://doi.org/10.5281/zenodo.25324412) ([v1 record `10.5281/zenodo.25324413`](https://zenodo.org/records/25324413))

This repository contains the frozen manuscript (`v2`), public LaTeX source with figures, and Lean 4 formalization companion (`lean/` and `comparator/`) for *The Ballisticity Conjecture Holds for Finite-Range-Dependent Random Walks in Random Environments*.

## Summary

We prove that Sznitman's ballisticity conjecture, recently resolved for i.i.d. environments, also holds for nearest-neighbor random walks `(X_n)` in stationary, ergodic, uniformly elliptic, finite-range-dependent random environments on `ℤ^d` for all `d ≥ 2` and every dependence range `R ≥ 0`, assuming no Kalikow, Markovian, Gibbs, or a priori slab-exit condition. When the walk is almost surely transient in a fixed nonzero direction `ℓ`, we show that there is a deterministic velocity `v ∈ ℝ^d` with `v · ℓ > 0` such that `X_n / n → v` almost surely under the annealed law. In dimensions `d ≥ 3` we combine this result with the finite-range directional zero–one law, so that positive probability of transience along `ℓ` already forces ballisticity and the set of escape directions is the open hemisphere `{u ∈ S^(d−1) : v · u > 0}`. For all `d ≥ 2` we also prove superpolynomial regeneration tails, finiteness of all positive regeneration moments, the polynomial slab-exit condition of every order across the velocity hemisphere, and a self-contained annealed functional central limit theorem whose limiting covariance is nondegenerate.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/ballisticity_finite_range_rwre_v2.pdf` | Frozen `v2` manuscript PDF (52 pages) |
| `paper/ballisticity_finite_range_rwre.tex` | Public LaTeX source for `v2` |
| `paper/fig1_frd_ballisticity_landscape.pdf` | Figure 1 vector PDF |
| `paper/fig2_frd_mechanisms.pdf` | Figure 2 vector PDF |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`FrdBallisticity`, `18` checked statements) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, repository metadata, and frozen statement digest |

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_ballisticity-finite-range-rwre/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). 5 of 18 checked statements are proved unconditionally (the parameter check in Remark 1.4, the event test of Section 8, the extension and projection step of Lemma 8.2, and two tail-cut steps of Proposition 8.6), and 13 (including Theorem 1.2, the speed in Proposition 2.5, parts of Theorem 1.3, and steps of Lemmas 2.4, 3.2, and 8.2 and Proposition 8.6) are proved from the zero–one law, Rosenthal's inequality, Theorem 1.1 for Theorem 1.2, and properties of the walk and its environment that this paper proves by hand or takes from cited work, such as the regeneration structure and the tail bounds, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorem 1.1, Theorem 1.2, and Theorem 1.3 are not formalized as stated. The crossing estimate of Section 2.4 and the functional central limit theorem in Theorem 1.3 are not formalized in Lean.

See [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for each statement and its hypotheses.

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

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:13:34 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981263** (`2026-12-23 02:36:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
