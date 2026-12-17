# The ballisticity conjecture for finite-range-dependent random walks in random environments — Lean 4

This folder proves in Lean 4 deduction steps and self-contained arguments of the paper's proofs: Theorem 1.2
from Theorem 1.1 and the directional zero-one law; the inverse moment (2.5) of Lemma 2.4; the regenerative strong
law and the ballisticity conclusion of Proposition 2.5(3), given the limiting ray; the super-polynomial tail of the
regeneration height; the moments of Theorem 1.3(1) from its tails; the slab-exit condition (1.8) of Theorem 1.3(2),
given Rosenthal's inequality and, separately, from independent blocks with no cited inequality; the
positive-definite covariance of Theorem 1.3(3); the mean width (3.6) of Lemma 3.2; the extension, fresh-field and
entropy-budget steps of Lemma 8.2 and the event test from (8.4); the two-tail statistic and the tail cut in the
proof of Proposition 8.6, and Proposition 8.6 from (8.10) and (8.11); and the parameter check of Remark 1.4. Only
Lean's three standard axioms are used. Statements with explicit premises prove implications and do not establish
those premises. Theorems 1.1, 1.2 and 1.3 themselves rest on the crossing estimate (2.6) and are not formalized here.

What each result says, and what it takes as given: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install Lean with `elan`, then run in this folder:

```bash
lake build && lake env lean PrintAxioms.lean
```

Each line printed by the last command reads `... depends on axioms: [propext, Classical.choice, Quot.sound]`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
