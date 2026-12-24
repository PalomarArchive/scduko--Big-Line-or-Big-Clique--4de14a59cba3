<!--
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-->

# Big Line or Big Clique

This is a Lean 4 formalization of Scott Duke Kominers’s *A Proof of the Big Line or Big Clique Conjecture*. [Paper (Hexagon 2612.01532v1)](https://hexagonmath.org/2612.01532v1)

Two distinct points of a finite set $P$ **see each other** if the open segment between them contains no point of $P$. For every pair of natural numbers $k$ and $\ell$, there is a threshold $N$ such that every set of at least $N$ points in the real plane contains $k$ collinear points or $\ell$ pairwise visible points.

## Results

The proof uses an **island**, a subset obtained by intersecting $P$ with a convex set.

| Paper | Result | Lean declaration in `BLBC` |
| --- | --- | --- |
| Theorem 1 | Big Line or Big Clique for finite planar sets | `big_line_big_clique` |
| Theorem 2 | For $k\ge4$ and $M\ge1$, every sufficiently large $P$ with no $k$ collinear points contains an $M$-point island seen by a point of $P$ outside it. | `island_theorem` |
| Corollary 3 | For each $r\ge1$, one can find such an island and a disjoint clique of $r$ points of $P$, each of which sees every point of the island. | `common_neighborhood` |

Theorem 1 follows by induction on the clique size. The geometric step is Theorem 2. Arbitrarily large counterexamples would yield an infinite, locally finite counting measure satisfying a doubling bound on every ellipse. Lemma 15 rules out such a measure. The argument gives an existential threshold.

Read the [three theorem statements](BLBC/Main.lean), their [restatements in Mathlib terminology](BLBC/Audit.lean), or the [guide to all fifteen numbered results](BLUEPRINT.md).

## Comparing the statements and proofs

[Challenge.lean](Challenge.lean) states the three results using Mathlib alone.
Visibility always tests the whole point set, including points outside the proposed clique or island.
Theorem 1 also allows zero parameters. In Corollary 3 the positive clique size is written
as `r + 1`. The three `sorry` placeholders let a reader inspect the statements in isolation.

[Solution.lean](Solution.lean) proves the same statements via [BLBC.Audit](BLBC/Audit.lean).
The proof library and Solution have no dependency on Challenge.
[formalization.yaml](formalization.yaml) records the sources, related formalizations and
contributions to this development. The paper presents the mathematical argument used here.
The other proofs listed there provide context. This entry makes no priority claim.

## Build and verify

With Lean installed through elan, run these commands from the repository root.

```sh
lake exe cache get
bash scripts/verify.sh
```

The verification script builds the project, checks the axioms and proof dependencies,
and runs the independent checker on the three main results. The build reports three
expected warnings in Challenge. To use the library, write `import BLBC`.

On Linux with Python 3 and bubblewrap, run `bash scripts/verify-palomar.sh` to compare
the statements and proofs in [comparator.json](comparator.json). The local check uses
Lean's kernel, con-ron and NanoDa from the pinned toolchain. Palomar selects its own
checker versions when it verifies a submitted commit.

## Citation and license

Scott Duke Kominers, [*A Proof of the Big Line or Big Clique Conjecture*](https://hexagonmath.org/2612.01532v1),
Hexagon 2612.01532v1 (2026).

If you use the Lean formalization, please also cite
[the repository](https://github.com/scduko/Big-Line-or-Big-Clique) and the commit you used.
[CITATION.cff](CITATION.cff) records the software and gives the paper as the preferred citation.

The formalization is licensed under the [Apache License, Version 2.0](LICENSE).
The [LeanChecker attribution](third_party/LeanChecker/README.md) covers the code adapted
for kernel replay. The linked paper retains its own license.
