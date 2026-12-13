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

## Build and verify

With Lean installed through elan, run these commands from the repository root.

```sh
lake exe cache get
bash scripts/verify.sh
```

The verification script builds the project, checks the axioms and proof dependencies, and runs the independent checker on the three main results. To use the library, write `import BLBC`.
