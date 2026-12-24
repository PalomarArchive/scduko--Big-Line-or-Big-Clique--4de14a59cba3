/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.Basic
public import BLBC.Counting
public import BLBC.Projective
public import BLBC.Reduction
public import BLBC.Measures
public import BLBC.Empirical
public import BLBC.CountingMeasure
public import BLBC.DyadicDistances.Coords
public import BLBC.DyadicDistances.Separated
public import BLBC.DyadicDistances.Forward
public import BLBC.DyadicDistances
public import BLBC.MassOnLine.Finite
public import BLBC.MassOnLine.Limit
public import BLBC.MassOnLine
public import BLBC.PlanarAtom
public import BLBC.MarginalDichotomy
public import BLBC.ThreeStrips.Concentration
public import BLBC.ThreeStrips.Config
public import BLBC.ThreeStrips.Narrowing
public import BLBC.ThreeStrips.Atoms
public import BLBC.ThreeStrips
public import BLBC.AtomlessBlock.Ranks
public import BLBC.AtomlessBlock.Measure
public import BLBC.AtomlessBlock.Sequence
public import BLBC.AtomlessBlock
public import BLBC.AtMostOneAtom
public import BLBC.StripGap
public import BLBC.InteriorSupport
public import BLBC.CountingLimit
public import BLBC.EllipseMeasure
public import BLBC.NoEllipseMeasure
public import BLBC.Main
public import BLBC.Audit

/-!
# Big Line or Big Clique

A formalization of S. D. Kominers, *A Proof of the Big Line or Big Clique Conjecture*
(Hexagon 2612.01532v1, 2026), <https://hexagonmath.org/2612.01532v1>.

The main results, in `BLBC/Main.lean`:
* `BLBC.big_line_big_clique` (Theorem 1): for all `k, ℓ` there is `N` such that every finite set
  of at least `N` points in the plane contains `k` collinear points or `ℓ` pairwise visible points;
* `BLBC.island_theorem` (Theorem 2) and `BLBC.common_neighborhood` (Corollary 3).

`BLBC/Audit.lean` restates the three results in Mathlib's own vocabulary. The results are about
finite sets, and the thresholds are existential: no numerical bound is computed.

Layout, in dependency order:
* infrastructure: `Basic` (visibility, islands, `𝓕_{k,M}`), `Counting` (§2.1–2.2),
  `Projective` (§2.1, §2.3), `Reduction` (§1), `Measures`, `Empirical` (§3.1) and
  `CountingMeasure` (§6.2);
* one file for each of the numbered results 4–15, named after its LaTeX label. The result is
  stated at the end of its file; a long proof has its earlier steps in a folder of the same name.
  `DyadicDistances` (Lemma 4), `MassOnLine` (Lemma 5), `PlanarAtom` (Lemma 6),
  `MarginalDichotomy` (Lemma 7), `ThreeStrips` (Proposition 8), `AtomlessBlock` (Lemma 9),
  `AtMostOneAtom` (Corollary 10), `StripGap` (Lemma 11), `InteriorSupport` (Lemma 12),
  `CountingLimit` (Lemma 13), `EllipseMeasure` (Proposition 14), `NoEllipseMeasure` (Lemma 15);
* `Main` (Theorems 1 and 2, Corollary 3) and `Audit`.

`BLUEPRINT.md` maps the paper to the Lean names and lists where the formal proof departs from
the paper's text. `scripts/verify.sh` checks the whole library (axioms of every declaration,
kernel replay of every module, an independent checker).
-/
