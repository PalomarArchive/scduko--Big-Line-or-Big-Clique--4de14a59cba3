import BLBC.Basic
import BLBC.Counting
import BLBC.Projective
import BLBC.Reduction
import BLBC.Measures
import BLBC.Empirical
import BLBC.CountingMeasure
import BLBC.DyadicDistances.Coords
import BLBC.DyadicDistances.Separated
import BLBC.DyadicDistances.Forward
import BLBC.DyadicDistances
import BLBC.MassOnLine.Finite
import BLBC.MassOnLine.Limit
import BLBC.MassOnLine
import BLBC.PlanarAtom
import BLBC.MarginalDichotomy
import BLBC.ThreeStrips.Concentration
import BLBC.ThreeStrips.Config
import BLBC.ThreeStrips.Narrowing
import BLBC.ThreeStrips.Atoms
import BLBC.ThreeStrips
import BLBC.AtomlessBlock.Ranks
import BLBC.AtomlessBlock.Measure
import BLBC.AtomlessBlock.Sequence
import BLBC.AtomlessBlock
import BLBC.AtMostOneAtom
import BLBC.StripGap
import BLBC.InteriorSupport
import BLBC.CountingLimit
import BLBC.EllipseMeasure
import BLBC.NoEllipseMeasure
import BLBC.Main
import BLBC.Audit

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
