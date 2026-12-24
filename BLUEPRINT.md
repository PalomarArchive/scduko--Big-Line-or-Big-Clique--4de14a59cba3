<!--
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-->

# Formalization blueprint: *A Proof of the Big Line or Big Clique Conjecture*

Lean 4 formalization of S. D. Kominers, *A Proof of the Big Line or Big Clique Conjecture*
([Hexagon 2612.01532v1](https://hexagonmath.org/2612.01532v1); preliminary version,
Dec. 12, 2026). The paper is on Hexagon and is not reproduced in this repository. Section,
result and equation numbers, and the LaTeX labels used to name the files, are those of
version 1.

* Toolchain: Lean `v4.36.0`, Mathlib `v4.36.0` (see `lean-toolchain`, `lakefile.toml`).
* Build: `lake exe cache get && lake build`. `bash scripts/setup.sh --build` does the same and
  first installs `elan` and the toolchain if they are missing.
* Run `bash scripts/verify.sh` for the seven checks in §8, including the axiom audit and
  kernel replay of the BLBC library. Run `bash scripts/verify-palomar.sh` separately to
  compare Challenge and Solution.

**The formalization is complete.** The library proves all fifteen numbered results of the
paper, including Theorems 1 and 2 and Corollary 3. It uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`. The library and `Solution.lean` contain
no `sorry` or `native_decide`. The library introduces no axioms, `implemented_by` attributes,
or unsafe declarations. The three intentional proof placeholders in `Challenge.lean` are
outside the dependency graph of the proofs.

**Scope.** The theorems are about finite planar sets, and the thresholds are existential: the
proof passes through compactness arguments and gives no numerical bound. Nothing is claimed
about arbitrary infinite configurations. The paper's illustrative examples and historical
remarks are not part of the proof and are not formalized (see §7).

## 1. The statement

```lean
theorem BLBC.big_line_big_clique (k ℓ : ℕ) :
    ∃ N : ℕ, ∀ P : Finset Pt, N ≤ P.card →
      HasKCollinear k P ∨ ∃ S : Finset Pt, IsVisibleClique P S ∧ S.card = ℓ
```

Here `Pt = ℝ × ℝ`. Two points `p ≠ q` *see* each other (`Sees P p q`) if no `r ∈ P` satisfies
`Sbtw ℝ p r q` (strict betweenness, i.e. `r` in the open segment). An *island* (`IsIsland P W`)
is `W = P ∩ C` with `C` convex. `BLBC/Audit.lean` restates Theorems 1 and 2 and Corollary 3 with
Mathlib notions only.

## 2. Proof architecture

Each line reads "the left side is proved from the right side".

```
Theorem 1, Corollary 3  ◄──  Theorem 2              (§1, combinatorial reduction)
Theorem 2               ◄──  Proposition 14, Lemma 15
Lemma 15                ◄──  Lemma 13
Proposition 14          ◄──  Lemmas 11, 12, 13
Lemma 12                ◄──  Lemmas 7, 9, 11
Lemma 11                ◄──  Corollary 10
Corollary 10            ◄──  Lemmas 7, 9
Lemma 9                 ◄──  Lemmas 4, 7, Proposition 8
Proposition 8           ◄──  Lemma 5
Lemma 7                 ◄──  Lemma 6  ◄──  Lemma 5
Lemmas 4, 5             ◄──  §2 tools: island bound, pair bound, Ω(n²) triples, J, Ψ_d
```

The proof has three layers that need different formalization techniques:

1. **Combinatorial and convex layer** (§1, §2.1–2.3): finite sets, convexity and betweenness.
2. **Finitary asymptotic layer** (Lemma 4, Proposition 8, Lemma 11 part 2): statements about
   all finite sets in `𝓕` with constants depending only on `k, M`. The paper proves them by
   contradiction along sequences, with `o(n)` bookkeeping.
3. **Measure-theoretic compactness layer** (Lemmas 5–7, 9, Corollary 10, Lemmas 11–13,
   Proposition 14, Lemma 15): weak limits of empirical measures, atoms, Portmanteau, Prokhorov,
   a porosity argument (in place of the Lebesgue density theorem) and vague limits of counting
   measures.

## 3. Layout and conventions

* **Files.** Infrastructure first: `Basic`, `Counting`, `Projective`, `Reduction`, `Measures`,
  `Empirical`, `CountingMeasure`. Then one file per numbered result, named after the paper's
  LaTeX label in UpperCamelCase (`lem:dyadic-distances` → `DyadicDistances.lean`). A long proof
  keeps its earlier steps in a folder of the same name (`DyadicDistances/`, `MassOnLine/`,
  `ThreeStrips/`, `AtomlessBlock/`); the file `BLBC/<Result>.lean` holds the last step and the
  statement. `Main` proves Theorems 1 and 2 and Corollary 3; `Audit` restates them.
* **Headers.** Every file opens, after its imports, with a module docstring: title, paper
  reference (section, result, label), then the contents or the proof outline, including any
  departure from the paper.
* **Statements.** Each paper result is stated once, in namespace `BLBC`, at the end of its file,
  with a docstring beginning `**Lemma N** (name)`. Later results use it directly; no statement
  is duplicated.
* **Namespaces.** Proof steps of a result live in `BLBC.<Result>`; the file closes that
  namespace, opens it, and states the result. Lemmas about a structure live in its namespace
  (`FSeq`, `CountingMeasure`, `BtwEquivOn`, `IsIsland`, …); the steps of Lemmas 13 and 15 are
  facts about counting measures and live in `BLBC.CountingMeasure`. Tools used by several
  results live in the infrastructure files.
* **Names.** Mathlib's naming conventions. Paper symbols keep their letters: `J`, `Psi` (`Ψ`),
  `FSeq.P`, `Qf`, `Qs`, `Rs`, `Lam` (`Λ`), `Yh` (`Y`).
* **Numbering, spelling, line length.** Equations are cited by the paper's numbers, e.g. (2.5)
  or (6.1); prose uses the paper's (American) spelling; lines are at most 100 characters.
* **Proof dependencies and other interfaces.** The main proof terms use the numbered results.
  Six reflexivity lemmas used in simplification can disappear from the resulting terms.
  `Audit.visibilityGraph` and `Audit.isVisibleClique_iff_isClique` give an additional interface
  for working with visible cliques as graph cliques.

## 4. Declaration map

| Paper | Lean declaration | File |
|---|---|---|
| §1 defs: see, blocker, island | `Sees`, `exists_blocker_of_not_sees`, `IsIsland`, `IsVisibleClique` | `Basic.lean` |
| §1: islands inherit visibility; island of island | `IsIsland.sees_iff`, `IsIsland.trans`, `IsIsland.inter_convex` | `Basic.lean` |
| §2: the family `𝓕_{k,M}`, closed under islands | `InF`, `InF.island` | `Basic.lean` |
| §2.1 separating coordinate; consecutive blocks are islands | `exists_injOn_lin`, `exists_split`, `slab` | `Counting.lean` |
| §2.2 island bound | `island_bound` | `Counting.lean` |
| §2.2 pair bound (`K = k − 3`) | `pair_bound` | `Counting.lean` |
| §2.2 Ω(n²) collinear triples | `quadratic_triples`, `card_blocked_le_collinearTriples` | `Counting.lean` |
| §2.1 affine maps preserve visibility, islands, `𝓕` | `BtwEquivOn`, `inF_map_affineEquiv`, `exists_affineEquiv_fst` | `Projective.lean` |
| §2.3 `J(x,y) = (1/x, y/x)` | `J_lineMap` (θ-formula), `btwEquivOn_J` | `Projective.lean` |
| §2.3 `Ψ_d(x,y) = (x/(x+d), y/(x+d))` | `psi_eq`, `btwEquivOn_Psi` | `Projective.lean` |
| Thm 1 ⇐ Thm 2 (induction on ℓ) | `bigLineBigClique_of_island`, `bigLineBigClique_of_forall_island` | `Reduction.lean` |
| Cor 3 ⇐ Thm 2 | `commonNeighborhood_of_island` | `Reduction.lean` |
| Thm 2 ⇔ `𝓕_{k,M}` bounded | `islandConclusion_iff_bounded` | `Reduction.lean` |
| §3.1 empirical measures, atoms, nonatomic part | `empirical`, `empiricalPM`, `nonatomicPart`, `PurelyAtomic`, `Atomless`, `InSupport`, `FSeq` | `Measures.lean` |
| §3.1 counting Portmanteau, Prokhorov subsequences | `countIn`, `eventually_lt_countIn_of_isOpen`, `eventually_countIn_lt_of_isClosed`, `exists_subseq_tendsto_empiricalPM`, `tendsto_empiricalPM_comp`, `toReal_le_of_subset` | `Empirical.lean` |
| §6.2, §7 counting measures: affine invariance of (6.1), finite ⇒ mass `≤ D`, lines have mass `≤ D`, `T`-th point normalization, iterated doubling | `CountingMeasure`, `ellipse`, `Doubling.map`, `mass_le_of_finite`, `line_finite_and_mass_le`, `exists_radius`, `Doubling.mass_le_iterBound` | `Measures.lean`, `CountingMeasure.lean` |
| Lemma 4 (dyadic distances) | `dyadic_distances` | `DyadicDistances.lean`, steps in `DyadicDistances/` |
| Lemma 5 (mass on a line) | `mass_on_line`, `mass_on_line_square` | `MassOnLine.lean`, steps in `MassOnLine/` |
| Lemma 6 (planar atom) | `planar_atom` | `PlanarAtom.lean` |
| Lemma 7 (marginal dichotomy) | `marginal_dichotomy`, `marginal_dichotomy_islands` | `MarginalDichotomy.lean` |
| Prop 8 (three strips) | `three_strips` | `ThreeStrips.lean`, steps in `ThreeStrips/` |
| (4.7) sign identity | `sign_identity` | `ThreeStrips/Concentration.lean` |
| Lemma 9 (atomless block) | `atomless_block` | `AtomlessBlock.lean`, steps in `AtomlessBlock/` |
| Cor 10 (at most one atom) | `at_most_one_atom` | `AtMostOneAtom.lean` |
| Lemma 11 (strip gap) | `support_interval`, `strip_gap` | `StripGap.lean` |
| Lemma 12 (interior support) | `interior_support` | `InteriorSupport.lean` |
| Lemma 13 (counting limit) | `counting_limit_exists`, `counting_limit_doubling_real`, `counting_limit_doubling`; `VagueTendsto`, `VagueTendsto.mass_le_of_isCompact`, `VagueTendsto.mass_le_of_isOpen` | `CountingLimit.lean` |
| Prop 14 (ellipse measure) | `ellipse_measure` | `EllipseMeasure.lean` |
| Lemma 15 (no ellipse measure) | `no_ellipse_measure` (steps: `exists_max_line`, `tendsto_scale`, `no_max_line`) | `NoEllipseMeasure.lean` |
| Thm 2 (island theorem) | `island_theorem` | `Main.lean` |
| Thm 1, Cor 3 | `big_line_big_clique`, `common_neighborhood` | `Main.lean` |
| Thms 1, 2, Cor 3 with Mathlib notions only; visibility graph; sanity examples | `big_line_big_clique_mathlib`, `island_theorem_mathlib`, `common_neighborhood_mathlib`, `visibilityGraph`, `isVisibleClique_iff_isClique` | `Audit.lean` |

**How Lemma 13 is stated.** As in the paper. `integral ξ f = ∑ₚ ξ({p}) f(p)`;
`VagueTendsto ξ η` is convergence of integrals of every continuous compactly supported `f`.
`counting_limit_exists` takes uniformly bounded masses on each compact set and returns a
vaguely convergent subsequence with a locally finite counting limit.
`counting_limit_doubling_real` takes a real constant `D` and, for each fixed ellipse, (6.1) for
all large `n`, and gives (6.1) for every vague limit; a subsequential limit is the limit of the
subsequence, which satisfies the same hypothesis. `counting_limit_doubling` is the same for a
natural number `D`, written with `EventuallyDoubling` and `Doubling`; Proposition 14 uses it.
The "open- and compact-set bounds for vague convergence" used in the paper's proof are
`VagueTendsto.mass_le_of_isCompact` and `VagueTendsto.mass_le_of_isOpen`, proved by testing
against `max 0 (1 - dist(·, S)/ε)`. The existence proof enumerates each `ξₙ` shell by
shell (`enum`: index `(j, k)` is the `k`-th point with `⌊‖p‖⌋ = j`), extracts a subsequence
converging in the compact metrizable product `∏ (Bool × closedBall 0 (j+1))`, and reads the
limit family as a counting measure (`ofFamily`); integrals are finite sums over indices
(`integral_eq_sum_box`).

## 5. What we reuse

### Mathlib

| Need | Mathlib |
|---|---|
| segments, betweenness | `segment`, `openSegment`, `Wbtw`, `Sbtw`, `mem_segment_iff_wbtw`, `Wbtw.swap_left_iff`, `Wbtw.swap_right_iff`, `sbtw_comm` |
| collinearity | `Collinear`, `Collinear.wbtw_or_wbtw_or_wbtw`, `Wbtw.collinear`, `Collinear.mem_affineSpan_of_mem_of_ne`, `line[ℝ, p, q]` (`affineSpan`) |
| convexity, half-planes | `Convex`, `Convex.segment_subset`, `convex_halfSpace_le/gt/lt` |
| affine maps | `AffineEquiv`, `AffineEquiv.wbtw_map_iff`, `AffineMap.lineMap_apply_module` |
| graphs | `SimpleGraph`, `SimpleGraph.IsClique` (`isVisibleClique_iff_isClique`) |
| finite combinatorics | `Finset.card_le_card_of_injOn`, `Finset.exists_subset_card_eq`, `Finset.exists_min_image` |
| weak convergence | `MeasureTheory.ProbabilityMeasure` (weak topology) |
| Portmanteau | `ProbabilityMeasure.le_liminf_measure_open_of_tendsto`, `ProbabilityMeasure.limsup_measure_closed_le_of_tendsto` |
| Prokhorov / compactness | `instance [CompactSpace E] : CompactSpace (ProbabilityMeasure E)` and `isCompact_closure_of_isTightMeasureSet` (`Mathlib/MeasureTheory/Measure/Prokhorov.lean`) |
| extended reals `ℝ̄` | `EReal`, a compact space |
| Cauchy–Schwarz (Prop 8) | `Finset.sum_mul_sq_le_sq_mul_sq` (the AM–GM steps `amgm3`, `amgm4` are proved directly in `ThreeStrips/Concentration.lean`) |
| subsequences | `IsCompact.tendsto_subseq`, `isCompact_univ_pi`, `tendsto_pi_nhds`, `StrictMono.tendsto_atTop` |
| finite sums and counting (Lemmas 13, 15) | `finsum_mem_eq_sum`, `finsum_mem_image`, `Set.ncard_congr`, `Finset.equivFin`, `Set.Infinite.exists_subset_card_eq`, `Nat.sSup_mem`, `Int.exists_least_of_bdd` |
| lines (Lemma 15) | `mem_affineSpan_pair_iff_exists_lineMap_eq`, `LinearEquiv.toAffineEquiv`, `AffineEquiv.constVAdd` |

### Not in Mathlib (built here)

* Visibility, islands, `𝓕_{k,M}`: `Basic.lean`.
* Projective maps `J`, `Ψ_d` as betweenness-preserving bijections of half-planes: there is no
  ready-made "projective transformation of a half-plane preserves segments" API, so
  `BtwEquivOn` packages exactly the property the paper uses. Explicit linear maps of the plane:
  `mat2Equiv`, `diagEquiv` (`Projective.lean`) and `lineEquiv` (sends the `x`-axis onto
  `line[ℝ, p, q]`, `CountingMeasure.lean`).
* Locally finite counting measures and ellipses: `CountingMeasure` (a multiplicity function
  `Pt → ℕ` with finite support on bounded sets) and `ellipse A c ρ` (Euclidean, via an explicit
  quadratic form, since `ℝ × ℝ` carries the sup norm). This avoids building vague convergence of
  Radon measures in general. `mass s` is a `finsum`, so it is the true count whenever
  `s ∩ support` is finite. Local finiteness gives this for bounded sets. For a line,
  `line_finite_and_mass_le` also requires the ellipse-doubling hypothesis.

## 6. Design decisions

* **`ℝ × ℝ` rather than `EuclideanSpace ℝ (Fin 2)`.** The paper works constantly in
  coordinates `(x, y)`, and every notion except ellipses and disks is affine, so the norm is
  irrelevant. Ellipses are defined through `v.1² + v.2² ≤ ρ²`.
* **`Sbtw` for blocking.** Betweenness lemmas in `Mathlib/Analysis/Convex/Between.lean` are
  better developed than those for `openSegment`.
* **Proposition 8 is a uniform finitary statement.** The paper states it for sequences, with
  `Ω(n)` and `o(n²)`; here it is uniform over finite sets in the counterexample family
  `𝓕_{k,M}`, like the paper's own Lemma 4 and Lemma 11 part 2. This makes the interface
  checkable and avoids carrying subsequences through statements. The paper's sequential
  arguments are still used inside the proofs.
* **Weak limits use `ProbabilityMeasure`.** Coordinates that may diverge are recorded in
  `ℝ × EReal` (Lemma 5), matching the paper's `[0,1] × ℝ̄`.
* **`FSeq k M`** bundles a sequence `Pₙ ∈ 𝓕` with `|Pₙ| → ∞`.

## 7. Where the formal proof differs from the paper

The statements follow the paper; the main theorem's statement is that of Theorem 1. Inside the
proofs, the following choices differ from the paper's text. They are the places a reviewer
should compare most carefully.

* **A uniform statement instead of sequences** (Proposition 8). The paper's "for sequences
  with `aᵢ = Ω(n)` and ratios tending to `0`, `e = o(n²)`" becomes "for every positive `c, ε`
  there exist `η > 0` and `N` that work for every member of `𝓕_{k,M}` of size at least `N`".
  The paper's form follows by fixing `ε` and taking `n` large. The guard
  `three_strips_sequential` in `scripts/Guards.lean` proves this. (Lemma 4 and the second part
  of Lemma 11 are already uniform in the paper; only their proofs go through sequences.)
* **Weak limits** are handled through counting forms of the Portmanteau inequalities
  (`Empirical.lean`) and Prokhorov subsequences, rather than general weak-convergence theory.
* **Lemma 4.** A quantitative contrapositive (`exists_dense_window`) replaces the sequential
  `o(n)` argument; only windows `[d, 16d]` are needed. Instead of transporting the island by `J`,
  (2.5) is applied to the same island in the coordinates `J(x, y) = (1/x, y/x)`.
* **Lemma 5.** A fixed strip `|h| ≤ e²` and threshold `e` replace the strip widths `εₙ ↓ 0`
  chosen along the sequence, and a uniform grid of cells replaces intervals with null endpoints
  (`MassOnLine/Limit.lean`).
* **Lemma 6.** An explicit distance estimate (`dist_psi_slope`) replaces the uniform convergence
  of `Ψ_u`; the condition `μ(∂B) = 0` is not needed.
* **Lemma 7.** Instead of a strip of minimal half-width, the proof takes one of half-width less
  than twice the infimum (`exists_good_strip`); the contradiction produces a strip of half the
  width.
* **Proposition 8.** The extremal quotient `Λ` is the least `λ` with a uniform bound
  `e³ ≤ (λ + ε)³ (a₀a₁a₂)²`. Instead of a common line of exactly minimal width, the proof picks
  a width `H` that admits a common line while `H/2` admits none (`exists_good_H`), and derives a
  common line of width `H/2`.
* **Lemma 9.** The Lebesgue density theorem is replaced by an elementary porosity lemma
  (`null_of_porous`), and the triple measures `τ` on `[0,1]³` by a finite count over fine and
  coarse cells of normalized ranks (`exists_good_triple`). Each rational rank `t` is separated
  using good intervals on its left and on its right.
* **Corollary 10.** Ties are broken by perturbing each coordinate by at most `1/(n+1)`. The
  paper assumes the coordinates bounded; the proof does not use this, so `at_most_one_atom` is
  stated without that hypothesis (a slightly stronger statement).
* **Lemma 11.** Ties are broken by a small perturbation that refines the order
  (`exists_refine`). For the first assertion, a subsequential limit with atoms of mass `≥ 1/3`
  at both ends of the gap replaces the limit `(δ_a + δ_b)/2`. The strip is mapped by `Ψ₄` after
  an affine change of coordinates, instead of `Ψ₁(s + 3, t)`; `Ψ₄(s, t)` is the image of
  `Ψ₁(s + 3, t)` under the affine map `(x, y) ↦ (4x - 3, y)`.
* **Lemma 12.** The paper's rotation is replaced by an affine change of coordinates, and the
  null-boundary condition by a subsequential limit.
* **Proposition 14.** The annulus `2E \ E` is covered by cones indexed by the `33` angles
  `jπ/16`, `|j| ≤ 16`. These give the paper's `32` directions, with `j = ±16` the same one;
  this avoids reducing angles modulo `2π`. So `D = 1 + 33A` instead of `1 + 32A`, which is
  enough since only the existence of a doubling constant is used.
* **Lemma 13.** The paper enumerates the points in nested closed disks; the proof uses disjoint
  shells `⌊‖p‖⌋ = j`.
* **Corollary 3.** The clique size, `r ≥ 1` in the paper, is written `r + 1` with `r : ℕ`.

**Small differences in the statements.** None weakens a result.

* *Constants.* `A` in Lemma 11 and `D` in Proposition 14 and Lemma 15 are natural numbers, where
  the paper has real constants. For the existence claims in Lemma 11 and Proposition 14,
  rounding a real bound upward gives the natural-number formulation. For Lemma 15 the real form
  follows since `D ≤ ⌈D⌉` (`no_ellipse_measure_real` in `scripts/Guards.lean`). Lemma 13 is
  proved for a real `D` (`counting_limit_doubling_real`).
* *Lemma 4* is stated for an affine function `x` that is positive and injective on `P`, in place
  of the distance to a line bounding a half-plane that contains `P`; the distance is such a
  function.
* *Affine coordinates* are arbitrary affine maps `Pt →ᵃ[ℝ] ℝ`; the paper's have nonzero linear
  part. This is more general.
* *Rectangles.* "A fixed compact rectangle" is written as a square `[-R, R]²` (Lemmas 5, 6, 7
  and 12).
* *Proposition 8* counts ordered triples `(p₀, p₁, p₂) ∈ A₀ × A₁ × A₂`, which is at least the
  paper's number of triples, and does not assume `rᵢ ≥ 0`.
* *Lemma 13*, second assertion, does not need the bound on masses, and is stated for a limit of
  the whole sequence.
* *Sequences* `Pₙ ∈ 𝓕` have `|Pₙ| → ∞` (`FSeq`), where the paper takes `|Pₙ| = n` along a
  subsequence.

**Not formalized.** The paper's examples and its remarks on earlier work are not used in the
proof and have no Lean counterpart: the diagram of neighbors that are not an island, the earlier
explicit thresholds and special cases, convex layers and edge counts, the infinite example of
Pór and Wood and the counts for its finite stages, the cubic `y = x³` and its three limiting
segments, the questions on cubic and additive structure, and the lattice example showing that
eccentric ellipses are needed.

## 8. Verification

`bash scripts/verify.sh` first builds all three targets. If that build succeeds, it runs the
six remaining stages and reports each result. All seven must pass for a zero exit status.
The BLBC library consists of its root and the modules under `BLBC/`. Challenge and
Solution are separate targets.

1. **Build.** `lake build`.
2. **Source scan.** Occurrences of `sorry`, `admit`, `native_decide`, `implemented_by`,
   `unsafe`, `opaque` and `extern` in the library and Solution are listed, comments
   included. A read error or a match for an axiom declaration or kernel option fails the scan.
3. **Axioms of the main statements.** `#print axioms` of Theorem 1, Theorem 2, Corollary 3 and
   their restatements in `BLBC/Audit.lean` and `Solution.lean`.
4. **Axiom audit and module coverage** (`scripts/AxiomAudit.lean`). The audit starts at
   every recorded declaration of `BLBC` and its imported `BLBC.*` modules, including generated
   declarations. It traces their dependencies through Mathlib and accepts only the axioms
   `propext`, `Classical.choice` and `Quot.sound`. The module list must match `BLBC.lean` and every
   Lean source under `BLBC/`. A file that the root does not import is an error.
5. **Specification guards** (`scripts/Guards.lean`), most of them from an independent review
   of the proof. They are theorems derived from the library's statements, so a statement that is
   weakened by mistake stops them compiling:
   * an island is `P ∩ convexHull W`;
   * Theorem 2 with exactly `M` island points is equivalent to the form with at least `M`;
   * Theorem 1 with a positive threshold;
   * `𝓕_{k,M}` contains no sequence of sets with sizes tending to infinity;
   * the paper's sequential form of Proposition 8 follows from `three_strips`, without going
     through Theorem 1 or Theorem 2;
   * Corollary 10 with the paper's hypothesis that the coordinates are bounded, and Lemma 15
     for a real constant `D`;
   * an infinite set that meets every bounded set in a finite set contains `k` collinear points
     or `ℓ` pairwise visible points (visibility in the infinite set);
   * `three_strips` is used by `atomless_block`, and each main statement uses Proposition 8,
     Lemma 9, Proposition 14 and Lemma 15;
   * the statements of `BLBC/Audit.lean` mention no declaration of this project: every
     directly referenced constant, instances included, must originate in the toolchain or
     Mathlib.
6. **Kernel replay.** Every BLBC library module, including the root, is replayed through
   Lean's kernel from its `.olean` file, one module per process (`scripts/Replay.lean`, the
   toolchain's `leanchecker` adapted to load dependencies with normal module visibility).
   The target includes private declarations. The number of entries supplied to replay must
   match the axiom audit. Lean skips unsafe or partial compiler declarations during logical
   replay. `leanchecker BLBC` selects the same modules but crashes on this toolchain when one
   process replays more than one module.
7. **Independent kernel.** The dependency closure of the three statements of `BLBC/Audit.lean`
   is exported and checked by `nanoda`, which accepts only the three standard axioms.

For comparison with the paper, see `Challenge.lean`. The corresponding proofs are in
`Solution.lean`. The examples in `BLBC/Audit.lean` check that blocking and non-collinearity
really occur. The separate `scripts/verify-palomar.sh` uses Comparator to check agreement
of all three pairs of statements and to replay the exported proofs.

