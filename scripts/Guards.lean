/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC
meta import Lean

-- The dependency checks follow proof bodies through the entire BLBC library.
-- Keep this list in sync with the imports in BLBC.lean.
import all BLBC.Basic
import all BLBC.Counting
import all BLBC.Projective
import all BLBC.Reduction
import all BLBC.Measures
import all BLBC.Empirical
import all BLBC.CountingMeasure
import all BLBC.DyadicDistances.Coords
import all BLBC.DyadicDistances.Separated
import all BLBC.DyadicDistances.Forward
import all BLBC.DyadicDistances
import all BLBC.MassOnLine.Finite
import all BLBC.MassOnLine.Limit
import all BLBC.MassOnLine
import all BLBC.PlanarAtom
import all BLBC.MarginalDichotomy
import all BLBC.ThreeStrips.Concentration
import all BLBC.ThreeStrips.Config
import all BLBC.ThreeStrips.Narrowing
import all BLBC.ThreeStrips.Atoms
import all BLBC.ThreeStrips
import all BLBC.AtomlessBlock.Ranks
import all BLBC.AtomlessBlock.Measure
import all BLBC.AtomlessBlock.Sequence
import all BLBC.AtomlessBlock
import all BLBC.AtMostOneAtom
import all BLBC.StripGap
import all BLBC.InteriorSupport
import all BLBC.CountingLimit
import all BLBC.EllipseMeasure
import all BLBC.NoEllipseMeasure
import all BLBC.Main
import all BLBC.Audit

public section

/-!
# Specification guards

Usage: `lake env lean scripts/Guards.lean` (see `scripts/verify.sh`).

Consequences of the main statements that must keep holding when the library is refactored. They
are tests, not part of the library, and most come from an independent review of the proof.
If a statement in the library is weakened or changed by mistake, one of these stops compiling.

* `hull_form`: an island is `P ∩ convexHull W`.
* `large_island_iff`: Theorem 2 with an island of exactly `M` points is equivalent to the form
  with at least `M` points (cut the island by a generic coordinate).
* `positive_threshold`: Theorem 1 with a positive threshold and cliques of at least `ℓ` points.
* `no_unbounded_sequence`: by Theorem 2 there is no sequence in `𝓕_{k,M}` with sizes tending to
  infinity, so `FSeq k M` is only ever used under a contradiction hypothesis.
* `three_strips_sequential`: the paper's sequential form of Proposition 8 follows from the
  uniform form `three_strips`. The check below confirms that this does not go through
  Theorem 1 or Theorem 2.
* `at_most_one_atom_bounded`: Corollary 10 with the paper's hypothesis that the coordinates are
  bounded, which the library's statement omits.
* `no_ellipse_measure_real`: Lemma 15 for a real constant `D`, as in the paper; the library's
  statement takes a natural number.
* `locally_finite_dichotomy`: an infinite set meeting every bounded set in a finite set
  contains `k` collinear points or `ℓ` pairwise visible points, where visibility is tested
  against every point of the infinite set. (The theorem says nothing about arbitrary infinite
  sets.)

The checks at the end of the file also confirm that the guards use only the three standard
axioms, that Proposition 8 feeds Lemma 9 and all four key results feed each main statement, and
that the statements of `BLBC/Audit.lean` mention no declaration of this project.
-/

open BLBC Filter Set
open scoped Topology Classical

namespace BLBC.Guards

theorem hull_form (P W : Finset Pt) :
    IsIsland P W ↔ (W : Set Pt) = (P : Set Pt) ∩ convexHull ℝ (W : Set Pt) := by
  constructor
  · rintro ⟨h, C, hc, e⟩
    refine Set.Subset.antisymm (fun w hw => ⟨h hw, subset_convexHull ℝ (W : Set Pt) hw⟩) ?_
    have hwc : (W : Set Pt) ⊆ C := fun w hw => ((Set.ext_iff.mp e w).mp hw).2
    intro w hw
    exact (Set.ext_iff.mp e w).mpr ⟨hw.1, convexHull_min hwc hc hw.2⟩
  · intro e
    refine ⟨?_, _, convex_convexHull ℝ (W : Set Pt), e⟩
    intro w hw
    exact ((Set.ext_iff.mp e w).mp hw).1

theorem large_island_iff (k M : ℕ) :
    IslandConclusion k M ↔
    ∃ N : ℕ, ∀ P : Finset Pt, N ≤ P.card → NoKCollinear k P →
      ∃ W : Finset Pt, ∃ p : Pt, IsIsland P W ∧ M ≤ W.card ∧ p ∈ P ∧
        p ∉ W ∧ ∀ q ∈ W, Sees P p q := by
  constructor
  · rintro ⟨N, h⟩
    refine ⟨N, fun P hP hn => ?_⟩
    obtain ⟨W, p, hW, hM, hp, ho, hq⟩ := h P hP hn
    exact ⟨W, p, hW, hM.ge, hp, ho, hq⟩
  · rintro ⟨N, h⟩
    refine ⟨N, fun P hP hn => ?_⟩
    obtain ⟨W, p, hW, hM, hp, ho, hq⟩ := h P hP hn
    obtain ⟨t, ht⟩ := exists_injOn_lin W
    obtain ⟨V, hV, he, hI, -⟩ := exists_split hW ht hM
    exact ⟨V, p, hI, he, hp, fun hmem => ho (hV hmem), fun q hmem => hq q (hV hmem)⟩

theorem positive_threshold (k l : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ P : Finset Pt, N ≤ P.card →
      HasKCollinear k P ∨ ∃ S : Finset Pt, IsVisibleClique P S ∧ l ≤ S.card := by
  obtain ⟨N, h⟩ := big_line_big_clique k l
  refine ⟨N + 1, Nat.succ_pos _, fun P hP => ?_⟩
  rcases h P (by omega) with hc | ⟨S, hS, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨S, hS, he.ge⟩

theorem no_unbounded_sequence {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) :
    IsEmpty (FSeq k M) := by
  obtain ⟨N, hN⟩ := (islandConclusion_iff_bounded k M).mp (island_theorem hk hM)
  refine ⟨fun S => ?_⟩
  obtain ⟨i, hi⟩ := (S.card_tendsto.eventually_ge_atTop N).exists
  exact (hN (S.P i) (S.inF i)).not_ge hi

/-- The sequential form of Proposition 8: arbitrary subsets of a common positive density, affine
coordinates that may change with `n`, and all six ratios of a strip width to a gap between
centers tending to zero. -/
theorem three_strips_sequential {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M)
    (S : FSeq k M) (x : ℕ → Pt →ᵃ[ℝ] ℝ) (A : ℕ → Fin 3 → Finset Pt)
    (X r : ℕ → Fin 3 → ℝ) {c : ℝ} (hc : 0 < c)
    (hsub : ∀ n i, A n i ⊆ S.P n)
    (hd : ∀ᶠ n in atTop, ∀ i, c * (S.P n).card ≤ (A n i).card)
    (hs : ∀ n i, ∀ p ∈ A n i, |x n p - X n i| ≤ r n i)
    (hn : ∀ n i j, i ≠ j → X n i ≠ X n j)
    (hsep : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i j, i ≠ j →
      r n i ≤ η * |X n i - X n j|) :
    Tendsto (fun n => ((stripTriples (A n 0) (A n 1) (A n 2)).card : ℝ) /
      ((S.P n).card : ℝ) ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, N, h⟩ := three_strips hk hM c hc (ε / 2) (half_pos hε)
  filter_upwards [hd, hsep η hη, S.card_tendsto.eventually_ge_atTop N] with n hn' hr hN
  have hb := h (S.P n) (S.inF n) hN (x n) (A n) (X n) (r n) (hsub n) hn' (hs n) (hn n) hr
  have hp : (0 : ℝ) < (S.P n).card := by exact_mod_cast (S.nonempty n).card_pos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact lt_of_le_of_lt ((div_le_iff₀ (by positivity)).mpr hb) (by linarith)

/-- Corollary 10 as the paper states it, with all coordinates in a fixed bounded interval. The
library's `at_most_one_atom` does not need that hypothesis. -/
theorem at_most_one_atom_bounded {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) (S : FSeq k M)
    (x : ℕ → Pt →ᵃ[ℝ] ℝ) (R : ℝ) (_hR : ∀ n, ∀ p ∈ S.P n, x n p ∈ Icc (-R) R)
    {ν : MeasureTheory.ProbabilityMeasure ℝ}
    (hlim : Tendsto (fun n => empiricalPM (x n) (S.P n) (S.nonempty n)) atTop (𝓝 ν))
    (a b : ℝ) (ha : 0 < (ν : MeasureTheory.Measure ℝ) {a})
    (hb : 0 < (ν : MeasureTheory.Measure ℝ) {b}) : a = b :=
  at_most_one_atom hk hM S x hlim a b ha hb

/-- Lemma 15 as the paper states it, for a real constant `D`. The library's `no_ellipse_measure`
takes a natural number; a real `D` is at most `⌈D⌉`. -/
theorem no_ellipse_measure_real (D : ℝ) (ξ : CountingMeasure) (hinf : ξ.IsInfinite)
    (hD : ∀ (A : Pt ≃ₗ[ℝ] Pt) (c : Pt),
      (ξ.mass (ellipse A c 2) : ℝ) ≤ D * (1 + ξ.mass (ellipse A c 1))) : False := by
  refine no_ellipse_measure ⌈D⌉₊ ξ hinf fun A c => ?_
  have h : (ξ.mass (ellipse A c 2) : ℝ) ≤ (⌈D⌉₊ : ℝ) * (1 + ξ.mass (ellipse A c 1)) :=
    (hD A c).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil D) (by positivity))
  exact_mod_cast h

/-- The dichotomy holds in any set with arbitrarily large finite convex cuts. Visibility is
tested against every point of the ambient set. -/
theorem finite_cuts (P : Set Pt)
    (cuts : ∀ n : ℕ, ∃ (C : Set Pt) (F : Finset Pt),
      Convex ℝ C ∧ (F : Set Pt) = P ∩ C ∧ n ≤ F.card) (k l : ℕ) :
    (∃ S : Finset Pt, (S : Set Pt) ⊆ P ∧ S.card = k ∧ Collinear ℝ (S : Set Pt)) ∨
    (∃ S : Finset Pt, (S : Set Pt) ⊆ P ∧ S.card = l ∧
      (S : Set Pt).Pairwise (fun p q => ∀ r ∈ P, ¬ Sbtw ℝ p r q)) := by
  obtain ⟨N, hN⟩ := big_line_big_clique k l
  obtain ⟨C, F, hC, hF, hsize⟩ := cuts N
  have mem {p : Pt} (hp : p ∈ F) : p ∈ P ∩ C := (Set.ext_iff.mp hF p).mp hp
  rcases hN F hsize with ⟨S, hS, hk, hl⟩ | ⟨S, hS, hl⟩
  · exact Or.inl ⟨S, fun _ hp => (mem (hS hp)).1, hk, hl⟩
  · refine Or.inr ⟨S, fun _ hp => (mem (hS.1 hp)).1, hl, ?_⟩
    intro p hp q hq hpq r hr hb
    have hrC := hC.segment_subset (mem (hS.1 hp)).2 (mem (hS.1 hq)).2
      (mem_segment_iff_wbtw.mpr hb.wbtw)
    exact (hS.2 hp hq hpq).2 r ((Set.ext_iff.mp hF r).mpr ⟨hr, hrC⟩) hb

/-- Local finiteness on bounded sets suffices to construct the cuts. -/
theorem locally_finite_cuts (P : Set Pt) (hi : P.Infinite)
    (hf : ∀ C : Set Pt, Bornology.IsBounded C → (P ∩ C).Finite) :
    ∀ n : ℕ, ∃ (C : Set Pt) (F : Finset Pt),
      Convex ℝ C ∧ (F : Set Pt) = P ∩ C ∧ n ≤ F.card := by
  intro n
  obtain ⟨S, hS, hc⟩ := hi.exists_subset_card_eq n
  obtain ⟨R, hR⟩ := S.finite_toSet.isBounded.subset_closedBall 0
  have hfin := hf (Metric.closedBall 0 R) Metric.isBounded_closedBall
  refine ⟨_, hfin.toFinset, convex_closedBall (0 : Pt) R, hfin.coe_toFinset, ?_⟩
  rw [← hc]
  exact Finset.card_le_card fun p hp => hfin.mem_toFinset.mpr ⟨hS hp, hR hp⟩

/-- An infinite set meeting every bounded set in a finite set has the dichotomy for all `k`
and `l`. -/
theorem locally_finite_dichotomy (P : Set Pt) (hi : P.Infinite)
    (hf : ∀ C : Set Pt, Bornology.IsBounded C → (P ∩ C).Finite) (k l : ℕ) :
    (∃ S : Finset Pt, (S : Set Pt) ⊆ P ∧ S.card = k ∧ Collinear ℝ (S : Set Pt)) ∨
    (∃ S : Finset Pt, (S : Set Pt) ⊆ P ∧ S.card = l ∧
      (S : Set Pt).Pairwise (fun p q => ∀ r ∈ P, ¬ Sbtw ℝ p r q)) :=
  finite_cuts P (locally_finite_cuts P hi hf) k l

end BLBC.Guards

/-! ### Checks on the guards themselves -/

-- Only the three standard axioms.
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut passed := 0
  let names := env.checked.get.constants.foldStage2 (fun a n _ => a.push n) #[]
  for name in names do
    if (`BLBC.Guards).isPrefixOf name then
      let axs ← collectAxioms name
      for ax in axs do
        unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
          throwError "unexpected axiom {ax} in {name}"
      passed := passed + 1
  for expected in [
      ``BLBC.Guards.hull_form,
      ``BLBC.Guards.large_island_iff,
      ``BLBC.Guards.positive_threshold,
      ``BLBC.Guards.no_unbounded_sequence,
      ``BLBC.Guards.three_strips_sequential,
      ``BLBC.Guards.at_most_one_atom_bounded,
      ``BLBC.Guards.no_ellipse_measure_real,
      ``BLBC.Guards.finite_cuts,
      ``BLBC.Guards.locally_finite_cuts,
      ``BLBC.Guards.locally_finite_dichotomy] do
    unless names.contains expected do throwError "missing specification guard {expected}"
  IO.println s!"PASS {passed} guard declarations, standard axioms only."

-- The sequential form of Proposition 8 uses `three_strips` and neither Theorem 1 nor Theorem 2.
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut todo := [``BLBC.Guards.three_strips_sequential]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if [``BLBC.big_line_big_clique, ``BLBC.island_theorem,
        ``BLBC.Guards.no_unbounded_sequence].contains n then
      throwError "circular dependence on {n}"
    let some c := env.checked.get.find? n | throwError "unknown {n}"
    for d in c.getUsedConstantsAsSet do
      if (`BLBC).isPrefixOf d || (`_private.BLBC).isPrefixOf d then todo := d :: todo
  unless seen.contains ``BLBC.three_strips do throwError "three_strips was bypassed"
  IO.println "PASS sequential Proposition 8 uses three_strips, independently of Theorems 1 and 2."

-- Proposition 8 feeds Lemma 9, and all four key results feed each main statement.
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let reach (root : Name) : NameSet := Id.run do
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      seen := seen.insert n
      if let some c := env.checked.get.find? n then
        for d in c.getUsedConstantsAsSet do
          if (`BLBC).isPrefixOf d || (`_private.BLBC).isPrefixOf d then todo := d :: todo
    return seen
  unless (reach ``BLBC.atomless_block).contains ``BLBC.three_strips do
    throwError "atomless_block does not use three_strips"
  for root in [``BLBC.big_line_big_clique, ``BLBC.island_theorem, ``BLBC.common_neighborhood] do
    let r := reach root
    for key in [``BLBC.three_strips, ``BLBC.atomless_block, ``BLBC.ellipse_measure,
        ``BLBC.no_ellipse_measure] do
      unless r.contains key do throwError "{root} does not use {key}"
  IO.println "PASS three_strips feeds atomless_block; the main statements use Proposition 8, \
    Lemma 9, Proposition 14 and Lemma 15."

-- The statements of `BLBC/Audit.lean` mention no declaration of this project: every constant in
-- them, instances included, is declared in Lean or Mathlib.
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let toolchain ← IO.FS.realPath (← getLibDir (← findSysroot))
  let mathlibInit ← IO.FS.realPath (← findOLean `Mathlib.Init)
  let some mathlib := mathlibInit.parent | throwError "cannot locate the Mathlib module directory"
  let mut checked : NameSet := {}
  let mut count := 0
  for thm in [``BLBC.Audit.big_line_big_clique_mathlib, ``BLBC.Audit.island_theorem_mathlib,
      ``BLBC.Audit.common_neighborhood_mathlib] do
    let some c := env.checked.get.find? thm | throwError "unknown {thm}"
    for d in c.type.getUsedConstantsAsSet do
      let some idx := env.getModuleIdxFor? d | throwError "{d} is not an imported declaration"
      let mod := env.header.moduleNames[idx.toNat]!
      unless checked.contains mod do
        let path ← IO.FS.realPath (← findOLean mod)
        unless toolchain.components.isPrefixOf path.components ||
            mathlib.components.isPrefixOf path.components do
          throwError "{thm} mentions {d} from {mod}, outside Lean and Mathlib ({path})"
        checked := checked.insert mod
      count := count + 1
  IO.println s!"PASS the statements of BLBC/Audit.lean mention only declarations of Lean and \
    Mathlib ({count} constants checked)."
