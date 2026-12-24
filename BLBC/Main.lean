/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.EllipseMeasure
public import BLBC.NoEllipseMeasure
public import BLBC.Reduction

@[expose] public section

/-!
# Theorem 2, Theorem 1 and Corollary 3

Paper reference: §1, Theorems 1 and 2 (`thm:main`, `thm:island`) and Corollary 3
(`cor:common-neighborhood`); §7 ("Completion of the proof").

* `island_theorem` (Theorem 2): for `k ≥ 4` and `M ≥ 1`, every sufficiently large set with no
  `k` collinear points has an `M`-point island `W` and a point `p ∉ W` seeing all of `W`.
  Equivalently, the sets in `𝓕_{k,M}` have bounded size (`islandConclusion_iff_bounded`). If they
  did not, Proposition 14 would give an infinite counting measure satisfying the doubling
  inequality (6.1), which Lemma 15 rules out.
* `big_line_big_clique` (Theorem 1): for all `k, ℓ` there is `N(k, ℓ)` such that every finite
  planar set of at least `N(k, ℓ)` points contains `k` collinear points or `ℓ` pairwise visible
  points. It follows from Theorem 2 by the combinatorial argument in `BLBC/Reduction.lean`.
* `common_neighborhood` (Corollary 3): for `k ≥ 4`, `M ≥ 1` and `r ≥ 0`, a clique of `r + 1`
  points whose common neighborhood contains an `M`-point island.

All three thresholds are existential: no bound on `N` is computed. The statements concern finite
sets only.
-/

open MeasureTheory Set Filter Topology

namespace BLBC

/-- **Theorem 2** (island theorem). For `k ≥ 4` and `M ≥ 1`, every sufficiently large finite
planar set with no `k` collinear points has an `M`-point island `W` and a point `p ∉ W` seeing
all of `W`. -/
theorem island_theorem {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) : IslandConclusion k M := by
  rw [islandConclusion_iff_bounded]
  by_contra hcon
  push Not at hcon
  obtain ⟨D, ξ, hinf, hD⟩ := ellipse_measure hk hM hcon
  exact no_ellipse_measure D ξ hinf hD

/-- **Theorem 1** (Big Line or Big Clique). For all `k, ℓ` there is `N` such that every finite
planar set of at least `N` points contains `k` collinear points or `ℓ` pairwise visible points. -/
theorem big_line_big_clique (k ℓ : ℕ) :
    ∃ N : ℕ, ∀ P : Finset Pt, N ≤ P.card →
      HasKCollinear k P ∨ ∃ S : Finset Pt, IsVisibleClique P S ∧ S.card = ℓ :=
  bigLineBigClique_of_forall_island (fun _ _ hk hM => island_theorem hk hM) k ℓ

/-- **Corollary 3** (common neighborhood). For fixed `k ≥ 4`, `M ≥ 1` and `r ≥ 0`, every
sufficiently large set with no `k` collinear points contains a clique of `r + 1` points whose
common neighborhood contains an `M`-point island of the original set, disjoint from the clique.
(The paper's clique size `r ≥ 1` is `r + 1` here.) -/
theorem common_neighborhood {k : ℕ} (hk : 4 ≤ k) (r M : ℕ) (hM : 1 ≤ M) :
    ∃ N : ℕ, ∀ P : Finset Pt, N ≤ P.card → NoKCollinear k P →
      ∃ S W : Finset Pt, IsVisibleClique P S ∧ S.card = r + 1 ∧ IsIsland P W ∧ W.card = M ∧
        Disjoint S W ∧ ∀ s ∈ S, ∀ q ∈ W, Sees P s q :=
  commonNeighborhood_of_island (fun _ hM => island_theorem hk hM) r M hM

end BLBC
