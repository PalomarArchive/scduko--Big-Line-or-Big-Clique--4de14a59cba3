/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

public section

/-!
# Big Line or Big Clique

Two distinct points of a finite planar set see each other if their open segment contains
no point of that set. An island is the intersection of the set with a convex subset of
the plane. All thresholds below are existential.

These are Theorems 1 and 2 and Corollary 3 of Scott Duke Kominers,
*A Proof of the Big Line or Big Clique Conjecture* (Hexagon 2612.01532v1).
Theorem 1 in the paper takes positive parameters. The statement below also covers zero.
-/

open Set

namespace BLBC.Palomar

/-- For all natural numbers `k` and `ℓ`, every sufficiently large finite point set in
the real plane has `k` collinear points or `ℓ` pairwise visible points. This is Theorem 1
and answers Green's Problem 70. Visibility is tested against the entire ambient set. -/
theorem big_line_big_clique (k ℓ : ℕ) :
    ∃ N : ℕ, ∀ P : Finset (ℝ × ℝ), N ≤ P.card →
      (∃ S ⊆ P, S.card = k ∧ Collinear ℝ (S : Set (ℝ × ℝ))) ∨
      (∃ S ⊆ P, S.card = ℓ ∧
        ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ r ∈ P, r ∉ openSegment ℝ p q) := by
  sorry

/-- For `k ≥ 4` and `M ≥ 1`, every sufficiently large finite planar set with no `k`
collinear points contains an island of exactly `M` points and a point of the set outside
that island that sees all its points (Theorem 2). -/
theorem island_theorem {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) :
    ∃ N : ℕ, ∀ P : Finset (ℝ × ℝ), N ≤ P.card →
      (∀ S ⊆ P, S.card = k → ¬ Collinear ℝ (S : Set (ℝ × ℝ))) →
      ∃ W ⊆ P, (∃ C : Set (ℝ × ℝ), Convex ℝ C ∧ (W : Set (ℝ × ℝ)) = (P : Set (ℝ × ℝ)) ∩ C) ∧
        W.card = M ∧ ∃ p ∈ P, p ∉ W ∧ ∀ q ∈ W, ∀ r ∈ P, r ∉ openSegment ℝ p q := by
  sorry

/-- Under the hypotheses of Theorem 2, any prescribed positive number of pairwise
visible points can see the whole island from outside it, with a threshold depending on
that number. Corollary 3 uses a positive clique size, written here as `r + 1`. -/
theorem common_neighborhood {k : ℕ} (hk : 4 ≤ k) (r M : ℕ) (hM : 1 ≤ M) :
    ∃ N : ℕ, ∀ P : Finset (ℝ × ℝ), N ≤ P.card →
      (∀ S ⊆ P, S.card = k → ¬ Collinear ℝ (S : Set (ℝ × ℝ))) →
      ∃ S ⊆ P, ∃ W ⊆ P, S.card = r + 1 ∧
        (∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ x ∈ P, x ∉ openSegment ℝ p q) ∧
        (∃ C : Set (ℝ × ℝ), Convex ℝ C ∧ (W : Set (ℝ × ℝ)) = (P : Set (ℝ × ℝ)) ∩ C) ∧
        W.card = M ∧ Disjoint S W ∧
        ∀ s ∈ S, ∀ q ∈ W, s ≠ q ∧ ∀ x ∈ P, x ∉ openSegment ℝ s q := by
  sorry

end BLBC.Palomar
