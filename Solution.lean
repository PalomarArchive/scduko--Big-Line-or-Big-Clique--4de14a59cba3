/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.Audit

public section

/-!
# Proofs of the three statements

Each proof applies the corresponding Mathlib restatement from `BLBC.Audit`.
-/

open Set

namespace BLBC.Palomar

theorem big_line_big_clique (k ℓ : ℕ) :
    ∃ N : ℕ, ∀ P : Finset (ℝ × ℝ), N ≤ P.card →
      (∃ S ⊆ P, S.card = k ∧ Collinear ℝ (S : Set (ℝ × ℝ))) ∨
      (∃ S ⊆ P, S.card = ℓ ∧
        ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ r ∈ P, r ∉ openSegment ℝ p q) :=
  BLBC.Audit.big_line_big_clique_mathlib k ℓ

theorem island_theorem {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) :
    ∃ N : ℕ, ∀ P : Finset (ℝ × ℝ), N ≤ P.card →
      (∀ S ⊆ P, S.card = k → ¬ Collinear ℝ (S : Set (ℝ × ℝ))) →
      ∃ W ⊆ P, (∃ C : Set (ℝ × ℝ), Convex ℝ C ∧ (W : Set (ℝ × ℝ)) = (P : Set (ℝ × ℝ)) ∩ C) ∧
        W.card = M ∧ ∃ p ∈ P, p ∉ W ∧ ∀ q ∈ W, ∀ r ∈ P, r ∉ openSegment ℝ p q :=
  BLBC.Audit.island_theorem_mathlib hk hM

theorem common_neighborhood {k : ℕ} (hk : 4 ≤ k) (r M : ℕ) (hM : 1 ≤ M) :
    ∃ N : ℕ, ∀ P : Finset (ℝ × ℝ), N ≤ P.card →
      (∀ S ⊆ P, S.card = k → ¬ Collinear ℝ (S : Set (ℝ × ℝ))) →
      ∃ S ⊆ P, ∃ W ⊆ P, S.card = r + 1 ∧
        (∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ x ∈ P, x ∉ openSegment ℝ p q) ∧
        (∃ C : Set (ℝ × ℝ), Convex ℝ C ∧ (W : Set (ℝ × ℝ)) = (P : Set (ℝ × ℝ)) ∩ C) ∧
        W.card = M ∧ Disjoint S W ∧
        ∀ s ∈ S, ∀ q ∈ W, s ≠ q ∧ ∀ x ∈ P, x ∉ openSegment ℝ s q :=
  BLBC.Audit.common_neighborhood_mathlib hk r M hM

end BLBC.Palomar
