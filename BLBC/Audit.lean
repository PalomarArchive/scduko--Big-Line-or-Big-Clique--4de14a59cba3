/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.Main

@[expose] public section

/-!
# Audit: the main results in Mathlib's own vocabulary

Paper reference: §1, Theorems 1 and 2 (`thm:main`, `thm:island`) and Corollary 3
(`cor:common-neighborhood`).

This file is for reviewers. It restates Theorem 1, Theorem 2 and Corollary 3 of the paper using
only Mathlib notions (`Finset (ℝ × ℝ)`, `Collinear`, `openSegment`, `Convex`), with no definition
from this project, and derives each from the project's theorem. To trust the formalization it
suffices to read the statements below, check that they say what the paper says, and check
`#print axioms` (only `propext`, `Classical.choice`, `Quot.sound`).

The plane is `ℝ × ℝ`. All notions used are affine (collinearity, open segments, convexity), so
the choice of norm on `ℝ × ℝ` plays no role.

Paper wording (§1): "Two distinct points of `P` see one another if the open segment joining them
contains no point of `P`." Theorem 1: "For all positive integers `k, ℓ` there is an `N(k, ℓ)`
such that every finite set of at least `N(k, ℓ)` points in the real plane contains `k` collinear
points or `ℓ` pairwise visible points." (The statements below hold for all natural numbers.)

The first section connects the project's definitions to Mathlib: `sees_iff` unfolds `Sees`, and
`isVisibleClique_iff_isClique` identifies visible cliques with cliques of the visibility graph
`visibilityGraph P` (a `SimpleGraph`). The last section checks on small examples that the notions
are not degenerate: a point can block two others, and three points need not be collinear. (If
blocking were impossible, or every set collinear, Theorem 1 would be trivial.)
-/

open Set

namespace BLBC.Audit

/-- For distinct `p, q`, strict betweenness (used in the project) is membership in the open
segment (used in the paper). -/
theorem sbtw_iff_mem_openSegment {p q r : ℝ × ℝ} (hpq : p ≠ q) :
    Sbtw ℝ p r q ↔ r ∈ openSegment ℝ p q := by
  rw [sbtw_iff_mem_image_Ioo_and_ne, openSegment_eq_image_lineMap]
  simp [hpq]

/-- The project's visibility relation, unfolded: `p, q` are distinct and no point of `P` lies on
the open segment joining them. -/
theorem sees_iff (P : Finset (ℝ × ℝ)) (p q : ℝ × ℝ) :
    Sees P p q ↔ p ≠ q ∧ ∀ r ∈ P, r ∉ openSegment ℝ p q := by
  unfold Sees
  constructor
  · rintro ⟨hpq, h⟩
    exact ⟨hpq, fun r hr hro => h r hr ((sbtw_iff_mem_openSegment hpq).mpr hro)⟩
  · rintro ⟨hpq, h⟩
    exact ⟨hpq, fun r hr hb => h r hr ((sbtw_iff_mem_openSegment hpq).mp hb)⟩

/-- The visibility graph of `P` (on the ambient type; vertices outside `P` are isolated). -/
def visibilityGraph (P : Finset Pt) : SimpleGraph Pt where
  Adj p q := p ∈ P ∧ q ∈ P ∧ Sees P p q
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

/-- A visible clique is a clique of the visibility graph (Mathlib's `SimpleGraph.IsClique`). -/
theorem isVisibleClique_iff_isClique (P S : Finset Pt) :
    IsVisibleClique P S ↔ S ⊆ P ∧ (visibilityGraph P).IsClique (S : Set Pt) := by
  constructor
  · rintro ⟨hS, h⟩
    exact ⟨hS, fun a ha b hb hab => ⟨hS ha, hS hb, h ha hb hab⟩⟩
  · rintro ⟨hS, h⟩
    exact ⟨hS, fun a ha b hb hab => (h ha hb hab).2.2⟩

/-! ### The main results -/

/-- **Theorem 1** (Big Line or Big Clique), in Mathlib's vocabulary: for all `k, ℓ` there is
`N` such that every finite set `P ⊆ ℝ²` of at least `N` points contains `k` collinear points,
or `ℓ` points no two of which have a point of `P` on the open segment joining them. -/
theorem big_line_big_clique_mathlib (k ℓ : ℕ) :
    ∃ N : ℕ, ∀ P : Finset (ℝ × ℝ), N ≤ P.card →
      (∃ S ⊆ P, S.card = k ∧ Collinear ℝ (S : Set (ℝ × ℝ))) ∨
      (∃ S ⊆ P, S.card = ℓ ∧
        ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ r ∈ P, r ∉ openSegment ℝ p q) := by
  obtain ⟨N, hN⟩ := big_line_big_clique k ℓ
  refine ⟨N, fun P hP => ?_⟩
  rcases hN P hP with h | ⟨S, ⟨hSP, hS⟩, hcard⟩
  · exact Or.inl h
  · exact Or.inr ⟨S, hSP, hcard, fun p hp q hq hpq => ((sees_iff P p q).mp (hS hp hq hpq)).2⟩

/-- **Theorem 2** (island theorem), in Mathlib's vocabulary: for `k ≥ 4` and `M ≥ 1`, every
sufficiently large finite set `P ⊆ ℝ²` with no `k` collinear points has an island
`W = P ∩ C` (`C` convex) of size `M` and a point `p ∈ P \ W` that sees every point of `W`. -/
theorem island_theorem_mathlib {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) :
    ∃ N : ℕ, ∀ P : Finset (ℝ × ℝ), N ≤ P.card →
      (∀ S ⊆ P, S.card = k → ¬ Collinear ℝ (S : Set (ℝ × ℝ))) →
      ∃ W ⊆ P, (∃ C : Set (ℝ × ℝ), Convex ℝ C ∧ (W : Set (ℝ × ℝ)) = (P : Set (ℝ × ℝ)) ∩ C) ∧
        W.card = M ∧ ∃ p ∈ P, p ∉ W ∧ ∀ q ∈ W, ∀ r ∈ P, r ∉ openSegment ℝ p q := by
  obtain ⟨N, hN⟩ := island_theorem hk hM
  refine ⟨N, fun P hP hcol => ?_⟩
  obtain ⟨W, p, ⟨hWP, hC⟩, hWc, hp, hpW, hsee⟩ := hN P hP hcol
  exact ⟨W, hWP, hC, hWc, p, hp, hpW, fun q hq => ((sees_iff P p q).mp (hsee q hq)).2⟩

/-- **Corollary 3** (common neighborhood), in Mathlib's vocabulary, for `r + 1 ≥ 1`: every
sufficiently large finite set `P ⊆ ℝ²` with no `k` collinear points contains `r + 1` pairwise
visible points and an `M`-point island `W = P ∩ C`, disjoint from them, every point of which is
visible from each of them. -/
theorem common_neighborhood_mathlib {k : ℕ} (hk : 4 ≤ k) (r M : ℕ) (hM : 1 ≤ M) :
    ∃ N : ℕ, ∀ P : Finset (ℝ × ℝ), N ≤ P.card →
      (∀ S ⊆ P, S.card = k → ¬ Collinear ℝ (S : Set (ℝ × ℝ))) →
      ∃ S ⊆ P, ∃ W ⊆ P, S.card = r + 1 ∧
        (∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ x ∈ P, x ∉ openSegment ℝ p q) ∧
        (∃ C : Set (ℝ × ℝ), Convex ℝ C ∧ (W : Set (ℝ × ℝ)) = (P : Set (ℝ × ℝ)) ∩ C) ∧
        W.card = M ∧ Disjoint S W ∧
        ∀ s ∈ S, ∀ q ∈ W, s ≠ q ∧ ∀ x ∈ P, x ∉ openSegment ℝ s q := by
  obtain ⟨N, hN⟩ := common_neighborhood hk r M hM
  refine ⟨N, fun P hP hcol => ?_⟩
  obtain ⟨S, W, ⟨hSP, hS⟩, hSc, ⟨hWP, hC⟩, hWc, hdisj, hsee⟩ := hN P hP hcol
  refine ⟨S, hSP, W, hWP, hSc, fun p hp q hq hpq => ((sees_iff P p q).mp (hS hp hq hpq)).2,
    hC, hWc, hdisj, fun s hs q hq => (sees_iff P s q).mp (hsee s hs q hq)⟩

/-! ### The notions are not degenerate -/

/-- On the line `y = 0`, the point `(1, 0)` blocks `(0, 0)` from `(2, 0)`. -/
example : ¬ Sees {(0, 0), (1, 0), (2, 0)} ((0 : ℝ), (0 : ℝ)) (2, 0) := by
  rw [sees_iff]
  rintro ⟨-, h⟩
  refine h (1, 0) (by simp) ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  ext <;> norm_num

/-- Adjacent points on a line see each other. -/
example : Sees {(0, 0), (1, 0), (2, 0)} ((0 : ℝ), (0 : ℝ)) (1, 0) := by
  rw [sees_iff]
  refine ⟨by simp, fun r hr ⟨a, b, ha, hb, hab, hr'⟩ => ?_⟩
  have h1 := congrArg Prod.fst hr'
  simp only [Prod.smul_mk, Prod.fst_add, smul_eq_mul, mul_zero, mul_one, zero_add] at h1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl <;> simp at h1 <;> linarith

/-- The three vertices of a triangle are not collinear. -/
example : ¬ Collinear ℝ ({(0, 0), (1, 0), (0, 1)} : Set (ℝ × ℝ)) := by
  rw [collinear_iff_of_mem (p₀ := ((0 : ℝ), (0 : ℝ))) (by simp)]
  rintro ⟨v, hv⟩
  obtain ⟨a, ha⟩ := hv (1, 0) (by simp)
  obtain ⟨b, hb⟩ := hv (0, 1) (by simp)
  have ha1 : (1 : ℝ) = a * v.1 := by simpa using congrArg Prod.fst ha
  have ha2 : (0 : ℝ) = a * v.2 := by simpa using congrArg Prod.snd ha
  have hb2 : (1 : ℝ) = b * v.2 := by simpa using congrArg Prod.snd hb
  have hv2 : v.2 = 0 := by
    rcases mul_eq_zero.mp ha2.symm with h | h
    · rw [h, zero_mul] at ha1; exact absurd ha1 one_ne_zero
    · exact h
  rw [hv2, mul_zero] at hb2
  exact one_ne_zero hb2

/-- Three points on a line are collinear. -/
example : Collinear ℝ ({(0, 0), (1, 0), (2, 0)} : Set (ℝ × ℝ)) := by
  rw [collinear_iff_of_mem (p₀ := ((0 : ℝ), (0 : ℝ))) (by simp)]
  refine ⟨(1, 0), fun p hp => ?_⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨2, by ext <;> simp⟩

end BLBC.Audit
