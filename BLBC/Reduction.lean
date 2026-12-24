/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.Basic

@[expose] public section

/-!
# Theorem 1 and Corollary 3 from Theorem 2

Paper reference: §1, "Proof of Theorem 1 assuming Theorem 2", and Corollary 3
(`cor:common-neighborhood`).

`IslandConclusion k M` is the conclusion of Theorem 2. Both deductions are purely
combinatorial: induction on the clique size, using that visibility inside an island agrees with
visibility in the ambient set (`IsIsland.sees_iff`) and that islands of islands are islands
(`IsIsland.trans`). Theorem 2 enters as a hypothesis; `BLBC/Main.lean` supplies it.
-/

namespace BLBC

/-- Conclusion of Theorem 2 for fixed `k, M`: every sufficiently large set with no `k`
collinear points has an `M`-point island `W` and a point `p ∉ W` seeing all of `W`. -/
def IslandConclusion (k M : ℕ) : Prop :=
  ∃ N : ℕ, ∀ P : Finset Pt, N ≤ P.card → NoKCollinear k P →
    ∃ W : Finset Pt, ∃ p : Pt, IsIsland P W ∧ W.card = M ∧ p ∈ P ∧ p ∉ W ∧ ∀ q ∈ W, Sees P p q

/-- Theorem 2 is equivalent to the family `𝓕_{k,M}` having bounded size. -/
theorem islandConclusion_iff_bounded (k M : ℕ) :
    IslandConclusion k M ↔ ∃ N : ℕ, ∀ P : Finset Pt, InF k M P → P.card < N := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun P hP => ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨W, p, hW, hWc, hp, hpW, hsee⟩ := hN P hlt hP.1
    obtain ⟨q, hq, hnot⟩ := hP.2 W hW hWc p hp hpW
    exact hnot (hsee q hq)
  · rintro ⟨N, hN⟩
    refine ⟨N, fun P hP hno => ?_⟩
    by_contra hcon
    have hF : InF k M P := by
      refine ⟨hno, fun W hW hWc p hp hpW => ?_⟩
      by_contra hall
      push Not at hall
      exact hcon ⟨W, p, hW, hWc, hp, hpW, hall⟩
    exact absurd (hN P hF) (not_lt.mpr hP)

/-- The conclusion of Theorem 1 for fixed `k, ℓ`. -/
def BigLineBigClique (k ℓ : ℕ) : Prop :=
  ∃ N : ℕ, ∀ P : Finset Pt, N ≤ P.card →
    HasKCollinear k P ∨ ∃ S : Finset Pt, IsVisibleClique P S ∧ S.card = ℓ

theorem isVisibleClique_empty (P : Finset Pt) : IsVisibleClique P ∅ :=
  ⟨Finset.empty_subset _, by simp⟩

/-- Adjoining a point that sees every member of a clique. -/
theorem IsVisibleClique.insert {P S : Finset Pt} (hS : IsVisibleClique P S) {p : Pt}
    (hp : p ∈ P) (hsee : ∀ q ∈ S, Sees P p q) : IsVisibleClique P (insert p S) := by
  refine ⟨Finset.insert_subset hp hS.1, ?_⟩
  rw [Finset.coe_insert]
  exact Set.pairwise_insert.mpr ⟨hS.2, fun q hq _ => ⟨hsee q hq, (hsee q hq).symm⟩⟩

/-- Theorem 1 for `k ≥ 4`, from Theorem 2, by induction on `ℓ` (paper §1). -/
theorem bigLineBigClique_of_island {k : ℕ} (hI : ∀ M, 1 ≤ M → IslandConclusion k M) :
    ∀ ℓ, BigLineBigClique k ℓ := by
  intro ℓ
  induction ℓ with
  | zero => exact ⟨0, fun P _ => Or.inr ⟨∅, isVisibleClique_empty P, rfl⟩⟩
  | succ ℓ ih =>
    obtain ⟨N', hN'⟩ := ih
    obtain ⟨N, hN⟩ := hI (max N' 1) (le_max_right _ _)
    refine ⟨N, fun P hP => ?_⟩
    by_cases hc : HasKCollinear k P
    · exact Or.inl hc
    right
    obtain ⟨W, p, hW, hWc, hp, hpW, hsee⟩ := hN P hP ((noKCollinear_iff_not k P).mpr hc)
    rcases hN' W (by rw [hWc]; exact le_max_left _ _) with hcol | ⟨S, hS, hSc⟩
    · exact absurd (hcol.mono hW.1) hc
    have hSP : IsVisibleClique P S := (hW.isVisibleClique_iff hS.1).mp hS
    have hpS : p ∉ S := fun h => hpW (hS.1 h)
    refine ⟨insert p S, hSP.insert hp (fun q hq => hsee q (hS.1 hq)), ?_⟩
    rw [Finset.card_insert_of_notMem hpS, hSc]

/-- Theorem 1, assuming Theorem 2 for all `k ≥ 4`.
For `k < 4` we use `k' = 4`, since four collinear points contain `k` collinear points. -/
theorem bigLineBigClique_of_forall_island (hI : ∀ k M, 4 ≤ k → 1 ≤ M → IslandConclusion k M)
    (k ℓ : ℕ) : BigLineBigClique k ℓ := by
  obtain ⟨N, hN⟩ := bigLineBigClique_of_island (hI (max k 4) · (le_max_right _ _)) ℓ
  exact ⟨N, fun P hP => (hN P hP).imp_left (fun h => h.of_le (le_max_left _ _))⟩

/-- Corollary 3, assuming Theorem 2: for `r ≥ 1`, every
sufficiently large set with no `k` collinear points contains an `r`-clique whose common
neighborhood contains an `M`-point island. We index by `r + 1` to avoid the hypothesis
`r ≥ 1`. -/
theorem commonNeighborhood_of_island {k : ℕ} (hI : ∀ M, 1 ≤ M → IslandConclusion k M) :
    ∀ r M, 1 ≤ M → ∃ N : ℕ, ∀ P : Finset Pt, N ≤ P.card → NoKCollinear k P →
      ∃ S W : Finset Pt, IsVisibleClique P S ∧ S.card = r + 1 ∧ IsIsland P W ∧ W.card = M ∧
        Disjoint S W ∧ ∀ s ∈ S, ∀ q ∈ W, Sees P s q := by
  intro r
  induction r with
  | zero =>
    intro M hM
    obtain ⟨N, hN⟩ := hI M hM
    refine ⟨N, fun P hP hno => ?_⟩
    obtain ⟨W, p, hW, hWc, hp, hpW, hsee⟩ := hN P hP hno
    refine ⟨{p}, W, ⟨by simpa using hp, by simp⟩, rfl, hW, hWc,
      Finset.disjoint_singleton_left.mpr hpW, ?_⟩
    simpa using hsee
  | succ r ih =>
    intro M hM
    obtain ⟨N', hN'⟩ := ih M hM
    obtain ⟨N, hN⟩ := hI (max N' 1) (le_max_right _ _)
    refine ⟨N, fun P hP hno => ?_⟩
    obtain ⟨W', p, hW', hW'c, hp, hpW', hsee⟩ := hN P hP hno
    obtain ⟨S, W, hS, hSc, hW, hWc, hdisj, hSW⟩ :=
      hN' W' (by rw [hW'c]; exact le_max_left _ _) (hno.mono hW'.1)
    have hSP : IsVisibleClique P S := (hW'.isVisibleClique_iff hS.1).mp hS
    have hpS : p ∉ S := fun h => hpW' (hS.1 h)
    have hpW : p ∉ W := fun h => hpW' (hW.1 h)
    refine ⟨insert p S, W, hSP.insert hp (fun q hq => hsee q (hS.1 hq)), ?_, hW'.trans hW, hWc,
      ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hpS, hSc]
    · exact Finset.disjoint_insert_left.mpr ⟨hpW, hdisj⟩
    · intro s hs q hq
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact hsee q (hW.1 hq)
      · exact (hW'.sees_iff (hS.1 hs) (hW.1 hq)).mp (hSW s hs q hq)

end BLBC
