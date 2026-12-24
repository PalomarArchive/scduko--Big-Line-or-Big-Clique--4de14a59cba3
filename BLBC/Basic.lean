/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import Mathlib

@[expose] public section

/-!
# Visibility, islands, and the family `𝓕_{k,M}`

Paper reference: §1 (definitions of *see*, *blocker*, *island*) and the beginning of §2 (the
family `𝓕 = 𝓕_{k,M}`).

Design choices:
* Points are `ℝ × ℝ` (`BLBC.Pt`), so coordinates are available directly. All geometric notions
  used (`Sbtw`, `Wbtw`, `segment`, `convexHull`, `Collinear`) are affine and do not depend on the
  (sup) norm of `ℝ × ℝ`. Where Euclidean disks or ellipses are needed the quadratic form is
  written explicitly.
* "`r` blocks `p, q`" is `Sbtw ℝ p r q` (strict betweenness), which for `p ≠ q` is exactly
  membership of `r` in the open segment.
* An *island* of `P` is `W ⊆ P` with `W = P ∩ C` for some convex `C`.
-/

open Set

namespace BLBC

/-- Points of the real plane. -/
abbrev Pt := ℝ × ℝ

/-- The distance on `Pt` (sup norm). -/
theorem dist_pt (p q : Pt) : dist p q = max |p.1 - q.1| |p.2 - q.2| := by
  simp [Prod.dist_eq, Real.dist_eq]

/-! ### Visibility -/

/-- `Sees P p q`: the distinct points `p, q` see each other in `P`, i.e. no point of `P` lies
strictly between them. (Paper: "Two distinct points of `P` see one another if the open segment
joining them contains no point of `P`.") -/
def Sees (P : Finset Pt) (p q : Pt) : Prop :=
  p ≠ q ∧ ∀ r ∈ P, ¬ Sbtw ℝ p r q

theorem Sees.symm {P : Finset Pt} {p q : Pt} (h : Sees P p q) : Sees P q p :=
  ⟨h.1.symm, fun r hr hb => h.2 r hr (sbtw_comm.mp hb)⟩

/-- A blocked pair of distinct points has a blocker in `P`. -/
theorem exists_blocker_of_not_sees {P : Finset Pt} {p q : Pt} (hpq : p ≠ q)
    (h : ¬ Sees P p q) : ∃ r ∈ P, Sbtw ℝ p r q := by
  by_contra h'
  push Not at h'
  exact h ⟨hpq, h'⟩

/-- `S` is a set of pairwise visible points of `P` (a clique of the visibility graph). -/
def IsVisibleClique (P S : Finset Pt) : Prop :=
  S ⊆ P ∧ (S : Set Pt).Pairwise (Sees P)

/-! ### Collinearity -/

/-- `P` contains `k` collinear points. -/
def HasKCollinear (k : ℕ) (P : Finset Pt) : Prop :=
  ∃ S ⊆ P, S.card = k ∧ Collinear ℝ (S : Set Pt)

/-- No line contains `k` points of `P`. -/
def NoKCollinear (k : ℕ) (P : Finset Pt) : Prop :=
  ∀ S ⊆ P, S.card = k → ¬ Collinear ℝ (S : Set Pt)

theorem noKCollinear_iff_not (k : ℕ) (P : Finset Pt) : NoKCollinear k P ↔ ¬ HasKCollinear k P := by
  unfold NoKCollinear HasKCollinear
  constructor
  · rintro h ⟨S, hS, hc, hcol⟩; exact h S hS hc hcol
  · intro h S hS hc hcol; exact h ⟨S, hS, hc, hcol⟩

theorem HasKCollinear.mono {k : ℕ} {P Q : Finset Pt} (h : HasKCollinear k P) (hPQ : P ⊆ Q) :
    HasKCollinear k Q := by
  obtain ⟨S, hS, hc, hcol⟩ := h
  exact ⟨S, hS.trans hPQ, hc, hcol⟩

theorem NoKCollinear.mono {k : ℕ} {P Q : Finset Pt} (h : NoKCollinear k Q) (hPQ : P ⊆ Q) :
    NoKCollinear k P :=
  fun S hS => h S (hS.trans hPQ)

/-- `k` collinear points contain `j ≤ k` collinear points. -/
theorem HasKCollinear.of_le {j k : ℕ} {P : Finset Pt} (h : HasKCollinear k P) (hjk : j ≤ k) :
    HasKCollinear j P := by
  obtain ⟨S, hS, hc, hcol⟩ := h
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (hc ▸ hjk : j ≤ S.card)
  exact ⟨T, hTS.trans hS, hT, hcol.subset (by exact_mod_cast hTS)⟩

/-- Any set contained in a line is collinear. -/
theorem collinear_of_subset_line {s : Set Pt} {p q : Pt} (h : s ⊆ line[ℝ, p, q]) :
    Collinear ℝ s := by
  have : Collinear ℝ (line[ℝ, p, q] : Set Pt) := by
    rw [Collinear, ← direction_affineSpan, AffineSubspace.affineSpan_coe, direction_affineSpan]
    exact collinear_pair ℝ p q
  exact this.subset h

/-! ### Islands -/

/-- `W` is an island of `P`: `W = P ∩ C` for a convex set `C`. -/
def IsIsland (P W : Finset Pt) : Prop :=
  W ⊆ P ∧ ∃ C : Set Pt, Convex ℝ C ∧ (W : Set Pt) = (P : Set Pt) ∩ C

theorem isIsland_self (P : Finset Pt) : IsIsland P P :=
  ⟨subset_rfl, univ, convex_univ, by simp⟩

theorem isIsland_empty (P : Finset Pt) : IsIsland P ∅ :=
  ⟨Finset.empty_subset _, ∅, convex_empty, by simp⟩

/-- Intersecting an island with a convex set gives an island. -/
theorem IsIsland.inter_convex {P W : Finset Pt} (hW : IsIsland P W) {D : Set Pt}
    (hD : Convex ℝ D) [DecidablePred (· ∈ D)] : IsIsland P (W.filter (· ∈ D)) := by
  obtain ⟨hWP, C, hC, hWC⟩ := hW
  refine ⟨(Finset.filter_subset _ _).trans hWP, C ∩ D, hC.inter hD, ?_⟩
  ext x
  simp only [Finset.coe_filter, mem_ofPred_eq, mem_inter_iff, Finset.mem_coe]
  have := Set.ext_iff.mp hWC x
  simp only [Finset.mem_coe, mem_inter_iff] at this
  tauto

/-- An island of an island is an island. -/
theorem IsIsland.trans {P W V : Finset Pt} (hW : IsIsland P W) (hV : IsIsland W V) :
    IsIsland P V := by
  obtain ⟨hWP, C, hC, hWC⟩ := hW
  obtain ⟨hVW, D, hD, hVD⟩ := hV
  refine ⟨hVW.trans hWP, C ∩ D, hC.inter hD, ?_⟩
  rw [hVD, hWC, inter_assoc]

/-- Every blocker of a pair in an island lies in the island. -/
theorem IsIsland.mem_of_sbtw {P W : Finset Pt} (hW : IsIsland P W) {p q r : Pt}
    (hp : p ∈ W) (hq : q ∈ W) (hr : r ∈ P) (h : Wbtw ℝ p r q) : r ∈ W := by
  obtain ⟨-, C, hC, hWC⟩ := hW
  have hpC : p ∈ C := (Set.ext_iff.mp hWC p).mp hp |>.2
  have hqC : q ∈ C := (Set.ext_iff.mp hWC q).mp hq |>.2
  have hrC : r ∈ C := hC.segment_subset hpC hqC (mem_segment_iff_wbtw.mpr h)
  have : r ∈ (W : Set Pt) := by rw [hWC]; exact ⟨hr, hrC⟩
  exact this

/-- Visibility is inherited by islands: the visibility graph of an island is the induced
subgraph. (Paper §1.) -/
theorem IsIsland.sees_iff {P W : Finset Pt} (hW : IsIsland P W) {p q : Pt}
    (hp : p ∈ W) (hq : q ∈ W) : Sees W p q ↔ Sees P p q := by
  constructor
  · rintro ⟨hpq, h⟩
    exact ⟨hpq, fun r hr hb => h r (hW.mem_of_sbtw hp hq hr hb.wbtw) hb⟩
  · rintro ⟨hpq, h⟩
    exact ⟨hpq, fun r hr => h r (hW.1 hr)⟩

theorem IsIsland.isVisibleClique_iff {P W S : Finset Pt} (hW : IsIsland P W) (hSW : S ⊆ W) :
    IsVisibleClique W S ↔ IsVisibleClique P S := by
  constructor
  · rintro ⟨-, h⟩
    exact ⟨hSW.trans hW.1, fun a ha b hb hab => (hW.sees_iff (hSW ha) (hSW hb)).mp (h ha hb hab)⟩
  · rintro ⟨-, h⟩
    exact ⟨hSW, fun a ha b hb hab => (hW.sees_iff (hSW ha) (hSW hb)).mpr (h ha hb hab)⟩

/-! ### The family `𝓕_{k,M}` -/

/-- The family `𝓕_{k,M}` of §2: no `k` collinear points, and no `M`-point island is entirely
seen by a point outside it. -/
def InF (k M : ℕ) (P : Finset Pt) : Prop :=
  NoKCollinear k P ∧
    ∀ W : Finset Pt, IsIsland P W → W.card = M → ∀ p ∈ P, p ∉ W → ∃ q ∈ W, ¬ Sees P p q

/-- `𝓕` is closed under passage to islands. -/
theorem InF.island {k M : ℕ} {P W : Finset Pt} (hP : InF k M P) (hW : IsIsland P W) :
    InF k M W := by
  refine ⟨hP.1.mono hW.1, fun V hV hVc p hp hpV => ?_⟩
  obtain ⟨q, hqV, hq⟩ := hP.2 V (hW.trans hV) hVc p (hW.1 hp) hpV
  refine ⟨q, hqV, fun h => hq ((hW.sees_iff hp (hV.1 hqV)).mp h)⟩

end BLBC
