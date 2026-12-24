/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.Basic

@[expose] public section

/-!
# Affine coordinates, the island bound, and collinear triples

Paper reference: §2.1 (affine coordinates and strips) and §2.2 (counting blocked pairs).

* `exists_injOn_lin`: some linear coordinate `x ↦ x.1 + t x.2` is injective on a finite set.
* `exists_split`: an island splits into an initial block of any size and the rest, both
  islands (consecutive blocks in a separating coordinate). `slab P x α β` is the block
  `α ≤ x ≤ β`.
* `island_bound`: for `P ∈ 𝓕`, an island `W` and `p ∉ W`,
  `⌊|W|/M⌋ ≤ #{q ∈ W : p does not see q}`.
* `pair_bound`: with no `k` collinear points, a pair lies on a line with at most `K = k - 3`
  further points.
* `collinearTriples` (unordered) and `stripTriples` (ordered, one point in each of three sets);
  `quadratic_triples`: every `P ∈ 𝓕` has at least `⌊n/2⌋ ⌊⌈n/2⌉/M⌋` collinear triples.
-/

open Set

namespace BLBC

open scoped Classical

/-! ### Linear coordinates -/

/-- The linear coordinate `p ↦ p.1 + t p.2`. Every non-degenerate affine coordinate is, up to
scaling and translation, of this form or `p ↦ p.2`; these suffice to separate finite sets. -/
def lin (t : ℝ) : Pt →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + t • LinearMap.snd ℝ ℝ ℝ

@[simp] theorem lin_apply (t : ℝ) (p : Pt) : lin t p = p.1 + t * p.2 := by
  simp [lin]

/-- The first coordinate, as an affine map. -/
noncomputable abbrev fstA : Pt →ᵃ[ℝ] ℝ := AffineMap.fst

@[simp] theorem fstA_apply (p : Pt) : fstA p = p.1 := rfl

/-- Paper §2.1: "One can always choose such an `x` by avoiding the finitely many directions
perpendicular to a line through two points of `P`." -/
theorem exists_injOn_lin (P : Finset Pt) : ∃ t : ℝ, Set.InjOn (lin t) P := by
  let bad : Finset ℝ := (P ×ˢ P).image (fun x => -(x.1.1 - x.2.1) / (x.1.2 - x.2.2))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, fun p hp q hq hpq => ?_⟩
  simp only [lin_apply] at hpq
  by_cases h2 : p.2 = q.2
  · have h1 : p.1 = q.1 := by rw [h2] at hpq; linarith
    exact Prod.ext h1 h2
  · exfalso
    apply ht
    refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    have : p.2 - q.2 ≠ 0 := sub_ne_zero.mpr h2
    field_simp
    linarith

/-! ### Splitting an island into consecutive blocks -/

/-- An initial segment of size `m` in the order given by an injective function. -/
theorem exists_initial_segment {W : Finset Pt} {f : Pt → ℝ} (hf : Set.InjOn f W) {m : ℕ}
    (hm : m ≤ W.card) : ∃ S ⊆ W, S.card = m ∧ ∀ a ∈ S, ∀ b ∈ W \ S, f a < f b := by
  induction m with
  | zero => exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ m ih =>
    obtain ⟨S, hSW, hSc, hS⟩ := ih (by omega)
    have hne : (W \ S).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hSW]; omega
    obtain ⟨b₀, hb₀, hmin⟩ := (W \ S).exists_min_image f hne
    have hb₀S : b₀ ∉ S := (Finset.mem_sdiff.mp hb₀).2
    refine ⟨insert b₀ S, Finset.insert_subset (Finset.mem_sdiff.mp hb₀).1 hSW, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hb₀S, hSc]
    · intro a ha b hb
      have hbW := (Finset.mem_sdiff.mp hb).1
      have hbS : b ∉ insert b₀ S := (Finset.mem_sdiff.mp hb).2
      rcases Finset.mem_insert.mp ha with rfl | ha
      · have hb' : b ∈ W \ S :=
          Finset.mem_sdiff.mpr ⟨hbW, fun h => hbS (Finset.mem_insert_of_mem h)⟩
        refine lt_of_le_of_ne (hmin b hb') (fun h => ?_)
        have := hf (Finset.mem_sdiff.mp hb₀).1 hbW h
        exact hbS (this ▸ Finset.mem_insert_self _ _)
      · exact hS a ha b (Finset.mem_sdiff.mpr ⟨hbW, fun h => hbS (Finset.mem_insert_of_mem h)⟩)

/-- Paper §2.1: consecutive blocks in the order by an affine coordinate taking distinct values
are islands. Here: an island `W` splits into an island of any size `m ≤ |W|` (an initial block)
and the complementary island. -/
theorem exists_split {P W : Finset Pt} (hW : IsIsland P W) {f : Pt →ₗ[ℝ] ℝ}
    (hf : Set.InjOn f W) {m : ℕ} (hm : m ≤ W.card) :
    ∃ S ⊆ W, S.card = m ∧ IsIsland P S ∧ IsIsland P (W \ S) := by
  obtain ⟨S, hSW, hSc, hS⟩ := exists_initial_segment hf hm
  refine ⟨S, hSW, hSc, ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using ⟨isIsland_empty P, hW⟩
  obtain ⟨a₀, ha₀, hmax⟩ := S.exists_max_image f hne
  have key : ∀ q ∈ W, q ∈ S ↔ f q ≤ f a₀ := by
    intro q hq
    refine ⟨fun h => hmax q h, fun h => ?_⟩
    by_contra hqS
    have := hS a₀ ha₀ q (Finset.mem_sdiff.mpr ⟨hq, hqS⟩)
    linarith
  have hS_eq : S = W.filter (· ∈ {w | f w ≤ f a₀}) := by
    ext q
    simp only [Finset.mem_filter, mem_ofPred_eq]
    exact ⟨fun h => ⟨hSW h, (key q (hSW h)).mp h⟩, fun h => (key q h.1).mpr h.2⟩
  have hWS_eq : W \ S = W.filter (· ∈ {w | f a₀ < f w}) := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_filter, mem_ofPred_eq]
    constructor
    · rintro ⟨hq, hqS⟩; exact ⟨hq, lt_of_not_ge (fun h => hqS ((key q hq).mpr h))⟩
    · rintro ⟨hq, hlt⟩; exact ⟨hq, fun h => absurd ((key q hq).mp h) (not_le.mpr hlt)⟩
  refine ⟨?_, ?_⟩
  · rw [hS_eq]; exact hW.inter_convex (convex_halfSpace_le f.isLinear _)
  · rw [hWS_eq]; exact hW.inter_convex (convex_halfSpace_gt f.isLinear _)

/-- The slab `{p ∈ P : α ≤ x p ≤ β}`: a consecutive block of `P` in the order by `x`. -/
noncomputable def slab (P : Finset Pt) (x : Pt →ᵃ[ℝ] ℝ) (α β : ℝ) : Finset Pt :=
  P.filter (fun p => α ≤ x p ∧ x p ≤ β)

/-! ### The island bound -/

/-- **Island bound** (paper §2.2, item 1). If `P ∈ 𝓕_{k,M}`, `W` is an island and `p ∈ P \ W`,
then at least `⌊|W|/M⌋` points of `W` are not visible from `p`. -/
theorem island_bound {k M : ℕ} {P : Finset Pt} (hP : InF k M P) {W : Finset Pt}
    (hW : IsIsland P W) {p : Pt} (hp : p ∈ P) (hpW : p ∉ W) :
    W.card / M ≤ (W.filter (fun q => ¬ Sees P p q)).card := by
  obtain ⟨t, ht⟩ := exists_injOn_lin P
  suffices H : ∀ n, ∀ W : Finset Pt, W.card = n → IsIsland P W → p ∉ W →
      W.card / M ≤ (W.filter (fun q => ¬ Sees P p q)).card from H _ W rfl hW hpW
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hWn hW hpW
  rcases Nat.lt_or_ge W.card M with hlt | hge
  · simp [Nat.div_eq_of_lt hlt]
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · simp [hM0]
  obtain ⟨S, hSW, hSc, hS, hWS⟩ :=
    exists_split hW (ht.mono (by exact_mod_cast hW.1)) hge
  obtain ⟨q, hqS, hq⟩ := hP.2 S hS hSc p hp (fun h => hpW (hSW h))
  have hcard : (W \ S).card = W.card - M := by rw [Finset.card_sdiff_of_subset hSW, hSc]
  have hrec := ih (W.card - M) (by omega) (W \ S) hcard hWS
    (fun h => hpW (Finset.sdiff_subset h))
  rw [hcard] at hrec
  have hqn : q ∉ (W \ S).filter (fun q => ¬ Sees P p q) := by
    simp [hqS]
  have hsub : insert q ((W \ S).filter (fun q => ¬ Sees P p q)) ⊆
      W.filter (fun q => ¬ Sees P p q) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_filter.mpr ⟨hSW hqS, hq⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1,
        (Finset.mem_filter.mp hx).2⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hqn] at this
  rw [Nat.div_eq_sub_div hMpos hge]
  omega

/-! ### The pair bound -/

/-- **Pair bound** (paper §2.2, item 2). If no line contains `k` points of `P`, then the line
through two distinct points of `P` contains at most `K = k - 3` further points of `P`. -/
theorem pair_bound {k : ℕ} {P : Finset Pt} (hP : NoKCollinear k P) {p q : Pt} (hp : p ∈ P)
    (hq : q ∈ P) (hpq : p ≠ q) :
    (P.filter (fun r => r ≠ p ∧ r ≠ q ∧ r ∈ line[ℝ, p, q])).card ≤ k - 3 := by
  by_contra hlt
  push Not at hlt
  set T := P.filter (fun r => r ≠ p ∧ r ≠ q ∧ r ∈ line[ℝ, p, q])
  obtain ⟨T', hT'T, hT'c⟩ := Finset.exists_subset_card_eq (show k - 2 ≤ T.card by omega)
  have hpT : p ∉ T' := fun h => ((Finset.mem_filter.mp (hT'T h)).2.1) rfl
  have hqT : q ∉ T' := fun h => ((Finset.mem_filter.mp (hT'T h)).2.2.1) rfl
  have hk : 2 ≤ k := by
    by_contra hk
    have h01 : k ≤ ({p, q} : Finset Pt).card := by rw [Finset.card_pair hpq]; omega
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq h01
    have hsub : S ⊆ P := hS.trans (by simp [Finset.insert_subset_iff, hp, hq])
    exact hP S hsub hSc (collinear_of_subset_line (p := p) (q := q) (by
      intro x hx
      have := hS hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact left_mem_affineSpan_pair ℝ _ _
      · exact right_mem_affineSpan_pair ℝ _ _))
  apply hP (insert p (insert q T'))
  · refine Finset.insert_subset hp (Finset.insert_subset hq ?_)
    exact hT'T.trans (Finset.filter_subset _ _)
  · rw [Finset.card_insert_of_notMem (by simp [hpq, hpT]), Finset.card_insert_of_notMem hqT,
      hT'c]
    omega
  · apply collinear_of_subset_line (p := p) (q := q)
    intro x hx
    simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hx
    rcases hx with rfl | rfl | hx
    · exact left_mem_affineSpan_pair ℝ _ _
    · exact right_mem_affineSpan_pair ℝ _ _
    · exact (Finset.mem_filter.mp (hT'T hx)).2.2.2

/-! ### Collinear subsets -/

/-- A collinear subset of a set without `k` collinear points has fewer than `k` points. -/
theorem card_lt_of_collinear {k : ℕ} {Q S : Finset Pt} (hQ : NoKCollinear k Q) (hSQ : S ⊆ Q)
    (hcol : Collinear ℝ (S : Set Pt)) : S.card < k := by
  by_contra h
  push Not at h
  obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq h
  exact hQ T (hTS.trans hSQ) hTc (hcol.subset (by exact_mod_cast hTS))

/-- The zero set of the "cross product" with `p - q` is the line through `q, p`. -/
theorem mem_line_of_cross {p q z : Pt} (hpq : p ≠ q)
    (h : (z.2 - q.2) * (p.1 - q.1) - (p.2 - q.2) * (z.1 - q.1) = 0) : z ∈ line[ℝ, q, p] := by
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 - q.2 ≠ 0 := sub_ne_zero.mpr (fun e => hpq (Prod.ext h1 e))
    rw [h1, sub_self, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at h
    have hz1 : z.1 = q.1 := by
      rcases h with h | h
      · exact absurd h h2
      · linarith
    have := AffineMap.lineMap_mem_affineSpan_pair ((z.2 - q.2) / (p.2 - q.2)) q p
    convert this using 1
    rw [AffineMap.lineMap_apply_module]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, h1, hz1]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp; ring
  · have h1' : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr h1
    have := AffineMap.lineMap_mem_affineSpan_pair ((z.1 - q.1) / (p.1 - q.1)) q p
    convert this using 1
    rw [AffineMap.lineMap_apply_module]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp
      linear_combination h

/-! ### Collinear triples -/

/-- The collinear triples of `P`, as `3`-element subsets. -/
noncomputable def collinearTriples (P : Finset Pt) : Finset (Finset Pt) :=
  (P.powersetCard 3).filter (fun S => Collinear ℝ (S : Set Pt))

/-- Ordered collinear triples of distinct points with one point in each of `A₁, A₂, A₃` (the
triples counted in Proposition 8). -/
noncomputable def stripTriples (A₁ A₂ A₃ : Finset Pt) : Finset (Pt × Pt × Pt) :=
  (A₁ ×ˢ A₂ ×ˢ A₃).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
    Collinear ℝ ({t.1, t.2.1, t.2.2} : Set Pt))

/-- In a strictly-between configuration, the middle point is the only point of the triple that
is strictly between two others of the triple. ("The extreme points of a triple recover the
pair.") -/
theorem sbtw_middle_unique {a r b x y z : Pt} (h : Sbtw ℝ a r b) (h' : Sbtw ℝ y x z)
    (hy : y = a ∨ y = r ∨ y = b) (hx : x = a ∨ x = r ∨ x = b) (hz : z = a ∨ z = r ∨ z = b) :
    x = r := by
  have hxy : x ≠ y := h'.ne_left
  have hxz : x ≠ z := h'.ne_right
  have hyz : y ≠ z := h'.left_ne_right
  rcases hx with rfl | rfl | rfl
  · -- `x = a`: then `{y, z} = {r, b}`, so `a` is between `r` and `b`.
    exfalso
    have hw : Wbtw ℝ r x b := by
      rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
      all_goals
        first
        | exact absurd rfl hxy
        | exact absurd rfl hxz
        | exact absurd rfl hyz
        | exact h'.wbtw
        | exact wbtw_comm.mp h'.wbtw
    exact h.left_ne ((h.wbtw.swap_left_iff).mp hw)
  · rfl
  · exfalso
    have hw : Wbtw ℝ a x r := by
      rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
      all_goals
        first
        | exact absurd rfl hxy
        | exact absurd rfl hxz
        | exact absurd rfl hyz
        | exact h'.wbtw
        | exact wbtw_comm.mp h'.wbtw
    exact h.ne_right ((h.wbtw.swap_right_iff).mp hw)

/-- Blocked pairs between two disjoint subsets inject into collinear triples
(choose one blocker per pair). -/
theorem card_blocked_le_collinearTriples {P A B : Finset Pt} (hA : A ⊆ P) (hB : B ⊆ P)
    (hAB : Disjoint A B) :
    ((A ×ˢ B).filter (fun x => ¬ Sees P x.1 x.2)).card ≤ (collinearTriples P).card := by
  have hne : ∀ x ∈ (A ×ˢ B).filter (fun x => ¬ Sees P x.1 x.2), x.1 ≠ x.2 := by
    intro x hx h
    have hx := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
    exact Finset.disjoint_left.mp hAB hx.1 (h ▸ hx.2)
  have hbl : ∀ x ∈ (A ×ˢ B).filter (fun x => ¬ Sees P x.1 x.2), ∃ r ∈ P, Sbtw ℝ x.1 r x.2 :=
    fun x hx => exists_blocker_of_not_sees (hne x hx) (Finset.mem_filter.mp hx).2
  let blk : Pt × Pt → Pt := fun x =>
    if h : ∃ r ∈ P, Sbtw ℝ x.1 r x.2 then h.choose else x.1
  have hblk : ∀ x ∈ (A ×ˢ B).filter (fun x => ¬ Sees P x.1 x.2),
      blk x ∈ P ∧ Sbtw ℝ x.1 (blk x) x.2 := by
    intro x hx
    simp only [blk, hbl x hx, ↓reduceDIte]
    exact (hbl x hx).choose_spec
  let F : Pt × Pt → Finset Pt := fun x => {x.1, blk x, x.2}
  apply Finset.card_le_card_of_injOn F
  · intro x hx
    obtain ⟨hrP, hs⟩ := hblk x hx
    have hx' := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
    simp only [collinearTriples, Finset.coe_filter, mem_ofPred_eq, Finset.mem_powersetCard, F]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp [Finset.insert_subset_iff, hA hx'.1, hB hx'.2, hrP]
    · rw [Finset.card_insert_of_notMem, Finset.card_pair hs.ne_right]
      simp [hs.left_ne, hs.left_ne_right]
    · simpa using hs.wbtw.collinear
  · intro x hx x' hx' hF
    obtain ⟨-, hs⟩ := hblk x hx
    obtain ⟨-, hs'⟩ := hblk x' hx'
    have hxA := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
    have hxA' := Finset.mem_product.mp (Finset.mem_filter.mp hx').1
    simp only [F] at hF
    have mem : ∀ u, u ∈ ({x'.1, blk x', x'.2} : Finset Pt) → u = x.1 ∨ u = blk x ∨ u = x.2 := by
      intro u hu; rw [← hF] at hu; simpa using hu
    have hmid : blk x' = blk x :=
      sbtw_middle_unique hs hs' (mem _ (by simp)) (mem _ (by simp)) (mem _ (by simp))
    have h1 : x'.1 = x.1 := by
      rcases mem x'.1 (by simp) with h | h | h
      · exact h
      · exact absurd (h.trans hmid.symm) hs'.left_ne
      · exact absurd (h ▸ hxA.2) (Finset.disjoint_left.mp hAB hxA'.1)
    have h2 : x'.2 = x.2 := by
      rcases mem x'.2 (by simp) with h | h | h
      · exact absurd (h ▸ hxA.1) (Finset.disjoint_right.mp hAB hxA'.2)
      · exact absurd (h.trans hmid.symm) hs'.ne_right.symm
      · exact h
    exact Prod.ext h1.symm h2.symm

/-- Paper §2.2: "Every sufficiently large `P ∈ 𝓕` determines `Ω(n²)` collinear triples."
Split `P` into two nearly equal parts by a line missing `P`; by the island bound each point of
the first part is blocked from at least `⌊|B|/M⌋` points of the second part `B`. -/
theorem quadratic_triples {k M : ℕ} {P : Finset Pt} (hP : InF k M P) :
    (P.card / 2) * ((P.card - P.card / 2) / M) ≤ (collinearTriples P).card := by
  obtain ⟨t, ht⟩ := exists_injOn_lin P
  obtain ⟨A, hAP, hAc, -, hB⟩ :=
    exists_split (isIsland_self P) ht (show P.card / 2 ≤ P.card by omega)
  have hBc : (P \ A).card = P.card - P.card / 2 := by rw [Finset.card_sdiff_of_subset hAP, hAc]
  have hdisj : Disjoint A (P \ A) := Finset.disjoint_sdiff
  refine le_trans ?_ (card_blocked_le_collinearTriples hAP Finset.sdiff_subset hdisj)
  rw [Finset.card_filter, Finset.sum_product, ← hBc, ← hAc]
  rw [show A.card * ((P \ A).card / M) = ∑ _a ∈ A, (P \ A).card / M by simp]
  refine Finset.sum_le_sum (fun a ha => ?_)
  rw [← Finset.card_filter]
  exact island_bound hP hB (hAP ha) (fun h => (Finset.mem_sdiff.mp h).2 ha)

end BLBC
