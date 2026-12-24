/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.Counting

@[expose] public section

/-!
# Lemma 5 (mass on a line): the finite count

Paper reference: §3.2, proof of Lemma 5.

The proof of Lemma 5 compares two counts of blocked pairs `(p, q)` with `p` a point just above a
thin strip `|h| ≤ t` about the line and `q` in islands `W_j` of the strip:
* the island bound gives at least `∑_j ⌊|W_j|/M⌋` blocked partners `q` for every such `p`;
* a blocker `r` of `(p, q)` either lies above the strip, and then among the chosen points `T`
  (they are the lowest points above the strip), or inside it, and then within horizontal distance
  `τ` of `q`. In both cases the pair bound leaves at most `k - 3` choices of the third point.

`blocked_pairs_bound` is this finite inequality; the limit argument is in
`MassOnLine/Limit.lean`.
-/

open Set

namespace BLBC

open scoped Classical

namespace MassOnLine


/-- A lowest `m`-element subset of `W` for a real function `f` (ties broken arbitrarily). -/
theorem exists_lowest (W : Finset Pt) (f : Pt → ℝ) {m : ℕ} (hm : m ≤ W.card) :
    ∃ S ⊆ W, S.card = m ∧ ∀ a ∈ S, ∀ b ∈ W, b ∉ S → f a ≤ f b := by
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
    · intro a ha b hbW hbS
      have hbS' : b ∉ S := fun h => hbS (Finset.mem_insert_of_mem h)
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hmin b (Finset.mem_sdiff.mpr ⟨hbW, hbS'⟩)
      · exact hS a ha b hbW hbS'

/-- Values of an affine function along a segment. -/
theorem affine_lineMap (h : Pt →ᵃ[ℝ] ℝ) (q p : Pt) (θ : ℝ) :
    h (AffineMap.lineMap q p θ) = h q + θ * (h p - h q) := by
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply]
  simp only [vsub_eq_sub, smul_eq_mul, vadd_eq_add]
  ring

theorem lineMap_fst (q p : Pt) (θ : ℝ) :
    (AffineMap.lineMap q p θ : Pt).1 = q.1 + θ * (p.1 - q.1) := by
  rw [AffineMap.lineMap_apply]
  simp only [vsub_eq_sub, vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
  ring

/-- A strictly-between point, parametrised from the first endpoint. -/
theorem sbtw_exists_param {p r q : Pt} (hs : Sbtw ℝ p r q) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ r = AffineMap.lineMap p q θ := by
  obtain ⟨⟨θ, ⟨h0, h1⟩, hr⟩, hrp, hrq⟩ := hs
  refine ⟨θ, lt_of_le_of_ne h0 ?_, lt_of_le_of_ne h1 ?_, hr.symm⟩
  · rintro rfl; apply hrp; rw [← hr]; simp
  · rintro rfl; apply hrq; rw [← hr]; simp

/-- In a strictly-between configuration the third point lies on the line through the other
two. -/
theorem sbtw_right_mem_line {p r q : Pt} (hs : Sbtw ℝ p r q) : q ∈ line[ℝ, p, r] :=
  hs.wbtw.collinear.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hs.left_ne

theorem sbtw_left_mem_line {p r q : Pt} (hs : Sbtw ℝ p r q) : p ∈ line[ℝ, q, r] :=
  sbtw_right_mem_line hs.symm

/-- Pairs with a prescribed first point and blocker: the free endpoint ranges over points of the
line through the two prescribed points, so there are at most `k - 3` of them. -/
theorem card_fiber_le {k : ℕ} {P : Finset Pt} (hP : NoKCollinear k P) {a b : Pt} (ha : a ∈ P)
    (hb : b ∈ P) (hab : a ≠ b) (X : Finset (Pt × Pt)) (g : Pt × Pt → Pt)
    (hX : ∀ x ∈ X, g x ∈ P ∧ g x ≠ a ∧ g x ≠ b ∧ g x ∈ line[ℝ, a, b])
    (hinj : Set.InjOn g X) : X.card ≤ k - 3 := by
  refine le_trans ?_ (pair_bound hP ha hb hab)
  refine Finset.card_le_card_of_injOn g (fun x hx => ?_) hinj
  obtain ⟨h1, h2, h3, h4⟩ := hX x hx
  simp only [Finset.coe_filter, mem_ofPred_eq]
  exact ⟨h1, h2, h3, h4⟩

/-- **The blocked-pair count of Lemma 5.** `T` consists of points above the strip `|h| ≤ t`,
closed downwards (every point of `P` above the strip and lower than a point of `T` is in `T`);
the `W j` are disjoint islands in the strip, and `V j` contains every point of the strip within
horizontal distance `τ` of `W j`. Then the points of `T` above level `s` have few blocked
partners in the islands. -/
theorem blocked_pairs_bound {k M : ℕ} {P : Finset Pt} (hP : InF k M P) (h : Pt →ᵃ[ℝ] ℝ)
    {s t τ : ℝ} (hts : t < s) (hτ : 2 * t ≤ τ * (s - t))
    (hx : ∀ p ∈ P, p.1 ∈ Icc (0 : ℝ) 1)
    {T : Finset Pt} (hTP : T ⊆ P)
    (hTdown : ∀ p ∈ T, ∀ r ∈ P, t < h r → h r < h p → r ∈ T)
    (J : Finset ℕ) (W V : ℕ → Finset Pt) (hW : ∀ j ∈ J, IsIsland P (W j))
    (hWdisj : (J : Set ℕ).PairwiseDisjoint W)
    (hWh : ∀ j ∈ J, ∀ q ∈ W j, |h q| ≤ t)
    (hWV : ∀ j ∈ J, ∀ q ∈ W j, ∀ r ∈ P, |h r| ≤ t → |r.1 - q.1| ≤ τ → r ∈ V j) :
    (T.filter (fun p => s < h p)).card * ∑ j ∈ J, (W j).card / M ≤
      (k - 3) * (T.card * T.card) + (k - 3) * ∑ j ∈ J, (W j).card * (V j).card := by
  set T' := T.filter (fun p => s < h p) with hT'def
  set Wall := J.biUnion W with hWall
  set BP := (T' ×ˢ Wall).filter (fun x => ¬ Sees P x.1 x.2) with hBP
  have hWP : ∀ j ∈ J, W j ⊆ P := fun j hj => (hW j hj).1
  have memT' : ∀ p ∈ T', p ∈ T ∧ s < h p := fun p hp => Finset.mem_filter.mp hp
  have memWall : ∀ q ∈ Wall, ∃ j ∈ J, q ∈ W j := fun q hq => Finset.mem_biUnion.mp hq
  have notW : ∀ p ∈ T', ∀ j ∈ J, p ∉ W j := by
    intro p hp j hj hpW
    have h1 := hWh j hj p hpW
    have h2 := (memT' p hp).2
    have := le_abs_self (h p)
    linarith
  -- lower bound: the island bound for each `p ∈ T'`
  have hlow : T'.card * ∑ j ∈ J, (W j).card / M ≤ BP.card := by
    have hp : ∀ p ∈ T', ∑ j ∈ J, (W j).card / M ≤ (Wall.filter (fun q => ¬ Sees P p q)).card := by
      intro p hp
      rw [hWall, Finset.filter_biUnion, Finset.card_biUnion]
      · refine Finset.sum_le_sum (fun j hj => ?_)
        exact island_bound hP (hW j hj) (hTP (memT' p hp).1) (notW p hp j hj)
      · intro i hi j hj hij
        exact Finset.disjoint_filter_filter (hWdisj hi hj hij)
    calc T'.card * ∑ j ∈ J, (W j).card / M = ∑ _p ∈ T', ∑ j ∈ J, (W j).card / M := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ T', (Wall.filter (fun q => ¬ Sees P p q)).card := Finset.sum_le_sum hp
      _ = BP.card := by
          rw [hBP, Finset.card_filter, Finset.sum_product]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [Finset.card_filter]
  -- blockers
  have hne : ∀ x ∈ BP, x.1 ≠ x.2 := by
    intro x hx he
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
    obtain ⟨j, hj, hq⟩ := memWall x.2 hx2
    exact notW x.1 hx1 j hj (he ▸ hq)
  have hbl : ∀ x ∈ BP, ∃ r ∈ P, Sbtw ℝ x.1 r x.2 :=
    fun x hx => exists_blocker_of_not_sees (hne x hx) (Finset.mem_filter.mp hx).2
  let blk : Pt × Pt → Pt := fun x =>
    if hb : ∃ r ∈ P, Sbtw ℝ x.1 r x.2 then hb.choose else x.1
  have hblk : ∀ x ∈ BP, blk x ∈ P ∧ Sbtw ℝ x.1 (blk x) x.2 := by
    intro x hx
    have := (hbl x hx).choose_spec
    simp only [blk, dite_eq_left_of_eq_true (eq_true (hbl x hx))]
    exact this
  -- data of a blocked pair
  have hdata : ∀ x ∈ BP, x.1 ∈ T ∧ s < h x.1 ∧ x.1 ∈ P ∧ x.2 ∈ P ∧ |h x.2| ≤ t ∧
      ∃ j ∈ J, x.2 ∈ W j := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
    obtain ⟨j, hj, hq⟩ := memWall x.2 hx2
    exact ⟨(memT' _ hx1).1, (memT' _ hx1).2, hTP (memT' _ hx1).1, hWP j hj hq, hWh j hj _ hq,
      j, hj, hq⟩
  -- the height of a blocker
  have hheight : ∀ x ∈ BP, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      h (blk x) = h x.2 + θ * (h x.1 - h x.2) ∧ (blk x).1 = x.2.1 + θ * (x.1.1 - x.2.1) := by
    intro x hx
    obtain ⟨θ, h0, h1, hr⟩ := sbtw_exists_param (hblk x hx).2.symm
    exact ⟨θ, h0, h1, by rw [hr, affine_lineMap], by rw [hr, lineMap_fst]⟩
  set BPA := BP.filter (fun x => t < h (blk x)) with hBPA
  set BPB := BP.filter (fun x => ¬ t < h (blk x)) with hBPB
  have hsplit : BP.card = BPA.card + BPB.card := (Finset.card_filter_add_card_filter_not _).symm
  -- blockers above the strip lie in `T`
  have hA : BPA.card ≤ (k - 3) * (T.card * T.card) := by
    let FA : Pt × Pt → Pt × Pt := fun x => (x.1, blk x)
    have himg : BPA.image FA ⊆ T ×ˢ T := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hxBP, hxt⟩ := Finset.mem_filter.mp hx
      obtain ⟨h1T, h1s, -, -, h2t, -⟩ := hdata x hxBP
      obtain ⟨θ, h0, h1, hh, -⟩ := hheight x hxBP
      refine Finset.mem_product.mpr ⟨h1T, hTdown x.1 h1T _ (hblk x hxBP).1 hxt ?_⟩
      have : h x.2 ≤ t := (le_abs_self _).trans h2t
      rw [hh]
      nlinarith
    calc BPA.card ≤ (k - 3) * (BPA.image FA).card := by
          refine Finset.card_le_mul_card_image _ _ (fun y hy => ?_)
          obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hy
          have hx₀BP := (Finset.mem_filter.mp hx₀).1
          refine card_fiber_le hP.1 (hdata x₀ hx₀BP).2.2.1 (hblk x₀ hx₀BP).1
            (hblk x₀ hx₀BP).2.left_ne _ Prod.snd (fun x hx => ?_) ?_
          · obtain ⟨hxA, hxe⟩ := Finset.mem_filter.mp hx
            have hxBP := (Finset.mem_filter.mp hxA).1
            have e1 : x.1 = x₀.1 := (Prod.ext_iff.mp hxe).1
            have e2 : blk x = blk x₀ := (Prod.ext_iff.mp hxe).2
            have hs := (hblk x hxBP).2
            refine ⟨(hdata x hxBP).2.2.2.1, ?_, ?_, ?_⟩
            · rw [← e1]; exact fun h' => hne x hxBP h'.symm
            · rw [← e2]; exact hs.ne_right.symm
            · rw [← e1, ← e2]; exact sbtw_right_mem_line hs
          · intro x hx x' hx' he
            have e1 : x.1 = x₀.1 := (Prod.ext_iff.mp (Finset.mem_filter.mp hx).2).1
            have e1' : x'.1 = x₀.1 := (Prod.ext_iff.mp (Finset.mem_filter.mp hx').2).1
            exact Prod.ext (e1.trans e1'.symm) he
      _ ≤ (k - 3) * (T.card * T.card) := by
          rw [← Finset.card_product]
          exact Nat.mul_le_mul_left _ (Finset.card_le_card himg)
  -- blockers inside the strip are close to `q`
  have hB : BPB.card ≤ (k - 3) * ∑ j ∈ J, (W j).card * (V j).card := by
    let FB : Pt × Pt → Pt × Pt := fun x => (x.2, blk x)
    have himg : BPB.image FB ⊆ J.biUnion (fun j => W j ×ˢ V j) := by
      intro y hy
      obtain ⟨x, hxm, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hxBP, hxt⟩ := Finset.mem_filter.mp hxm
      obtain ⟨-, h1s, h1P, -, h2t, j, hj, hq⟩ := hdata x hxBP
      obtain ⟨θ, h0, h1, hh, hfst⟩ := hheight x hxBP
      refine Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_product.mpr ⟨hq, ?_⟩⟩
      have hq1 := abs_le.mp h2t
      have hgap : s - t ≤ h x.1 - h x.2 := by linarith
      have hpos : 0 < s - t := by linarith
      have hht : h (blk x) ≤ t := not_lt.mp hxt
      refine hWV j hj x.2 hq _ (hblk x hxBP).1 ?_ ?_
      · rw [abs_le]; constructor
        · rw [hh]; nlinarith
        · exact hht
      · -- `θ ≤ τ` from `θ (h p - h q) ≤ 2t ≤ τ (s - t)`
        have hθ : θ * (s - t) ≤ τ * (s - t) := by
          have : θ * (h x.1 - h x.2) ≤ 2 * t := by rw [hh] at hht; linarith
          nlinarith
        have hθτ : θ ≤ τ := le_of_mul_le_mul_right hθ hpos
        have hx1 := hx _ h1P
        have hx2 := hx _ (hWP j hj hq)
        have hd : |x.1.1 - x.2.1| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [hx1.1, hx1.2, hx2.1, hx2.2]
        rw [hfst, add_sub_cancel_left, abs_mul, abs_of_pos h0]
        calc θ * |x.1.1 - x.2.1| ≤ θ * 1 := by gcongr
          _ ≤ τ := by linarith
    calc BPB.card ≤ (k - 3) * (BPB.image FB).card := by
          refine Finset.card_le_mul_card_image _ _ (fun y hy => ?_)
          obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hy
          have hx₀BP := (Finset.mem_filter.mp hx₀).1
          refine card_fiber_le hP.1 (hdata x₀ hx₀BP).2.2.2.1 (hblk x₀ hx₀BP).1
            (hblk x₀ hx₀BP).2.ne_right.symm _ Prod.fst (fun x hx => ?_) ?_
          · obtain ⟨hxB, hxe⟩ := Finset.mem_filter.mp hx
            have hxBP := (Finset.mem_filter.mp hxB).1
            have e1 : x.2 = x₀.2 := (Prod.ext_iff.mp hxe).1
            have e2 : blk x = blk x₀ := (Prod.ext_iff.mp hxe).2
            have hs := (hblk x hxBP).2
            refine ⟨(hdata x hxBP).2.2.1, ?_, ?_, ?_⟩
            · rw [← e1]; exact hne x hxBP
            · rw [← e2]; exact hs.left_ne
            · rw [← e1, ← e2]; exact sbtw_left_mem_line hs
          · intro x hx x' hx' he
            have e1 : x.2 = x₀.2 := (Prod.ext_iff.mp (Finset.mem_filter.mp hx).2).1
            have e1' : x'.2 = x₀.2 := (Prod.ext_iff.mp (Finset.mem_filter.mp hx').2).1
            exact Prod.ext he (e1.trans e1'.symm)
      _ ≤ (k - 3) * ∑ j ∈ J, (W j).card * (V j).card := by
          refine Nat.mul_le_mul_left _ ((Finset.card_le_card himg).trans ?_)
          refine Finset.card_biUnion_le.trans (le_of_eq ?_)
          exact Finset.sum_congr rfl (fun j _ => Finset.card_product _ _)
  calc T'.card * ∑ j ∈ J, (W j).card / M ≤ BP.card := hlow
    _ = BPA.card + BPB.card := hsplit
    _ ≤ _ := Nat.add_le_add hA hB

/-- `⌊n / M⌋ ≥ n / M - 1` in the reals. -/
theorem nat_div_ge (n M : ℕ) (hM : 1 ≤ M) : (n : ℝ) / M - 1 ≤ ((n / M : ℕ) : ℝ) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 := Nat.div_add_mod n M
  have h2 := Nat.mod_lt n (show 0 < M by omega)
  have : (n : ℝ) = M * (n / M : ℕ) + (n % M : ℕ) := by exact_mod_cast h1.symm
  have h3 : ((n % M : ℕ) : ℝ) < M := by exact_mod_cast h2
  rw [div_sub_one hM'.ne', div_le_iff₀ hM', this]
  nlinarith

set_option maxHeartbeats 1000000 in
/-- The finite contradiction in the proof of Lemma 5: the numerical outcome of the limit argument at
one large `n`: the islands `{|h| < t, x ∈ (i/N, (i+1)/N)}` (`i ∈ J`) are heavy, their horizontal
`τ`-neighborhoods in the strip are light, many points lie above level `t₀ ≥ t`, few lie in the band
`t < h ≤ s`. This is impossible. -/
theorem mass_on_line_finite {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) {P : Finset Pt}
    (hP : InF k M P) (hx : ∀ p ∈ P, p.1 ∈ Icc (0 : ℝ) 1) (h : Pt →ᵃ[ℝ] ℝ)
    {t s τ t₀ δ η a : ℝ} {N : ℕ} (hN : 0 < N) (J : Finset ℕ) (c : ℕ → ℝ)
    (hts : t < s) (hτ2 : 2 * t ≤ τ * (s - t)) (htt₀ : t ≤ t₀)
    (hδpos : 0 < δ) (hapos : 0 < a) (hδa : δ ≤ a / (64 * k * M))
    (hη1 : η ≤ δ / 16) (hη2 : J.card * η ≤ a / 16) (hc : a / 2 ≤ ∑ i ∈ J, c i)
    (hn1 : 4 < δ * P.card) (hn2 : 8 * M * ((J.card : ℝ) + 1) < a * P.card)
    (e1 : δ * P.card < (P.filter (fun p => t₀ < h p)).card)
    (e2 : ∀ i ∈ J, (c i - η) * P.card < (P.filter (fun p => (-t < h p ∧ h p < t) ∧
      (i : ℝ) / N < p.1 ∧ p.1 < ((i : ℝ) + 1) / N)).card)
    (e3 : ∀ i ∈ J, ((P.filter (fun p => |h p| ≤ t ∧ (i : ℝ) / N - τ ≤ p.1 ∧
      p.1 ≤ ((i : ℝ) + 1) / N + τ)).card : ℝ) < δ * a / (128 * k * M) * P.card)
    (e4 : ((P.filter (fun p => t < h p ∧ h p ≤ s)).card : ℝ) < (δ / 8 + 2 * η) * P.card) :
    False := by
  set nP : ℝ := (P.card : ℝ) with hnP
  have hnPpos : 0 < nP := by
    by_contra h0
    push Not at h0
    nlinarith
  set K : ℝ := (k : ℝ) with hK
  have hKpos : 0 < K := by rw [hK]; exact_mod_cast (show 0 < k by omega)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set ζ := δ * a / (128 * K * M) with hζ
  set α : ℕ → ℝ := fun i => (i : ℝ) / N with hα
  set β : ℕ → ℝ := fun i => ((i : ℝ) + 1) / N with hβ
  -- the lowest points above the strip
  set U := P.filter (fun p => t < h p) with hU
  have hcountG : (P.filter (fun p => t₀ < h p)).card ≤ U.card := by
    refine Finset.card_le_card (fun p hp => ?_)
    simp only [hU, Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, lt_of_le_of_lt htt₀ hp.2⟩
  set m₀ := ⌊δ * nP⌋₊ with hm₀
  have hm₀U : m₀ ≤ U.card := by
    have h1 : (m₀ : ℝ) ≤ δ * nP := Nat.floor_le (by positivity)
    have h2 : δ * nP < U.card := lt_of_lt_of_le e1 (by exact_mod_cast hcountG)
    exact_mod_cast (h1.trans h2.le)
  obtain ⟨T, hTU, hTcard, hTmin⟩ := exists_lowest U h hm₀U
  have hTP : T ⊆ P := hTU.trans (Finset.filter_subset _ _)
  have hTdown : ∀ p ∈ T, ∀ r ∈ P, t < h r → h r < h p → r ∈ T := by
    intro p hp r hr htr hrp
    by_contra hrT
    have := hTmin p hp r (Finset.mem_filter.mpr ⟨hr, htr⟩) hrT
    linarith
  -- the islands in the strip
  set C : ℕ → Set Pt := fun i => h ⁻¹' Icc (-t) t ∩ fstA ⁻¹' Ico (α i) (β i) with hC
  have hCconv : ∀ i, Convex ℝ (C i) := fun i =>
    ((convex_Icc _ _).affine_preimage h).inter ((convex_Ico _ _).affine_preimage fstA)
  set W : ℕ → Finset Pt := fun i => P.filter (· ∈ C i) with hW
  set V : ℕ → Finset Pt := fun i =>
    P.filter (fun p => |h p| ≤ t ∧ α i - τ ≤ p.1 ∧ p.1 ≤ β i + τ) with hV
  have hmemW : ∀ i p, p ∈ W i ↔ p ∈ P ∧ (-t ≤ h p ∧ h p ≤ t) ∧ (α i ≤ p.1 ∧ p.1 < β i) := by
    intro i p
    simp only [hW, hC, Finset.mem_filter, mem_inter_iff, mem_preimage, mem_Icc, mem_Ico,
      fstA_apply]
  have hWisl : ∀ i ∈ J, IsIsland P (W i) := fun i _ => (isIsland_self P).inter_convex (hCconv i)
  have hWdisj : (J : Set ℕ).PairwiseDisjoint W := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr (fun p hpi hpj => hij ?_)
    have h1 := ((hmemW i p).mp hpi).2.2
    have h2 := ((hmemW j p).mp hpj).2.2
    simp only [hα, hβ] at h1 h2
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exfalso
      have : ((i : ℝ) + 1) / N ≤ (j : ℝ) / N := by
        rw [div_le_div_iff_of_pos_right hNpos]; exact_mod_cast hlt
      linarith [h1.2, h2.1]
    · exact heq
    · exfalso
      have : ((j : ℝ) + 1) / N ≤ (i : ℝ) / N := by
        rw [div_le_div_iff_of_pos_right hNpos]; exact_mod_cast hgt
      linarith [h2.2, h1.1]
  have hWh : ∀ i ∈ J, ∀ q ∈ W i, |h q| ≤ t := fun i _ q hq =>
    abs_le.mpr ((hmemW i q).mp hq).2.1
  have hWV : ∀ i ∈ J, ∀ q ∈ W i, ∀ r ∈ P, |h r| ≤ t → |r.1 - q.1| ≤ τ → r ∈ V i := by
    intro i _ q hq r hr hrt hrq
    have hq' := ((hmemW i q).mp hq).2.2
    have := abs_le.mp hrq
    exact Finset.mem_filter.mpr ⟨hr, hrt, by linarith [hq'.1], by linarith [hq'.2]⟩
  have key := blocked_pairs_bound hP h hts hτ2 hx hTP hTdown J W V hWisl hWdisj hWh hWV
  -- estimates
  set T' := T.filter (fun p => s < h p) with hT'
  set mid := P.filter (fun p => t < h p ∧ h p ≤ s) with hmid
  have hTle : (T.card : ℝ) ≤ δ * nP := by rw [hTcard]; exact Nat.floor_le (by positivity)
  have hTgt : δ * nP - 1 < T.card := by rw [hTcard]; exact Nat.sub_one_lt_floor _
  have hTsplit : T.card ≤ T'.card + mid.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := T) (fun p => s < h p)]
    refine Nat.add_le_add_left (Finset.card_le_card (fun p hp => ?_)) _
    simp only [Finset.mem_filter] at hp
    have hpU := hTU hp.1
    simp only [hU, Finset.mem_filter] at hpU
    rw [hmid, Finset.mem_filter]
    exact ⟨hpU.1, hpU.2, not_lt.mp hp.2⟩
  have hT' : δ * nP / 2 < T'.card := by
    have : (T.card : ℝ) ≤ T'.card + mid.card := by exact_mod_cast hTsplit
    nlinarith
  -- the islands are heavy
  have hWO : ∀ i ∈ J, (P.filter (fun p => (-t < h p ∧ h p < t) ∧
      (i : ℝ) / N < p.1 ∧ p.1 < ((i : ℝ) + 1) / N)).card ≤ (W i).card := by
    intro i _
    refine Finset.card_le_card (fun p hp => ?_)
    simp only [Finset.mem_filter] at hp
    exact (hmemW i p).mpr ⟨hp.1, ⟨hp.2.1.1.le, hp.2.1.2.le⟩, hp.2.2.1.le, hp.2.2.2⟩
  set sumW := ∑ i ∈ J, ((W i).card : ℝ) with hsumW
  have hsumW_low : (7 * a / 16) * nP ≤ sumW := by
    have h1 : ∑ i ∈ J, (c i - η) * nP ≤ sumW :=
      Finset.sum_le_sum (fun i hi => (e2 i hi).le.trans (by exact_mod_cast hWO i hi))
    have h2 : (a / 2 - J.card * η) * nP ≤ ∑ i ∈ J, (c i - η) * nP := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      gcongr
    nlinarith
  have hsumW_up : sumW ≤ nP := by
    have : ∑ i ∈ J, (W i).card ≤ P.card := by
      rw [← Finset.card_biUnion hWdisj]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun i _ => Finset.filter_subset _ _))
    rw [hsumW, hnP]; exact_mod_cast this
  have hfloor : (a / (4 * M)) * nP ≤ ∑ i ∈ J, (((W i).card / M : ℕ) : ℝ) := by
    have h1 : sumW / M - J.card ≤ ∑ i ∈ J, (((W i).card / M : ℕ) : ℝ) := by
      calc sumW / M - J.card = ∑ i ∈ J, (((W i).card : ℝ) / M - 1) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ _ := Finset.sum_le_sum (fun i _ => nat_div_ge _ _ hM)
    have h2 : (J.card : ℝ) ≤ a * nP / (8 * M) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h3 : (7 * a / 16) * nP / M ≤ sumW / M := by gcongr
    have h4 : (a / (4 * M)) * nP + a * nP / (8 * M) ≤ (7 * a / 16) * nP / M := by
      have e : (a / (4 * M)) * nP + a * nP / (8 * M) = (3 * a / 8) * nP / M := by
        field_simp; ring
      rw [e]
      apply div_le_div_of_nonneg_right _ hMpos.le
      nlinarith
    linarith
  -- the neighborhoods are light
  have hWV_sum : ∑ i ∈ J, ((W i).card : ℝ) * (V i).card ≤ ζ * nP * nP := by
    calc ∑ i ∈ J, ((W i).card : ℝ) * (V i).card ≤ ∑ i ∈ J, ((W i).card : ℝ) * (ζ * nP) :=
          Finset.sum_le_sum (fun i hi => by gcongr; exact (e3 i hi).le)
      _ = sumW * (ζ * nP) := by rw [hsumW, Finset.sum_mul]
      _ ≤ nP * (ζ * nP) := by gcongr
      _ = ζ * nP * nP := by ring
  -- the contradiction
  have hk3 : ((k - 3 : ℕ) : ℝ) ≤ K := by rw [hK]; exact_mod_cast Nat.sub_le k 3
  have keyR : (T'.card : ℝ) * ∑ i ∈ J, (((W i).card / M : ℕ) : ℝ) ≤
      K * (δ * nP * (δ * nP)) + K * (ζ * nP * nP) := by
    have h1 : ((T'.card * ∑ i ∈ J, (W i).card / M : ℕ) : ℝ) ≤
        (((k - 3) * (T.card * T.card) + (k - 3) * ∑ i ∈ J, (W i).card * (V i).card : ℕ) :
          ℝ) := by
      exact_mod_cast key
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sum,
      Nat.cast_sum] at h1
    simp only [Nat.cast_mul] at h1
    have h2 : ((k - 3 : ℕ) : ℝ) * ((T.card : ℝ) * T.card) ≤ K * (δ * nP * (δ * nP)) := by
      have h0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
      have : (T.card : ℝ) * T.card ≤ δ * nP * (δ * nP) := by gcongr
      exact mul_le_mul hk3 this (by positivity) hKpos.le
    have h3 : ((k - 3 : ℕ) : ℝ) * ∑ i ∈ J, ((W i).card : ℝ) * (V i).card ≤
        K * (ζ * nP * nP) :=
      mul_le_mul hk3 hWV_sum (Finset.sum_nonneg (fun _ _ => by positivity)) hKpos.le
    linarith
  have hlow : δ * nP / 2 * ((a / (4 * M)) * nP) ≤
      (T'.card : ℝ) * ∑ i ∈ J, (((W i).card / M : ℕ) : ℝ) :=
    mul_le_mul hT'.le hfloor (by positivity) (Nat.cast_nonneg _)
  have hδK : K * δ ≤ a / (64 * M) := by
    calc K * δ ≤ K * (a / (64 * K * M)) := by gcongr
      _ = a / (64 * M) := by field_simp
  have hζK : K * ζ = δ * a / (128 * M) := by rw [hζ]; field_simp
  have hfin : δ * nP / 2 * ((a / (4 * M)) * nP) ≤
      (δ * nP * nP) * (a / (64 * M)) + (δ * nP * nP) * (a / (128 * M)) := by
    calc δ * nP / 2 * ((a / (4 * M)) * nP) ≤ K * (δ * nP * (δ * nP)) + K * (ζ * nP * nP) :=
          hlow.trans keyR
      _ = (δ * nP * nP) * (K * δ) + nP * nP * (K * ζ) := by ring
      _ ≤ (δ * nP * nP) * (a / (64 * M)) + nP * nP * (δ * a / (128 * M)) := by
          rw [hζK]; gcongr
      _ = (δ * nP * nP) * (a / (64 * M)) + (δ * nP * nP) * (a / (128 * M)) := by ring
  have hpos' : 0 < δ * nP * nP * (a / M) := by positivity
  have e5 : δ * nP / 2 * ((a / (4 * M)) * nP) = (δ * nP * nP * (a / M)) / 8 := by
    field_simp; ring
  have e6 : (δ * nP * nP) * (a / (64 * M)) + (δ * nP * nP) * (a / (128 * M)) =
      (δ * nP * nP * (a / M)) * (3 / 128) := by
    field_simp; ring
  rw [e5, e6] at hfin
  linarith

end MassOnLine

end BLBC
