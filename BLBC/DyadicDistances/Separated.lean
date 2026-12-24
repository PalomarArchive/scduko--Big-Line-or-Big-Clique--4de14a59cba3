/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.DyadicDistances.Coords

@[expose] public section

/-!
# Lemma 4 (dyadic distances): separated intervals

Paper reference: §2.4, proof of Lemma 4, "Separated intervals".

All statements are made for a coordinate system `Coords Q X Y`, so that they apply both in the
coordinates `(x, y)` and in `J(x, y)`. The `o(n)` bookkeeping of the paper is replaced by
explicit bounds: `W` bounds the number of points of `Q` in any window `X ∈ [d, 16 d]`.
* `separated_count`: the double counting of the claim about separated intervals (two
  applications of the island bound, first from `b`, then from the blocker `j`, and the
  interpolation estimate `key_ineq`);
* `separated_arith`: the arithmetic turning it into a contradiction.
-/

open Set

namespace BLBC

open scoped Classical

namespace DyadicDistances


/-! ### Two pieces of real arithmetic -/

/-- The estimate (2.2)–(2.3) of the paper: the second blocker `m` of `a', j` has
`|y_m - y_b| ≍ x_m / x_{a'}`. Here `u = y_{a'} - y_b`, `v = y_j - y_b`, `w = y_m - y_b` and `g`
is the gap. -/
theorem key_ineq {xj xm xa' xa g u v w t : ℝ} (hxj : 0 < xj) (hja : xj < xa') (haa : xa' < xa)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hxm : xm = (1 - t) * xa' + t * xj) (h12 : 12 * xj ≤ xm)
    (hg : 0 < g) (hu1 : g ≤ |u|) (hu2 : |u| ≤ 3 * g) (hv : |v| * xa ≤ xj * (3 * g))
    (hw : w = (1 - t) * u + t * v) :
    g * xm ≤ 2 * |w| * xa' ∧ |w| * xa' ≤ 4 * g * xm := by
  have h1t : (0:ℝ) ≤ 1 - t := by linarith
  have hlow : (1 - t) * |u| - t * |v| ≤ |w| := by
    have := abs_sub_abs_le_abs_sub ((1 - t) * u) (-(t * v))
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht0] at this
    have e : (1 - t) * u - -(t * v) = w := by rw [hw]; ring
    rw [e] at this; exact this
  have hup : |w| ≤ (1 - t) * |u| + t * |v| := by
    rw [hw]
    calc |(1 - t) * u + t * v| ≤ |(1 - t) * u| + |t * v| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht0]
  have hxa' : 0 < xa' := by linarith
  have hxm0 : 0 < xm := by linarith
  have hv0 := abs_nonneg v
  have hv' : |v| * xa' ≤ |v| * xa := mul_le_mul_of_nonneg_left haa.le hv0
  have hs1 : (1 - t) * xa' ≤ xm := by rw [hxm]; nlinarith
  have hs2 : xm - xj ≤ (1 - t) * xa' := by rw [hxm]; nlinarith
  have htv : t * |v| * xa' ≤ |v| * xa' := by nlinarith [mul_nonneg hv0 hxa'.le]
  have h4 : 12 * xj * g ≤ xm * g := mul_le_mul_of_nonneg_right h12 hg.le
  have h5 : xj * (3 * g) * 4 ≤ g * xm := by nlinarith
  constructor
  · have h1 : ((1 - t) * |u| - t * |v|) * xa' ≤ |w| * xa' :=
      mul_le_mul_of_nonneg_right hlow hxa'.le
    have h2 : (1 - t) * xa' * g ≤ (1 - t) * xa' * |u| :=
      mul_le_mul_of_nonneg_left hu1 (mul_nonneg h1t hxa'.le)
    have h3 : (xm - xj) * g ≤ (1 - t) * xa' * g := mul_le_mul_of_nonneg_right hs2 hg.le
    have : 0 < xm * g := mul_pos hxm0 hg
    nlinarith
  · have h1 : |w| * xa' ≤ ((1 - t) * |u| + t * |v|) * xa' :=
      mul_le_mul_of_nonneg_right hup hxa'.le
    have h2 : (1 - t) * xa' * |u| ≤ xm * (3 * g) :=
      mul_le_mul hs1 hu2 (abs_nonneg u) hxm0.le
    nlinarith

/-- The arithmetic of the claim about separated intervals: the two inequalities produced by
`separated_count` (for a suitable `r`) are incompatible with `s ≥ α n`, `W ≤ δ n` and `n` large. -/
theorem separated_arith {K M : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) {α : ℝ} (hα : 0 < α) :
    ∃ δ > 0, ∃ N₀ : ℝ, ∀ n s W : ℕ, N₀ ≤ n → α * n ≤ s → (W : ℝ) ≤ δ * n →
      (∀ r : ℕ, ∃ J : ℕ, s * s ≤ M * (s * (K * J) + n * r * K + s) ∧
        J * r ≤ M * (J * W * K + n * W * K + J)) → False := by
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  set c : ℝ := (K : ℝ) * M with hc
  have hc1 : 1 ≤ c := by nlinarith
  have hc0 : 0 < c := by linarith
  refine ⟨min (α ^ 2 / (8 * c ^ 2)) (α ^ 3 / (32 * c ^ 3)), by positivity,
    max (4 * M / α) (8 * c * (M + 1) / α ^ 2), ?_⟩
  intro n s W hn hs hW H
  have hn1 : 4 * M ≤ α * n := by
    have := (le_max_left _ _).trans hn
    rw [div_le_iff₀ hα] at this; linarith
  have hn2 : 8 * c * (M + 1) ≤ α ^ 2 * n := by
    have := (le_max_right _ _).trans hn
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hn0 : (0:ℝ) < n := by
    have : (0:ℝ) < α * n := by linarith
    exact pos_of_mul_pos_right this hα.le
  have hδ1 : (W:ℝ) ≤ α ^ 2 / (8 * c ^ 2) * n :=
    hW.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn0.le)
  have hδ2 : (W:ℝ) ≤ α ^ 3 / (32 * c ^ 3) * n :=
    hW.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn0.le)
  have hW1 : 8 * c * (c * W) ≤ α ^ 2 * n := by
    have := mul_le_mul_of_nonneg_left hδ1 (by positivity : (0:ℝ) ≤ 8 * c ^ 2)
    rw [show 8 * c ^ 2 * (α ^ 2 / (8 * c ^ 2) * n) = α ^ 2 * n by field_simp] at this
    nlinarith
  have hW2 : 32 * c ^ 3 * W ≤ α ^ 3 * n := by
    have := mul_le_mul_of_nonneg_left hδ2 (by positivity : (0:ℝ) ≤ 32 * c ^ 3)
    rw [show 32 * c ^ 3 * (α ^ 3 / (32 * c ^ 3) * n) = α ^ 3 * n by field_simp] at this
    linarith
  set r := ⌊α ^ 2 * n / (2 * c)⌋₊ with hr
  have hr1 : (r:ℝ) * (2 * c) ≤ α ^ 2 * n := by
    have := Nat.floor_le (by positivity : (0:ℝ) ≤ α ^ 2 * n / (2 * c))
    rw [← hr, le_div_iff₀ (by positivity)] at this; exact this
  have hr2 : α ^ 2 * n < ((r:ℝ) + 1) * (2 * c) := by
    have := Nat.lt_floor_add_one (α ^ 2 * n / (2 * c))
    rw [← hr, div_lt_iff₀ (by positivity)] at this; exact this
  obtain ⟨J, h1, h2⟩ := H r
  have h1' : (s:ℝ) * s ≤ M * (s * (K * J) + n * r * K + s) := by exact_mod_cast h1
  have h2' : (J:ℝ) * r ≤ M * (J * W * K + n * W * K + J) := by exact_mod_cast h2
  have hs0 : (0:ℝ) < s := by nlinarith
  have hJ0 : (0:ℝ) ≤ J := Nat.cast_nonneg J
  have hW0 : (0:ℝ) ≤ W := Nat.cast_nonneg W
  -- step (i): `J ≥ α n / (4 c)`
  have hi1 : 2 * (c * r * n) ≤ (s:ℝ) * s := by
    have := mul_le_mul_of_nonneg_right hr1 hn0.le
    have hsq : (α * n) * (α * n) ≤ (s:ℝ) * s := mul_self_le_mul_self (by positivity) hs
    nlinarith
  have hi2 : (s:ℝ) * s ≤ c * s * J + c * r * n + M * s := by
    have : (M:ℝ) * (s * (K * J) + n * r * K + s) = c * s * J + c * r * n + M * s := by
      rw [hc]; ring
    linarith
  have hi3 : (s:ℝ) ≤ 2 * (c * J + M) := by
    have : (s:ℝ) * s ≤ s * (2 * (c * J + M)) := by linarith
    exact le_of_mul_le_mul_left this hs0
  have hJ : α * n ≤ 4 * c * J := by linarith
  -- step (ii): `8 c J ≤ α n`
  have hii1 : (J:ℝ) * r ≤ c * J * W + c * n * W + M * J := by
    have : (M:ℝ) * (J * W * K + n * W * K + J) = c * J * W + c * n * W + M * J := by
      rw [hc]; ring
    linarith
  have hii2 : 2 * (J * α ^ 2 * n) ≤ 8 * c ^ 2 * n * W := by
    have a1 := mul_le_mul_of_nonneg_left hr2.le hJ0
    have a2 := mul_le_mul_of_nonneg_left hW1 hJ0
    have a3 := mul_le_mul_of_nonneg_left hn2 hJ0
    have a4 := mul_le_mul_of_nonneg_left hii1 (by positivity : (0:ℝ) ≤ 8 * c)
    linarith
  have hii3 : 8 * c * J * (α ^ 2 * n) ≤ α ^ 3 * n * n := by
    have a1 := mul_le_mul_of_nonneg_left hii2 (by positivity : (0:ℝ) ≤ 4 * c)
    have a2 := mul_le_mul_of_nonneg_right hW2 hn0.le
    linarith
  have hii4 : 8 * c * J ≤ α * n := by
    have hpos : 0 < α ^ 2 * n := by positivity
    have : 8 * c * J * (α ^ 2 * n) ≤ (α * n) * (α ^ 2 * n) := by linarith
    exact le_of_mul_le_mul_right this hpos
  have : 0 ≤ c * J := mul_nonneg hc0.le hJ0
  have : 0 < α * n := by positivity
  linarith

/-- Monotonicity used to pass from `|A|, |B|` to a common lower bound `s`. -/
theorem mul_self_le_of_mul_le {a b s M X Y : ℕ} (hsa : s ≤ a) (hsb : s ≤ b)
    (h : b * a ≤ M * (b * X + Y + b)) : s * s ≤ M * (s * X + Y + s) := by
  have h' : (b:ℝ) * a ≤ M * (b * X + Y + b) := by exact_mod_cast h
  have hsa' : (s:ℝ) ≤ a := by exact_mod_cast hsa
  have hsb' : (s:ℝ) ≤ b := by exact_mod_cast hsb
  suffices (s:ℝ) * s ≤ M * (s * X + Y + s) by exact_mod_cast this
  have hM0 : (0:ℝ) ≤ M := Nat.cast_nonneg M
  have hX0 : (0:ℝ) ≤ X := Nat.cast_nonneg X
  have hY0 : (0:ℝ) ≤ M * Y := by positivity
  have hs0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  set c : ℝ := M * X + M with hc
  have e1 : (M:ℝ) * (b * X + Y + b) = b * c + M * Y := by rw [hc]; ring
  have e2 : (M:ℝ) * (s * X + Y + s) = s * c + M * Y := by rw [hc]; ring
  rw [e1] at h'
  rw [e2]
  by_cases hsc : (s:ℝ) ≤ c
  · nlinarith
  · push Not at hsc
    have h3 : (s:ℝ) * (s - c) ≤ b * (s - c) := mul_le_mul_of_nonneg_right hsb' (by linarith)
    have h4 : (b:ℝ) * (s - c) ≤ b * (a - c) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith

/-! ### Separated intervals -/

/-- Split two islands by a vertical line through the median of the first, keeping the more
populated side of the second and the opposite side of the first. -/
theorem median_split {Q : Finset Pt} {X Y : Pt → ℝ} (hc : Coords Q X Y)
    {S₁ S₂ : Finset Pt} (h₁ : IsIsland Q S₁) (h₂ : IsIsland Q S₂) :
    ∃ A B : Finset Pt, IsIsland Q A ∧ IsIsland Q B ∧
      ((A ⊆ S₁ ∧ B ⊆ S₂) ∨ (A ⊆ S₂ ∧ B ⊆ S₁)) ∧ (∀ a ∈ A, ∀ b ∈ B, X b < X a) ∧
      min (S₁.card / 2) (S₂.card / 2) ≤ A.card ∧
      min (S₁.card / 2) (S₂.card / 2) ≤ B.card := by
  obtain ⟨t, ht⟩ := exists_threshold (hc.inj.mono (Finset.coe_subset.mpr h₁.1))
    (Nat.div_le_self S₁.card 2)
  have hL : ∀ S : Finset Pt, IsIsland Q S → IsIsland Q (S.filter (fun p => X p ≤ t)) :=
    fun S hS => hc.island_filter hS (convex_Iic t) convex_univ _ (fun p _ => by simp)
  have hU : ∀ S : Finset Pt, IsIsland Q S → IsIsland Q (S.filter (fun p => ¬ X p ≤ t)) :=
    fun S hS => hc.island_filter hS (convex_Ioi t) convex_univ _ (fun p _ => by simp)
  have hsep : ∀ S S' : Finset Pt, ∀ a ∈ S.filter (fun p => ¬ X p ≤ t),
      ∀ b ∈ S'.filter (fun p => X p ≤ t), X b < X a := by
    intro S S' a ha b hb
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    push Not at h1
    linarith
  have c₁ : (S₁.filter (fun p => X p ≤ t)).card + (S₁.filter (fun p => ¬ X p ≤ t)).card =
      S₁.card := Finset.card_filter_add_card_filter_not _
  have c₂ : (S₂.filter (fun p => X p ≤ t)).card + (S₂.filter (fun p => ¬ X p ≤ t)).card =
      S₂.card := Finset.card_filter_add_card_filter_not _
  by_cases hcase : (S₂.filter (fun p => X p ≤ t)).card ≤ (S₂.filter (fun p => ¬ X p ≤ t)).card
  · refine ⟨S₂.filter (fun p => ¬ X p ≤ t), S₁.filter (fun p => X p ≤ t), hU S₂ h₂, hL S₁ h₁,
      Or.inr ⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩, hsep _ _, ?_, ?_⟩ <;> omega
  · refine ⟨S₁.filter (fun p => ¬ X p ≤ t), S₂.filter (fun p => X p ≤ t), hU S₁ h₁, hL S₂ h₂,
      Or.inl ⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩, hsep _ _, ?_, ?_⟩ <;> omega

/-- **The double counting behind the claim about separated intervals.** Let `A, B` be islands of
`Q` with every point of `A` to the right of every point of `B`, and `g ≤ |y_a - y_b| ≤ 3g`.
For every `r` there is `J` (the number of distinct first blockers `j` of a suitable `b`)
with the two displayed inequalities. -/
theorem separated_count {k M : ℕ} (hM : 1 ≤ M) {Q : Finset Pt} (hQ : InF k M Q) {X Y : Pt → ℝ}
    (hc : Coords Q X Y) {W : ℕ}
    (hW : ∀ d : ℝ, 0 < d → (Q.filter (fun p => d ≤ X p ∧ X p ≤ 16 * d)).card ≤ W)
    {A B : Finset Pt} (hA : IsIsland Q A) (hB : IsIsland Q B) {g : ℝ} (hg : 0 < g)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, X b < X a ∧ g ≤ |Y a - Y b| ∧ |Y a - Y b| ≤ 3 * g)
    (r : ℕ) :
    ∃ J : ℕ, B.card * A.card ≤ M * (B.card * ((k - 3) * J) + Q.card * r * (k - 3) + B.card) ∧
      J * r ≤ M * (J * W * (k - 3) + Q.card * W * (k - 3) + J) := by
  set K := k - 3 with hK
  have hAQ : A ⊆ Q := hA.1
  have hBQ : B ⊆ Q := hB.1
  -- `I j a`: the points of `A` strictly between `j` and `a` in the `X`-order
  set I : Pt → Pt → Finset Pt := fun j a => A.filter (fun a' => X j < X a' ∧ X a' < X a)
    with hI
  rcases B.eq_empty_or_nonempty with hBe | hBne
  · exact ⟨0, by simp [hBe], by simp⟩
  -- the number of good pairs `(a, b)` for a fixed `b`
  set gc : Pt → ℕ := fun b =>
    (A.filter (fun a => ¬ Sees Q b a ∧ ∃ j ∈ Q, Sbtw ℝ a j b ∧ r ≤ (I j a).card)).card
    with hgc
  obtain ⟨b₀, hb₀, hmax⟩ := B.exists_max_image gc hBne
  have hb₀Q : b₀ ∈ Q := hBQ hb₀
  set Jb := Q.filter (fun j => ∃ a ∈ A, Sbtw ℝ a j b₀ ∧ r ≤ (I j a).card) with hJb
  refine ⟨Jb.card, ?_, ?_⟩
  · ---------- Stage 1: first blockers ----------
    -- bad pairs: every blocker has fewer than `r` points of `A` between it and `a`
    have hbad : ((A ×ˢ B).filter (fun z => ¬ Sees Q z.2 z.1 ∧
        ¬ ∃ j ∈ Q, Sbtw ℝ z.1 j z.2 ∧ r ≤ (I j z.1).card)).card ≤ Q.card * r * K := by
      set T := (A ×ˢ Q).filter (fun z => X z.2 < X z.1 ∧ (I z.2 z.1).card < r) with hT
      have hTc : T.card ≤ Q.card * r := by
        rw [hT, card_filter_prod_right, ← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum (fun j _ => ?_)
        exact card_rank_lt (hc.inj.mono (Finset.coe_subset.mpr hAQ)) (X j) r
      have hsub : (A ×ˢ B).filter (fun z => ¬ Sees Q z.2 z.1 ∧
          ¬ ∃ j ∈ Q, Sbtw ℝ z.1 j z.2 ∧ r ≤ (I j z.1).card) ⊆
          T.biUnion (fun z => (lineSet Q z.1 z.2).image (fun b => (z.1, b))) := by
        intro z hz
        obtain ⟨hzAB, hns, hng⟩ := Finset.mem_filter.mp hz
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hzAB
        have hlt := (hAB _ ha _ hb).1
        have hne : z.2 ≠ z.1 := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
        obtain ⟨j, hj, hbj⟩ := exists_blocker_of_not_sees hne hns
        have hbj' : Sbtw ℝ z.1 j z.2 := sbtw_comm.mp hbj
        have hjr : (I j z.1).card < r := by
          by_contra h
          push Not at h
          exact hng ⟨j, hj, hbj', h⟩
        have hXj := (hc.btw (hAQ ha) hj (hBQ hb) hbj' hlt).1
        simp only [Finset.mem_biUnion, Finset.mem_image]
        refine ⟨(z.1, j), ?_, z.2, mem_lineSet_right (hBQ hb) hbj', rfl⟩
        rw [hT, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨ha, hj⟩, (hc.btw (hAQ ha) hj (hBQ hb) hbj' hlt).2, hjr⟩
      calc _ ≤ T.card * K := card_le_of_subset_biUnion hsub (fun z hz => by
            have hz' := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
            exact Finset.card_image_le.trans (lineSet_card hQ.1 (hAQ hz'.1) hz'.2))
        _ ≤ Q.card * r * K := Nat.mul_le_mul_right _ hTc
    -- good pairs with the fixed `b₀`
    have hg₀ : gc b₀ ≤ Jb.card * K := by
      have hsub : A.filter (fun a => ¬ Sees Q b₀ a ∧ ∃ j ∈ Q, Sbtw ℝ a j b₀ ∧ r ≤ (I j a).card)
          ⊆ Jb.biUnion (fun j => lineSet Q j b₀) := by
        intro a ha
        obtain ⟨haA, -, j, hj, hsb, hr⟩ := Finset.mem_filter.mp ha
        simp only [Finset.mem_biUnion]
        exact ⟨j, Finset.mem_filter.mpr ⟨hj, a, haA, hsb, hr⟩, mem_lineSet_left (hAQ haA) hsb⟩
      exact card_le_of_subset_biUnion hsub (fun j hj => lineSet_card hQ.1
        (Finset.mem_filter.mp hj).1 hb₀Q)
    -- the island bound for each `b`
    have hper : ∀ b ∈ B, A.card ≤ M * (gc b + (A.filter (fun a => ¬ Sees Q b a ∧
        ¬ ∃ j ∈ Q, Sbtw ℝ a j b ∧ r ≤ (I j a).card)).card + 1) := by
      intro b hb
      have hbA : b ∉ A := fun h => lt_irrefl _ (hAB b h b hb).1
      have h1 := island_bound_mul hQ hM hA (hBQ hb) hbA
      refine h1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _))
      calc (A.filter (fun q => ¬ Sees Q b q)).card
          ≤ ((A.filter (fun a => ¬ Sees Q b a ∧ ∃ j ∈ Q, Sbtw ℝ a j b ∧ r ≤ (I j a).card)) ∪
            (A.filter (fun a => ¬ Sees Q b a ∧
              ¬ ∃ j ∈ Q, Sbtw ℝ a j b ∧ r ≤ (I j a).card))).card := by
            apply Finset.card_le_card
            intro a ha
            obtain ⟨haA, hns⟩ := Finset.mem_filter.mp ha
            by_cases hgood : ∃ j ∈ Q, Sbtw ℝ a j b ∧ r ≤ (I j a).card
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haA, hns, hgood⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haA, hns, hgood⟩)
        _ ≤ _ := Finset.card_union_le _ _
    have hsum := Finset.sum_le_sum hper
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum
    have hbad' := hbad
    rw [card_filter_prod_right] at hbad'
    have hgsum : ∑ b ∈ B, gc b ≤ B.card * (K * Jb.card) := by
      calc ∑ b ∈ B, gc b ≤ ∑ _b ∈ B, gc b₀ := Finset.sum_le_sum (fun b hb => hmax b hb)
        _ = B.card * gc b₀ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ B.card * (K * Jb.card) := Nat.mul_le_mul_left _ (by rw [mul_comm]; exact hg₀)
    calc B.card * A.card ≤ M * (∑ b ∈ B, gc b + ∑ b ∈ B, (A.filter (fun a => ¬ Sees Q b a ∧
          ¬ ∃ j ∈ Q, Sbtw ℝ a j b ∧ r ≤ (I j a).card)).card + B.card) := hsum
      _ ≤ M * (B.card * (K * Jb.card) + Q.card * r * K + B.card) := by
          gcongr
  · ---------- Stage 2: second blockers ----------
    set Tr := (A ×ˢ Jb).filter (fun z => ¬ Sees Q z.2 z.1 ∧
      ∃ a ∈ A, Sbtw ℝ a z.2 b₀ ∧ X z.2 < X z.1 ∧ X z.1 < X a) with hTr
    -- lower bound: for each `j`, the island bound in `I j a`
    have hlow : ∀ j ∈ Jb, r ≤ M * ((A.filter (fun a' => ¬ Sees Q j a' ∧
        ∃ a ∈ A, Sbtw ℝ a j b₀ ∧ X j < X a' ∧ X a' < X a)).card + 1) := by
      intro j hj
      obtain ⟨hjQ, a, haA, hsb, hr⟩ := Finset.mem_filter.mp hj
      have hIi : IsIsland Q (I j a) :=
        hc.island_filter hA (convex_Ioo (X j) (X a)) convex_univ _
          (fun p _ => by simp [Set.mem_Ioo])
      have hjI : j ∉ I j a := fun h => lt_irrefl _ (Finset.mem_filter.mp h).2.1
      have h1 := island_bound_mul hQ hM hIi hjQ hjI
      refine hr.trans (h1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Finset.card_le_card ?_) _)))
      intro a' ha'
      obtain ⟨ha'I, hns⟩ := Finset.mem_filter.mp ha'
      obtain ⟨ha'A, h1', h2'⟩ := Finset.mem_filter.mp ha'I
      exact Finset.mem_filter.mpr ⟨ha'A, hns, a, haA, hsb, h1', h2'⟩
    have hTrc : Tr.card = ∑ j ∈ Jb, (A.filter (fun a' => ¬ Sees Q j a' ∧
        ∃ a ∈ A, Sbtw ℝ a j b₀ ∧ X j < X a' ∧ X a' < X a)).card := by
      rw [hTr, card_filter_prod_right]
    have hlowsum : Jb.card * r ≤ M * (Tr.card + Jb.card) := by
      have := Finset.sum_le_sum hlow
      rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_const, smul_eq_mul, mul_one, ← hTrc] at this
      exact this
    -- upper bound: covering by the two kinds of second blockers
    set T₁ := (Q ×ˢ Jb).filter (fun z => X z.2 < X z.1 ∧ X z.1 < 12 * X z.2) with hT₁
    set D : Pt → ℝ := fun m => g * X m / (2 * |Y m - Y b₀|) with hD
    set T₂ := (A ×ˢ Q).filter (fun z => Y z.2 ≠ Y b₀ ∧ D z.2 ≤ X z.1 ∧ X z.1 ≤ 16 * D z.2)
      with hT₂
    have hT₁c : T₁.card ≤ Jb.card * W := by
      rw [hT₁, card_filter_prod_right, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hjQ := (Finset.mem_filter.mp hj).1
      refine le_trans (Finset.card_le_card ?_) (hW (X j) (hc.pos j hjQ))
      intro m hm
      obtain ⟨hmQ, h1, h2⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨hmQ, h1.le, by linarith [hc.pos j hjQ]⟩
    have hT₂c : T₂.card ≤ Q.card * W := by
      rw [hT₂, card_filter_prod_right, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum (fun m hm => ?_)
      by_cases hym : Y m = Y b₀
      · have : A.filter (fun a' => Y (a', m).2 ≠ Y b₀ ∧ D (a', m).2 ≤ X (a', m).1 ∧
            X (a', m).1 ≤ 16 * D (a', m).2) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro a' _ h
          exact h.1 hym
        rw [this, Finset.card_empty]
        exact Nat.zero_le _
      · have hDpos : 0 < D m := by
          have : 0 < |Y m - Y b₀| := abs_pos.mpr (sub_ne_zero.mpr hym)
          have := hc.pos m hm
          simp only [hD]
          positivity
        refine le_trans (Finset.card_le_card ?_) (hW (D m) hDpos)
        intro a' ha'
        obtain ⟨ha'A, -, h1, h2⟩ := Finset.mem_filter.mp ha'
        exact Finset.mem_filter.mpr ⟨hAQ ha'A, h1, h2⟩
    have hcover : Tr ⊆ T₁.biUnion (fun z => (lineSet Q z.1 z.2).image (fun a' => (a', z.2))) ∪
        T₂.biUnion (fun z => (lineSet Q z.1 z.2).image (fun j => (z.1, j))) := by
      intro z hz
      obtain ⟨hzAJ, hns, a, haA, hsb, hja', ha'a⟩ := Finset.mem_filter.mp hz
      obtain ⟨ha'A, hjJ⟩ := Finset.mem_product.mp hzAJ
      have hjQ : z.2 ∈ Q := (Finset.mem_filter.mp hjJ).1
      have ha'Q : z.1 ∈ Q := hAQ ha'A
      have hne : z.2 ≠ z.1 := fun e => by rw [e] at hja'; exact lt_irrefl _ hja'
      obtain ⟨m, hmQ, hm⟩ := exists_blocker_of_not_sees hne hns
      have hm' : Sbtw ℝ z.1 m z.2 := sbtw_comm.mp hm
      have hXm := hc.btw ha'Q hmQ hjQ hm' hja'
      by_cases h12 : X m < 12 * X z.2
      · refine Finset.mem_union_left _ ?_
        simp only [Finset.mem_biUnion, Finset.mem_image]
        refine ⟨(m, z.2), ?_, z.1, mem_lineSet_left ha'Q hm', rfl⟩
        rw [hT₁, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hmQ, hjJ⟩, hXm.1, h12⟩
      · push Not at h12
        refine Finset.mem_union_right _ ?_
        simp only [Finset.mem_biUnion, Finset.mem_image]
        refine ⟨(z.1, m), ?_, z.2, mem_lineSet_right hjQ hm', rfl⟩
        -- the key estimate
        have hab := hAB a haA b₀ hb₀
        have ha'b := hAB z.1 ha'A b₀ hb₀
        have hil := hc.interp_le (hAQ haA) hjQ hb₀Q hsb
        obtain ⟨t, ht0, ht1, hxt, hyt⟩ := hc.interp z.1 ha'Q m hmQ z.2 hjQ hm'
        have hv : |Y z.2 - Y b₀| * X a ≤ X z.2 * (3 * g) :=
          hil.trans (mul_le_mul_of_nonneg_left hab.2.2 (hc.pos _ hjQ).le)
        obtain ⟨k1, k2⟩ := key_ineq (hc.pos _ hjQ) hja' ha'a ht0 ht1 hxt h12 hg ha'b.2.1
          ha'b.2.2 hv (w := Y m - Y b₀) (by rw [hyt]; ring)
        have hXm0 := hc.pos m hmQ
        have hXa'0 := hc.pos _ ha'Q
        have hw0 : 0 < |Y m - Y b₀| := by
          by_contra h
          push Not at h
          have : |Y m - Y b₀| = 0 := le_antisymm h (abs_nonneg _)
          rw [this] at k1
          have : 0 < g * X m := mul_pos hg hXm0
          linarith
        rw [hT₂, Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨ha'A, hmQ⟩, fun e => by rw [e, sub_self, abs_zero] at hw0; exact lt_irrefl _ hw0,
          ?_, ?_⟩
        · show g * X m / (2 * |Y m - Y b₀|) ≤ X z.1
          rw [div_le_iff₀ (by positivity)]
          linarith
        · show X z.1 ≤ 16 * (g * X m / (2 * |Y m - Y b₀|))
          rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
          nlinarith
    have hTrup : Tr.card ≤ Jb.card * W * K + Q.card * W * K := by
      calc Tr.card ≤ _ := Finset.card_le_card hcover
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ T₁.card * K + T₂.card * K := by
            gcongr
            · exact card_le_of_subset_biUnion subset_rfl (fun z hz => by
                have hz' := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
                exact Finset.card_image_le.trans (lineSet_card hQ.1 hz'.1
                  (Finset.mem_filter.mp hz'.2).1))
            · exact card_le_of_subset_biUnion subset_rfl (fun z hz => by
                have hz' := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
                exact Finset.card_image_le.trans (lineSet_card hQ.1 (hAQ hz'.1) hz'.2))
        _ ≤ Jb.card * W * K + Q.card * W * K := by gcongr
    calc Jb.card * r ≤ M * (Tr.card + Jb.card) := hlowsum
      _ ≤ M * (Jb.card * W * K + Q.card * W * K + Jb.card) := by gcongr

end DyadicDistances

end BLBC
