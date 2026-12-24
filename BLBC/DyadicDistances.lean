/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.DyadicDistances.Forward

@[expose] public section

/-!
# Lemma 4 (dyadic distances)

Paper reference: §2.4, Lemma 4 (`lem:dyadic-distances`).

The paper argues by contradiction along sequences with `o(n)` bookkeeping. We prove a
quantitative contrapositive (`exists_dense_window`): there are `δ > 0` and `N₀` such that every
`P ∈ 𝓕` with `|P| ≥ N₀` has a window `[d, 2d]` with at least `δ |P|` values. The steps of the
paper:
1. (2.1): only windows `[d, 16 d]` are needed (`window16`, four dyadic windows);
2. "Separated intervals": `separated_count` in `DyadicDistances/Separated.lean`;
3. exceptional triples (`badPairs`, `badPairs_card` in `DyadicDistances/Coords.lean`) and the
   choice of `p` in the first and `q` in the last quarter (below);
4. (2.4) and (2.5): `magnitude_bound` and `forward_bound` in `DyadicDistances/Forward.lean`;
5. "Reversing the order": instead of transporting the island by `J`, we apply (2.5) to the same
   island in the coordinates `J(x, y) = (1/x, y/x)` (`coords_proj`), giving (2.6);
6. the final interpolation contradiction against the island bound (below).
-/

namespace BLBC

open scoped Classical

namespace DyadicDistances


/-- Closeness in the coordinate `1/x` is closeness in `x`. -/
theorem close_of_close_inv {x : Pt → ℝ} {u v : Pt} (hu : 0 < x u) (hv : 0 < x v)
    (h : Close (fun z => 1 / x z) u v) : Close x u v := by
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  rw [mul_one_div, div_lt_div_iff₀ hu hv] at h1
  rw [mul_one_div, div_lt_div_iff₀ hv hu] at h2
  exact ⟨by linarith, by linarith⟩

/-- Ratio bound (2.1) for `R = 16`: `[d, 16 d]` is covered by four dyadic windows. -/
theorem window16 {P : Finset Pt} {x : Pt → ℝ} {w : ℕ}
    (hw : ∀ d : ℝ, 0 < d → (P.filter (fun p => d ≤ x p ∧ x p ≤ 2 * d)).card ≤ w) :
    ∀ d : ℝ, 0 < d → (P.filter (fun p => d ≤ x p ∧ x p ≤ 16 * d)).card ≤ 4 * w := by
  intro d hd
  have hsub : P.filter (fun p => d ≤ x p ∧ x p ≤ 16 * d) ⊆
      ((P.filter (fun p => d ≤ x p ∧ x p ≤ 2 * d) ∪
        P.filter (fun p => 2 * d ≤ x p ∧ x p ≤ 2 * (2 * d))) ∪
      (P.filter (fun p => 4 * d ≤ x p ∧ x p ≤ 2 * (4 * d)) ∪
        P.filter (fun p => 8 * d ≤ x p ∧ x p ≤ 2 * (8 * d)))) := by
    intro p hp
    obtain ⟨hpP, h1, h2⟩ := Finset.mem_filter.mp hp
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases a : x p ≤ 2 * d
    · exact Or.inl (Or.inl ⟨hpP, h1, a⟩)
    by_cases b : x p ≤ 4 * d
    · exact Or.inl (Or.inr ⟨hpP, by linarith, by linarith⟩)
    by_cases c : x p ≤ 8 * d
    · exact Or.inr (Or.inl ⟨hpP, by linarith, by linarith⟩)
    · exact Or.inr (Or.inr ⟨hpP, by linarith, by linarith⟩)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ (w + w) + (w + w) := by
        gcongr
        · exact (Finset.card_union_le _ _).trans
            (add_le_add (hw d hd) (hw (2 * d) (by positivity)))
        · exact (Finset.card_union_le _ _).trans
            (add_le_add (hw (4 * d) (by positivity)) (hw (8 * d) (by positivity)))
    _ = 4 * w := by ring

/-! ### The quantitative form of Lemma 4 -/

set_option maxHeartbeats 1600000 in
/-- Lemma 4 in quantitative contrapositive form: there are `δ > 0` and `N₀` such that every
`P ∈ 𝓕` with `|P| ≥ N₀` (and `x` as in Lemma 4) has a window `[d, 2d]` containing at least
`δ |P|` of the values. -/
theorem exists_dense_window {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) :
    ∃ δ > 0, ∃ N₀ : ℝ, ∀ P : Finset Pt, InF k M P → ∀ x : Pt →ᵃ[ℝ] ℝ,
      (∀ p ∈ P, 0 < x p) → Set.InjOn x P → N₀ ≤ P.card →
      ∃ d : ℝ, 0 < d ∧ δ * P.card ≤ ((P.filter (fun p => d ≤ x p ∧ x p ≤ 2 * d)).card : ℝ) := by
  set K := k - 3 with hKdef
  have hK : 1 ≤ K := by omega
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hk' : (0:ℝ) ≤ k := Nat.cast_nonneg k
  set β : ℝ := 1 / (64 * K ^ 2 * M ^ 2) with hβ
  have hβ0 : 0 < β := by positivity
  obtain ⟨δF, hδF, NF, HF⟩ := forward_bound hk hM hβ0
  set C₁ : ℝ := 2 * K * M ^ 2 * (k * K + 1) + M with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set δ₀ : ℝ := min (δF / (128 * K)) (1 / (512 * K ^ 2 * M ^ 2)) with hδ₀
  have hδ₀0 : 0 < δ₀ := by positivity
  have hδ₀1 : δ₀ * (128 * K) ≤ δF := by
    have := min_le_left (δF / (128 * K)) (1 / (512 * K ^ 2 * M ^ 2))
    rw [← hδ₀, le_div_iff₀ (by positivity)] at this
    exact this
  have hδ₀2 : δ₀ * (512 * K ^ 2 * M ^ 2) ≤ 1 := by
    have := min_le_right (δF / (128 * K)) (1 / (512 * K ^ 2 * M ^ 2))
    rw [← hδ₀, le_div_iff₀ (by positivity)] at this
    exact this
  refine ⟨δ₀, hδ₀0, max (max (2 * NF) (2 * (8 * C₁ + 3))) 8, ?_⟩
  intro P hP x hpos hinj hn
  by_contra hcon
  push Not at hcon
  set n := P.card with hndef
  have hn8 : (8:ℝ) ≤ n := (le_max_right _ _).trans hn
  have hnF : 2 * NF ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hnC : 2 * (8 * C₁ + 3) ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn8' : 8 ≤ n := by exact_mod_cast hn8
  ---------- windows ----------
  set w₀ := ⌊δ₀ * n⌋₊ with hw₀
  have hw : ∀ d : ℝ, 0 < d → (P.filter (fun p => d ≤ x p ∧ x p ≤ 2 * d)).card ≤ w₀ :=
    fun d hd => Nat.le_floor (hcon d hd).le
  have hw₀r : (w₀ : ℝ) ≤ δ₀ * n := Nat.floor_le (by positivity)
  set W := 4 * w₀ with hWdef
  have hW16 : ∀ d : ℝ, 0 < d → (P.filter (fun p => d ≤ x p ∧ x p ≤ 16 * d)).card ≤ W :=
    window16 hw
  ---------- exceptional pairs; `q` in the first and `p` in the last quarter ----------
  set E : Pt → ℕ := fun h => (P.filter (fun i => (i, h) ∈ badPairs P x)).card with hE
  have hbp := badPairs_card hP.1 hpos hW16
  have hsumE : ∑ h ∈ P, E h = (badPairs P x).card := sum_badPairs_fiber P x
  set m := n / 4 with hm
  obtain ⟨Lo, hLoP, hLoc, hLo⟩ := exists_initial_segment hinj (show m ≤ P.card by omega)
  have hHinj : Set.InjOn (fun p => -x p) ((P \ Lo : Finset Pt) : Set Pt) := by
    intro a ha b hb hab
    exact hinj (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1 (neg_inj.mp hab)
  obtain ⟨Hi, hHiP, hHic, hHi⟩ := exists_initial_segment hHinj
    (show m ≤ (P \ Lo).card by rw [Finset.card_sdiff_of_subset hLoP]; omega)
  have hLone : Lo.Nonempty := by rw [← Finset.card_pos]; omega
  have hHine : Hi.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨q, hqLo, hqmin⟩ := Lo.exists_min_image E hLone
  obtain ⟨p, hpHi, hpmin⟩ := Hi.exists_min_image E hHine
  have hEq : m * E q ≤ n * (2 * W) * K := by
    calc m * E q = ∑ _h ∈ Lo, E q := by rw [Finset.sum_const, smul_eq_mul, hLoc]
      _ ≤ ∑ h ∈ Lo, E h := Finset.sum_le_sum hqmin
      _ ≤ ∑ h ∈ P, E h := Finset.sum_le_sum_of_subset hLoP
      _ = _ := hsumE
      _ ≤ _ := hbp
  have hEp : m * E p ≤ n * (2 * W) * K := by
    calc m * E p = ∑ _h ∈ Hi, E p := by rw [Finset.sum_const, smul_eq_mul, hHic]
      _ ≤ ∑ h ∈ Hi, E h := Finset.sum_le_sum hpmin
      _ ≤ ∑ h ∈ P, E h :=
          Finset.sum_le_sum_of_subset (hHiP.trans Finset.sdiff_subset)
      _ = _ := hsumE
      _ ≤ _ := hbp
  have hqP : q ∈ P := hLoP hqLo
  have hpPL : p ∈ P \ Lo := hHiP hpHi
  have hpP : p ∈ P := (Finset.mem_sdiff.mp hpPL).1
  have hqp : x q < x p := hLo q hqLo p hpPL
  ---------- the island `Q` of ranks `p` through `q` ----------
  set Q := P.filter (fun z => x q ≤ x z ∧ x z ≤ x p) with hQdef
  have hQP : Q ⊆ P := Finset.filter_subset _ _
  have hQisl : IsIsland P Q := by
    refine ⟨hQP, x ⁻¹' Set.Icc (x q) (x p), (convex_Icc _ _).affine_preimage x, ?_⟩
    ext z
    simp [hQdef, Set.mem_Icc]
  have hQF : InF k M Q := hP.island hQisl
  have hqQ : q ∈ Q := Finset.mem_filter.mpr ⟨hqP, le_rfl, hqp.le⟩
  have hpQ : p ∈ Q := Finset.mem_filter.mpr ⟨hpP, hqp.le, le_rfl⟩
  have hQcard : n ≤ Q.card + 2 * m := by
    have hsub : P ⊆ Q ∪ Lo ∪ Hi := by
      intro z hz
      by_cases hzL : z ∈ Lo
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hzL)
      by_cases hzH : z ∈ Hi
      · exact Finset.mem_union_right _ hzH
      have hzPL : z ∈ P \ Lo := Finset.mem_sdiff.mpr ⟨hz, hzL⟩
      have h1 := hLo q hqLo z hzPL
      have h2 := hHi p hpHi z (Finset.mem_sdiff.mpr ⟨hzPL, hzH⟩)
      exact Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, h1.le, by linarith⟩))
    have := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    rw [hLoc, hHic] at this
    omega
  set N := Q.card with hNdef
  have hnN : n ≤ 2 * N := by omega
  ---------- the second coordinate, vanishing at `p` and `q` ----------
  set yt : Pt → ℝ := fun z => (z.2 - q.2) * (p.1 - q.1) - (p.2 - q.2) * (z.1 - q.1) with hyt
  have hyaff : IsAff yt := by
    intro z w a b hab
    simp only [hyt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hb : b = 1 - a := by linarith
    subst hb
    ring
  have hyq : yt q = 0 := by simp [hyt]
  have hyp : yt p = 0 := by simp only [hyt]; ring
  have hpq : p ≠ q := fun e => by rw [e] at hqp; exact lt_irrefl _ hqp
  have hZ : (Q.filter (fun i => yt i = 0)).card ≤ k := by
    have hcol : Collinear ℝ ((Q.filter (fun i => yt i = 0) : Finset Pt) : Set Pt) := by
      apply collinear_of_subset_line (p := q) (q := p)
      intro z hz
      exact mem_line_of_cross hpq (Finset.mem_filter.mp hz).2
    exact (card_lt_of_collinear hQF.1 (Finset.filter_subset _ _) hcol).le
  ---------- the two coordinate systems: `(x, y)` and `J(x, y)` ----------
  have hxQ : ∀ z ∈ Q, 0 < x z := fun z hz => hpos z (hQP hz)
  have hcx : Coords Q x yt :=
    coords_proj (α := fun z => x z) (β := yt) (l := fun _ => 1) (isAff_affineMap x) hyaff
      (isAff_const 1) (fun _ _ => one_pos) (fun z _ => by simp) (fun z _ => by simp)
      hxQ (hinj.mono (Finset.coe_subset.mpr hQP))
  have hcJ : Coords Q (fun z => 1 / x z) (fun z => yt z / x z) :=
    coords_proj (α := fun _ => 1) (β := yt) (l := fun z => x z) (isAff_const 1) hyaff
      (isAff_affineMap x) hxQ (fun _ _ => rfl) (fun _ _ => rfl)
      (fun z hz => by have := hxQ z hz; positivity)
      (fun a ha b hb hab => hinj (hQP ha) (hQP hb) (by simpa using hab))
  have hWx : ∀ d : ℝ, 0 < d → (Q.filter (fun z => d ≤ x z ∧ x z ≤ 16 * d)).card ≤ W :=
    fun d hd => (Finset.card_le_card (Finset.filter_subset_filter _ hQP)).trans (hW16 d hd)
  have hWJ : ∀ d : ℝ, 0 < d →
      (Q.filter (fun z => d ≤ 1 / x z ∧ 1 / x z ≤ 16 * d)).card ≤ W := by
    intro d hd
    refine le_trans (Finset.card_le_card ?_) (hW16 (1 / (16 * d)) (by positivity))
    intro z hz
    obtain ⟨hzQ, h1, h2⟩ := Finset.mem_filter.mp hz
    have hxz := hxQ z hzQ
    refine Finset.mem_filter.mpr ⟨hQP hzQ, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hxz] at h2
      linarith
    · rw [le_div_iff₀ hxz] at h1
      have e : 16 * (1 / (16 * d)) = 1 / d := by field_simp
      rw [e, le_div_iff₀ hd]
      linarith
  have hEqQ : (Q.filter (fun i => (i, q) ∈ badPairs Q x)).card ≤ E q := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hiQ, hb⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hQP hiQ, badPairs_mono hQP (fun _ _ _ _ h => h) hb⟩
  have hEpQ : (Q.filter (fun i => (i, p) ∈ badPairs Q (fun z => 1 / x z))).card ≤ E p := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hiQ, hb⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hQP hiQ, badPairs_mono hQP
      (fun u hu v hv h => close_of_close_inv (hxQ u hu) (hxQ v hv) h) hb⟩
  have hZJ : (Q.filter (fun i => yt i / x i = 0)).card ≤ k := by
    have : Q.filter (fun i => yt i / x i = 0) = Q.filter (fun i => yt i = 0) :=
      Finset.filter_congr (fun i hi => by
        rw [div_eq_zero_iff]
        exact ⟨fun h => h.resolve_right (hxQ i hi).ne', fun h => Or.inl h⟩)
    rw [this]
    exact hZ
  ---------- real bounds for the hypotheses of (2.5) ----------
  have hNr : (n:ℝ) ≤ 2 * N := by exact_mod_cast hnN
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hWr : (W:ℝ) ≤ 8 * δ₀ * N := by
    rw [hWdef]
    push_cast
    nlinarith
  have hmr : (n:ℝ) ≤ 8 * m := by
    have : n ≤ 8 * m := by omega
    exact_mod_cast this
  have hm0 : (0:ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hW0 : (0:ℝ) ≤ W := Nat.cast_nonneg W
  have hEbound : ∀ e : ℕ, m * e ≤ n * (2 * W) * K → (e : ℝ) ≤ δF * N := by
    intro e he
    have h1 : (m:ℝ) * e ≤ n * (2 * W) * K := by exact_mod_cast he
    have h2 : (n:ℝ) * (2 * W) * K ≤ 8 * m * (2 * W) * K := by gcongr
    have h3 : (m:ℝ) * e ≤ m * (16 * W * K) := by linarith
    have h4 : (e:ℝ) ≤ 16 * W * K := le_of_mul_le_mul_left h3 hm0
    have h5 : 16 * (W:ℝ) * K ≤ 16 * (8 * δ₀ * N) * K := by gcongr
    have h6 : 16 * (8 * δ₀ * N) * K = δ₀ * (128 * K) * N := by ring
    have h7 : δ₀ * (128 * K) * N ≤ δF * N := mul_le_mul_of_nonneg_right hδ₀1 hN0
    linarith
  have hWδ : (W:ℝ) ≤ δF * N := by
    have : 8 * δ₀ * N ≤ δ₀ * (128 * K) * N := by
      have := mul_le_mul_of_nonneg_left hK' hδ₀0.le
      nlinarith
    nlinarith
  have hNF : NF ≤ N := by linarith
  ---------- (2.5) in both coordinate systems ----------
  have hF := HF Q x yt q W (E q) hQF hcx hWx hqQ hyq
    (fun i hi => (Finset.mem_filter.mp hi).2.1) hEqQ hZ hNF hWδ (hEbound _ hEq)
  have hR := HF Q (fun z => 1 / x z) (fun z => yt z / x z) p W (E p) hQF hcJ hWJ hpQ
    (by simp [hyp]) (fun i hi => one_div_le_one_div_of_le (hxQ i hi)
      (Finset.mem_filter.mp hi).2.2) hEpQ hZJ hNF hWδ (hEbound _ hEp)
  beta_reduce at hR
  ---------- the final count ----------
  set F := (Q ×ˢ Q).filter (fun z => x z.2 < x z.1 ∧ |yt z.1| ≤ 4 * |yt z.2|) with hFdef
  set R := (Q ×ˢ Q).filter (fun z => 1 / x z.2 < 1 / x z.1 ∧
    |yt z.1 / x z.1| ≤ 4 * |yt z.2 / x z.2|) with hRdef
  set BP := (Q ×ˢ Q).filter (fun z => x z.2 < x z.1 ∧ ¬ Sees Q z.1 z.2) with hBPdef
  -- a blocked pair violates (2.5) at its blocker or (2.6) at its blocker
  have hBP : BP.card ≤ F.card * K + R.card * K := by
    have hcov : BP ⊆ F.biUnion (fun z => (lineSet Q z.1 z.2).image (fun a => (a, z.2))) ∪
        R.biUnion (fun z => (lineSet Q z.2 z.1).image (fun b => (z.2, b))) := by
      intro z hz
      obtain ⟨hzQQ, hlt, hns⟩ := Finset.mem_filter.mp hz
      obtain ⟨haQ, hbQ⟩ := Finset.mem_product.mp hzQQ
      have hne : z.1 ≠ z.2 := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
      obtain ⟨j, hjQ, hsb⟩ := exists_blocker_of_not_sees hne hns
      have hXj := hcx.btw haQ hjQ hbQ hsb hlt
      by_cases hFj : |yt j| ≤ 4 * |yt z.2|
      · refine Finset.mem_union_left _ ?_
        simp only [Finset.mem_biUnion, Finset.mem_image]
        refine ⟨(j, z.2), ?_, z.1, mem_lineSet_left haQ hsb, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hjQ, hbQ⟩, hXj.1, hFj⟩
      by_cases hRj : |yt j / x j| ≤ 4 * |yt z.1 / x z.1|
      · refine Finset.mem_union_right _ ?_
        simp only [Finset.mem_biUnion, Finset.mem_image]
        refine ⟨(j, z.1), ?_, z.2, mem_lineSet_right hbQ hsb, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hjQ, haQ⟩,
          one_div_lt_one_div_of_lt (hxQ j hjQ) hXj.2, hRj⟩
      exfalso
      push Not at hFj hRj
      have hxa := hxQ z.1 haQ
      have hxj := hxQ j hjQ
      rw [abs_div, abs_div, abs_of_pos hxa, abs_of_pos hxj, mul_div_assoc',
        div_lt_div_iff₀ hxa hxj] at hRj
      have hil := hcx.interp_le haQ hjQ hbQ hsb
      have t1 : |yt z.1 - yt z.2| ≤ |yt z.1| + |yt z.2| := abs_sub _ _
      have t2 : |yt j| ≤ |yt j - yt z.2| + |yt z.2| := by
        have := abs_sub_abs_le_abs_sub (yt j) (yt z.2)
        linarith
      have hyb := abs_nonneg (yt z.2)
      have e1 := mul_le_mul_of_nonneg_right t2 hxa.le
      have e2 := mul_le_mul_of_nonneg_left t1 hxj.le
      have e3 : x j * |yt z.2| ≤ x z.1 * |yt z.2| := mul_le_mul_of_nonneg_right hXj.2.le hyb
      have e4 := mul_lt_mul_of_pos_right hFj hxa
      have e5 := mul_nonneg (abs_nonneg (yt j)) hxa.le
      linarith
    calc BP.card ≤ _ := Finset.card_le_card hcov
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ F.card * K + R.card * K := by
        gcongr
        · exact card_le_of_subset_biUnion subset_rfl (fun z hz => by
            have hz' := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
            exact Finset.card_image_le.trans (lineSet_card hQF.1 hz'.1 hz'.2))
        · exact card_le_of_subset_biUnion subset_rfl (fun z hz => by
            have hz' := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
            exact Finset.card_image_le.trans (lineSet_card hQF.1 hz'.2 hz'.1))
  -- many blocked pairs, by the island bound between the two halves of `Q`
  obtain ⟨t, ht⟩ := exists_threshold (X := fun z => x z)
    (hinj.mono (Finset.coe_subset.mpr hQP)) (Nat.div_le_self N 2)
  set L := Q.filter (fun z => x z ≤ t) with hL
  set U := Q.filter (fun z => ¬ x z ≤ t) with hU
  have hLU' : L.card + U.card = N := Finset.card_filter_add_card_filter_not _
  have hUi : IsIsland Q U :=
    hcx.island_filter (isIsland_self Q) (convex_Ioi t) convex_univ _ (fun z _ => by simp)
  have hper : ∀ b ∈ L, U.card ≤ M * ((U.filter (fun a => ¬ Sees Q b a)).card + 1) := by
    intro b hb
    have hbU : b ∉ U := fun h => (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp hb).2
    exact island_bound_mul hQF hM hUi (Finset.mem_filter.mp hb).1 hbU
  have hsum := Finset.sum_le_sum hper
  rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, smul_eq_mul, mul_one] at hsum
  have hBPlow : ∑ b ∈ L, (U.filter (fun a => ¬ Sees Q b a)).card ≤ BP.card := by
    calc ∑ b ∈ L, (U.filter (fun a => ¬ Sees Q b a)).card
        = ((U ×ˢ L).filter (fun z => ¬ Sees Q z.2 z.1)).card := by
          rw [card_filter_prod_right]
      _ ≤ BP.card := by
          apply Finset.card_le_card
          intro z hz
          obtain ⟨hzUL, hns⟩ := Finset.mem_filter.mp hz
          obtain ⟨haU, hbL⟩ := Finset.mem_product.mp hzUL
          obtain ⟨haQ, hat⟩ := Finset.mem_filter.mp haU
          obtain ⟨hbQ, hbt⟩ := Finset.mem_filter.mp hbL
          push Not at hat
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haQ, hbQ⟩, by linarith,
            fun hs => hns hs.symm⟩
  have hLU : L.card * U.card ≤ M * (BP.card + L.card) :=
    hsum.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hBPlow _))
  ---------- the final arithmetic ----------
  have hL2 : 2 * L.card ≤ N := by rw [hL, ht]; omega
  have hL3 : N ≤ 2 * L.card + 1 := by rw [hL, ht]; omega
  have hU2 : N ≤ 2 * U.card := by omega
  have hL2r : 2 * (L.card : ℝ) ≤ N := by exact_mod_cast hL2
  have hL3r : (N : ℝ) ≤ 2 * L.card + 1 := by exact_mod_cast hL3
  have hU2r : (N : ℝ) ≤ 2 * U.card := by exact_mod_cast hU2
  have hLUr : (L.card : ℝ) * U.card ≤ M * (BP.card + L.card) := by exact_mod_cast hLU
  have hBPr : (BP.card : ℝ) ≤ F.card * K + R.card * K := by exact_mod_cast hBP
  set A : ℝ := N * (2 * W) * K + N * ((2 * β * N + k) * K + 1) with hA
  have hFr : (F.card : ℝ) ≤ M * A := hF
  have hRr : (R.card : ℝ) ≤ M * A := hR
  have s1 : (BP.card : ℝ) ≤ 2 * M * A * K := by
    have : ((F.card : ℝ) + R.card) * K ≤ (2 * M * A) * K :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have s2 : 4 * M ^ 2 * K ^ 2 * β = 1 / 16 := by rw [hβ]; field_simp; ring
  have s3 : (4 * M ^ 2 * K ^ 2 * W : ℝ) ≤ N / 16 := by
    have a1 : 4 * M ^ 2 * K ^ 2 * (W:ℝ) ≤ 4 * M ^ 2 * K ^ 2 * (8 * δ₀ * N) :=
      mul_le_mul_of_nonneg_left hWr (by positivity)
    have a2 : 4 * (M:ℝ) ^ 2 * K ^ 2 * (8 * δ₀ * N) = δ₀ * (512 * K ^ 2 * M ^ 2) * N / 16 := by
      ring
    have a3 : δ₀ * (512 * K ^ 2 * M ^ 2) * N / 16 ≤ 1 * N / 16 := by gcongr
    linarith
  have s4 : (M:ℝ) * BP.card ≤ N ^ 2 / 8 + 2 * K * M ^ 2 * (k * K + 1) * N := by
    have a1 : (M:ℝ) * BP.card ≤ M * (2 * M * A * K) := mul_le_mul_of_nonneg_left s1 (by positivity)
    have a2 : (M:ℝ) * (2 * M * A * K) = (4 * M ^ 2 * K ^ 2 * W) * N +
        (4 * M ^ 2 * K ^ 2 * β) * N ^ 2 + 2 * K * M ^ 2 * (k * K + 1) * N := by
      rw [hA]; ring
    have a3 : (4 * M ^ 2 * K ^ 2 * W : ℝ) * N ≤ N / 16 * N := mul_le_mul_of_nonneg_right s3 hN0
    rw [s2] at a2
    nlinarith
  have s5 : (L.card : ℝ) * U.card ≤ N ^ 2 / 8 + C₁ * N := by
    have a1 : (M:ℝ) * L.card ≤ M * N := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have a2 : (M:ℝ) * N ≤ M * N := le_rfl
    rw [hC₁]
    nlinarith
  have s6 : ((N:ℝ) - 1) * N ≤ 4 * ((L.card : ℝ) * U.card) := by
    have hL0 : (0:ℝ) ≤ L.card := Nat.cast_nonneg _
    nlinarith
  have hNbig : 8 * C₁ + 3 ≤ (N:ℝ) := by linarith
  nlinarith

end DyadicDistances

open DyadicDistances

/-- **Lemma 4** (dyadic distances). There is `c = c(k, M) > 0` such that if `P ∈ 𝓕` and an affine
coordinate `x` takes distinct, strictly positive values on `P`, then some dyadic window
`[d, 2d]` contains at least `c |P|` of the values. (Positive values of an affine coordinate are a
common multiple of the distances to the line `x = 0`.) -/
theorem dyadic_distances {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : Finset Pt, InF k M P → ∀ x : Pt →ᵃ[ℝ] ℝ,
      (∀ p ∈ P, 0 < x p) → Set.InjOn x P →
      ∃ d : ℝ, 0 < d ∧ c * P.card ≤ ((P.filter (fun p => d ≤ x p ∧ x p ≤ 2 * d)).card : ℝ) := by
  obtain ⟨δ, hδ, N₀, H⟩ := exists_dense_window hk hM
  set N₁ : ℝ := max N₀ 1 with hN₁
  have hN₁ : 0 < N₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨min δ (1 / N₁), lt_min hδ (by positivity), ?_⟩
  intro P hP x hpos hinj
  by_cases hbig : N₀ ≤ P.card
  · obtain ⟨d, hd, hc⟩ := H P hP x hpos hinj hbig
    exact ⟨d, hd, le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)) hc⟩
  push Not at hbig
  rcases P.eq_empty_or_nonempty with hPe | ⟨p₀, hp₀⟩
  · exact ⟨1, one_pos, by simp [hPe]⟩
  refine ⟨x p₀, hpos p₀ hp₀, ?_⟩
  have h1 : (1 : ℝ) ≤ (P.filter (fun p => x p₀ ≤ x p ∧ x p ≤ 2 * x p₀)).card := by
    have : 1 ≤ (P.filter (fun p => x p₀ ≤ x p ∧ x p ≤ 2 * x p₀)).card :=
      Finset.card_pos.mpr ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, le_rfl, by linarith [hpos p₀ hp₀]⟩⟩
    exact_mod_cast this
  have h2 : min δ (1 / N₁) * P.card ≤ 1 / N₁ * P.card :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
  have h3 : 1 / N₁ * P.card ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one hN₁]
    exact (le_of_lt hbig).trans (le_max_left _ _)
  linarith

end BLBC
