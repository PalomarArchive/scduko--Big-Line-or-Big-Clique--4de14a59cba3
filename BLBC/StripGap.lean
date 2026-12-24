/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.AtMostOneAtom

@[expose] public section

/-!
# Lemma 11 (strip gap)

Paper reference: §6.1, Lemma 11 (`lem:strip-gap`).

The two assertions are `support_interval` (the support of a weak limit of bounded coordinate
distributions is an interval) and `strip_gap` (if `N₋ ≤ N₊` then `N₋ ≤ A (1 + N₀)`, where `N₋`,
`N₀`, `N₊` count the points with `s < -1/2`, `|s| ≤ 1/2`, `s > 1/2`). Both are proved from
Corollary 10.

Two simplifications relative to the paper:
* Ties in a coordinate are broken by a small perturbation `f = x + η ℓ` which refines the order
  by `x` on the given finite set and is injective there (`exists_refine`). Blocks in the order by
  `f` are islands (intersections with slabs of `f`).
* For the first assertion we do not prove that the islands converge to `(δ_a + δ_b)/2`; we take a
  subsequential limit (Prokhorov) and show that it has atoms of mass `≥ 1/3` at both ends of the
  gap, contradicting Corollary 10 (`false_of_gap`).

The second assertion is stated as in the paper, for all `P ∈ 𝓕` at once; the constant `A` is a
natural number.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BLBC

open scoped Classical

namespace StripGap

/-- A gap in the support between two support points: a maximal open interval free of support
points, with both endpoints in the support. -/
theorem exists_gap {μ : Measure ℝ} {a b t : ℝ} (ha : InSupport μ a) (hb : InSupport μ b)
    (hat : a ≤ t) (htb : t ≤ b) (ht : ¬ InSupport μ t) :
    ∃ a' b', a' < b' ∧ InSupport μ a' ∧ InSupport μ b' ∧ ∀ z ∈ Ioo a' b', ¬ InSupport μ z := by
  set T := {z | InSupport μ z} with hTdef
  have hT : IsClosed T := isClosed_setOf_inSupport μ
  have hne1 : (T ∩ Icc a t).Nonempty := ⟨a, ha, le_refl a, hat⟩
  have hne2 : (T ∩ Icc t b).Nonempty := ⟨b, hb, htb, le_refl b⟩
  have hbdd1 : BddAbove (T ∩ Icc a t) := ⟨t, fun z hz => hz.2.2⟩
  have hbdd2 : BddBelow (T ∩ Icc t b) := ⟨t, fun z hz => hz.2.1⟩
  have hm1 := (hT.inter isClosed_Icc).csSup_mem hne1 hbdd1
  have hm2 := (hT.inter isClosed_Icc).csInf_mem hne2 hbdd2
  have hne1t : sSup (T ∩ Icc a t) ≠ t := by
    intro h; apply ht; have := hm1.1; rw [h] at this; exact this
  have hne2t : sInf (T ∩ Icc t b) ≠ t := by
    intro h; apply ht; have := hm2.1; rw [h] at this; exact this
  refine ⟨sSup (T ∩ Icc a t), sInf (T ∩ Icc t b),
    (lt_of_le_of_ne hm1.2.2 hne1t).trans (lt_of_le_of_ne hm2.2.1 (Ne.symm hne2t)),
    hm1.1, hm2.1, ?_⟩
  intro z hz hzT
  rcases le_or_gt z t with hzt | hzt
  · have : z ≤ sSup (T ∩ Icc a t) := le_csSup hbdd1 ⟨hzT, hm1.2.1.trans hz.1.le, hzt⟩
    linarith [hz.1]
  · have : sInf (T ∩ Icc t b) ≤ z := csInf_le hbdd2 ⟨hzT, hzt.le, hz.2.le.trans hm2.2.2⟩
    linarith [hz.2]

/-! ### Breaking ties; blocks as islands -/

/-- A perturbation `f` of the affine coordinate `x` which is injective on `P` and refines the
order by `x` on `P` (paper: "make the `x`-values distinct"). -/
theorem exists_refine (P : Finset Pt) (x : Pt →ᵃ[ℝ] ℝ) :
    ∃ f : Pt →ᵃ[ℝ] ℝ, InjOn f P ∧ ∀ p ∈ P, ∀ q ∈ P, x p < x q → f p < f q := by
  obtain ⟨t, ht⟩ := exists_injOn_lin P
  have hev : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ pq ∈ P ×ˢ P,
      x pq.1 < x pq.2 → x pq.1 + η * lin t pq.1 < x pq.2 + η * lin t pq.2 := by
    rw [eventually_all_finset]
    intro pq _
    by_cases hlt : x pq.1 < x pq.2
    · have hc : Tendsto (fun η : ℝ => x pq.2 + η * lin t pq.2 - (x pq.1 + η * lin t pq.1))
          (𝓝 0) (𝓝 (x pq.2 - x pq.1)) :=
        (by fun_prop : Continuous
          (fun η : ℝ => x pq.2 + η * lin t pq.2 - (x pq.1 + η * lin t pq.1))).tendsto' 0 _
          (by simp)
      filter_upwards [hc.eventually_const_lt (sub_pos.mpr hlt)] with η hη _
      linarith
    · exact Eventually.of_forall (fun _ h => absurd h hlt)
  obtain ⟨η, hη, hη0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hη0' : 0 < η := hη0
  have hf : ∀ p, (x + η • (lin t).toAffineMap) p = x p + η * lin t p := fun p => by
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      LinearMap.coe_toAffineMap, smul_eq_mul]
  refine ⟨x + η • (lin t).toAffineMap, fun p hp q hq hpq => ?_, fun p hp q hq hlt => ?_⟩
  · rw [hf, hf] at hpq
    rcases lt_trichotomy (x p) (x q) with h | h | h
    · have := hη (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩) h
      simp only at this
      linarith
    · have : η * lin t p = η * lin t q := by linarith
      exact ht hp hq (mul_left_cancel₀ hη0'.ne' this)
    · have := hη (q, p) (Finset.mem_product.mpr ⟨hq, hp⟩) h
      simp only at this
      linarith
  · rw [hf, hf]
    exact hη (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩) hlt

/-- An initial block of any size `m ≥ 1`, cut at a point of the set. -/
theorem exists_initial_block {W : Finset Pt} {f : Pt → ℝ} (hf : InjOn f W) {m : ℕ} (hm1 : 1 ≤ m)
    (hm : m ≤ W.card) : ∃ r ∈ W, (W.filter (fun p => f p ≤ f r)).card = m := by
  obtain ⟨S, hSW, hSc, hS⟩ := exists_initial_segment hf hm
  have hne : S.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨r, hr, hmax⟩ := S.exists_max_image f hne
  refine ⟨r, hSW hr, ?_⟩
  rw [← hSc]
  congr 1
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hpW, hpr⟩
    by_contra hpS
    have := hS r hr p (Finset.mem_sdiff.mpr ⟨hpW, hpS⟩)
    linarith
  · intro hpS
    exact ⟨hSW hpS, hmax p hpS⟩

/-- A final block of any size `m ≥ 1`, cut at a point of the set. -/
theorem exists_final_block {W : Finset Pt} {f : Pt → ℝ} (hf : InjOn f W) {m : ℕ} (hm1 : 1 ≤ m)
    (hm : m ≤ W.card) : ∃ r ∈ W, (W.filter (fun p => f r ≤ f p)).card = m := by
  have hf' : InjOn (fun p => -f p) W := fun p hp q hq h => hf hp hq (neg_inj.mp h)
  obtain ⟨r, hr, hc⟩ := exists_initial_block hf' hm1 hm
  refine ⟨r, hr, ?_⟩
  simpa using hc


/-- **The gap island** (paper, proof of Lemma 11, first part). If at least `m ≥ 1` values of `x`
lie within `ε` of `a` and at least `m` lie within `ε` of `b`, where `a + ε ≤ b - ε`, then there is
an island (a consecutive block) containing at least `m` points within `ε` of each of `a` and `b`,
and besides these at most the points with values in `[a + ε, b - ε]`. -/
theorem exists_gap_island (P : Finset Pt) (x : Pt →ᵃ[ℝ] ℝ) {a b ε : ℝ} (hab : a + ε ≤ b - ε)
    {m : ℕ} (hm1 : 1 ≤ m) (hma : m ≤ countIn x P (Metric.ball a ε))
    (hmb : m ≤ countIn x P (Metric.ball b ε)) :
    ∃ Q : Finset Pt, IsIsland P Q ∧ m ≤ countIn x Q (Metric.ball a ε) ∧
      m ≤ countIn x Q (Metric.ball b ε) ∧
      Q.card ≤ 2 * m + countIn x P (Icc (a + ε) (b - ε)) := by
  obtain ⟨f, hfinj, hfmono⟩ := exists_refine P x
  have hsubA : ((P.filter (fun p => x p ∈ Metric.ball a ε) : Finset Pt) : Set Pt) ⊆ P :=
    Finset.coe_subset.mpr (Finset.filter_subset _ _)
  have hsubB : ((P.filter (fun p => x p ∈ Metric.ball b ε) : Finset Pt) : Set Pt) ⊆ P :=
    Finset.coe_subset.mpr (Finset.filter_subset _ _)
  obtain ⟨q₀, hq₀, hqc⟩ := exists_final_block (hfinj.mono hsubA) hm1 hma
  obtain ⟨r₀, hr₀, hrc⟩ := exists_initial_block (hfinj.mono hsubB) hm1 hmb
  obtain ⟨hq₀P, hq₀x⟩ := Finset.mem_filter.mp hq₀
  obtain ⟨hr₀P, hr₀x⟩ := Finset.mem_filter.mp hr₀
  rw [Real.ball_eq_Ioo, mem_Ioo] at hq₀x hr₀x
  set D : Set Pt := f ⁻¹' Icc (f q₀) (f r₀) with hD
  have hmemQ : ∀ p, p ∈ P.filter (· ∈ D) ↔ p ∈ P ∧ f q₀ ≤ f p ∧ f p ≤ f r₀ := by
    intro p
    rw [Finset.mem_filter, hD, mem_preimage, mem_Icc]
  refine ⟨P.filter (· ∈ D), (isIsland_self P).inter_convex ((convex_Icc _ _).affine_preimage f),
    ?_, ?_, ?_⟩
  · rw [← hqc]
    refine Finset.card_le_card (fun p hp => ?_)
    obtain ⟨hpA, hpf⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpP, hpx⟩ := Finset.mem_filter.mp hpA
    have hpx' := hpx
    rw [Real.ball_eq_Ioo, mem_Ioo] at hpx'
    refine Finset.mem_filter.mpr ⟨(hmemQ p).mpr ⟨hpP, hpf, ?_⟩, hpx⟩
    exact (hfmono p hpP r₀ hr₀P (by linarith)).le
  · rw [← hrc]
    refine Finset.card_le_card (fun p hp => ?_)
    obtain ⟨hpB, hpf⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpP, hpx⟩ := Finset.mem_filter.mp hpB
    have hpx' := hpx
    rw [Real.ball_eq_Ioo, mem_Ioo] at hpx'
    refine Finset.mem_filter.mpr ⟨(hmemQ p).mpr ⟨hpP, ?_, hpf⟩, hpx⟩
    exact (hfmono q₀ hq₀P p hpP (by linarith)).le
  · have hsub : P.filter (· ∈ D) ⊆
        ((P.filter (fun p => x p ∈ Metric.ball a ε)).filter (fun p => f q₀ ≤ f p) ∪
          P.filter (fun p => x p ∈ Icc (a + ε) (b - ε))) ∪
        (P.filter (fun p => x p ∈ Metric.ball b ε)).filter (fun p => f p ≤ f r₀) := by
      intro p hp
      obtain ⟨hpP, hp1, hp2⟩ := (hmemQ p).mp hp
      have hlo : a - ε < x p := by
        by_contra h
        have := hfmono p hpP q₀ hq₀P (by linarith)
        linarith
      have hhi : x p < b + ε := by
        by_contra h
        have := hfmono r₀ hr₀P p hpP (by linarith)
        linarith
      simp only [Finset.mem_union, Finset.mem_filter, Real.ball_eq_Ioo, mem_Ioo, mem_Icc]
      by_cases h1 : x p < a + ε
      · exact Or.inl (Or.inl ⟨⟨hpP, hlo, h1⟩, hp1⟩)
      · by_cases h2 : x p ≤ b - ε
        · exact Or.inl (Or.inr ⟨hpP, by linarith, h2⟩)
        · exact Or.inr ⟨⟨hpP, by linarith, hhi⟩, hp2⟩
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    have := Finset.card_union_le ((P.filter (fun p => x p ∈ Metric.ball a ε)).filter
      (fun p => f q₀ ≤ f p)) (P.filter (fun p => x p ∈ Icc (a + ε) (b - ε)))
    rw [countIn_eq_card_filter]
    omega

/-- **The strip island** (paper, proof of Lemma 11, second part). Keep all points with
`s ≤ 1/2` and the first `N₋` points to their right. -/
theorem exists_strip_island (P : Finset Pt) (s : Pt →ᵃ[ℝ] ℝ)
    (h1 : 1 ≤ (P.filter (fun p => s p < -1/2)).card)
    (hle : (P.filter (fun p => s p < -1/2)).card ≤ (P.filter (fun p => 1/2 < s p)).card) :
    ∃ Q : Finset Pt, IsIsland P Q ∧ P.filter (fun p => s p < -1/2) ⊆ Q ∧
      (P.filter (fun p => s p < -1/2)).card ≤ (Q.filter (fun p => 1/2 < s p)).card ∧
      Q.card ≤ 2 * (P.filter (fun p => s p < -1/2)).card +
        (P.filter (fun p => |s p| ≤ 1/2)).card := by
  obtain ⟨f, hfinj, hfmono⟩ := exists_refine P s
  have hsubW : ((P.filter (fun p => 1/2 < s p) : Finset Pt) : Set Pt) ⊆ P :=
    Finset.coe_subset.mpr (Finset.filter_subset _ _)
  obtain ⟨r₀, hr₀, hrc⟩ := exists_initial_block (hfinj.mono hsubW) h1 hle
  obtain ⟨hr₀P, hr₀s⟩ := Finset.mem_filter.mp hr₀
  set D : Set Pt := f ⁻¹' Iic (f r₀) with hD
  have hmemQ : ∀ p, p ∈ P.filter (· ∈ D) ↔ p ∈ P ∧ f p ≤ f r₀ := by
    intro p
    rw [Finset.mem_filter, hD, mem_preimage, mem_Iic]
  refine ⟨P.filter (· ∈ D), (isIsland_self P).inter_convex ((convex_Iic _).affine_preimage f),
    ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hpP, hps⟩ := Finset.mem_filter.mp hp
    exact (hmemQ p).mpr ⟨hpP, (hfmono p hpP r₀ hr₀P (by linarith)).le⟩
  · conv_lhs => rw [← hrc]
    refine Finset.card_le_card (fun p hp => ?_)
    obtain ⟨hpW, hpf⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpP, hps⟩ := Finset.mem_filter.mp hpW
    exact Finset.mem_filter.mpr ⟨(hmemQ p).mpr ⟨hpP, hpf⟩, hps⟩
  · have hsub : P.filter (· ∈ D) ⊆
        (P.filter (fun p => s p < -1/2) ∪ P.filter (fun p => |s p| ≤ 1/2)) ∪
          (P.filter (fun p => 1/2 < s p)).filter (fun p => f p ≤ f r₀) := by
      intro p hp
      obtain ⟨hpP, hpf⟩ := (hmemQ p).mp hp
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h1 : s p < -1/2
      · exact Or.inl (Or.inl ⟨hpP, h1⟩)
      · by_cases h2 : |s p| ≤ 1/2
        · exact Or.inl (Or.inr ⟨hpP, h2⟩)
        · refine Or.inr ⟨⟨hpP, ?_⟩, hpf⟩
          rw [abs_le] at h2
          push Not at h1
          by_contra h3
          exact h2 ⟨by linarith, not_lt.mp h3⟩
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    have := Finset.card_union_le (P.filter (fun p => s p < -1/2))
      (P.filter (fun p => |s p| ≤ 1/2))
    omega

/-! ### The map `u ↦ u/(u+4)` -/

theorem psi4_bounds {u : ℝ} (hu : -3 ≤ u) : -3 ≤ u / (u + 4) ∧ u / (u + 4) ≤ 1 := by
  have h : 0 < u + 4 := by linarith
  constructor
  · rw [le_div_iff₀ h]; linarith
  · rw [div_le_iff₀ h]; linarith

theorem psi4_left {u : ℝ} (hu : -3 ≤ u) (hu' : u < -1/2) : u / (u + 4) ≤ -1/7 := by
  have h : 0 < u + 4 := by linarith
  rw [div_le_iff₀ h]; linarith

theorem psi4_right {u : ℝ} (hu' : 1/2 < u) : 1/9 ≤ u / (u + 4) := by
  have h : 0 < u + 4 := by linarith
  rw [le_div_iff₀ h]; linarith

theorem psi4_mid {u : ℝ} (hu : -3 ≤ u) (h : u / (u + 4) ∈ Metric.ball (0 : ℝ) (1/10)) :
    |u| ≤ 1/2 := by
  have h4 : 0 < u + 4 := by linarith
  rw [Real.ball_eq_Ioo, mem_Ioo, zero_sub, zero_add] at h
  obtain ⟨h1, h2⟩ := h
  rw [lt_div_iff₀ h4] at h1
  rw [div_lt_iff₀ h4] at h2
  rw [abs_le]
  constructor <;> linarith


/-! ### The first assertion: supports of limits are intervals -/

/-- A gap `(a, b)` in the support of a limit, with both endpoints in the support, is
impossible (paper, proof of Lemma 11, first part). -/
theorem false_of_gap {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) (S : FSeq k M)
    (x : ℕ → Pt →ᵃ[ℝ] ℝ) (R : ℝ) (hR : ∀ n, ∀ p ∈ S.P n, x n p ∈ Icc (-R) R)
    {ν : ProbabilityMeasure ℝ}
    (hlim : Tendsto (fun n => empiricalPM (x n) (S.P n) (S.nonempty n)) atTop (𝓝 ν))
    {a b : ℝ} (hab : a < b) (ha : InSupport (ν : Measure ℝ) a)
    (hb : InSupport (ν : Measure ℝ) b) (hgap : ∀ z ∈ Ioo a b, ¬ InSupport (ν : Measure ℝ) z) :
    False := by
  set e := (b - a) / 4 with he
  have he0 : 0 < e := by rw [he]; linarith
  set ε : ℕ → ℝ := fun j => e / ((j : ℝ) + 1) with hεdef
  have hε0 : ∀ j, 0 < ε j := fun j => by simp only [hεdef]; positivity
  have hεe : ∀ j, ε j ≤ e := fun j => by
    simp only [hεdef]
    rw [div_le_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  have hεab : ∀ j, a + ε j ≤ b - ε j := fun j => by
    have := hεe j
    rw [he] at this
    linarith
  -- Step 1: for each `j`, a set `P n` with many values near `a` and near `b`, few in between.
  have step : ∀ j : ℕ, ∃ n m : ℕ, j + 1 ≤ m ∧ m ≤ countIn (x n) (S.P n) (Metric.ball a (ε j)) ∧
      m ≤ countIn (x n) (S.P n) (Metric.ball b (ε j)) ∧
      countIn (x n) (S.P n) (Icc (a + ε j) (b - ε j)) ≤ m := by
    intro j
    have hpa := ENNReal.toReal_pos (ha (ε j) (hε0 j)).ne' (measure_ne_top _ _)
    have hpb := ENNReal.toReal_pos (hb (ε j) (hε0 j)).ne' (measure_ne_top _ _)
    set r := min ((ν : Measure ℝ) (Metric.ball a (ε j))).toReal
      ((ν : Measure ℝ) (Metric.ball b (ε j))).toReal / 2 with hr
    have hr0 : 0 < r := by rw [hr]; exact half_pos (lt_min hpa hpb)
    have hra : r < ((ν : Measure ℝ) (Metric.ball a (ε j))).toReal := by
      rw [hr]; linarith [min_le_left ((ν : Measure ℝ) (Metric.ball a (ε j))).toReal
        ((ν : Measure ℝ) (Metric.ball b (ε j))).toReal]
    have hrb : r < ((ν : Measure ℝ) (Metric.ball b (ε j))).toReal := by
      rw [hr]; linarith [min_le_right ((ν : Measure ℝ) (Metric.ball a (ε j))).toReal
        ((ν : Measure ℝ) (Metric.ball b (ε j))).toReal]
    have hmid : ((ν : Measure ℝ) (Icc (a + ε j) (b - ε j))).toReal < r := by
      rw [measure_eq_zero_of_forall_not_inSupport _ (fun z hz => hgap z
        ⟨by linarith [hz.1, hε0 j], by linarith [hz.2, hε0 j]⟩)]
      simpa using hr0
    have e1 := eventually_lt_countIn_of_isOpen hlim Metric.isOpen_ball hra
    have e2 := eventually_lt_countIn_of_isOpen hlim Metric.isOpen_ball hrb
    have e3 := eventually_countIn_lt_of_isClosed hlim isClosed_Icc hmid
    have e4 : ∀ᶠ n in atTop, ((j : ℝ) + 1) / r ≤ (S.P n).card :=
      (tendsto_natCast_atTop_atTop.comp S.card_tendsto).eventually_ge_atTop _
    obtain ⟨n, h1, h2, h3, h4⟩ := (e1.and (e2.and (e3.and e4))).exists
    rw [div_le_iff₀ hr0] at h4
    refine ⟨n, min (countIn (x n) (S.P n) (Metric.ball a (ε j)))
      (countIn (x n) (S.P n) (Metric.ball b (ε j))), ?_, min_le_left _ _, min_le_right _ _, ?_⟩
    · apply le_min
      · have : ((j + 1 : ℕ) : ℝ) < countIn (x n) (S.P n) (Metric.ball a (ε j)) := by
          push_cast; linarith
        exact_mod_cast this.le
      · have : ((j + 1 : ℕ) : ℝ) < countIn (x n) (S.P n) (Metric.ball b (ε j)) := by
          push_cast; linarith
        exact_mod_cast this.le
    · apply le_min
      · have : (countIn (x n) (S.P n) (Icc (a + ε j) (b - ε j)) : ℝ) <
            countIn (x n) (S.P n) (Metric.ball a (ε j)) := by linarith
        exact_mod_cast this.le
      · have : (countIn (x n) (S.P n) (Icc (a + ε j) (b - ε j)) : ℝ) <
            countIn (x n) (S.P n) (Metric.ball b (ε j)) := by linarith
        exact_mod_cast this.le
  choose n m hm1 hma hmb hmid using step
  -- Step 2: the islands.
  have step2 : ∀ j, ∃ Q : Finset Pt, IsIsland (S.P (n j)) Q ∧
      m j ≤ countIn (x (n j)) Q (Metric.ball a (ε j)) ∧
      m j ≤ countIn (x (n j)) Q (Metric.ball b (ε j)) ∧ Q.card ≤ 3 * m j := by
    intro j
    obtain ⟨Q, hQ, h1, h2, h3⟩ := exists_gap_island (S.P (n j)) (x (n j)) (hεab j)
      (by have := hm1 j; omega) (hma j) (hmb j)
    exact ⟨Q, hQ, h1, h2, by have := hmid j; omega⟩
  choose Q hQisl hQa hQb hQc using step2
  have hQcard : ∀ j, j + 1 ≤ (Q j).card := fun j => by
    have := hQa j
    have := countIn_le_card (x (n j)) (Q j) (Metric.ball a (ε j))
    have := hm1 j
    omega
  have hQne : ∀ j, (Q j).Nonempty := fun j => Finset.card_pos.mp (by have := hQcard j; omega)
  have hQF : ∀ j, InF k M (Q j) := fun j => (S.inF (n j)).island (hQisl j)
  have hQR : ∀ j, ∀ p ∈ Q j, x (n j) p ∈ Icc (-R) R := fun j p hp =>
    hR (n j) p ((hQisl j).1 hp)
  -- Step 3: a subsequential limit, with atoms at `a` and at `b`.
  obtain ⟨φ, μ, hφ, hμ⟩ := exists_subseq_tendsto_empiricalPM (fun j => ⇑(x (n j))) Q hQne
    isCompact_Icc hQR
  let S' : FSeq k M := ⟨fun j => Q (φ j), fun j => hQF (φ j), fun j => hQne (φ j),
    tendsto_atTop_mono (fun j => le_trans (hφ.id_le j) (by have := hQcard (φ j); omega))
      tendsto_id⟩
  have hatom : ∀ c, (c = a ∨ c = b) → 0 < (μ : Measure ℝ) {c} := by
    intro c hc
    refine measure_singleton_pos hμ (c := 1/3) (by norm_num) (fun δ hδ => ?_)
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_div_succ_le (e := e) hδ)] with j hj
    have hsub : Metric.ball c (ε (φ j)) ⊆ Metric.closedBall c δ :=
      Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hj)
    have h1 := countIn_mono (x (n (φ j))) (Q (φ j)) hsub
    have h2 : m (φ j) ≤ countIn (x (n (φ j))) (Q (φ j)) (Metric.ball c (ε (φ j))) := by
      rcases hc with rfl | rfl
      · exact hQa (φ j)
      · exact hQb (φ j)
    have h3 := hQc (φ j)
    have h4 : ((Q (φ j)).card : ℝ) ≤
        3 * countIn (x (n (φ j))) (Q (φ j)) (Metric.closedBall c δ) := by
      exact_mod_cast (show (Q (φ j)).card ≤ 3 * countIn (x (n (φ j))) (Q (φ j))
        (Metric.closedBall c δ) by omega)
    linarith
  exact hab.ne (at_most_one_atom hk hM S' (fun j => x (n (φ j))) hμ a b
    (hatom a (Or.inl rfl)) (hatom b (Or.inr rfl)))

/-! ### The second assertion: the strip estimate -/

/-- The island of `exists_strip_island`, mapped by `Ψ₄ ∘ T` where `T` is an affine change of
coordinates with first coordinate `s`. The first coordinate becomes `X = s/(s+4) ∈ [-3, 1]`;
points with `s < -1/2` go to `X ≤ -1/7`, points with `s > 1/2` to `X ≥ 1/9`, and only points with
`|s| ≤ 1/2` go to `|X| < 1/10`. (The paper uses `Ψ₁(s + 3, t)`, and `Ψ₄(s, t)` is its image
under the affine map `(x, y) ↦ (4x - 3, y)`.) -/
theorem exists_strip_image {k M : ℕ} {P : Finset Pt} (hP : InF k M P) (s : Pt →ᵃ[ℝ] ℝ)
    (hs3 : ∀ p ∈ P, -3 ≤ s p)
    (h1 : 1 ≤ (P.filter (fun p => s p < -1/2)).card)
    (hle : (P.filter (fun p => s p < -1/2)).card ≤ (P.filter (fun p => 1/2 < s p)).card) :
    ∃ Q : Finset Pt, InF k M Q ∧ (P.filter (fun p => s p < -1/2)).card ≤ Q.card ∧
      Q.card ≤ 2 * (P.filter (fun p => s p < -1/2)).card +
        (P.filter (fun p => |s p| ≤ 1/2)).card ∧
      (∀ p ∈ Q, fstA p ∈ Icc (-3) 1) ∧
      (P.filter (fun p => s p < -1/2)).card ≤ countIn fstA Q (Icc (-3) (-1/7)) ∧
      (P.filter (fun p => s p < -1/2)).card ≤ countIn fstA Q (Icc (1/9) 1) ∧
      countIn fstA Q (Metric.ball 0 (1/10)) ≤ (P.filter (fun p => |s p| ≤ 1/2)).card := by
  obtain ⟨Q₀, hQ₀isl, hsub, hright, hcard⟩ := exists_strip_island P s h1 hle
  have hQ₀P : Q₀ ⊆ P := hQ₀isl.1
  obtain ⟨p, hp⟩ := Finset.card_pos.mp
    (show 0 < (P.filter (fun p => s p < -1/2)).card by omega)
  obtain ⟨q, hq⟩ := Finset.card_pos.mp
    (show 0 < (P.filter (fun p => 1/2 < s p)).card by omega)
  have hpq : s p ≠ s q := by
    have h1 := (Finset.mem_filter.mp hp).2
    have h2 := (Finset.mem_filter.mp hq).2
    intro h
    linarith
  obtain ⟨T, hT⟩ := exists_affineEquiv_fst s hpq
  obtain ⟨g, e⟩ := btwEquivOn_Psi (show (0 : ℝ) < 4 by norm_num)
  have hTH : ((Q₀.image T : Finset Pt) : Set Pt) ⊆ halfGt 4 := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    show -4 < (T w).1
    rw [hT]
    linarith [hs3 w (hQ₀P hw)]
  have hinjT : InjOn (⇑T) (Q₀ : Set Pt) := T.injective.injOn
  have hinjPsi : InjOn (Psi 4) ((Q₀.image T : Finset Pt) : Set Pt) := e.injOn.mono hTH
  have hval : ∀ w, (Psi 4 (T w)).1 = s w / (s w + 4) := fun w => by
    simp only [Psi, hT]
  have hcount : ∀ S : Set ℝ, countIn fstA ((Q₀.image T).image (Psi 4)) S =
      countIn (fun w => s w / (s w + 4)) Q₀ S := by
    intro S
    rw [countIn_image _ hinjPsi, countIn_image _ hinjT]
    exact countIn_congr (fun w _ => hval w) S
  have hcardQ : ((Q₀.image T).image (Psi 4)).card = Q₀.card := by
    rw [Finset.card_image_of_injOn hinjPsi, Finset.card_image_of_injective _ T.injective]
  refine ⟨(Q₀.image T).image (Psi 4),
    e.inF_image hTH (inF_map_affineEquiv T (hP.island hQ₀isl)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcardQ]; exact Finset.card_le_card hsub
  · rw [hcardQ]; exact hcard
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    show (Psi 4 (T w)).1 ∈ Icc (-3) 1
    rw [hval]
    exact psi4_bounds (hs3 w (hQ₀P hw))
  · rw [hcount, countIn_eq_card_filter]
    refine Finset.card_le_card (fun w hw => ?_)
    obtain ⟨hwP, hws⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_filter.mpr ⟨hsub hw, ?_⟩
    exact ⟨(psi4_bounds (hs3 w hwP)).1, psi4_left (hs3 w hwP) hws⟩
  · rw [hcount, countIn_eq_card_filter]
    refine hright.trans (Finset.card_le_card (fun w hw => ?_))
    obtain ⟨hwQ, hws⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_filter.mpr ⟨hwQ, ?_⟩
    exact ⟨psi4_right hws, (psi4_bounds (hs3 w (hQ₀P hwQ))).2⟩
  · rw [hcount]
    refine Finset.card_le_card (fun w hw => ?_)
    obtain ⟨hwQ, hwb⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hQ₀P hwQ, psi4_mid (hs3 w (hQ₀P hwQ)) hwb⟩

end StripGap

open StripGap

/-- **Lemma 11** (strip gap), first assertion: the support of every weak limit of bounded coordinate
distributions of sets in `𝓕` is an interval (possibly a point). -/
theorem support_interval {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) (S : FSeq k M)
    (x : ℕ → Pt →ᵃ[ℝ] ℝ) (R : ℝ) (hR : ∀ n, ∀ p ∈ S.P n, x n p ∈ Icc (-R) R)
    {ν : ProbabilityMeasure ℝ}
    (hlim : Tendsto (fun n => empiricalPM (x n) (S.P n) (S.nonempty n)) atTop (𝓝 ν))
    {a b t : ℝ} (ha : InSupport (ν : Measure ℝ) a) (hb : InSupport (ν : Measure ℝ) b)
    (hat : a ≤ t) (htb : t ≤ b) : InSupport (ν : Measure ℝ) t := by
  by_contra ht
  obtain ⟨a', b', hab', ha', hb', hgap⟩ := exists_gap ha hb hat htb ht
  exact false_of_gap hk hM S x R hR hlim hab' ha' hb' hgap

/-- **Lemma 11** (strip gap), second assertion. There is `A = A(k,M) ≥ 1` such that for all
`P ∈ 𝓕` and affine `s` with `s ≥ -3` on `P`: if `N₋ ≤ N₊` then `N₋ ≤ A (1 + N₀)`, where
`N₋, N₀, N₊` count the points with `s < -1/2`, `|s| ≤ 1/2`, `s > 1/2`. -/
theorem strip_gap {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ P : Finset Pt, InF k M P → ∀ s : Pt →ᵃ[ℝ] ℝ,
      (∀ p ∈ P, -3 ≤ s p) →
      (P.filter (fun p => s p < -1/2)).card ≤ (P.filter (fun p => 1/2 < s p)).card →
      (P.filter (fun p => s p < -1/2)).card ≤
        A * (1 + (P.filter (fun p => |s p| ≤ 1/2)).card) := by
  by_contra hcon
  push Not at hcon
  choose P hPF s hs3 hle hlt using fun j : ℕ => hcon (j + 1) (by omega)
  -- Step 1: the transformed islands.
  have step : ∀ j : ℕ, ∃ Q : Finset Pt, InF k M Q ∧ j + 1 ≤ Q.card ∧
      (∀ p ∈ Q, fstA p ∈ Icc (-3) 1) ∧
      Q.card ≤ 3 * countIn fstA Q (Icc (-3) (-1/7)) ∧
      Q.card ≤ 3 * countIn fstA Q (Icc (1/9) 1) ∧
      (j + 1) * countIn fstA Q (Metric.ball 0 (1/10)) ≤ Q.card := by
    intro j
    have hl := hlt j
    set Nm := ((P j).filter (fun p => s j p < -1/2)).card with hNm
    set N0 := ((P j).filter (fun p => |s j p| ≤ 1/2)).card with hN0def
    have hN0 : (j + 1) * N0 < Nm := by nlinarith
    have hN0' : N0 < Nm := by nlinarith
    have hj : j + 1 ≤ Nm := by nlinarith
    obtain ⟨Q, hQF, hQ1, hQ2, hQ3, hQ4, hQ5, hQ6⟩ :=
      exists_strip_image (hPF j) (s j) (hs3 j) (by omega) (hle j)
    refine ⟨Q, hQF, by omega, hQ3, by omega, by omega, ?_⟩
    calc (j + 1) * countIn fstA Q (Metric.ball 0 (1/10)) ≤ (j + 1) * N0 :=
          Nat.mul_le_mul_left _ hQ6
      _ ≤ Q.card := by omega
  choose Q hQF hQcard hQmem hQl hQr hQm using step
  have hQne : ∀ j, (Q j).Nonempty := fun j =>
    Finset.card_pos.mp (by have := hQcard j; omega)
  -- Step 2: a subsequential limit of the `X`-distributions.
  obtain ⟨φ, μ, hφ, hμ⟩ := exists_subseq_tendsto_empiricalPM (fun _ => ⇑fstA) Q hQne
    (isCompact_Icc (a := (-3 : ℝ)) (b := 1)) hQmem
  let S' : FSeq k M := ⟨fun j => Q (φ j), fun j => hQF (φ j), fun j => hQne (φ j),
    tendsto_atTop_mono (fun j => le_trans (hφ.id_le j) (by have := hQcard (φ j); omega))
      tendsto_id⟩
  have hpos : ∀ F : Set ℝ, IsClosed F → (∀ j, (Q j).card ≤ 3 * countIn fstA (Q j) F) →
      0 < (μ : Measure ℝ) F := by
    intro F hF hcnt
    have := le_toReal_of_eventually_le_countIn hμ hF (r := 1/3) (Eventually.of_forall (fun j => by
      have : ((Q (φ j)).card : ℝ) ≤ 3 * countIn fstA (Q (φ j)) F := by
        exact_mod_cast hcnt (φ j)
      linarith))
    exact (ENNReal.toReal_pos_iff.mp (by linarith)).1
  obtain ⟨a, ha, haS⟩ := exists_inSupport_of_pos _ (hpos _ isClosed_Icc hQl)
  obtain ⟨b, hb, hbS⟩ := exists_inSupport_of_pos _ (hpos _ isClosed_Icc hQr)
  -- Step 3: no mass near `X = 0`.
  have h0 : (μ : Measure ℝ) (Metric.ball 0 (1/10)) = 0 := by
    refine measure_eq_zero_of_isOpen hμ Metric.isOpen_ball (fun r hr => ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop N)] with j hj
    have h1 : (((φ j + 1) * countIn fstA (Q (φ j)) (Metric.ball 0 (1/10)) : ℕ) : ℝ) ≤
        (Q (φ j)).card := by exact_mod_cast hQm (φ j)
    push_cast at h1
    have h2 : (N : ℝ) ≤ φ j := by exact_mod_cast hj
    rw [div_lt_iff₀ hr] at hN
    have h3 : (0 : ℝ) ≤ countIn fstA (Q (φ j)) (Metric.ball 0 (1/10)) := Nat.cast_nonneg _
    have h4 : 1 ≤ ((φ j : ℝ) + 1) * r := by nlinarith [mul_le_mul_of_nonneg_right h2 hr.le]
    show (countIn fstA (Q (φ j)) (Metric.ball 0 (1/10)) : ℝ) ≤ r * (Q (φ j)).card
    calc (countIn fstA (Q (φ j)) (Metric.ball 0 (1/10)) : ℝ)
        = countIn fstA (Q (φ j)) (Metric.ball 0 (1/10)) * 1 := (mul_one _).symm
      _ ≤ countIn fstA (Q (φ j)) (Metric.ball 0 (1/10)) * (((φ j : ℝ) + 1) * r) :=
          mul_le_mul_of_nonneg_left h4 h3
      _ = (((φ j : ℝ) + 1) * countIn fstA (Q (φ j)) (Metric.ball 0 (1/10))) * r := by ring
      _ ≤ (Q (φ j)).card * r := mul_le_mul_of_nonneg_right h1 hr.le
      _ = r * (Q (φ j)).card := mul_comm _ _
  -- Step 4: the support has a gap, contradicting the first assertion.
  have hS0 := support_interval hk hM S' (fun _ => fstA) 3
    (fun j p hp => by
      have := hQmem (φ j) p hp
      exact ⟨by linarith [this.1], by linarith [this.2]⟩)
    hμ haS hbS (show a ≤ 0 by linarith [ha.2]) (show (0 : ℝ) ≤ b by linarith [hb.1])
  have := hS0 (1/10) (by norm_num)
  rw [h0] at this
  exact lt_irrefl 0 this

end BLBC
