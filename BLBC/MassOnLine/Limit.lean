/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.MassOnLine.Finite
public import BLBC.Empirical

@[expose] public section

/-!
# Lemma 5 (mass on a line): the limit argument

Paper reference: §3.2, proof of Lemma 5.

`mass_on_line_side` bounds the nonatomic mass on the line from the mass on one side of it. We
follow the paper with one simplification of bookkeeping: instead of a strip width `εₙ ↓ 0`
chosen along the sequence, we fix a strip `|h| ≤ t = e²` and a threshold `s = e`
(`e = eSeq m`), choose `m` large (depending only on the limit `λ`), and then `n` large. The
interpolation bound `|x(r) - x(q)| ≤ 2t/(s-t) ≤ 4e` replaces `2εₙ/(√εₙ - εₙ)`.

Also, instead of intervals with null endpoints we use a uniform grid of cells `[i/N, (i+1)/N)`;
cells with large mass on the line are discarded. Lower bounds for counts come from open cells,
upper bounds from closed cells (Portmanteau).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BLBC

open scoped Classical

namespace MassOnLine

/-! ### Small facts -/

/-- An extended real squeezed between `-e m` and `e m` for all `m` is zero. -/
theorem ereal_eq_zero_of_forall {x : EReal}
    (h : ∀ m : ℕ, ((-eSeq m : ℝ) : EReal) ≤ x ∧ x ≤ ((eSeq m : ℝ) : EReal)) : x = 0 := by
  induction x using EReal.rec with
  | bot => exact absurd (h 0).1 (by simp)
  | top => exact absurd (h 0).2 (by simp)
  | coe r =>
    have hr : ∀ m, |r| ≤ eSeq m := fun m => by
      obtain ⟨h1, h2⟩ := h m
      rw [EReal.coe_le_coe_iff] at h1 h2
      exact abs_le.mpr ⟨h1, h2⟩
    by_contra hne
    have hne' : r ≠ 0 := fun h0 => hne (by simp [h0])
    obtain ⟨m, hm⟩ := exists_eSeq_lt (abs_pos.mpr hne')
    exact absurd (hr m) (not_le.mpr hm)

/-- A real number above `α - c (e m)` for all `m` is above `α`. -/
theorem le_of_forall_eSeq {α y c : ℝ} (hc : 0 < c) (h : ∀ m, α - c * eSeq m ≤ y) : α ≤ y := by
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hm⟩ := exists_eSeq_lt (div_pos (sub_pos.mpr hlt) hc)
  have := h m
  rw [lt_div_iff₀ hc] at hm
  linarith

/-! ### Grids for an atomless measure on the line -/

/-- For an atomless finite measure on `ℝ`, all cells of a fine enough grid of `[0,1]` are
light. -/
theorem exists_fine_grid (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hat : ∀ x, ρ {x} = 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ N : ℕ, 0 < N ∧ ∀ i : ℕ, i < N →
      (ρ (Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N))).toReal < ε := by
  have hr : ∀ x : ℝ, ∃ r > 0, ρ (Metric.closedBall x r) < ENNReal.ofReal ε := by
    intro x
    have ht := tendsto_measure_cthickening_of_isCompact (μ := ρ) (isCompact_singleton (x := x))
    rw [hat x] at ht
    have hev := ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ / 2, by positivity, ?_⟩
    have := hball (y := δ / 2)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
    rwa [Metric.cthickening_singleton _ (by positivity)] at this
  choose r hr0 hrε using hr
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := Icc (0 : ℝ) 1)
    (c := fun x => Metric.ball x (r x)) isCompact_Icc (fun x => Metric.isOpen_ball)
    (fun y _ => mem_iUnion.mpr ⟨y, Metric.mem_ball_self (hr0 y)⟩)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N + 1, Nat.succ_pos N, fun i hi => ?_⟩
  have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hi' : (i : ℝ) + 1 ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hi
  have hmem : (i : ℝ) / ((N + 1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hN1]; linarith
  obtain ⟨x, hx⟩ := hleb _ hmem
  have hsub : Icc ((i : ℝ) / ((N + 1 : ℕ) : ℝ)) (((i : ℝ) + 1) / ((N + 1 : ℕ) : ℝ)) ⊆
      Metric.closedBall x (r x) := by
    intro y hy
    apply Metric.ball_subset_closedBall
    apply hx
    rw [Metric.mem_ball, Real.dist_eq]
    have hlen : ((i : ℝ) + 1) / ((N + 1 : ℕ) : ℝ) - (i : ℝ) / ((N + 1 : ℕ) : ℝ) < δ := by
      rw [← sub_div, add_sub_cancel_left]
      push_cast
      linarith
    rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]
  have := (measure_mono hsub).trans_lt (hrε x)
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr this |>.trans_le
    (le_of_eq (ENNReal.toReal_ofReal hε.le))

/-- The closed cells of a grid cover `[0,1]`. -/
theorem Icc_subset_biUnion_cells {N : ℕ} (hN : 0 < N) :
    Icc (0 : ℝ) 1 ⊆ ⋃ i ∈ Finset.range N, Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N) := by
  intro x hx
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set i := min ⌊x * N⌋₊ (N - 1) with hi
  have hiN : i < N := by omega
  refine mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hiN, ?_, ?_⟩
  · rw [div_le_iff₀ hN']
    calc (i : ℝ) ≤ ⌊x * N⌋₊ := by exact_mod_cast min_le_left _ _
      _ ≤ x * N := Nat.floor_le (by nlinarith [hx.1])
  · rw [le_div_iff₀ hN']
    rcases le_or_gt ⌊x * N⌋₊ (N - 1) with h | h
    · have : i = ⌊x * N⌋₊ := min_eq_left h
      rw [this]
      exact (Nat.lt_floor_add_one _).le
    · have : i = N - 1 := min_eq_right h.le
      rw [this]
      have : ((N - 1 : ℕ) : ℝ) + 1 = N := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]
      nlinarith [hx.2]

/-- Closed cells overlap only at endpoints: the total mass of all closed cells is at most twice
the total mass. -/
theorem sum_cells_le (ρ : Measure ℝ) [IsFiniteMeasure ρ] {N : ℕ} (hN : 0 < N) :
    ∑ i ∈ Finset.range N, ρ (Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N)) ≤ 2 * ρ univ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hsplit : ∀ i : ℕ, Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N) =
      Ico ((i : ℝ) / N) (((i : ℝ) + 1) / N) ∪ {((i : ℝ) + 1) / N} := by
    intro i
    rw [Ico_union_right]
    rw [div_le_div_iff_of_pos_right hN']; linarith
  calc ∑ i ∈ Finset.range N, ρ (Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N))
      ≤ ∑ i ∈ Finset.range N, (ρ (Ico ((i : ℝ) / N) (((i : ℝ) + 1) / N)) +
          ρ {((i : ℝ) + 1) / N}) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [hsplit i]
        exact measure_union_le _ _
    _ = ρ (⋃ i ∈ Finset.range N, Ico ((i : ℝ) / N) (((i : ℝ) + 1) / N)) +
          ρ (⋃ i ∈ Finset.range N, ({((i : ℝ) + 1) / N} : Set ℝ)) := by
        rw [Finset.sum_add_distrib, measure_biUnion_finset, measure_biUnion_finset]
        · intro i _ j _ hij
          refine disjoint_singleton.mpr (fun h => hij ?_)
          have := (div_left_inj₀ hN'.ne').mp h
          exact_mod_cast (add_right_cancel this)
        · exact fun _ _ => measurableSet_singleton _
        · intro i _ j _ hij
          refine Set.disjoint_left.mpr (fun x hxi hxj => hij ?_)
          rcases lt_trichotomy i j with h | h | h
          · have : ((i : ℝ) + 1) / N ≤ j / N := by
              rw [div_le_div_iff_of_pos_right hN']; exact_mod_cast h
            linarith [hxi.2, hxj.1]
          · exact h
          · have : ((j : ℝ) + 1) / N ≤ i / N := by
              rw [div_le_div_iff_of_pos_right hN']; exact_mod_cast h
            linarith [hxj.2, hxi.1]
        · exact fun _ _ => measurableSet_Ico
    _ ≤ ρ univ + ρ univ := add_le_add (measure_mono (subset_univ _)) (measure_mono (subset_univ _))
    _ = 2 * ρ univ := by rw [two_mul]

/-- **Choice of cells** (paper: "finitely many disjoint closed intervals `I_j` ... with
`ρ(I_j) < ζ` and `∑ ρ(I_j) > a/2`"). Here `ρ` is the distribution on the line and `ρ' ≤ ρ` its
atomless part. -/
theorem exists_good_cells (ρ ρ' : Measure ℝ) [IsFiniteMeasure ρ] [IsFiniteMeasure ρ']
    (hat : ∀ x, ρ' {x} = 0) (hsupp : ρ' (Icc 0 1)ᶜ = 0) (hρ : ρ univ ≤ 1)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ (N : ℕ) (J : Finset ℕ), 0 < N ∧ J ⊆ Finset.range N ∧
      (∀ i ∈ J, (ρ (Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N))).toReal < ζ) ∧
      (ρ' univ).toReal / 2 ≤ ∑ i ∈ J, (ρ' (Ioo ((i : ℝ) / N) (((i : ℝ) + 1) / N))).toReal := by
  set a := (ρ' univ).toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  rcases ha0.eq_or_lt with ha0' | hapos
  · refine ⟨1, ∅, one_pos, Finset.empty_subset _, by simp, ?_⟩
    rw [← ha0']; simp
  obtain ⟨N, hN, hgrid⟩ := exists_fine_grid ρ' hat (ε := a * ζ / 4) (by positivity)
  set cell : ℕ → Set ℝ := fun i => Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N) with hcell
  set J := (Finset.range N).filter (fun i => (ρ (cell i)).toReal < ζ) with hJ
  set B := (Finset.range N).filter (fun i => ¬ (ρ (cell i)).toReal < ζ) with hB
  refine ⟨N, J, hN, Finset.filter_subset _ _, fun i hi => (Finset.mem_filter.mp hi).2, ?_⟩
  -- open and closed cells have the same `ρ'`-mass
  have hoc : ∀ i : ℕ, (ρ' (Ioo ((i : ℝ) / N) (((i : ℝ) + 1) / N))).toReal =
      (ρ' (cell i)).toReal := by
    intro i
    congr 1
    refine le_antisymm (measure_mono Ioo_subset_Icc_self) ?_
    calc ρ' (cell i) ≤ ρ' (Ioo ((i : ℝ) / N) (((i : ℝ) + 1) / N) ∪
          ({(i : ℝ) / N} ∪ {((i : ℝ) + 1) / N})) := by
          refine measure_mono (fun x hx => ?_)
          rcases eq_or_lt_of_le hx.1 with h | h
          · exact Or.inr (Or.inl h.symm)
          rcases eq_or_lt_of_le hx.2 with h' | h'
          · exact Or.inr (Or.inr h')
          exact Or.inl ⟨h, h'⟩
      _ ≤ ρ' (Ioo ((i : ℝ) / N) (((i : ℝ) + 1) / N)) +
          (ρ' {(i : ℝ) / N} + ρ' {((i : ℝ) + 1) / N}) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ = _ := by rw [hat, hat]; simp
  -- `a ≤ ∑ ρ'(cells)`
  have hcover : a ≤ ∑ i ∈ Finset.range N, (ρ' (cell i)).toReal := by
    have h1 : ρ' univ = ρ' (Icc 0 1) := by
      rw [← measure_add_measure_compl (s := Icc (0 : ℝ) 1) measurableSet_Icc, hsupp, add_zero]
    have h2 : ρ' (Icc 0 1) ≤ ∑ i ∈ Finset.range N, ρ' (cell i) :=
      (measure_mono (Icc_subset_biUnion_cells hN)).trans (measure_biUnion_finset_le _ _)
    rw [ha, h1, ← ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun i _ => measure_ne_top _ _)) h2
  -- few bad cells
  have hBcard : ζ * B.card ≤ 2 := by
    have h1 : ∑ i ∈ B, (ρ (cell i)).toReal ≤ 2 := by
      have hs := sum_cells_le ρ hN
      have hle2 : ∑ i ∈ Finset.range N, ρ (cell i) ≤ 2 := hs.trans (by
        calc 2 * ρ univ ≤ 2 * 1 := by gcongr
          _ = 2 := mul_one 2)
      calc ∑ i ∈ B, (ρ (cell i)).toReal ≤ ∑ i ∈ Finset.range N, (ρ (cell i)).toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => ENNReal.toReal_nonneg)
        _ = (∑ i ∈ Finset.range N, ρ (cell i)).toReal :=
            (ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)).symm
        _ ≤ (2 : ℝ≥0∞).toReal := ENNReal.toReal_mono (by norm_num) hle2
        _ = 2 := by norm_num
    calc ζ * B.card = ∑ _i ∈ B, ζ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ B, (ρ (cell i)).toReal :=
          Finset.sum_le_sum (fun i hi => not_lt.mp (Finset.mem_filter.mp hi).2)
      _ ≤ 2 := h1
  have hBmass : ∑ i ∈ B, (ρ' (cell i)).toReal ≤ a / 2 := by
    calc ∑ i ∈ B, (ρ' (cell i)).toReal ≤ ∑ _i ∈ B, a * ζ / 4 :=
          Finset.sum_le_sum (fun i hi => (hgrid i (Finset.mem_range.mp
            (Finset.mem_filter.mp hi).1)).le)
      _ = B.card * (a * ζ / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ a / 2 := by nlinarith
  have hsum := Finset.sum_filter_add_sum_filter_not (Finset.range N)
    (fun i => (ρ (cell i)).toReal < ζ) (fun i => (ρ' (cell i)).toReal)
  rw [← hJ, ← hB] at hsum
  simp_rw [hoc]
  linarith

/-! ### Counting helpers -/

/-! ### The core of Lemma 5 -/

set_option maxHeartbeats 4000000 in
/-- Lemma 5 on one side of the line. `H` is a continuous height on `ℝ × ℝ̄` restricting to the
affine function `h` on points, with zero set meeting every vertical line in at most one point. If
the nonatomic part of `λ` charges `{H = 0}`, then `λ` gives no mass to `{H > 0}`. -/
theorem mass_on_line_side {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) (S : FSeq k M)
    (hx : ∀ n, ∀ p ∈ S.P n, p.1 ∈ Icc (0 : ℝ) 1)
    {lam : ProbabilityMeasure (ℝ × EReal)}
    (hlim : Tendsto (fun n => empiricalPM toRE (S.P n) (S.nonempty n)) atTop (𝓝 lam))
    (h : Pt →ᵃ[ℝ] ℝ) (H : ℝ × EReal → EReal) (hH : Continuous H)
    (hHh : ∀ p, H (toRE p) = ((h p : ℝ) : EReal))
    (hfib : ∀ x : ℝ, {z : ℝ × EReal | H z = 0 ∧ z.1 = x}.Subsingleton)
    (hL : nonatomicPart (lam : Measure (ℝ × EReal)) {z | H z = 0} ≠ 0) :
    (lam : Measure (ℝ × EReal)) {z | 0 < H z} = 0 := by
  by_contra hpos
  set lm : Measure (ℝ × EReal) := (lam : Measure (ℝ × EReal)) with hlm
  have hlim' : Tendsto (fun n => empiricalPM ((fun _ => toRE) n) (S.P n) (S.nonempty n)) atTop
      (𝓝 lam) := hlim
  ------------------------------------------------------------------
  -- Step 1: a level `t₀ > 0` with `λ(H > t₀) > 0`
  obtain ⟨t₀, ht₀, hc₁⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ lm {z | ((t₀ : ℝ) : EReal) < H z} ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hpos
    have hsub : {z | 0 < H z} ⊆ ⋃ m : ℕ, {z | ((eSeq m : ℝ) : EReal) < H z} := by
      intro z hz
      obtain ⟨r, hr0, hrz⟩ := EReal.lt_iff_exists_real_btwn.mp hz
      have hr0' : 0 < r := by exact_mod_cast hr0
      obtain ⟨m, hm⟩ := exists_eSeq_lt hr0'
      exact mem_iUnion.mpr ⟨m, lt_trans (EReal.coe_lt_coe_iff.mpr hm) hrz⟩
    exact measure_mono_null hsub (measure_iUnion_null (fun m => hall _ (eSeq_pos m)))
  set c₁ := (lm {z | ((t₀ : ℝ) : EReal) < H z}).toReal with hc₁def
  have hc₁pos : 0 < c₁ := ENNReal.toReal_pos hc₁ (measure_ne_top _ _)
  ------------------------------------------------------------------
  -- Step 2: the measures `ρ` (on the line) and `ρ'` (its atomless part), on the `x`-axis
  set Z : Set (ℝ × EReal) := {z | H z = 0} with hZ
  have hZc : IsClosed Z := isClosed_eq hH continuous_const
  have : IsFiniteMeasure (nonatomicPart lm) := by unfold nonatomicPart; infer_instance
  set ρ : Measure ℝ := (lm.restrict Z).map Prod.fst with hρ
  set ρ' : Measure ℝ := ((nonatomicPart lm).restrict Z).map Prod.fst with hρ'
  have hρapp : ∀ s : Set ℝ, MeasurableSet s → ρ s = lm (Prod.fst ⁻¹' s ∩ Z) := by
    intro s hs
    rw [hρ, Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs)]
  have hρ'app : ∀ s : Set ℝ, MeasurableSet s → ρ' s = nonatomicPart lm (Prod.fst ⁻¹' s ∩ Z) := by
    intro s hs
    rw [hρ', Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs)]
  have hρ'at : ∀ x, ρ' {x} = 0 := by
    intro x
    rw [hρ'app _ (measurableSet_singleton x)]
    have hsub : Prod.fst ⁻¹' {x} ∩ Z ⊆ {z : ℝ × EReal | H z = 0 ∧ z.1 = x} :=
      fun z hz => ⟨hz.2, hz.1⟩
    rcases (hfib x).eq_empty_or_singleton with he | ⟨z0, hz0⟩
    · rw [he] at hsub; exact measure_mono_null hsub measure_empty
    · rw [hz0] at hsub; exact measure_mono_null hsub (nonatomicPart_singleton _ _)
  have hF : IsClosed (Prod.fst ⁻¹' Icc (0 : ℝ) 1 : Set (ℝ × EReal)) :=
    isClosed_Icc.preimage continuous_fst
  have hlamF : lm (Prod.fst ⁻¹' Icc (0 : ℝ) 1)ᶜ = 0 :=
    measure_compl_eq_zero_of_forall_mem hlim' hF
      (Eventually.of_forall fun n p hp => hx n p hp)
  have hsupp : ρ' (Icc 0 1)ᶜ = 0 := by
    rw [hρ'app _ measurableSet_Icc.compl]
    refine measure_mono_null inter_subset_left ?_
    exact le_antisymm ((Measure.le_iff'.mp (nonatomicPart_le lm) _).trans (le_of_eq hlamF))
      zero_le
  have hρ1 : ρ univ ≤ 1 := by
    rw [hρapp _ MeasurableSet.univ]
    exact prob_le_one
  set a := (ρ' univ).toReal with ha
  have hapos : 0 < a := by
    rw [ha, hρ'app _ MeasurableSet.univ, preimage_univ, univ_inter]
    exact ENNReal.toReal_pos hL (measure_ne_top _ _)
  ------------------------------------------------------------------
  -- Step 3: constants and the cells
  set K : ℝ := (k : ℝ) with hK
  have hKpos : 0 < K := by rw [hK]; exact_mod_cast (show 0 < k by omega)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  set δ := min (c₁ / 2) (a / (64 * K * M)) with hδ
  have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδc : δ < c₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδa : δ ≤ a / (64 * K * M) := min_le_right _ _
  set ζ := δ * a / (128 * K * M) with hζ
  have hζpos : 0 < ζ := by positivity
  obtain ⟨N, J, hN, -, hJsmall, hJmass⟩ := exists_good_cells ρ ρ' hρ'at hsupp hρ1 hζpos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set α : ℕ → ℝ := fun i => (i : ℝ) / N with hα
  set β : ℕ → ℝ := fun i => ((i : ℝ) + 1) / N with hβ
  ------------------------------------------------------------------
  -- Step 4: the strip parameters `e = eSeq m`, `t = e²`, `s = e`, `τ = 4e`
  set As : ℕ → Set (ℝ × EReal) := fun m =>
    H ⁻¹' Icc (((-(eSeq m) ^ 2 : ℝ)) : EReal) ((eSeq m : ℝ) : EReal) with hAs
  set Vs : ℕ → ℕ → Set (ℝ × EReal) := fun i m =>
    H ⁻¹' Icc (((-(eSeq m) ^ 2 : ℝ)) : EReal) (((eSeq m) ^ 2 : ℝ) : EReal) ∩
      Prod.fst ⁻¹' Icc (α i - 4 * eSeq m) (β i + 4 * eSeq m) with hVs
  have hsq_le : ∀ m, (eSeq m) ^ 2 ≤ eSeq m := fun m => by
    have := eSeq_le_half m; have := eSeq_pos m; nlinarith
  have hAs_closed : ∀ m, IsClosed (As m) := fun m => isClosed_Icc.preimage hH
  have hVs_closed : ∀ i m, IsClosed (Vs i m) := fun i m =>
    (isClosed_Icc.preimage hH).inter (isClosed_Icc.preimage continuous_fst)
  have hsq_anti : Antitone (fun m => (eSeq m) ^ 2) := fun m m' hmm' => by
    have := eSeq_anti hmm'; have := eSeq_pos m'
    simp only
    nlinarith
  have hAs_anti : Antitone As := by
    intro m m' hmm' z hz
    simp only [hAs, mem_preimage, mem_Icc] at hz ⊢
    refine ⟨le_trans ?_ hz.1, hz.2.trans ?_⟩
    · exact EReal.coe_le_coe_iff.mpr (by have := hsq_anti hmm'; simp only at this; linarith)
    · exact EReal.coe_le_coe_iff.mpr (eSeq_anti hmm')
  have hVs_anti : ∀ i, Antitone (Vs i) := by
    intro i m m' hmm' z hz
    simp only [hVs, mem_inter_iff, mem_preimage, mem_Icc] at hz ⊢
    have h1 := hsq_anti hmm'
    have h2 := eSeq_anti hmm'
    simp only at h1
    refine ⟨⟨le_trans ?_ hz.1.1, hz.1.2.trans ?_⟩, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
    · exact EReal.coe_le_coe_iff.mpr (by linarith)
    · exact EReal.coe_le_coe_iff.mpr h1
  have hAs_inter : (⋂ m, As m) = Z := by
    ext z
    simp only [hAs, mem_iInter, mem_preimage, mem_Icc, hZ, mem_ofPred_eq]
    constructor
    · intro hz
      refine ereal_eq_zero_of_forall (fun m => ⟨le_trans ?_ (hz m).1, (hz m).2⟩)
      exact EReal.coe_le_coe_iff.mpr (by linarith [hsq_le m])
    · intro hz m
      rw [hz]
      exact ⟨EReal.coe_nonpos.mpr (by nlinarith [eSeq_pos m]),
        EReal.coe_nonneg.mpr (eSeq_pos m).le⟩
  have hVs_inter : ∀ i, (⋂ m, Vs i m) = Prod.fst ⁻¹' Icc (α i) (β i) ∩ Z := by
    intro i
    ext z
    simp only [hVs, mem_iInter, mem_inter_iff, mem_preimage, mem_Icc, hZ, mem_ofPred_eq]
    constructor
    · intro hz
      refine ⟨⟨?_, ?_⟩, ereal_eq_zero_of_forall (fun m => ⟨le_trans ?_ (hz m).1.1,
        (hz m).1.2.trans ?_⟩)⟩
      · exact le_of_forall_eSeq (c := 4) (by norm_num) (fun m => (hz m).2.1)
      · have := le_of_forall_eSeq (α := -β i) (y := -z.1) (c := 4) (by norm_num)
          (fun m => by linarith [(hz m).2.2])
        linarith
      · exact EReal.coe_le_coe_iff.mpr (by linarith [hsq_le m])
      · exact EReal.coe_le_coe_iff.mpr (hsq_le m)
    · rintro ⟨⟨h1, h2⟩, hz⟩ m
      rw [hz]
      have := eSeq_pos m
      exact ⟨⟨EReal.coe_nonpos.mpr (by nlinarith), EReal.coe_nonneg.mpr (by positivity)⟩,
        by linarith, by linarith⟩
  have hA_ev : ∀ᶠ m in atTop, lm (As m) < lm Z + ENNReal.ofReal (δ / 8) := by
    have ht := tendsto_measure_iInter_atTop (μ := lm)
      (fun m => (hAs_closed m).measurableSet.nullMeasurableSet) hAs_anti
      ⟨0, measure_ne_top _ _⟩
    rw [hAs_inter] at ht
    exact ht.eventually (gt_mem_nhds (ENNReal.lt_add_right (measure_ne_top _ _)
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'))
  have hV_ev : ∀ i ∈ J, ∀ᶠ m in atTop, lm (Vs i m) < ENNReal.ofReal ζ := by
    intro i hi
    have ht := tendsto_measure_iInter_atTop (μ := lm)
      (fun m => (hVs_closed i m).measurableSet.nullMeasurableSet) (hVs_anti i)
      ⟨0, measure_ne_top _ _⟩
    rw [hVs_inter i] at ht
    refine ht.eventually (gt_mem_nhds ?_)
    rw [← hρapp _ measurableSet_Icc]
    exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr (hJsmall i hi)
  have ht_ev : ∀ᶠ m in atTop, eSeq m < t₀ := eventually_eSeq_lt ht₀
  obtain ⟨m, hAm, htm, hVm⟩ :=
    (hA_ev.and (ht_ev.and ((eventually_all_finset J).mpr hV_ev))).exists
  set e := eSeq m with he
  have hepos : 0 < e := eSeq_pos m
  have hehalf : e ≤ 1 / 2 := eSeq_le_half m
  set t := e ^ 2 with ht
  set s := e with hs
  set τ := 4 * e with hτ
  have htpos : 0 < t := by positivity
  have hts : t < s := by rw [ht, hs]; nlinarith
  have htt₀ : t ≤ t₀ := by rw [ht]; nlinarith
  have hτ2 : 2 * t ≤ τ * (s - t) := by rw [ht, hs, hτ]; nlinarith
  ------------------------------------------------------------------
  -- Step 5: the counting inequalities for large `n`
  set G₀ : Set (ℝ × EReal) := {z | ((t₀ : ℝ) : EReal) < H z} with hG₀
  set O : ℕ → Set (ℝ × EReal) := fun i =>
    H ⁻¹' Ioo ((-t : ℝ) : EReal) ((t : ℝ) : EReal) ∩ Prod.fst ⁻¹' Ioo (α i) (β i) with hO
  set Bo : Set (ℝ × EReal) := H ⁻¹' Ioo ((-t : ℝ) : EReal) ((t : ℝ) : EReal) with hBo
  have hG₀open : IsOpen G₀ := isOpen_lt continuous_const hH
  have hOopen : ∀ i, IsOpen (O i) := fun i =>
    (isOpen_Ioo.preimage hH).inter (isOpen_Ioo.preimage continuous_fst)
  have hBoopen : IsOpen Bo := isOpen_Ioo.preimage hH
  have hZBo : Z ⊆ Bo := by
    intro z hz
    simp only [hZ, mem_ofPred_eq] at hz
    simp only [hBo, mem_preimage, mem_Ioo, hz]
    exact ⟨EReal.coe_neg'.mpr (by linarith), EReal.coe_pos.mpr htpos⟩
  have hOρ' : ∀ i, (ρ' (Ioo (α i) (β i))).toReal ≤ (lm (O i)).toReal := by
    intro i
    rw [hρ'app _ measurableSet_Ioo]
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    refine (Measure.le_iff'.mp (nonatomicPart_le lm) _).trans (measure_mono ?_)
    rintro z ⟨hz1, hz2⟩
    exact ⟨hZBo hz2, hz1⟩
  set η := min (δ / 16) (a / (16 * ((J.card : ℝ) + 1))) with hη
  have hηpos : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η ≤ δ / 16 := min_le_left _ _
  have hη2 : (J.card : ℝ) * η ≤ a / 16 := by
    have : η ≤ a / (16 * ((J.card : ℝ) + 1)) := min_le_right _ _
    have hJ0 : (0 : ℝ) ≤ J.card := Nat.cast_nonneg _
    calc (J.card : ℝ) * η ≤ J.card * (a / (16 * ((J.card : ℝ) + 1))) := by gcongr
      _ ≤ a / 16 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (4 / δ) (8 * M * ((J.card : ℝ) + 1) / a))
  have E1 := eventually_lt_countIn_of_isOpen hlim' hG₀open (r := δ) hδc
  have E2 : ∀ᶠ n in atTop, ∀ i ∈ J, ((lm (O i)).toReal - η) * (S.P n).card <
      countIn toRE (S.P n) (O i) :=
    (eventually_all_finset J).mpr (fun i _ =>
      eventually_lt_countIn_of_isOpen hlim' (hOopen i) (by linarith))
  have E3 : ∀ᶠ n in atTop, ∀ i ∈ J, (countIn toRE (S.P n) (Vs i m) : ℝ) < ζ * (S.P n).card :=
    (eventually_all_finset J).mpr (fun i hi =>
      eventually_countIn_lt_of_isClosed hlim' (hVs_closed i m)
        ((ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr (hVm i hi)
          |>.trans_le (le_of_eq (ENNReal.toReal_ofReal hζpos.le))))
  have E4 := eventually_countIn_lt_of_isClosed hlim' (hAs_closed m)
    (r := (lm (As m)).toReal + η) (by linarith)
  have E5 := eventually_lt_countIn_of_isOpen hlim' hBoopen
    (r := (lm Bo).toReal - η) (by linarith)
  have E6 : ∀ᶠ n in atTop, N₀ ≤ (S.P n).card := S.card_tendsto.eventually_ge_atTop N₀
  obtain ⟨n, e1, e2, e3, e4, e5, e6⟩ :=
    (E1.and (E2.and (E3.and (E4.and (E5.and E6))))).exists
  ------------------------------------------------------------------
  -- Step 6: the counts at this `n`, and the finite contradiction
  set P := S.P n with hPdef
  have e1' : δ * P.card < (P.filter (fun p => t₀ < h p)).card := by
    rw [← countIn_eq_card_filter_of_iff toRE P G₀ _ (fun p _ => by
      simp only [hG₀, mem_ofPred_eq, hHh, EReal.coe_lt_coe_iff])]
    exact e1
  have e2' : ∀ i ∈ J, ((lm (O i)).toReal - η) * P.card < (P.filter (fun p => (-t < h p ∧ h p < t) ∧
      (i : ℝ) / N < p.1 ∧ p.1 < ((i : ℝ) + 1) / N)).card := by
    intro i hi
    rw [← countIn_eq_card_filter_of_iff toRE P (O i) _ (fun p _ => by
      simp only [hO, hBo, hα, hβ, mem_inter_iff, mem_preimage, mem_Ioo, hHh, EReal.coe_lt_coe_iff,
        toRE_fst])]
    exact e2 i hi
  have e3' : ∀ i ∈ J, ((P.filter (fun p => |h p| ≤ t ∧ (i : ℝ) / N - τ ≤ p.1 ∧
      p.1 ≤ ((i : ℝ) + 1) / N + τ)).card : ℝ) < δ * a / (128 * k * M) * P.card := by
    intro i hi
    rw [← countIn_eq_card_filter_of_iff toRE P (Vs i m) _ (fun p _ => by
      simp only [hVs, hα, hβ, mem_inter_iff, mem_preimage, mem_Icc, hHh, EReal.coe_le_coe_iff,
        toRE_fst, abs_le]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩)]
    exact e3 i hi
  -- the band `t < h ≤ s` is thin
  set Mid : Set (ℝ × EReal) := H ⁻¹' Ioc ((t : ℝ) : EReal) ((s : ℝ) : EReal) with hMid
  have hMidcount : countIn toRE P Mid = (P.filter (fun p => t < h p ∧ h p ≤ s)).card :=
    countIn_eq_card_filter_of_iff _ _ _ _ (fun p _ => by
      simp only [hMid, mem_preimage, mem_Ioc, hHh, EReal.coe_lt_coe_iff, EReal.coe_le_coe_iff])
  have hBoMid : countIn toRE P Bo + countIn toRE P Mid ≤ countIn toRE P (As m) := by
    rw [← countIn_union]
    · refine countIn_mono _ _ (fun z hz => ?_)
      have hst' : ((-t : ℝ) : EReal) ≤ ((t : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.mpr (by linarith)
      have hts'' : ((t : ℝ) : EReal) ≤ ((s : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr hts.le
      simp only [hAs, mem_preimage, mem_Icc]
      rcases hz with hz | hz
      · simp only [hBo, mem_preimage, mem_Ioo] at hz
        exact ⟨hz.1.le, hz.2.le.trans hts''⟩
      · simp only [hMid, mem_preimage, mem_Ioc] at hz
        exact ⟨hst'.trans hz.1.le, hz.2⟩
    · refine Set.disjoint_left.mpr (fun z hz1 hz2 => ?_)
      simp only [hBo, hMid, mem_preimage, mem_Ioo, mem_Ioc] at hz1 hz2
      exact absurd (hz1.2.trans hz2.1) (lt_irrefl _)
  have hAZ : (lm (As m)).toReal < (lm Z).toReal + δ / 8 := by
    have := (ENNReal.toReal_lt_toReal (measure_ne_top _ _)
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)).mpr hAm
    rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at this
  have hBZ : (lm Z).toReal ≤ (lm Bo).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hZBo)
  have e4' : ((P.filter (fun p => t < h p ∧ h p ≤ s)).card : ℝ) < (δ / 8 + 2 * η) * P.card := by
    have h1 : (countIn toRE P Bo : ℝ) + (P.filter (fun p => t < h p ∧ h p ≤ s)).card ≤
        countIn toRE P (As m) := by
      rw [← hMidcount]; exact_mod_cast hBoMid
    have hPc : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    have h2 : ((lm (As m)).toReal + η) * P.card ≤ ((lm Z).toReal + δ / 8 + η) * P.card := by
      gcongr
    have h3 : ((lm Z).toReal - η) * P.card ≤ ((lm Bo).toReal - η) * P.card := by
      gcongr
    have e4'' : (countIn toRE P (As m) : ℝ) < ((lm (As m)).toReal + η) * P.card := e4
    have e5'' : ((lm Bo).toReal - η) * P.card < countIn toRE P Bo := e5
    nlinarith
  have hN₀' : max (4 / δ) (8 * M * ((J.card : ℝ) + 1) / a) < P.card :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast e6)
  have hn1 : 4 < δ * P.card := by
    have := lt_of_le_of_lt (le_max_left _ _) hN₀'
    rw [div_lt_iff₀ hδpos] at this; linarith
  have hn2 : 8 * M * ((J.card : ℝ) + 1) < a * P.card := by
    have := lt_of_le_of_lt (le_max_right _ _) hN₀'
    rw [div_lt_iff₀ hapos] at this; linarith
  have hc : a / 2 ≤ ∑ i ∈ J, (lm (O i)).toReal :=
    hJmass.trans (Finset.sum_le_sum (fun i _ => hOρ' i))
  exact mass_on_line_finite hk hM (S.inF n) (hx n) h hN J (fun i => (lm (O i)).toReal) hts hτ2
    htt₀ hδpos hapos hδa hη1 hη2 hc hn1 hn2 e1' e2' e3' e4'

end MassOnLine

end BLBC
