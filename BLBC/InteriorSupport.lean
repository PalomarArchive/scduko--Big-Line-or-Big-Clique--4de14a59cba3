/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.StripGap

@[expose] public section

/-!
# Lemma 12 (interior support)

Paper reference: §6.1, Lemma 12 (`lem:interior-support`).

Proof (as in the paper).
1. Sets of increasing size, with an injective linear coordinate on each, give by Lemma 9 slabs
   (consecutive blocks, hence islands) of size `Ω(n)` whose rescaled coordinate, with values in
   `[0, 1]`, has an atomless (so not purely atomic) limit. Lemma 7 applied to these blocks gives
   islands, in a fixed square after affine changes of coordinates, whose empirical measures
   converge to a measure `μ` giving mass `0` to every line (`exists_null_lines_limit`).
2. The support of `μ` is convex (`convex_support`). Otherwise an affine change of coordinates
   puts two support points at `(0, 0)` and `(1, 0)` and a point `(s, 0)`, `0 < s < 1`, outside
   the support. The islands cut out by a thin closed rectangle around the segment have size
   `Ω(n)`; along a subsequence their first coordinates converge to a limit charging
   neighborhoods of both endpoints but not a neighborhood of `s`, contrary to Lemma 11
   (`inSupport_mid`). The paper's rotation is replaced by an affine change of coordinates, and no
   null-boundary condition is needed: we use a subsequential (Prokhorov) limit and the counting
   Portmanteau inequalities.
3. A convex set with empty interior in the plane lies in a line; the support has full measure,
   so it lies in no line (`interior_nonempty_of_convex`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BLBC

open scoped Classical

namespace InteriorSupport

/-! ### Helpers -/

/-- Support points are carried to support points by continuous maps. -/
theorem inSupport_map {μ : Measure Pt} {f : Pt → Pt} (hf : Continuous f) {z : Pt}
    (hz : InSupport μ z) : InSupport (μ.map f) (f z) := by
  intro ε hε
  rw [Measure.map_apply hf.measurable Metric.isOpen_ball.measurableSet]
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuous_iff.mp hf z ε hε
  exact (hz δ hδ).trans_le (measure_mono (fun w hw => hδf w hw))

/-- Affine coordinates in which two given distinct points are `(0, 0)` and `(1, 0)`. -/
theorem exists_affineEquiv_std {p q : Pt} (hpq : p ≠ q) :
    ∃ A : Pt ≃ᵃ[ℝ] Pt, A p = 0 ∧ A q = (1, 0) := by
  obtain ⟨d1, hd1⟩ : ∃ d1 : ℝ, d1 = q.1 - p.1 := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ d2 : ℝ, d2 = q.2 - p.2 := ⟨_, rfl⟩
  have hD : d1 ^ 2 + d2 ^ 2 ≠ 0 := by
    intro h0
    apply hpq
    have h1 : d1 = 0 := by nlinarith [sq_nonneg d1, sq_nonneg d2]
    have h2 : d2 = 0 := by nlinarith [sq_nonneg d1, sq_nonneg d2]
    ext <;> linarith
  have hdet : d1 / (d1 ^ 2 + d2 ^ 2) * (-d1 / (d1 ^ 2 + d2 ^ 2)) -
      d2 / (d1 ^ 2 + d2 ^ 2) * (d2 / (d1 ^ 2 + d2 ^ 2)) ≠ 0 := by
    have e : d1 / (d1 ^ 2 + d2 ^ 2) * (-d1 / (d1 ^ 2 + d2 ^ 2)) -
        d2 / (d1 ^ 2 + d2 ^ 2) * (d2 / (d1 ^ 2 + d2 ^ 2)) = -(1 / (d1 ^ 2 + d2 ^ 2)) := by
      field_simp
      ring
    rw [e]
    simpa using hD
  refine ⟨(AffineEquiv.constVAdd ℝ Pt (-p)).trans (mat2Equiv _ _ _ _ hdet).toAffineEquiv, ?_, ?_⟩
  · simp
  · simp only [AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply, vadd_eq_add,
      LinearEquiv.coe_toAffineEquiv, mat2Equiv_apply, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
      Prod.snd_neg]
    have e1 : -p.1 + q.1 = d1 := by rw [hd1]; ring
    have e2 : -p.2 + q.2 = d2 := by rw [hd2]; ring
    rw [e1, e2]
    ext
    · field_simp
    · field_simp
      ring

/-- A convex support of a probability measure giving mass `0` to every line has nonempty
interior. -/
theorem interior_nonempty_of_convex {μ : Measure Pt} [IsProbabilityMeasure μ]
    (hconv : Convex ℝ {z | InSupport μ z}) (hlines : ∀ L, IsLine L → μ L = 0) :
    (interior {z | InSupport μ z}).Nonempty := by
  rw [hconv.interior_nonempty_iff_affineSpan_eq_top]
  by_contra hne
  obtain ⟨z0, -, hz0⟩ := exists_inSupport_of_pos μ (s := univ) (by simp)
  have hdir : vectorSpan ℝ {z | InSupport μ z} ≠ ⊤ := by
    intro h
    apply hne
    rw [← AffineSubspace.direction_eq_top_iff_of_nonempty
      ⟨z0, subset_affineSpan ℝ _ hz0⟩, direction_affineSpan]
    exact h
  obtain ⟨f, hf0, hfle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hdir)
  have hfw : ∀ w : Pt, f w = f (1, 0) * w.1 + f (0, 1) * w.2 := by
    intro w
    have : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hL : IsLine {w : Pt | f (1, 0) * w.1 + f (0, 1) * w.2 = f z0} := by
    refine ⟨f (1, 0), f (0, 1), f z0, ?_, rfl⟩
    intro h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    apply hf0
    ext
    · simp only at h1; simp [h1]
    · simp only at h2; simp [h2]
  have hTL : {z | InSupport μ z} ⊆ {w : Pt | f (1, 0) * w.1 + f (0, 1) * w.2 = f z0} := by
    intro w hw
    have hmem := hfle (vsub_mem_vectorSpan ℝ hw hz0)
    rw [LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero] at hmem
    simp only [mem_ofPred_eq]
    rw [← hfw w, hmem]
  have hTc : μ {z | InSupport μ z}ᶜ = 0 :=
    measure_eq_zero_of_forall_not_inSupport μ (fun z hz => hz)
  have hLc := measure_mono_null (compl_subset_compl.mpr hTL) hTc
  have h1 : μ univ ≤ 0 := by
    calc μ univ ≤ μ _ + μ _ :=
          measure_univ_le_add_compl {w : Pt | f (1, 0) * w.1 + f (0, 1) * w.2 = f z0}
      _ = 0 := by rw [hlines _ hL, hLc, add_zero]
  simp at h1

/-! ### The support is convex -/

set_option maxHeartbeats 1000000 in
/-- **No gap on a segment** (standard coordinates). If `(0,0)` and `(1,0)` are support points of
the limit `ν` of the empirical measures of `A(Pₙ)`, then so is `(s, 0)` for `0 < s < 1`.
Otherwise the islands cut out by the thin rectangle `[-1, 2] × [-η, η]` (in the coordinates
given by `A`) have first coordinates whose subsequential limit charges neighborhoods of `0`
and of `1` but not a neighborhood of `s`, contrary to Lemma 11. -/
theorem inSupport_mid {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) (S : FSeq k M) (A : Pt ≃ᵃ[ℝ] Pt)
    {ν : ProbabilityMeasure Pt}
    (hlim : Tendsto (fun n => empiricalPM A (S.P n) (S.nonempty n)) atTop (𝓝 ν))
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (h0 : InSupport (ν : Measure Pt) 0) (h1 : InSupport (ν : Measure Pt) (1, 0)) :
    InSupport (ν : Measure Pt) (s, 0) := by
  by_contra hs
  obtain ⟨ε, hε, hε0⟩ := (not_inSupport_iff _ _).mp hs
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (ε / 2) (min (s / 2) ((1 - s) / 2)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]; exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hηε : η ≤ ε / 2 := by rw [hη]; exact min_le_left _ _
  have hηs : η ≤ s / 2 := by rw [hη]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hηs' : η ≤ (1 - s) / 2 := by rw [hη]; exact (min_le_right _ _).trans (min_le_right _ _)
  -- the rectangle and the islands
  obtain ⟨C, hC⟩ : ∃ C : Set Pt, C = {w | -1 ≤ w.1 ∧ w.1 ≤ 2 ∧ |w.2| ≤ η} := ⟨_, rfl⟩
  have hCc : Convex ℝ C := by
    rw [hC]
    intro p hp q hq a b ha hb hab
    simp only [mem_ofPred_eq, abs_le] at hp hq ⊢
    obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
    obtain ⟨hq1, hq2, hq3, hq4⟩ := hq
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left hp1 ha, mul_le_mul_of_nonneg_left hq1 hb]
    · nlinarith [mul_le_mul_of_nonneg_left hp2 ha, mul_le_mul_of_nonneg_left hq2 hb]
    · nlinarith [mul_le_mul_of_nonneg_left hp3 ha, mul_le_mul_of_nonneg_left hq3 hb]
    · nlinarith [mul_le_mul_of_nonneg_left hp4 ha, mul_le_mul_of_nonneg_left hq4 hb]
  obtain ⟨xA, hxA⟩ : ∃ xA : Pt →ᵃ[ℝ] ℝ, ∀ w, xA w = (A w).1 :=
    ⟨(AffineMap.fst : Pt →ᵃ[ℝ] ℝ).comp (A : Pt →ᵃ[ℝ] Pt), fun w => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → Finset Pt, Q = fun n => (S.P n).filter (fun w => A w ∈ C) :=
    ⟨_, rfl⟩
  have hQmem : ∀ n w, w ∈ Q n ↔ w ∈ S.P n ∧ A w ∈ C := fun n w => by
    rw [hQ]; exact Finset.mem_filter
  have hQisl : ∀ n, IsIsland (S.P n) (Q n) := fun n =>
    ⟨fun w hw => ((hQmem n w).mp hw).1, (A : Pt →ᵃ[ℝ] Pt) ⁻¹' C, hCc.affine_preimage _, by
      ext w
      simp only [Finset.mem_coe, mem_inter_iff, hQmem, mem_preimage, AffineEquiv.coe_toAffineMap]⟩
  have hQcard : ∀ n, (Q n).card ≤ (S.P n).card := fun n => by
    rw [hQ]; exact Finset.card_filter_le _ _
  have hQR : ∀ n, ∀ w ∈ Q n, xA w ∈ Icc (-2 : ℝ) 2 := fun n w hw => by
    have hC' := ((hQmem n w).mp hw).2
    rw [hC] at hC'
    obtain ⟨h1, h2, -⟩ := hC'
    rw [hxA]
    exact ⟨by linarith, h2⟩
  -- comparing counts
  have hc0 : ∀ n, countIn A (S.P n) (Metric.ball 0 η) ≤
      countIn xA (Q n) (Metric.closedBall 0 η) := by
    intro n
    unfold countIn
    refine Finset.card_le_card (fun w hw => ?_)
    obtain ⟨hwP, hwb⟩ := Finset.mem_filter.mp hw
    rw [Metric.mem_ball, dist_pt] at hwb
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, max_lt_iff, abs_lt] at hwb
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hwb
    refine Finset.mem_filter.mpr ⟨(hQmem n w).mpr ⟨hwP, ?_⟩, ?_⟩
    · rw [hC]
      refine ⟨by linarith, by linarith, ?_⟩
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    · rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, hxA, abs_le]
      exact ⟨by linarith, by linarith⟩
  have hc1 : ∀ n, countIn A (S.P n) (Metric.ball (1, 0) η) ≤
      countIn xA (Q n) (Metric.closedBall 1 η) := by
    intro n
    unfold countIn
    refine Finset.card_le_card (fun w hw => ?_)
    obtain ⟨hwP, hwb⟩ := Finset.mem_filter.mp hw
    rw [Metric.mem_ball, dist_pt] at hwb
    simp only [sub_zero, max_lt_iff, abs_lt] at hwb
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hwb
    refine Finset.mem_filter.mpr ⟨(hQmem n w).mpr ⟨hwP, ?_⟩, ?_⟩
    · rw [hC]
      refine ⟨by linarith, by linarith, ?_⟩
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    · rw [Metric.mem_closedBall, Real.dist_eq, hxA, abs_le]
      exact ⟨by linarith, by linarith⟩
  have hcm : ∀ n, countIn xA (Q n) (Metric.ball s η) ≤
      countIn A (S.P n) (Metric.closedBall (s, 0) η) := by
    intro n
    unfold countIn
    refine Finset.card_le_card (fun w hw => ?_)
    obtain ⟨hwQ, hwb⟩ := Finset.mem_filter.mp hw
    obtain ⟨hwP, hwC⟩ := (hQmem n w).mp hwQ
    rw [hC] at hwC
    obtain ⟨-, -, h3⟩ := hwC
    rw [Metric.mem_ball, Real.dist_eq, hxA] at hwb
    refine Finset.mem_filter.mpr ⟨hwP, ?_⟩
    rw [Metric.mem_closedBall, dist_pt]
    simp only [sub_zero]
    exact max_le hwb.le h3
  -- the limit masses
  have hνmid : (ν : Measure Pt) (Metric.closedBall (s, 0) η) = 0 :=
    measure_mono_null (Metric.closedBall_subset_ball (by linarith)) hε0
  have hp0 := ENNReal.toReal_pos (h0 η hη0).ne' (measure_ne_top _ _)
  have hp1 := ENNReal.toReal_pos (h1 η hη0).ne' (measure_ne_top _ _)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min ((ν : Measure Pt) (Metric.ball 0 η)).toReal
      ((ν : Measure Pt) (Metric.ball (1, 0) η)).toReal / 2 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact half_pos (lt_min hp0 hp1)
  have hra : r < ((ν : Measure Pt) (Metric.ball 0 η)).toReal := by
    rw [hr]; linarith [min_le_left ((ν : Measure Pt) (Metric.ball 0 η)).toReal
      ((ν : Measure Pt) (Metric.ball (1, 0) η)).toReal]
  have hrb : r < ((ν : Measure Pt) (Metric.ball (1, 0) η)).toReal := by
    rw [hr]; linarith [min_le_right ((ν : Measure Pt) (Metric.ball 0 η)).toReal
      ((ν : Measure Pt) (Metric.ball (1, 0) η)).toReal]
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_lt_countIn_of_isOpen hlim Metric.isOpen_ball hra).and
      (eventually_lt_countIn_of_isOpen hlim Metric.isOpen_ball hrb))
  have hbig0 : ∀ n, r * (S.P (n + N)).card <
      countIn xA (Q (n + N)) (Metric.closedBall 0 η) := fun n => by
    have h := (hN (n + N) (Nat.le_add_left N n)).1
    have h' : (countIn A (S.P (n + N)) (Metric.ball 0 η) : ℝ) ≤
        countIn xA (Q (n + N)) (Metric.closedBall 0 η) := by exact_mod_cast hc0 (n + N)
    linarith
  have hbig1 : ∀ n, r * (S.P (n + N)).card <
      countIn xA (Q (n + N)) (Metric.closedBall 1 η) := fun n => by
    have h := (hN (n + N) (Nat.le_add_left N n)).2
    have h' : (countIn A (S.P (n + N)) (Metric.ball (1, 0) η) : ℝ) ≤
        countIn xA (Q (n + N)) (Metric.closedBall 1 η) := by exact_mod_cast hc1 (n + N)
    linarith
  have hbigQ : ∀ n, r * (S.P (n + N)).card < (Q (n + N)).card := fun n => by
    have h := hbig0 n
    have h' : (countIn xA (Q (n + N)) (Metric.closedBall 0 η) : ℝ) ≤ (Q (n + N)).card := by
      exact_mod_cast countIn_le_card _ _ _
    linarith
  have hQne : ∀ n, (Q (n + N)).Nonempty := fun n => by
    rw [← Finset.card_pos]
    have h := hbigQ n
    have : (0 : ℝ) ≤ r * (S.P (n + N)).card := by positivity
    exact_mod_cast this.trans_lt h
  -- a subsequential limit of the first coordinates on the islands
  obtain ⟨ψ, ν1, hψ, hν1⟩ := exists_subseq_tendsto_empiricalPM (fun _ => ⇑xA)
    (fun n => Q (n + N)) hQne (K := Icc (-2 : ℝ) 2) isCompact_Icc
    (fun n w hw => hQR (n + N) w hw)
  have hψN : Tendsto (fun n => ψ n + N) atTop atTop :=
    (tendsto_add_atTop_nat N).comp hψ.tendsto_atTop
  let S' : FSeq k M := ⟨fun n => Q (ψ n + N), fun n => (S.inF _).island (hQisl _),
    fun n => hQne (ψ n),
    tendsto_card_of_ge (g := fun n => (S.P (ψ n + N)).card) hr0 (S.card_tendsto.comp hψN)
      (fun n => (hbigQ (ψ n)).le)⟩
  have hQrS : ∀ n, r * (Q (ψ n + N)).card ≤ r * (S.P (ψ n + N)).card := fun n =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast hQcard _) hr0.le
  -- mass near `0` and near `1`
  have hpos : ∀ c : ℝ, (∀ n, r * (S.P (ψ n + N)).card ≤
      countIn xA (Q (ψ n + N)) (Metric.closedBall c η)) →
      0 < (ν1 : Measure ℝ) (Metric.closedBall c η) := by
    intro c hc
    have hle := le_toReal_of_eventually_le_countIn hν1 Metric.isClosed_closedBall (r := r)
      (Eventually.of_forall (fun n => (hQrS n).trans (hc n)))
    refine pos_iff_ne_zero.mpr (fun h => ?_)
    rw [h, ENNReal.toReal_zero] at hle
    linarith
  obtain ⟨a, ha_mem, ha⟩ := exists_inSupport_of_pos _
    (hpos 0 (fun n => (hbig0 (ψ n)).le))
  obtain ⟨b, hb_mem, hb⟩ := exists_inSupport_of_pos _
    (hpos 1 (fun n => (hbig1 (ψ n)).le))
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ha_mem hb_mem
  -- no mass near `s`
  have hmid : (ν1 : Measure ℝ) (Metric.ball s η) = 0 := by
    refine measure_eq_zero_of_isOpen hν1 Metric.isOpen_ball (fun r' hr' => ?_)
    have e := eventually_countIn_lt_of_isClosed hlim Metric.isClosed_closedBall
      (r := r' * r) (by rw [hνmid, ENNReal.toReal_zero]; positivity)
    filter_upwards [hψN.eventually e] with n hn
    have h1 : (countIn xA (Q (ψ n + N)) (Metric.ball s η) : ℝ) ≤
        countIn A (S.P (ψ n + N)) (Metric.closedBall (s, 0) η) := by exact_mod_cast hcm _
    have h2 := hbigQ (ψ n)
    have h3 : r' * (r * (S.P (ψ n + N)).card) ≤ r' * (Q (ψ n + N)).card :=
      mul_le_mul_of_nonneg_left h2.le hr'.le
    show (countIn xA (Q (ψ n + N)) (Metric.ball s η) : ℝ) ≤ r' * (Q (ψ n + N)).card
    nlinarith
  have hst := support_interval hk hM S' (fun _ => xA) 2 (fun n w hw => hQR _ w hw) hν1 (t := s)
    ha hb (by linarith) (by linarith)
  exact (hst η hη0).ne' hmid

/-- **The support is convex** (paper: "We claim `supp μ` is convex"). This uses only Lemma 11
and the convergence `μ_{Pₙ} → μ`. -/
theorem convex_support {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) (S : FSeq k M)
    {μ : ProbabilityMeasure Pt}
    (hlim : Tendsto (fun n => empiricalPM id (S.P n) (S.nonempty n)) atTop (𝓝 μ)) :
    Convex ℝ {z | InSupport (μ : Measure Pt) z} := by
  intro p hp q hq a b ha hb hab
  by_cases hpq : p = q
  · rw [hpq, ← add_smul, hab, one_smul]; exact hq
  obtain ⟨A, hAp, hAq⟩ := exists_affineEquiv_std hpq
  have hAc : Continuous A := AffineMap.continuous_of_finiteDimensional (A : Pt →ᵃ[ℝ] Pt)
  have hAsc : Continuous A.symm :=
    AffineMap.continuous_of_finiteDimensional (A.symm : Pt →ᵃ[ℝ] Pt)
  have hlimA : Tendsto (fun n => empiricalPM A (S.P n) (S.nonempty n)) atTop
      (𝓝 (μ.map A)) := tendsto_empiricalPM_comp hlim hAc
  have hmapμ : ((μ.map A : ProbabilityMeasure Pt) : Measure Pt) = (μ : Measure Pt).map A :=
    ProbabilityMeasure.toMeasure_map _
  have h0 : InSupport ((μ.map A : ProbabilityMeasure Pt) : Measure Pt) 0 := by
    rw [hmapμ, ← hAp]; exact inSupport_map hAc hp
  have h1 : InSupport ((μ.map A : ProbabilityMeasure Pt) : Measure Pt) (1, 0) := by
    rw [hmapμ, ← hAq]; exact inSupport_map hAc hq
  have hcombo : A (a • p + b • q) = (b, 0) := by
    have := Convex.combo_affine_apply (f := (A : Pt →ᵃ[ℝ] Pt)) (x := p) (y := q) hab
    rw [AffineEquiv.coe_toAffineMap] at this
    rw [this, hAp, hAq]
    ext <;> simp
  show InSupport _ (a • p + b • q)
  rcases hb.lt_or_eq with hb0 | hb0
  · rcases (show b ≤ 1 by linarith).lt_or_eq with hb1 | hb1
    · have key := inSupport_mid hk hM S A hlimA hb0 hb1 h0 h1
      rw [hmapμ, ← hcombo] at key
      have h2 := inSupport_map hAsc key
      have hid : (A.symm ∘ A : Pt → Pt) = id := funext A.symm_apply_apply
      rwa [Measure.map_map hAsc.measurable hAc.measurable, hid, Measure.map_id,
        A.symm_apply_apply] at h2
    · have ha0 : a = 0 := by linarith
      rw [ha0, hb1, zero_smul, one_smul, zero_add]
      exact hq
  · have ha1 : a = 1 := by linarith
    rw [ha1, ← hb0, zero_smul, one_smul, add_zero]
    exact hp

/-! ### Assembling the proof -/

/-- An atomless probability measure is not purely atomic. -/
theorem not_purelyAtomic_of_atomless {ν : ProbabilityMeasure ℝ} (h : Atomless (ν : Measure ℝ)) :
    ¬ PurelyAtomic (ν : Measure ℝ) := by
  intro hpa
  have h1 : nonatomicPart (ν : Measure ℝ) = (ν : Measure ℝ) := by
    unfold nonatomicPart
    have : {z | (ν : Measure ℝ) {z} = 0} = univ := eq_univ_of_forall h
    rw [this, Measure.restrict_univ]
  unfold PurelyAtomic at hpa
  rw [h1] at hpa
  have h2 := measure_univ (μ := (ν : Measure ℝ))
  rw [hpa] at h2
  simp at h2

/-- Steps 1–2 of the paper's proof: Lemma 9 and Lemma 7 give sets in `𝓕` in a fixed square
whose empirical measures converge to a measure giving mass `0` to every line. -/
theorem exists_null_lines_limit {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M)
    (hunb : ∀ N : ℕ, ∃ P : Finset Pt, InF k M P ∧ N ≤ P.card) :
    ∃ (S : FSeq k M) (R : ℝ) (μ : ProbabilityMeasure Pt),
      (∀ n, (S.P n : Set Pt) ⊆ square R) ∧
      Tendsto (fun n => empiricalPM id (S.P n) (S.nonempty n)) atTop (𝓝 μ) ∧
      (∀ L, IsLine L → (μ : Measure Pt) L = 0) := by
  -- sets of increasing size, with injective coordinates
  choose P hP using hunb
  let S₀ : FSeq k M := ⟨fun n => P (n + 1), fun n => (hP (n + 1)).1,
    fun n => Finset.card_pos.mp (by have := (hP (n + 1)).2; omega),
    tendsto_atTop_mono (fun n => le_trans (Nat.le_succ n) (hP (n + 1)).2) tendsto_id⟩
  have hx : ∀ n, ∃ x : Pt →ᵃ[ℝ] ℝ, InjOn x (S₀.P n) := fun n => by
    obtain ⟨t, ht⟩ := exists_injOn_lin (S₀.P n)
    exact ⟨(lin t).toAffineMap, ht⟩
  choose x hxinj using hx
  -- Lemma 9: blocks with an atomless limit
  obtain ⟨c, φ, α, β, ν, hB, hc, hφ, hαβ, -, -, hcard, hν, hat⟩ := atomless_block hk hM S₀ x hxinj
  have hBisl : ∀ n, IsIsland (S₀.P (φ n)) (slab (S₀.P (φ n)) (x (φ n)) (α n) (β n)) := fun n =>
    ⟨Finset.filter_subset _ _, (x (φ n)) ⁻¹' Icc (α n) (β n),
      (convex_Icc _ _).affine_preimage _, by
        ext p
        simp only [slab, Finset.coe_filter, mem_ofPred_eq, mem_inter_iff, Finset.mem_coe,
          mem_preimage, mem_Icc]⟩
  let S₁ : FSeq k M := ⟨fun n => slab (S₀.P (φ n)) (x (φ n)) (α n) (β n),
    fun n => (S₀.inF _).island (hBisl n), hB,
    tendsto_card_of_ge (g := fun n => (S₀.P (φ n)).card) hc (S₀.card_tendsto.comp hφ.tendsto_atTop)
      hcard⟩
  -- the rescaled coordinates, with values in `[0, 1]`
  have hy : ∀ n, ∃ y : Pt →ᵃ[ℝ] ℝ, ∀ p, y p = (x (φ n) p - α n) / (β n - α n) := fun n =>
    ⟨(β n - α n)⁻¹ • (x (φ n) - AffineMap.const ℝ Pt (α n)), fun p => by
      simp [div_eq_inv_mul]⟩
  choose y hy using hy
  have hlimy : Tendsto (fun n => empiricalPM (y n) (S₁.P n) (S₁.nonempty n)) atTop (𝓝 ν) := by
    refine hν.congr (fun n => ?_)
    have : (fun p => (x (φ n) p - α n) / (β n - α n)) = ⇑(y n) := funext (fun p => (hy n p).symm)
    simp only [this]
    rfl
  have hyR : ∀ n, ∀ p ∈ S₁.P n, y n p ∈ Icc (-1 : ℝ) 1 := by
    intro n p hp
    have hp' : p ∈ slab (S₀.P (φ n)) (x (φ n)) (α n) (β n) := hp
    simp only [slab, Finset.mem_filter] at hp'
    obtain ⟨-, h1, h2⟩ := hp'
    have hd : 0 < β n - α n := sub_pos.mpr (hαβ n)
    rw [hy n p]
    constructor
    · have : 0 ≤ (x (φ n) p - α n) / (β n - α n) := div_nonneg (by linarith) hd.le
      linarith
    · rw [div_le_one hd]; linarith
  -- Lemma 7: islands converging to a measure giving mass `0` to every line
  obtain ⟨c', R', φ', W, A, μ, hW, hc', hφ', hWisl, hWcard, hWsq, hμ, hlines⟩ :=
    marginal_dichotomy_islands hk hM S₁ y 1 hyR hlimy (not_purelyAtomic_of_atomless hat)
  let S₂ : FSeq k M := ⟨fun n => (W n).image (A n),
    fun n => inF_map_affineEquiv (A n) ((S₁.inF (φ' n)).island (hWisl n)),
    fun n => (hW n).image _,
    Tendsto.congr (fun n => (Finset.card_image_of_injective _ (A n).injective).symm)
      (tendsto_card_of_ge (g := fun n => (S₁.P (φ' n)).card) hc'
        (S₁.card_tendsto.comp hφ'.tendsto_atTop) hWcard)⟩
  refine ⟨S₂, R', μ, fun n => hWsq n, ?_, hlines⟩
  refine hμ.congr (fun n => ?_)
  exact (empiricalPM_image id (A n).injective.injOn (hW n) (S₂.nonempty n)).symm

end InteriorSupport

open InteriorSupport

/-- **Lemma 12** (interior support). If `𝓕` contains arbitrarily large sets, there are `Pₙ ∈ 𝓕`
in a fixed square whose empirical measures converge to a measure giving mass `0` to every line
and whose support has nonempty interior. -/
theorem interior_support {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M)
    (hunb : ∀ N : ℕ, ∃ P : Finset Pt, InF k M P ∧ N ≤ P.card) :
    ∃ (S : FSeq k M) (R : ℝ) (μ : ProbabilityMeasure Pt),
      (∀ n, (S.P n : Set Pt) ⊆ square R) ∧
      Tendsto (fun n => empiricalPM id (S.P n) (S.nonempty n)) atTop (𝓝 μ) ∧
      (∀ L, IsLine L → (μ : Measure Pt) L = 0) ∧
      (interior {z | InSupport (μ : Measure Pt) z}).Nonempty := by
  obtain ⟨S, R, μ, hsq, hlim, hlines⟩ := exists_null_lines_limit hk hM hunb
  exact ⟨S, R, μ, hsq, hlim, hlines,
    interior_nonempty_of_convex (convex_support hk hM S hlim) hlines⟩

end BLBC
