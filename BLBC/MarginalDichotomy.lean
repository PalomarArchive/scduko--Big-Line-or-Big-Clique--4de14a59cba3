/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.PlanarAtom

@[expose] public section

/-!
# Lemma 7 (marginal dichotomy)

Paper reference: §3.3, Lemma 7 (`lem:marginal-dichotomy`).

The paper chooses, among strips `|y - L(x)| ≤ H` containing at least `(1 - δ) n` points, one of
minimal half-width. We choose instead a strip whose half-width is less than twice the infimum
(`exists_good_strip`); this suffices, since the contradiction at the end of the proof produces a
strip of half the width. The infimum is positive because a strip containing a non-collinear
triple `p, q, z` with first coordinates in `[0, 1]` has half-width at least `|cross(p, q, z)|/4`.

The comparison `β μ ≤ λ` between limits of sub-configurations and of the whole configurations is
`toReal_le_of_subset`. The lemma is proved first for coordinates with values in `[0, 1]`
(`dichotomy_of_unit_interval`), then for bounded coordinates (`dichotomy_of_bounded`); its two
assertions are `marginal_dichotomy` and `marginal_dichotomy_islands`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BLBC

open scoped Classical

namespace MarginalDichotomy

/-! ### Strips of nearly minimal width -/

/-- A strip of half-width `H` about `y = s x + t` contains no non-collinear triple whose cross
product exceeds `4H` (first coordinates in `[0,1]`). -/
theorem cross_le_of_strip {s t H : ℝ} {p q z : Pt} (hp1 : p.1 ∈ Icc (0 : ℝ) 1)
    (hq1 : q.1 ∈ Icc (0 : ℝ) 1) (hz1 : z.1 ∈ Icc (0 : ℝ) 1) (hp : |p.2 - s * p.1 - t| ≤ H)
    (hq : |q.2 - s * q.1 - t| ≤ H) (hz : |z.2 - s * z.1 - t| ≤ H) :
    |(z.2 - q.2) * (p.1 - q.1) - (p.2 - q.2) * (z.1 - q.1)| ≤ 4 * H := by
  have e : (z.2 - q.2) * (p.1 - q.1) - (p.2 - q.2) * (z.1 - q.1) =
      ((z.2 - s * z.1 - t) - (q.2 - s * q.1 - t)) * (p.1 - q.1) -
        ((p.2 - s * p.1 - t) - (q.2 - s * q.1 - t)) * (z.1 - q.1) := by ring
  rw [e]
  obtain ⟨hp1a, hp1b⟩ := hp1
  obtain ⟨hq1a, hq1b⟩ := hq1
  obtain ⟨hz1a, hz1b⟩ := hz1
  have h1 : |p.1 - q.1| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have h2 : |z.1 - q.1| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have h3 : |(z.2 - s * z.1 - t) - (q.2 - s * q.1 - t)| ≤ 2 * H :=
    (abs_sub _ _).trans (by linarith)
  have h4 : |(p.2 - s * p.1 - t) - (q.2 - s * q.1 - t)| ≤ 2 * H :=
    (abs_sub _ _).trans (by linarith)
  calc _ ≤ |((z.2 - s * z.1 - t) - (q.2 - s * q.1 - t)) * (p.1 - q.1)| +
        |((p.2 - s * p.1 - t) - (q.2 - s * q.1 - t)) * (z.1 - q.1)| := abs_sub _ _
    _ = |(z.2 - s * z.1 - t) - (q.2 - s * q.1 - t)| * |p.1 - q.1| +
        |(p.2 - s * p.1 - t) - (q.2 - s * q.1 - t)| * |z.1 - q.1| := by rw [abs_mul, abs_mul]
    _ ≤ 2 * H * 1 + 2 * H * 1 := by
        have hH : 0 ≤ H := (abs_nonneg _).trans hp
        exact add_le_add (mul_le_mul h3 h1 (abs_nonneg _) (by linarith))
          (mul_le_mul h4 h2 (abs_nonneg _) (by linarith))
    _ = 4 * H := by ring

/-- `k` points with no `k` on a line contain a non-collinear triple. -/
theorem exists_cross_ne {k : ℕ} (hk : 2 ≤ k) {P T : Finset Pt} (hP : NoKCollinear k P)
    (hTP : T ⊆ P) (hT : k ≤ T.card) :
    ∃ p ∈ T, ∃ q ∈ T, ∃ z ∈ T, (z.2 - q.2) * (p.1 - q.1) - (p.2 - q.2) * (z.1 - q.1) ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  have hsub : (T : Set Pt) ⊆ line[ℝ, q, p] := fun z hz => mem_line_of_cross hpq (h p hp q hq z hz)
  have := card_lt_of_collinear hP hTP (collinear_of_subset_line hsub)
  omega

/-- The cross product of a triple. -/
noncomputable def crossT (w : Pt × Pt × Pt) : ℝ :=
  |(w.2.2.2 - w.2.1.2) * (w.1.1 - w.2.1.1) - (w.1.2 - w.2.1.2) * (w.2.2.1 - w.2.1.1)|

/-- **Choice of the strip.** If `(1 - δ)|P| ≥ k`, there is a strip `|y - s x - t| ≤ H`, `H > 0`,
containing at least `(1 - δ)|P|` points, such that no strip of half-width `H/2` does. -/
theorem exists_good_strip {k : ℕ} (hk : 2 ≤ k) {P : Finset Pt} (hP : NoKCollinear k P)
    (hx : ∀ p ∈ P, p.1 ∈ Icc (0 : ℝ) 1) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hbig : (k : ℝ) ≤ (1 - δ) * P.card) :
    ∃ s t H : ℝ, 0 < H ∧
      (1 - δ) * P.card ≤ (P.filter (fun p => |p.2 - s * p.1 - t| ≤ H)).card ∧
      ∀ s' t' : ℝ,
        ((P.filter (fun p => |p.2 - s' * p.1 - t'| ≤ H / 2)).card : ℝ) < (1 - δ) * P.card := by
  have hPk : k ≤ P.card := by
    have : (1 - δ) * (P.card : ℝ) ≤ P.card := by nlinarith [(Nat.cast_nonneg P.card : (0:ℝ) ≤ _)]
    exact_mod_cast hbig.trans this
  set Tr := (P ×ˢ P ×ˢ P).filter (fun w => crossT w ≠ 0) with hTr
  have hmemTr : ∀ p ∈ P, ∀ q ∈ P, ∀ z ∈ P,
      (z.2 - q.2) * (p.1 - q.1) - (p.2 - q.2) * (z.1 - q.1) ≠ 0 → (p, q, z) ∈ Tr := by
    intro p hp q hq z hz hne
    rw [hTr, Finset.mem_filter]
    refine ⟨by simp [hp, hq, hz], ?_⟩
    simp only [crossT, ne_eq, abs_eq_zero]
    exact hne
  have hTrne : Tr.Nonempty := by
    obtain ⟨p, hp, q, hq, z, hz, hne⟩ := exists_cross_ne hk hP (subset_refl P) hPk
    exact ⟨_, hmemTr p hp q hq z hz hne⟩
  obtain ⟨w0, hw0, hmin⟩ := Tr.exists_min_image crossT hTrne
  have hD : 0 < crossT w0 := by
    have := (Finset.mem_filter.mp hw0).2
    exact lt_of_le_of_ne (abs_nonneg _) (Ne.symm this)
  set Fe : Set ℝ := {H | 0 ≤ H ∧ ∃ s t : ℝ,
    (1 - δ) * P.card ≤ (P.filter (fun p => |p.2 - s * p.1 - t| ≤ H)).card} with hFe
  have hlow : ∀ H ∈ Fe, crossT w0 / 4 ≤ H := by
    rintro H ⟨-, s, t, hst⟩
    have hT : k ≤ (P.filter (fun p => |p.2 - s * p.1 - t| ≤ H)).card := by
      exact_mod_cast hbig.trans hst
    obtain ⟨p, hp, q, hq, z, hz, hne⟩ := exists_cross_ne hk hP (Finset.filter_subset _ _) hT
    obtain ⟨hpP, hps⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqP, hqs⟩ := Finset.mem_filter.mp hq
    obtain ⟨hzP, hzs⟩ := Finset.mem_filter.mp hz
    have h1 := hmin _ (hmemTr p hpP q hqP z hzP hne)
    have h2 := cross_le_of_strip (hx p hpP) (hx q hqP) (hx z hzP) hps hqs hzs
    simp only [crossT] at h1 ⊢
    linarith
  have hne : Fe.Nonempty := by
    refine ⟨∑ p ∈ P, |p.2|, Finset.sum_nonneg (fun p _ => abs_nonneg _), 0, 0, ?_⟩
    have : P.filter (fun p => |p.2 - 0 * p.1 - 0| ≤ ∑ p ∈ P, |p.2|) = P := by
      apply Finset.filter_true_of_mem
      intro p hp
      simp only [zero_mul, sub_zero]
      exact Finset.single_le_sum (f := fun p : Pt => |p.2|) (fun p _ => abs_nonneg _) hp
    rw [this]
    nlinarith [(Nat.cast_nonneg P.card : (0:ℝ) ≤ _)]
  have hbdd : BddBelow Fe := ⟨0, fun H hH => hH.1⟩
  have hinf : crossT w0 / 4 ≤ sInf Fe := le_csInf hne hlow
  obtain ⟨H, hHFe, hHlt⟩ := exists_lt_of_csInf_lt hne
    (by linarith : sInf Fe < 2 * sInf Fe)
  have hHpos : 0 < H := by linarith [hlow H hHFe]
  obtain ⟨-, s, t, hst⟩ := hHFe
  refine ⟨s, t, H, hHpos, hst, fun s' t' => ?_⟩
  by_contra hcon
  push Not at hcon
  have : sInf Fe ≤ H / 2 := csInf_le hbdd ⟨by linarith, s', t', hcon⟩
  linarith

/-! ### The coordinates `(x, (y - s x - t)/H)` -/

/-- The affine coordinates `(x, (y - s x - t)/H)`. -/
noncomputable def stripMap (s t H : ℝ) (hH : H ≠ 0) : Pt ≃ᵃ[ℝ] Pt :=
  (mat2Equiv 1 0 (-s / H) (1 / H) (by simpa using hH)).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ Pt ((0 : ℝ), -t / H))

theorem stripMap_apply (s t H : ℝ) (hH : H ≠ 0) (p : Pt) :
    stripMap s t H hH p = (p.1, (p.2 - s * p.1 - t) / H) := by
  simp only [stripMap, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv, mat2Equiv_apply,
    AffineEquiv.constVAdd_apply, vadd_eq_add]
  ext
  · simp
  · simp only [Prod.snd_add]
    field_simp
    ring

/-! ### Small helpers -/

theorem convex_strip (s t H : ℝ) : Convex ℝ {p : Pt | |p.2 - s * p.1 - t| ≤ H} := by
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq, abs_le] at hp hq ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have e1 : a * t + b * t = t := by rw [← add_mul, hab, one_mul]
  have e2 : a * H + b * H = H := by rw [← add_mul, hab, one_mul]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hp.1 ha, mul_le_mul_of_nonneg_left hq.1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left hp.2 ha, mul_le_mul_of_nonneg_left hq.2 hb]

theorem countIn_le_card_filter {α : Type*} (f : Pt → α) (P : Finset Pt) (s : Set α)
    (Q : Pt → Prop) [DecidablePred Q] (h : ∀ p ∈ P, f p ∈ s → Q p) :
    countIn f P s ≤ (P.filter Q).card := by
  unfold countIn
  refine Finset.card_le_card (fun p hp => ?_)
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, h p hp.1 hp.2⟩

theorem toReal_add_compl {α : Type*} [MeasurableSpace α] (μ : ProbabilityMeasure α) {s : Set α}
    (hs : MeasurableSet s) : ((μ : Measure α) s).toReal + ((μ : Measure α) sᶜ).toReal = 1 := by
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    measure_add_measure_compl hs, measure_univ, ENNReal.toReal_one]

/-! ### The core of Lemma 7 -/

set_option maxHeartbeats 4000000 in
/-- Lemma 7 for first coordinates in `[0,1]` with limit distribution `ν`, and `δ` less than
half the nonatomic mass of `ν`: every atom of `ν` has mass at most `δ`, and there are
islands of relative size at least `1 - δ` which, in affine coordinates `(x, Y)`, lie in the unit
square and have a limit giving mass `0` to every line. -/
theorem dichotomy_of_unit_interval {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) (S : FSeq k M)
    (hx : ∀ n, ∀ p ∈ S.P n, p.1 ∈ Icc (0 : ℝ) 1) {ν : ProbabilityMeasure ℝ}
    (hlim : Tendsto (fun n => empiricalPM Prod.fst (S.P n) (S.nonempty n)) atTop (𝓝 ν))
    {δ : ℝ} (hδ : 0 < δ) (hδa : 2 * δ < (nonatomicPart (ν : Measure ℝ) univ).toReal)
    (hbig : ∀ n, (k : ℝ) ≤ (1 - δ) * (S.P n).card) :
    (∀ t, ((ν : Measure ℝ) {t}).toReal ≤ δ) ∧
    ∃ (φ : ℕ → ℕ) (W : ℕ → Finset Pt) (A : ℕ → Pt ≃ᵃ[ℝ] Pt)
      (μ : ProbabilityMeasure Pt) (hW : ∀ n, (W n).Nonempty),
      StrictMono φ ∧ (∀ n, IsIsland (S.P (φ n)) (W n)) ∧
      (∀ n, (1 - δ) * (S.P (φ n)).card ≤ (W n).card) ∧
      (∀ n, ((W n).image (A n) : Set Pt) ⊆ square 1) ∧
      Tendsto (fun n => empiricalPM (A n) (W n) (hW n)) atTop (𝓝 μ) ∧
      ∀ L, IsLine L → (μ : Measure Pt) L = 0 := by
  set νm : Measure ℝ := (ν : Measure ℝ) with hνm
  set N : Set ℝ := {t | νm {t} = 0} with hN
  have hNm : MeasurableSet N := measurableSet_setOf_measure_singleton_eq_zero νm
  have haN : (nonatomicPart νm univ).toReal = (νm N).toReal := by
    unfold nonatomicPart; rw [Measure.restrict_apply_univ]
  have hδ1 : δ < 1 / 2 := by
    have h1 : (νm N).toReal ≤ 1 := by
      rw [← toReal_add_compl ν hNm]; linarith [ENNReal.toReal_nonneg (a := νm Nᶜ)]
    linarith
  -- Step 1: strips of nearly minimal width
  have hstrip := fun n => exists_good_strip (by omega : 2 ≤ k) (S.inF n).1 (hx n) hδ.le (hbig n)
  choose s t H hH hHin hHout using hstrip
  obtain ⟨A, hAdef⟩ : ∃ A : ℕ → Pt ≃ᵃ[ℝ] Pt,
      A = fun n => stripMap (s n) (t n) (H n) (hH n).ne' := ⟨_, rfl⟩
  have hA : ∀ n p, A n p = (p.1, (p.2 - s n * p.1 - t n) / H n) := fun n p => by
    rw [hAdef]; exact stripMap_apply _ _ _ _ p
  obtain ⟨W, hWdef⟩ : ∃ W : ℕ → Finset Pt,
      W = fun n => (S.P n).filter (fun p => |p.2 - s n * p.1 - t n| ≤ H n) := ⟨_, rfl⟩
  have hWmem : ∀ n p, p ∈ W n ↔ p ∈ S.P n ∧ |p.2 - s n * p.1 - t n| ≤ H n := fun n p => by
    rw [hWdef]; exact Finset.mem_filter
  have hWsub : ∀ n, W n ⊆ S.P n := fun n p hp => ((hWmem n p).mp hp).1
  have hWcard : ∀ n, (1 - δ) * (S.P n).card ≤ (W n).card := fun n => by rw [hWdef]; exact hHin n
  have hPpos : ∀ n, (0 : ℝ) < (S.P n).card := fun n => by exact_mod_cast (S.nonempty n).card_pos
  have hWne : ∀ n, (W n).Nonempty := fun n => by
    rw [← Finset.card_pos]
    have h1 := hWcard n
    have h2 := hPpos n
    have : (0 : ℝ) < (W n).card := by nlinarith
    exact_mod_cast this
  have hWisl : ∀ n, IsIsland (S.P n) (W n) := fun n =>
    ⟨hWsub n, {p : Pt | |p.2 - s n * p.1 - t n| ≤ H n}, convex_strip _ _ _, by
      ext p; simp only [Finset.mem_coe, mem_inter_iff, hWmem, mem_ofPred_eq]⟩
  have hWsq : ∀ n, ∀ p ∈ W n, A n p ∈ square 1 := fun n p hp => by
    obtain ⟨hpP, hps⟩ := (hWmem n p).mp hp
    obtain ⟨h1, h2⟩ := hx n p hpP
    rw [hA]
    simp only [square, mem_prod, mem_Icc]
    refine ⟨⟨by linarith, h2⟩, ?_⟩
    rw [← abs_le, abs_div, abs_of_pos (hH n), div_le_one (hH n)]
    exact hps
  -- Step 2: limits along one subsequence
  obtain ⟨φ₁, lam, hφ₁, hlam⟩ := exists_subseq_tendsto_empiricalPM (fun n => toRE ∘ A n) S.P
    S.nonempty (K := Icc (0 : ℝ) 1 ×ˢ (univ : Set EReal)) (isCompact_Icc.prod isCompact_univ)
    (fun n p hp => ⟨by simp only [Function.comp_apply, toRE, hA]; exact hx n p hp, mem_univ _⟩)
  obtain ⟨β, hβI, φ₂, hφ₂, hβ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
    (x := fun n => ((W (φ₁ n)).card : ℝ) / (S.P (φ₁ n)).card) (fun n =>
      ⟨by positivity, (div_le_one (hPpos _)).mpr (by exact_mod_cast Finset.card_le_card (hWsub _))⟩)
  obtain ⟨φ₃, μ, hφ₃, hμ⟩ := exists_subseq_tendsto_empiricalPM (fun n => ⇑(A (φ₁ (φ₂ n))))
    (fun n => W (φ₁ (φ₂ n))) (fun n => hWne _) (isCompact_square 1) (fun n p hp => hWsq _ p hp)
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : ℕ → ℕ, ψ = fun n => φ₁ (φ₂ (φ₃ n)) := ⟨_, rfl⟩
  have hψm : StrictMono ψ := by rw [hψdef]; exact hφ₁.comp (hφ₂.comp hφ₃)
  have hlamψ : Tendsto (fun n => empiricalPM (toRE ∘ A (ψ n)) (S.P (ψ n)) (S.nonempty _)) atTop
      (𝓝 lam) := by
    rw [hψdef]; exact hlam.comp (hφ₂.comp hφ₃).tendsto_atTop
  have hβψ : Tendsto (fun n => ((W (ψ n)).card : ℝ) / (S.P (ψ n)).card) atTop (𝓝 β) := by
    rw [hψdef]; exact hβ.comp hφ₃.tendsto_atTop
  have hνψ : Tendsto (fun n => empiricalPM Prod.fst (S.P (ψ n)) (S.nonempty _)) atTop (𝓝 ν) :=
    hlim.comp hψm.tendsto_atTop
  have hμψ : Tendsto (fun n => empiricalPM (A (ψ n)) (W (ψ n)) (hWne _)) atTop (𝓝 μ) := by
    rw [hψdef]; exact hμ
  have hβ1 : 1 - δ ≤ β := ge_of_tendsto hβψ (Eventually.of_forall fun n =>
    (le_div_iff₀ (hPpos _)).mpr (hWcard _))
  have hβpos : 0 < β := by linarith
  -- Step 3: the first marginal and the two dominations
  set μm : Measure Pt := (μ : Measure Pt) with hμm
  have hμx : Tendsto (fun n => empiricalPM Prod.fst (W (ψ n)) (hWne _)) atTop
      (𝓝 (μ.map Prod.fst)) := by
    refine (tendsto_empiricalPM_comp hμψ continuous_fst).congr (fun n => ?_)
    congr 1
    funext p
    simp only [Function.comp_apply, hA]
  have hμxE : ∀ E, MeasurableSet E →
      (((μ.map Prod.fst : ProbabilityMeasure ℝ) : Measure ℝ) E) = μm (Prod.fst ⁻¹' E) :=
    fun E hE => by rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_fst hE]
  have hdomx : ∀ E, MeasurableSet E →
      β * (μm (Prod.fst ⁻¹' E)).toReal ≤ (νm E).toReal := fun E hE => by
    rw [← hμxE E hE]
    exact toReal_le_of_subset (fun n => hWsub (ψ n)) hμx hνψ hβψ hE
  have hμre : Tendsto (fun n => empiricalPM (toRE ∘ A (ψ n)) (W (ψ n)) (hWne _)) atTop
      (𝓝 (μ.map toRE)) := tendsto_empiricalPM_comp hμψ continuous_toRE
  have hdomre : ∀ E, MeasurableSet E →
      β * (μm (toRE ⁻¹' E)).toReal ≤ ((lam : Measure (ℝ × EReal)) E).toReal := fun E hE => by
    have := toReal_le_of_subset (fun n => hWsub (ψ n)) hμre hlamψ hβψ hE
    rwa [ProbabilityMeasure.toMeasure_map, Measure.map_apply continuous_toRE.measurable hE]
      at this
  -- Step 4: atoms of the marginal are atoms of `ν`; the marginal charges `N`
  have hF1 : ∀ x : ℝ, x ∈ N → μm (Prod.fst ⁻¹' {x}) = 0 := by
    intro x hxN
    have h := hdomx {x} (measurableSet_singleton x)
    rw [show νm {x} = 0 from hxN, ENNReal.toReal_zero] at h
    have h0 : (μm (Prod.fst ⁻¹' {x})).toReal = 0 :=
      le_antisymm (by nlinarith [ENNReal.toReal_nonneg (a := μm (Prod.fst ⁻¹' {x}))])
        ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
  have hF2 : 0 < (μm (Prod.fst ⁻¹' N)).toReal := by
    have e1 := toReal_add_compl ν hNm
    have e2 := toReal_add_compl μ (measurable_fst hNm)
    have h1 := hdomx Nᶜ hNm.compl
    rw [preimage_compl] at h1
    by_contra hle
    push Not at hle
    have : (μm (Prod.fst ⁻¹' N)).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
    rw [haN] at hδa
    nlinarith
  have hF3 : nonatomicPart μm univ ≠ 0 := by
    unfold nonatomicPart
    rw [Measure.restrict_apply_univ]
    intro h
    have hsub : Prod.fst ⁻¹' N ⊆ {z : Pt | μm {z} = 0} := by
      intro z hz
      exact measure_mono_null (fun w hw => by
        rw [mem_singleton_iff] at hw; subst hw; exact mem_singleton _) (hF1 z.1 hz)
    have := measure_mono_null hsub h
    rw [this, ENNReal.toReal_zero] at hF2
    exact lt_irrefl _ hF2
  -- Step 5: the two sequences in `𝓕` and their limits
  let SP : FSeq k M := S.mapSeq ψ hψm (fun n => A (ψ n))
  let SW : FSeq k M := {
    P := fun n => (W (ψ n)).image (A (ψ n))
    inF := fun n => inF_map_affineEquiv _ ((S.inF _).island (hWisl _))
    nonempty := fun n => (hWne _).image _
    card_tendsto := by
      refine tendsto_card_of_ge (by linarith : (0 : ℝ) < 1 - δ)
        (S.card_tendsto.comp hψm.tendsto_atTop) (fun n => ?_)
      rw [Finset.card_image_of_injective _ (A _).injective]
      exact hWcard _ }
  have hlimW : Tendsto (fun n => empiricalPM id (SW.P n) (SW.nonempty n)) atTop (𝓝 μ) :=
    hμψ.congr (fun n => (empiricalPM_image id (A (ψ n)).injective.injOn (hWne _) _).symm)
  have hlimP : Tendsto (fun n => empiricalPM toRE (SP.P n) (SP.nonempty n)) atTop (𝓝 lam) :=
    hlamψ.congr (fun n => (empiricalPM_image toRE (A (ψ n)).injective.injOn (S.nonempty _) _).symm)
  have hsqW : ∀ n, (SW.P n : Set Pt) ⊆ square 1 := fun n z hz => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    exact hWsq _ p hp
  have hxP : ∀ n, ∀ p ∈ SP.P n, p.1 ∈ Icc (0 : ℝ) 1 := fun n z hz => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    rw [hA]; exact hx _ p hp
  -- Step 6: the nonatomic part of `μ` gives mass `0` to every line
  have hF4 : ∀ L, IsLine L → nonatomicPart μm L = 0 := by
    intro L hL
    by_contra hLna
    have hsupp := mass_on_line_square hk hM SW 1 hsqW hlimW hL hLna
    obtain ⟨a', b', c', hab, hLdef⟩ := hL
    by_cases hb : b' = 0
    · -- a vertical line: then the marginal of `μ` is a point mass outside `N`
      have ha' : a' ≠ 0 := by rintro rfl; exact hab (by rw [hb])
      set x0 := c' / a'
      have hLx : L = Prod.fst ⁻¹' {x0} := by
        rw [hLdef]; ext p
        simp only [mem_ofPred_eq, hb, zero_mul, add_zero, mem_preimage, mem_singleton_iff, x0]
        constructor
        · intro h; field_simp; linarith
        · intro h; rw [h]; field_simp
      have hx0 : x0 ∉ N := by
        intro hx0N
        have h1 := hF1 x0 hx0N
        have h2 : μm univ = 0 := by
          have : μm univ ≤ μm L + μm Lᶜ := measure_univ_le_add_compl L
          rw [hsupp, add_zero, hLx, h1] at this
          exact le_antisymm this zero_le
        simp [μm] at h2
      have hNsub : Prod.fst ⁻¹' N ⊆ Lᶜ := by
        intro z hz hzL
        rw [hLx] at hzL
        simp only [mem_preimage, mem_singleton_iff] at hzL
        exact hx0 (hzL ▸ hz)
      have := measure_mono_null hNsub hsupp
      rw [this, ENNReal.toReal_zero] at hF2
      exact lt_irrefl _ hF2
    · -- a graph `y = g₁ x + g₀`
      set g1 := -a' / b'
      set g0 := c' / b'
      have hLg : ∀ p : Pt, p ∈ L ↔ p.2 = g1 * p.1 + g0 := by
        intro p
        rw [hLdef]
        simp only [mem_ofPred_eq, g1, g0]
        constructor
        · intro h; field_simp; linarith
        · intro h; rw [h]; field_simp; ring
      set G : Set (ℝ × EReal) := {z | z.2 = ((g1 * z.1 + g0 : ℝ) : EReal)} with hG
      have hGc : IsClosed G := isClosed_eq continuous_snd
        (continuous_coe_real_ereal.comp (by fun_prop))
      have hGpre : toRE ⁻¹' G = L := by
        ext p
        simp only [hG, mem_preimage, mem_ofPred_eq, toRE, EReal.coe_eq_coe_iff]
        exact (hLg p).symm
      set Nl : Set (ℝ × EReal) := {z | (lam : Measure (ℝ × EReal)) {z} = 0} with hNl
      have hNlm : MeasurableSet Nl := measurableSet_setOf_measure_singleton_eq_zero _
      have hNlc : Nlᶜ.Countable := by
        have : Nlᶜ = {z | 0 < (lam : Measure (ℝ × EReal)) {z}} := by
          ext z; simp [hNl, pos_iff_ne_zero]
        rw [this]
        exact Measure.countable_meas_pos_of_disjoint_iUnion
          (fun z => measurableSet_singleton z) (fun x y hxy => Set.disjoint_singleton.mpr hxy)
      -- `λ_na(G) ≥ β μ_na(L) > 0`
      have hnaF : IsFiniteMeasure (nonatomicPart μm) := by unfold nonatomicPart; infer_instance
      have hnull : NullSingletonClass (nonatomicPart μm) :=
        ⟨fun z => nonatomicPart_singleton μm z⟩
      have hc1 : nonatomicPart μm (toRE ⁻¹' Nlᶜ) = 0 :=
        (hNlc.preimage (fun p q hpq => by
          simp only [toRE, Prod.mk.injEq, EReal.coe_eq_coe_iff] at hpq
          exact Prod.ext hpq.1 hpq.2)).measure_zero _
      have hc2 : nonatomicPart μm L ≤ μm (toRE ⁻¹' (G ∩ Nl)) := by
        rw [preimage_inter, hGpre]
        calc nonatomicPart μm L ≤ nonatomicPart μm (L ∩ toRE ⁻¹' Nl) +
              nonatomicPart μm (toRE ⁻¹' Nlᶜ) := by
              refine (measure_mono (fun p hp => ?_)).trans (measure_union_le _ _)
              by_cases hpN : toRE p ∈ Nl
              · exact Or.inl ⟨hp, hpN⟩
              · exact Or.inr hpN
          _ = nonatomicPart μm (L ∩ toRE ⁻¹' Nl) := by rw [hc1, add_zero]
          _ ≤ μm (L ∩ toRE ⁻¹' Nl) := Measure.le_iff'.mp (nonatomicPart_le μm) _
      have hc3 := hdomre (G ∩ Nl) (hGc.measurableSet.inter hNlm)
      have hpos : 0 < (nonatomicPart μm L).toReal :=
        ENNReal.toReal_pos hLna (measure_ne_top _ _)
      have hc4 : (nonatomicPart μm L).toReal ≤ (μm (toRE ⁻¹' (G ∩ Nl))).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) hc2
      have hGna : nonatomicPart (lam : Measure (ℝ × EReal))
          {z | z.2 = ((g1 * z.1 + g0 : ℝ) : EReal)} ≠ 0 := by
        unfold nonatomicPart
        rw [Measure.restrict_apply hGc.measurableSet]
        intro h0
        rw [show {z : ℝ × EReal | z.2 = ((g1 * z.1 + g0 : ℝ) : EReal)} ∩
          {z | (lam : Measure (ℝ × EReal)) {z} = 0} = G ∩ Nl from rfl, h0,
          ENNReal.toReal_zero] at hc3
        nlinarith
      -- Lemma 5 puts all of `λ` on `G`
      have hlamG := mass_on_line hk hM SP hxP hlimP g1 g0 hGna
      -- so a strip of half the width contains more than `(1 - δ)|P|` points
      set O : Set (ℝ × EReal) := {z | (((g1 * z.1 + g0 - 1 / 2 : ℝ)) : EReal) < z.2 ∧
        z.2 < (((g1 * z.1 + g0 + 1 / 2 : ℝ)) : EReal)} with hO
      have hOo : IsOpen O := by
        refine (isOpen_lt (continuous_coe_real_ereal.comp (by fun_prop)) continuous_snd).inter
          (isOpen_lt continuous_snd (continuous_coe_real_ereal.comp (by fun_prop)))
      have hOlam : ((lam : Measure (ℝ × EReal)) O).toReal = 1 := by
        have hsub : Oᶜ ⊆ {z | z.2 ≠ ((g1 * z.1 + g0 : ℝ) : EReal)} := by
          intro z hz hzG
          apply hz
          simp only [hO, mem_ofPred_eq]
          rw [hzG]
          exact ⟨EReal.coe_lt_coe_iff.mpr (by linarith),
            EReal.coe_lt_coe_iff.mpr (by linarith)⟩
        have h0 := measure_mono_null hsub hlamG
        have e := toReal_add_compl lam hOo.measurableSet
        rw [h0, ENNReal.toReal_zero, add_zero] at e
        exact e
      have hev := eventually_lt_countIn_of_isOpen hlamψ hOo
        (show 1 - δ < ((lam : Measure (ℝ × EReal)) O).toReal by rw [hOlam]; linarith)
      obtain ⟨n, hn⟩ := hev.exists
      have hcount : countIn (toRE ∘ A (ψ n)) (S.P (ψ n)) O ≤
          ((S.P (ψ n)).filter (fun p => |p.2 - (s (ψ n) + H (ψ n) * g1) * p.1 -
            (t (ψ n) + H (ψ n) * g0)| ≤ H (ψ n) / 2)).card := by
        refine countIn_le_card_filter _ _ _ _ (fun p hpP hpO => ?_)
        simp only [Function.comp_apply, hA, toRE, hO, mem_ofPred_eq,
          EReal.coe_lt_coe_iff] at hpO
        obtain ⟨h1, h2⟩ := hpO
        have hHn := hH (ψ n)
        have hY : H (ψ n) * ((p.2 - s (ψ n) * p.1 - t (ψ n)) / H (ψ n)) =
            p.2 - s (ψ n) * p.1 - t (ψ n) := mul_div_cancel₀ _ hHn.ne'
        have h1' := mul_lt_mul_of_pos_left h1 hHn
        have h2' := mul_lt_mul_of_pos_left h2 hHn
        rw [abs_le]
        constructor <;> nlinarith
      have := hHout (ψ n) (s (ψ n) + H (ψ n) * g1) (t (ψ n) + H (ψ n) * g0)
      have hcount' : (countIn (toRE ∘ A (ψ n)) (S.P (ψ n)) O : ℝ) ≤
          ((S.P (ψ n)).filter (fun p => |p.2 - (s (ψ n) + H (ψ n) * g1) * p.1 -
            (t (ψ n) + H (ψ n) * g0)| ≤ H (ψ n) / 2)).card := by exact_mod_cast hcount
      linarith
  -- Step 7: Lemma 6 makes `μ` atomless, so it gives mass `0` to every line
  have hF5 : ¬ ∃ L, IsLine L ∧ μm Lᶜ = 0 := by
    rintro ⟨L, hL, hLc⟩
    apply hF3
    have h1 : nonatomicPart μm Lᶜ = 0 :=
      measure_mono_null (fun _ h => h) (le_antisymm
        ((Measure.le_iff'.mp (nonatomicPart_le μm) _).trans (le_of_eq hLc)) zero_le)
    exact le_antisymm ((measure_univ_le_add_compl L).trans (by rw [hF4 L hL, h1, add_zero]))
      zero_le
  have hF6 : Atomless μm := by
    rcases planar_atom hk hM SW 1 hsqW hlimW (fun h => hF3 (by rw [h]; rfl)) with h | h
    · exact absurd h hF5
    · exact h
  have hF7 : ∀ L, IsLine L → μm L = 0 := by
    intro L hL
    have := hF4 L hL
    unfold nonatomicPart at this
    have hall : {z : Pt | μm {z} = 0} = univ := by
      ext z; simp only [mem_ofPred_eq, mem_univ, iff_true]; exact hF6 z
    rwa [hall, Measure.restrict_univ] at this
  -- Step 8: atoms of `ν` have mass at most `δ`
  refine ⟨fun x0 => ?_, ψ, fun n => W (ψ n), fun n => A (ψ n), μ, fun n => hWne _, hψm,
    fun n => hWisl _, fun n => hWcard _, fun n => ?_, hμψ, hF7⟩
  · have hv : μm (Prod.fst ⁻¹' {x0}) = 0 :=
      hF7 _ ⟨1, 0, x0, by simp, by ext p; simp⟩
    have h1 := hdomx {x0}ᶜ (measurableSet_singleton x0).compl
    have e1 := toReal_add_compl ν (measurableSet_singleton x0)
    have e2 := toReal_add_compl μ (measurable_fst (measurableSet_singleton x0))
    rw [preimage_compl] at h1
    rw [hv, ENNReal.toReal_zero, zero_add] at e2
    rw [e2] at h1
    linarith
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    exact hWsq _ p hp

/-! ### Reductions -/

instance isFiniteMeasure_nonatomicPart {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] : IsFiniteMeasure (nonatomicPart μ) := by
  unfold nonatomicPart; infer_instance

theorem nonatomicPart_univ_toReal_le_one {α : Type*} [MeasurableSpace α]
    (ν : ProbabilityMeasure α) : (nonatomicPart (ν : Measure α) univ).toReal ≤ 1 := by
  have h : nonatomicPart (ν : Measure α) univ ≤ 1 :=
    (Measure.le_iff'.mp (nonatomicPart_le _) univ).trans prob_le_one
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])

/-- If the coordinates are frequently constant, the limit is a point mass. -/
theorem purelyAtomic_of_frequently_const {k M : ℕ} (S : FSeq k M) (x : ℕ → Pt →ᵃ[ℝ] ℝ)
    (R : ℝ) (hR : ∀ n, ∀ p ∈ S.P n, x n p ∈ Icc (-R) R) {ν : ProbabilityMeasure ℝ}
    (hlim : Tendsto (fun n => empiricalPM (x n) (S.P n) (S.nonempty n)) atTop (𝓝 ν))
    (hfreq : ∃ᶠ n in atTop, (x n).linear = 0) : PurelyAtomic (ν : Measure ℝ) := by
  obtain ⟨φ, hφ, hφl⟩ := extraction_of_frequently_atTop hfreq
  have hconst : ∀ n, ∀ p, x (φ n) p = x (φ n) 0 := fun n p => by
    have := congrFun (AffineMap.decomp (x (φ n))) p
    rw [this]
    simp [hφl n]
  have hcR : ∀ n, x (φ n) 0 ∈ Icc (-R) R := fun n => by
    obtain ⟨p, hp⟩ := S.nonempty (φ n)
    rw [← hconst n p]; exact hR _ p hp
  obtain ⟨c0, -, φ', hφ', hc⟩ := (isCompact_Icc (a := -R) (b := R)).tendsto_subseq hcR
  have hlim' : Tendsto (fun n => empiricalPM (x (φ (φ' n))) (S.P (φ (φ' n))) (S.nonempty _))
      atTop (𝓝 ν) := hlim.comp (hφ.comp hφ').tendsto_atTop
  have hball : ∀ ε > 0, (ν : Measure ℝ) (Metric.closedBall c0 ε) = 1 := by
    intro ε hε
    refine measure_eq_one_of_forall_mem hlim' Metric.isClosed_closedBall ?_
    filter_upwards [hc (Metric.closedBall_mem_nhds c0 hε)] with n hn p _
    rw [hconst]
    exact hn
  have hat : (ν : Measure ℝ) {c0} = 1 := by
    have ht := tendsto_measure_cthickening_of_isClosed (μ := (ν : Measure ℝ)) (s := {c0})
      ⟨1, one_pos, measure_ne_top _ _⟩ isClosed_singleton
    have ht' := ht.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    refine tendsto_nhds_unique ht' (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [Metric.cthickening_singleton _ hε.le, hball ε hε]
  unfold PurelyAtomic nonatomicPart
  rw [Measure.restrict_eq_zero]
  have hsub : {z : ℝ | (ν : Measure ℝ) {z} = 0} ⊆ {c0}ᶜ := by
    intro z hz hzc
    rw [mem_singleton_iff] at hzc
    rw [mem_ofPred_eq, hzc, hat] at hz
    exact one_ne_zero hz
  refine measure_mono_null hsub ?_
  rw [prob_compl_eq_one_sub (measurableSet_singleton c0), hat, tsub_self]

/-- Affine coordinates whose first coordinate is `(f + R)/(2R)`. -/
theorem exists_first_coord (f : Pt →ᵃ[ℝ] ℝ) (hf : f.linear ≠ 0) {R : ℝ} (hR : 0 < R) :
    ∃ A : Pt ≃ᵃ[ℝ] Pt, ∀ p, (A p).1 = (f p + R) / (2 * R) := by
  obtain ⟨v, hv⟩ : ∃ v, f.linear v ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (LinearMap.ext h)
  let s : Pt →ᵃ[ℝ] ℝ := (2 * R)⁻¹ • (f + AffineMap.const ℝ Pt R)
  have hs : ∀ p, s p = (f p + R) / (2 * R) := fun p => by
    simp [s, div_eq_inv_mul]
    ring
  have hne : s v ≠ s 0 := by
    rw [hs, hs]
    have h2R : (2 * R) ≠ 0 := by positivity
    intro h
    apply hv
    have := f.linear_apply_vsub v 0
    simp only [vsub_eq_sub, sub_zero] at this
    rw [this]
    field_simp at h
    linarith
  obtain ⟨T, hT⟩ := exists_affineEquiv_fst s hne
  exact ⟨T, fun p => (hT p).trans (hs p)⟩

/-- Lemma 7, both assertions for a given `δ`, for bounded coordinates. -/
theorem dichotomy_of_bounded {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) (S : FSeq k M)
    (x : ℕ → Pt →ᵃ[ℝ] ℝ) (R : ℝ) (hR : ∀ n, ∀ p ∈ S.P n, x n p ∈ Icc (-R) R)
    {ν : ProbabilityMeasure ℝ}
    (hlim : Tendsto (fun n => empiricalPM (x n) (S.P n) (S.nonempty n)) atTop (𝓝 ν))
    {δ : ℝ} (hδ : 0 < δ) (hδa : 2 * δ < (nonatomicPart (ν : Measure ℝ) univ).toReal) :
    (∀ t, ((ν : Measure ℝ) {t}).toReal ≤ δ) ∧
    ∃ (φ : ℕ → ℕ) (W : ℕ → Finset Pt) (A : ℕ → Pt ≃ᵃ[ℝ] Pt)
      (μ : ProbabilityMeasure Pt) (hW : ∀ n, (W n).Nonempty),
      StrictMono φ ∧ (∀ n, IsIsland (S.P (φ n)) (W n)) ∧
      (∀ n, (1 - δ) * (S.P (φ n)).card ≤ (W n).card) ∧
      (∀ n, ((W n).image (A n) : Set Pt) ⊆ square 1) ∧
      Tendsto (fun n => empiricalPM (A n) (W n) (hW n)) atTop (𝓝 μ) ∧
      ∀ L, IsLine L → (μ : Measure Pt) L = 0 := by
  -- the coordinates are eventually nonconstant
  have hev : ∀ᶠ n in atTop, (x n).linear ≠ 0 := by
    by_contra h
    rw [not_eventually] at h
    simp only [ne_eq, not_not] at h
    have := purelyAtomic_of_frequently_const S x R hR hlim h
    unfold PurelyAtomic at this
    rw [this] at hδa
    simp at hδa
    linarith
  have hδ1 : δ < 1 := by
    have := nonatomicPart_univ_toReal_le_one ν
    linarith
  have hcard : ∀ᶠ n in atTop, (k : ℝ) ≤ (1 - δ) * (S.P n).card := by
    have h1 : Tendsto (fun n => ((S.P n).card : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp S.card_tendsto
    exact (h1.const_mul_atTop (by linarith)).eventually_ge_atTop _
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hev.and hcard)
  set R' := max R 1 with hR'
  have hR'pos : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hcoord : ∀ m, ∃ A : Pt ≃ᵃ[ℝ] Pt, ∀ p, (A p).1 = (x (m + N0) p + R') / (2 * R') :=
    fun m => exists_first_coord _ (hN0 (m + N0) (by omega)).1 hR'pos
  choose A0 hA0 using hcoord
  have hshift : StrictMono (fun m : ℕ => m + N0) := fun a b h => by simp only; omega
  set S' := S.mapSeq (fun m => m + N0) hshift A0 with hS'
  have hx' : ∀ m, ∀ p ∈ S'.P m, p.1 ∈ Icc (0 : ℝ) 1 := by
    intro m z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    rw [hA0]
    obtain ⟨h1, h2⟩ := hR _ p hp
    have h1' : -R' ≤ x (m + N0) p := le_trans (neg_le_neg (le_max_left R 1)) h1
    have h2' : x (m + N0) p ≤ R' := h2.trans (le_max_left R 1)
    constructor
    · exact div_nonneg (by linarith) (by positivity)
    · rw [div_le_one (by positivity)]; linarith
  set g : ℝ → ℝ := fun u => (u + R') / (2 * R') with hg
  have hgc : Continuous g := by fun_prop
  have hginj : Function.Injective g := by
    intro u v huv
    simp only [hg] at huv
    field_simp at huv
    linarith
  have hlim' : Tendsto (fun m => empiricalPM Prod.fst (S'.P m) (S'.nonempty m)) atTop
      (𝓝 (ν.map g)) := by
    have h0 : Tendsto (fun m => empiricalPM (x (m + N0)) (S.P (m + N0)) (S.nonempty _)) atTop
        (𝓝 ν) := hlim.comp hshift.tendsto_atTop
    have h1 := tendsto_empiricalPM_comp h0 hgc
    refine h1.congr (fun m => ?_)
    refine Eq.trans ?_ (empiricalPM_image Prod.fst (A0 m).injective.injOn
      (S.nonempty _) (S'.nonempty m)).symm
    congr 1
    funext p
    simp only [Function.comp_apply, hA0, hg]
  have hδa' : 2 * δ < (nonatomicPart ((ν.map g : ProbabilityMeasure ℝ) : Measure ℝ)
      univ).toReal := by
    rw [ProbabilityMeasure.toMeasure_map, nonatomicPart_map _ hgc.measurable hginj
      MeasurableSet.univ, preimage_univ]
    exact hδa
  have hbig' : ∀ m, (k : ℝ) ≤ (1 - δ) * (S'.P m).card := by
    intro m
    rw [show S'.P m = (S.P (m + N0)).image (A0 m) from rfl,
      Finset.card_image_of_injective _ (A0 m).injective]
    exact (hN0 (m + N0) (by omega)).2
  obtain ⟨hat, φ, W', A', μ, hW', hφ, hisl, hWc, hsq, hμ, hL⟩ :=
    dichotomy_of_unit_interval hk hM S' hx' hlim' hδ hδa' hbig'
  refine ⟨fun u => ?_, fun n => φ n + N0, fun n => (W' n).image (A0 (φ n)).symm,
    fun n => (A0 (φ n)).trans (A' n), μ, fun n => (hW' n).image _, fun a b h => ?_,
    fun n => ?_, fun n => ?_, fun n => ?_, ?_, hL⟩
  · have := hat (g u)
    rwa [ProbabilityMeasure.toMeasure_map, Measure.map_apply hgc.measurable
      (measurableSet_singleton _), show g ⁻¹' {g u} = {u} by
        ext v; simp only [mem_preimage, mem_singleton_iff, hginj.eq_iff]] at this
  · simp only; have := hφ h; omega
  · have h1 := (btwEquivOn_affineEquiv (A0 (φ n)).symm).isIsland_image (subset_univ _) (hisl n)
    have h2 : ((S'.P (φ n)).image (A0 (φ n)).symm) = S.P (φ n + N0) := by
      rw [show S'.P (φ n) = (S.P (φ n + N0)).image (A0 (φ n)) from rfl, Finset.image_image]
      have : ((A0 (φ n)).symm ∘ (A0 (φ n))) = id := by funext p; simp
      rw [this, Finset.image_id]
    rwa [h2] at h1
  · rw [Finset.card_image_of_injective _ (A0 (φ n)).symm.injective]
    have := hWc n
    rwa [show S'.P (φ n) = (S.P (φ n + N0)).image (A0 (φ n)) from rfl,
      Finset.card_image_of_injective _ (A0 (φ n)).injective] at this
  · rw [Finset.image_image]
    convert hsq n using 3
    funext w
    simp
  · refine hμ.congr (fun n => ?_)
    rw [empiricalPM_image _ (A0 (φ n)).symm.injective.injOn (hW' n)]
    congr 1
    funext w
    simp

end MarginalDichotomy

open MarginalDichotomy

/-- **Lemma 7** (marginal dichotomy), first assertion. For `Pₙ ∈ 𝓕` and bounded affine
coordinates `xₙ`, every weak limit of `(xₙ)_# μ_{Pₙ}` is purely atomic or atomless. -/
theorem marginal_dichotomy {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) (S : FSeq k M)
    (x : ℕ → Pt →ᵃ[ℝ] ℝ) (R : ℝ) (hR : ∀ n, ∀ p ∈ S.P n, x n p ∈ Icc (-R) R)
    {ν : ProbabilityMeasure ℝ}
    (hlim : Tendsto (fun n => empiricalPM (x n) (S.P n) (S.nonempty n)) atTop (𝓝 ν)) :
    PurelyAtomic (ν : Measure ℝ) ∨ Atomless (ν : Measure ℝ) := by
  by_cases hpa : PurelyAtomic (ν : Measure ℝ)
  · exact Or.inl hpa
  right
  have hpos : 0 < (nonatomicPart (ν : Measure ℝ) univ).toReal := by
    refine ENNReal.toReal_pos (fun h => hpa ?_) (measure_ne_top _ _)
    unfold PurelyAtomic
    exact Measure.measure_univ_eq_zero.mp h
  intro u
  have hle : ∀ δ, 0 < δ → δ < (nonatomicPart (ν : Measure ℝ) univ).toReal / 2 →
      ((ν : Measure ℝ) {u}).toReal ≤ δ :=
    fun δ hδ hδa => (dichotomy_of_bounded hk hM S x R hR hlim hδ (by linarith)).1 u
  have h0 : ((ν : Measure ℝ) {u}).toReal ≤ 0 := by
    refine le_of_forall_gt_imp_ge_of_dense (fun δ hδ => ?_)
    rcases lt_or_ge δ ((nonatomicPart (ν : Measure ℝ) univ).toReal / 2) with h | h
    · exact hle δ hδ h
    · exact (hle ((nonatomicPart (ν : Measure ℝ) univ).toReal / 4) (by linarith)
        (by linarith)).trans (by linarith)
  have := le_antisymm h0 ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff _).mp this |>.resolve_right (measure_ne_top _ _)

/-- **Lemma 7** (marginal dichotomy), second assertion. If `ν_na ≠ 0`, there are islands of size
`Ω(n)` which, in suitable affine coordinates and along a subsequence, lie in a fixed square and have
empirical measures converging to a probability measure giving mass `0` to every line. -/
theorem marginal_dichotomy_islands {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) (S : FSeq k M)
    (x : ℕ → Pt →ᵃ[ℝ] ℝ) (R : ℝ) (hR : ∀ n, ∀ p ∈ S.P n, x n p ∈ Icc (-R) R)
    {ν : ProbabilityMeasure ℝ}
    (hlim : Tendsto (fun n => empiricalPM (x n) (S.P n) (S.nonempty n)) atTop (𝓝 ν))
    (hna : ¬ PurelyAtomic (ν : Measure ℝ)) :
    ∃ (c R' : ℝ) (φ : ℕ → ℕ) (W : ℕ → Finset Pt) (A : ℕ → Pt ≃ᵃ[ℝ] Pt)
      (μ : ProbabilityMeasure Pt) (hW : ∀ n, (W n).Nonempty),
      0 < c ∧ StrictMono φ ∧ (∀ n, IsIsland (S.P (φ n)) (W n)) ∧
      (∀ n, c * (S.P (φ n)).card ≤ (W n).card) ∧
      (∀ n, ((W n).image (A n) : Set Pt) ⊆ square R') ∧
      Tendsto (fun n => empiricalPM (A n) (W n) (hW n)) atTop (𝓝 μ) ∧
      ∀ L, IsLine L → (μ : Measure Pt) L = 0 := by
  have hpos : 0 < (nonatomicPart (ν : Measure ℝ) univ).toReal := by
    refine ENNReal.toReal_pos (fun h => hna ?_) (measure_ne_top _ _)
    unfold PurelyAtomic
    exact Measure.measure_univ_eq_zero.mp h
  set a := (nonatomicPart (ν : Measure ℝ) univ).toReal
  have ha1 : a ≤ 1 := nonatomicPart_univ_toReal_le_one ν
  obtain ⟨-, φ, W, A, μ, hW, hφ, hisl, hWc, hsq, hμ, hL⟩ :=
    dichotomy_of_bounded hk hM S x R hR hlim (δ := a / 4) (by positivity) (by linarith)
  exact ⟨1 - a / 4, 1, φ, W, A, μ, hW, by linarith, hφ, hisl, hWc, hsq, hμ, hL⟩

end BLBC
