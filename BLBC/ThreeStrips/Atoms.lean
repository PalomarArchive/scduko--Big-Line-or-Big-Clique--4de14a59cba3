/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.MassOnLine

@[expose] public section

/-!
# Proposition 8 (three strips): the limiting height distributions are purely atomic

Paper reference: §4, proof of Proposition 8 (the application of Lemma 5).

Abstract form (`heights_purelyAtomic`): the points of `Aₙ` lie, after an affine change of
coordinates `Tₙ`, in thinner and thinner neighborhoods of the vertical line `u = 0`, while a
dense set `Gₙ` lies near `u = 1` with bounded heights. If the distributions of the heights
(second coordinates) on `Aₙ` converge to `α` on `[-∞, ∞]`, then `α` has no nonatomic part on
`ℝ`: otherwise, after cutting out a large box, the planar limit would have nonatomic mass on the
line `u = 0`, and Lemma 5 (`mass_on_line_square`) would forbid the mass near `u = 1`.
-/

open Set Filter Topology MeasureTheory

namespace BLBC

open scoped Classical

namespace ThreeStrips


/-! ### Comparison of the height limit with the planar limit -/

theorem measure_ge_of_count {Q : ℕ → Finset Pt} (hQ : ∀ n, (Q n).Nonempty)
    {μ : ProbabilityMeasure Pt} (hμ : Tendsto (fun n => empiricalPM id (Q n) (hQ n)) atTop (𝓝 μ))
    {F : Set Pt} (hF : IsClosed F) {c : ℝ}
    (hcount : ∀ n, c * (Q n).card ≤ countIn id (Q n) F) :
    c ≤ ((μ : Measure Pt) F).toReal := by
  by_contra h
  push Not at h
  obtain ⟨n, hn⟩ := (eventually_countIn_lt_of_isClosed hμ hF h).exists
  linarith [hcount n]

/-- The heights near a compact set `K` force planar mass on `{0} × K`. -/
theorem height_comparison {Q A : ℕ → Finset Pt} (hQ : ∀ n, (Q n).Nonempty)
    (hA : ∀ n, (A n).Nonempty) {μ : ProbabilityMeasure Pt}
    (hμ : Tendsto (fun n => empiricalPM id (Q n) (hQ n)) atTop (𝓝 μ))
    (f : ℕ → Pt → Pt) (hinj : ∀ n, Function.Injective (f n))
    {α : ProbabilityMeasure EReal}
    (hα : Tendsto (fun n => empiricalPM (fun p => ((f n p).2 : EReal)) (A n) (hA n)) atTop
      (𝓝 α))
    {c : ℝ} (hc : 0 < c) (hcard : ∀ n, c * (Q n).card ≤ (A n).card)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (hAx : ∀ n, ∀ p ∈ A n, |(f n p).1| ≤ ε n)
    {R : ℝ} (hAQ : ∀ n, ∀ p ∈ A n, |(f n p).2| ≤ R → f n p ∈ Q n)
    {K : Set ℝ} (hK : IsCompact K) (hKR : K ⊆ Icc (-(R - 1)) (R - 1)) :
    ENNReal.ofReal c * (α : Measure EReal) ((↑) '' K) ≤
      (μ : Measure Pt) ({(0 : ℝ)} ×ˢ K) := by
  have key : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ENNReal.ofReal c * (α : Measure EReal) ((↑) '' K) ≤
        (μ : Measure Pt) (Metric.cthickening ρ ({(0 : ℝ)} ×ˢ K)) := by
    intro ρ hρ hρ1
    by_contra hlt
    push Not at hlt
    have hGo : IsOpen (((↑) : ℝ → EReal) '' Metric.thickening ρ K) :=
      EReal.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_thickening
    have hKG : (α : Measure EReal) ((↑) '' K) ≤
        (α : Measure EReal) (((↑) : ℝ → EReal) '' Metric.thickening ρ K) :=
      measure_mono (image_mono (Metric.self_subset_thickening hρ K))
    have hFc : IsClosed (Metric.cthickening ρ ({(0 : ℝ)} ×ˢ K)) := Metric.isClosed_cthickening
    obtain ⟨m, hm⟩ : ∃ m : ℝ,
        m = ((μ : Measure Pt) (Metric.cthickening ρ ({(0 : ℝ)} ×ˢ K))).toReal := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a : ℝ,
        a = ((α : Measure EReal) (((↑) : ℝ → EReal) '' Metric.thickening ρ K)).toReal :=
      ⟨_, rfl⟩
    have hlt' : m < c * a := by
      have h1 : (μ : Measure Pt) (Metric.cthickening ρ ({(0 : ℝ)} ×ˢ K)) <
          ENNReal.ofReal c * (α : Measure EReal) (((↑) : ℝ → EReal) '' Metric.thickening ρ K) :=
        lt_of_lt_of_le hlt (mul_le_mul_right hKG _)
      have h2 := (ENNReal.toReal_lt_toReal (measure_ne_top _ _)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mpr h1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, ← hm, ← ha] at h2
    have hm0 : 0 ≤ m := by rw [hm]; exact ENNReal.toReal_nonneg
    have hmc : m / c < a := by rw [div_lt_iff₀ hc]; linarith
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (m / c + a) / 2 := ⟨_, rfl⟩
    have hr0 : 0 ≤ r := by
      have : 0 ≤ m / c := div_nonneg hm0 hc.le
      rw [hr]; linarith
    have hra : r < a := by rw [hr]; linarith
    have hmr : m < c * r := by
      have : c * r = (m + c * a) / 2 := by rw [hr]; field_simp
      rw [this]; linarith
    have e1 := eventually_lt_countIn_of_isOpen hα hGo (ha ▸ hra)
    have e2 := eventually_countIn_lt_of_isClosed hμ hFc (hm ▸ hmr)
    have e3 : ∀ᶠ n in atTop, ε n < ρ := hε.eventually_lt_const hρ
    obtain ⟨n, h1, h2, h3⟩ := (e1.and (e2.and e3)).exists
    have hcount : countIn (fun p => ((f n p).2 : EReal)) (A n)
        (((↑) : ℝ → EReal) '' Metric.thickening ρ K) ≤
        countIn id (Q n) (Metric.cthickening ρ ({(0 : ℝ)} ×ˢ K)) := by
      unfold countIn
      refine Finset.card_le_card_of_injOn (f n) (fun p hp => ?_) ((hinj n).injOn)
      have hp' := Finset.mem_filter.mp hp
      obtain ⟨hpA, hpG⟩ := hp'
      obtain ⟨v, hv, hve⟩ := hpG
      have hv' : v = (f n p).2 := EReal.coe_injective hve
      rw [hv'] at hv
      obtain ⟨w, hwK, hdist⟩ := Metric.mem_thickening_iff.mp hv
      rw [Real.dist_eq] at hdist
      have hw := hKR hwK
      refine Finset.mem_filter.mpr ⟨hAQ n p hpA ?_, ?_⟩
      · have := abs_sub_abs_le_abs_sub (f n p).2 w
        have : |w| ≤ R - 1 := abs_le.mpr ⟨hw.1, hw.2⟩
        linarith
      · refine Metric.mem_cthickening_of_dist_le _ ((0 : ℝ), w) _ _ ⟨rfl, hwK⟩ ?_
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
        exact max_le ((hAx n p hpA).trans h3.le) hdist.le
    have hc' := hcard n
    have hcount' : (countIn (fun p => ((f n p).2 : EReal)) (A n)
        (((↑) : ℝ → EReal) '' Metric.thickening ρ K) : ℝ) ≤
        countIn id (Q n) (Metric.cthickening ρ ({(0 : ℝ)} ×ˢ K)) := by exact_mod_cast hcount
    have : r * (c * (Q n).card) ≤ r * (A n).card := mul_le_mul_of_nonneg_left hc' hr0
    nlinarith
  have hs : IsClosed ({(0 : ℝ)} ×ˢ K) := isClosed_singleton.prod hK.isClosed
  have ht := tendsto_measure_cthickening_of_isClosed (μ := (μ : Measure Pt))
    ⟨1, one_pos, measure_ne_top _ _⟩ hs
  have ht' := ht.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine ge_of_tendsto ht' ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with ρ hρ
  exact key ρ hρ.1 hρ.2

/-! ### Transfer of nonatomic mass -/

theorem countable_atoms {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    (ν : Measure β) [IsFiniteMeasure ν] : {z : β | ν {z} ≠ 0}.Countable := by
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := ν)
    (As := fun z : β => ({z} : Set β)) (fun z => measurableSet_singleton z)
    (fun x y hxy => disjoint_singleton.mpr hxy)
  refine hc.mono (fun z hz => ?_)
  exact pos_iff_ne_zero.mpr hz

/-- If the height limit has nonatomic mass on `(-(R-1), R-1)`, the planar limit has nonatomic
mass on the line `u = 0`. -/
theorem nonatomic_transfer {α : Measure EReal} [IsFiniteMeasure α] {μ : Measure Pt}
    [IsFiniteMeasure μ] {c R : ℝ} (hc : 0 < c)
    (hcomp : ∀ K : Set ℝ, IsCompact K → K ⊆ Icc (-(R - 1)) (R - 1) →
      ENNReal.ofReal c * α ((↑) '' K) ≤ μ ({(0 : ℝ)} ×ˢ K))
    (hna : nonatomicPart α ((↑) '' Ioo (-(R - 1)) (R - 1)) ≠ 0) :
    nonatomicPart μ {z : Pt | z.1 = 0} ≠ 0 := by
  have hNc : ({v : ℝ | α {(v : EReal)} = 0})ᶜ.Countable := by
    refine ((countable_atoms α).preimage EReal.coe_injective).mono (fun v hv => ?_)
    simpa using hv
  have hNm : MeasurableSet {v : ℝ | α {(v : EReal)} = 0} := by
    have := hNc.measurableSet.compl
    rwa [compl_compl] at this
  have hDc : {v : ℝ | μ {((0 : ℝ), v)} ≠ 0}.Countable := by
    have hinj : Function.Injective (fun v : ℝ => ((0 : ℝ), v)) := fun x y h => (Prod.mk.inj h).2
    exact (countable_atoms μ).preimage hinj
  set I : Set ℝ := Ioo (-(R - 1)) (R - 1) with hI
  set N : Set ℝ := {v : ℝ | α {(v : EReal)} = 0} with hN
  set D : Set ℝ := {v : ℝ | μ {((0 : ℝ), v)} ≠ 0} with hD
  set B : Set ℝ := (I ∩ N) \ D with hB
  have hBm : MeasurableSet B := (measurableSet_Ioo.inter hNm).diff hDc.measurableSet
  have h1 : nonatomicPart α ((↑) '' I) = α ((↑) '' (I ∩ N)) := by
    unfold nonatomicPart
    rw [Measure.restrict_apply (EReal.measurableEmbedding_coe.measurableSet_image'
      measurableSet_Ioo)]
    congr 1
    ext z
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hz⟩
      exact ⟨v, ⟨hv, hz⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hz⟩, rfl⟩
      exact ⟨⟨v, hv, rfl⟩, hz⟩
  have h2 : α ((↑) '' (I ∩ N)) ≤ α ((↑) '' B) := by
    have hsub : ((↑) '' (I ∩ N) : Set EReal) ⊆
        (↑) '' B ∪ ⋃ v ∈ N ∩ D, ({(v : EReal)} : Set EReal) := by
      rintro _ ⟨v, hv, rfl⟩
      by_cases hvD : v ∈ D
      · exact Or.inr (mem_biUnion ⟨hv.2, hvD⟩ rfl)
      · exact Or.inl ⟨v, ⟨hv, hvD⟩, rfl⟩
    have hnull : α (⋃ v ∈ N ∩ D, ({(v : EReal)} : Set EReal)) = 0 :=
      (measure_biUnion_null_iff (hDc.mono inter_subset_right)).mpr (fun v hv => hv.1)
    calc α ((↑) '' (I ∩ N)) ≤ α ((↑) '' B ∪ ⋃ v ∈ N ∩ D, ({(v : EReal)} : Set EReal)) :=
          measure_mono hsub
      _ ≤ α ((↑) '' B) + α (⋃ v ∈ N ∩ D, ({(v : EReal)} : Set EReal)) := measure_union_le _ _
      _ = α ((↑) '' B) := by rw [hnull, add_zero]
  have hBpos : 0 < α ((↑) '' B) := by
    rw [h1] at hna
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hna) h2
  obtain ⟨F, hFB, hFc, hF0⟩ := (EReal.measurableEmbedding_coe.measurableSet_image' hBm)
    |>.exists_lt_isClosed_of_ne_top (measure_ne_top _ _) hBpos
  set K : Set ℝ := ((↑) : ℝ → EReal) ⁻¹' F with hK
  have hKF : ((↑) '' K : Set EReal) = F :=
    image_preimage_eq_of_subset (hFB.trans (image_subset_range _ _))
  have hKB : K ⊆ B := fun v hv => by
    obtain ⟨w, hw, hwv⟩ := hFB hv
    rwa [EReal.coe_injective hwv] at hw
  have hKc : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded (hFc.preimage continuous_coe_real_ereal)
      ((Metric.isBounded_Ioo _ _).subset (fun v hv => (hKB hv).1.1))
  have hKR : K ⊆ Icc (-(R - 1)) (R - 1) := fun v hv => Ioo_subset_Icc_self (hKB hv).1.1
  have h3 := hcomp K hKc hKR
  rw [hKF] at h3
  have hpos : 0 < μ ({(0 : ℝ)} ×ˢ K) :=
    lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne' hF0.ne') h3
  intro h0
  have hle : μ ({(0 : ℝ)} ×ˢ K) ≤ nonatomicPart μ {z : Pt | z.1 = 0} := by
    unfold nonatomicPart
    rw [Measure.restrict_apply (measurableSet_eq_fun measurable_fst measurable_const)]
    refine measure_mono ?_
    rintro ⟨x, v⟩ ⟨hx, hv⟩
    simp only [mem_singleton_iff] at hx
    subst hx
    refine ⟨rfl, ?_⟩
    have := (hKB hv).2
    simpa [hD] using this
  rw [h0] at hle
  exact absurd (lt_of_lt_of_le hpos hle) (lt_irrefl _)

/-! ### Lemma A: pure atomicity -/

theorem isLine_fst_eq_zero : IsLine {z : Pt | z.1 = 0} :=
  ⟨1, 0, 0, by simp, by ext z; simp⟩

/-- Pure atomicity on `(-(R-1), R-1)`. -/
theorem heights_purelyAtomic_Ioo {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) (P : ℕ → Finset Pt)
    (hP : ∀ n, InF k M (P n)) (hcard : Tendsto (fun n => (P n).card) atTop atTop)
    (T : ℕ → Pt ≃ᵃ[ℝ] Pt) (A G : ℕ → Finset Pt) (hAP : ∀ n, A n ⊆ P n)
    (hGP : ∀ n, G n ⊆ P n) {c : ℝ} (hc : 0 < c) (hAc : ∀ n, c * (P n).card ≤ (A n).card)
    (hGc : ∀ n, c * (P n).card ≤ (G n).card) (hA : ∀ n, (A n).Nonempty)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (hε1 : ∀ n, ε n ≤ 1)
    (hAx : ∀ n, ∀ p ∈ A n, |(T n p).1| ≤ ε n)
    (hGx : ∀ n, ∀ p ∈ G n, |(T n p).1 - 1| ≤ 1 / 2 ∧ |(T n p).2| ≤ 2)
    {α : ProbabilityMeasure EReal}
    (hlim : Tendsto (fun n => empiricalPM (fun p => ((T n p).2 : EReal)) (A n) (hA n)) atTop
      (𝓝 α))
    (R : ℝ) (hR : 2 ≤ R) :
    nonatomicPart (α : Measure EReal) ((↑) '' Ioo (-(R - 1)) (R - 1)) = 0 := by
  by_contra hna
  obtain ⟨box, hbox⟩ : ∃ box : Set Pt, box = Icc (-1 : ℝ) 2 ×ˢ Icc (-R) R := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → Finset Pt, W = fun n => (P n).filter (fun p => T n p ∈ box) :=
    ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → Finset Pt, Q = fun n => (W n).image (T n) := ⟨_, rfl⟩
  have hmemW : ∀ n p, p ∈ W n ↔ p ∈ P n ∧ T n p ∈ box := fun n p => by
    rw [hW]; exact Finset.mem_filter
  have hWisl : ∀ n, IsIsland (P n) (W n) := by
    intro n
    refine ⟨fun p hp => ((hmemW n p).mp hp).1, T n ⁻¹' box, ?_, ?_⟩
    · rw [hbox]
      exact ((convex_Icc _ _).prod (convex_Icc _ _)).affine_preimage (T n).toAffineMap
    · ext p
      simp only [Finset.mem_coe, mem_inter_iff, mem_preimage]
      exact hmemW n p
  have hQinF : ∀ n, InF k M (Q n) := fun n => by
    rw [hQ]; exact inF_map_affineEquiv (T n) ((hP n).island (hWisl n))
  have hQcard : ∀ n, (Q n).card = (W n).card := fun n => by
    rw [hQ]; exact Finset.card_image_of_injective _ (T n).injective
  have hGW : ∀ n, G n ⊆ W n := by
    intro n p hp
    refine (hmemW n p).mpr ⟨hGP n hp, ?_⟩
    obtain ⟨h1, h2⟩ := hGx n p hp
    rw [hbox]
    rw [abs_le] at h1 h2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hWP : ∀ n, (W n).card ≤ (P n).card := fun n =>
    Finset.card_le_card (fun p hp => ((hmemW n p).mp hp).1)
  have hGQ : ∀ n, c * (P n).card ≤ (Q n).card := fun n => by
    rw [hQcard]
    exact (hGc n).trans (by exact_mod_cast Finset.card_le_card (hGW n))
  have hQP : ∀ n, ((Q n).card : ℝ) ≤ (P n).card := fun n => by
    rw [hQcard]; exact_mod_cast hWP n
  have hQne : ∀ n, (Q n).Nonempty := by
    intro n
    have h1 : (1 : ℝ) ≤ (P n).card := by
      have := Finset.card_le_card (hAP n)
      have h2 := (hA n).card_pos
      exact_mod_cast le_trans h2 this
    have : 0 < ((Q n).card : ℝ) := lt_of_lt_of_le (by nlinarith) (hGQ n)
    exact Finset.card_pos.mp (by exact_mod_cast this)
  have hQtend : Tendsto (fun n => (Q n).card) atTop atTop := by
    refine tendsto_atTop.mpr (fun b => ?_)
    filter_upwards [hcard.eventually_ge_atTop ⌈(b : ℝ) / c⌉₊] with n hn
    have h1 : (b : ℝ) / c ≤ (P n).card := (Nat.ceil_le.mp hn)
    have h2 : (b : ℝ) ≤ c * (P n).card := by rw [div_le_iff₀ hc] at h1; linarith
    exact_mod_cast h2.trans (hGQ n)
  have hsq : ∀ n, ∀ z ∈ Q n, z ∈ square R := by
    intro n z hz
    rw [hQ] at hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    have := ((hmemW n p).mp hp).2
    rw [hbox] at this
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := this
    exact ⟨⟨by linarith, by linarith⟩, ⟨h3, h4⟩⟩
  obtain ⟨φ, μ, hφ, hμ⟩ := exists_subseq_tendsto_empiricalPM (fun _ => id) Q hQne
    (K := square R) (isCompact_Icc.prod isCompact_Icc) (fun n z hz => hsq n z hz)
  let S : FSeq k M :=
    { P := fun n => Q (φ n)
      inF := fun n => hQinF (φ n)
      nonempty := fun n => hQne (φ n)
      card_tendsto := hQtend.comp hφ.tendsto_atTop }
  -- the comparison inequality along the subsequence
  have hcomp : ∀ K : Set ℝ, IsCompact K → K ⊆ Icc (-(R - 1)) (R - 1) →
      ENNReal.ofReal c * (α : Measure EReal) ((↑) '' K) ≤
        (μ : Measure Pt) ({(0 : ℝ)} ×ˢ K) := by
    intro K hK hKR
    refine height_comparison (Q := fun n => Q (φ n)) (A := fun n => A (φ n))
      (fun n => hQne (φ n)) (fun n => hA (φ n)) hμ (fun n => T (φ n))
      (fun n => (T (φ n)).injective) (hlim.comp hφ.tendsto_atTop) hc
      (fun n => ?_) (fun n => ε (φ n)) (hε.comp hφ.tendsto_atTop)
      (fun n p hp => hAx (φ n) p hp) (R := R) (fun n p hp hpR => ?_) hK hKR
    · exact (mul_le_mul_of_nonneg_left (hQP (φ n)) hc.le).trans (hAc (φ n))
    · rw [hQ]
      refine Finset.mem_image_of_mem _ ((hmemW (φ n) p).mpr ⟨hAP (φ n) hp, ?_⟩)
      rw [hbox]
      have h1 := (hAx (φ n) p hp).trans (hε1 (φ n))
      rw [abs_le] at h1 hpR
      exact ⟨⟨by linarith, by linarith⟩, ⟨hpR.1, hpR.2⟩⟩
  have hpos := nonatomic_transfer hc hcomp hna
  have hnull := mass_on_line_square hk hM S R (fun n z hz => hsq (φ n) z hz) hμ
    isLine_fst_eq_zero hpos
  -- the mass near `u = 1`
  have hF1 : IsClosed {z : Pt | |z.1 - 1| ≤ 1 / 2} :=
    isClosed_le (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
  have hcount : ∀ n, c * (Q (φ n)).card ≤ countIn id (Q (φ n)) {z : Pt | |z.1 - 1| ≤ 1 / 2} := by
    intro n
    refine le_trans (mul_le_mul_of_nonneg_left (hQP (φ n)) hc.le) ((hGc (φ n)).trans ?_)
    unfold countIn
    refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (T (φ n)) (fun p hp => ?_)
      ((T (φ n)).injective.injOn))
    refine Finset.mem_filter.mpr ⟨?_, (hGx (φ n) p hp).1⟩
    rw [hQ]
    exact Finset.mem_image_of_mem _ (hGW (φ n) hp)
  have hge := measure_ge_of_count (fun n => hQne (φ n)) hμ hF1 hcount
  have hsub : {z : Pt | |z.1 - 1| ≤ 1 / 2} ⊆ {z : Pt | z.1 = 0}ᶜ := by
    intro z hz h0
    simp only [mem_ofPred_eq] at hz h0
    rw [h0, abs_le] at hz
    linarith [hz.2]
  have := measure_mono_null hsub hnull
  rw [this, ENNReal.toReal_zero] at hge
  linarith

/-- From Lemma 5: the limiting height distribution is purely atomic on `ℝ`. -/
theorem heights_purelyAtomic {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) (P : ℕ → Finset Pt)
    (hP : ∀ n, InF k M (P n)) (hcard : Tendsto (fun n => (P n).card) atTop atTop)
    (T : ℕ → Pt ≃ᵃ[ℝ] Pt) (A G : ℕ → Finset Pt) (hAP : ∀ n, A n ⊆ P n)
    (hGP : ∀ n, G n ⊆ P n) {c : ℝ} (hc : 0 < c) (hAc : ∀ n, c * (P n).card ≤ (A n).card)
    (hGc : ∀ n, c * (P n).card ≤ (G n).card) (hA : ∀ n, (A n).Nonempty)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (hε1 : ∀ n, ε n ≤ 1)
    (hAx : ∀ n, ∀ p ∈ A n, |(T n p).1| ≤ ε n)
    (hGx : ∀ n, ∀ p ∈ G n, |(T n p).1 - 1| ≤ 1 / 2 ∧ |(T n p).2| ≤ 2)
    {α : ProbabilityMeasure EReal}
    (hlim : Tendsto (fun n => empiricalPM (fun p => ((T n p).2 : EReal)) (A n) (hA n)) atTop
      (𝓝 α)) :
    nonatomicPart (α : Measure EReal) (range ((↑) : ℝ → EReal)) = 0 := by
  have hsub : range ((↑) : ℝ → EReal) ⊆
      ⋃ n : ℕ, ((↑) : ℝ → EReal) '' Ioo (-((n : ℝ) + 2 - 1)) ((n : ℝ) + 2 - 1) := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_gt |v|
    refine mem_iUnion.mpr ⟨n, v, ?_, rfl⟩
    rw [abs_lt] at hn
    exact ⟨by linarith [hn.1], by linarith [hn.2]⟩
  refine measure_mono_null hsub (measure_iUnion_null (fun n => ?_))
  exact heights_purelyAtomic_Ioo hk hM P hP hcard T A G hAP hGP hc hAc hGc hA ε hε hε1 hAx hGx hlim
    ((n : ℝ) + 2) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

/-! ### Finitely many atoms carry almost all the real mass -/

theorem exists_finite_atoms (α : Measure EReal) [IsFiniteMeasure α]
    (h : nonatomicPart α (range ((↑) : ℝ → EReal)) = 0) {θ : ℝ} (hθ : 0 < θ) :
    ∃ S : Finset ℝ, (α (range ((↑) : ℝ → EReal) \ (↑) '' (S : Set ℝ))).toReal < θ := by
  have hrm : MeasurableSet (range ((↑) : ℝ → EReal)) :=
    EReal.measurableEmbedding_coe.measurableSet_range
  have h' : α (range ((↑) : ℝ → EReal) ∩ {z | α {z} = 0}) = 0 := by
    have := h
    unfold nonatomicPart at this
    rwa [Measure.restrict_apply hrm] at this
  set At : Set ℝ := {v : ℝ | α {(v : EReal)} ≠ 0} with hAt
  have hAtc : At.Countable := (countable_atoms α).preimage EReal.coe_injective
  rcases At.eq_empty_or_nonempty with hemp | hne
  · refine ⟨∅, ?_⟩
    have : range ((↑) : ℝ → EReal) \ (↑) '' ((∅ : Finset ℝ) : Set ℝ) ⊆
        range ((↑) : ℝ → EReal) ∩ {z | α {z} = 0} := by
      rintro _ ⟨⟨v, rfl⟩, -⟩
      refine ⟨⟨v, rfl⟩, ?_⟩
      by_contra hv
      have : v ∈ At := hv
      rw [hemp] at this
      exact this
    rw [measure_mono_null this h', ENNReal.toReal_zero]
    exact hθ
  obtain ⟨e, he⟩ := hAtc.exists_eq_range hne
  set s : ℕ → Set EReal := fun n =>
    range ((↑) : ℝ → EReal) \ (↑) '' ((Finset.image e (Finset.range n) : Finset ℝ) : Set ℝ)
    with hs
  have hsm : ∀ n, MeasurableSet (s n) := fun n =>
    hrm.diff ((Finset.finite_toSet _).image _).measurableSet
  have hanti : Antitone s := by
    intro m n hmn z hz
    refine ⟨hz.1, fun hz' => hz.2 ?_⟩
    obtain ⟨v, hv, rfl⟩ := hz'
    refine ⟨v, ?_, rfl⟩
    simp only [Finset.coe_image, Finset.coe_range, mem_image, mem_Iio] at hv ⊢
    obtain ⟨i, hi, rfl⟩ := hv
    exact ⟨i, lt_of_lt_of_le hi hmn, rfl⟩
  have hinter : ⋂ n, s n ⊆ range ((↑) : ℝ → EReal) ∩ {z | α {z} = 0} := by
    intro z hz
    have hz0 := mem_iInter.mp hz 0
    obtain ⟨v, rfl⟩ := hz0.1
    refine ⟨⟨v, rfl⟩, ?_⟩
    by_contra hv
    have hvA : v ∈ At := hv
    rw [he] at hvA
    obtain ⟨i, rfl⟩ := hvA
    have := (mem_iInter.mp hz (i + 1)).2
    apply this
    refine ⟨e i, ?_, rfl⟩
    simp only [Finset.coe_image, Finset.coe_range, mem_image, mem_Iio]
    exact ⟨i, Nat.lt_succ_self i, rfl⟩
  have hlim := tendsto_measure_iInter_atTop (μ := α) (fun n => (hsm n).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [measure_mono_null hinter h'] at hlim
  have hev := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  rw [ENNReal.toReal_zero] at hev
  obtain ⟨n, hn⟩ := (hev.eventually_lt_const hθ).exists
  exact ⟨Finset.image e (Finset.range n), hn⟩

end ThreeStrips

end BLBC
