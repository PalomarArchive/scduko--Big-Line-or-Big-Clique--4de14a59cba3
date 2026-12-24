/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.Measures
public import BLBC.Projective

@[expose] public section

/-!
# Empirical measures in counting form

Paper reference: §3.1 ("Empirical measures").

The paper uses, for empirical measures `f_# μ_P`:
* the Portmanteau inequalities `μ(G) ≤ liminf μₙ(G)` (open `G`) and `limsup μₙ(F) ≤ μ(F)`
  (closed `F`);
* subsequential limits (Prokhorov) when all values lie in a fixed compact set;
* pushforward of weak convergence under continuous maps.

Here these are stated in counting form: `countIn f P s = #{p ∈ P : f p ∈ s}`, so that
`μ_P(s) = countIn f P s / |P|`. The file also collects facts used by several results: supports of
limits, comparison of limits of sub-configurations with limits of the whole configurations
(`toReal_le_of_subset`), the sequence `eSeq m = 1/(m+2)`, and new sequences in `𝓕`
(subsequences, affine images, dominating subsets).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace BLBC

open scoped Classical

/-- The number of points of `P` whose image under `f` lies in `s`. -/
noncomputable def countIn {α : Type*} (f : Pt → α) (P : Finset Pt) (s : Set α) : ℕ :=
  (P.filter (fun p => f p ∈ s)).card

theorem countIn_le_card {α : Type*} (f : Pt → α) (P : Finset Pt) (s : Set α) :
    countIn f P s ≤ P.card :=
  Finset.card_filter_le _ _

theorem countIn_mono {α : Type*} (f : Pt → α) (P : Finset Pt) {s t : Set α} (h : s ⊆ t) :
    countIn f P s ≤ countIn f P t :=
  Finset.card_le_card (Finset.monotone_filter_right _ (fun _ _ hp => h hp))

theorem countIn_mono_set {α : Type*} (f : Pt → α) {P Q : Finset Pt} (h : P ⊆ Q) (s : Set α) :
    countIn f P s ≤ countIn f Q s :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- Counting is additive on disjoint sets. -/
theorem countIn_union {α : Type*} (f : Pt → α) (P : Finset Pt) {s t : Set α}
    (hst : Disjoint s t) : countIn f P (s ∪ t) = countIn f P s + countIn f P t := by
  unfold countIn
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_union, mem_union]; tauto
  · rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact Set.disjoint_left.mp hst h1 h2

theorem countIn_eq_card_filter {α : Type*} (f : Pt → α) (P : Finset Pt) (s : Set α)
    [DecidablePred (fun p => f p ∈ s)] :
    countIn f P s = (P.filter (fun p => f p ∈ s)).card := by
  unfold countIn
  congr 1
  exact Finset.filter_congr_decidable _ _ _

theorem countIn_eq_card_filter_of_iff {α : Type*} (f : Pt → α) (P : Finset Pt) (s : Set α)
    (Q : Pt → Prop) [DecidablePred Q] (hQ : ∀ p ∈ P, (f p ∈ s ↔ Q p)) :
    countIn f P s = (P.filter Q).card := by
  unfold countIn
  congr 1
  exact Finset.filter_congr hQ

theorem countIn_congr {α : Type*} {f g : Pt → α} {P : Finset Pt} (h : ∀ p ∈ P, f p = g p)
    (s : Set α) : countIn f P s = countIn g P s := by
  unfold countIn
  congr 1
  exact Finset.filter_congr (fun p hp => by rw [h p hp])

theorem countIn_le_countIn_of_imp {α β : Type*} {f : Pt → α} {g : Pt → β} {P Q : Finset Pt}
    {s : Set α} {t : Set β} (h : ∀ p ∈ P, f p ∈ s → p ∈ Q ∧ g p ∈ t) :
    countIn f P s ≤ countIn g Q t := by
  unfold countIn
  refine Finset.card_le_card (fun p hp => ?_)
  simp only [Finset.mem_filter] at hp ⊢
  exact h p hp.1 hp.2

/-- Counting in the image of `P` under a map injective on `P`. -/
theorem countIn_image {α : Type*} (f : Pt → α) {A : Pt → Pt} {P : Finset Pt}
    (hA : InjOn A P) (s : Set α) : countIn f (P.image A) s = countIn (f ∘ A) P s := by
  unfold countIn
  rw [Finset.filter_image, Finset.card_image_of_injOn
    (InjOn.mono (fun x hx => (Finset.mem_filter.mp hx).1) hA)]
  rfl

/-- Comparing counts before and after an injective change of points. -/
theorem countIn_le_countIn_image {α β : Type*} {f : Pt → α} {g : Pt → β} {A : Pt → Pt}
    {P Q : Finset Pt} (hA : InjOn A P) {s : Set α} {t : Set β}
    (h : ∀ p ∈ Q, f p ∈ s → p ∈ P ∧ g (A p) ∈ t) : countIn f Q s ≤ countIn g (P.image A) t := by
  rw [countIn_image g hA]
  unfold countIn
  refine Finset.card_le_card (fun p hp => ?_)
  obtain ⟨hpQ, hps⟩ := Finset.mem_filter.mp hp
  obtain ⟨h1, h2⟩ := h p hpQ hps
  exact Finset.mem_filter.mpr ⟨h1, h2⟩

/-! ### Values of empirical measures -/

theorem empirical_apply {α : Type*} [MeasurableSpace α] (f : Pt → α) (P : Finset Pt)
    {s : Set α} (hs : MeasurableSet s) :
    empirical f P s = (countIn f P s : ℝ≥0∞) / P.card := by
  rw [empirical, smul_apply, smul_eq_mul, ENNReal.div_eq_inv_mul]
  congr 1
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp only [Measure.dirac_apply' _ hs, countIn, Set.indicator_apply, Pi.one_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem empiricalPM_apply {α : Type*} [MeasurableSpace α] (f : Pt → α) (P : Finset Pt)
    (hP : P.Nonempty) {s : Set α} (hs : MeasurableSet s) :
    (empiricalPM f P hP : Measure α) s = (countIn f P s : ℝ≥0∞) / P.card :=
  empirical_apply f P hs

theorem empiricalPM_apply_toReal {α : Type*} [MeasurableSpace α] (f : Pt → α) (P : Finset Pt)
    (hP : P.Nonempty) {s : Set α} (hs : MeasurableSet s) :
    ((empiricalPM f P hP : Measure α) s).toReal = (countIn f P s : ℝ) / P.card := by
  rw [empiricalPM_apply f P hP hs, ENNReal.toReal_div]
  simp

theorem empiricalPM_image {α : Type*} [MeasurableSpace α] (f : Pt → α) {A : Pt → Pt}
    {P : Finset Pt} (hA : InjOn A P) (hP : P.Nonempty) (hP' : (P.image A).Nonempty) :
    empiricalPM f (P.image A) hP' = empiricalPM (f ∘ A) P hP := by
  apply Subtype.ext
  refine Measure.ext (fun s hs => ?_)
  show empirical f (P.image A) s = empirical (f ∘ A) P s
  rw [empirical_apply _ _ hs, empirical_apply _ _ hs, countIn_image f hA,
    Finset.card_image_of_injOn hA]

theorem empiricalPM_congr {α : Type*} [MeasurableSpace α] {f g : Pt → α} {P : Finset Pt}
    (h : ∀ p ∈ P, f p = g p) (hP : P.Nonempty) : empiricalPM f P hP = empiricalPM g P hP := by
  apply Subtype.ext
  refine Measure.ext (fun s hs => ?_)
  show empirical f P s = empirical g P s
  rw [empirical_apply _ _ hs, empirical_apply _ _ hs, countIn_congr h]

/-! ### Portmanteau in counting form -/

section Portmanteau

variable {α ι : Type*} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
  [HasOuterApproxClosed α] {L : Filter ι} {f : ι → Pt → α} {P : ι → Finset Pt}
  {hP : ∀ i, (P i).Nonempty} {μ : ProbabilityMeasure α}

/-- **Open-set inequality**: if `r < μ(G)` with `G` open, then eventually more than `r |Pᵢ|`
points have values in `G`. -/
theorem eventually_lt_countIn_of_isOpen
    (hlim : Tendsto (fun i => empiricalPM (f i) (P i) (hP i)) L (𝓝 μ)) {G : Set α}
    (hG : IsOpen G) {r : ℝ} (hr : r < ((μ : Measure α) G).toReal) :
    ∀ᶠ i in L, r * (P i).card < countIn (f i) (P i) G := by
  rcases lt_or_ge r 0 with hr0 | hr0
  · refine Eventually.of_forall (fun i => ?_)
    have : 0 < ((P i).card : ℝ) := by exact_mod_cast (hP i).card_pos
    have : r * (P i).card < 0 := mul_neg_of_neg_of_pos hr0 this
    exact this.trans_le (Nat.cast_nonneg _)
  have h1 : ENNReal.ofReal r < (μ : Measure α) G := by
    rwa [← ENNReal.ofReal_toReal (measure_ne_top (μ : Measure α) G), ENNReal.ofReal_lt_ofReal_iff
      (lt_of_le_of_lt hr0 hr)]
  have h2 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hG
  filter_upwards [eventually_lt_of_lt_liminf (lt_of_lt_of_le h1 h2)] with i hi
  have hc : 0 < ((P i).card : ℝ) := by exact_mod_cast (hP i).card_pos
  have := (ENNReal.ofReal_lt_iff_lt_toReal hr0 (measure_ne_top _ _)).mp hi
  rw [empiricalPM_apply_toReal _ _ _ hG.measurableSet, lt_div_iff₀ hc] at this
  exact this

/-- **Closed-set inequality**: if `μ(F) < r` with `F` closed, then eventually fewer than `r |Pᵢ|`
points have values in `F`. -/
theorem eventually_countIn_lt_of_isClosed
    (hlim : Tendsto (fun i => empiricalPM (f i) (P i) (hP i)) L (𝓝 μ)) {F : Set α}
    (hF : IsClosed F) {r : ℝ} (hr : ((μ : Measure α) F).toReal < r) :
    ∀ᶠ i in L, (countIn (f i) (P i) F : ℝ) < r * (P i).card := by
  have hr0 : 0 < r := lt_of_le_of_lt ENNReal.toReal_nonneg hr
  have h1 : (μ : Measure α) F < ENNReal.ofReal r := by
    rwa [← ENNReal.ofReal_toReal (measure_ne_top (μ : Measure α) F), ENNReal.ofReal_lt_ofReal_iff
      hr0]
  have h2 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hF
  filter_upwards [eventually_lt_of_limsup_lt (lt_of_le_of_lt h2 h1)] with i hi
  have hc : 0 < ((P i).card : ℝ) := by exact_mod_cast (hP i).card_pos
  have := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hi
  rw [empiricalPM_apply_toReal _ _ _ hF.measurableSet, ENNReal.toReal_ofReal hr0.le,
    div_lt_iff₀ hc] at this
  exact this

/-- Lower bound for the limit mass of a closed set containing all the values. -/
theorem measure_eq_one_of_forall_mem
    (hlim : Tendsto (fun i => empiricalPM (f i) (P i) (hP i)) L (𝓝 μ)) [L.NeBot] {F : Set α}
    (hF : IsClosed F) (hmem : ∀ᶠ i in L, ∀ p ∈ P i, f i p ∈ F) :
    (μ : Measure α) F = 1 := by
  refine le_antisymm prob_le_one ?_
  by_contra h
  push Not at h
  have hlt : ((μ : Measure α) F).toReal < 1 := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr h
  obtain ⟨i, hi, hi'⟩ := (hmem.and (eventually_countIn_lt_of_isClosed hlim hF hlt)).exists
  have : countIn (f i) (P i) F = (P i).card := by
    unfold countIn
    rw [Finset.filter_true_of_mem hi]
  rw [this, one_mul] at hi'
  exact lt_irrefl _ hi'

/-- A limit of empirical measures with values in a closed set gives no mass to its complement. -/
theorem measure_compl_eq_zero_of_forall_mem
    (hlim : Tendsto (fun i => empiricalPM (f i) (P i) (hP i)) L (𝓝 μ)) [L.NeBot] {F : Set α}
    (hF : IsClosed F) (hmem : ∀ᶠ i in L, ∀ p ∈ P i, f i p ∈ F) :
    (μ : Measure α) Fᶜ = 0 := by
  rw [measure_compl hF.measurableSet (measure_ne_top _ _),
    measure_eq_one_of_forall_mem hlim hF hmem, measure_univ, tsub_self]

end Portmanteau

/-! ### Supports and limit masses -/

section Support

variable {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]

theorem not_inSupport_iff (μ : Measure α) (z : α) :
    ¬ InSupport μ z ↔ ∃ ε > 0, μ (Metric.ball z ε) = 0 := by
  unfold InSupport
  push Not
  simp only [nonpos_iff_eq_zero]

/-- The support is closed. -/
theorem isClosed_setOf_inSupport (μ : Measure α) : IsClosed {z | InSupport μ z} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro z hz
  obtain ⟨ε, hε, h0⟩ := (not_inSupport_iff μ z).mp hz
  refine ⟨ε / 2, half_pos hε, fun w hw hwS => ?_⟩
  have hpos := hwS (ε / 2) (half_pos hε)
  have hsub : Metric.ball w (ε / 2) ⊆ Metric.ball z ε := by
    intro u hu
    rw [Metric.mem_ball] at hu hw ⊢
    linarith [dist_triangle u w z]
  exact hpos.ne' (measure_mono_null hsub h0)

/-- A set containing no support point is null. -/
theorem measure_eq_zero_of_forall_not_inSupport [SecondCountableTopology α]
    (μ : Measure α) {s : Set α} (h : ∀ z ∈ s, ¬ InSupport μ z) : μ s = 0 := by
  refine measure_null_of_locally_null s (fun z hz => ?_)
  obtain ⟨ε, hε, h0⟩ := (not_inSupport_iff μ z).mp (h z hz)
  exact ⟨Metric.ball z ε, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hε), h0⟩

/-- A set of positive measure contains a support point. -/
theorem exists_inSupport_of_pos [SecondCountableTopology α] (μ : Measure α)
    {s : Set α} (h : 0 < μ s) : ∃ z ∈ s, InSupport μ z := by
  by_contra hc
  push Not at hc
  exact h.ne' (measure_eq_zero_of_forall_not_inSupport μ hc)

end Support

/-- Closed-set inequality, in the form used to bound a limit from below. -/
theorem le_toReal_of_eventually_le_countIn {α ι : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] [HasOuterApproxClosed α] {L : Filter ι}
    [L.NeBot] {f : ι → Pt → α} {P : ι → Finset Pt} {hP : ∀ i, (P i).Nonempty}
    {μ : ProbabilityMeasure α}
    (hlim : Tendsto (fun i => empiricalPM (f i) (P i) (hP i)) L (𝓝 μ)) {F : Set α}
    (hF : IsClosed F) {r : ℝ} (h : ∀ᶠ i in L, r * (P i).card ≤ countIn (f i) (P i) F) :
    r ≤ ((μ : Measure α) F).toReal := by
  by_contra hr
  push Not at hr
  obtain ⟨i, h1, h2⟩ := ((eventually_countIn_lt_of_isClosed hlim hF hr).and h).exists
  linarith

section Limits

variable {f : ℕ → Pt → ℝ} {P : ℕ → Finset Pt} {hP : ∀ i, (P i).Nonempty}
  {μ : ProbabilityMeasure ℝ}

/-- If for every `r > 0` eventually at most a fraction `r` of the values lie in an open set `G`,
then the limit gives `G` mass zero. -/
theorem measure_eq_zero_of_isOpen
    (hlim : Tendsto (fun i => empiricalPM (f i) (P i) (hP i)) atTop (𝓝 μ)) {G : Set ℝ}
    (hG : IsOpen G)
    (h : ∀ r > 0, ∀ᶠ i in atTop, (countIn (f i) (P i) G : ℝ) ≤ r * (P i).card) :
    (μ : Measure ℝ) G = 0 := by
  by_contra hne
  have hpos : 0 < ((μ : Measure ℝ) G).toReal := ENNReal.toReal_pos hne (measure_ne_top _ _)
  obtain ⟨i, h1, h2⟩ := ((h _ (half_pos hpos)).and
    (eventually_lt_countIn_of_isOpen hlim hG (half_lt_self hpos))).exists
  linarith

/-- If for every `δ > 0` eventually a fraction `c > 0` of the values lie within `δ` of `z`, then
the limit has an atom at `z`. -/
theorem measure_singleton_pos
    (hlim : Tendsto (fun i => empiricalPM (f i) (P i) (hP i)) atTop (𝓝 μ)) {z c : ℝ}
    (hc : 0 < c)
    (h : ∀ δ > 0, ∀ᶠ i in atTop, c * (P i).card ≤ countIn (f i) (P i) (Metric.closedBall z δ)) :
    0 < (μ : Measure ℝ) {z} := by
  have hδ : ∀ δ > 0, ENNReal.ofReal c ≤ (μ : Measure ℝ) (Metric.closedBall z δ) := by
    intro δ hδ
    have := le_toReal_of_eventually_le_countIn hlim Metric.isClosed_closedBall (h δ hδ)
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μ : Measure ℝ) (Metric.closedBall z δ))]
    exact ENNReal.ofReal_le_ofReal this
  have ht := tendsto_measure_cthickening_of_isClosed (μ := (μ : Measure ℝ)) (s := {z})
    ⟨1, one_pos, measure_ne_top _ _⟩ isClosed_singleton
  have ht' := ht.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hle : ENNReal.ofReal c ≤ (μ : Measure ℝ) {z} := by
    refine ge_of_tendsto ht' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ'
    rw [Metric.cthickening_singleton _ (le_of_lt hδ')]
    exact hδ δ hδ'
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hc) hle

end Limits

/-! ### Comparing limits of a sub-configuration and of the whole configuration -/

section Domination

variable {α ι : Type*} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α]
  [HasOuterApproxClosed α] {L : Filter ι} [L.NeBot] {f : ι → Pt → α} {W P : ι → Finset Pt}
  {hW : ∀ i, (W i).Nonempty} {hP : ∀ i, (P i).Nonempty} {μ' ν : ProbabilityMeasure α} {β : ℝ}

/-- Open set against closed superset. -/
theorem toReal_le_of_subset_open (hWP : ∀ i, W i ⊆ P i)
    (hW' : Tendsto (fun i => empiricalPM (f i) (W i) (hW i)) L (𝓝 μ'))
    (hP' : Tendsto (fun i => empiricalPM (f i) (P i) (hP i)) L (𝓝 ν))
    (hβ : Tendsto (fun i => ((W i).card : ℝ) / (P i).card) L (𝓝 β))
    {G F : Set α} (hG : IsOpen G) (hF : IsClosed F) (hGF : G ⊆ F) :
    β * ((μ' : Measure α) G).toReal ≤ ((ν : Measure α) F).toReal := by
  have hβ0 : 0 ≤ β := ge_of_tendsto hβ (Eventually.of_forall fun i => by positivity)
  -- for `r < μ'(G)` and `r' > ν(F)`: `r β ≤ r'`
  have key : ∀ r < ((μ' : Measure α) G).toReal, ∀ r' > ((ν : Measure α) F).toReal,
      r * β ≤ r' := by
    intro r hr r' hr'
    have h1 := eventually_lt_countIn_of_isOpen hW' hG hr
    have h2 := eventually_countIn_lt_of_isClosed hP' hF hr'
    have h3 : ∀ᶠ i in L, r * (((W i).card : ℝ) / (P i).card) ≤ r' := by
      filter_upwards [h1, h2] with i hi1 hi2
      have hc1 : countIn (f i) (W i) G ≤ countIn (f i) (P i) F :=
        (countIn_mono_set (f i) (hWP i) G).trans (countIn_mono (f i) (P i) hGF)
      have hc1' : (countIn (f i) (W i) G : ℝ) ≤ countIn (f i) (P i) F := by exact_mod_cast hc1
      have hPpos : (0 : ℝ) < (P i).card := by exact_mod_cast (hP i).card_pos
      rw [← mul_div_assoc, div_le_iff₀ hPpos]
      linarith
    exact le_of_tendsto (hβ.const_mul r) h3
  rcases eq_or_lt_of_le hβ0 with h0 | hpos
  · rw [← h0, zero_mul]; exact ENNReal.toReal_nonneg
  refine le_of_forall_gt_imp_ge_of_dense (fun r' hr' => ?_)
  have : ((μ' : Measure α) G).toReal ≤ r' / β := by
    refine le_of_forall_lt_imp_le_of_dense (fun r hr => ?_)
    rw [le_div_iff₀ hpos]
    exact key r hr r' hr'
  rw [mul_comm, ← le_div_iff₀ hpos]
  exact this

variable [TopologicalSpace.PseudoMetrizableSpace α] [NormalSpace α]

/-- Closed sets. -/
theorem toReal_le_of_subset_closed (hWP : ∀ i, W i ⊆ P i)
    (hW' : Tendsto (fun i => empiricalPM (f i) (W i) (hW i)) L (𝓝 μ'))
    (hP' : Tendsto (fun i => empiricalPM (f i) (P i) (hP i)) L (𝓝 ν))
    (hβ : Tendsto (fun i => ((W i).card : ℝ) / (P i).card) L (𝓝 β))
    {F : Set α} (hF : IsClosed F) :
    β * ((μ' : Measure α) F).toReal ≤ ((ν : Measure α) F).toReal := by
  have hβ0 : 0 ≤ β := ge_of_tendsto hβ (Eventually.of_forall fun i => by positivity)
  refine le_of_forall_gt_imp_ge_of_dense (fun r hr => ?_)
  -- an open `U ⊇ F` with `ν U < r`, then `F ⊆ G ⊆ closure G ⊆ U`
  have hr' : (ν : Measure α) F < ENNReal.ofReal r := by
    rwa [← ENNReal.ofReal_toReal (measure_ne_top (ν : Measure α) F),
      ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hr)]
  obtain ⟨U, hFU, hUo, hU⟩ := Set.exists_isOpen_lt_of_lt F _ hr'
  obtain ⟨G, hGo, hFG, hGU⟩ := normal_exists_closure_subset hF hUo hFU
  have h1 := toReal_le_of_subset_open hWP hW' hP' hβ hGo isClosed_closure subset_closure
  have h2 : ((μ' : Measure α) F).toReal ≤ ((μ' : Measure α) G).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hFG)
  have h3 : ((ν : Measure α) (closure G)).toReal ≤ ((ν : Measure α) U).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hGU)
  have h4 : ((ν : Measure α) U).toReal < r := by
    rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact hU
  nlinarith [mul_le_mul_of_nonneg_left h2 hβ0]

/-- **Domination of limits.** If `Wᵢ ⊆ Pᵢ`, `|Wᵢ|/|Pᵢ| → β` and the empirical measures of `f`
on `Wᵢ` and on `Pᵢ` converge to `μ'` and `ν`, then `β μ' ≤ ν`. -/
theorem toReal_le_of_subset (hWP : ∀ i, W i ⊆ P i)
    (hW' : Tendsto (fun i => empiricalPM (f i) (W i) (hW i)) L (𝓝 μ'))
    (hP' : Tendsto (fun i => empiricalPM (f i) (P i) (hP i)) L (𝓝 ν))
    (hβ : Tendsto (fun i => ((W i).card : ℝ) / (P i).card) L (𝓝 β))
    {E : Set α} (hE : MeasurableSet E) :
    β * ((μ' : Measure α) E).toReal ≤ ((ν : Measure α) E).toReal := by
  have hβ0 : 0 ≤ β := ge_of_tendsto hβ (Eventually.of_forall fun i => by positivity)
  by_contra hlt
  push Not at hlt
  rcases eq_or_lt_of_le hβ0 with h0 | hpos
  · rw [← h0, zero_mul] at hlt
    exact absurd hlt (not_lt.mpr ENNReal.toReal_nonneg)
  have hlt' : ENNReal.ofReal (((ν : Measure α) E).toReal / β) < (μ' : Measure α) E := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μ' : Measure α) E),
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity), div_lt_iff₀ hpos, mul_comm]
    exact hlt
  obtain ⟨K, hKE, hKc, hK⟩ := hE.exists_lt_isClosed_of_ne_top (measure_ne_top _ _) hlt'
  have h1 := toReal_le_of_subset_closed hWP hW' hP' hβ hKc
  have h2 : ((ν : Measure α) E).toReal / β < ((μ' : Measure α) K).toReal := by
    rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity),
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact hK
  have h3 : ((ν : Measure α) K).toReal ≤ ((ν : Measure α) E).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hKE)
  rw [div_lt_iff₀ hpos] at h2
  linarith

end Domination

/-! ### Sequences tending to zero -/

/-- The widths `ε j = e/(j+1)`. -/
theorem eventually_div_succ_le {e δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j : ℕ in atTop, e / ((j : ℝ) + 1) ≤ δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (e / δ)
  filter_upwards [eventually_ge_atTop N] with j hj
  rw [div_le_iff₀ (by positivity)]
  have : (N : ℝ) ≤ j := by exact_mod_cast hj
  rw [div_lt_iff₀ hδ] at hN
  nlinarith

/-- The sequence `e m = 1/(m+2)`. -/
noncomputable def eSeq (m : ℕ) : ℝ := 1 / ((m : ℝ) + 2)

theorem eSeq_pos (m : ℕ) : 0 < eSeq m := by unfold eSeq; positivity

theorem eSeq_le_half (m : ℕ) : eSeq m ≤ 1 / 2 := by
  unfold eSeq
  apply one_div_le_one_div_of_le (by norm_num)
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

theorem eSeq_anti : Antitone eSeq := by
  intro m m' hmm'
  unfold eSeq
  apply one_div_le_one_div_of_le (by positivity)
  have : (m : ℝ) ≤ m' := by exact_mod_cast hmm'
  linarith

theorem eventually_eSeq_lt {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m in atTop, eSeq m < ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine eventually_atTop.mpr ⟨n, fun m hm => lt_of_le_of_lt ?_ hn⟩
  unfold eSeq
  apply one_div_le_one_div_of_le (by positivity)
  have : (n : ℝ) ≤ m := by exact_mod_cast hm
  linarith

theorem exists_eSeq_lt {ε : ℝ} (hε : 0 < ε) : ∃ m, eSeq m < ε :=
  (eventually_eSeq_lt hε).exists

/-! ### Pushforward -/

theorem empirical_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (f : Pt → α)
    (P : Finset Pt) {g : α → β} (hg : Measurable g) :
    (empirical f P).map g = empirical (g ∘ f) P := by
  refine Measure.ext (fun s hs => ?_)
  rw [Measure.map_apply hg hs, empirical_apply _ _ (hg hs), empirical_apply _ _ hs]
  rfl

theorem empiricalPM_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (f : Pt → α)
    (P : Finset Pt) (hP : P.Nonempty) {g : α → β} (hg : Measurable g) :
    (empiricalPM f P hP).map g = empiricalPM (g ∘ f) P hP := by
  apply Subtype.ext
  exact empirical_map f P hg

/-- Weak convergence of empirical measures is preserved by continuous maps. -/
theorem tendsto_empiricalPM_comp {α β ι : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β]
    {L : Filter ι} {f : ι → Pt → α} {P : ι → Finset Pt} {hP : ∀ i, (P i).Nonempty}
    {μ : ProbabilityMeasure α}
    (hlim : Tendsto (fun i => empiricalPM (f i) (P i) (hP i)) L (𝓝 μ)) {g : α → β}
    (hg : Continuous g) :
    Tendsto (fun i => empiricalPM (g ∘ f i) (P i) (hP i)) L
      (𝓝 (μ.map g)) := by
  have := ((ProbabilityMeasure.continuous_map hg).tendsto μ).comp hlim
  refine this.congr (fun i => ?_)
  exact empiricalPM_map _ _ _ hg.measurable

/-! ### Subsequential limits (Prokhorov) -/

/-- If all values lie in a fixed compact set, a subsequence of the empirical measures converges
weakly. -/
theorem exists_subseq_tendsto_empiricalPM {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [T2Space α] [BorelSpace α] [TopologicalSpace.PseudoMetrizableSpace α]
    [TopologicalSpace.SeparableSpace α]
    (f : ℕ → Pt → α) (P : ℕ → Finset Pt) (hP : ∀ n, (P n).Nonempty) {K : Set α}
    (hK : IsCompact K) (hmem : ∀ n, ∀ p ∈ P n, f n p ∈ K) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure α), StrictMono φ ∧
      Tendsto (fun n => empiricalPM (f (φ n)) (P (φ n)) (hP (φ n))) atTop (𝓝 μ) := by
  set S := range (fun n => empiricalPM (f n) (P n) (hP n))
  have htight : IsTightMeasureSet {((μ : ProbabilityMeasure α) : Measure α) | μ ∈ S} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    have : (empiricalPM (f n) (P n) (hP n) : Measure α) Kᶜ = 0 := by
      rw [empiricalPM_apply _ _ _ hK.isClosed.measurableSet.compl]
      have : countIn (f n) (P n) Kᶜ = 0 := by
        simp only [countIn, Finset.card_eq_zero]
        refine Finset.eq_empty_of_forall_notMem (fun p hp => ?_)
        simp only [Finset.mem_filter, mem_compl_iff] at hp
        exact hp.2 (hmem n p hp.1)
      simp [this]
    rw [this]
    exact zero_le
  have hcomp := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨μ, -, φ, hφ, hlim⟩ :=
    hcomp.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨φ, μ, hφ, hlim⟩

/-! ### Null level sets -/

/-! ### New sequences in `𝓕` from old ones -/

/-- Sizes bounded below by a fixed fraction of sizes tending to infinity tend to infinity. -/
theorem tendsto_card_of_ge {c : ℝ} (hc : 0 < c) {f g : ℕ → ℕ}
    (hg : Tendsto g atTop atTop) (h : ∀ n, c * g n ≤ f n) : Tendsto f atTop atTop := by
  refine tendsto_atTop.2 (fun b => ?_)
  filter_upwards [tendsto_atTop.1 hg ⌈(b : ℝ) / c⌉₊] with n hn
  have h1 : (b : ℝ) / c ≤ g n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rw [div_le_iff₀ hc] at h1
  have := h n
  have : (b : ℝ) ≤ f n := by nlinarith
  exact_mod_cast this

/-- A subsequence of a sequence in `𝓕`. -/
def FSeq.comp {k M : ℕ} (S : FSeq k M) (φ : ℕ → ℕ) (hφ : StrictMono φ) : FSeq k M where
  P n := S.P (φ n)
  inF n := S.inF (φ n)
  nonempty n := S.nonempty (φ n)
  card_tendsto := S.card_tendsto.comp hφ.tendsto_atTop

/-- The image of a sequence in `𝓕` under an affine equivalence. -/
noncomputable def FSeq.image {k M : ℕ} (S : FSeq k M) (A : Pt ≃ᵃ[ℝ] Pt) : FSeq k M where
  P n := (S.P n).image A
  inF n := inF_map_affineEquiv A (S.inF n)
  nonempty n := (S.nonempty n).image _
  card_tendsto := by
    simp_rw [Finset.card_image_of_injective _ A.injective]
    exact S.card_tendsto

/-- The images of a subsequence of a sequence in `𝓕` under a sequence of affine equivalences. -/
noncomputable def FSeq.mapSeq {k M : ℕ} (S : FSeq k M) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (A : ℕ → Pt ≃ᵃ[ℝ] Pt) : FSeq k M where
  P n := (S.P (φ n)).image (A n)
  inF n := inF_map_affineEquiv (A n) (S.inF (φ n))
  nonempty n := (S.nonempty (φ n)).image _
  card_tendsto := by
    simp_rw [Finset.card_image_of_injective _ (A _).injective]
    exact S.card_tendsto.comp hφ.tendsto_atTop

/-- Sets in `𝓕` of size at least a fixed fraction of a subsequence of an `FSeq` form an
`FSeq`. -/
noncomputable def FSeq.ofDominating {k M : ℕ} (S : FSeq k M) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (Q : ℕ → Finset Pt) (hQ : ∀ n, InF k M (Q n)) {c : ℝ} (hc : 0 < c)
    (hcard : ∀ n, c * (S.P (φ n)).card ≤ (Q n).card) : FSeq k M where
  P := Q
  inF := hQ
  nonempty n := by
    have h1 : (1 : ℝ) ≤ (S.P (φ n)).card := by exact_mod_cast (S.nonempty (φ n)).card_pos
    have h2 : (0 : ℝ) < (Q n).card := by nlinarith [hcard n]
    exact Finset.card_pos.mp (by exact_mod_cast h2)
  card_tendsto := tendsto_card_of_ge (g := fun n => (S.P (φ n)).card) hc
    (S.card_tendsto.comp hφ.tendsto_atTop) hcard

end BLBC
