/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.Empirical

@[expose] public section

/-!
# Lemma 9 (atomless block): measure-theoretic and analytic tools

Paper reference: §5.1, proof of Lemma 9.

Ingredients of the proof of Lemma 9 that do not involve point sets:
* `tendsto_of_quantile`: quantiles of empirical distributions converge to an atom `z` at relative
  ranks strictly between `ν(-∞, z)` and `ν(-∞, z]` ("intervals of constancy");
* `volume_Ioo_diff_atoms`: for a purely atomic `ν` these rank intervals fill `(u, v)` up to a null
  set;
* `null_of_porous`: a set whose trace on every interval misses (up to a null set) a subinterval
  of proportional length is null (this replaces the Lebesgue density theorem);
* `exists_few_bad_cells`: if two families of good rank intervals (one for each side of every
  coarse grid point) have full measure, then for fine grids only a small fraction of the cells
  are bad (dominated convergence for indicators);
* `exists_diag` (diagonal subsequence) and `exists_window_limit` (limits of index windows).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BLBC

open scoped Classical

namespace AtomlessBlock

/-! ### Quantiles converge on intervals of constancy -/

theorem tendsto_of_quantile {ι : Type*} {L : Filter ι} {f : ι → Pt → ℝ} {B : ι → Finset Pt}
    {hB : ∀ i, (B i).Nonempty} {ν : ProbabilityMeasure ℝ}
    (hlim : Tendsto (fun i => empiricalPM (f i) (B i) (hB i)) L (𝓝 ν))
    {y lo hi : ι → ℝ} {σ : ℝ} (hlo : Tendsto lo L (𝓝 σ)) (hhi : Tendsto hi L (𝓝 σ))
    (h1 : ∀ᶠ i in L, lo i * (B i).card ≤ countIn (f i) (B i) (Iic (y i)))
    (h2 : ∀ᶠ i in L, (countIn (f i) (B i) (Iio (y i)) : ℝ) ≤ hi i * (B i).card)
    {z : ℝ} (hz1 : ((ν : Measure ℝ) (Iio z)).toReal < σ)
    (hz2 : σ < ((ν : Measure ℝ) (Iic z)).toReal) :
    Tendsto y L (𝓝 z) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have hle : ((ν : Measure ℝ) (Iic a)).toReal ≤ ((ν : Measure ℝ) (Iio z)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iic_subset_Iio.mpr ha))
    obtain ⟨ρ, hρ1, hρ2⟩ := exists_between (hle.trans_lt hz1)
    have e1 := eventually_countIn_lt_of_isClosed hlim isClosed_Iic hρ1
    have e2 := hlo.eventually (lt_mem_nhds hρ2)
    filter_upwards [e1, e2, h1] with i hi1 hi2 hi3
    by_contra hya
    push Not at hya
    have hmono : (countIn (f i) (B i) (Iic (y i)) : ℝ) ≤ countIn (f i) (B i) (Iic a) := by
      exact_mod_cast countIn_mono _ _ (Iic_subset_Iic.mpr hya)
    have hc : (0 : ℝ) < (B i).card := by exact_mod_cast (hB i).card_pos
    nlinarith
  · intro b hb
    have hle : ((ν : Measure ℝ) (Iic z)).toReal ≤ ((ν : Measure ℝ) (Iio b)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iic_subset_Iio.mpr hb))
    obtain ⟨ρ, hρ1, hρ2⟩ := exists_between (hz2.trans_le hle)
    have e1 := eventually_lt_countIn_of_isOpen hlim isOpen_Iio hρ2
    have e2 := hhi.eventually (gt_mem_nhds hρ1)
    filter_upwards [e1, e2, h2] with i hi1 hi2 hi3
    by_contra hyb
    push Not at hyb
    have hmono : (countIn (f i) (B i) (Iio b) : ℝ) ≤ countIn (f i) (B i) (Iio (y i)) := by
      exact_mod_cast countIn_mono _ _ (Iio_subset_Iio hyb)
    have hc : (0 : ℝ) < (B i).card := by exact_mod_cast (hB i).card_pos
    nlinarith

/-! ### Intervals of constancy of a purely atomic measure -/

/-- The atoms of a purely atomic probability measure carry full mass. -/
theorem measure_atoms_eq_one {ν : ProbabilityMeasure ℝ} (hpa : PurelyAtomic (ν : Measure ℝ)) :
    (ν : Measure ℝ) {z | 0 < (ν : Measure ℝ) {z}} = 1 := by
  have hA : {z : ℝ | 0 < (ν : Measure ℝ) {z}}.Countable := by
    have := Measure.countable_meas_level_set_pos (μ := (ν : Measure ℝ)) (g := id) measurable_id
    simpa using this
  have hc : {z : ℝ | 0 < (ν : Measure ℝ) {z}}ᶜ = {z | (ν : Measure ℝ) {z} = 0} := by
    ext z
    simp only [mem_compl_iff, mem_ofPred_eq, not_lt, nonpos_iff_eq_zero]
  have h0 : (ν : Measure ℝ) {z : ℝ | 0 < (ν : Measure ℝ) {z}}ᶜ = 0 := by
    rw [hc]
    unfold PurelyAtomic nonatomicPart at hpa
    exact Measure.restrict_eq_zero.mp hpa
  have := measure_add_measure_compl (μ := (ν : Measure ℝ)) hA.measurableSet
  rw [h0, add_zero, measure_univ] at this
  exact this

theorem volume_Ioo_diff_atoms {ν : ProbabilityMeasure ℝ} (hpa : PurelyAtomic (ν : Measure ℝ))
    {u v : ℝ} (huv : u ≤ v) :
    volume (Ioo u v \ ⋃ z ∈ {z : ℝ | 0 < (ν : Measure ℝ) {z}},
      Ioo (u + (v - u) * ((ν : Measure ℝ) (Iio z)).toReal)
        (u + (v - u) * ((ν : Measure ℝ) (Iic z)).toReal)) = 0 := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (ν : Measure ℝ) := ⟨_, rfl⟩
  have hprob : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  rw [← hμ]
  obtain ⟨A, hAd⟩ : ∃ A, A = {z : ℝ | 0 < μ {z}} := ⟨_, rfl⟩
  rw [← hAd]
  have hA : A.Countable := by
    have := Measure.countable_meas_level_set_pos (μ := μ) (g := id) measurable_id
    rw [hAd]; simpa using this
  obtain ⟨J, hJ⟩ : ∃ J : ℝ → Set ℝ, J = fun z => Ioo (u + (v - u) * (μ (Iio z)).toReal)
      (u + (v - u) * (μ (Iic z)).toReal) := ⟨_, rfl⟩
  have hJz : ∀ z, Ioo (u + (v - u) * (μ (Iio z)).toReal) (u + (v - u) * (μ (Iic z)).toReal) =
      J z := fun z => by rw [hJ]
  simp_rw [hJz]
  have hdisj : A.PairwiseDisjoint J := by
    have key : ∀ z z', z < z' → Disjoint (J z) (J z') := by
      intro z z' h
      have : (μ (Iic z)).toReal ≤ (μ (Iio z')).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iic_subset_Iio.mpr h))
      have hm : (v - u) * (μ (Iic z)).toReal ≤ (v - u) * (μ (Iio z')).toReal :=
        mul_le_mul_of_nonneg_left this (by linarith)
      rw [hJ]
      exact Set.disjoint_left.mpr (fun s hs hs' => by
        simp only [mem_Ioo] at hs hs'
        linarith [hs.2, hs'.1])
    intro z _ z' _ hzz'
    rcases lt_or_gt_of_ne hzz' with h | h
    · exact key z z' h
    · exact (key z' z h).symm
  have hvolJ : ∀ z, volume (J z) = ENNReal.ofReal (v - u) * μ {z} := by
    intro z
    rw [hJ]
    simp only [Real.volume_Ioo]
    have hIic : μ (Iic z) = μ (Iio z) + μ {z} := by
      rw [← Iio_union_right, measure_union (Set.disjoint_left.mpr (fun s hs hs' => by
        simp only [mem_Iio] at hs; simp only [mem_singleton_iff] at hs'; rw [hs'] at hs;
        exact lt_irrefl _ hs)) (measurableSet_singleton z)]
    have h' : (μ (Iic z)).toReal = (μ (Iio z)).toReal + (μ {z}).toReal := by
      rw [hIic, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    rw [show u + (v - u) * (μ (Iic z)).toReal - (u + (v - u) * (μ (Iio z)).toReal) =
      (v - u) * (μ {z}).toReal by rw [h']; ring]
    rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hsum : volume (⋃ z ∈ A, J z) = ENNReal.ofReal (v - u) := by
    rw [measure_biUnion hA hdisj (fun z _ => by rw [hJ]; exact measurableSet_Ioo)]
    simp_rw [hvolJ]
    rw [ENNReal.tsum_mul_left]
    have hsing : ∑' z : A, μ {(z : ℝ)} = 1 := by
      rw [← measure_biUnion hA (fun z _ z' _ h => Set.disjoint_singleton.mpr h)
        (fun _ _ => measurableSet_singleton _)]
      rw [Set.biUnion_of_singleton, hAd, hμ]
      exact measure_atoms_eq_one hpa
    rw [hsing, mul_one]
  have hsub : (⋃ z ∈ A, J z) ⊆ Ioo u v := by
    intro s hs
    simp only [mem_iUnion] at hs
    obtain ⟨z, -, hs⟩ := hs
    rw [hJ] at hs
    simp only [mem_Ioo] at hs ⊢
    have h1 : 0 ≤ (μ (Iio z)).toReal := ENNReal.toReal_nonneg
    have h2 : (μ (Iic z)).toReal ≤ 1 := by
      have : μ (Iic z) ≤ 1 := prob_le_one
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
    constructor <;> nlinarith
  have hmeas : MeasurableSet (⋃ z ∈ A, J z) :=
    MeasurableSet.biUnion hA (fun z _ => by rw [hJ]; exact measurableSet_Ioo)
  rw [measure_sdiff hsub hmeas.nullMeasurableSet (by rw [hsum]; exact ENNReal.ofReal_ne_top),
    Real.volume_Ioo, hsum, tsub_self]

/-! ### Porous sets are null -/

/-- A set `E` such that every interval `[a, b] ⊆ (a₀, b₀)` with rational endpoints contains a
subinterval `(u, v)` of length at least `c (b - a)` on which `E` is null, is null in
`(a₀, b₀)`. (Iterating gives `|E ∩ [a, b]| ≤ (1 - c)ᵏ (b - a)`.) This replaces the Lebesgue
density theorem in the paper. -/
theorem null_of_porous {E : Set ℝ} {a₀ b₀ c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (h : ∀ a b : ℚ, a₀ < a → a < b → (b : ℝ) < b₀ → ∃ u v : ℚ, a ≤ u ∧ u < v ∧ v ≤ b ∧
      c * (b - a) ≤ v - u ∧ volume (E ∩ Ioo (u : ℝ) v) = 0) :
    volume (E ∩ Ioo a₀ b₀) = 0 := by
  have key : ∀ k : ℕ, ∀ a b : ℚ, a₀ < a → a ≤ b → (b : ℝ) < b₀ →
      volume (E ∩ Icc (a : ℝ) b) ≤ ENNReal.ofReal ((1 - c) ^ k * (b - a)) := by
    intro k
    induction k with
    | zero =>
      intro a b _ _ _
      simp only [pow_zero, one_mul]
      exact (measure_mono inter_subset_right).trans (Real.volume_Icc).le
    | succ k ih =>
      intro a b ha hab hb
      rcases eq_or_lt_of_le hab with heq | hlt
      · subst heq
        refine le_of_eq_of_le ?_ (zero_le)
        exact measure_mono_null (fun s hs => by
          obtain ⟨-, h1, h2⟩ := hs; exact le_antisymm h2 h1) (measure_singleton (a : ℝ))
      obtain ⟨u, v, hau, huv, hvb, hlen, hnull⟩ := h a b ha hlt hb
      have hau' : (a : ℝ) ≤ u := by exact_mod_cast hau
      have hvb' : (v : ℝ) ≤ b := by exact_mod_cast hvb
      have huv' : (u : ℝ) < v := by exact_mod_cast huv
      have hsub : E ∩ Icc (a : ℝ) b ⊆ (E ∩ Icc (a : ℝ) u ∪ E ∩ Ioo (u : ℝ) v) ∪
          E ∩ Icc (v : ℝ) b := by
        rintro s ⟨hs, h1, h2⟩
        by_cases hsu : s ≤ u
        · exact Or.inl (Or.inl ⟨hs, h1, hsu⟩)
        · by_cases hsv : s < v
          · exact Or.inl (Or.inr ⟨hs, lt_of_not_ge hsu, hsv⟩)
          · exact Or.inr ⟨hs, le_of_not_gt hsv, h2⟩
      have i1 := ih a u ha hau (lt_of_le_of_lt hvb' hb |>.trans_le' huv'.le)
      have i2 := ih v b (lt_of_lt_of_le ha (hau'.trans huv'.le)) hvb hb
      have hk : (0 : ℝ) ≤ (1 - c) ^ k := pow_nonneg (by linarith) k
      calc volume (E ∩ Icc (a : ℝ) b)
          ≤ volume (E ∩ Icc (a : ℝ) u) + volume (E ∩ Ioo (u : ℝ) v) +
              volume (E ∩ Icc (v : ℝ) b) :=
            (measure_mono hsub).trans ((measure_union_le _ _).trans
              (add_le_add (measure_union_le _ _) le_rfl))
        _ ≤ ENNReal.ofReal ((1 - c) ^ k * (u - a)) + 0 +
              ENNReal.ofReal ((1 - c) ^ k * (b - v)) := by
            rw [hnull]; gcongr
        _ = ENNReal.ofReal ((1 - c) ^ k * (u - a) + (1 - c) ^ k * (b - v)) := by
            rw [add_zero, ENNReal.ofReal_add (mul_nonneg hk (by linarith))
              (mul_nonneg hk (by linarith))]
        _ ≤ ENNReal.ofReal ((1 - c) ^ (k + 1) * (b - a)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [pow_succ]
            nlinarith
  have hnull : ∀ a b : ℚ, a₀ < a → a ≤ b → (b : ℝ) < b₀ → volume (E ∩ Icc (a : ℝ) b) = 0 := by
    intro a b ha hab hb
    have ht : Tendsto (fun k : ℕ => ENNReal.ofReal ((1 - c) ^ k * (b - a))) atTop
        (𝓝 (ENNReal.ofReal (0 * (b - a)))) :=
      ENNReal.tendsto_ofReal ((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith)
        (by linarith)).mul_const _)
    rw [zero_mul, ENNReal.ofReal_zero] at ht
    exact le_antisymm (ge_of_tendsto' ht (fun k => key k a b ha hab hb)) (zero_le)
  have hcov : E ∩ Ioo a₀ b₀ ⊆ ⋃ a : ℚ, ⋃ b : ℚ,
      (if a₀ < a ∧ a ≤ b ∧ (b : ℝ) < b₀ then E ∩ Icc (a : ℝ) b else ∅) := by
    rintro s ⟨hs, h1, h2⟩
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn h1
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn h2
    simp only [mem_iUnion]
    refine ⟨a, b, ?_⟩
    have hab : a ≤ b := by exact_mod_cast (ha2.trans hb1).le
    simp only [ha1, hab, hb2, and_self, ite_true]
    exact ⟨hs, ha2.le, hb1.le⟩
  refine measure_mono_null hcov (measure_iUnion_null (fun a => measure_iUnion_null (fun b => ?_)))
  split_ifs with hab
  · exact hnull a b hab.1 hab.2.1 hab.2.2
  · exact measure_empty

/-! ### Few bad cells -/

/-- A cell `[a/m, (a+1)/m]` (`m = m₀ r`, inside the coarse cell `a / r`) is good if, for each
coarse grid point `t = i/m₀`, it satisfies the left condition when it lies to the left of `t`,
and the right condition otherwise. -/
def CellGood (m₀ r : ℕ) (Lft Rgt : ℝ → ℝ → ℝ → Prop) (a : ℕ) : Prop :=
  ∀ i ∈ Finset.Ico 1 m₀,
    (a / r < i → Lft ((i : ℝ) / m₀) ((a : ℝ) / ((m₀ * r : ℕ) : ℝ))
      (((a : ℝ) + 1) / ((m₀ * r : ℕ) : ℝ))) ∧
    (i ≤ a / r → Rgt ((i : ℝ) / m₀) ((a : ℝ) / ((m₀ * r : ℕ) : ℝ))
      (((a : ℝ) + 1) / ((m₀ * r : ℕ) : ℝ)))

/-- The union of the bad cells. -/
noncomputable def badSet (m₀ r : ℕ) (Lft Rgt : ℝ → ℝ → ℝ → Prop) : Set ℝ :=
  ⋃ a ∈ (Finset.range (m₀ * r)).filter (fun a => ¬ CellGood m₀ r Lft Rgt a),
    Ico ((a : ℝ) / ((m₀ * r : ℕ) : ℝ)) (((a : ℝ) + 1) / ((m₀ * r : ℕ) : ℝ))

theorem mem_Ico_cell_iff {p m : ℝ} (hm : 0 < m) {a : ℕ} (hp : 0 ≤ p) :
    p ∈ Ico ((a : ℝ) / m) (((a : ℝ) + 1) / m) ↔ a = ⌊p * m⌋₊ := by
  rw [mem_Ico, div_le_iff₀ hm, lt_div_iff₀ hm, eq_comm, Nat.floor_eq_iff (by positivity)]

theorem volume_badSet (m₀ r : ℕ) (hm : 0 < m₀ * r) (Lft Rgt : ℝ → ℝ → ℝ → Prop) :
    volume (badSet m₀ r Lft Rgt) = ENNReal.ofReal
      ((((Finset.range (m₀ * r)).filter (fun a => ¬ CellGood m₀ r Lft Rgt a)).card : ℝ) /
        ((m₀ * r : ℕ) : ℝ)) := by
  have hm' : (0 : ℝ) < ((m₀ * r : ℕ) : ℝ) := by exact_mod_cast hm
  unfold badSet
  rw [measure_biUnion_finset]
  · simp only [Real.volume_Ico]
    have : ∀ a : ℕ, ((a : ℝ) + 1) / ((m₀ * r : ℕ) : ℝ) - (a : ℝ) / ((m₀ * r : ℕ) : ℝ) =
        1 / ((m₀ * r : ℕ) : ℝ) := fun a => by ring
    simp_rw [this]
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
      (Nat.cast_nonneg _), mul_one_div]
  · intro a _ b _ hab
    refine Set.disjoint_left.mpr (fun p hpa hpb => hab ?_)
    have hp : 0 ≤ p := le_trans (by positivity) hpa.1
    rw [mem_Ico_cell_iff hm' hp] at hpa hpb
    rw [hpa, hpb]
  · intro a _
    exact measurableSet_Ico

theorem badSet_subset (m₀ r : ℕ) (Lft Rgt : ℝ → ℝ → ℝ → Prop) :
    badSet m₀ r Lft Rgt ⊆ Icc 0 1 := by
  intro p hp
  unfold badSet at hp
  simp only [mem_iUnion, Finset.mem_filter, Finset.mem_range] at hp
  obtain ⟨a, ⟨ha, -⟩, h1, h2⟩ := hp
  have hm : 0 < m₀ * r := by omega
  have hm' : (0 : ℝ) < ((m₀ * r : ℕ) : ℝ) := by exact_mod_cast hm
  have ha' : (a : ℝ) + 1 ≤ ((m₀ * r : ℕ) : ℝ) := by exact_mod_cast ha
  constructor
  · exact le_trans (by positivity) h1
  · refine (h2.trans_le ?_).le
    rw [div_le_one hm']; exact ha'

/-- **Few bad cells.** If, for each coarse grid point `t = i/m₀`, almost every point of `(0, t)`
lies inside a rank interval satisfying the (monotone) left condition, and almost every point of
`(t, 1)` inside one satisfying the right condition, then for some fine grid `m = m₀ r` at most a
fraction `δ` of the cells are bad. -/
theorem exists_few_bad_cells {m₀ : ℕ} (hm₀ : 0 < m₀) {Lft Rgt : ℝ → ℝ → ℝ → Prop}
    (hLmono : ∀ t lo hi lo' hi', Lft t lo hi → lo ≤ lo' → hi' ≤ hi → Lft t lo' hi')
    (hRmono : ∀ t lo hi lo' hi', Rgt t lo hi → lo ≤ lo' → hi' ≤ hi → Rgt t lo' hi')
    (hL : ∀ i ∈ Finset.Ico 1 m₀, volume (Ioo 0 ((i : ℝ) / m₀) \
        {p | ∃ lo hi, lo < p ∧ p < hi ∧ Lft ((i : ℝ) / m₀) lo hi}) = 0)
    (hR : ∀ i ∈ Finset.Ico 1 m₀, volume (Ioo ((i : ℝ) / m₀) 1 \
        {p | ∃ lo hi, lo < p ∧ p < hi ∧ Rgt ((i : ℝ) / m₀) lo hi}) = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℕ, 0 < r ∧ (((Finset.range (m₀ * r)).filter
      (fun a => ¬ CellGood m₀ r Lft Rgt a)).card : ℝ) ≤ δ * ((m₀ * r : ℕ) : ℝ) := by
  have hm₀' : (0 : ℝ) < m₀ := by exact_mod_cast hm₀
  -- the exceptional null set
  obtain ⟨Z, hZ⟩ : ∃ Z : Set ℝ, Z = {0} ∪ ⋃ i ∈ Finset.Ico 1 m₀,
      ({(i : ℝ) / m₀} ∪ (Ioo 0 ((i : ℝ) / m₀) \
        {p | ∃ lo hi, lo < p ∧ p < hi ∧ Lft ((i : ℝ) / m₀) lo hi}) ∪
      (Ioo ((i : ℝ) / m₀) 1 \ {p | ∃ lo hi, lo < p ∧ p < hi ∧ Rgt ((i : ℝ) / m₀) lo hi})) :=
    ⟨_, rfl⟩
  have hZ0 : volume Z = 0 := by
    rw [hZ]
    refine measure_union_null (measure_singleton 0) ?_
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr (fun i hi => ?_)
    refine measure_union_null (measure_union_null (measure_singleton _) (hL i hi)) (hR i hi)
  have hae : ∀ᵐ p ∂volume, p ∉ Z := measure_eq_zero_iff_ae_notMem.mp hZ0
  have hlim : Tendsto (fun r => volume (badSet m₀ r Lft Rgt)) atTop (𝓝 (volume (∅ : Set ℝ))) := by
    refine tendsto_measure_of_ae_tendsto_indicator atTop MeasurableSet.empty
      (fun r => ?_) measurableSet_Icc (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (Eventually.of_forall (fun r => badSet_subset m₀ r Lft Rgt)) ?_
    · unfold badSet
      exact Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_Ico)
    filter_upwards [hae] with p hp
    simp only [mem_empty_iff_false, iff_false]
    by_cases hp01 : p ∈ Ico (0 : ℝ) 1
    swap
    · exact Eventually.of_forall (fun r h => hp01 ⟨(badSet_subset m₀ r Lft Rgt h).1,
        lt_of_le_of_ne (badSet_subset m₀ r Lft Rgt h).2 (fun h1 => by
          -- `p = 1` is not in any cell
          unfold badSet at h
          simp only [mem_iUnion, Finset.mem_filter, Finset.mem_range] at h
          obtain ⟨a, ⟨ha, -⟩, -, h2⟩ := h
          have hm : 0 < m₀ * r := by omega
          have hm' : (0 : ℝ) < ((m₀ * r : ℕ) : ℝ) := by exact_mod_cast hm
          have ha' : (a : ℝ) + 1 ≤ ((m₀ * r : ℕ) : ℝ) := by exact_mod_cast ha
          rw [h1, lt_div_iff₀ hm'] at h2
          linarith)⟩)
    have hp0 : p ≠ 0 := fun h => hp (by rw [hZ]; exact Or.inl h)
    have hpZ : ∀ i ∈ Finset.Ico 1 m₀, p ≠ (i : ℝ) / m₀ ∧
        (p ∈ Ioo 0 ((i : ℝ) / m₀) → ∃ lo hi, lo < p ∧ p < hi ∧ Lft ((i : ℝ) / m₀) lo hi) ∧
        (p ∈ Ioo ((i : ℝ) / m₀) 1 → ∃ lo hi, lo < p ∧ p < hi ∧ Rgt ((i : ℝ) / m₀) lo hi) := by
      intro i hi
      have hn : p ∉ ({(i : ℝ) / m₀} ∪ (Ioo 0 ((i : ℝ) / m₀) \
        {p | ∃ lo hi, lo < p ∧ p < hi ∧ Lft ((i : ℝ) / m₀) lo hi}) ∪
          (Ioo ((i : ℝ) / m₀) 1 \ {p | ∃ lo hi, lo < p ∧ p < hi ∧
            Rgt ((i : ℝ) / m₀) lo hi})) := fun h => hp (by
        rw [hZ]; exact Or.inr (mem_biUnion (x := i) hi h))
      refine ⟨fun h => hn (Or.inl (Or.inl (mem_singleton_iff.mpr h))), fun h => ?_, fun h => ?_⟩
      · by_contra hc; exact hn (Or.inl (Or.inr ⟨h, hc⟩))
      · by_contra hc; exact hn (Or.inr ⟨h, hc⟩)
    have hpos : 0 < p := lt_of_le_of_ne hp01.1 (Ne.symm hp0)
    -- for each coarse grid point, eventually the cell of `p` satisfies its condition
    have hcells : ∀ i ∈ Finset.Ico 1 m₀, ∀ᶠ r : ℕ in atTop,
        (p < (i : ℝ) / m₀ → Lft ((i : ℝ) / m₀) ((⌊p * ((m₀ * r : ℕ) : ℝ)⌋₊ : ℝ) /
          ((m₀ * r : ℕ) : ℝ)) (((⌊p * ((m₀ * r : ℕ) : ℝ)⌋₊ : ℝ) + 1) / ((m₀ * r : ℕ) : ℝ))) ∧
        ((i : ℝ) / m₀ < p → Rgt ((i : ℝ) / m₀) ((⌊p * ((m₀ * r : ℕ) : ℝ)⌋₊ : ℝ) /
          ((m₀ * r : ℕ) : ℝ)) (((⌊p * ((m₀ * r : ℕ) : ℝ)⌋₊ : ℝ) + 1) / ((m₀ * r : ℕ) : ℝ))) := by
      intro i hi
      obtain ⟨-, hLi, hRi⟩ := hpZ i hi
      -- the cell of `p` has length `1/m` and contains `p`
      have hcell : ∀ ρ > 0, ∀ᶠ r : ℕ in atTop, p - ρ < (⌊p * ((m₀ * r : ℕ) : ℝ)⌋₊ : ℝ) /
          ((m₀ * r : ℕ) : ℝ) ∧ (((⌊p * ((m₀ * r : ℕ) : ℝ)⌋₊ : ℝ) + 1) / ((m₀ * r : ℕ) : ℝ)) <
            p + ρ := by
        intro ρ hρ
        obtain ⟨R, hR⟩ := exists_nat_gt (1 / (ρ * m₀))
        filter_upwards [eventually_gt_atTop R] with r hr
        have hr' : (R : ℝ) < r := by exact_mod_cast hr
        have hm' : (0 : ℝ) < ((m₀ * r : ℕ) : ℝ) := by
          have : 0 < m₀ * r := Nat.mul_pos hm₀ (by omega)
          exact_mod_cast this
        have hinv : 1 / ((m₀ * r : ℕ) : ℝ) < ρ := by
          rw [div_lt_iff₀ hm']
          push_cast
          rw [div_lt_iff₀ (by positivity)] at hR
          nlinarith
        have f1 := Nat.floor_le (by positivity : 0 ≤ p * ((m₀ * r : ℕ) : ℝ))
        have f2 := Nat.lt_floor_add_one (p * ((m₀ * r : ℕ) : ℝ))
        constructor
        · rw [lt_div_iff₀ hm']
          have : 1 < ρ * ((m₀ * r : ℕ) : ℝ) := by rw [div_lt_iff₀ hm'] at hinv; linarith
          nlinarith
        · rw [div_lt_iff₀ hm']
          have : 1 < ρ * ((m₀ * r : ℕ) : ℝ) := by rw [div_lt_iff₀ hm'] at hinv; linarith
          nlinarith
      rcases lt_or_gt_of_ne (hpZ i hi).1 with hlt | hgt
      · obtain ⟨lo, hi', hlo, hhi, hL'⟩ := hLi ⟨hpos, hlt⟩
        filter_upwards [hcell (min (p - lo) (hi' - p)) (lt_min (by linarith) (by linarith))]
          with r hr
        refine ⟨fun _ => hLmono _ _ _ _ _ hL' ?_ ?_, fun h => absurd h (not_lt.mpr hlt.le)⟩
        · linarith [hr.1, min_le_left (p - lo) (hi' - p)]
        · linarith [hr.2, min_le_right (p - lo) (hi' - p)]
      · obtain ⟨lo, hi', hlo, hhi, hR'⟩ := hRi ⟨hgt, hp01.2⟩
        filter_upwards [hcell (min (p - lo) (hi' - p)) (lt_min (by linarith) (by linarith))]
          with r hr
        refine ⟨fun h => absurd h (not_lt.mpr hgt.le), fun _ => hRmono _ _ _ _ _ hR' ?_ ?_⟩
        · linarith [hr.1, min_le_left (p - lo) (hi' - p)]
        · linarith [hr.2, min_le_right (p - lo) (hi' - p)]
    filter_upwards [(Filter.eventually_all_finset _).mpr hcells, eventually_gt_atTop 0]
      with r hr hr0 hpbad
    unfold badSet at hpbad
    simp only [mem_iUnion, Finset.mem_filter, Finset.mem_range] at hpbad
    obtain ⟨a, ⟨-, hbad⟩, hpa⟩ := hpbad
    have hm : 0 < m₀ * r := Nat.mul_pos hm₀ hr0
    have hm' : (0 : ℝ) < ((m₀ * r : ℕ) : ℝ) := by exact_mod_cast hm
    have ha : a = ⌊p * ((m₀ * r : ℕ) : ℝ)⌋₊ := (mem_Ico_cell_iff hm' hpos.le).mp hpa
    have hdiv : a / r = ⌊p * m₀⌋₊ := by
      rw [ha, ← Nat.floor_div_natCast]
      congr 1
      push_cast
      field_simp
    apply hbad
    intro i hi
    obtain ⟨h1, h2⟩ := hr i hi
    rw [← ha] at h1 h2
    constructor
    · intro hai
      rw [hdiv, Nat.floor_lt (by positivity)] at hai
      exact h1 (by rwa [lt_div_iff₀ hm₀'])
    · intro hai
      rw [hdiv, Nat.le_floor_iff (by positivity)] at hai
      have hne := (hpZ i hi).1
      refine h2 (lt_of_le_of_ne ?_ (Ne.symm hne))
      rwa [div_le_iff₀ hm₀']
  rw [measure_empty] at hlim
  have hev := (ENNReal.tendsto_nhds_zero.mp hlim) (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  obtain ⟨r, hr, hr0⟩ := (hev.and (eventually_gt_atTop 0)).exists
  have hm : 0 < m₀ * r := Nat.mul_pos hm₀ hr0
  have hm' : (0 : ℝ) < ((m₀ * r : ℕ) : ℝ) := by exact_mod_cast hm
  refine ⟨r, hr0, ?_⟩
  rw [volume_badSet m₀ r hm, ENNReal.ofReal_le_ofReal_iff hδ.le, div_le_iff₀ hm'] at hr
  exact hr

/-! ### Diagonal subsequences and limits of windows -/

/-- A subsequence along which countably many `[0, 1]`-valued sequences all converge. -/
theorem exists_diag {ι : Type*} [Countable ι] (F : ℕ → ι → ℝ) (hF : ∀ n w, F n w ∈ Icc (0 : ℝ) 1) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ L : ι → ℝ,
      ∀ w, Tendsto (fun n => F (ψ n) w) atTop (𝓝 (L w)) := by
  obtain ⟨L, -, ψ, hψ, hlim⟩ := (isCompact_univ_pi (fun _ : ι =>
    isCompact_Icc (a := (0 : ℝ)) (b := 1))).tendsto_subseq (x := F)
    (fun n => by simp only [Set.mem_pi, mem_univ, forall_const]; exact hF n)
  exact ⟨ψ, hψ, L, fun w => (tendsto_pi_nhds.mp hlim) w⟩

theorem tendsto_one_div_of_tendsto {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => 1 / (N n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)

/-- Limits of index windows. If, for large `n`, the indices `[j₀ n, j₁ n]` lie in
`[⌈a Nₙ⌉, ⌈b Nₙ⌉]` and fill a fraction `c` of it, then along a subsequence they contain the
indices `⌈u Nₙ⌉, ⌈v Nₙ⌉` of rational normalized ranks `a ≤ u < v ≤ b` with
`v - u ≥ c (b - a)/2`. -/
theorem exists_window_limit {N j₀ j₁ : ℕ → ℕ} (hN : Tendsto N atTop atTop) {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hc : 0 < c)
    (hw : ∀ᶠ n in atTop, ⌈a * N n⌉₊ ≤ j₀ n ∧ j₀ n ≤ j₁ n ∧ j₁ n ≤ ⌈b * N n⌉₊ ∧
      c * ((⌈b * N n⌉₊ : ℝ) + 1 - ⌈a * N n⌉₊) ≤ (j₁ n : ℝ) + 1 - j₀ n) :
    ∃ u v : ℚ, a ≤ u ∧ u < v ∧ (v : ℝ) ≤ b ∧ c / 2 * (b - a) ≤ v - u ∧
      ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∀ᶠ n in atTop,
        j₀ (θ n) ≤ ⌈(u : ℝ) * N (θ n)⌉₊ ∧ ⌈(v : ℝ) * N (θ n)⌉₊ ≤ j₁ (θ n) := by
  have hw1 : ∀ᶠ n in atTop, (⌈a * N n⌉₊ ≤ j₀ n ∧ j₀ n ≤ j₁ n ∧ j₁ n ≤ ⌈b * N n⌉₊ ∧
      c * ((⌈b * N n⌉₊ : ℝ) + 1 - ⌈a * N n⌉₊) ≤ (j₁ n : ℝ) + 1 - j₀ n) ∧ 1 ≤ N n :=
    hw.and (hN.eventually_ge_atTop 1)
  obtain ⟨z, -, θ, hθ, hlim⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b + 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := b + 1)) |>.tendsto_subseq'
    (x := fun n => ((j₀ n : ℝ) / N n, (j₁ n : ℝ) / N n)) (by
      refine Eventually.frequently ?_
      filter_upwards [hw1] with n ⟨⟨_, h01, h1b, _⟩, hN1⟩
      have hNr : (1 : ℝ) ≤ N n := by exact_mod_cast hN1
      have hj : (j₁ n : ℝ) ≤ ⌈b * N n⌉₊ := by exact_mod_cast h1b
      have hj' : (j₀ n : ℝ) ≤ j₁ n := by exact_mod_cast h01
      have hb0 : 0 ≤ b := by linarith
      have hceil := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ b * N n)
      have h1 : (j₁ n : ℝ) / N n ≤ b + 1 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have h0 : (j₀ n : ℝ) / N n ≤ b + 1 :=
        (div_le_div_of_nonneg_right hj' (by linarith)).trans h1
      exact ⟨⟨by positivity, h0⟩, ⟨by positivity, h1⟩⟩)
  obtain ⟨r₁, r₂⟩ := z
  have hz1 : Tendsto (fun n => (j₀ (θ n) : ℝ) / N (θ n)) atTop (𝓝 r₁) :=
    ((continuous_fst.tendsto _).comp hlim)
  have hz2 : Tendsto (fun n => (j₁ (θ n) : ℝ) / N (θ n)) atTop (𝓝 r₂) :=
    ((continuous_snd.tendsto _).comp hlim)
  have hNθ : Tendsto (fun n => N (θ n)) atTop atTop := hN.comp hθ.tendsto_atTop
  have hinv := tendsto_one_div_of_tendsto hNθ
  have hwθ := hθ.tendsto_atTop.eventually hw1
  -- `a ≤ r₁`
  have hr₁ : a ≤ r₁ := by
    refine ge_of_tendsto hz1 ?_
    filter_upwards [hwθ] with n ⟨⟨h0, _⟩, hN1⟩
    have hNr : (0 : ℝ) < N (θ n) := by exact_mod_cast hN1
    rw [le_div_iff₀ hNr]
    exact (Nat.le_ceil _).trans (by exact_mod_cast h0)
  -- `r₂ ≤ b`
  have hr₂ : r₂ ≤ b := by
    have ht : Tendsto (fun n => (j₁ (θ n) : ℝ) / N (θ n) - 1 / N (θ n)) atTop (𝓝 (r₂ - 0)) :=
      hz2.sub hinv
    rw [sub_zero] at ht
    refine le_of_tendsto ht ?_
    filter_upwards [hwθ] with n ⟨⟨_, _, h1b, _⟩, hN1⟩
    have hNr : (0 : ℝ) < N (θ n) := by exact_mod_cast hN1
    have hj : (j₁ (θ n) : ℝ) ≤ ⌈b * N (θ n)⌉₊ := by exact_mod_cast h1b
    have hb0 : 0 ≤ b := by linarith
    have hceil := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ b * N (θ n))
    rw [← sub_div, div_le_iff₀ hNr]
    linarith
  -- `r₂ - r₁ ≥ c (b - a)`
  have hlen : c * (b - a) ≤ r₂ - r₁ := by
    have ht : Tendsto (fun n => (j₁ (θ n) : ℝ) / N (θ n) - (j₀ (θ n) : ℝ) / N (θ n) +
        1 / N (θ n)) atTop (𝓝 (r₂ - r₁ + 0)) := (hz2.sub hz1).add hinv
    rw [add_zero] at ht
    refine ge_of_tendsto ht ?_
    filter_upwards [hwθ] with n ⟨⟨_, _, _, hc'⟩, hN1⟩
    have hNr : (0 : ℝ) < N (θ n) := by exact_mod_cast hN1
    have e1 := Nat.le_ceil (b * N (θ n))
    have e2 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ a * N (θ n))
    rw [← sub_div, ← add_div, le_div_iff₀ hNr]
    nlinarith
  have hpos : 0 < r₂ - r₁ := lt_of_lt_of_le (mul_pos hc (by linarith)) hlen
  obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn (show r₁ < r₁ + (r₂ - r₁) / 4 by linarith)
  obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn (show r₂ - (r₂ - r₁) / 4 < r₂ by linarith)
  refine ⟨u, v, by linarith, by exact_mod_cast (show (u : ℝ) < v by linarith), by linarith,
    by linarith, θ, hθ, ?_⟩
  have ht2 : Tendsto (fun n => (j₁ (θ n) : ℝ) / N (θ n) - 1 / N (θ n)) atTop (𝓝 (r₂ - 0)) :=
    hz2.sub hinv
  rw [sub_zero] at ht2
  filter_upwards [hwθ, hz1.eventually (gt_mem_nhds hu1), ht2.eventually (lt_mem_nhds hv2)]
    with n ⟨_, hN1⟩ h1 h2
  have hNr : (0 : ℝ) < N (θ n) := by exact_mod_cast hN1
  constructor
  · rw [div_lt_iff₀ hNr] at h1
    have : (j₀ (θ n) : ℝ) ≤ ⌈(u : ℝ) * N (θ n)⌉₊ := h1.le.trans (Nat.le_ceil _)
    exact_mod_cast this
  · rw [← sub_div, lt_div_iff₀ hNr] at h2
    have hceil := Nat.ceil_lt_add_one
      (mul_nonneg (by linarith : (0 : ℝ) ≤ v) hNr.le : (0 : ℝ) ≤ (v : ℝ) * N (θ n))
    have : (⌈(v : ℝ) * N (θ n)⌉₊ : ℝ) ≤ j₁ (θ n) := by linarith
    exact_mod_cast this

end AtomlessBlock

end BLBC
