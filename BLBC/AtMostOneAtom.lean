/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.AtomlessBlock

@[expose] public section

/-!
# Corollary 10 (at most one atom)

Paper reference: §5.2, Corollary 10 (`cor:at-most-one-atom`).

Proof (as in the paper). Suppose the limit `ν` has atoms at `a < b`.
1. Perturb each coordinate `xₙ` by at most `1/(n+1)` on `Pₙ` to make it injective there
   (`exists_injOn_close`). Neighbourhoods of `a` and of `b` still hold a positive fraction of the
   points (`eventually_le_countIn_ball`); this is all that is used of `ν`.
2. Cut out islands `W_m` by the intervals `|x - a| < 1/(m+1)`, each of size `Ω(|P|)`, along a
   subsequence. Lemma 9 gives blocks `Bₙ = {αₙ ≤ x ≤ βₙ} ∩ W` of size `Ω(|P|)` on which
   `z = (x - αₙ)/dₙ`, `dₙ = βₙ - αₙ`, has an atomless limit; `αₙ → a` and `dₙ → 0`
   (`false_of_mass_near`).
3. On the island `Vₙ = {x ≥ αₙ}` apply `Ψ_{dₙ}` to `(x - αₙ, y)` (`false_of_blocks`). The new
   first coordinate `X = (x - αₙ)/(x - αₙ + dₙ)` lies in `[0, 1]`; on `Bₙ` it is
   `z/(1 + z) = squash z`, a fixed continuous injection; near `b` it tends to `1` uniformly.
   Along a subsequence the `X`-distributions converge to `μ`, which has an atom at `1` and
   dominates a positive multiple of the atomless limit `squash_# ν_B`. This contradicts Lemma 7
   (`marginal_dichotomy`).

The paper assumes that the coordinates are bounded; the proof does not use this, and the
corollary is stated without that hypothesis.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BLBC

open scoped Classical

namespace AtMostOneAtom


/-! ### Helpers -/

/-- `t ↦ t/(1 + |t|)`: equal to `z/(1+z)` for `z ≥ 0`, continuous and injective on `ℝ`. -/
noncomputable def squash (t : ℝ) : ℝ := t / (1 + |t|)

theorem continuous_squash : Continuous squash :=
  continuous_id.div (continuous_const.add continuous_abs)
    (fun t => (by positivity : (0 : ℝ) < 1 + |t|).ne')

theorem squash_injective : Function.Injective squash := by
  intro t s h
  simp only [squash] at h
  have ht : 0 < 1 + |t| := by positivity
  have hs : 0 < 1 + |s| := by positivity
  rw [div_eq_div_iff ht.ne' hs.ne'] at h
  rcases abs_cases t with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases abs_cases s with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h1, h3] at h <;> nlinarith

theorem atomless_map_squash {ν : ProbabilityMeasure ℝ} (h : Atomless (ν : Measure ℝ)) :
    Atomless ((ν.map squash : ProbabilityMeasure ℝ) : Measure ℝ) := by
  intro t
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply continuous_squash.measurable (measurableSet_singleton t)]
  rcases (squash ⁻¹' {t}).eq_empty_or_nonempty with h0 | ⟨s, hs⟩
  · rw [h0, measure_empty]
  · refine measure_mono_null (fun s' hs' => ?_) (h s)
    exact squash_injective ((show squash s' = t from hs').trans (show squash s = t from hs).symm)

/-- If `|uₙ - a| < 1/(ψ n + 1)` with `ψ` strictly increasing, then `uₙ → a`. -/
theorem tendsto_of_abs_lt {u : ℕ → ℝ} {a : ℝ} {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (h : ∀ n, |u n - a| < 1 / ((ψ n : ℝ) + 1)) : Tendsto u atTop (𝓝 a) := by
  refine Metric.tendsto_atTop.2 (fun ε hε => ?_)
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hKn : (K : ℝ) ≤ ψ n := by exact_mod_cast hn.trans (hψ.id_le n)
  calc |u n - a| < 1 / ((ψ n : ℝ) + 1) := h n
    _ ≤ 1 / ((K : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    _ < ε := hK

/-! ### Step 1: breaking ties -/

/-- A perturbation of an affine coordinate by at most `δ` on `P` which is injective on `P`. -/
theorem exists_injOn_close (P : Finset Pt) (x : Pt →ᵃ[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : Pt →ᵃ[ℝ] ℝ, InjOn f P ∧ ∀ p ∈ P, |f p - x p| ≤ δ := by
  obtain ⟨t, ht⟩ := exists_injOn_lin P
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ∑ p ∈ P, |lin t p| + 1 := ⟨_, rfl⟩
  have hCpos : 0 < C := by rw [hC]; positivity
  have hCge : ∀ p ∈ P, |lin t p| ≤ C := fun p hp => by
    have := Finset.single_le_sum (f := fun p => |lin t p|) (fun q _ => abs_nonneg _) hp
    linarith
  obtain ⟨η, ⟨hη0, hηδ⟩, hηbad⟩ := Set.Infinite.exists_notMem_finset
    (Set.Ioo_infinite (show (0 : ℝ) < δ / C by positivity))
      ((P ×ˢ P).image (fun pq => (x pq.2 - x pq.1) / (lin t pq.1 - lin t pq.2)))
  have hf : ∀ p, (x + η • (lin t).toAffineMap) p = x p + η * lin t p := fun p => by
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      LinearMap.coe_toAffineMap, smul_eq_mul]
  refine ⟨x + η • (lin t).toAffineMap, fun p hp q hq hpq => ?_, fun p hp => ?_⟩
  · rw [hf, hf] at hpq
    by_contra hne
    have hl : lin t p - lin t q ≠ 0 := sub_ne_zero.mpr (fun h => hne (ht hp hq h))
    apply hηbad
    refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    simp only
    rw [div_eq_iff hl]
    linear_combination (-1 : ℝ) * hpq
  · rw [hf, add_sub_cancel_left, abs_mul, abs_of_pos hη0]
    rw [lt_div_iff₀ hCpos] at hηδ
    nlinarith [hCge p hp]

/-- Neighbourhoods of an atom of the limit hold a positive fraction of the perturbed values. -/
theorem eventually_le_countIn_ball {P : ℕ → Finset Pt} {hP : ∀ n, (P n).Nonempty}
    {x f : ℕ → Pt → ℝ} {ν : ProbabilityMeasure ℝ}
    (hlim : Tendsto (fun n => empiricalPM (x n) (P n) (hP n)) atTop (𝓝 ν))
    (hclose : ∀ n, ∀ p ∈ P n, |f n p - x n p| ≤ 1 / ((n : ℝ) + 1)) {z : ℝ}
    (hz : 0 < (ν : Measure ℝ) {z}) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ((ν : Measure ℝ) {z}).toReal / 2 * (P n).card ≤
      countIn (f n) (P n) (Metric.ball z r) := by
  have hz' : 0 < ((ν : Measure ℝ) {z}).toReal := ENNReal.toReal_pos hz.ne' (measure_ne_top _ _)
  have hlt : ((ν : Measure ℝ) {z}).toReal / 2 <
      ((ν : Measure ℝ) (Metric.ball z (r / 2))).toReal := by
    have : ((ν : Measure ℝ) {z}).toReal ≤ ((ν : Measure ℝ) (Metric.ball z (r / 2))).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (singleton_subset_iff.mpr (Metric.mem_ball_self (by linarith))))
    linarith
  filter_upwards [eventually_lt_countIn_of_isOpen hlim Metric.isOpen_ball hlt,
    eventually_div_succ_le (e := 1) (show 0 < r / 2 by linarith)] with n hn hn'
  refine hn.le.trans ?_
  exact_mod_cast countIn_le_countIn_of_imp (fun p hp hpz => ⟨hp, by
    simp only [Metric.mem_ball, Real.dist_eq] at hpz ⊢
    have := hclose n p hp
    calc |f n p - z| ≤ |f n p - x n p| + |x n p - z| := abs_sub_le _ _ _
      _ < r := by linarith⟩)

/-! ### Step 3: the blocks after `Ψ_d` -/

set_option maxHeartbeats 1000000 in
/-- **The core of Corollary 10.** Blocks `Bₙ ⊆ Pₙ` of size `Ω(|Pₙ|)` with an atomless limit of
`(x - αₙ)/(βₙ - αₙ)`, where `αₙ → a`, `βₙ - αₙ → 0`, and a positive fraction of `Pₙ` near
`b > a`, are impossible. -/
theorem false_of_blocks {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) (S : FSeq k M) {N : ℕ → ℕ}
    (hN : StrictMono N) (F : ℕ → Pt →ᵃ[ℝ] ℝ) (B : ℕ → Finset Pt) (hBP : ∀ n, B n ⊆ S.P (N n))
    (hB : ∀ n, (B n).Nonempty) (α β : ℕ → ℝ) (hαβ : ∀ n, α n < β n)
    (hBαβ : ∀ n, ∀ p ∈ B n, α n ≤ F n p ∧ F n p ≤ β n)
    (hαm : ∀ n, ∃ p ∈ S.P (N n), F n p = α n) (hβm : ∀ n, ∃ p ∈ S.P (N n), F n p = β n)
    {c : ℝ} (hc : 0 < c) (hcard : ∀ n, c * (S.P (N n)).card ≤ (B n).card)
    {νB : ProbabilityMeasure ℝ}
    (hlimB : Tendsto (fun n => empiricalPM (fun p => (F n p - α n) / (β n - α n)) (B n) (hB n))
      atTop (𝓝 νB)) (hνB : Atomless (νB : Measure ℝ))
    {a b cb : ℝ} (hab : a < b) (hcb : 0 < cb)
    (hα : Tendsto α atTop (𝓝 a)) (hd : Tendsto (fun n => β n - α n) atTop (𝓝 0))
    (hb : ∀ n, cb * (S.P (N n)).card ≤
      countIn (F n) (S.P (N n)) (Metric.ball b ((b - a) / 4))) :
    False := by
  have hdpos : ∀ n, 0 < β n - α n := fun n => sub_pos.mpr (hαβ n)
  -- affine charts with first coordinate `F n - α n`
  have hT : ∀ n, ∃ T : Pt ≃ᵃ[ℝ] Pt, ∀ z, (T z).1 = F n z - α n := by
    intro n
    obtain ⟨p, -, hp⟩ := hαm n
    obtain ⟨q, -, hq⟩ := hβm n
    obtain ⟨T, hT⟩ := exists_affineEquiv_fst (F n) (p := p) (q := q)
      (by rw [hp, hq]; exact (hαβ n).ne)
    refine ⟨T.trans (AffineEquiv.constVAdd ℝ Pt ((-α n, 0) : Pt)), fun z => ?_⟩
    simp only [AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply, vadd_eq_add, Prod.fst_add,
      hT]
    ring
  choose T hT using hT
  have hPsi : ∀ n, ∃ h : Pt → Pt, BtwEquivOn (Psi (β n - α n)) h (halfGt (β n - α n)) halfLtOne :=
    fun n => btwEquivOn_Psi (hdpos n)
  choose hinv e using hPsi
  -- the islands `V n = {x ≥ α n}`
  obtain ⟨V, hVdef⟩ : ∃ V : ℕ → Finset Pt,
      V = fun n => (S.P (N n)).filter (fun p => α n ≤ F n p) := ⟨_, rfl⟩
  have hVmem : ∀ n p, p ∈ V n ↔ p ∈ S.P (N n) ∧ α n ≤ F n p := fun n p => by
    rw [hVdef]; simp only [Finset.mem_filter]
  have hVP : ∀ n, V n ⊆ S.P (N n) := fun n p hp => ((hVmem n p).1 hp).1
  have hBV : ∀ n, B n ⊆ V n := fun n p hp => (hVmem n p).2 ⟨hBP n hp, (hBαβ n p hp).1⟩
  have hVisl : ∀ n, IsIsland (S.P (N n)) (V n) := fun n => by
    rw [hVdef]
    exact (isIsland_self _).inter_convex ((convex_Ici (α n)).affine_preimage (F n))
  have hTV : ∀ n, ∀ p ∈ V n, T n p ∈ halfGt (β n - α n) := fun n p hp => by
    have h1 := ((hVmem n p).1 hp).2
    have h2 := hdpos n
    show -(β n - α n) < (T n p).1
    rw [hT]
    linarith
  have hGinj : ∀ n, InjOn (fun p => Psi (β n - α n) (T n p)) (V n) := fun n p hp q hq h =>
    (T n).injective ((e n).injOn (hTV n p hp) (hTV n q hq) h)
  -- the images `Q n`
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℕ → Finset Pt,
      Q = fun n => (V n).image (fun p => Psi (β n - α n) (T n p)) := ⟨_, rfl⟩
  have hQF : ∀ n, InF k M (Q n) := fun n => by
    have h1 : InF k M ((V n).image (T n)) :=
      inF_map_affineEquiv (T n) ((S.inF (N n)).island (hVisl n))
    have h2 := (e n).inF_image (P := (V n).image (T n)) (fun z hz => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
      exact hTV n p hp) h1
    rw [Finset.image_image] at h2
    rw [hQdef]
    exact h2
  have hQcard : ∀ n, (Q n).card = (V n).card := fun n => by
    rw [hQdef]; exact Finset.card_image_of_injOn (hGinj n)
  have hBcardQ : ∀ n, (B n).card ≤ (Q n).card := fun n => by
    rw [hQcard]; exact Finset.card_le_card (hBV n)
  have hQcardP : ∀ n, (Q n).card ≤ (S.P (N n)).card := fun n => by
    rw [hQcard]; exact Finset.card_le_card (hVP n)
  let SQ : FSeq k M := FSeq.ofDominating S hN Q hQF hc
    (fun n => (hcard n).trans (by exact_mod_cast hBcardQ n))
  have hQne : ∀ n, (Q n).Nonempty := SQ.nonempty
  -- the new first coordinate
  have hX : ∀ n, ∀ p, (Psi (β n - α n) (T n p)).1 =
      (F n p - α n) / (F n p - α n + (β n - α n)) := fun n p => by
    simp only [Psi, hT]
  have hXmem : ∀ n, ∀ q ∈ Q n, q.1 ∈ Icc (0 : ℝ) 1 := fun n q hq => by
    rw [hQdef] at hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    rw [hX n p]
    have h0 := ((hVmem n p).1 hp).2
    have hd0 := hdpos n
    constructor
    · exact div_nonneg (by linarith) (by linarith)
    · rw [div_le_one (by linarith)]; linarith
  -- a subsequence along which the `X`-distributions converge
  obtain ⟨χ, μ, hχ, hlimQ⟩ := exists_subseq_tendsto_empiricalPM (fun _ => Prod.fst) Q hQne
    isCompact_Icc hXmem
  -- the blocks after the map
  obtain ⟨Bi, hBidef⟩ : ∃ Bi : ℕ → Finset Pt,
      Bi = fun n => (B n).image (fun p => Psi (β n - α n) (T n p)) := ⟨_, rfl⟩
  have hBiQ : ∀ n, Bi n ⊆ Q n := fun n => by
    rw [hBidef, hQdef]; exact Finset.image_subset_image (hBV n)
  have hBine : ∀ n, (Bi n).Nonempty := fun n => by rw [hBidef]; exact (hB n).image _
  have hBicard : ∀ n, (Bi n).card = (B n).card := fun n => by
    rw [hBidef]; exact Finset.card_image_of_injOn ((hGinj n).mono (hBV n))
  have hratio_mem : ∀ n, ((Bi (χ n)).card : ℝ) / (Q (χ n)).card ∈ Icc (0 : ℝ) 1 := fun n => by
    have hQpos : (0 : ℝ) < (Q (χ n)).card := by exact_mod_cast (hQne _).card_pos
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hQpos]
    exact_mod_cast Finset.card_le_card (hBiQ _)
  obtain ⟨β', -, χ2, hχ2, hratio⟩ := isCompact_Icc.tendsto_subseq hratio_mem
  have hβ'pos : c ≤ β' := by
    refine ge_of_tendsto hratio (Eventually.of_forall (fun n => ?_))
    have hQpos : (0 : ℝ) < (Q (χ (χ2 n))).card := by exact_mod_cast (hQne _).card_pos
    simp only [Function.comp_apply]
    rw [le_div_iff₀ hQpos, hBicard]
    calc c * ((Q (χ (χ2 n))).card : ℝ) ≤ c * (S.P (N (χ (χ2 n)))).card :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hQcardP _) hc.le
      _ ≤ _ := hcard _
  -- `X = squash z` on the blocks
  have hBieq : ∀ m, empiricalPM Prod.fst (Bi m) (hBine m) =
      empiricalPM (squash ∘ fun p => (F m p - α m) / (β m - α m)) (B m) (hB m) := by
    intro m
    have key : ∀ (X : Finset Pt) (hXne : X.Nonempty),
        X = (B m).image (fun p => Psi (β m - α m) (T m p)) →
        empiricalPM Prod.fst X hXne =
          empiricalPM (squash ∘ fun p => (F m p - α m) / (β m - α m)) (B m) (hB m) := by
      rintro X hXne rfl
      refine (empiricalPM_image _ ((hGinj m).mono (hBV m)) (hB m) hXne).trans
        (empiricalPM_congr (fun p hp => ?_) (hB m))
      simp only [Function.comp_apply, squash]
      rw [hX m p]
      have h0 : 0 ≤ F m p - α m := by linarith [(hBαβ m p hp).1]
      have hdm := hdpos m
      have hz0 : 0 ≤ (F m p - α m) / (β m - α m) := div_nonneg h0 hdm.le
      rw [abs_of_nonneg hz0]
      field_simp
      ring
    exact key _ _ (by rw [hBidef])
  have h0 : Tendsto (fun n => empiricalPM
      (fun p => (F (χ (χ2 n)) p - α (χ (χ2 n))) / (β (χ (χ2 n)) - α (χ (χ2 n))))
      (B (χ (χ2 n))) (hB (χ (χ2 n)))) atTop (𝓝 νB) :=
    hlimB.comp (hχ.comp hχ2).tendsto_atTop
  have hWlim : Tendsto (fun n => empiricalPM Prod.fst (Bi (χ (χ2 n))) (hBine _)) atTop
      (𝓝 (νB.map squash)) :=
    (tendsto_empiricalPM_comp h0 continuous_squash).congr (fun n => (hBieq _).symm)
  have hPlim : Tendsto (fun n => empiricalPM Prod.fst (Q (χ (χ2 n))) (hQne _)) atTop (𝓝 μ) :=
    hlimQ.comp hχ2.tendsto_atTop
  have hdom : ∀ E : Set ℝ, MeasurableSet E →
      β' * (((νB.map squash : ProbabilityMeasure ℝ) : Measure ℝ) E).toReal ≤
        ((μ : Measure ℝ) E).toReal := fun E hE =>
    toReal_le_of_subset (f := fun _ => Prod.fst) (W := fun n => Bi (χ (χ2 n)))
      (P := fun n => Q (χ (χ2 n))) (fun n => hBiQ _) hWlim hPlim hratio hE
  -- `μ` is not purely atomic
  have hnotPA : ¬ PurelyAtomic (μ : Measure ℝ) := by
    intro hpa
    set ρ : ProbabilityMeasure ℝ := νB.map squash with hρ
    have hρat : Atomless (ρ : Measure ℝ) := atomless_map_squash hνB
    set C := {z : ℝ | (μ : Measure ℝ) {z} = 0} with hC
    have hCm : MeasurableSet C := measurableSet_setOf_measure_singleton_eq_zero _
    have hμC : (μ : Measure ℝ) C = 0 := by
      unfold PurelyAtomic nonatomicPart at hpa
      rw [← Measure.restrict_eq_zero]
      exact hpa
    have h1 := hdom C hCm
    rw [hμC, ENNReal.toReal_zero] at h1
    have hρC : (ρ : Measure ℝ) C = 0 := by
      have h2 : ((ρ : Measure ℝ) C).toReal = 0 :=
        le_antisymm (by nlinarith [ENNReal.toReal_nonneg (a := (ρ : Measure ℝ) C)])
          ENNReal.toReal_nonneg
      exact ((ENNReal.toReal_eq_zero_iff _).mp h2).resolve_right (measure_ne_top _ _)
    have hCc : Cᶜ.Countable := by
      have : Cᶜ = {z | 0 < (μ : Measure ℝ) {z}} := by
        ext z; simp [hC, pos_iff_ne_zero]
      rw [this]
      exact Measure.countable_meas_pos_of_disjoint_iUnion (fun z => measurableSet_singleton z)
        (fun x y hxy => Set.disjoint_singleton.mpr hxy)
    have : NullSingletonClass (ρ : Measure ℝ) := ⟨hρat⟩
    have hρCc : (ρ : Measure ℝ) Cᶜ = 0 := hCc.measure_zero _
    have h3 : (ρ : Measure ℝ) univ ≤ (ρ : Measure ℝ) C + (ρ : Measure ℝ) Cᶜ := by
      rw [← union_compl_self C]; exact measure_union_le _ _
    rw [hρC, hρCc, measure_univ] at h3
    simp at h3
  -- `μ` has an atom at `1`
  have hev1 : ∀ δ > 0, ∀ᶠ n in atTop,
      cb * (Q n).card ≤ countIn Prod.fst (Q n) (Metric.closedBall 1 δ) := by
    intro δ hδ
    have hα' : ∀ᶠ n in atTop, |α n - a| < (b - a) / 4 := by
      have := (Metric.tendsto_nhds.mp hα) ((b - a) / 4) (by linarith)
      simpa [Real.dist_eq] using this
    have hd' : ∀ᶠ n in atTop, β n - α n ≤ δ * ((b - a) / 2) :=
      hd.eventually (eventually_le_nhds (by nlinarith))
    filter_upwards [hα', hd'] with n hn1 hn2
    rw [hQdef]
    simp only
    rw [Finset.card_image_of_injOn (hGinj n), countIn_image _ (hGinj n)]
    calc cb * ((V n).card : ℝ) ≤ cb * (S.P (N n)).card :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card (hVP n)) hcb.le
      _ ≤ countIn (F n) (S.P (N n)) (Metric.ball b ((b - a) / 4)) := hb n
      _ ≤ _ := by
        refine Nat.cast_le.mpr (countIn_le_countIn_of_imp (fun p hp hpb => ?_))
        simp only [Metric.mem_ball, Real.dist_eq] at hpb
        rw [abs_lt] at hpb hn1
        have hu : (b - a) / 2 < F n p - α n := by linarith
        refine ⟨(hVmem n p).2 ⟨hp, by linarith⟩, ?_⟩
        simp only [Function.comp_apply, Metric.mem_closedBall, Real.dist_eq]
        rw [hX n p]
        have hd0 := hdpos n
        have hud : 0 < F n p - α n + (β n - α n) := by linarith
        have : (F n p - α n) / (F n p - α n + (β n - α n)) - 1 =
            -((β n - α n) / (F n p - α n + (β n - α n))) := by
          field_simp; ring
        rw [this, abs_neg, abs_of_nonneg (div_nonneg hd0.le hud.le), div_le_iff₀ hud]
        nlinarith
  have hμ1 : 0 < (μ : Measure ℝ) {1} :=
    measure_singleton_pos (f := fun _ => Prod.fst) (P := fun n => Q (χ n)) hlimQ hcb
      (fun δ hδ => hχ.tendsto_atTop.eventually (hev1 δ hδ))
  -- contradiction with Lemma 7
  have hlimQ' : Tendsto (fun n => empiricalPM ((fun _ : ℕ => (AffineMap.fst : Pt →ᵃ[ℝ] ℝ)) n)
      ((SQ.comp χ hχ).P n) ((SQ.comp χ hχ).nonempty n)) atTop (𝓝 μ) := hlimQ
  rcases marginal_dichotomy hk hM (SQ.comp χ hχ) (fun _ => AffineMap.fst) 1
      (fun n q hq => by
        have := hXmem (χ n) q hq
        exact ⟨by simp; linarith [this.1], by simpa using this.2⟩) hlimQ' with hpa | hal
  · exact hnotPA hpa
  · exact hμ1.ne' (hal 1)

/-! ### Step 2: islands near `a` and Lemma 9 -/

/-- Corollary 10 for injective coordinates, given only that neighborhoods of `a < b` hold
positive fractions of the points. -/
theorem false_of_mass_near {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) (S : FSeq k M)
    (f : ℕ → Pt →ᵃ[ℝ] ℝ) (hinj : ∀ n, InjOn (f n) (S.P n)) {a b ca cb : ℝ} (hab : a < b)
    (hca : 0 < ca) (hcb : 0 < cb)
    (ha : ∀ r > 0, ∀ᶠ n in atTop, ca * (S.P n).card ≤ countIn (f n) (S.P n) (Metric.ball a r))
    (hb : ∀ᶠ n in atTop,
      cb * (S.P n).card ≤ countIn (f n) (S.P n) (Metric.ball b ((b - a) / 4))) : False := by
  have hev : ∀ m : ℕ, ∀ᶠ n in atTop,
      ca * (S.P n).card ≤ countIn (f n) (S.P n) (Metric.ball a (1 / ((m : ℝ) + 1))) ∧
      cb * (S.P n).card ≤ countIn (f n) (S.P n) (Metric.ball b ((b - a) / 4)) :=
    fun m => (ha _ (by positivity)).and hb
  obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_forall_of_eventually hev
  obtain ⟨W, hWdef⟩ : ∃ W : ℕ → Finset Pt, W = fun m =>
      (S.P (φ m)).filter (fun p => f (φ m) p ∈ Metric.ball a (1 / ((m : ℝ) + 1))) := ⟨_, rfl⟩
  have hWmem : ∀ m p, p ∈ W m ↔ p ∈ S.P (φ m) ∧ |f (φ m) p - a| < 1 / ((m : ℝ) + 1) := by
    intro m p; rw [hWdef]; simp only [Finset.mem_filter, Metric.mem_ball, Real.dist_eq]
  have hWP : ∀ m, W m ⊆ S.P (φ m) := fun m p hp => ((hWmem m p).1 hp).1
  have hWcard : ∀ m, ca * (S.P (φ m)).card ≤ (W m).card := fun m => by
    have := (hφP m).1
    rw [countIn_eq_card_filter] at this
    rw [hWdef]; exact this
  have hWisl : ∀ m, IsIsland (S.P (φ m)) (W m) := fun m => by
    rw [hWdef]
    exact (isIsland_self _).inter_convex ((convex_ball a _).affine_preimage (f (φ m)))
  have hWF : ∀ m, InF k M (W m) := fun m => (S.inF (φ m)).island (hWisl m)
  let SW : FSeq k M := FSeq.ofDominating S hφ W hWF hca hWcard
  have hinjW : ∀ m, InjOn (f (φ m)) (SW.P m) := fun m => (hinj (φ m)).mono (hWP m)
  obtain ⟨c, ψ, α, β, νB, hB, hc, hψ, hαβ, hαm, hβm, hcard, hlimB, hνB⟩ :=
    atomless_block hk hM SW (fun m => f (φ m)) hinjW
  have hBmem : ∀ n p, p ∈ slab (W (ψ n)) (f (φ (ψ n))) (α n) (β n) ↔
      p ∈ W (ψ n) ∧ α n ≤ f (φ (ψ n)) p ∧ f (φ (ψ n)) p ≤ β n := by
    intro n p; simp only [slab, Finset.mem_filter]
  have hαa : ∀ n, |α n - a| < 1 / ((ψ n : ℝ) + 1) := fun n => by
    obtain ⟨p, hp, hpα⟩ := hαm n
    have hpα' : f (φ (ψ n)) p = α n := hpα
    rw [← hpα']
    exact ((hWmem (ψ n) p).1 hp).2
  have hβa : ∀ n, |β n - a| < 1 / ((ψ n : ℝ) + 1) := fun n => by
    obtain ⟨p, hp, hpβ⟩ := hβm n
    have hpβ' : f (φ (ψ n)) p = β n := hpβ
    rw [← hpβ']
    exact ((hWmem (ψ n) p).1 hp).2
  have hα := tendsto_of_abs_lt hψ hαa
  have hd : Tendsto (fun n => β n - α n) atTop (𝓝 0) := by
    simpa using (tendsto_of_abs_lt hψ hβa).sub hα
  refine false_of_blocks hk hM S (hφ.comp hψ) (fun n => f (φ (ψ n)))
    (fun n => slab (W (ψ n)) (f (φ (ψ n))) (α n) (β n))
    (fun n p hp => hWP _ ((hBmem n p).1 hp).1) hB α β hαβ
    (fun n p hp => ((hBmem n p).1 hp).2)
    (fun n => let ⟨p, hp, h⟩ := hαm n; ⟨p, hWP _ hp, h⟩)
    (fun n => let ⟨p, hp, h⟩ := hβm n; ⟨p, hWP _ hp, h⟩)
    (c := c * ca) (by positivity) (fun n => ?_) hlimB hνB hab hcb hα hd
    (fun n => (hφP (ψ n)).2)
  calc c * ca * ((S.P (φ (ψ n))).card : ℝ) = c * (ca * (S.P (φ (ψ n))).card) := by ring
    _ ≤ c * (W (ψ n)).card := mul_le_mul_of_nonneg_left (hWcard (ψ n)) hc.le
    _ ≤ _ := hcard n

/-! ### Corollary 10 -/

end AtMostOneAtom

open AtMostOneAtom

/-- **Corollary 10** (at most one atom). If `Pₙ ∈ 𝓕`, every weak limit of `(xₙ)_# μ_{Pₙ}` has at
most one atom. (The paper assumes the coordinates bounded; the proof does not use this.) -/
theorem at_most_one_atom {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) (S : FSeq k M)
    (x : ℕ → Pt →ᵃ[ℝ] ℝ) {ν : ProbabilityMeasure ℝ}
    (hlim : Tendsto (fun n => empiricalPM (x n) (S.P n) (S.nonempty n)) atTop (𝓝 ν))
    (a b : ℝ) (ha : 0 < (ν : Measure ℝ) {a}) (hb : 0 < (ν : Measure ℝ) {b}) : a = b := by
  by_contra hne
  have hf : ∀ n, ∃ f : Pt →ᵃ[ℝ] ℝ,
      InjOn f (S.P n) ∧ ∀ p ∈ S.P n, |f p - x n p| ≤ 1 / ((n : ℝ) + 1) :=
    fun n => exists_injOn_close (S.P n) (x n) (by positivity)
  choose f hfinj hfclose using hf
  have key : ∀ z, 0 < (ν : Measure ℝ) {z} → ∀ r > 0, ∀ᶠ n in atTop,
      ((ν : Measure ℝ) {z}).toReal / 2 * (S.P n).card ≤ countIn (f n) (S.P n) (Metric.ball z r) :=
    fun z hz r hr => eventually_le_countIn_ball (x := fun n => x n) (f := fun n => f n) hlim
      hfclose hz hr
  have hpos : ∀ z, 0 < (ν : Measure ℝ) {z} → 0 < ((ν : Measure ℝ) {z}).toReal / 2 :=
    fun z hz => by
      have := ENNReal.toReal_pos hz.ne' (measure_ne_top _ _)
      positivity
  rcases lt_or_gt_of_ne hne with h | h
  · exact false_of_mass_near hk hM S f hfinj h (hpos a ha) (hpos b hb) (key a ha)
      (key b hb _ (by linarith))
  · exact false_of_mass_near hk hM S f hfinj h (hpos b hb) (hpos a ha) (key b hb)
      (key a ha _ (by linarith))

end BLBC
