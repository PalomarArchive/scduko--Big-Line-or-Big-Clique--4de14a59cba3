/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.MassOnLine.Limit

@[expose] public section

/-!
# Lemma 5 (mass on a line)

Paper reference: §3.2, Lemma 5 (`lem:mass-on-line`).

The lemma follows from its one-sided form `mass_on_line_side` (`MassOnLine/Limit.lean`) applied
on both sides of the line, after an affine change of coordinates making the line the graph
`y = a x + b` (`exists_graph_coords`). Two forms are proved: `mass_on_line`, for coordinates in
`[0, 1] × [-∞, ∞]`, and `mass_on_line_square`, for sets in a fixed square. Lemma 5 is the last
place the island bound is used (from points just outside a thin strip).
-/

open MeasureTheory Set Filter Topology

namespace BLBC

open scoped Classical

namespace MassOnLine


/-! ### Lemma 5 from its one-sided core (`mass_on_line_side`) -/

theorem ereal_add_coe_eq_zero {y : EReal} {c : ℝ} :
    y + (c : EReal) = 0 ↔ y = ((-c : ℝ) : EReal) := by
  induction y using EReal.rec with
  | bot => exact ⟨fun h => by simp at h, fun h => absurd h (EReal.bot_ne_coe _)⟩
  | top => exact ⟨fun h => by simp at h, fun h => absurd h (EReal.top_ne_coe _)⟩
  | coe r =>
    rw [← EReal.coe_add, EReal.coe_eq_zero, EReal.coe_eq_coe_iff]
    constructor <;> intro h <;> linarith

/-- The height `y - (a x + b)` above the graph of an affine function, on points. -/
noncomputable def lineHeight (a b : ℝ) : Pt →ᵃ[ℝ] ℝ :=
  (LinearMap.snd ℝ ℝ ℝ - a • LinearMap.fst ℝ ℝ ℝ).toAffineMap + AffineMap.const ℝ Pt (-b)

theorem lineHeight_apply (a b : ℝ) (p : Pt) : lineHeight a b p = p.2 - (a * p.1 + b) := by
  simp [lineHeight]
  ring

/-- The same height on `ℝ × ℝ̄`. -/
noncomputable def lineH (a b : ℝ) (z : ℝ × EReal) : EReal :=
  z.2 + ((-(a * z.1 + b) : ℝ) : EReal)

theorem continuous_lineH (a b : ℝ) : Continuous (lineH a b) := by
  have hc : Continuous (fun z : ℝ × EReal => (z.2, ((-(a * z.1 + b) : ℝ) : EReal))) :=
    continuous_snd.prodMk (continuous_coe_real_ereal.comp (by fun_prop))
  refine continuous_iff_continuousAt.mpr (fun z => ?_)
  show ContinuousAt ((fun p : EReal × EReal => p.1 + p.2) ∘
    (fun z : ℝ × EReal => (z.2, ((-(a * z.1 + b) : ℝ) : EReal)))) z
  exact (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _))
    (Or.inr (EReal.coe_ne_top _))).comp hc.continuousAt

theorem lineH_eq_zero (a b : ℝ) (z : ℝ × EReal) :
    lineH a b z = 0 ↔ z.2 = ((a * z.1 + b : ℝ) : EReal) := by
  rw [lineH, ereal_add_coe_eq_zero, neg_neg]

theorem lineH_toRE (a b : ℝ) (p : Pt) :
    lineH a b (toRE p) = ((lineHeight a b p : ℝ) : EReal) := by
  rw [lineH, lineHeight_apply, toRE, ← EReal.coe_add]
  rfl

/-! ### Changing affine coordinates -/

/-- Affine coordinates in which a square has first coordinates in `[0,1]` and a given line is
the graph of an affine function. -/
theorem exists_graph_coords {R : ℝ} (hR : 0 < R) {L : Set Pt} (hL : IsLine L) :
    ∃ (A : Pt ≃ᵃ[ℝ] Pt) (a b : ℝ), (∀ p ∈ square R, (A p).1 ∈ Icc (0 : ℝ) 1) ∧
      ∀ p, p ∈ L ↔ (A p).2 = a * (A p).1 + b := by
  obtain ⟨a', b', c', hab, rfl⟩ := hL
  have hR2 : (2 * R) ≠ 0 := by positivity
  by_cases hb : b' = 0
  · have ha : a' ≠ 0 := by
      rintro rfl; exact hab (by rw [hb])
    have hdet : (0 : ℝ) * 0 - 1 / (2 * R) * 1 ≠ 0 := by
      simp only [zero_mul, zero_sub, mul_one, neg_ne_zero, one_div, ne_eq, inv_eq_zero]
      exact hR2
    refine ⟨(mat2Equiv 0 (1 / (2 * R)) 1 0 hdet).toAffineEquiv.trans
      (AffineEquiv.constVAdd ℝ Pt ((1 / 2 : ℝ), (0 : ℝ))), 0, c' / a', ?_, ?_⟩
    · rintro p ⟨-, hp2⟩
      simp only [AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv, mat2Equiv_apply,
        AffineEquiv.constVAdd_apply, vadd_eq_add, Prod.fst_add]
      obtain ⟨h1, h2⟩ := hp2
      constructor
      · have : 0 ≤ (p.2 + R) / (2 * R) := div_nonneg (by linarith) (by positivity)
        have e : (1 / 2 : ℝ) + (0 * p.1 + 1 / (2 * R) * p.2) = (p.2 + R) / (2 * R) := by
          field_simp; ring
        linarith
      · have : (p.2 + R) / (2 * R) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        have e : (1 / 2 : ℝ) + (0 * p.1 + 1 / (2 * R) * p.2) = (p.2 + R) / (2 * R) := by
          field_simp; ring
        linarith
    · intro p
      simp only [mem_ofPred_eq, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
        mat2Equiv_apply, AffineEquiv.constVAdd_apply, vadd_eq_add, Prod.snd_add, hb]
      constructor
      · intro h; field_simp; linarith
      · intro h; field_simp at h; linarith
  · have hdet : 1 / (2 * R) * 1 - 0 * 0 ≠ (0 : ℝ) := by
      simp only [mul_one, mul_zero, sub_zero, one_div, ne_eq, inv_eq_zero]
      exact hR2
    refine ⟨(mat2Equiv (1 / (2 * R)) 0 0 1 hdet).toAffineEquiv.trans
      (AffineEquiv.constVAdd ℝ Pt ((1 / 2 : ℝ), (0 : ℝ))), -2 * R * a' / b',
      (c' + a' * R) / b', ?_, ?_⟩
    · rintro p ⟨hp1, -⟩
      simp only [AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv, mat2Equiv_apply,
        AffineEquiv.constVAdd_apply, vadd_eq_add, Prod.fst_add]
      obtain ⟨h1, h2⟩ := hp1
      have e : (1 / 2 : ℝ) + (1 / (2 * R) * p.1 + 0 * p.2) = (p.1 + R) / (2 * R) := by
        field_simp; ring
      rw [e]
      exact ⟨div_nonneg (by linarith) (by positivity),
        by rw [div_le_one (by positivity)]; linarith⟩
    · intro p
      simp only [mem_ofPred_eq, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
        mat2Equiv_apply, AffineEquiv.constVAdd_apply, vadd_eq_add, Prod.snd_add, Prod.fst_add]
      constructor
      · intro h; field_simp; linear_combination h
      · intro h; field_simp at h; linear_combination h

end MassOnLine

open MassOnLine

/-- **Lemma 5** (mass on a line). Let `Pₙ ∈ 𝓕` have first coordinates in `[0,1]`, with empirical
measures converging weakly to `λ` on `[0,1] × ℝ̄`. If the nonatomic part of `λ` gives positive
mass to the graph of an affine function `y = a x + b`, then `λ` is supported on that graph. -/
theorem mass_on_line {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) (S : FSeq k M)
    (hx : ∀ n, ∀ p ∈ S.P n, p.1 ∈ Icc (0 : ℝ) 1)
    {lam : ProbabilityMeasure (ℝ × EReal)}
    (hlim : Tendsto (fun n => empiricalPM toRE (S.P n) (S.nonempty n)) atTop (𝓝 lam))
    (a b : ℝ)
    (hL : nonatomicPart (lam : Measure (ℝ × EReal))
      {z | z.2 = ((a * z.1 + b : ℝ) : EReal)} ≠ 0) :
    (lam : Measure (ℝ × EReal)) {z | z.2 ≠ ((a * z.1 + b : ℝ) : EReal)} = 0 := by
  have hfib : ∀ x : ℝ, {z : ℝ × EReal | lineH a b z = 0 ∧ z.1 = x}.Subsingleton := by
    rintro x z ⟨hz, hz1⟩ z' ⟨hz', hz1'⟩
    rw [lineH_eq_zero] at hz hz'
    exact Prod.ext (hz1.trans hz1'.symm) (by rw [hz, hz', hz1, hz1'])
  have hset : {z : ℝ × EReal | lineH a b z = 0} = {z | z.2 = ((a * z.1 + b : ℝ) : EReal)} := by
    ext z; exact lineH_eq_zero a b z
  have hL' : nonatomicPart (lam : Measure (ℝ × EReal)) {z | lineH a b z = 0} ≠ 0 := by
    rwa [hset]
  -- above the line
  have h1 := mass_on_line_side hk hM S hx hlim (lineHeight a b) (lineH a b) (continuous_lineH a b)
    (lineH_toRE a b) hfib hL'
  -- below the line
  have hset' : {z : ℝ × EReal | -lineH a b z = 0} = {z | lineH a b z = 0} := by
    ext z; simp only [mem_ofPred_eq, EReal.neg_eq_zero_iff]
  have h2 := mass_on_line_side hk hM S hx hlim (-lineHeight a b) (fun z => -lineH a b z)
    (continuous_neg.comp (continuous_lineH a b))
    (fun p => by simp only [lineH_toRE, FunLike.coe_neg, Pi.neg_apply, EReal.coe_neg])
    (fun x => by
      simp only [EReal.neg_eq_zero_iff]
      exact hfib x)
    (by rwa [hset'])
  refine measure_mono_null (fun z hz => ?_) (measure_union_null h1 h2)
  have hne : lineH a b z ≠ 0 := fun h0 => hz ((lineH_eq_zero a b z).mp h0)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inr (EReal.neg_pos.mpr hlt)
  · exact Or.inl hgt

/-- **Lemma 5** (mass on a line), for sets in a square: when the `Pₙ` lie in a fixed square, the
conclusion holds for every line (by an affine change of coordinates). -/
theorem mass_on_line_square {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) (S : FSeq k M) (R : ℝ)
    (hsq : ∀ n, (S.P n : Set Pt) ⊆ square R) {μ : ProbabilityMeasure Pt}
    (hlim : Tendsto (fun n => empiricalPM id (S.P n) (S.nonempty n)) atTop (𝓝 μ))
    {L : Set Pt} (hL : IsLine L) (hpos : nonatomicPart (μ : Measure Pt) L ≠ 0) :
    (μ : Measure Pt) Lᶜ = 0 := by
  -- the square has positive size
  have hR : 0 < R := by
    by_contra hR
    push Not at hR
    obtain ⟨n, hn⟩ := (S.card_tendsto.eventually_ge_atTop 2).exists
    have hsub : S.P n ⊆ {((0 : ℝ), (0 : ℝ))} := by
      intro p hp
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hsq n hp
      have : p = (0, 0) := Prod.ext (by linarith) (by linarith)
      simp [this]
    have := Finset.card_le_card hsub
    simp at this
    omega
  obtain ⟨A, a, b, hAsq, hAL⟩ := exists_graph_coords hR hL
  set S' := S.image A with hS'
  have hx' : ∀ n, ∀ p ∈ S'.P n, p.1 ∈ Icc (0 : ℝ) 1 := by
    intro n p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact hAsq q (hsq n hq)
  set g : Pt → ℝ × EReal := toRE ∘ A with hg
  have hgc : Continuous g := continuous_toRE.comp (AffineMap.continuous_of_finiteDimensional
    (A : Pt →ᵃ[ℝ] Pt))
  have hginj : Function.Injective g := by
    intro p q hpq
    have h1 := congrArg Prod.fst hpq
    have h2 := congrArg Prod.snd hpq
    simp only [hg, Function.comp_apply, toRE, EReal.coe_eq_coe_iff] at h1 h2
    exact A.injective (Prod.ext h1 h2)
  have hlim' : Tendsto (fun n => empiricalPM toRE (S'.P n) (S'.nonempty n)) atTop
      (𝓝 (μ.map g)) := by
    have := tendsto_empiricalPM_comp hlim hgc
    refine this.congr (fun n => ?_)
    exact (empiricalPM_image toRE A.injective.injOn (S.nonempty n) (S'.nonempty n)).symm
  set G : Set (ℝ × EReal) := {z | z.2 = ((a * z.1 + b : ℝ) : EReal)} with hGdef
  have hGc : IsClosed G := isClosed_eq continuous_snd
    (continuous_coe_real_ereal.comp (by fun_prop))
  have hpre : g ⁻¹' G = L := by
    ext p
    simp only [hGdef, hg, mem_preimage, Function.comp_apply, mem_ofPred_eq, toRE,
      EReal.coe_eq_coe_iff]
    exact (hAL p).symm
  have hL' : nonatomicPart ((μ.map g : ProbabilityMeasure (ℝ × EReal)) : Measure (ℝ × EReal))
      {z | z.2 = ((a * z.1 + b : ℝ) : EReal)} ≠ 0 := by
    rw [ProbabilityMeasure.toMeasure_map, nonatomicPart_map _ hgc.measurable hginj
      hGc.measurableSet, hpre]
    exact hpos
  have key := mass_on_line hk hM S' hx' hlim' a b hL'
  have hm : MeasurableSet {z : ℝ × EReal | z.2 ≠ ((a * z.1 + b : ℝ) : EReal)} :=
    hGc.measurableSet.compl
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hgc.measurable hm] at key
  have : g ⁻¹' {z : ℝ × EReal | z.2 ≠ ((a * z.1 + b : ℝ) : EReal)} = Lᶜ := by
    rw [← hpre]; rfl
  rwa [this] at key

end BLBC
