/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.MassOnLine

@[expose] public section

/-!
# Lemma 6 (planar atom)

Paper reference: §3.2, Lemma 6 (`lem:planar-atom`).

If `Pₙ ∈ 𝓕` lie in a fixed square, `μ_{Pₙ} → μ` and `μ_na ≠ 0`, then `μ` is supported on a line
or `μ` is atomless.

Proof (as in the paper). Suppose neither holds. By Lemma 5, `μ_na` gives mass `0` to every line.
After an affine change of coordinates the atom is at the origin and `μ_na(x > 0) > 0`; then a
cone `B = {x > c, |y| < C x}` has `μ_na(B) > 0`. Choose `u = uₙ ↓ 0` slowly (here: pass to a
subsequence along which the disk of radius `u²` keeps half the atom's mass), keep the island
`x ≥ -u/2, |y| ≤ C(x + u)` and apply `Ψ_u`. A weak limit `λ` of the transformed islands has an
atom at the origin, while it dominates (on closed sets, hence everywhere by regularity) the
pushforward of `μ_na|_B` under `(x, y) ↦ (1, y/x)`, an atomless nonzero measure on `X = 1`.
Hence `λ_na(X = 1) > 0`, and Lemma 5 puts all of `λ` on `X = 1`, contradicting the atom.

The paper's uniform convergence of `Ψ_u` on `B` is replaced by an explicit distance estimate
(`dist_psi_slope`), and the condition `μ(∂B) = 0` is not needed: only the open-set inequality on
subsets of the open cone is used.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BLBC

open scoped Classical

namespace PlanarAtom


/-- Preimages of lines under affine equivalences are lines. -/
theorem isLine_preimage (A : Pt ≃ᵃ[ℝ] Pt) {L : Set Pt} (hL : IsLine L) : IsLine (A ⁻¹' L) := by
  obtain ⟨a, b, c, hab, rfl⟩ := hL
  set ψ : Pt →ₗ[ℝ] ℝ :=
    (a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ).comp (A.linear : Pt →ₗ[ℝ] Pt) with hψdef
  have hlin : ∀ p : Pt, a * (A.linear p).1 + b * (A.linear p).2 = ψ p := fun p => by
    simp [hψdef]
  have hψ : ∀ p : Pt, ψ p = ψ (1, 0) * p.1 + ψ (0, 1) * p.2 := by
    intro p
    have : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hA : ∀ p, A p = A.linear p + A 0 := fun p => by
    have := congrFun (AffineMap.decomp (A : Pt →ᵃ[ℝ] Pt)) p
    simpa using this
  refine ⟨ψ (1, 0), ψ (0, 1), c - (a * (A 0).1 + b * (A 0).2), ?_, ?_⟩
  · intro h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    obtain ⟨p, hp⟩ := A.linear.surjective (a, b)
    have e := hlin p
    rw [hψ, hp] at e
    simp only at h1 h2 e
    rw [h1, h2] at e
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact hab (by rw [ha, hb])
  · ext p
    simp only [mem_preimage, mem_ofPred_eq, hA p, Prod.fst_add, Prod.snd_add]
    have e := hlin p
    rw [hψ p] at e
    constructor <;> intro h <;> linarith

/-! ### The region kept before applying `Ψ_u` -/

/-- The region `x ≥ -u/2, |y| ≤ C (x + u)`. -/
def keepRegion (C u : ℝ) : Set Pt := {p | -u / 2 ≤ p.1 ∧ |p.2| ≤ C * (p.1 + u)}

theorem convex_keepRegion (C u : ℝ) : Convex ℝ (keepRegion C u) := by
  intro p hp q hq a b ha hb hab
  simp only [keepRegion, mem_ofPred_eq, abs_le] at hp hq ⊢
  obtain ⟨hp1, hp2, hp3⟩ := hp
  obtain ⟨hq1, hq2, hq3⟩ := hq
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have e1 : a * u + b * u = u := by rw [← add_mul, hab, one_mul]
  have e2 : a * (C * u) + b * (C * u) = C * u := by rw [← add_mul, hab, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hp1 ha, mul_le_mul_of_nonneg_left hq1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left hp2 ha, mul_le_mul_of_nonneg_left hq2 hb]
  · nlinarith [mul_le_mul_of_nonneg_left hp3 ha, mul_le_mul_of_nonneg_left hq3 hb]

theorem keepRegion_subset_halfGt {C u : ℝ} (hu : 0 < u) : keepRegion C u ⊆ halfGt u := by
  intro p hp
  simp only [keepRegion, halfGt, mem_ofPred_eq] at hp ⊢
  linarith [hp.1]

/-- `Ψ_u` maps the kept region into `[-1, 1] × [-C, C]`. -/
theorem psi_mem_square {C u : ℝ} (hu : 0 < u) {p : Pt}
    (hp : p ∈ keepRegion C u) : Psi u p ∈ square (max 1 C) := by
  simp only [keepRegion, mem_ofPred_eq] at hp
  obtain ⟨hp1, hp2⟩ := hp
  have hd : 0 < p.1 + u := by linarith
  simp only [Psi, square, mem_prod, mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have : -1 ≤ p.1 / (p.1 + u) := by rw [le_div_iff₀ hd]; linarith
    linarith [le_max_left (1 : ℝ) C]
  · have : p.1 / (p.1 + u) ≤ 1 := by rw [div_le_iff₀ hd]; linarith
    linarith [le_max_left (1 : ℝ) C]
  · have h1 : |p.2 / (p.1 + u)| ≤ C := by
      rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]; linarith
    have := (abs_le.mp h1).1
    linarith [le_max_right (1 : ℝ) C]
  · have h1 : |p.2 / (p.1 + u)| ≤ C := by
      rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]; linarith
    have := (abs_le.mp h1).2
    linarith [le_max_right (1 : ℝ) C]

/-- A small disk lies in the kept region. -/
theorem ball_subset_keepRegion {C u : ℝ} (hu : 0 < u) (hu2 : u ≤ 1 / 2) (huC : u ≤ C / 2) :
    Metric.ball (0 : Pt) (u ^ 2) ⊆ keepRegion C u := by
  intro p hp
  rw [Metric.mem_ball, dist_pt] at hp
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, max_lt_iff] at hp
  obtain ⟨h1, h2⟩ := hp
  obtain ⟨h1a, h1b⟩ := abs_lt.mp h1
  simp only [keepRegion, mem_ofPred_eq]
  have hd : u / 2 ≤ p.1 + u := by nlinarith
  have hC0 : 0 ≤ C := by linarith
  have h3 := mul_le_mul_of_nonneg_left hd hC0
  have h4 : u * u ≤ C / 2 * u := mul_le_mul_of_nonneg_right huC hu.le
  constructor
  · nlinarith
  · nlinarith

/-- `Ψ_u` maps the disk of radius `u²` into the disk of radius `2u`. -/
theorem psi_mem_closedBall {u δ : ℝ} (hu : 0 < u) (hu2 : u ≤ 1 / 2) (hδ : 2 * u ≤ δ) {p : Pt}
    (hp : p ∈ Metric.ball (0 : Pt) (u ^ 2)) : Psi u p ∈ Metric.closedBall (0 : Pt) δ := by
  rw [Metric.mem_ball, dist_pt] at hp
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, max_lt_iff] at hp
  obtain ⟨h1, h2⟩ := hp
  obtain ⟨h1a, h1b⟩ := abs_lt.mp h1
  have hd : u / 2 ≤ p.1 + u := by nlinarith
  have hd0 : 0 < p.1 + u := by linarith
  rw [Metric.mem_closedBall, dist_pt]
  simp only [Psi, Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff]
  constructor
  · rw [abs_div, abs_of_pos hd0, div_le_iff₀ hd0]; nlinarith [abs_nonneg p.1]
  · rw [abs_div, abs_of_pos hd0, div_le_iff₀ hd0]; nlinarith [abs_nonneg p.2]

/-- On the cone `x > c, |y| < C x`, `Ψ_u` is uniformly close to `(x, y) ↦ (1, y/x)`. -/
theorem dist_psi_slope {c C u : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hu : 0 < u) {p : Pt}
    (hp1 : c < p.1) (hp2 : |p.2| < C * p.1) :
    dist (Psi u p) ((1 : ℝ), p.2 / p.1) ≤ (1 + C) * u / c := by
  have hx : 0 < p.1 := hc.trans hp1
  have hd : 0 < p.1 + u := by linarith
  have hud : u / (p.1 + u) ≤ u / c := div_le_div_of_nonneg_left hu.le hc (by linarith)
  have hslope : |p.2 / p.1| ≤ C := by
    rw [abs_div, abs_of_pos hx, div_le_iff₀ hx]; linarith
  rw [dist_pt]
  simp only [Psi]
  have hb : (1 + C) * u / c = u / c + C * (u / c) := by ring
  have hpos : 0 ≤ u / c := by positivity
  apply max_le
  · have e : p.1 / (p.1 + u) - 1 = -(u / (p.1 + u)) := by field_simp; ring
    rw [e, abs_neg, abs_of_nonneg (by positivity)]
    nlinarith
  · have e : p.2 / (p.1 + u) - p.2 / p.1 = -(p.2 / p.1) * (u / (p.1 + u)) := by
      field_simp; ring
    rw [e, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ u / (p.1 + u))]
    have := mul_le_mul hslope hud (by positivity) hC
    nlinarith

/-! ### Centering an atom -/

/-- Affine coordinates putting `z0` at the origin, with first coordinate `s (x - x₀)`. -/
theorem exists_affine_center {s : ℝ} (hs : s ≠ 0) (z0 : Pt) :
    ∃ A : Pt ≃ᵃ[ℝ] Pt, A z0 = 0 ∧ ∀ p, (A p).1 = s * (p.1 - z0.1) := by
  have hdet : s * 1 - 0 * 0 ≠ (0 : ℝ) := by simpa using hs
  refine ⟨(mat2Equiv s 0 0 1 hdet).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ Pt (-(s * z0.1), -z0.2)), ?_, ?_⟩
  · simp only [AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv, mat2Equiv_apply,
      AffineEquiv.constVAdd_apply, vadd_eq_add]
    ext <;> simp
  · intro p
    simp only [AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv, mat2Equiv_apply,
      AffineEquiv.constVAdd_apply, vadd_eq_add, Prod.fst_add]
    ring

/-- Cones `x > c, |y| < C x` exhaust the open right half-plane. -/
theorem exists_cone_pos (ν : Measure Pt) (hpos : ν {p | 0 < p.1} ≠ 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ν {p : Pt | c < p.1 ∧ |p.2| < C * p.1} ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hpos
  have hsub : {p : Pt | 0 < p.1} ⊆
      ⋃ m : ℕ, {p : Pt | 1 / ((m : ℝ) + 1) < p.1 ∧ |p.2| < ((m : ℝ) + 1) * p.1} := by
    intro p hp
    simp only [mem_ofPred_eq] at hp
    obtain ⟨m, hm⟩ := exists_nat_gt (max (1 / p.1) (|p.2| / p.1))
    have h1 : 1 / p.1 < m + 1 := by linarith [le_max_left (1 / p.1) (|p.2| / p.1)]
    have h2 : |p.2| / p.1 < m + 1 := by linarith [le_max_right (1 / p.1) (|p.2| / p.1)]
    rw [mem_iUnion]
    refine ⟨m, ?_⟩
    simp only [mem_ofPred_eq]
    constructor
    · rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hp] at h1
      linarith
    · rwa [div_lt_iff₀ hp] at h2
  exact measure_mono_null hsub
    (measure_iUnion_null (fun m => hcon _ _ (by positivity) (by positivity)))

/-! ### The core of Lemma 6 -/

set_option maxHeartbeats 2000000 in
/-- The core of Lemma 6: an atom at the origin, a nonatomic part giving mass `0` to every line and
positive mass to `x > 0` are incompatible. -/
theorem false_of_atom_zero {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) (S : FSeq k M)
    {μ : ProbabilityMeasure Pt}
    (hlim : Tendsto (fun n => empiricalPM id (S.P n) (S.nonempty n)) atTop (𝓝 μ))
    (h0 : (μ : Measure Pt) {0} ≠ 0)
    (hlines : ∀ L, IsLine L → nonatomicPart (μ : Measure Pt) L = 0)
    (hpos : nonatomicPart (μ : Measure Pt) {p | 0 < p.1} ≠ 0) : False := by
  set μm : Measure Pt := (μ : Measure Pt) with hμm
  have hnaF : IsFiniteMeasure (nonatomicPart μm) := by unfold nonatomicPart; infer_instance
  -- Step 1: a cone with positive nonatomic mass
  obtain ⟨c, C, hc, hC, hB⟩ := exists_cone_pos _ hpos
  set B : Set Pt := {p : Pt | c < p.1 ∧ |p.2| < C * p.1} with hBdef
  have hBo : IsOpen B := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt (continuous_abs.comp continuous_snd) (continuous_const.mul continuous_fst))
  -- Step 2: the atom and the slow scale `u`
  set a : ℝ := (μm {0}).toReal with ha
  have hapos : 0 < a := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, u = fun m => eSeq m * min 1 C := ⟨_, rfl⟩
  have hu0 : ∀ m, 0 < u m := fun m => by
    rw [hu]; exact mul_pos (eSeq_pos m) (lt_min one_pos hC)
  have huE : ∀ m, u m ≤ eSeq m := fun m => by
    rw [hu]
    calc eSeq m * min 1 C ≤ eSeq m * 1 :=
          mul_le_mul_of_nonneg_left (min_le_left 1 C) (eSeq_pos m).le
      _ = eSeq m := mul_one _
  have hu2 : ∀ m, u m ≤ 1 / 2 := fun m => (huE m).trans (eSeq_le_half m)
  have huC : ∀ m, u m ≤ C / 2 := fun m => by
    rw [hu]
    calc eSeq m * min 1 C ≤ 1 / 2 * C :=
          mul_le_mul (eSeq_le_half m) (min_le_right 1 C) (le_min zero_le_one hC.le) (by norm_num)
      _ = C / 2 := by ring
  have hulim : ∀ ε > 0, ∀ᶠ m in atTop, u m < ε := fun ε hε =>
    (eventually_eSeq_lt hε).mono fun m hm => (huE m).trans_lt hm
  have hev : ∀ m, ∀ᶠ n in atTop,
      a / 2 * (S.P n).card < countIn id (S.P n) (Metric.ball 0 (u m ^ 2)) := by
    intro m
    refine eventually_lt_countIn_of_isOpen hlim Metric.isOpen_ball ?_
    have h1 : μm {0} ≤ μm (Metric.ball 0 (u m ^ 2)) :=
      measure_mono (singleton_subset_iff.mpr (Metric.mem_ball_self (by have := hu0 m; positivity)))
    have h2 : a ≤ (μm (Metric.ball 0 (u m ^ 2))).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) h1
    linarith
  obtain ⟨φ₁, hφ₁, hφ₁P⟩ := extraction_forall_of_eventually hev
  -- Step 3: the islands and their images under `Ψ_u`
  have hPsi : ∀ m, ∃ h, BtwEquivOn (Psi (u m)) h (halfGt (u m)) halfLtOne :=
    fun m => btwEquivOn_Psi (hu0 m)
  choose hinv hinvP using hPsi
  obtain ⟨W, hW⟩ : ∃ W : ℕ → Finset Pt,
      W = fun m => (S.P (φ₁ m)).filter (fun p => p ∈ keepRegion C (u m)) := ⟨_, rfl⟩
  obtain ⟨W', hW'⟩ : ∃ W' : ℕ → Finset Pt, W' = fun m => (W m).image (Psi (u m)) := ⟨_, rfl⟩
  have hWmem : ∀ m p, p ∈ W m ↔ p ∈ S.P (φ₁ m) ∧ p ∈ keepRegion C (u m) := fun m p => by
    rw [hW]; exact Finset.mem_filter
  have hWsub : ∀ m, (W m : Set Pt) ⊆ halfGt (u m) := fun m p hp =>
    keepRegion_subset_halfGt (hu0 m) ((hWmem m p).mp hp).2
  have hinj : ∀ m, InjOn (Psi (u m)) (W m) := fun m => (hinvP m).injOn.mono (hWsub m)
  have hWisl : ∀ m, IsIsland (S.P (φ₁ m)) (W m) := fun m =>
    ⟨fun p hp => ((hWmem m p).mp hp).1, keepRegion C (u m), convex_keepRegion C (u m), by
      ext p; simp only [Finset.mem_coe, mem_inter_iff, hWmem]⟩
  have hW'card : ∀ m, (W' m).card = (W m).card := fun m => by
    rw [hW']; exact Finset.card_image_of_injOn (hinj m)
  have hWQ : ∀ m, (W m).card ≤ (S.P (φ₁ m)).card := fun m => by
    rw [hW]; exact Finset.card_filter_le _ _
  have hcntW : ∀ m, countIn id (S.P (φ₁ m)) (Metric.ball 0 (u m ^ 2)) ≤ (W m).card := fun m => by
    refine (countIn_mono id _ (ball_subset_keepRegion (hu0 m) (hu2 m) (huC m))).trans (le_of_eq ?_)
    rw [hW]; rfl
  have hWbig : ∀ m, a / 2 * (S.P (φ₁ m)).card < (W m).card := fun m =>
    lt_of_lt_of_le (hφ₁P m) (by exact_mod_cast hcntW m)
  have hW'ne : ∀ m, (W' m).Nonempty := fun m => by
    rw [← Finset.card_pos, hW'card]
    have h1 := hWbig m
    have : (0 : ℝ) ≤ a / 2 * (S.P (φ₁ m)).card := by positivity
    exact_mod_cast this.trans_lt h1
  have hW'F : ∀ m, InF k M (W' m) := fun m => by
    rw [hW']; exact (hinvP m).inF_image (hWsub m) ((S.inF (φ₁ m)).island (hWisl m))
  have hW't : Tendsto (fun m => (W' m).card) atTop atTop := by
    have hQt : Tendsto (fun m => (S.P (φ₁ m)).card) atTop atTop :=
      S.card_tendsto.comp hφ₁.tendsto_atTop
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [tendsto_atTop.1 hQt ⌈2 * (b : ℝ) / a⌉₊] with m hm
    rw [hW'card]
    have h1 : 2 * (b : ℝ) / a ≤ (S.P (φ₁ m)).card := (Nat.le_ceil _).trans (by exact_mod_cast hm)
    rw [div_le_iff₀ hapos] at h1
    have h2 := hWbig m
    have : (b : ℝ) < (W m).card := by nlinarith
    exact_mod_cast this.le
  let S' : FSeq k M := ⟨W', hW'F, hW'ne, hW't⟩
  have hsq' : ∀ m, ∀ p ∈ W' m, id p ∈ square (max 1 C) := fun m p hp => by
    rw [hW'] at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact psi_mem_square (hu0 m) ((hWmem m q).mp hq).2
  obtain ⟨φ₂, lam, hφ₂, hlam⟩ := exists_subseq_tendsto_empiricalPM (fun _ => id) W' hW'ne
    (K := square (max 1 C)) (by unfold square; exact isCompact_Icc.prod isCompact_Icc) hsq'
  -- Step 4: `λ` has an atom at the origin
  have hlam0 : ∀ δ > 0, a / 2 ≤ ((lam : Measure Pt) (Metric.closedBall 0 δ)).toReal := by
    intro δ hδ
    refine le_toReal_of_eventually_le_countIn hlam Metric.isClosed_closedBall ?_
    filter_upwards [hφ₂.tendsto_atTop.eventually (hulim (δ / 2) (by positivity))] with n hn
    have h1 : countIn id (S.P (φ₁ (φ₂ n))) (Metric.ball 0 (u (φ₂ n) ^ 2)) ≤
        countIn id (W' (φ₂ n)) (Metric.closedBall 0 δ) := by
      rw [hW']
      refine countIn_le_countIn_image (hinj (φ₂ n)) (fun p hp hpb => ⟨(hWmem _ p).mpr
        ⟨hp, ball_subset_keepRegion (hu0 _) (hu2 _) (huC _) hpb⟩,
        psi_mem_closedBall (hu0 _) (hu2 _) (by linarith) hpb⟩)
    have h2 := hφ₁P (φ₂ n)
    have h3 : (W' (φ₂ n)).card ≤ (S.P (φ₁ (φ₂ n))).card := (hW'card _).trans_le (hWQ _)
    have h4 : a / 2 * (W' (φ₂ n)).card ≤ a / 2 * (S.P (φ₁ (φ₂ n))).card :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast h3) (by positivity)
    have h5 : (countIn id (S.P (φ₁ (φ₂ n))) (Metric.ball 0 (u (φ₂ n) ^ 2)) : ℝ) ≤
        countIn id (W' (φ₂ n)) (Metric.closedBall 0 δ) := by exact_mod_cast h1
    linarith
  have hatom : (lam : Measure Pt) {0} ≠ 0 := by
    have ht := tendsto_measure_cthickening_of_isClosed (μ := (lam : Measure Pt))
      (s := {(0 : Pt)}) ⟨1, one_pos, measure_ne_top _ _⟩ isClosed_singleton
    have hge : ENNReal.ofReal (a / 2) ≤ (lam : Measure Pt) {0} := by
      refine ge_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))) ?_
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      rw [Metric.cthickening_singleton _ hδ.le,
        ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
      exact hlam0 δ hδ
    intro h
    rw [h] at hge
    have : 0 < ENNReal.ofReal (a / 2) := ENNReal.ofReal_pos.mpr (by positivity)
    exact absurd hge (not_le.mpr this)
  -- Step 5: `λ` dominates the pushforward of `μ_na|_B` under `(x, y) ↦ (1, y/x)`
  set fB : Pt → Pt := fun p => ((1 : ℝ), p.2 / p.1) with hfB
  have hfBm : Measurable fB := measurable_const.prodMk (measurable_snd.div measurable_fst)
  have hfBc : ContinuousOn fB B := continuousOn_const.prodMk
    (continuousOn_snd.div continuousOn_fst (fun p hp => (hc.trans hp.1).ne'))
  have hρδ : ∀ F : Set Pt, ∀ δ : ℝ, 0 < δ →
      nonatomicPart μm (fB ⁻¹' F ∩ B) ≤ (lam : Measure Pt) (Metric.cthickening δ F) := by
    intro F δ hδ
    set G : Set Pt := B ∩ fB ⁻¹' Metric.thickening (δ / 2) F with hG
    have hGo : IsOpen G := hfBc.isOpen_inter_preimage hBo Metric.isOpen_thickening
    have h1 : nonatomicPart μm (fB ⁻¹' F ∩ B) ≤ μm G := by
      refine (measure_mono ?_).trans (Measure.le_iff'.mp (nonatomicPart_le μm) G)
      rintro p ⟨hpF, hpB⟩
      exact ⟨hpB, Metric.self_subset_thickening (by positivity) F hpF⟩
    have h2 : (μm G).toReal ≤ ((lam : Measure Pt) (Metric.cthickening δ F)).toReal := by
      refine le_of_forall_lt_imp_le_of_dense (fun r hr => ?_)
      rcases lt_or_ge r 0 with hr0 | hr0
      · exact hr0.le.trans ENNReal.toReal_nonneg
      refine le_toReal_of_eventually_le_countIn hlam Metric.isClosed_cthickening ?_
      have hevG := (hφ₁.comp hφ₂).tendsto_atTop.eventually
        (eventually_lt_countIn_of_isOpen hlim hGo hr)
      have hevu := hφ₂.tendsto_atTop.eventually
        (hulim (c * δ / (2 * (1 + C))) (by positivity))
      filter_upwards [hevG, hevu] with n hnG hnu
      simp only [Function.comp_apply] at hnG
      have h1 : countIn id (S.P (φ₁ (φ₂ n))) G ≤
          countIn id (W' (φ₂ n)) (Metric.cthickening δ F) := by
        rw [hW']
        refine countIn_le_countIn_image (hinj (φ₂ n)) (fun p hp hpG => ?_)
        obtain ⟨hpB, hpF⟩ : p ∈ B ∧ fB p ∈ Metric.thickening (δ / 2) F := hpG
        have hu' := hu0 (φ₂ n)
        refine ⟨(hWmem _ p).mpr ⟨hp, ?_⟩, ?_⟩
        · obtain ⟨hp1, hp2⟩ := hpB
          simp only [keepRegion, mem_ofPred_eq]
          constructor
          · linarith
          · nlinarith
        · obtain ⟨z, hzF, hz⟩ := Metric.mem_thickening_iff.mp hpF
          have hd := dist_psi_slope hc hC.le hu' hpB.1 hpB.2
          have hsmall : (1 + C) * u (φ₂ n) / c ≤ δ / 2 := by
            rw [div_le_iff₀ hc]
            rw [lt_div_iff₀ (by positivity)] at hnu
            nlinarith
          apply Metric.thickening_subset_cthickening
          rw [Metric.mem_thickening_iff]
          refine ⟨z, hzF, ?_⟩
          calc dist (Psi (u (φ₂ n)) p) z
              ≤ dist (Psi (u (φ₂ n)) p) ((1 : ℝ), p.2 / p.1) + dist ((1 : ℝ), p.2 / p.1) z :=
                dist_triangle _ _ _
            _ < δ / 2 + δ / 2 := add_lt_add_of_le_of_lt (hd.trans hsmall) hz
            _ = δ := by ring
      have h3 : (W' (φ₂ n)).card ≤ (S.P (φ₁ (φ₂ n))).card := (hW'card _).trans_le (hWQ _)
      have h4 : r * (W' (φ₂ n)).card ≤ r * (S.P (φ₁ (φ₂ n))).card :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast h3) hr0
      have h5 : (countIn id (S.P (φ₁ (φ₂ n))) G : ℝ) ≤
          countIn id (W' (φ₂ n)) (Metric.cthickening δ F) := by exact_mod_cast h1
      linarith
    calc nonatomicPart μm (fB ⁻¹' F ∩ B) ≤ μm G := h1
      _ ≤ (lam : Measure Pt) (Metric.cthickening δ F) :=
        (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp h2
  set ρ : Measure Pt := ((nonatomicPart μm).restrict B).map fB with hρ
  have hρF : ∀ F, MeasurableSet F → ρ F = nonatomicPart μm (fB ⁻¹' F ∩ B) := fun F hF => by
    rw [hρ, Measure.map_apply hfBm hF, Measure.restrict_apply (hfBm hF)]
  have hρcl : ∀ F, IsClosed F → ρ F ≤ (lam : Measure Pt) F := by
    intro F hF
    rw [hρF F hF.measurableSet]
    have ht := tendsto_measure_cthickening_of_isClosed (μ := (lam : Measure Pt))
      ⟨1, one_pos, measure_ne_top _ _⟩ hF
    refine ge_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))) ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact hρδ F δ hδ
  -- Step 6: `ρ` is atomless, nonzero and lives on `X = 1`
  have hρat : ∀ z, ρ {z} = 0 := by
    intro z
    rw [hρF _ (measurableSet_singleton z)]
    refine measure_mono_null ?_ (hlines {p | -z.2 * p.1 + 1 * p.2 = 0} ⟨-z.2, 1, 0, by simp, rfl⟩)
    rintro p ⟨hpz, hpB⟩
    have hx : p.1 ≠ 0 := (hc.trans hpB.1).ne'
    have h2 : p.2 / p.1 = z.2 := congrArg Prod.snd (show fB p = z from hpz)
    simp only [mem_ofPred_eq]
    field_simp at h2
    linarith
  set Lv : Set Pt := {p | p.1 = 1} with hLv
  have hLvl : IsLine Lv := ⟨1, 0, 1, by simp, by ext p; simp [hLv]⟩
  have hLvc : IsClosed Lv := isClosed_eq continuous_fst continuous_const
  have hρL : ρ Lvᶜ = 0 := by
    rw [hρF _ hLvc.measurableSet.compl]
    convert measure_empty (μ := nonatomicPart μm)
    ext p
    simp [hfB, hLv]
  have hρU : ρ univ ≠ 0 := by
    rw [hρF _ MeasurableSet.univ, preimage_univ, univ_inter]
    exact hB
  -- Step 7: hence `λ_na(X = 1) > 0`
  set N : Set Pt := {z | (lam : Measure Pt) {z} = 0} with hN
  have hNm : MeasurableSet N := measurableSet_setOf_measure_singleton_eq_zero _
  have hNc : Nᶜ.Countable := by
    have : Nᶜ = {z | 0 < (lam : Measure Pt) {z}} := by
      ext z; simp [hN, pos_iff_ne_zero]
    rw [this]
    exact Measure.countable_meas_pos_of_disjoint_iUnion (fun z => measurableSet_singleton z)
      (fun x y hxy => Set.disjoint_singleton.mpr hxy)
  have hρsing : NullSingletonClass ρ := ⟨hρat⟩
  have hρN : ρ Nᶜ = 0 := hNc.measure_zero ρ
  have hρLN : ρ univ ≤ ρ (Lv ∩ N) := by
    calc ρ univ ≤ ρ (Lv ∩ N) + ρ (Lv ∩ N)ᶜ := measure_univ_le_add_compl _
      _ ≤ ρ (Lv ∩ N) + (ρ Lvᶜ + ρ Nᶜ) := by
          gcongr
          rw [compl_inter]
          exact measure_union_le _ _
      _ = ρ (Lv ∩ N) := by rw [hρL, hρN]; simp
  have hreg : ρ (Lv ∩ N) ≤ (lam : Measure Pt) (Lv ∩ N) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨K, hKE, hKc, hK⟩ :=
      (hLvc.measurableSet.inter hNm).exists_lt_isClosed_of_ne_top (measure_ne_top ρ _) hlt
    exact absurd ((hρcl K hKc).trans (measure_mono hKE)) (not_le.mpr hK)
  have hnalam : nonatomicPart (lam : Measure Pt) Lv ≠ 0 := by
    unfold nonatomicPart
    rw [Measure.restrict_apply hLvc.measurableSet]
    intro h
    exact hρU (nonpos_iff_eq_zero.mp (hρLN.trans (hreg.trans h.le)))
  -- Step 8: Lemma 5 puts all of `λ` on `X = 1`, contradicting the atom at the origin
  have hS'' := mass_on_line_square hk hM (S'.comp φ₂ hφ₂) (max 1 C)
    (fun n p hp => hsq' (φ₂ n) p hp) hlam hLvl hnalam
  apply hatom
  refine measure_mono_null (fun z hz => ?_) hS''
  rw [mem_singleton_iff] at hz
  subst hz
  simp [hLv]


end PlanarAtom

open PlanarAtom

/-- **Lemma 6** (planar atom). If `Pₙ ∈ 𝓕` lie in a fixed square, `μ_{Pₙ} → μ` and `μ_na ≠ 0`,
then `μ` is supported on a line or `μ` is atomless. -/
theorem planar_atom {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) (S : FSeq k M) (R : ℝ)
    (hsq : ∀ n, (S.P n : Set Pt) ⊆ square R) {μ : ProbabilityMeasure Pt}
    (hlim : Tendsto (fun n => empiricalPM id (S.P n) (S.nonempty n)) atTop (𝓝 μ))
    (hna : nonatomicPart (μ : Measure Pt) ≠ 0) :
    (∃ L, IsLine L ∧ (μ : Measure Pt) Lᶜ = 0) ∨ Atomless (μ : Measure Pt) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hnl, hat⟩ := hcon
  have hlines : ∀ L, IsLine L → nonatomicPart (μ : Measure Pt) L = 0 := fun L hL => by
    by_contra h
    exact hnl ⟨L, hL, mass_on_line_square hk hM S R hsq hlim hL h⟩
  obtain ⟨z0, hz0⟩ : ∃ z0, (μ : Measure Pt) {z0} ≠ 0 := by
    unfold Atomless at hat
    push Not at hat
    exact hat
  have hV := hlines {p | p.1 = z0.1} ⟨1, 0, z0.1, by simp, by ext p; simp⟩
  have hside : ∃ s : ℝ, s ≠ 0 ∧
      nonatomicPart (μ : Measure Pt) {p | 0 < s * (p.1 - z0.1)} ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := h 1 one_ne_zero
    have h2 := h (-1) (by norm_num)
    apply hna
    rw [← Measure.measure_univ_eq_zero]
    refine measure_mono_null (fun p _ => ?_) (measure_union_null (measure_union_null h1 h2) hV)
    simp only [mem_union, mem_ofPred_eq]
    rcases lt_trichotomy p.1 z0.1 with hlt | heq | hgt
    · left; right; linarith
    · right; exact heq
    · left; left; linarith
  obtain ⟨s, hs, hspos⟩ := hside
  obtain ⟨A, hA0, hA1⟩ := exists_affine_center hs z0
  have hAc : Continuous A := AffineMap.continuous_of_finiteDimensional (A : Pt →ᵃ[ℝ] Pt)
  have hAm : Measurable A := hAc.measurable
  have hlim' : Tendsto (fun n => empiricalPM id ((S.image A).P n) ((S.image A).nonempty n))
      atTop (𝓝 (μ.map A)) := by
    have := tendsto_empiricalPM_comp hlim hAc
    refine this.congr (fun n => ?_)
    exact (empiricalPM_image id A.injective.injOn (S.nonempty n)
      ((S.image A).nonempty n)).symm
  refine false_of_atom_zero hk hM (S.image A) hlim' ?_ ?_ ?_
  · rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hAm (measurableSet_singleton 0)]
    have : A ⁻¹' {0} = {z0} := by
      ext p
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro h; exact A.injective (h.trans hA0.symm)
      · rintro rfl; exact hA0
    rwa [this]
  · intro L hL
    rw [ProbabilityMeasure.toMeasure_map,
      nonatomicPart_map _ hAm A.injective hL.isClosed.measurableSet]
    exact hlines _ (isLine_preimage A hL)
  · rw [ProbabilityMeasure.toMeasure_map, nonatomicPart_map _ hAm A.injective
      (isOpen_lt continuous_const continuous_fst).measurableSet]
    have : A ⁻¹' {p : Pt | 0 < p.1} = {p | 0 < s * (p.1 - z0.1)} := by
      ext p
      simp [hA1]
    rwa [this]

end BLBC
