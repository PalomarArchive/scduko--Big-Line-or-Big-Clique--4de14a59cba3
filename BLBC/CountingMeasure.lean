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
# Locally finite counting measures and the doubling inequality

Paper reference: §6.2 (ellipses, counting measures) and the auxiliary facts used in §7.

* invariance of (6.1) `ξ(2E) ≤ D (1 + ξ(E))` under invertible affine maps (`Doubling.map`);
* a finite counting measure satisfying (6.1) has mass at most `D` (`mass_le_of_finite`);
* every line has mass at most `D`;
* the normalization "put the `T`-th nearest point at distance `1`", in the dyadic form
  `ξ(E_{a/2}) < T ≤ ξ(E_a)` (`exists_radius`);
* iterating (6.1) on successive doubles gives uniform bounds on compact sets.
-/

open Set Filter Topology

namespace BLBC

/-! ### The Euclidean quadratic form and ellipses -/

/-- The Euclidean quadratic form `x² + y²`. -/
def qf (v : Pt) : ℝ := v.1 ^ 2 + v.2 ^ 2

theorem qf_nonneg (v : Pt) : 0 ≤ qf v := by unfold qf; positivity

theorem qf_pos {v : Pt} (hv : v ≠ 0) : 0 < qf v := by
  unfold qf
  rcases (qf_nonneg v).lt_or_eq with h | h
  · exact h
  · exfalso; apply hv
    have h1 : v.1 ^ 2 = 0 := by unfold qf at h; nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have h2 : v.2 ^ 2 = 0 := by unfold qf at h; nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    exact Prod.ext (pow_eq_zero_iff two_ne_zero |>.mp h1) (pow_eq_zero_iff two_ne_zero |>.mp h2)

theorem qf_smul (r : ℝ) (v : Pt) : qf (r • v) = r ^ 2 * qf v := by
  simp only [qf, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem continuous_qf : Continuous qf := by unfold qf; fun_prop

theorem abs_le_of_qf_le {v : Pt} {r : ℝ} (hr : 0 ≤ r) (h : qf v ≤ r ^ 2) :
    |v.1| ≤ r ∧ |v.2| ≤ r := by
  unfold qf at h
  constructor
  · exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg v.2]) hr |> fun h' => abs_le.mpr h'
  · exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg v.1]) hr |> fun h' => abs_le.mpr h'

theorem mem_ellipse_iff {A : Pt ≃ₗ[ℝ] Pt} {c p : Pt} {ρ : ℝ} :
    p ∈ ellipse A c ρ ↔ qf (A.symm (p - c)) ≤ ρ ^ 2 := by
  constructor
  · rintro ⟨v, hv, rfl⟩; simpa [qf] using hv
  · intro h; exact ⟨A.symm (p - c), h, by simp⟩

theorem ellipse_mono (A : Pt ≃ₗ[ℝ] Pt) (c : Pt) {ρ ρ' : ℝ} (h0 : 0 ≤ ρ) (h : ρ ≤ ρ') :
    ellipse A c ρ ⊆ ellipse A c ρ' := fun p hp => by
  rw [mem_ellipse_iff] at hp ⊢
  exact hp.trans (pow_le_pow_left₀ h0 h 2)

theorem continuous_linearEquiv (A : Pt ≃ₗ[ℝ] Pt) : Continuous A :=
  LinearMap.continuous_of_finiteDimensional (A : Pt →ₗ[ℝ] Pt)

/-- The ellipse is the image of a closed disk under a continuous map. -/
theorem isCompact_ellipse (A : Pt ≃ₗ[ℝ] Pt) (c : Pt) (ρ : ℝ) : IsCompact (ellipse A c ρ) := by
  have hdisk : IsCompact {v : Pt | qf v ≤ ρ ^ 2} := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le continuous_qf continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Pt)) (r := |ρ|)).subset fun v hv => ?_
    rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have := abs_le_of_qf_le (abs_nonneg ρ) (by rwa [sq_abs])
    exact max_le this.1 this.2
  have : ellipse A c ρ = (fun v => c + A v) '' {v : Pt | qf v ≤ ρ ^ 2} := by
    ext p
    simp only [ellipse, mem_image, mem_ofPred_eq]
    constructor <;> rintro ⟨v, hv, h⟩ <;> exact ⟨v, hv, h.symm⟩
  rw [this]
  exact hdisk.image (continuous_const.add (continuous_linearEquiv A))

theorem isBounded_ellipse (A : Pt ≃ₗ[ℝ] Pt) (c : Pt) (ρ : ℝ) :
    Bornology.IsBounded (ellipse A c ρ) :=
  (isCompact_ellipse A c ρ).isBounded

/-- The open ellipse `{p : |A⁻¹(p - c)| < ρ}`. -/
def openEllipse (A : Pt ≃ₗ[ℝ] Pt) (c : Pt) (ρ : ℝ) : Set Pt :=
  {p | qf (A.symm (p - c)) < ρ ^ 2}

theorem isOpen_openEllipse (A : Pt ≃ₗ[ℝ] Pt) (c : Pt) (ρ : ℝ) : IsOpen (openEllipse A c ρ) :=
  isOpen_lt (continuous_qf.comp ((continuous_linearEquiv A.symm).comp
    (continuous_id.sub continuous_const))) continuous_const

theorem openEllipse_subset (A : Pt ≃ₗ[ℝ] Pt) (c : Pt) (ρ : ℝ) :
    openEllipse A c ρ ⊆ ellipse A c ρ := fun _ hp => mem_ellipse_iff.mpr (le_of_lt hp)

theorem ellipse_subset_openEllipse (A : Pt ≃ₗ[ℝ] Pt) (c : Pt) {ρ ρ' : ℝ} (h0 : 0 ≤ ρ)
    (h : ρ < ρ') : ellipse A c ρ ⊆ openEllipse A c ρ' := fun p hp => by
  rw [mem_ellipse_iff] at hp
  exact hp.trans_lt (pow_lt_pow_left₀ h h0 two_ne_zero)

/-- Scaling the radius is the same as precomposing with a dilation. -/
theorem ellipse_scale (A : Pt ≃ₗ[ℝ] Pt) (c : Pt) {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    ellipse ((LinearEquiv.smulOfNeZero ℝ Pt r hr.ne').trans A) c ρ = ellipse A c (r * ρ) := by
  ext p
  simp only [ellipse, mem_ofPred_eq, LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨r • v, ?_, rfl⟩
    show qf (r • v) ≤ (r * ρ) ^ 2
    have : qf v ≤ ρ ^ 2 := hv
    rw [qf_smul, mul_pow]
    exact mul_le_mul_of_nonneg_left this (sq_nonneg r)
  · rintro ⟨w, hw, rfl⟩
    refine ⟨r⁻¹ • w, ?_, by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
    have h1 : qf w ≤ (r * ρ) ^ 2 := hw
    show qf (r⁻¹ • w) ≤ ρ ^ 2
    rw [qf_smul, inv_pow]
    rw [mul_pow] at h1
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith

/-- The disk `{p : x² + y² ≤ ρ²}`. -/
def disk (ρ : ℝ) : Set Pt := ellipse (LinearEquiv.refl ℝ Pt) 0 ρ

theorem mem_disk {p : Pt} {ρ : ℝ} : p ∈ disk ρ ↔ qf p ≤ ρ ^ 2 := by
  simp [disk, mem_ellipse_iff]

/-! ### Small positive numbers below a finite set -/

theorem exists_pos_lt_of_finite {S : Set ℝ} (hS : S.Finite) (hpos : ∀ y ∈ S, 0 < y) :
    ∃ δ > 0, ∀ y ∈ S, δ < y := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · have hne' : hS.toFinset.Nonempty := by simpa using hne
    set m := hS.toFinset.min' hne'
    have hm : m ∈ S := by simpa using hS.toFinset.min'_mem hne'
    refine ⟨m / 2, by linarith [hpos m hm], fun y hy => ?_⟩
    have : m ≤ y := hS.toFinset.min'_le y (by simpa using hy)
    linarith [hpos m hm]

/-! ### Counting measures: mass -/

namespace CountingMeasure

variable (ξ : CountingMeasure)

theorem mass_eq_sum {s : Set Pt} (hs : (s ∩ Function.support ξ.mult).Finite) :
    ξ.mass s = ∑ p ∈ hs.toFinset, ξ.mult p :=
  finsum_mem_eq_sum _ hs

/-- Monotonicity of mass (only the support matters). -/
theorem mass_le_mass {s t : Set Pt} (h : s ∩ Function.support ξ.mult ⊆ t)
    (ht : (t ∩ Function.support ξ.mult).Finite) : ξ.mass s ≤ ξ.mass t := by
  have hs : (s ∩ Function.support ξ.mult).Finite :=
    ht.subset fun x hx => ⟨h hx, hx.2⟩
  rw [mass_eq_sum ξ hs, mass_eq_sum ξ ht]
  refine Finset.sum_le_sum_of_subset fun x hx => ?_
  rw [Set.Finite.mem_toFinset] at hx ⊢
  exact ⟨h hx, hx.2⟩

theorem mass_mono {s t : Set Pt} (h : s ⊆ t) (ht : Bornology.IsBounded t) :
    ξ.mass s ≤ ξ.mass t :=
  ξ.mass_le_mass (fun _ hx => h hx.1) (ξ.locFin t ht)

theorem sum_le_mass (F : Finset Pt) {s : Set Pt} (hF : (F : Set Pt) ⊆ s)
    (hs : (s ∩ Function.support ξ.mult).Finite) : ∑ p ∈ F, ξ.mult p ≤ ξ.mass s := by
  rw [mass_eq_sum ξ hs, ← Finset.sum_filter_ne_zero]
  refine Finset.sum_le_sum_of_subset fun x hx => ?_
  rw [Finset.mem_filter] at hx
  rw [Set.Finite.mem_toFinset]
  exact ⟨hF hx.1, hx.2⟩

theorem card_le_sum (F : Finset Pt) (hF : ∀ p ∈ F, ξ.mult p ≠ 0) :
    F.card ≤ ∑ p ∈ F, ξ.mult p := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun p hp => Nat.one_le_iff_ne_zero.mpr (hF p hp)

theorem mass_singleton (p : Pt) : ξ.mass {p} = ξ.mult p := finsum_mem_singleton

theorem mass_eq_zero {s : Set Pt} (h : ∀ p ∈ s, ξ.mult p = 0) : ξ.mass s = 0 :=
  finsum_mem_of_eqOn_zero h

/-! ### Affine images -/

theorem isBounded_image_affineEquiv (B : Pt ≃ᵃ[ℝ] Pt) {s : Set Pt}
    (hs : Bornology.IsBounded s) : Bornology.IsBounded (B '' s) := by
  obtain ⟨r, hr⟩ := hs.subset_closedBall 0
  exact ((isCompact_closedBall (0 : Pt) r).image
    (AffineMap.continuous_of_finiteDimensional B.toAffineMap)).isBounded.subset (image_mono hr)

/-- The image `B_* ξ` of a counting measure under an invertible affine map. -/
noncomputable def map (B : Pt ≃ᵃ[ℝ] Pt) : CountingMeasure where
  mult q := ξ.mult (B.symm q)
  locFin s hs := by
    refine ((ξ.locFin _ (isBounded_image_affineEquiv B.symm hs)).image B).subset ?_
    rintro q ⟨hq, hq'⟩
    exact ⟨B.symm q, ⟨⟨q, hq, rfl⟩, hq'⟩, by simp⟩

@[simp] theorem map_mult (B : Pt ≃ᵃ[ℝ] Pt) (q : Pt) : (ξ.map B).mult q = ξ.mult (B.symm q) :=
  rfl

theorem mass_map (B : Pt ≃ᵃ[ℝ] Pt) (s : Set Pt) : (ξ.map B).mass s = ξ.mass (B.symm '' s) :=
  (finsum_mem_image B.symm.injective.injOn).symm

theorem support_map (B : Pt ≃ᵃ[ℝ] Pt) :
    Function.support (ξ.map B).mult = B '' Function.support ξ.mult := by
  ext q
  simp only [Function.mem_support, map_mult, mem_image]
  exact ⟨fun h => ⟨B.symm q, h, by simp⟩, by rintro ⟨p, hp, rfl⟩; simpa using hp⟩

theorem IsInfinite.map {ξ : CountingMeasure} (h : ξ.IsInfinite) (B : Pt ≃ᵃ[ℝ] Pt) :
    (ξ.map B).IsInfinite := by
  unfold IsInfinite
  rw [support_map]
  exact h.image B.injective.injOn

/-- Affine images of ellipses are ellipses. -/
theorem symm_image_ellipse (B : Pt ≃ᵃ[ℝ] Pt) (A : Pt ≃ₗ[ℝ] Pt) (c : Pt) (ρ : ℝ) :
    B.symm '' ellipse A c ρ = ellipse (A.trans B.symm.linear) (B.symm c) ρ := by
  have key : ∀ v, B.symm (c + A v) = B.symm c + B.symm.linear (A v) := by
    intro v
    have := B.symm.map_vadd c (A v)
    simpa [vadd_eq_add, add_comm] using this
  ext p
  simp only [ellipse, mem_image, mem_ofPred_eq, LinearEquiv.trans_apply]
  constructor
  · rintro ⟨q, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, key v⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨c + A v, ⟨v, hv, rfl⟩, key v⟩

/-- The doubling inequality is invariant under invertible affine maps. -/
theorem Doubling.map {ξ : CountingMeasure} {D : ℕ} (hD : ξ.Doubling D) (B : Pt ≃ᵃ[ℝ] Pt) :
    (ξ.map B).Doubling D := by
  intro A c
  rw [mass_map, mass_map, symm_image_ellipse, symm_image_ellipse]
  exact hD _ _

/-- The doubling inequality at an arbitrary radius. -/
theorem Doubling.radius {ξ : CountingMeasure} {D : ℕ} (hD : ξ.Doubling D) (A : Pt ≃ₗ[ℝ] Pt)
    (c : Pt) {r : ℝ} (hr : 0 < r) :
    ξ.mass (ellipse A c (2 * r)) ≤ D * (1 + ξ.mass (ellipse A c r)) := by
  have := hD ((LinearEquiv.smulOfNeZero ℝ Pt r hr.ne').trans A) c
  rwa [ellipse_scale A c hr, ellipse_scale A c hr, mul_one, mul_comm r 2] at this

end CountingMeasure

/-! ### Lines -/

/-- The `x`-axis. -/
def axis : Set Pt := {p | p.2 = 0}

theorem det_lineEquiv_ne_zero {p q : Pt} (h : p ≠ q) :
    (q - p).1 * (q - p).1 - -(q - p).2 * (q - p).2 ≠ 0 := by
  have h' := qf_pos (sub_ne_zero.mpr h.symm)
  simp only [qf] at h'
  exact ne_of_gt (by nlinarith)

/-- An affine equivalence sending `0 ↦ p` and `(1, 0) ↦ q`. -/
noncomputable def lineEquiv (p q : Pt) (h : p ≠ q) : Pt ≃ᵃ[ℝ] Pt :=
  (mat2Equiv (q - p).1 (-(q - p).2) (q - p).2 (q - p).1
    (det_lineEquiv_ne_zero h)).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ Pt p)

theorem lineEquiv_apply (p q : Pt) (h : p ≠ q) (v : Pt) :
    lineEquiv p q h v =
      p + ((q - p).1 * v.1 + -(q - p).2 * v.2, (q - p).2 * v.1 + (q - p).1 * v.2) := by
  simp [lineEquiv, vadd_eq_add]

theorem lineEquiv_image_axis (p q : Pt) (h : p ≠ q) :
    lineEquiv p q h '' axis = (line[ℝ, p, q] : Set Pt) := by
  ext x
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v.1, ?_⟩
    have hv2 : v.2 = 0 := hv
    rw [AffineMap.lineMap_apply, lineEquiv_apply, hv2, vsub_eq_sub, vadd_eq_add]
    ext <;> simp <;> ring
  · rintro ⟨r, rfl⟩
    refine ⟨(r, 0), rfl, ?_⟩
    rw [AffineMap.lineMap_apply, lineEquiv_apply, vsub_eq_sub, vadd_eq_add]
    ext <;> simp <;> ring

theorem sq_div_le_one {x a : ℝ} (ha : 0 < a) (h : (x / a) ^ 2 ≤ 1) : -a ≤ x ∧ x ≤ a := by
  rw [div_pow, div_le_one (by positivity)] at h
  exact abs_le_of_sq_le_sq' h ha.le

namespace CountingMeasure

variable (ξ : CountingMeasure)

/-- Uniformly bounded finite sub-sums give finiteness of the support and the mass bound. -/
theorem finite_and_mass_le {s : Set Pt} {D : ℕ}
    (h : ∀ F : Finset Pt, (F : Set Pt) ⊆ s ∩ Function.support ξ.mult → ∑ p ∈ F, ξ.mult p ≤ D) :
    (s ∩ Function.support ξ.mult).Finite ∧ ξ.mass s ≤ D := by
  have hfin : (s ∩ Function.support ξ.mult).Finite := by
    by_contra hinf
    obtain ⟨F, hF, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (D + 1)
    have h1 := ξ.card_le_sum F (fun p hp => (hF hp).2)
    have h2 := h F hF
    omega
  refine ⟨hfin, ?_⟩
  rw [ξ.mass_eq_sum hfin]
  exact h _ hfin.coe_toFinset.subset

/-- A finite counting measure satisfying (6.1) has total mass at most `D`. -/
theorem mass_le_of_finite {D : ℕ} (hD : ξ.Doubling D) (hfin : (Function.support ξ.mult).Finite)
    (s : Set Pt) : ξ.mass s ≤ D := by
  obtain ⟨R0, hR0⟩ := hfin.isBounded.subset_closedBall 0
  set R : ℝ := |R0| + 1 with hRdef
  have hR : 0 < R := by positivity
  have hbd : ∀ p ∈ Function.support ξ.mult, -R < p.1 ∧ p.1 < R ∧ -R < p.2 ∧ p.2 < R := by
    intro p hp
    have h1 := hR0 hp
    rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have h2 := le_abs_self R0
    have h3 := (le_max_left _ _).trans h1
    have h4 := (le_max_right _ _).trans h1
    rw [abs_le] at h3 h4
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hD' := hD.radius (LinearEquiv.refl ℝ Pt) ((5 * R, 0) : Pt) (r := 7 * R / 2) (by positivity)
  have hin : ξ.mass (ellipse (LinearEquiv.refl ℝ Pt) ((5 * R, 0) : Pt) (7 * R / 2)) = 0 := by
    apply mass_eq_zero
    intro p hp
    by_contra hne
    obtain ⟨h1, h2, h3, h4⟩ := hbd p hne
    rw [mem_ellipse_iff] at hp
    simp only [LinearEquiv.refl_symm, LinearEquiv.refl_apply, qf, Prod.fst_sub, Prod.snd_sub,
      sub_zero] at hp
    nlinarith [mul_pos (show 0 < R - p.1 by linarith) (show 0 < 9 * R - p.1 by linarith),
      sq_nonneg p.2]
  have hout : ξ.mass s ≤
      ξ.mass (ellipse (LinearEquiv.refl ℝ Pt) ((5 * R, 0) : Pt) (2 * (7 * R / 2))) := by
    refine ξ.mass_le_mass (fun p hp => ?_) (ξ.locFin _ (isBounded_ellipse _ _ _))
    obtain ⟨h1, h2, h3, h4⟩ := hbd p hp.2
    rw [mem_ellipse_iff]
    simp only [LinearEquiv.refl_symm, LinearEquiv.refl_apply, qf, Prod.fst_sub, Prod.snd_sub,
      sub_zero]
    nlinarith [mul_pos (show 0 < R + p.1 by linarith) (show 0 < 11 * R - p.1 by linarith),
      mul_pos (show 0 < R - p.2 by linarith) (show 0 < R + p.2 by linarith)]
  rw [hin] at hD'
  omega

/-- The `x`-axis carries mass at most `D` (paper, proof of Lemma 15). -/
theorem sum_axis_le {D : ℕ} (hD : ξ.Doubling D) (F : Finset Pt) (hF : (F : Set Pt) ⊆ axis) :
    ∑ p ∈ F, ξ.mult p ≤ D := by
  obtain ⟨R0, hR0⟩ := F.finite_toSet.isBounded.subset_closedBall 0
  set R : ℝ := |R0| + 1 with hRdef
  have hR : 0 < R := by positivity
  have hFR : ∀ p ∈ F, -R < p.1 ∧ p.1 < R := by
    intro p hp
    have h1 := hR0 hp
    rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have h2 := le_abs_self R0
    have h3 := (le_max_left _ _).trans h1
    rw [abs_le] at h3
    constructor <;> linarith
  have hS := ξ.locFin (Metric.closedBall (0 : Pt) (2 * R + 1)) Metric.isBounded_closedBall
  obtain ⟨δ, hδ, hδlt⟩ := exists_pos_lt_of_finite
    (S := (fun p : Pt => |p.2|) ''
      ((Metric.closedBall (0 : Pt) (2 * R + 1) ∩ Function.support ξ.mult) ∩ {p | p.2 ≠ 0}))
    ((hS.subset inter_subset_left).image _)
    (by rintro _ ⟨p, hp, rfl⟩; exact abs_pos.mpr hp.2)
  set ε : ℝ := min δ 1 / 3 with hεdef
  have hε : 0 < ε := by positivity
  have hεδ : ε ≤ δ / 3 := by have := min_le_left δ 1; rw [hεdef]; linarith
  have hε1 : ε ≤ 1 / 3 := by have := min_le_right δ 1; rw [hεdef]; linarith
  have h2R : (2 * R) ≠ 0 := by positivity
  set A := diagEquiv (2 * R) ε h2R hε.ne'
  have hin : ξ.mass (ellipse A ((0, 3 * ε / 2) : Pt) 1) = 0 := by
    apply mass_eq_zero
    intro p hp
    by_contra hne
    rw [mem_ellipse_iff] at hp
    simp only [A, diagEquiv_symm_apply, Prod.fst_sub, Prod.snd_sub, qf, sub_zero,
      one_pow] at hp
    have hu := sq_div_le_one (by positivity) (by nlinarith [sq_nonneg ((p.2 - 3 * ε / 2) / ε)] :
      (p.1 / (2 * R)) ^ 2 ≤ 1)
    have hv := sq_div_le_one hε (by nlinarith [sq_nonneg (p.1 / (2 * R))] :
      ((p.2 - 3 * ε / 2) / ε) ^ 2 ≤ 1)
    have hp2 : p.2 ≠ 0 := by intro h0; rw [h0] at hv; linarith [hv.2]
    have hmem : p ∈ (Metric.closedBall (0 : Pt) (2 * R + 1) ∩ Function.support ξ.mult) ∩
        {p | p.2 ≠ 0} := by
      refine ⟨⟨?_, hne⟩, hp2⟩
      rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
        (abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    have h1 : δ < |p.2| := hδlt _ ⟨p, hmem, rfl⟩
    rw [abs_of_pos (by linarith [hv.1])] at h1
    linarith [hv.2]
  have hout : ∑ p ∈ F, ξ.mult p ≤ ξ.mass (ellipse A ((0, 3 * ε / 2) : Pt) 2) := by
    refine ξ.sum_le_mass F (fun p hp => ?_) (ξ.locFin _ (isBounded_ellipse _ _ _))
    have hp2 : p.2 = 0 := hF hp
    obtain ⟨h1, h2⟩ := hFR p hp
    rw [mem_ellipse_iff]
    simp only [A, diagEquiv_symm_apply, Prod.fst_sub, Prod.snd_sub, qf, sub_zero, hp2]
    have e1 : (0 - 3 * ε / 2) / ε = -3 / 2 := by field_simp; ring
    have e2 : (p.1 / (2 * R)) ^ 2 ≤ 1 / 4 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      nlinarith [mul_pos (show 0 < R - p.1 by linarith) (show 0 < R + p.1 by linarith)]
    rw [e1]
    nlinarith
  have := hD A ((0, 3 * ε / 2) : Pt)
  rw [hin] at this
  omega

/-- Every line has finite support and mass at most `D` (paper, proof of Lemma 15). -/
theorem line_finite_and_mass_le {D : ℕ} (hD : ξ.Doubling D) {p q : Pt} (h : p ≠ q) :
    ((line[ℝ, p, q] : Set Pt) ∩ Function.support ξ.mult).Finite ∧
      ξ.mass (line[ℝ, p, q] : Set Pt) ≤ D := by
  apply ξ.finite_and_mass_le
  intro F hF
  set C := lineEquiv p q h
  have key := (ξ.map C.symm).sum_axis_le (hD.map C.symm) (F.image C.symm) (by
    intro y hy
    rw [Finset.coe_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hx' := (hF hx).1
    rw [← lineEquiv_image_axis p q h] at hx'
    obtain ⟨v, hv, rfl⟩ := hx'
    simpa [C] using hv)
  rw [Finset.sum_image (fun x _ y _ hxy => C.symm.injective hxy)] at key
  simpa using key

/-- A small ellipse about `c` meets the support at most in `c`. -/
theorem exists_small_ellipse (A : Pt ≃ₗ[ℝ] Pt) (c : Pt) :
    ∃ r > 0, r ≤ 1 ∧ ellipse A c r ∩ Function.support ξ.mult ⊆ {c} := by
  have hS := ξ.locFin _ (isBounded_ellipse A c 1)
  obtain ⟨δ, hδ, hδlt⟩ := exists_pos_lt_of_finite
    (S := (fun p => qf (A.symm (p - c))) '' ((ellipse A c 1 ∩ Function.support ξ.mult) \ {c}))
    ((hS.sdiff (t := {c})).image _)
    (by
      rintro _ ⟨p, hp, rfl⟩
      exact qf_pos ((LinearEquiv.map_ne_zero_iff A.symm).mpr (sub_ne_zero.mpr hp.2)))
  have hm1 := min_le_left δ 1
  have hm2 := min_le_right δ 1
  have hm0 : 0 < min δ 1 := lt_min hδ one_pos
  refine ⟨min δ 1 / 2, by positivity, by linarith, fun p hp => ?_⟩
  by_contra hpc
  have hp1 : p ∈ ellipse A c 1 := ellipse_mono A c (by positivity) (by linarith) hp.1
  have h1 := hδlt _ ⟨p, ⟨⟨hp1, hp.2⟩, hpc⟩, rfl⟩
  have h2 := mem_ellipse_iff.mp hp.1
  nlinarith

/-- Normalization by the `T`-th point: some dyadic radius `a` has
`ξ(E_{a/2}) < T ≤ ξ(E_a)`. -/
theorem exists_radius (hinf : ξ.IsInfinite) (A : Pt ≃ₗ[ℝ] Pt) (c : Pt) {T : ℕ}
    (hT : ξ.mult c < T) :
    ∃ a > 0, ξ.mass (ellipse A c (a / 2)) < T ∧ T ≤ ξ.mass (ellipse A c a) := by
  let f : ℤ → ℕ := fun k => ξ.mass (ellipse A c ((2 : ℝ) ^ k))
  have hmono : ∀ j k : ℤ, j ≤ k → f j ≤ f k := fun j k hjk =>
    ξ.mass_mono (ellipse_mono A c (by positivity) (zpow_le_zpow_right₀ one_le_two hjk))
      (isBounded_ellipse _ _ _)
  obtain ⟨r, hr, -, hsub⟩ := ξ.exists_small_ellipse A c
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (show (1 / 2 : ℝ) < 1 by norm_num)
  have hsmall : f (-(n : ℤ)) < T := by
    have e : (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2) ^ n := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    calc f (-(n : ℤ)) ≤ ξ.mass {c} :=
          ξ.mass_le_mass (fun p hp => hsub ⟨ellipse_mono A c (by positivity)
            (by rw [e]; exact hn.le) hp.1, hp.2⟩) (Set.toFinite _)
      _ = ξ.mult c := ξ.mass_singleton c
      _ < T := hT
  obtain ⟨F, hF, hcard⟩ := hinf.exists_subset_card_eq T
  set ρ : ℝ := 1 + ∑ p ∈ F, qf (A.symm (p - c)) with hρ
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ρ (show (1 : ℝ) < 2 by norm_num)
  have hlarge : T ≤ f N := by
    calc T = F.card := hcard.symm
      _ ≤ ∑ p ∈ F, ξ.mult p := ξ.card_le_sum F (fun p hp => hF hp)
      _ ≤ f N := ξ.sum_le_mass F (fun p hp => ?_) (ξ.locFin _ (isBounded_ellipse _ _ _))
    rw [mem_ellipse_iff, zpow_natCast]
    have h1 : qf (A.symm (p - c)) ≤ ∑ p ∈ F, qf (A.symm (p - c)) :=
      Finset.single_le_sum (fun p _ => qf_nonneg (A.symm (p - c))) hp
    have h3 : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
    nlinarith
  obtain ⟨k, hk, hkmin⟩ := Int.exists_least_of_bdd (P := fun k => T ≤ f k)
    ⟨-(n : ℤ), fun z hz => by
      by_contra hlt
      have := hmono z (-(n : ℤ)) (not_le.mp hlt).le
      omega⟩ ⟨N, hlarge⟩
  refine ⟨2 ^ k, by positivity, ?_, hk⟩
  have hk1 : ¬ T ≤ f (k - 1) := fun h => by have := hkmin _ h; omega
  have e : (2 : ℝ) ^ k / 2 = 2 ^ (k - 1) := by rw [zpow_sub_one₀ two_ne_zero, div_eq_mul_inv]
  rw [e]
  exact not_le.mp hk1

/-- Iterating (6.1) on successive doubles. -/
def iterBound (D b : ℕ) : ℕ → ℕ
  | 0 => b
  | j + 1 => D * (1 + iterBound D b j)

theorem Doubling.mass_le_iterBound {ξ : CountingMeasure} {D b : ℕ} (hD : ξ.Doubling D)
    (A : Pt ≃ₗ[ℝ] Pt) (c : Pt) {r : ℝ} (hr : 0 < r) (hb : ξ.mass (ellipse A c r) ≤ b) (j : ℕ) :
    ξ.mass (ellipse A c (2 ^ j * r)) ≤ iterBound D b j := by
  induction j with
  | zero => simpa [iterBound] using hb
  | succ j ih =>
    have := hD.radius A c (r := 2 ^ j * r) (by positivity)
    rw [show 2 * (2 ^ j * r) = 2 ^ (j + 1) * r by ring] at this
    simp only [iterBound]
    calc _ ≤ D * (1 + ξ.mass (ellipse A c (2 ^ j * r))) := this
      _ ≤ D * (1 + iterBound D b j) := by gcongr

end CountingMeasure

end BLBC
