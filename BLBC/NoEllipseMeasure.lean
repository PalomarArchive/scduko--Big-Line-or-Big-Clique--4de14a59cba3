/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.CountingLimit

@[expose] public section

/-!
# Lemma 15 (no ellipse measure)

Paper reference: §7, Lemma 15 (`lem:no-ellipse-measure`).

> For any fixed `D < ∞` there is no infinite locally finite counting measure on `ℝ²` satisfying
> `ξ(2E) ≤ D (1 + ξ(E))` for all ellipses `E`.

**Proof (following the paper).**
1. (6.1) is invariant under invertible affine maps (`Doubling.map`) and passes to vague limits
   (`counting_limit_doubling`, Lemma 13).
2. Every line has mass at most `D` (`axis_finite_and_mass_le`).
3. Choose `ξ` and a line of largest possible mass `m` among all infinite measures satisfying (6.1)
   (`exists_max_line`), and move the line to the `x`-axis.
4. Fix `T = D + 1`. For `n ∈ ℕ` contract by `(x, y) ↦ (x / (n+1), y)` and rescale by `aₙ`, the
   dyadic radius at which the `T`-th point appears (`exists_radii`). The rescaled measures
   satisfy (6.1), have mass `< T` on the disk of radius `1/2` and `≥ T` on the unit disk, hence
   uniform bounds on balls.
5. `(n+1) aₙ → ∞` (`tendsto_scale`): otherwise a thin rectangle along the axis would contain `T`
   points, but near the axis there are only axis points, of total mass `m ≤ D < T`.
6. A vague limit `η` (Lemma 13, `counting_limit_exists`) satisfies (6.1), is infinite (by the
   compact-set bound it has mass `≥ T > D` on the unit disk), and has `η({0}) ≥ m` since the
   axis points all tend to the origin. A second support point `q` gives a line through `0` and
   `q` of mass `≥ m + 1`, contradicting maximality (`no_max_line`).
-/

open Set Filter Topology

namespace BLBC

namespace CountingMeasure

theorem mem_symm_image (B : Pt ≃ᵃ[ℝ] Pt) {s : Set Pt} {p : Pt} : p ∈ B.symm '' s ↔ B p ∈ s := by
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro h; exact ⟨B p, h, by simp⟩

/-- The contraction-rescaling used in Lemma 15, in coordinates: `K(x, y) = (x/(s a), y/a)` maps
the ellipse `(x/s)² + y² ≤ (a ρ)²` onto the disk of radius `ρ`. -/
theorem qf_scale_iff (s a ρ : ℝ) (hs : 0 < s) (ha : 0 < a) (p : Pt) :
    qf ((diagEquiv (s * a) a (by positivity) ha.ne').symm p) ≤ ρ ^ 2 ↔
      qf ((diagEquiv s 1 hs.ne' one_ne_zero).symm p) ≤ (a * ρ) ^ 2 := by
  simp only [diagEquiv_symm_apply, qf, div_one]
  have e : (p.1 / (s * a)) ^ 2 + (p.2 / a) ^ 2 = ((p.1 / s) ^ 2 + p.2 ^ 2) / a ^ 2 := by
    field_simp
  rw [e, div_le_iff₀ (by positivity), mul_pow]
  constructor <;> intro h <;> linarith

/-- The axis has finite support and mass at most `D`. -/
theorem axis_finite_and_mass_le (ξ : CountingMeasure) {D : ℕ} (hD : ξ.Doubling D) :
    (axis ∩ Function.support ξ.mult).Finite ∧ ξ.mass axis ≤ D :=
  ξ.finite_and_mass_le fun F hF => ξ.sum_axis_le hD F fun _ hx => (hF hx).1

/-- Step 3: a measure and a line of largest possible mass, moved to the `x`-axis. -/
theorem exists_max_line {D : ℕ} (ξ₀ : CountingMeasure) (hinf₀ : ξ₀.IsInfinite)
    (hD₀ : ξ₀.Doubling D) :
    ∃ ξ : CountingMeasure, ξ.IsInfinite ∧ ξ.Doubling D ∧
      ∀ η : CountingMeasure, η.IsInfinite → η.Doubling D → ∀ p q : Pt, p ≠ q →
        η.mass (line[ℝ, p, q] : Set Pt) ≤ ξ.mass axis := by
  set LM : Set ℕ := {m | ∃ ξ : CountingMeasure, ξ.IsInfinite ∧ ξ.Doubling D ∧
    ∃ p q : Pt, p ≠ q ∧ ξ.mass (line[ℝ, p, q] : Set Pt) = m} with hLM
  have hne : LM.Nonempty := by
    refine ⟨_, ξ₀, hinf₀, hD₀, (0 : Pt), ((1, 0) : Pt), ?_, rfl⟩
    intro h
    have := congrArg Prod.fst h
    simp at this
  have hbdd : BddAbove LM := by
    refine ⟨D, ?_⟩
    rintro m ⟨ξ, -, hD, p, q, hpq, rfl⟩
    exact (ξ.line_finite_and_mass_le hD hpq).2
  obtain ⟨ξ, hinf, hD, p, q, hpq, hm⟩ := Nat.sSup_mem hne hbdd
  set C := lineEquiv p q hpq
  refine ⟨ξ.map C.symm, hinf.map _, hD.map _, fun η hηinf hηD p' q' hpq' => ?_⟩
  have h1 : (ξ.map C.symm).mass axis = sSup LM := by
    have hCC : C.symm.symm = C := AffineEquiv.ext fun _ => rfl
    rw [mass_map, hCC, lineEquiv_image_axis, hm]
  rw [h1]
  exact le_csSup hbdd ⟨η, hηinf, hηD, p', q', hpq', rfl⟩

/-- Step 4: `T` points appear at a positive dyadic radius in every contraction. -/
theorem exists_radii (ξ : CountingMeasure) (hinf : ξ.IsInfinite) {T : ℕ} (hT : ξ.mult 0 < T) :
    ∃ a : ℕ → ℝ, ∀ n : ℕ, 0 < a n ∧
      ξ.mass (ellipse (diagEquiv ((n : ℝ) + 1) 1 (by positivity) one_ne_zero) 0 (a n / 2)) < T ∧
      T ≤ ξ.mass (ellipse (diagEquiv ((n : ℝ) + 1) 1 (by positivity) one_ne_zero) 0 (a n)) := by
  have := fun n : ℕ => ξ.exists_radius hinf
    (diagEquiv ((n : ℝ) + 1) 1 (by positivity) one_ne_zero) 0 hT
  choose a ha h1 h2 using this
  exact ⟨a, fun n => ⟨ha n, h1 n, h2 n⟩⟩

/-- Step 5: if the axis carries mass `< T`, then `(n+1) aₙ → ∞`. -/
theorem tendsto_scale (ξ : CountingMeasure) {T : ℕ} (a : ℕ → ℝ) (hpos : ∀ n, 0 < a n)
    (hlarge : ∀ n : ℕ,
      T ≤ ξ.mass (ellipse (diagEquiv ((n : ℝ) + 1) 1 (by positivity) one_ne_zero) 0 (a n)))
    (hfin : (axis ∩ Function.support ξ.mult).Finite) (haxis : ξ.mass axis < T)
    (C : ℝ) (hC : 0 < C) : ∀ᶠ n : ℕ in atTop, C < ((n : ℝ) + 1) * a n := by
  have hS := ξ.locFin (Metric.closedBall (0 : Pt) C) Metric.isBounded_closedBall
  obtain ⟨δ, hδ, hδlt⟩ := exists_pos_lt_of_finite
    (S := (fun p : Pt => |p.2|) ''
      ((Metric.closedBall (0 : Pt) C ∩ Function.support ξ.mult) ∩ {p | p.2 ≠ 0}))
    ((hS.subset inter_subset_left).image _)
    (by rintro _ ⟨p, hp, rfl⟩; exact abs_pos.mpr hp.2)
  obtain ⟨N, hN⟩ := exists_nat_gt (C / δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  by_contra hle
  rw [not_lt] at hle
  set s : ℝ := (n : ℝ) + 1 with hsdef
  have hs : 1 ≤ s := by rw [hsdef]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hs0 : 0 < s := by linarith
  have hNs : C / δ < s := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsδ : C / s < δ := by
    rw [div_lt_iff₀ hs0]
    rw [div_lt_iff₀ hδ] at hNs
    linarith
  have hsub : ellipse (diagEquiv s 1 hs0.ne' one_ne_zero) 0 (a n) ∩ Function.support ξ.mult ⊆
      axis := by
    rintro p ⟨hp, hpsupp⟩
    by_contra hp2
    have hp2' : p.2 ≠ 0 := hp2
    rw [mem_ellipse_iff] at hp
    simp only [diagEquiv_symm_apply, qf, sub_zero, div_one] at hp
    have ha0 : 0 ≤ a n := (hpos n).le
    have h1 := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg p.2] : (p.1 / s) ^ 2 ≤ a n ^ 2) ha0
    have h2 := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (p.1 / s)] : p.2 ^ 2 ≤ a n ^ 2) ha0
    have h1' : -(s * a n) ≤ p.1 ∧ p.1 ≤ s * a n := by
      constructor
      · have := h1.1; rw [le_div_iff₀ hs0] at this; linarith
      · have := h1.2; rw [div_le_iff₀ hs0] at this; linarith
    have han : a n ≤ C / s := by rw [le_div_iff₀ hs0]; linarith
    have hCs : C / s ≤ C := div_le_self hC.le hs
    have hmem : p ∈ (Metric.closedBall (0 : Pt) C ∩ Function.support ξ.mult) ∩
        {p | p.2 ≠ 0} := by
      refine ⟨⟨?_, hpsupp⟩, hp2'⟩
      rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (abs_le.mpr ⟨by linarith [h1'.1], by linarith [h1'.2]⟩)
        (abs_le.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩)
    have h3 : δ < |p.2| := hδlt _ ⟨p, hmem, rfl⟩
    have h4 : |p.2| ≤ a n := abs_le.mpr h2
    linarith
  have h5 := ξ.mass_le_mass hsub hfin
  have h6 : T ≤ ξ.mass (ellipse (diagEquiv s 1 hs0.ne' one_ne_zero) 0 (a n)) := hlarge n
  omega

/-- Step 6: no measure realizes a line of maximal mass. -/
theorem no_max_line {D : ℕ} (ξ : CountingMeasure) (hinf : ξ.IsInfinite) (hD : ξ.Doubling D)
    (hmax : ∀ η : CountingMeasure, η.IsInfinite → η.Doubling D → ∀ p q : Pt, p ≠ q →
      η.mass (line[ℝ, p, q] : Set Pt) ≤ ξ.mass axis) : False := by
  set m := ξ.mass axis with hm
  obtain ⟨hfin, hmD⟩ := ξ.axis_finite_and_mass_le hD
  set T := D + 1 with hT
  have hT0 : ξ.mult 0 < T := by
    have : ξ.mass {0} ≤ m :=
      ξ.mass_le_mass (fun p hp => by rw [hp.1]; rfl) hfin
    rw [mass_singleton] at this
    omega
  obtain ⟨a, ha⟩ := ξ.exists_radii hinf hT0
  have hs : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  -- the rescaled measures
  let K : ℕ → Pt ≃ᵃ[ℝ] Pt := fun n =>
    (diagEquiv (((n : ℝ) + 1) * a n) (a n) (by have := (ha n).1; positivity)
      (ha n).1.ne').symm.toAffineEquiv
  let ξn : ℕ → CountingMeasure := fun n => ξ.map (K n)
  have hdisk : ∀ n ρ, (ξn n).mass (disk ρ) =
      ξ.mass (ellipse (diagEquiv ((n : ℝ) + 1) 1 (by positivity) one_ne_zero) 0 (a n * ρ)) := by
    intro n ρ
    simp only [ξn]
    rw [mass_map]
    congr 1
    ext p
    rw [mem_symm_image, mem_disk, mem_ellipse_iff, sub_zero, LinearEquiv.coe_toAffineEquiv]
    exact qf_scale_iff _ _ _ (hs n) (ha n).1 p
  have hξnD : ∀ n, (ξn n).Doubling D := fun n => hD.map (K n)
  -- uniform bounds on balls
  have hclosed : ∀ j : ℕ, Metric.closedBall (0 : Pt) (j + 1) ⊆ disk (2 ^ (j + 2) * (1 / 2)) := by
    intro j p hp
    rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hp
    have h1 := abs_le.mp ((le_max_left _ _).trans hp)
    have h2 := abs_le.mp ((le_max_right _ _).trans hp)
    have hj : (j : ℝ) + 1 ≤ 2 ^ j := by
      have : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
      exact_mod_cast this
    have e : (2 : ℝ) ^ (j + 2) * (1 / 2) = 2 * 2 ^ j := by ring
    rw [mem_disk, e]
    unfold qf
    have hp1 : p.1 ^ 2 ≤ (2 ^ j) ^ 2 := by nlinarith
    have hp2 : p.2 ^ 2 ≤ (2 ^ j) ^ 2 := by nlinarith
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) j]
  have hB : ∀ n (j : ℕ), (ξn n).mass (Metric.closedBall (0 : Pt) (j + 1)) ≤
      iterBound D D (j + 2) := by
    intro n j
    have hb : (ξn n).mass (ellipse (LinearEquiv.refl ℝ Pt) 0 (1 / 2)) ≤ D := by
      have := (ha n).2.1
      rw [← mul_one_div, ← hdisk] at this
      exact Nat.lt_succ_iff.mp this
    exact ((ξn n).mass_mono (hclosed j) (isBounded_ellipse _ _ _)).trans
      ((hξnD n).mass_le_iterBound _ _ (by norm_num) hb (j + 2))
  have hbd : ∀ K : Set Pt, IsCompact K → ∃ B : ℕ, ∀ n, (ξn n).mass K ≤ B := by
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine ⟨iterBound D D (⌈R⌉₊ + 2), fun n => le_trans ?_ (hB n ⌈R⌉₊)⟩
    refine (ξn n).mass_mono (hR.trans (Metric.closedBall_subset_closedBall ?_))
      Metric.isBounded_closedBall
    linarith [Nat.le_ceil R]
  -- the vague limit (Lemma 13)
  obtain ⟨φ, η, hφ, hv⟩ := counting_limit_exists ξn hbd
  have hηD : η.Doubling D :=
    counting_limit_doubling hv (EventuallyDoubling.of_forall fun n => hξnD (φ n))
  have hK : ∀ K, IsCompact K → ∀ᶠ n in atTop, (ξn (φ n)).mass K ≤ η.mass K := fun K hK =>
    hv.mass_le_of_isCompact hK
  have hT1 : T ≤ η.mass (disk 1) := by
    obtain ⟨n, hn⟩ := (hK (disk 1) (isCompact_ellipse _ _ _)).exists
    refine le_trans ?_ hn
    rw [hdisk, mul_one]
    exact (ha (φ n)).2.2
  have hηinf : η.IsInfinite := by
    by_contra h
    have := η.mass_le_of_finite hηD (Set.not_infinite.mp h) (disk 1)
    omega
  -- the axis points tend to the origin
  obtain ⟨r, hr, -, hsub⟩ := η.exists_small_ellipse (LinearEquiv.refl ℝ Pt) 0
  have hev : ∀ᶠ n : ℕ in atTop, m ≤ (ξn n).mass (disk r) := by
    set F := hfin.toFinset
    set C : ℝ := (∑ x ∈ F, |x.1|) / r + 1
    have hC : 0 < C := by positivity
    filter_upwards [ξ.tendsto_scale a (fun n => (ha n).1) (fun n => (ha n).2.2) hfin (by omega)
      C hC] with n hn
    rw [hdisk, hm, ξ.mass_eq_sum hfin]
    refine ξ.sum_le_mass F (fun x hx => ?_) (ξ.locFin _ (isBounded_ellipse _ _ _))
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hx
    have hx2 : x.2 = 0 := hx.1
    rw [mem_ellipse_iff, sub_zero]
    simp only [diagEquiv_symm_apply, qf, div_one, hx2]
    have hxF : |x.1| ≤ ∑ x ∈ F, |x.1| :=
      Finset.single_le_sum (f := fun x : Pt => |x.1|) (fun _ _ => abs_nonneg _)
        (by rw [Set.Finite.mem_toFinset]; exact hx)
    have hCr : (∑ x ∈ F, |x.1|) < C * r := by
      have : C * r = (∑ x ∈ F, |x.1|) + r := by
        simp only [C]; rw [add_mul, div_mul_cancel₀ _ hr.ne', one_mul]
      linarith
    have h1 : |x.1| / ((n : ℝ) + 1) ≤ a n * r := by
      rw [div_le_iff₀ (hs n)]
      nlinarith
    have h2 : (x.1 / ((n : ℝ) + 1)) ^ 2 ≤ (a n * r) ^ 2 := by
      rw [← sq_abs, abs_div, abs_of_pos (hs n)]
      exact pow_le_pow_left₀ (by positivity) h1 2
    linarith
  have hm0 : m ≤ η.mult 0 := by
    obtain ⟨n, hn1, hn2⟩ := ((hφ.tendsto_atTop.eventually hev).and
      (hK _ (isCompact_ellipse (LinearEquiv.refl ℝ Pt) 0 r))).exists
    have : η.mass (disk r) ≤ η.mass {0} :=
      η.mass_le_mass hsub (Set.toFinite _)
    rw [mass_singleton] at this
    have hn2' : (ξn (φ n)).mass (disk r) ≤ η.mass (disk r) := hn2
    omega
  -- a second support point gives a heavier line
  obtain ⟨q, hq, hq0⟩ := (hηinf.sdiff (Set.finite_singleton (0 : Pt))).nonempty
  have hq0' : (0 : Pt) ≠ q := fun h => hq0 h.symm
  have hline := η.line_finite_and_mass_le hηD hq0'
  have hsum : η.mult 0 + η.mult q ≤ η.mass (line[ℝ, (0 : Pt), q] : Set Pt) := by
    rw [← Finset.sum_pair hq0']
    refine η.sum_le_mass _ ?_ hline.1
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact left_mem_affineSpan_pair ℝ _ _
    · exact right_mem_affineSpan_pair ℝ _ _
  have hmax' := hmax η hηinf hηD 0 q hq0'
  have hq1 : 1 ≤ η.mult q := Nat.one_le_iff_ne_zero.mpr hq
  omega

end CountingMeasure

open CountingMeasure

/-- **Lemma 15** (no ellipse measure). For no `D` is there an infinite locally finite counting
measure on `ℝ²` with `ξ(2E) ≤ D (1 + ξ(E))` for all ellipses `E`. -/
theorem no_ellipse_measure (D : ℕ) (ξ : CountingMeasure) (hinf : ξ.IsInfinite) :
    ¬ ξ.Doubling D := by
  intro hD
  obtain ⟨ξ', hinf', hD', hmax⟩ := exists_max_line ξ hinf hD
  exact no_max_line ξ' hinf' hD' hmax

end BLBC
