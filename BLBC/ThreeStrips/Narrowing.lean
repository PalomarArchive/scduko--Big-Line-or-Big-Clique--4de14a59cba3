/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.ThreeStrips.Config

@[expose] public section

/-!
# Proposition 8 (three strips): the finite contradiction

Paper reference: §4, proof of Proposition 8.

The numerical outcome of the limit argument at one large configuration: clusters of the weighted
heights around finitely many centers `Sᵢ`, a small remainder, and the extremality bounds for
subclasses. With the concentration inequality (`concentration`) this produces a triple of
clusters containing more than a `(1 - δ)` fraction of every `Aᵢ`, and then a common line of half
the width (`narrow_line`), contradicting the choice of `H` (`finite_contradiction`).
-/

open Set

namespace BLBC

open scoped Classical

namespace ThreeStrips


/-! ### Clusters -/

/-- Points of `A` with height within `τ` of `a`. -/
noncomputable def clus (A : Finset Pt) (Y : Pt → ℝ) (τ a : ℝ) : Finset Pt :=
  A.filter (fun p => |Y p - a| < τ)

/-- Points of `A` with bounded height outside all clusters around `S`. -/
noncomputable def remd (A : Finset Pt) (Y : Pt → ℝ) (S : Finset ℝ) (τ R : ℝ) : Finset Pt :=
  A.filter (fun p => |Y p| ≤ R ∧ ∀ a ∈ S, τ ≤ |Y p - a|)

/-- Points of `A` with large height. -/
noncomputable def farp (A : Finset Pt) (Y : Pt → ℝ) (R : ℝ) : Finset Pt :=
  A.filter (fun p => R < |Y p|)

theorem clus_subset (A : Finset Pt) (Y : Pt → ℝ) (τ a : ℝ) : clus A Y τ a ⊆ A :=
  Finset.filter_subset _ _

theorem trich_point (A : Finset Pt) (Y : Pt → ℝ) (S : Finset ℝ) (τ R : ℝ) {p : Pt}
    (hp : p ∈ A) : (∃ a ∈ S, |Y p - a| < τ) ∨ p ∈ remd A Y S τ R ∨ p ∈ farp A Y R := by
  by_cases hf : R < |Y p|
  · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hp, hf⟩))
  by_cases hc : ∃ a ∈ S, |Y p - a| < τ
  · exact Or.inl hc
  push Not at hf hc
  exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hp, hf, hc⟩))

/-- Clusters around separated centers and the far points are disjoint subsets of `A`. -/
theorem sum_clus_le (A : Finset Pt) (Y : Pt → ℝ) (S : Finset ℝ) (τ R : ℝ)
    (hgap : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2 * τ ≤ |a - b|) (hSR : ∀ a ∈ S, |a| + τ ≤ R) :
    ∑ a ∈ S, ((clus A Y τ a).card : ℝ) + (farp A Y R).card ≤ A.card := by
  have hdisj : (S : Set ℝ).PairwiseDisjoint (clus A Y τ) := by
    intro a ha b hb hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpa hpb
    have h1 := (Finset.mem_filter.mp hpa).2
    have h2 := (Finset.mem_filter.mp hpb).2
    have := hgap a ha b hb hab
    have : |a - b| < 2 * τ := by
      calc |a - b| = |(Y p - b) - (Y p - a)| := by ring_nf
        _ ≤ |Y p - b| + |Y p - a| := abs_sub _ _
        _ < 2 * τ := by linarith
    linarith
  have hcard := Finset.card_biUnion hdisj
  have hdisj2 : Disjoint (S.biUnion (clus A Y τ)) (farp A Y R) := by
    rw [Finset.disjoint_left]
    intro p hp hpf
    obtain ⟨a, ha, hpa⟩ := Finset.mem_biUnion.mp hp
    have h1 := (Finset.mem_filter.mp hpa).2
    have h2 := (Finset.mem_filter.mp hpf).2
    have := hSR a ha
    have : |Y p| < |a| + τ := by
      calc |Y p| = |(Y p - a) + a| := by ring_nf
        _ ≤ |Y p - a| + |a| := abs_add_le _ _
        _ < |a| + τ := by linarith
    linarith
  have hsub : S.biUnion (clus A Y τ) ∪ farp A Y R ⊆ A := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨a, _, hpa⟩ := Finset.mem_biUnion.mp hp
      exact clus_subset A Y τ a hpa
    · exact Finset.filter_subset _ _ hp
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj2, hcard] at this
  exact_mod_cast this

/-! ### Two consequences of (4.4) -/

theorem abs_mul_le_of {κ y K B : ℝ} (hκ : |κ| ≤ K) (hy : |y| ≤ B) : |κ * y| ≤ K * B := by
  rw [abs_mul]
  exact mul_le_mul hκ hy (abs_nonneg _) ((abs_nonneg _).trans hκ)

/-- Heights near three cluster centers force the centers to have a small sum. -/
theorem sum_small_of_clusters {y0 y1 y2 a b d κ0 κ1 κ2 τ η Smax : ℝ}
    (hk0 : |κ0 - 1| ≤ 2 * η) (hk1 : |κ1 - 1| ≤ 2 * η) (hk2 : |κ2 - 1| ≤ 2 * η)
    (hrel : κ0 * y0 + κ1 * y1 + κ2 * y2 = 0) (h0 : |y0 - a| < τ) (h1 : |y1 - b| < τ)
    (h2 : |y2 - d| < τ) (ha : |a| ≤ Smax) (hb : |b| ≤ Smax) (hd : |d| ≤ Smax)
    (hη : 6 * η * (Smax + τ) ≤ τ) : |a + b + d| < 4 * τ := by
  have hy0 : |y0| ≤ Smax + τ := by
    have := abs_sub_abs_le_abs_sub y0 a; linarith
  have hy1 : |y1| ≤ Smax + τ := by
    have := abs_sub_abs_le_abs_sub y1 b; linarith
  have hy2 : |y2| ≤ Smax + τ := by
    have := abs_sub_abs_le_abs_sub y2 d; linarith
  have e0 := abs_mul_le_of (abs_sub_comm κ0 1 ▸ hk0) hy0
  have e1 := abs_mul_le_of (abs_sub_comm κ1 1 ▸ hk1) hy1
  have e2 := abs_mul_le_of (abs_sub_comm κ2 1 ▸ hk2) hy2
  have hsum : a + b + d = (a - y0) + (b - y1) + (d - y2) +
      ((1 - κ0) * y0 + (1 - κ1) * y1 + (1 - κ2) * y2) := by linear_combination hrel
  rw [hsum]
  have t1 := abs_add_three (a - y0) (b - y1) (d - y2)
  have t2 := abs_add_three ((1 - κ0) * y0) ((1 - κ1) * y1) ((1 - κ2) * y2)
  have t3 := abs_add_le ((a - y0) + (b - y1) + (d - y2))
    ((1 - κ0) * y0 + (1 - κ1) * y1 + (1 - κ2) * y2)
  rw [abs_sub_comm a, abs_sub_comm b, abs_sub_comm d] at t1
  linarith

/-- A height cannot be large while the other two lie in clusters. -/
theorem abs_le_of_two_clusters {y0 y1 y2 b d κ0 κ1 κ2 τ η Smax R : ℝ}
    (hk0 : |κ0 - 1| ≤ 2 * η) (hk1 : |κ1 - 1| ≤ 2 * η) (hk2 : |κ2 - 1| ≤ 2 * η)
    (hrel : κ0 * y0 + κ1 * y1 + κ2 * y2 = 0) (h1 : |y1 - b| < τ) (h2 : |y2 - d| < τ)
    (hb : |b| ≤ Smax) (hd : |d| ≤ Smax) (hη : η ≤ 1 / 8) (hR : 6 * (Smax + τ) ≤ R)
    (hτ : 0 < τ) (hS : 0 ≤ Smax) : |y0| ≤ R := by
  have hy1 : |y1| ≤ Smax + τ := by
    have := abs_sub_abs_le_abs_sub y1 b; linarith
  have hy2 : |y2| ≤ Smax + τ := by
    have := abs_sub_abs_le_abs_sub y2 d; linarith
  have hκ1 : |κ1| ≤ 5 / 4 := by
    have := abs_sub_abs_le_abs_sub κ1 1; rw [abs_one] at this; linarith
  have hκ2 : |κ2| ≤ 5 / 4 := by
    have := abs_sub_abs_le_abs_sub κ2 1; rw [abs_one] at this; linarith
  have hκ0 : 3 / 4 ≤ |κ0| := by
    have := abs_sub_abs_le_abs_sub 1 κ0; rw [abs_one, abs_sub_comm] at this; linarith
  have e1 := abs_mul_le_of hκ1 hy1
  have e2 := abs_mul_le_of hκ2 hy2
  have : κ0 * y0 = -(κ1 * y1 + κ2 * y2) := by linarith
  have h3 : |κ0| * |y0| ≤ 5 / 4 * (Smax + τ) + 5 / 4 * (Smax + τ) := by
    rw [← abs_mul, this, abs_neg]
    exact (abs_add_le _ _).trans (add_le_add e1 e2)
  by_contra hlt
  push Not at hlt
  have : 3 / 4 * |y0| ≤ |κ0| * |y0| := mul_le_mul_of_nonneg_right hκ0 (abs_nonneg _)
  nlinarith

/-! ### A narrower strip -/

theorem narrow_bound {wi wj wh cj ch f1 x Xi ri η Smax : ℝ} (hwj : wj ≠ 0) (hwh : wh ≠ 0)
    (hf : wi * f1 = cj / wj - ch / wh) (hx : |x - Xi| ≤ ri) (hrj : ri ≤ η * |wj|)
    (hrh : ri ≤ η * |wh|) (hcj : |cj| ≤ Smax) (hch : |ch| ≤ Smax) (_hη : 0 ≤ η) :
    |wi * f1 * (x - Xi)| ≤ 2 * η * Smax := by
  have hri : 0 ≤ ri := (abs_nonneg _).trans hx
  have hj : ri / |wj| ≤ η := by rw [div_le_iff₀ (abs_pos.mpr hwj)]; exact hrj
  have hh : ri / |wh| ≤ η := by rw [div_le_iff₀ (abs_pos.mpr hwh)]; exact hrh
  rw [hf, abs_mul]
  have h1 : |cj / wj - ch / wh| ≤ |cj| / |wj| + |ch| / |wh| := by
    rw [← abs_div, ← abs_div]; exact abs_sub _ _
  have h2 : (|cj| / |wj| + |ch| / |wh|) * ri = |cj| * (ri / |wj|) + |ch| * (ri / |wh|) := by
    ring
  have h3 : |cj| * (ri / |wj|) ≤ Smax * η :=
    mul_le_mul hcj hj (div_nonneg hri (abs_nonneg _)) ((abs_nonneg _).trans hcj)
  have h4 : |ch| * (ri / |wh|) ≤ Smax * η :=
    mul_le_mul hch hh (div_nonneg hri (abs_nonneg _)) ((abs_nonneg _).trans hch)
  calc |cj / wj - ch / wh| * |x - Xi| ≤ (|cj| / |wj| + |ch| / |wh|) * ri :=
        mul_le_mul h1 hx (abs_nonneg _) (by positivity)
    _ ≤ 2 * η * Smax := by rw [h2]; linarith

/-- **A narrower strip.** For centers `cᵢ` with sum `0` there is an affine `F` with
`wᵢ F(x) = cᵢ + O(η)` on the `i`-th strip. -/
theorem narrow_line {X r : Fin 3 → ℝ} {η Smax : ℝ} (hne : ∀ i j, i ≠ j → X i ≠ X j)
    (hratio : ∀ i j, i ≠ j → r i ≤ η * |X i - X j|) (hη0 : 0 ≤ η) (c : Fin 3 → ℝ)
    (hc : c 0 + c 1 + c 2 = 0) (hS : ∀ i, |c i| ≤ Smax) :
    ∃ f0 f1 : ℝ, ∀ i, ∀ x : ℝ, |x - X i| ≤ r i →
      |wt X i * (f0 + f1 * x) - c i| ≤ 2 * η * Smax := by
  have w0 := wt_ne_zero hne 0
  have w1 := wt_ne_zero hne 1
  have w2 := wt_ne_zero hne 2
  simp only [wt_zero, wt_one, wt_two] at w0 w1 w2
  have w01 : X 0 - X 1 ≠ 0 := w2
  obtain ⟨f1, hf1⟩ : ∃ f1 : ℝ, f1 = (c 0 / (X 1 - X 2) - c 1 / (X 2 - X 0)) / (X 0 - X 1) :=
    ⟨_, rfl⟩
  obtain ⟨f0, hf0⟩ : ∃ f0 : ℝ, f0 = c 0 / (X 1 - X 2) - f1 * X 0 := ⟨_, rfl⟩
  have E0 : f0 + f1 * X 0 = c 0 / (X 1 - X 2) := by rw [hf0]; ring
  have E1 : f0 + f1 * X 1 = c 1 / (X 2 - X 0) := by
    rw [hf0, hf1]; field_simp; ring
  have E2 : f0 + f1 * X 2 = c 2 / (X 0 - X 1) := by
    have hc2 : c 2 = -(c 0 + c 1) := by linarith
    rw [hf0, hf1, hc2]
    field_simp
    ring
  refine ⟨f0, f1, fun i x hx => ?_⟩
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, wt_zero]
    have : (X 1 - X 2) * (f0 + f1 * x) - c 0 = (X 1 - X 2) * f1 * (x - X 0) := by
      have : (X 1 - X 2) * (f0 + f1 * X 0) = c 0 := by rw [E0]; field_simp
      linear_combination this
    rw [this]
    refine narrow_bound (wj := X 2 - X 0) (wh := X 0 - X 1) (cj := c 1) (ch := c 2) w1 w01 ?_ hx
      ?_ ?_ (hS 1) (hS 2) hη0
    · rw [← E1, ← E2]; ring
    · have := hratio 0 2 (by decide); rwa [abs_sub_comm] at this
    · exact hratio 0 1 (by decide)
  · simp only [Fin.mk_one, Fin.isValue, wt_one]
    have : (X 2 - X 0) * (f0 + f1 * x) - c 1 = (X 2 - X 0) * f1 * (x - X 1) := by
      have : (X 2 - X 0) * (f0 + f1 * X 1) = c 1 := by rw [E1]; field_simp
      linear_combination this
    rw [this]
    refine narrow_bound (wj := X 0 - X 1) (wh := X 1 - X 2) (cj := c 2) (ch := c 0) w01 w0 ?_ hx
      ?_ ?_ (hS 2) (hS 0) hη0
    · rw [← E2, ← E0]; ring
    · have := hratio 1 0 (by decide); rwa [abs_sub_comm] at this
    · exact hratio 1 2 (by decide)
  · simp only [Fin.reduceFinMk, Fin.isValue, wt_two]
    have : (X 0 - X 1) * (f0 + f1 * x) - c 2 = (X 0 - X 1) * f1 * (x - X 2) := by
      have : (X 0 - X 1) * (f0 + f1 * X 2) = c 2 := by rw [E2]; field_simp
      linear_combination this
    rw [this]
    refine narrow_bound (wj := X 1 - X 2) (wh := X 2 - X 0) (cj := c 0) (ch := c 1) w0 w1 ?_ hx
      ?_ ?_ (hS 0) (hS 1) hη0
    · rw [← E0, ← E1]; ring
    · have := hratio 2 1 (by decide); rwa [abs_sub_comm] at this
    · exact hratio 2 0 (by decide)

/-! ### Covering the counted triples -/

/-- Every counted triple has a point in a remainder, two far points, or one point in each of
three clusters (whose centers then have sum `0`). -/
theorem tri_le_cover (A : Fin 3 → Finset Pt) (Y : Fin 3 → Pt → ℝ) (Sb : Fin 3 → Finset ℝ)
    (τ R : ℝ)
    (hsum : ∀ t ∈ stripTriples (A 0) (A 1) (A 2), ∀ a ∈ Sb 0, ∀ b ∈ Sb 1, ∀ d ∈ Sb 2,
      |Y 0 t.1 - a| < τ → |Y 1 t.2.1 - b| < τ → |Y 2 t.2.2 - d| < τ → a + b + d = 0)
    (hfar0 : ∀ t ∈ stripTriples (A 0) (A 1) (A 2), R < |Y 0 t.1| → ∀ b ∈ Sb 1, ∀ d ∈ Sb 2,
      |Y 1 t.2.1 - b| < τ → |Y 2 t.2.2 - d| < τ → False)
    (hfar1 : ∀ t ∈ stripTriples (A 0) (A 1) (A 2), R < |Y 1 t.2.1| → ∀ a ∈ Sb 0, ∀ d ∈ Sb 2,
      |Y 0 t.1 - a| < τ → |Y 2 t.2.2 - d| < τ → False)
    (hfar2 : ∀ t ∈ stripTriples (A 0) (A 1) (A 2), R < |Y 2 t.2.2| → ∀ a ∈ Sb 0, ∀ b ∈ Sb 1,
      |Y 0 t.1 - a| < τ → |Y 1 t.2.1 - b| < τ → False) :
    (tri A : ℝ) ≤ ∑ z ∈ zeroTriples (Sb 0) (Sb 1) (Sb 2),
        ((stripTriples (clus (A 0) (Y 0) τ z.1) (clus (A 1) (Y 1) τ z.2.1)
          (clus (A 2) (Y 2) τ z.2.2)).card : ℝ) +
      ((((stripTriples (A 0) (A 1) (A 2)).filter
        (fun t => t.1 ∈ remd (A 0) (Y 0) (Sb 0) τ R ∧ t.2.1 ∈ A 1)).card : ℝ) +
      (((stripTriples (A 0) (A 1) (A 2)).filter
        (fun t => t.1 ∈ A 0 ∧ t.2.1 ∈ remd (A 1) (Y 1) (Sb 1) τ R)).card : ℝ) +
      (((stripTriples (A 0) (A 1) (A 2)).filter
        (fun t => t.1 ∈ A 0 ∧ t.2.2 ∈ remd (A 2) (Y 2) (Sb 2) τ R)).card : ℝ)) +
      ((((stripTriples (A 0) (A 1) (A 2)).filter
        (fun t => t.1 ∈ farp (A 0) (Y 0) R ∧ t.2.1 ∈ farp (A 1) (Y 1) R)).card : ℝ) +
      (((stripTriples (A 0) (A 1) (A 2)).filter
        (fun t => t.1 ∈ farp (A 0) (Y 0) R ∧ t.2.2 ∈ farp (A 2) (Y 2) R)).card : ℝ) +
      (((stripTriples (A 0) (A 1) (A 2)).filter
        (fun t => t.2.1 ∈ farp (A 1) (Y 1) R ∧ t.2.2 ∈ farp (A 2) (Y 2) R)).card : ℝ)) := by
  set Tr := stripTriples (A 0) (A 1) (A 2) with hTr
  set Bi := (zeroTriples (Sb 0) (Sb 1) (Sb 2)).biUnion (fun z =>
    stripTriples (clus (A 0) (Y 0) τ z.1) (clus (A 1) (Y 1) τ z.2.1) (clus (A 2) (Y 2) τ z.2.2))
    with hBi
  set R0 := Tr.filter (fun t => t.1 ∈ remd (A 0) (Y 0) (Sb 0) τ R ∧ t.2.1 ∈ A 1) with hR0
  set R1 := Tr.filter (fun t => t.1 ∈ A 0 ∧ t.2.1 ∈ remd (A 1) (Y 1) (Sb 1) τ R) with hR1
  set R2 := Tr.filter (fun t => t.1 ∈ A 0 ∧ t.2.2 ∈ remd (A 2) (Y 2) (Sb 2) τ R) with hR2
  set F01 := Tr.filter (fun t => t.1 ∈ farp (A 0) (Y 0) R ∧ t.2.1 ∈ farp (A 1) (Y 1) R)
    with hF01
  set F02 := Tr.filter (fun t => t.1 ∈ farp (A 0) (Y 0) R ∧ t.2.2 ∈ farp (A 2) (Y 2) R)
    with hF02
  set F12 := Tr.filter (fun t => t.2.1 ∈ farp (A 1) (Y 1) R ∧ t.2.2 ∈ farp (A 2) (Y 2) R)
    with hF12
  have hsub : Tr ⊆ Bi ∪ R0 ∪ R1 ∪ R2 ∪ F01 ∪ F02 ∪ F12 := by
    rintro ⟨p, q, s⟩ ht
    have ht' := stripTriples_mem.mp ht
    obtain ⟨⟨hp, hq, hs⟩, -, -, -, -⟩ := ht'
    simp only at hp hq hs
    simp only [Finset.mem_union]
    by_cases r0 : p ∈ remd (A 0) (Y 0) (Sb 0) τ R
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (Finset.mem_filter.mpr ⟨ht, r0, hq⟩))))))
    by_cases r1 : q ∈ remd (A 1) (Y 1) (Sb 1) τ R
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨ht, hp, r1⟩)))))
    by_cases r2 : s ∈ remd (A 2) (Y 2) (Sb 2) τ R
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨ht, hp, r2⟩))))
    by_cases f01 : p ∈ farp (A 0) (Y 0) R ∧ q ∈ farp (A 1) (Y 1) R
    · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨ht, f01⟩)))
    by_cases f02 : p ∈ farp (A 0) (Y 0) R ∧ s ∈ farp (A 2) (Y 2) R
    · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨ht, f02⟩))
    by_cases f12 : q ∈ farp (A 1) (Y 1) R ∧ s ∈ farp (A 2) (Y 2) R
    · exact Or.inr (Finset.mem_filter.mpr ⟨ht, f12⟩)
    have T0 := trich_point (A 0) (Y 0) (Sb 0) τ R hp
    have T1 := trich_point (A 1) (Y 1) (Sb 1) τ R hq
    have T2 := trich_point (A 2) (Y 2) (Sb 2) τ R hs
    have farv : ∀ {i : Fin 3} {x : Pt}, x ∈ farp (A i) (Y i) R → R < |Y i x| :=
      fun hx => (Finset.mem_filter.mp hx).2
    have c0 : ∃ a ∈ Sb 0, |Y 0 p - a| < τ := by
      rcases T0 with h | h | h
      · exact h
      · exact absurd h r0
      · exfalso
        have g1 : ∃ b ∈ Sb 1, |Y 1 q - b| < τ := by
          rcases T1 with h' | h' | h'
          · exact h'
          · exact absurd h' r1
          · exact absurd ⟨h, h'⟩ f01
        have g2 : ∃ d ∈ Sb 2, |Y 2 s - d| < τ := by
          rcases T2 with h' | h' | h'
          · exact h'
          · exact absurd h' r2
          · exact absurd ⟨h, h'⟩ f02
        obtain ⟨b, hb, hqb⟩ := g1
        obtain ⟨d, hd, hsd⟩ := g2
        exact hfar0 _ ht (farv h) b hb d hd hqb hsd
    have c1 : ∃ b ∈ Sb 1, |Y 1 q - b| < τ := by
      rcases T1 with h | h | h
      · exact h
      · exact absurd h r1
      · exfalso
        have g0 : ∃ a ∈ Sb 0, |Y 0 p - a| < τ := c0
        have g2 : ∃ d ∈ Sb 2, |Y 2 s - d| < τ := by
          rcases T2 with h' | h' | h'
          · exact h'
          · exact absurd h' r2
          · exact absurd ⟨h, h'⟩ f12
        obtain ⟨a, ha, hpa⟩ := g0
        obtain ⟨d, hd, hsd⟩ := g2
        exact hfar1 _ ht (farv h) a ha d hd hpa hsd
    have c2 : ∃ d ∈ Sb 2, |Y 2 s - d| < τ := by
      rcases T2 with h | h | h
      · exact h
      · exact absurd h r2
      · exfalso
        obtain ⟨a, ha, hpa⟩ := c0
        obtain ⟨b, hb, hqb⟩ := c1
        exact hfar2 _ ht (farv h) a ha b hb hpa hqb
    obtain ⟨a, ha, hpa⟩ := c0
    obtain ⟨b, hb, hqb⟩ := c1
    obtain ⟨d, hd, hsd⟩ := c2
    refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ?_)))))
    refine Finset.mem_biUnion.mpr ⟨(a, b, d), ?_, ?_⟩
    · exact mem_zeroTriples.mpr ⟨⟨ha, hb, hd⟩, hsum _ ht a ha b hb d hd hpa hqb hsd⟩
    · obtain ⟨-, n1, n2, n3, hcol⟩ := stripTriples_mem.mp ht
      exact stripTriples_mem.mpr ⟨⟨Finset.mem_filter.mpr ⟨hp, hpa⟩, Finset.mem_filter.mpr ⟨hq, hqb⟩,
        Finset.mem_filter.mpr ⟨hs, hsd⟩⟩, n1, n2, n3, hcol⟩
  have hcard := Finset.card_le_card hsub
  have u1 := Finset.card_union_le (Bi ∪ R0 ∪ R1 ∪ R2 ∪ F01 ∪ F02) F12
  have u2 := Finset.card_union_le (Bi ∪ R0 ∪ R1 ∪ R2 ∪ F01) F02
  have u3 := Finset.card_union_le (Bi ∪ R0 ∪ R1 ∪ R2) F01
  have u4 := Finset.card_union_le (Bi ∪ R0 ∪ R1) R2
  have u5 := Finset.card_union_le (Bi ∪ R0) R1
  have u6 := Finset.card_union_le Bi R0
  have hBi_le := Finset.card_biUnion_le (s := zeroTriples (Sb 0) (Sb 1) (Sb 2)) (t := fun z =>
    stripTriples (clus (A 0) (Y 0) τ z.1) (clus (A 1) (Y 1) τ z.2.1) (clus (A 2) (Y 2) τ z.2.2))
  rw [← hBi] at hBi_le
  have htot : Tr.card ≤ ∑ z ∈ zeroTriples (Sb 0) (Sb 1) (Sb 2),
      (stripTriples (clus (A 0) (Y 0) τ z.1) (clus (A 1) (Y 1) τ z.2.1)
        (clus (A 2) (Y 2) τ z.2.2)).card +
      (R0.card + R1.card + R2.card) + (F01.card + F02.card + F12.card) := by omega
  unfold tri
  rw [← hTr]
  exact_mod_cast htot

/-! ### Sizes of remainders and far sets -/

theorem remd_card_le (A : Finset Pt) (Y : Pt → ℝ) (S : Finset ℝ) (τ R ϖ θ : ℝ)
    (hrem : ((A.filter (fun p => |Y p| ≤ R ∧ ∀ a ∈ S, τ ≤ |Y p - a|)).card : ℝ) ≤ θ * A.card)
    (hϖ : 0 ≤ ϖ) (hϖS : ϖ * S.card ≤ θ) :
    ((remd A Y (S.filter (fun x => ϖ * A.card ≤ ((clus A Y τ x).card : ℝ))) τ R).card : ℝ) ≤
      2 * θ * A.card := by
  set Sb := S.filter (fun x => ϖ * A.card ≤ ((clus A Y τ x).card : ℝ)) with hSb
  set Sm := S.filter (fun x => ¬ ϖ * A.card ≤ ((clus A Y τ x).card : ℝ)) with hSm
  have hsub : remd A Y Sb τ R ⊆
      A.filter (fun p => |Y p| ≤ R ∧ ∀ a ∈ S, τ ≤ |Y p - a|) ∪ Sm.biUnion (clus A Y τ) := by
    intro p hp
    obtain ⟨hpA, hpR, hpS⟩ := Finset.mem_filter.mp hp
    rw [Finset.mem_union]
    by_cases hall : ∀ a ∈ S, τ ≤ |Y p - a|
    · exact Or.inl (Finset.mem_filter.mpr ⟨hpA, hpR, hall⟩)
    · push Not at hall
      obtain ⟨a, haS, hpa⟩ := hall
      have haSb : a ∉ Sb := fun h => absurd (hpS a h) (not_le.mpr hpa)
      have haSm : a ∈ Sm := by
        rw [hSm, Finset.mem_filter]
        rw [hSb, Finset.mem_filter] at haSb
        exact ⟨haS, fun h => haSb ⟨haS, h⟩⟩
      exact Or.inr (Finset.mem_biUnion.mpr ⟨a, haSm, Finset.mem_filter.mpr ⟨hpA, hpa⟩⟩)
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_biUnion_le (s := Sm) (t := clus A Y τ)
  have h3 : ∑ x ∈ Sm, ((clus A Y τ x).card : ℝ) ≤ ∑ _x ∈ S, ϖ * A.card := by
    calc ∑ x ∈ Sm, ((clus A Y τ x).card : ℝ) ≤ ∑ _x ∈ Sm, ϖ * A.card :=
          Finset.sum_le_sum (fun x hx => le_of_lt (not_le.mp (Finset.mem_filter.mp hx).2))
      _ ≤ ∑ _x ∈ S, ϖ * A.card := by
          rw [Finset.sum_const, Finset.sum_const]
          have hc : Sm.card ≤ S.card := Finset.card_filter_le _ _
          have : (0 : ℝ) ≤ ϖ * A.card := mul_nonneg hϖ (Nat.cast_nonneg _)
          simp only [nsmul_eq_mul]
          have : (Sm.card : ℝ) ≤ S.card := by exact_mod_cast hc
          nlinarith
  rw [Finset.sum_const, nsmul_eq_mul] at h3
  have h4 : ((remd A Y Sb τ R).card : ℝ) ≤
      ((A.filter (fun p => |Y p| ≤ R ∧ ∀ a ∈ S, τ ≤ |Y p - a|)).card : ℝ) +
        ∑ x ∈ Sm, ((clus A Y τ x).card : ℝ) := by
    have := h1.trans (Nat.add_le_add_left h2 _)
    exact_mod_cast this
  have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  nlinarith

theorem farp_card_le {A : Finset Pt} {Y : Pt → ℝ} {R δ : ℝ} (hR : 1 ≤ R)
    (hwit : (1 - δ) * A.card ≤ ((A.filter (fun p => |Y p| ≤ 1)).card : ℝ)) :
    ((farp A Y R).card : ℝ) ≤ δ * A.card := by
  have hdisj : Disjoint (farp A Y R) (A.filter (fun p => |Y p| ≤ 1)) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    have := (Finset.mem_filter.mp hp).2
    have := (Finset.mem_filter.mp hp').2
    linarith
  have hsub : farp A Y R ∪ A.filter (fun p => |Y p| ≤ 1) ⊆ A :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at this
  have : ((farp A Y R).card : ℝ) + ((A.filter (fun p => |Y p| ≤ 1)).card : ℝ) ≤ A.card := by
    exact_mod_cast this
  linarith

/-! ### Arithmetic -/

theorem pair_dom {e K L x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (he : 0 < e)
    (hL : 0 < L) (hK : 0 < K) (h1 : e ≤ K * x * z) (h2 : e ≤ K * y * z)
    (h3 : L ^ 3 * (x * y * z) ^ 2 ≤ e ^ 3) : K * x * y ≤ (K / L) ^ 3 * e := by
  have h4 : e ^ 3 ≤ e * (K * x * z) * (K * y * z) := by
    have := mul_le_mul h1 h2 he.le (by positivity)
    have := mul_le_mul_of_nonneg_left this he.le
    nlinarith
  have h5 : L ^ 3 * (x * y) * (x * y * z ^ 2) ≤ K ^ 2 * e * (x * y * z ^ 2) := by nlinarith
  have h6 : L ^ 3 * (x * y) ≤ K ^ 2 * e := le_of_mul_le_mul_right h5 (by positivity)
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

theorem cube_bound {σ0 κ Λ e ez c0 c1 c2 a0 a1 a2 : ℝ} (hσ0 : 0 ≤ σ0) (hκ : 0 ≤ κ)
    (he : 0 < e) (_hc0 : 0 ≤ c0) (_hc1 : 0 ≤ c1) (_hc2 : 0 ≤ c2)
    (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2)
    (hsub : ez ^ 3 ≤ (Λ * (1 + κ)) ^ 3 * (c0 * c1 * c2) ^ 2)
    (hext : (σ0 * Λ) ^ 3 * (a0 * a1 * a2) ^ 2 ≤ e ^ 3) :
    (σ0 / (1 + κ) * ez / e) ^ 3 ≤ (c0 / a0 * (c1 / a1) * (c2 / a2)) ^ 2 := by
  have hk1 : 0 < 1 + κ := by linarith
  have e1 : (σ0 / (1 + κ) * ez / e) ^ 3 = (σ0 * ez) ^ 3 / ((1 + κ) ^ 3 * e ^ 3) := by
    field_simp
  have e2 : (c0 / a0 * (c1 / a1) * (c2 / a2)) ^ 2 = (c0 * c1 * c2) ^ 2 / (a0 * a1 * a2) ^ 2 := by
    field_simp
  rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (σ0 * ez) ^ 3 * (a0 * a1 * a2) ^ 2 = σ0 ^ 3 * ez ^ 3 * (a0 * a1 * a2) ^ 2 := by ring
    _ ≤ σ0 ^ 3 * ((Λ * (1 + κ)) ^ 3 * (c0 * c1 * c2) ^ 2) * (a0 * a1 * a2) ^ 2 := by
        gcongr
    _ = (c0 * c1 * c2) ^ 2 * (1 + κ) ^ 3 * ((σ0 * Λ) ^ 3 * (a0 * a1 * a2) ^ 2) := by ring
    _ ≤ (c0 * c1 * c2) ^ 2 * (1 + κ) ^ 3 * e ^ 3 := by gcongr
    _ = (c0 * c1 * c2) ^ 2 * ((1 + κ) ^ 3 * e ^ 3) := by ring

theorem heavy_of_u {u b0 b1 b2 δ : ℝ} (h : 1 - δ / 2 < u) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb0' : b0 ≤ 1) (hb1' : b1 ≤ 1) (hb2' : b2 ≤ 1)
    (hcube : u ^ 3 ≤ (b0 * b1 * b2) ^ 2) : 1 - δ < b0 ∧ 1 - δ < b1 ∧ 1 - δ < b2 := by
  have h1 : (1 - δ) ^ 2 ≤ (1 - δ / 2) ^ 3 := by nlinarith [sq_nonneg δ]
  have h2 : (1 - δ / 2) ^ 3 < u ^ 3 := pow_lt_pow_left₀ h (by linarith) (by norm_num)
  have hp : 0 ≤ b0 * b1 * b2 := by positivity
  have h3 : 1 - δ < b0 * b1 * b2 := by
    by_contra hle
    push Not at hle
    have : (b0 * b1 * b2) ^ 2 ≤ (1 - δ) ^ 2 := pow_le_pow_left₀ hp hle 2
    linarith
  have h12 : b1 * b2 ≤ 1 := by nlinarith
  have h02 : b0 * b2 ≤ 1 := by nlinarith
  have h01 : b0 * b1 ≤ 1 := by nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- The numerical core: the weights cannot all be at most `1 - δ/2`. -/
theorem finite_contradiction_numeric {C δ ξ σ' m g Q : ℝ} (hC : 8 ≤ C) (hδ : δ = 1 / (9 * C))
    (hξ : ξ = δ ^ 2 / 10000) (hσ1 : 1 - ξ / 8 ≤ σ') (hσ2 : σ' ≤ 1) (hg0 : 0 ≤ g) (hgδ : g ≤ δ)
    (n1 : σ' * (1 - ξ / 4 - 3 * C * g ^ 2) ≤ m) (n2 : m ≤ 1 - 2 / 3 * g)
    (n4 : m ^ 2 - Q ≤ 12 * Real.sqrt (3 * (1 - m))) (n5 : Q ≤ (1 - δ / 2) * m) : False := by
  have hCpos : 0 < C := by linarith
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hCδ : C * δ = 1 / 9 := by rw [hδ]; field_simp
  have hδle : δ ≤ 1 / 72 := by
    rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hξpos : 0 < ξ := by rw [hξ]; positivity
  have hξle : ξ ≤ δ / 720000 := by rw [hξ]; nlinarith
  have hσ0 : 0 ≤ σ' := by nlinarith
  have hg2 : 3 * C * g ^ 2 ≤ g / 3 := by
    have : 3 * C * g ^ 2 ≤ 3 * C * δ * g := by
      have := mul_le_mul_of_nonneg_left hgδ (by positivity : 0 ≤ 3 * C * g)
      nlinarith
    rw [show 3 * C * δ * g = 3 * (C * δ) * g by ring, hCδ] at this
    linarith
  have hm1 : σ' * (1 - ξ / 4) - g / 3 ≤ m := by
    have : σ' * (3 * C * g ^ 2) ≤ g / 3 := by
      have h0 : 0 ≤ 3 * C * g ^ 2 := by positivity
      nlinarith
    nlinarith
  have hg98 : g ≤ 9 * ξ / 8 := by nlinarith
  have hg2' : 3 * C * g ^ 2 ≤ ξ / 1000 := by
    have h1 : g ^ 2 ≤ (9 * ξ / 8) ^ 2 := pow_le_pow_left₀ hg0 hg98 2
    have h2 : 3 * C * g ^ 2 ≤ 3 * C * (9 * ξ / 8) ^ 2 := by nlinarith
    have h3 : C * ξ ≤ 1 / 6480000 := by
      have : C * ξ ≤ C * (δ / 720000) := mul_le_mul_of_nonneg_left hξle hCpos.le
      rw [show C * (δ / 720000) = C * δ / 720000 by ring, hCδ] at this
      linarith
    nlinarith
  have hmlow : 1 - ξ / 2 ≤ m := by nlinarith
  have hm1' : m ≤ 1 := by linarith
  have hsq : Real.sqrt (3 * (1 - m)) ≤ δ / 50 := by
    have : 3 * (1 - m) ≤ (δ / 50) ^ 2 := by nlinarith
    calc Real.sqrt (3 * (1 - m)) ≤ Real.sqrt ((δ / 50) ^ 2) := Real.sqrt_le_sqrt this
      _ = δ / 50 := Real.sqrt_sq (by positivity)
  have hA : m * (m - 1 + δ / 2) ≤ 12 * (δ / 50) := by nlinarith
  have hB1 : 99 / 100 ≤ m := by nlinarith
  have hB2 : 49 / 100 * δ ≤ m - 1 + δ / 2 := by nlinarith
  have hB : 99 / 100 * (49 / 100 * δ) ≤ m * (m - 1 + δ / 2) :=
    mul_le_mul hB1 hB2 (by positivity) (by linarith)
  nlinarith

/-! ### The hypotheses of the cover lemma -/

theorem kappa_of_mem {k M : ℕ} {c η : ℝ} {P : Finset Pt} {A : Fin 3 → Finset Pt}
    {X r : Fin 3 → ℝ} (hconf : Conf k M c η P A X r) (l0 l1 H : ℝ) (hH : H ≠ 0)
    {t : Pt × Pt × Pt} (ht : t ∈ stripTriples (A 0) (A 1) (A 2)) :
    ∃ κ0 κ1 κ2 : ℝ, |κ0 - 1| ≤ 2 * η ∧ |κ1 - 1| ≤ 2 * η ∧ |κ2 - 1| ≤ 2 * η ∧
      κ0 * Yh X l0 l1 H 0 t.1 + κ1 * Yh X l0 l1 H 1 t.2.1 + κ2 * Yh X l0 l1 H 2 t.2.2 = 0 := by
  obtain ⟨⟨m1, m2, m3⟩, -, -, -, hcol⟩ := stripTriples_mem.mp ht
  exact kappa_rel hconf.ne hconf.ratio (hconf.strip 0 _ m1) (hconf.strip 1 _ m2)
    (hconf.strip 2 _ m3) (det3_eq_zero_of_collinear hcol) l0 l1 H hH

theorem cover_hsum {k M : ℕ} {c η : ℝ} {P : Finset Pt} {A : Fin 3 → Finset Pt}
    {X r : Fin 3 → ℝ} (hconf : Conf k M c η P A X r) {l0 l1 H : ℝ} (hH : H ≠ 0)
    {S : Fin 3 → Finset ℝ} {τ Smax : ℝ} (hSmax : ∀ i, ∀ a ∈ S i, |a| ≤ Smax)
    (hsep : ∀ a ∈ S 0, ∀ b ∈ S 1, ∀ d ∈ S 2, a + b + d ≠ 0 → 4 * τ ≤ |a + b + d|)
    (hητ : 6 * η * (Smax + τ) ≤ τ) :
    ∀ t ∈ stripTriples (A 0) (A 1) (A 2), ∀ a ∈ S 0, ∀ b ∈ S 1, ∀ d ∈ S 2,
      |Yh X l0 l1 H 0 t.1 - a| < τ → |Yh X l0 l1 H 1 t.2.1 - b| < τ →
      |Yh X l0 l1 H 2 t.2.2 - d| < τ → a + b + d = 0 := by
  intro t ht a ha b hb d hd h0 h1 h2
  obtain ⟨κ0, κ1, κ2, k0, k1, k2, hrel⟩ := kappa_of_mem hconf l0 l1 H hH ht
  have := sum_small_of_clusters k0 k1 k2 hrel h0 h1 h2 (hSmax 0 a ha) (hSmax 1 b hb)
    (hSmax 2 d hd) hητ
  by_contra hne
  have := hsep a ha b hb d hd hne
  linarith

theorem cover_hfar {k M : ℕ} {c η : ℝ} {P : Finset Pt} {A : Fin 3 → Finset Pt}
    {X r : Fin 3 → ℝ} (hconf : Conf k M c η P A X r) {l0 l1 H : ℝ} (hH : H ≠ 0)
    {S : Fin 3 → Finset ℝ} {τ Smax R : ℝ} (hSmax : ∀ i, ∀ a ∈ S i, |a| ≤ Smax)
    (hη : η ≤ 1 / 8) (hR : 6 * (Smax + τ) ≤ R) (hτ : 0 < τ) (hS : 0 ≤ Smax) :
    (∀ t ∈ stripTriples (A 0) (A 1) (A 2), R < |Yh X l0 l1 H 0 t.1| → ∀ b ∈ S 1, ∀ d ∈ S 2,
      |Yh X l0 l1 H 1 t.2.1 - b| < τ → |Yh X l0 l1 H 2 t.2.2 - d| < τ → False) ∧
    (∀ t ∈ stripTriples (A 0) (A 1) (A 2), R < |Yh X l0 l1 H 1 t.2.1| → ∀ a ∈ S 0, ∀ d ∈ S 2,
      |Yh X l0 l1 H 0 t.1 - a| < τ → |Yh X l0 l1 H 2 t.2.2 - d| < τ → False) ∧
    (∀ t ∈ stripTriples (A 0) (A 1) (A 2), R < |Yh X l0 l1 H 2 t.2.2| → ∀ a ∈ S 0, ∀ b ∈ S 1,
      |Yh X l0 l1 H 0 t.1 - a| < τ → |Yh X l0 l1 H 1 t.2.1 - b| < τ → False) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht hfar b hb d hd h1 h2
    obtain ⟨κ0, κ1, κ2, k0, k1, k2, hrel⟩ := kappa_of_mem hconf l0 l1 H hH ht
    have := abs_le_of_two_clusters k0 k1 k2 hrel h1 h2 (hSmax 1 b hb) (hSmax 2 d hd) hη hR hτ hS
    linarith
  · intro t ht hfar a ha d hd h0 h2
    obtain ⟨κ0, κ1, κ2, k0, k1, k2, hrel⟩ := kappa_of_mem hconf l0 l1 H hH ht
    have hrel' : κ1 * Yh X l0 l1 H 1 t.2.1 + κ0 * Yh X l0 l1 H 0 t.1 +
        κ2 * Yh X l0 l1 H 2 t.2.2 = 0 := by linarith
    have := abs_le_of_two_clusters k1 k0 k2 hrel' h0 h2 (hSmax 0 a ha) (hSmax 2 d hd) hη hR hτ hS
    linarith
  · intro t ht hfar a ha b hb h0 h1
    obtain ⟨κ0, κ1, κ2, k0, k1, k2, hrel⟩ := kappa_of_mem hconf l0 l1 H hH ht
    have hrel' : κ2 * Yh X l0 l1 H 2 t.2.2 + κ0 * Yh X l0 l1 H 0 t.1 +
        κ1 * Yh X l0 l1 H 1 t.2.1 = 0 := by linarith
    have := abs_le_of_two_clusters k2 k0 k1 hrel' h0 h1 (hSmax 0 a ha) (hSmax 1 b hb) hη hR hτ hS
    linarith

/-! ### Pair domination -/

theorem pair_dom_all {k : ℕ} {A : Fin 3 → Finset Pt} {P : Finset Pt} (hP : NoKCollinear k P)
    (hA : ∀ i, A i ⊆ P) (ha : ∀ i, 0 < (A i).card) {L C : ℝ} (hL : 0 < L) (hk : 0 < k)
    (hLC : ((k : ℝ) / L) ^ 3 ≤ C)
    (hext : L ^ 3 * (((A 0).card : ℝ) * (A 1).card * (A 2).card) ^ 2 ≤ (tri A : ℝ) ^ 3) :
    0 < (tri A : ℝ) ∧
    (k : ℝ) * (A 0).card * (A 1).card ≤ C * tri A ∧
    (k : ℝ) * (A 0).card * (A 2).card ≤ C * tri A ∧
    (k : ℝ) * (A 1).card * (A 2).card ≤ C * tri A := by
  obtain ⟨h01, h02, h12⟩ := tri_le_pairs hP hA
  have a0 : (0 : ℝ) < (A 0).card := by exact_mod_cast ha 0
  have a1 : (0 : ℝ) < (A 1).card := by exact_mod_cast ha 1
  have a2 : (0 : ℝ) < (A 2).card := by exact_mod_cast ha 2
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have he : 0 < (tri A : ℝ) := by
    have h1 : 0 < L ^ 3 * (((A 0).card : ℝ) * (A 1).card * (A 2).card) ^ 2 := by positivity
    have h2 : 0 < (tri A : ℝ) ^ 3 := lt_of_lt_of_le h1 hext
    by_contra hle
    push Not at hle
    have : (tri A : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [this] at h2; norm_num at h2
  refine ⟨he, ?_, ?_, ?_⟩
  · have := pair_dom a0 a1 a2 he hL hk' h02 h12 hext
    nlinarith
  · have h3 : L ^ 3 * (((A 0).card : ℝ) * (A 2).card * (A 1).card) ^ 2 ≤ (tri A : ℝ) ^ 3 := by
      have : (((A 0).card : ℝ) * (A 2).card * (A 1).card) =
        ((A 0).card : ℝ) * (A 1).card * (A 2).card := by ring
      rw [this]; exact hext
    have h12' : (tri A : ℝ) ≤ k * (A 2).card * (A 1).card := by linarith [h12]
    have := pair_dom a0 a2 a1 he hL hk' h01 h12' h3
    nlinarith
  · have h3 : L ^ 3 * (((A 1).card : ℝ) * (A 2).card * (A 0).card) ^ 2 ≤ (tri A : ℝ) ^ 3 := by
      have : (((A 1).card : ℝ) * (A 2).card * (A 0).card) =
        ((A 0).card : ℝ) * (A 1).card * (A 2).card := by ring
      rw [this]; exact hext
    have h01' : (tri A : ℝ) ≤ k * (A 1).card * (A 0).card := by linarith [h01]
    have h02' : (tri A : ℝ) ≤ k * (A 2).card * (A 0).card := by linarith [h02]
    have := pair_dom a1 a2 a0 he hL hk' h01' h02' h3
    nlinarith

/-! ### The lower bound for the cluster triples -/

theorem mul3_le {K u v a b s t D : ℝ} (hK : 0 ≤ K) (_hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (hu : u ≤ s * a) (hv : v ≤ t * b) (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : 0 ≤ a)
    (hD : K * a * b ≤ D) : K * u * v ≤ s * t * D := by
  calc K * u * v ≤ K * (s * a) * v :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hK) hv0
    _ ≤ K * (s * a) * (t * b) := mul_le_mul_of_nonneg_left hv (by positivity)
    _ = s * t * (K * a * b) := by ring
    _ ≤ s * t * D := mul_le_mul_of_nonneg_left hD (by positivity)

theorem finite_contradiction_lower {k M : ℕ} {c η : ℝ} {P : Finset Pt} {A : Fin 3 → Finset Pt}
    {X r : Fin 3 → ℝ} (hconf : Conf k M c η P A X r) {l0 l1 H : ℝ} (hH : H ≠ 0)
    (Sb : Fin 3 → Finset ℝ) {τ Smax R θ g C : ℝ} (hSmax : ∀ i, ∀ a ∈ Sb i, |a| ≤ Smax)
    (hsep : ∀ a ∈ Sb 0, ∀ b ∈ Sb 1, ∀ d ∈ Sb 2, a + b + d ≠ 0 → 4 * τ ≤ |a + b + d|)
    (hητ : 6 * η * (Smax + τ) ≤ τ) (hη : η ≤ 1 / 8) (hR : 6 * (Smax + τ) ≤ R) (hτ : 0 < τ)
    (hS0 : 0 ≤ Smax) (hθ : 0 ≤ θ) (hg : 0 ≤ g)
    (hrem : ∀ i, ((remd (A i) (Yh X l0 l1 H i) (Sb i) τ R).card : ℝ) ≤ 2 * θ * (A i).card)
    (hfar : ∀ i, ((farp (A i) (Yh X l0 l1 H i) R).card : ℝ) ≤ g * (A i).card)
    (d01 : (k : ℝ) * (A 0).card * (A 1).card ≤ C * tri A)
    (d02 : (k : ℝ) * (A 0).card * (A 2).card ≤ C * tri A)
    (d12 : (k : ℝ) * (A 1).card * (A 2).card ≤ C * tri A) :
    (tri A : ℝ) * (1 - 6 * θ * C - 3 * C * g ^ 2) ≤ ∑ z ∈ zeroTriples (Sb 0) (Sb 1) (Sb 2),
        ((stripTriples (clus (A 0) (Yh X l0 l1 H 0) τ z.1) (clus (A 1) (Yh X l0 l1 H 1) τ z.2.1)
          (clus (A 2) (Yh X l0 l1 H 2) τ z.2.2)).card : ℝ) := by
  have hP := hconf.inF.1
  have hA := hconf.sub
  obtain ⟨f0, f1, f2⟩ := cover_hfar hconf hH hSmax hη hR hτ hS0
  have hcov := tri_le_cover A (Yh X l0 l1 H) Sb τ R
    (cover_hsum hconf hH hSmax hsep hητ) f0 f1 f2
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have n : ∀ (B : Finset Pt), (0 : ℝ) ≤ B.card := fun B => Nat.cast_nonneg _
  have r0 := card_triples_01 hP (hA 0) (hA 1) (hA 2)
    (remd (A 0) (Yh X l0 l1 H 0) (Sb 0) τ R) (A 1)
  have r1 := card_triples_01 hP (hA 0) (hA 1) (hA 2) (A 0)
    (remd (A 1) (Yh X l0 l1 H 1) (Sb 1) τ R)
  have r2 := card_triples_02 hP (hA 0) (hA 1) (hA 2) (A 0)
    (remd (A 2) (Yh X l0 l1 H 2) (Sb 2) τ R)
  have e01 := card_triples_01 hP (hA 0) (hA 1) (hA 2)
    (farp (A 0) (Yh X l0 l1 H 0) R) (farp (A 1) (Yh X l0 l1 H 1) R)
  have e02 := card_triples_02 hP (hA 0) (hA 1) (hA 2)
    (farp (A 0) (Yh X l0 l1 H 0) R) (farp (A 2) (Yh X l0 l1 H 2) R)
  have e12 := card_triples_12 hP (hA 0) (hA 1) (hA 2)
    (farp (A 1) (Yh X l0 l1 H 1) R) (farp (A 2) (Yh X l0 l1 H 2) R)
  have hθ2 : 0 ≤ 2 * θ := by linarith
  have b0 := mul3_le hk (n _) (n _) (hrem 0) (le_of_eq (one_mul _).symm) hθ2 zero_le_one
    (n _) d01
  have b1 := mul3_le hk (n _) (n _) (le_of_eq (one_mul _).symm) (hrem 1) zero_le_one hθ2
    (n _) d01
  have b2 := mul3_le hk (n _) (n _) (le_of_eq (one_mul _).symm) (hrem 2) zero_le_one hθ2
    (n _) d02
  have c01 := mul3_le hk (n _) (n _) (hfar 0) (hfar 1) hg hg (n _) d01
  have c02 := mul3_le hk (n _) (n _) (hfar 0) (hfar 2) hg hg (n _) d02
  have c12 := mul3_le hk (n _) (n _) (hfar 1) (hfar 2) hg hg (n _) d12
  nlinarith

/-! ### The final narrowing step -/

theorem narrow_point {w y x l0 l1 H f0 f1 c τ η Smax : ℝ} (hH : 0 < H)
    (hY : |w * (y - (l0 + l1 * x)) / H - c| < τ) (hF : |w * (f0 + f1 * x) - c| ≤ 2 * η * Smax)
    (hτ : τ ≤ 1 / 4) (hηS : 2 * η * Smax ≤ 1 / 4) :
    |w * (y - ((l0 + H * f0) + (l1 + H * f1) * x))| ≤ H / 2 := by
  have e : w * (y - ((l0 + H * f0) + (l1 + H * f1) * x)) =
      H * ((w * (y - (l0 + l1 * x)) / H - c) - (w * (f0 + f1 * x) - c)) := by
    field_simp; ring
  rw [e, abs_mul, abs_of_pos hH]
  have := abs_sub (w * (y - (l0 + l1 * x)) / H - c) (w * (f0 + f1 * x) - c)
  have h2 : |w * (y - (l0 + l1 * x)) / H - c - (w * (f0 + f1 * x) - c)| ≤ 1 / 2 := by linarith
  calc H * |w * (y - (l0 + l1 * x)) / H - c - (w * (f0 + f1 * x) - c)| ≤ H * (1 / 2) :=
        mul_le_mul_of_nonneg_left h2 hH.le
    _ = H / 2 := by ring

theorem wit_half_of_clusters {A : Fin 3 → Finset Pt} {X r : Fin 3 → ℝ}
    {η δ H l0 l1 τ Smax : ℝ} (hstrip : ∀ i, ∀ p ∈ A i, |p.1 - X i| ≤ r i)
    (hne : ∀ i j, i ≠ j → X i ≠ X j) (hratio : ∀ i j, i ≠ j → r i ≤ η * |X i - X j|)
    (hη0 : 0 ≤ η) (hH : 0 < H) (hτ : τ ≤ 1 / 4) (hηS : 2 * η * Smax ≤ 1 / 4)
    (c : Fin 3 → ℝ) (hc : c 0 + c 1 + c 2 = 0) (hS : ∀ i, |c i| ≤ Smax)
    (hbig : ∀ i, (1 - δ) * (A i).card ≤ ((clus (A i) (Yh X l0 l1 H i) τ (c i)).card : ℝ)) :
    ∃ l0' l1', Wit A X δ (H / 2) l0' l1' := by
  obtain ⟨f0, f1, hf⟩ := narrow_line hne hratio hη0 c hc hS
  refine ⟨l0 + H * f0, l1 + H * f1, fun i => (hbig i).trans ?_⟩
  refine Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro p hp
  obtain ⟨hpA, hpc⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨hpA, ?_⟩
  exact narrow_point hH hpc (hf i p.1 (hstrip i p hpA)) hτ hηS

/-! ### The finite contradiction -/

theorem sum_beta_le (A : Finset Pt) (Y : Pt → ℝ) (S : Finset ℝ) (τ R : ℝ) (hA : 0 < A.card)
    (hgap : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2 * τ ≤ |a - b|) (hSR : ∀ a ∈ S, |a| + τ ≤ R) :
    ∑ a ∈ S, ((clus A Y τ a).card : ℝ) / A.card ≤ 1 - ((farp A Y R).card : ℝ) / A.card := by
  have h := sum_clus_le A Y S τ R hgap hSR
  have hA' : (0 : ℝ) < A.card := by exact_mod_cast hA
  rw [← Finset.sum_div, div_le_iff₀ hA', sub_mul, div_mul_cancel₀ _ hA'.ne', one_mul]
  linarith

theorem frac_far_le {A : Finset Pt} {X : Fin 3 → ℝ} {l0 l1 H R δ : ℝ} {i : Fin 3} (hH : 0 < H)
    (hR : 1 ≤ R) (hA : 0 < A.card)
    (hwit : (1 - δ) * A.card ≤
      ((A.filter (fun p => |wt X i * (p.2 - (l0 + l1 * p.1))| ≤ H)).card : ℝ)) :
    ((farp A (Yh X l0 l1 H i) R).card : ℝ) / A.card ≤ δ := by
  have hA' : (0 : ℝ) < A.card := by exact_mod_cast hA
  rw [div_le_iff₀ hA']
  refine farp_card_le hR ?_
  have : A.filter (fun p => |Yh X l0 l1 H i p| ≤ 1) =
      A.filter (fun p => |wt X i * (p.2 - (l0 + l1 * p.1))| ≤ H) :=
    Finset.filter_congr (fun p _ => abs_Yh_le_one_iff hH i p)
  rw [this]; exact hwit

theorem constants_facts {k : ℕ} {Λ C δ ξ σ0 κ θ : ℝ} (hΛ : 0 < Λ) (hΛk : Λ ≤ k)
    (hC : C = (2 * k / Λ) ^ 3) (hδ : δ = 1 / (9 * C)) (hξ : ξ = δ ^ 2 / 10000)
    (hσ0 : σ0 = 1 - ξ / 16) (hκ : κ = ξ / 16) (hθ : θ = ξ / (24 * C)) :
    0 < k ∧ 8 ≤ C ∧ 0 < δ ∧ δ ≤ 1 / 72 ∧ 0 < ξ ∧ ξ ≤ 1 ∧ 1 / 2 ≤ σ0 ∧ σ0 ≤ 1 ∧ 0 ≤ κ ∧
      0 ≤ θ ∧ 6 * θ * C = ξ / 4 ∧ ((k : ℝ) / (σ0 * Λ)) ^ 3 ≤ C ∧
      1 - ξ / 8 ≤ σ0 / (1 + κ) ∧ σ0 / (1 + κ) ≤ 1 := by
  have hk : (0 : ℝ) < k := lt_of_lt_of_le hΛ hΛk
  have hkn : 0 < k := by exact_mod_cast hk
  have h1 : 1 ≤ k / Λ := by rw [le_div_iff₀ hΛ]; linarith
  have hC8 : 8 ≤ C := by
    rw [hC, mul_div_assoc]
    have : (2 : ℝ) ≤ 2 * (k / Λ) := by linarith
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ (2 * (k / Λ)) ^ 3 := pow_le_pow_left₀ (by norm_num) this 3
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 / 72 := by
    rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hξ0 : 0 < ξ := by rw [hξ]; positivity
  have hξ1 : ξ ≤ 1 := by rw [hξ]; nlinarith
  have hσ1 : 1 / 2 ≤ σ0 := by rw [hσ0]; linarith
  have hσ2 : σ0 ≤ 1 := by rw [hσ0]; linarith
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  refine ⟨hkn, hC8, hδ0, hδ1, hξ0, hξ1, hσ1, hσ2, hκ0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hθ]; positivity
  · rw [hθ]; field_simp; ring
  · rw [hC]
    have : (k : ℝ) / (σ0 * Λ) ≤ 2 * k / Λ := by
      rw [div_le_div_iff₀ (by positivity) hΛ]
      nlinarith [mul_nonneg (mul_pos hk hΛ).le (by linarith : (0 : ℝ) ≤ 2 * σ0 - 1)]
    exact pow_le_pow_left₀ (by positivity) this 3
  · rw [le_div_iff₀ (by linarith), hσ0, hκ]
    nlinarith
  · rw [div_le_one (by linarith)]; linarith

theorem sum_sq_le_of_le {ι : Type*} (T : Finset ι) (u : ι → ℝ) (b : ℝ) (hu : ∀ z, 0 ≤ u z)
    (hb : ∀ z ∈ T, u z ≤ b) : ∑ z ∈ T, u z ^ 2 ≤ b * ∑ z ∈ T, u z := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun z hz => ?_)
  have := hb z hz
  have := hu z
  nlinarith

set_option maxHeartbeats 800000 in
/-- **The finite contradiction.** A near-extremal configuration whose heights above a common
line of width `H` (but of no line of width `H/2`) concentrate, up to a small remainder, near
finitely many well-separated centers, while all dense sub-configurations obey the extremal
bound, cannot exist. -/
theorem finite_contradiction {k M : ℕ} {c η : ℝ} {P : Finset Pt} {A : Fin 3 → Finset Pt}
    {X r : Fin 3 → ℝ}
    (hconf : Conf k M c η P A X r) (ha : ∀ i, 0 < (A i).card)
    {Λ C δ ξ σ0 κ θ : ℝ} (hΛ : 0 < Λ) (hΛk : Λ ≤ k)
    (hC : C = (2 * k / Λ) ^ 3) (hδ : δ = 1 / (9 * C)) (hξ : ξ = δ ^ 2 / 10000)
    (hσ0 : σ0 = 1 - ξ / 16) (hκ : κ = ξ / 16) (hθ : θ = ξ / (24 * C))
    (hext : (σ0 * Λ) ^ 3 * (((A 0).card : ℝ) * (A 1).card * (A 2).card) ^ 2 ≤ (tri A : ℝ) ^ 3)
    {H l0 l1 : ℝ} (hH : 0 < H) (hwit : Wit A X δ H l0 l1)
    (hmin : ∀ l0' l1', ¬ Wit A X δ (H / 2) l0' l1')
    (S : Fin 3 → Finset ℝ) {τ Smax R ϖ : ℝ} (hτ : 0 < τ) (hτ4 : τ ≤ 1 / 4)
    (hSmax : ∀ i, ∀ a ∈ S i, |a| ≤ Smax) (hSmax0 : 0 ≤ Smax)
    (hgap : ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, a ≠ b → 2 * τ ≤ |a - b|)
    (hsep : ∀ a ∈ S 0, ∀ b ∈ S 1, ∀ d ∈ S 2, a + b + d ≠ 0 → 4 * τ ≤ |a + b + d|)
    (hR : 6 * (Smax + τ) ≤ R) (hR1 : 1 ≤ R)
    (hη0 : 0 ≤ η) (hη8 : η ≤ 1 / 8) (hητ : 6 * η * (Smax + τ) ≤ τ)
    (hηS : 2 * η * Smax ≤ 1 / 4)
    (hrem : ∀ i, (((A i).filter (fun p => |Yh X l0 l1 H i p| ≤ R ∧
        ∀ a ∈ S i, τ ≤ |Yh X l0 l1 H i p - a|)).card : ℝ) ≤ θ * (A i).card)
    (hϖ : 0 ≤ ϖ) (hϖS : ∀ i, ϖ * (S i).card ≤ θ)
    (hsub : ∀ B : Fin 3 → Finset Pt, (∀ i, B i ⊆ A i) → (∀ i, ϖ * (A i).card ≤ (B i).card) →
      (tri B : ℝ) ^ 3 ≤ (Λ * (1 + κ)) ^ 3 * (((B 0).card : ℝ) * (B 1).card * (B 2).card) ^ 2) :
    False := by
  obtain ⟨hk, hC8, hδ0, hδ1, hξ0, hξ1, hσ1, hσ2, hκ0, hθ0, hθC, hLC, hσ'1, hσ'2⟩ :=
    constants_facts hΛ hΛk hC hδ hξ hσ0 hκ hθ
  have hP := hconf.inF.1
  have hA := hconf.sub
  have hσpos : (0 : ℝ) < σ0 := by linarith
  have hσΛ : 0 < σ0 * Λ := mul_pos hσpos hΛ
  obtain ⟨he, d01, d02, d12⟩ := pair_dom_all hP hA ha hσΛ hk hLC hext
  have hai : ∀ i, (0 : ℝ) < (A i).card := fun i => by exact_mod_cast ha i
  -- big centers
  obtain ⟨Sb, hSb⟩ : ∃ Sb : Fin 3 → Finset ℝ, Sb = fun i => (S i).filter
      (fun x => ϖ * (A i).card ≤ ((clus (A i) (Yh X l0 l1 H i) τ x).card : ℝ)) := ⟨_, rfl⟩
  have hSbS : ∀ i, Sb i ⊆ S i := fun i => by rw [hSb]; exact Finset.filter_subset _ _
  have hSbbig : ∀ i, ∀ x ∈ Sb i,
      ϖ * (A i).card ≤ ((clus (A i) (Yh X l0 l1 H i) τ x).card : ℝ) :=
    fun i x hx => by rw [hSb] at hx; exact (Finset.mem_filter.mp hx).2
  -- far fractions
  obtain ⟨f, hf⟩ : ∃ f : Fin 3 → ℝ,
      f = fun i => ((farp (A i) (Yh X l0 l1 H i) R).card : ℝ) / (A i).card := ⟨_, rfl⟩
  have hfδ : ∀ i, f i ≤ δ := fun i => by rw [hf]; exact frac_far_le hH hR1 (ha i) (hwit i)
  have hf0 : ∀ i, 0 ≤ f i := fun i => by rw [hf]; positivity
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = max (f 0) (max (f 1) (f 2)) := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := hg ▸ le_max_of_le_left (hf0 0)
  have hgδ : g ≤ δ := hg ▸ max_le (hfδ 0) (max_le (hfδ 1) (hfδ 2))
  have hfg : ∀ i, f i ≤ g := by
    intro i; fin_cases i
    · exact hg ▸ le_max_left _ _
    · exact hg ▸ (le_max_left _ _).trans (le_max_right _ _)
    · exact hg ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hfar : ∀ i, ((farp (A i) (Yh X l0 l1 H i) R).card : ℝ) ≤ g * (A i).card := by
    intro i
    have := hfg i
    rw [hf] at this
    simp only at this
    rwa [div_le_iff₀ (hai i)] at this
  have hremb : ∀ i,
      ((remd (A i) (Yh X l0 l1 H i) (Sb i) τ R).card : ℝ) ≤ 2 * θ * (A i).card := by
    intro i
    rw [hSb]
    exact remd_card_le (A i) (Yh X l0 l1 H i) (S i) τ R ϖ θ (hrem i) hϖ (hϖS i)
  have hSmaxb : ∀ i, ∀ a ∈ Sb i, |a| ≤ Smax := fun i a ha => hSmax i a (hSbS i ha)
  have hsepb : ∀ a ∈ Sb 0, ∀ b ∈ Sb 1, ∀ d ∈ Sb 2, a + b + d ≠ 0 → 4 * τ ≤ |a + b + d| :=
    fun a ha b hb d hd => hsep a (hSbS 0 ha) b (hSbS 1 hb) d (hSbS 2 hd)
  have hlow := finite_contradiction_lower hconf hH.ne' Sb hSmaxb hsepb hητ hη8 hR hτ hSmax0 hθ0
    hg0 hremb hfar d01 d02 d12
  rw [hθC] at hlow
  -- the sums of the cluster weights
  have hs : ∀ i, ∑ a ∈ Sb i, ((clus (A i) (Yh X l0 l1 H i) τ a).card : ℝ) / (A i).card ≤
      1 - f i := by
    intro i
    rw [hf]
    exact sum_beta_le (A i) (Yh X l0 l1 H i) (Sb i) τ R (ha i)
      (fun a ha b hb hab => hgap i a (hSbS i ha) b (hSbS i hb) hab)
      (fun a ha => by have := hSmaxb i a ha; linarith)
  -- the normalized cluster counts
  obtain ⟨u, hu⟩ : ∃ u : ℝ × ℝ × ℝ → ℝ, u = fun z => σ0 / (1 + κ) *
      ((stripTriples (clus (A 0) (Yh X l0 l1 H 0) τ z.1) (clus (A 1) (Yh X l0 l1 H 1) τ z.2.1)
        (clus (A 2) (Yh X l0 l1 H 2) τ z.2.2)).card : ℝ) / tri A := ⟨_, rfl⟩
  have hu0 : ∀ z, 0 ≤ u z := fun z => by
    rw [hu]
    have : 0 ≤ σ0 / (1 + κ) := by
      have : (0 : ℝ) < σ0 := by linarith
      positivity
    positivity
  have hcube : ∀ z ∈ zeroTriples (Sb 0) (Sb 1) (Sb 2), u z ^ 3 ≤
      (((clus (A 0) (Yh X l0 l1 H 0) τ z.1).card : ℝ) / (A 0).card *
        (((clus (A 1) (Yh X l0 l1 H 1) τ z.2.1).card : ℝ) / (A 1).card) *
        (((clus (A 2) (Yh X l0 l1 H 2) τ z.2.2).card : ℝ) / (A 2).card)) ^ 2 := by
    intro z hz
    obtain ⟨⟨hz0, hz1, hz2⟩, -⟩ := mem_zeroTriples.mp hz
    have hB := hsub ![clus (A 0) (Yh X l0 l1 H 0) τ z.1, clus (A 1) (Yh X l0 l1 H 1) τ z.2.1,
      clus (A 2) (Yh X l0 l1 H 2) τ z.2.2] (fun i => by
        fin_cases i <;> exact clus_subset _ _ _ _) (fun i => by
        fin_cases i
        · exact hSbbig 0 _ hz0
        · exact hSbbig 1 _ hz1
        · exact hSbbig 2 _ hz2)
    rw [hu]
    exact cube_bound (by linarith) hκ0 he (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (hai 0) (hai 1) (hai 2) hB hext
  have conc := concentration (Sb 0) (Sb 1) (Sb 2)
    (fun a => ((clus (A 0) (Yh X l0 l1 H 0) τ a).card : ℝ) / (A 0).card)
    (fun a => ((clus (A 1) (Yh X l0 l1 H 1) τ a).card : ℝ) / (A 1).card)
    (fun a => ((clus (A 2) (Yh X l0 l1 H 2) τ a).card : ℝ) / (A 2).card)
    (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (f 0) (f 1) (f 2) (hf0 0) (hf0 1) (hf0 2) (hs 0) (hs 1) (hs 2) u hu0 hcube
  obtain ⟨c0, c1, c2, c3⟩ := conc
  set m := ∑ z ∈ zeroTriples (Sb 0) (Sb 1) (Sb 2), u z with hm
  have n1 : σ0 / (1 + κ) * (1 - ξ / 4 - 3 * C * g ^ 2) ≤ m := by
    have e1 : m = σ0 / (1 + κ) * (∑ z ∈ zeroTriples (Sb 0) (Sb 1) (Sb 2),
        ((stripTriples (clus (A 0) (Yh X l0 l1 H 0) τ z.1) (clus (A 1) (Yh X l0 l1 H 1) τ z.2.1)
          (clus (A 2) (Yh X l0 l1 H 2) τ z.2.2)).card : ℝ)) / tri A := by
      rw [hm, hu, Finset.mul_sum, Finset.sum_div]
    rw [e1, le_div_iff₀ he]
    have hσ'0 : 0 ≤ σ0 / (1 + κ) := by
      have : (0 : ℝ) < σ0 := by linarith
      positivity
    have := mul_le_mul_of_nonneg_left hlow hσ'0
    linarith
  have n2 : m ≤ 1 - 2 / 3 * g := by
    have : g ≤ 3 / 2 * (1 - m) := by
      rw [hg]
      refine max_le ?_ (max_le ?_ ?_) <;> linarith
    linarith
  by_cases hex : ∃ z ∈ zeroTriples (Sb 0) (Sb 1) (Sb 2), 1 - δ / 2 < u z
  · obtain ⟨z, hz, hzu⟩ := hex
    obtain ⟨⟨hz0, hz1, hz2⟩, hzs⟩ := mem_zeroTriples.mp hz
    have hle : ∀ i (a : ℝ), ((clus (A i) (Yh X l0 l1 H i) τ a).card : ℝ) / (A i).card ≤ 1 :=
      fun i a => by
        rw [div_le_one (hai i)]
        exact_mod_cast Finset.card_le_card (clus_subset _ _ _ _)
    obtain ⟨b0, b1, b2⟩ := heavy_of_u hzu hδ0 (by linarith)
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (hle 0 z.1) (hle 1 z.2.1) (hle 2 z.2.2) (hcube z hz)
    have hbig : ∀ i, (1 - δ) * (A i).card ≤
        ((clus (A i) (Yh X l0 l1 H i) τ (![z.1, z.2.1, z.2.2] i)).card : ℝ) := by
      intro i
      fin_cases i
      · have := (lt_div_iff₀ (hai 0)).mp b0; exact this.le
      · have := (lt_div_iff₀ (hai 1)).mp b1; exact this.le
      · have := (lt_div_iff₀ (hai 2)).mp b2; exact this.le
    obtain ⟨l0', l1', hw⟩ := wit_half_of_clusters hconf.strip hconf.ne hconf.ratio hη0 hH hτ4
      hηS ![z.1, z.2.1, z.2.2] hzs (fun i => by
        fin_cases i
        · exact hSmaxb 0 _ hz0
        · exact hSmaxb 1 _ hz1
        · exact hSmaxb 2 _ hz2) hbig
    exact hmin l0' l1' hw
  · push Not at hex
    exact finite_contradiction_numeric hC8 hδ hξ hσ'1 hσ'2 hg0 hgδ n1 n2 c3
      (sum_sq_le_of_le _ u _ hu0 hex)

end ThreeStrips

end BLBC
