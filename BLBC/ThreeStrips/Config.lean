/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.Counting
public import BLBC.ThreeStrips.Concentration

@[expose] public section

/-!
# Proposition 8 (three strips): configurations and the finite geometry

Paper reference: §4, proof of Proposition 8.

We work in coordinates where the strip coordinate is `p.1`; `BLBC/ThreeStrips.lean` reduces the
general affine coordinate to this case. Contents:
* `tri A`: the number of counted triples `stripTriples (A 0) (A 1) (A 2)`;
* `Conf`: the hypotheses of the proposition for one configuration;
* `det3`: the collinearity determinant, and the relation (4.4) for weighted heights
  (`kappa_rel`);
* the pair bound for triples (`e ≤ K aᵢ aⱼ`, `tri_le_pairs`);
* `Wit`: a common line `y = l₀ + l₁ x` with `|wᵢ (y - l₀ - l₁ x)| ≤ H` on a `(1 - δ)` fraction
  of each `Aᵢ`; `exists_good_H` chooses `H > 0` such that `H` works and `H/2` does not
  (replacing the exact minimization in the paper).
-/

open Set

namespace BLBC

open scoped Classical

namespace ThreeStrips

/-! ### Definitions -/

/-- The number of counted triples. -/
noncomputable def tri (A : Fin 3 → Finset Pt) : ℕ := (stripTriples (A 0) (A 1) (A 2)).card

/-- The hypotheses of Proposition 8 for one configuration, with strip coordinate `p.1`. -/
structure Conf (k M : ℕ) (c η : ℝ) (P : Finset Pt) (A : Fin 3 → Finset Pt) (X r : Fin 3 → ℝ) :
    Prop where
  inF : InF k M P
  sub : ∀ i, A i ⊆ P
  dens : ∀ i, c * P.card ≤ (A i).card
  strip : ∀ i, ∀ p ∈ A i, |p.1 - X i| ≤ r i
  ne : ∀ i j, i ≠ j → X i ≠ X j
  ratio : ∀ i j, i ≠ j → r i ≤ η * |X i - X j|

/-- The weights `wᵢ = X_{i+1} - X_{i+2}` (cyclically). -/
noncomputable def wt (X : Fin 3 → ℝ) : Fin 3 → ℝ := ![X 1 - X 2, X 2 - X 0, X 0 - X 1]

@[simp] theorem wt_zero (X : Fin 3 → ℝ) : wt X 0 = X 1 - X 2 := rfl
@[simp] theorem wt_one (X : Fin 3 → ℝ) : wt X 1 = X 2 - X 0 := rfl
@[simp] theorem wt_two (X : Fin 3 → ℝ) : wt X 2 = X 0 - X 1 := rfl

/-- The normalized signed height `Yᵢ(p) = wᵢ (y - l₀ - l₁ x) / H`. -/
noncomputable def Yh (X : Fin 3 → ℝ) (l0 l1 H : ℝ) (i : Fin 3) (p : Pt) : ℝ :=
  wt X i * (p.2 - (l0 + l1 * p.1)) / H

/-- The line `y = l₀ + l₁ x` and the width `H` retain a `(1-δ)` fraction of every `Aᵢ`. -/
def Wit (A : Fin 3 → Finset Pt) (X : Fin 3 → ℝ) (δ H l0 l1 : ℝ) : Prop :=
  ∀ i, (1 - δ) * (A i).card ≤
    (((A i).filter (fun p => |wt X i * (p.2 - (l0 + l1 * p.1))| ≤ H)).card : ℝ)

theorem wt_ne_zero {X : Fin 3 → ℝ} (hne : ∀ i j, i ≠ j → X i ≠ X j) (i : Fin 3) : wt X i ≠ 0 := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, wt_zero,
    wt_one, wt_two, ne_eq, sub_eq_zero]
  · exact hne 1 2 (by decide)
  · exact hne 2 0 (by decide)
  · exact hne 0 1 (by decide)

theorem abs_Yh_le_one_iff {X : Fin 3 → ℝ} {l0 l1 H : ℝ} (hH : 0 < H) (i : Fin 3) (p : Pt) :
    |Yh X l0 l1 H i p| ≤ 1 ↔ |wt X i * (p.2 - (l0 + l1 * p.1))| ≤ H := by
  rw [Yh, abs_div, abs_of_pos hH, div_le_one hH]

/-! ### The collinearity determinant -/

/-- Twice the signed area of the triangle `p q s`. -/
def det3 (p q s : Pt) : ℝ := (q.1 - p.1) * (s.2 - p.2) - (s.1 - p.1) * (q.2 - p.2)

theorem det3_eq_zero_of_collinear {p q s : Pt} (h : Collinear ℝ ({p, q, s} : Set Pt)) :
    det3 p q s = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := p) (by simp)).mp h
  obtain ⟨a, ha⟩ := hv q (by simp)
  obtain ⟨b, hb⟩ := hv s (by simp)
  have hq1 : q.1 = a * v.1 + p.1 := by rw [ha]; simp
  have hq2 : q.2 = a * v.2 + p.2 := by rw [ha]; simp
  have hs1 : s.1 = b * v.1 + p.1 := by rw [hb]; simp
  have hs2 : s.2 = b * v.2 + p.2 := by rw [hb]; simp
  unfold det3
  rw [hq1, hq2, hs1, hs2]
  ring

theorem mem_line_of_det3_eq_zero {p q s : Pt} (hpq : p ≠ q) (h : det3 p q s = 0) :
    s ∈ line[ℝ, p, q] := by
  unfold det3 at h
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
    have h2' : q.2 - p.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
    have hs1 : s.1 = p.1 := by
      rw [← h1, sub_self, zero_mul, zero_sub, neg_eq_zero] at h
      rcases mul_eq_zero.mp h with h | h
      · linarith
      · exact absurd h h2'
    have : s = AffineMap.lineMap p q ((s.2 - p.2) / (q.2 - p.2)) := by
      rw [AffineMap.lineMap_apply]
      refine Prod.ext ?_ ?_
      · simp [← h1, hs1]
      · simp only [vsub_eq_sub, vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub,
          smul_eq_mul]
        rw [div_mul_cancel₀ _ h2']
        ring
    rw [this]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · have h1' : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have : s = AffineMap.lineMap p q ((s.1 - p.1) / (q.1 - p.1)) := by
      rw [AffineMap.lineMap_apply]
      refine Prod.ext ?_ ?_
      · simp only [vsub_eq_sub, vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.fst_sub,
          smul_eq_mul]
        rw [div_mul_cancel₀ _ h1']
        ring
      · simp only [vsub_eq_sub, vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub,
          smul_eq_mul]
        have key : (s.1 - p.1) / (q.1 - p.1) * (q.2 - p.2) = s.2 - p.2 := by
          rw [div_mul_eq_mul_div, div_eq_iff h1']
          linarith
        linarith
    rw [this]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

/-- A set of at least `k` points of a set without `k` collinear points contains a triple with
nonzero determinant. -/
theorem exists_det3_ne {k : ℕ} (hk : 2 ≤ k) {P B : Finset Pt} (hP : NoKCollinear k P)
    (hB : B ⊆ P) (hcard : k ≤ B.card) : ∃ p ∈ B, ∃ q ∈ B, ∃ s ∈ B, det3 p q s ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨S, hSB, hSc⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  apply hP S (hSB.trans hB) hSc
  apply collinear_of_subset_line (p := p) (q := q)
  intro s hs
  exact mem_line_of_det3_eq_zero hpq (h p (hSB hp) q (hSB hq) s (hSB hs))

/-- The determinant in terms of the heights above any line `y = l₀ + l₁ x`. -/
theorem det3_heights (p q s : Pt) (l0 l1 : ℝ) :
    det3 p q s = -((q.1 - s.1) * (p.2 - (l0 + l1 * p.1)) + (s.1 - p.1) * (q.2 - (l0 + l1 * q.1)) +
      (p.1 - q.1) * (s.2 - (l0 + l1 * s.1))) := by
  unfold det3; ring

/-- **(4.4)**: the weighted heights of a counted triple satisfy
`κ₀ Y₀ + κ₁ Y₁ + κ₂ Y₂ = 0` with `|κᵢ - 1| ≤ 2η`. -/
theorem kappa_rel {X r : Fin 3 → ℝ} {η : ℝ} (hne : ∀ i j, i ≠ j → X i ≠ X j)
    (hratio : ∀ i j, i ≠ j → r i ≤ η * |X i - X j|) {p q s : Pt} (hp : |p.1 - X 0| ≤ r 0)
    (hq : |q.1 - X 1| ≤ r 1) (hs : |s.1 - X 2| ≤ r 2) (hcol : det3 p q s = 0)
    (l0 l1 H : ℝ) (hH : H ≠ 0) :
    ∃ κ0 κ1 κ2 : ℝ, |κ0 - 1| ≤ 2 * η ∧ |κ1 - 1| ≤ 2 * η ∧ |κ2 - 1| ≤ 2 * η ∧
      κ0 * Yh X l0 l1 H 0 p + κ1 * Yh X l0 l1 H 1 q + κ2 * Yh X l0 l1 H 2 s = 0 := by
  have w0 := wt_ne_zero hne 0
  have w1 := wt_ne_zero hne 1
  have w2 := wt_ne_zero hne 2
  simp only [wt_zero, wt_one, wt_two] at w0 w1 w2
  have hw0 : X 1 - X 2 ≠ 0 := w0
  have hw1 : X 2 - X 0 ≠ 0 := w1
  have hw2 : X 0 - X 1 ≠ 0 := w2
  refine ⟨(q.1 - s.1) / (X 1 - X 2), (s.1 - p.1) / (X 2 - X 0), (p.1 - q.1) / (X 0 - X 1),
    ?_, ?_, ?_, ?_⟩
  · have h1 := hratio 1 2 (by decide)
    have h2 := hratio 2 1 (by decide)
    rw [abs_sub_comm (X 2)] at h2
    rw [div_sub_one hw0, abs_div, div_le_iff₀ (abs_pos.mpr hw0)]
    calc |q.1 - s.1 - (X 1 - X 2)| = |(q.1 - X 1) - (s.1 - X 2)| := by ring_nf
      _ ≤ |q.1 - X 1| + |s.1 - X 2| := abs_sub _ _
      _ ≤ 2 * η * |X 1 - X 2| := by linarith
  · have h1 := hratio 2 0 (by decide)
    have h2 := hratio 0 2 (by decide)
    rw [abs_sub_comm (X 0)] at h2
    rw [div_sub_one hw1, abs_div, div_le_iff₀ (abs_pos.mpr hw1)]
    calc |s.1 - p.1 - (X 2 - X 0)| = |(s.1 - X 2) - (p.1 - X 0)| := by ring_nf
      _ ≤ |s.1 - X 2| + |p.1 - X 0| := abs_sub _ _
      _ ≤ 2 * η * |X 2 - X 0| := by linarith
  · have h1 := hratio 0 1 (by decide)
    have h2 := hratio 1 0 (by decide)
    rw [abs_sub_comm (X 1)] at h2
    rw [div_sub_one hw2, abs_div, div_le_iff₀ (abs_pos.mpr hw2)]
    calc |p.1 - q.1 - (X 0 - X 1)| = |(p.1 - X 0) - (q.1 - X 1)| := by ring_nf
      _ ≤ |p.1 - X 0| + |q.1 - X 1| := abs_sub _ _
      _ ≤ 2 * η * |X 0 - X 1| := by linarith
  · have := det3_heights p q s l0 l1
    rw [hcol] at this
    simp only [Yh, wt_zero, wt_one, wt_two]
    have t0 : (q.1 - s.1) / (X 1 - X 2) * ((X 1 - X 2) * (p.2 - (l0 + l1 * p.1)) / H) =
        (q.1 - s.1) * (p.2 - (l0 + l1 * p.1)) / H := by field_simp
    have t1 : (s.1 - p.1) / (X 2 - X 0) * ((X 2 - X 0) * (q.2 - (l0 + l1 * q.1)) / H) =
        (s.1 - p.1) * (q.2 - (l0 + l1 * q.1)) / H := by field_simp
    have t2 : (p.1 - q.1) / (X 0 - X 1) * ((X 0 - X 1) * (s.2 - (l0 + l1 * s.1)) / H) =
        (p.1 - q.1) * (s.2 - (l0 + l1 * s.1)) / H := by field_simp
    rw [t0, t1, t2, ← add_div, ← add_div, div_eq_zero_iff]
    left
    linarith

/-! ### The pair bound for triples -/

/-- Triples determined by two prescribed entries: at most `k - 3` choices of the third. -/
theorem card_fiber_triples {k : ℕ} {P : Finset Pt} (hP : NoKCollinear k P)
    (Tr : Finset (Pt × Pt × Pt)) (f : Pt × Pt × Pt → Pt × Pt) (g : Pt × Pt × Pt → Pt)
    (hfg : ∀ t ∈ Tr, ∀ t' ∈ Tr, f t = f t' → g t = g t' → t = t')
    (hmem : ∀ t ∈ Tr, (f t).1 ∈ P ∧ (f t).2 ∈ P ∧ (f t).1 ≠ (f t).2 ∧ g t ∈ P ∧
      g t ≠ (f t).1 ∧ g t ≠ (f t).2 ∧ g t ∈ line[ℝ, (f t).1, (f t).2])
    (C D : Finset Pt) :
    ((Tr.filter (fun t => (f t).1 ∈ C ∧ (f t).2 ∈ D)).card : ℝ) ≤ k * C.card * D.card := by
  have key : (Tr.filter (fun t => (f t).1 ∈ C ∧ (f t).2 ∈ D)).card ≤
      ∑ x ∈ C ×ˢ D, (Tr.filter (fun t => f t = x)).card := by
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card (fun t ht => ?_)
      simp only [Finset.mem_filter] at ht
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
      exact ⟨f t, ⟨ht.2.1, ht.2.2⟩, ht.1, rfl⟩
    · intro x _ y _ hxy
      simp only [Function.onFun]
      rw [Finset.disjoint_filter]
      intro t _ h1 h2
      exact hxy (h1.symm.trans h2)
  have hfib : ∀ x ∈ C ×ˢ D, (Tr.filter (fun t => f t = x)).card ≤ k := by
    intro x _
    by_cases hne : (Tr.filter (fun t => f t = x)).Nonempty
    · obtain ⟨t₀, ht₀⟩ := hne
      have ht₀' := Finset.mem_filter.mp ht₀
      obtain ⟨h1, h2, h3, -⟩ := hmem t₀ ht₀'.1
      rw [ht₀'.2] at h1 h2 h3
      have := pair_bound hP h1 h2 h3
      refine le_trans ?_ (this.trans (Nat.sub_le k 3))
      refine Finset.card_le_card_of_injOn g (fun t ht => ?_) (fun t ht t' ht' h => ?_)
      · have ht' := Finset.mem_filter.mp ht
        obtain ⟨-, -, -, h4, h5, h6, h7⟩ := hmem t ht'.1
        rw [ht'.2] at h5 h6 h7
        simp only [Finset.coe_filter, mem_ofPred_eq]
        exact ⟨h4, h5, h6, h7⟩
      · have h1 := Finset.mem_filter.mp ht
        have h2 := Finset.mem_filter.mp ht'
        exact hfg t h1.1 t' h2.1 (h1.2.trans h2.2.symm) h
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have : ((Tr.filter (fun t => (f t).1 ∈ C ∧ (f t).2 ∈ D)).card : ℝ) ≤
      ∑ _x ∈ C ×ˢ D, (k : ℝ) := by
    have := key.trans (Finset.sum_le_sum hfib)
    exact_mod_cast this
  rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul] at this
  push_cast at this
  linarith

theorem stripTriples_mem {A₁ A₂ A₃ : Finset Pt} {t : Pt × Pt × Pt} :
    t ∈ stripTriples A₁ A₂ A₃ ↔ (t.1 ∈ A₁ ∧ t.2.1 ∈ A₂ ∧ t.2.2 ∈ A₃) ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧
      t.2.1 ≠ t.2.2 ∧ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set Pt) := by
  simp [stripTriples, Finset.mem_product]

theorem collinear_perm {a b c : Pt} (h : Collinear ℝ ({a, b, c} : Set Pt)) :
    Collinear ℝ ({a, c, b} : Set Pt) ∧ Collinear ℝ ({b, c, a} : Set Pt) := by
  constructor
  · refine h.subset ?_
    intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto
  · refine h.subset ?_
    intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto

/-- Pair bound, entries `0, 1` prescribed. -/
theorem card_triples_01 {k : ℕ} {P : Finset Pt} (hP : NoKCollinear k P) {A₁ A₂ A₃ : Finset Pt}
    (h₁ : A₁ ⊆ P) (h₂ : A₂ ⊆ P) (h₃ : A₃ ⊆ P) (C D : Finset Pt) :
    (((stripTriples A₁ A₂ A₃).filter (fun t => t.1 ∈ C ∧ t.2.1 ∈ D)).card : ℝ) ≤
      k * C.card * D.card := by
  refine card_fiber_triples hP _ (fun t => (t.1, t.2.1)) (fun t => t.2.2) ?_ ?_ C D
  · intro t _ t' _ h1 h2
    simp only [Prod.mk.injEq] at h1
    exact Prod.ext h1.1 (Prod.ext h1.2 h2)
  · intro t ht
    obtain ⟨⟨m1, m2, m3⟩, n12, n13, n23, hcol⟩ := stripTriples_mem.mp ht
    exact ⟨h₁ m1, h₂ m2, n12, h₃ m3, Ne.symm n13, Ne.symm n23,
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) n12⟩

/-- Pair bound, entries `0, 2` prescribed. -/
theorem card_triples_02 {k : ℕ} {P : Finset Pt} (hP : NoKCollinear k P) {A₁ A₂ A₃ : Finset Pt}
    (h₁ : A₁ ⊆ P) (h₂ : A₂ ⊆ P) (h₃ : A₃ ⊆ P) (C D : Finset Pt) :
    (((stripTriples A₁ A₂ A₃).filter (fun t => t.1 ∈ C ∧ t.2.2 ∈ D)).card : ℝ) ≤
      k * C.card * D.card := by
  refine card_fiber_triples hP _ (fun t => (t.1, t.2.2)) (fun t => t.2.1) ?_ ?_ C D
  · intro t _ t' _ h1 h2
    simp only [Prod.mk.injEq] at h1
    exact Prod.ext h1.1 (Prod.ext h2 h1.2)
  · intro t ht
    obtain ⟨⟨m1, m2, m3⟩, n12, n13, n23, hcol⟩ := stripTriples_mem.mp ht
    exact ⟨h₁ m1, h₃ m3, n13, h₂ m2, Ne.symm n12, n23,
      (collinear_perm hcol).1.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) n13⟩

/-- Pair bound, entries `1, 2` prescribed. -/
theorem card_triples_12 {k : ℕ} {P : Finset Pt} (hP : NoKCollinear k P) {A₁ A₂ A₃ : Finset Pt}
    (h₁ : A₁ ⊆ P) (h₂ : A₂ ⊆ P) (h₃ : A₃ ⊆ P) (C D : Finset Pt) :
    (((stripTriples A₁ A₂ A₃).filter (fun t => t.2.1 ∈ C ∧ t.2.2 ∈ D)).card : ℝ) ≤
      k * C.card * D.card := by
  refine card_fiber_triples hP _ (fun t => (t.2.1, t.2.2)) (fun t => t.1) ?_ ?_ C D
  · intro t _ t' _ h1 h2
    simp only [Prod.mk.injEq] at h1
    exact Prod.ext h2 (Prod.ext h1.1 h1.2)
  · intro t ht
    obtain ⟨⟨m1, m2, m3⟩, n12, n13, n23, hcol⟩ := stripTriples_mem.mp ht
    exact ⟨h₂ m2, h₃ m3, n23, h₁ m1, n12, n13,
      (collinear_perm hcol).2.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) n23⟩

/-- `e ≤ K a₀ a₁`, `e ≤ K a₀ a₂`, `e ≤ K a₁ a₂`. -/
theorem tri_le_pairs {k : ℕ} {P : Finset Pt} (hP : NoKCollinear k P) {A : Fin 3 → Finset Pt}
    (hA : ∀ i, A i ⊆ P) :
    (tri A : ℝ) ≤ k * (A 0).card * (A 1).card ∧ (tri A : ℝ) ≤ k * (A 0).card * (A 2).card ∧
      (tri A : ℝ) ≤ k * (A 1).card * (A 2).card := by
  have e01 := card_triples_01 hP (hA 0) (hA 1) (hA 2) (A 0) (A 1)
  have e02 := card_triples_02 hP (hA 0) (hA 1) (hA 2) (A 0) (A 2)
  have e12 := card_triples_12 hP (hA 0) (hA 1) (hA 2) (A 1) (A 2)
  have f01 : (stripTriples (A 0) (A 1) (A 2)).filter (fun t => t.1 ∈ A 0 ∧ t.2.1 ∈ A 1) =
      stripTriples (A 0) (A 1) (A 2) :=
    Finset.filter_true_of_mem
      (fun t ht => ⟨(stripTriples_mem.mp ht).1.1, (stripTriples_mem.mp ht).1.2.1⟩)
  have f02 : (stripTriples (A 0) (A 1) (A 2)).filter (fun t => t.1 ∈ A 0 ∧ t.2.2 ∈ A 2) =
      stripTriples (A 0) (A 1) (A 2) :=
    Finset.filter_true_of_mem
      (fun t ht => ⟨(stripTriples_mem.mp ht).1.1, (stripTriples_mem.mp ht).1.2.2⟩)
  have f12 : (stripTriples (A 0) (A 1) (A 2)).filter (fun t => t.2.1 ∈ A 1 ∧ t.2.2 ∈ A 2) =
      stripTriples (A 0) (A 1) (A 2) :=
    Finset.filter_true_of_mem (fun t ht =>
      ⟨(stripTriples_mem.mp ht).1.2.1, (stripTriples_mem.mp ht).1.2.2⟩)
  rw [f01] at e01; rw [f02] at e02; rw [f12] at e12
  exact ⟨e01, e02, e12⟩

/-- `e³ ≤ K³ (a₀ a₁ a₂)²`. -/
theorem tri_cube_le {k : ℕ} {P : Finset Pt} (hP : NoKCollinear k P) {A : Fin 3 → Finset Pt}
    (hA : ∀ i, A i ⊆ P) :
    (tri A : ℝ) ^ 3 ≤ (k : ℝ) ^ 3 * ((A 0).card * (A 1).card * (A 2).card : ℝ) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := tri_le_pairs hP hA
  have e0 : (0 : ℝ) ≤ tri A := Nat.cast_nonneg _
  calc (tri A : ℝ) ^ 3 = tri A * tri A * tri A := by ring
    _ ≤ (k * (A 0).card * (A 1).card) * (k * (A 0).card * (A 2).card) *
        (k * (A 1).card * (A 2).card) := by
        gcongr
    _ = (k : ℝ) ^ 3 * ((A 0).card * (A 1).card * (A 2).card : ℝ) ^ 2 := by ring

/-! ### Choosing the common line and the width `H` -/

theorem exists_det3_lower (P : Finset Pt) :
    ∃ d > 0, ∀ p ∈ P, ∀ q ∈ P, ∀ s ∈ P, det3 p q s ≠ 0 → d ≤ |det3 p q s| := by
  by_cases hne : ((P ×ˢ P ×ˢ P).filter (fun t => det3 t.1 t.2.1 t.2.2 ≠ 0)).Nonempty
  · obtain ⟨t₀, ht₀, hmin⟩ := Finset.exists_min_image _ (fun t => |det3 t.1 t.2.1 t.2.2|) hne
    refine ⟨|det3 t₀.1 t₀.2.1 t₀.2.2|, abs_pos.mpr (Finset.mem_filter.mp ht₀).2, ?_⟩
    intro p hp q hq s hs h
    exact hmin (p, q, s)
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr ⟨hq, hs⟩⟩, h⟩)
  · refine ⟨1, one_pos, fun p hp q hq s hs h => ?_⟩
    exact absurd ⟨(p, q, s), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr ⟨hq, hs⟩⟩, h⟩⟩ hne

/-- Widths admitting a common line are bounded below (bounded collinearity). -/
theorem exists_H_lower {k : ℕ} (hk : 2 ≤ k) {P : Finset Pt} (hP : NoKCollinear k P)
    {A : Fin 3 → Finset Pt} (hA0 : A 0 ⊆ P) {X : Fin 3 → ℝ} (hw : wt X 0 ≠ 0) {δ : ℝ}
    (hk0 : (k : ℝ) ≤ (1 - δ) * (A 0).card) :
    ∃ h > 0, ∀ H l0 l1, Wit A X δ H l0 l1 → h ≤ H := by
  set D : ℝ := 2 * ∑ p ∈ P, |p.1| + 1 with hD
  have hD0 : 0 < D := by
    have : 0 ≤ ∑ p ∈ P, |p.1| := Finset.sum_nonneg (fun p _ => abs_nonneg _)
    linarith
  have hDle : ∀ p ∈ P, ∀ q ∈ P, |p.1 - q.1| ≤ D := by
    intro p hp q hq
    have h1 : |p.1| ≤ ∑ p ∈ P, |p.1| :=
      Finset.single_le_sum (f := fun p : Pt => |p.1|) (fun p _ => abs_nonneg _) hp
    have h2 : |q.1| ≤ ∑ p ∈ P, |p.1| :=
      Finset.single_le_sum (f := fun p : Pt => |p.1|) (fun p _ => abs_nonneg _) hq
    have := abs_sub p.1 q.1
    linarith
  obtain ⟨d, hd, hdle⟩ := exists_det3_lower P
  have hw0 : 0 < |wt X 0| := abs_pos.mpr hw
  refine ⟨|wt X 0| * d / (3 * D), by positivity, fun H l0 l1 hW => ?_⟩
  set B := (A 0).filter (fun p => |wt X 0 * (p.2 - (l0 + l1 * p.1))| ≤ H) with hB
  have hBk : k ≤ B.card := by
    have := hk0.trans (hW 0)
    exact_mod_cast this
  have hBP : B ⊆ P := (Finset.filter_subset _ _).trans hA0
  obtain ⟨p, hp, q, hq, s, hs, hdet⟩ := exists_det3_ne hk hP hBP hBk
  have he : ∀ x ∈ B, |x.2 - (l0 + l1 * x.1)| ≤ H / |wt X 0| := by
    intro x hx
    have := (Finset.mem_filter.mp hx).2
    rw [abs_mul] at this
    rw [le_div_iff₀ hw0]
    linarith
  have h1 := hdle p (hBP hp) q (hBP hq) s (hBP hs) hdet
  rw [det3_heights p q s l0 l1, abs_neg] at h1
  have hHw : 0 ≤ H / |wt X 0| := le_trans (abs_nonneg _) (he p hp)
  have b1 : |(q.1 - s.1) * (p.2 - (l0 + l1 * p.1))| ≤ D * (H / |wt X 0|) := by
    rw [abs_mul]
    exact mul_le_mul (hDle q (hBP hq) s (hBP hs)) (he p hp) (abs_nonneg _) hD0.le
  have b2 : |(s.1 - p.1) * (q.2 - (l0 + l1 * q.1))| ≤ D * (H / |wt X 0|) := by
    rw [abs_mul]
    exact mul_le_mul (hDle s (hBP hs) p (hBP hp)) (he q hq) (abs_nonneg _) hD0.le
  have b3 : |(p.1 - q.1) * (s.2 - (l0 + l1 * s.1))| ≤ D * (H / |wt X 0|) := by
    rw [abs_mul]
    exact mul_le_mul (hDle p (hBP hp) q (hBP hq)) (he s hs) (abs_nonneg _) hD0.le
  have htot := (abs_add_three _ _ _).trans (add_le_add (add_le_add b1 b2) b3)
  have : d ≤ 3 * D * (H / |wt X 0|) := by linarith
  rw [div_le_iff₀ (by positivity)]
  rw [mul_div_assoc'] at this
  rw [le_div_iff₀ hw0] at this
  linarith

/-- **Choice of the common line** (replacing the exact minimization of `H`): there are `H > 0`
and a line such that `H` admits the line but `H/2` admits no line. -/
theorem exists_good_H {k : ℕ} (hk : 2 ≤ k) {P : Finset Pt} (hP : NoKCollinear k P)
    {A : Fin 3 → Finset Pt} (hA : ∀ i, A i ⊆ P) {X : Fin 3 → ℝ} (hw : wt X 0 ≠ 0) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hk0 : (k : ℝ) ≤ (1 - δ) * (A 0).card) :
    ∃ H l0 l1 : ℝ, 0 < H ∧ Wit A X δ H l0 l1 ∧ ∀ l0' l1', ¬ Wit A X δ (H / 2) l0' l1' := by
  set H0 : ℝ := 1 + ∑ i : Fin 3, ∑ p ∈ P, |wt X i * p.2| with hH0
  have hH0pos : 0 < H0 := by
    have : 0 ≤ ∑ i : Fin 3, ∑ p ∈ P, |wt X i * p.2| :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun p _ => abs_nonneg _))
    linarith
  have hW0 : Wit A X δ H0 0 0 := by
    intro i
    have hfil : (A i).filter (fun p => |wt X i * (p.2 - (0 + 0 * p.1))| ≤ H0) = A i := by
      refine Finset.filter_true_of_mem (fun p hp => ?_)
      simp only [zero_mul, add_zero, sub_zero]
      have h1 : |wt X i * p.2| ≤ ∑ p ∈ P, |wt X i * p.2| :=
        Finset.single_le_sum (f := fun p : Pt => |wt X i * p.2|) (fun p _ => abs_nonneg _)
          (hA i hp)
      have h2 : ∑ p ∈ P, |wt X i * p.2| ≤ ∑ i : Fin 3, ∑ p ∈ P, |wt X i * p.2| :=
        Finset.single_le_sum (f := fun i : Fin 3 => ∑ p ∈ P, |wt X i * p.2|)
          (fun i _ => Finset.sum_nonneg (fun p _ => abs_nonneg _)) (Finset.mem_univ i)
      linarith
    rw [hfil]
    have : (0 : ℝ) ≤ (A i).card := Nat.cast_nonneg _
    nlinarith
  obtain ⟨h, hh, hlow⟩ := exists_H_lower hk hP (hA 0) hw hk0
  have hex : ∃ t : ℕ, ∀ l0 l1, ¬ Wit A X δ (H0 / 2 ^ (t + 1)) l0 l1 := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (H0 / h) (one_lt_two : (1 : ℝ) < 2)
    refine ⟨n, fun l0 l1 hW => ?_⟩
    have h1 := hlow _ _ _ hW
    have h2 : H0 < 2 ^ n * h := by rwa [div_lt_iff₀ hh] at hn
    have h3 : H0 / 2 ^ (n + 1) < h := by
      rw [div_lt_iff₀ (by positivity), pow_succ]
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) n]
    linarith
  classical
  refine ⟨H0 / 2 ^ (Nat.find hex), ?_⟩
  have hspec := Nat.find_spec hex
  rcases hfind : Nat.find hex with _ | s
  · refine ⟨0, 0, by simpa using hH0pos, by simpa using hW0, fun l0' l1' => ?_⟩
    have := hspec l0' l1'
    rw [hfind] at this
    simpa using this
  · have hmin := Nat.find_min hex (show s < Nat.find hex by omega)
    push Not at hmin
    obtain ⟨l0, l1, hW⟩ := hmin
    refine ⟨l0, l1, by positivity, hW, fun l0' l1' => ?_⟩
    have := hspec l0' l1'
    rw [hfind] at this
    rw [div_div, ← pow_succ]
    exact this

end ThreeStrips

end BLBC
