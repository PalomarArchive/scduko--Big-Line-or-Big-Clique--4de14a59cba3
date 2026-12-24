/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.Counting
public import BLBC.Empirical

@[expose] public section

/-!
# Lemma 9 (atomless block): ranks and finite counting

Paper reference: §5.1, proof of Lemma 9 (normalized ranks `Q_n(t)`), and §2.2 (the pair bound and
the quadratic lower bound on collinear triples).

The finite (single set) part of the proof of Lemma 9:
* the `i`-th smallest value `val V i` of a finite set of reals and the rank quantile
  `Qf V s = val V ⌈s |V|⌉`, with exact counts of values below or between such values;
* cells of normalized ranks `[a/m, (a+1)/m)` and their sizes;
* the ordered collinear triples `orderedTriples P x` (`x` increasing along the triple), the pair
  bound for them, and the quadratic lower bound;
* the counting step of the paper's "Choosing three intervals": if few cells are bad, then some
  three good cells in distinct coarse cells meet `Ω(n²)` ordered collinear triples
  (`exists_good_triple`).
-/

open Set

namespace BLBC

open scoped Classical

namespace AtomlessBlock

/-! ### The `i`-th smallest value -/

/-- The `i`-th smallest element (counting from `0`) of a finite set of reals, clamped at the
largest element (and `0` for the empty set). -/
noncomputable def val (V : Finset ℝ) (i : ℕ) : ℝ :=
  if h : 0 < V.card then V.orderEmbOfFin rfl ⟨min i (V.card - 1), by omega⟩ else 0

theorem val_of_lt {V : Finset ℝ} {i : ℕ} (hi : i < V.card) :
    val V i = V.orderEmbOfFin rfl ⟨i, hi⟩ := by
  have h : 0 < V.card := by omega
  simp only [val, h, dite_true]
  congr 2
  omega

theorem val_mem {V : Finset ℝ} (hV : 0 < V.card) (i : ℕ) : val V i ∈ V := by
  simp only [val, hV, dite_true]
  exact Finset.orderEmbOfFin_mem _ _ _

theorem val_mono (V : Finset ℝ) : Monotone (val V) := by
  intro i j hij
  by_cases h : 0 < V.card
  · simp only [val, h, dite_true]
    exact (V.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (by omega))
  · simp [val, h]

theorem val_lt {V : Finset ℝ} {i j : ℕ} (hij : i < j) (hj : j < V.card) : val V i < val V j := by
  rw [val_of_lt (hij.trans hj), val_of_lt hj]
  exact (V.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)

theorem val_lt_iff {V : Finset ℝ} {i j : ℕ} (_hi : i < V.card) (hj : j < V.card) :
    val V i < val V j ↔ i < j := by
  constructor
  · intro h
    by_contra h'
    exact absurd (val_mono V (not_lt.mp h')) (not_le.mpr h)
  · exact fun h => val_lt h hj

theorem val_le_iff {V : Finset ℝ} {i j : ℕ} (hi : i < V.card) (hj : j < V.card) :
    val V i ≤ val V j ↔ i ≤ j := by
  rw [← not_lt, val_lt_iff hj hi, not_lt]

theorem image_val (V : Finset ℝ) : (Finset.range V.card).image (val V) = V := by
  conv_rhs => rw [← Finset.image_orderEmbOfFin_univ V rfl]
  ext y
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, (val_of_lt hi).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, i.2, val_of_lt i.2⟩

theorem injOn_val (V : Finset ℝ) : InjOn (val V) (Finset.range V.card : Set ℕ) := by
  intro i hi j hj h
  simp only [Finset.coe_range, mem_Iio] at hi hj
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (val_lt hij hj).ne
  · exact hij
  · exact absurd h (val_lt hij hi).ne'

/-- Counting values of `V` with a property, by their indices. -/
theorem card_filter_eq_range (V : Finset ℝ) (q : ℝ → Prop) [DecidablePred q] :
    (V.filter q).card = ((Finset.range V.card).filter (fun i => q (val V i))).card := by
  conv_lhs => rw [← image_val V]
  rw [Finset.filter_image, Finset.card_image_of_injOn]
  exact (injOn_val V).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))

/-- Counting points of `P` through their values. -/
theorem card_filter_comp {P : Finset Pt} {x : Pt → ℝ} (hx : InjOn x P) (q : ℝ → Prop)
    [DecidablePred q] : (P.filter (fun p => q (x p))).card = ((P.image x).filter q).card := by
  rw [Finset.filter_image, Finset.card_image_of_injOn
    (hx.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]

theorem card_filter_lt_val {V : Finset ℝ} {i : ℕ} (hi : i < V.card) :
    (V.filter (· < val V i)).card = i := by
  rw [card_filter_eq_range]
  have : (Finset.range V.card).filter (fun j => val V j < val V i) = Finset.range i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj, h⟩; exact (val_lt_iff hj hi).mp h
    · intro hj; exact ⟨hj.trans hi, val_lt hj hi⟩
  rw [this, Finset.card_range]

theorem card_filter_Icc_val {V : Finset ℝ} {i j : ℕ} (hij : i ≤ j) (hj : j < V.card) :
    (V.filter (fun y => val V i ≤ y ∧ y ≤ val V j)).card = j + 1 - i := by
  rw [card_filter_eq_range]
  have : (Finset.range V.card).filter (fun l => val V i ≤ val V l ∧ val V l ≤ val V j) =
      Finset.Ico i (j + 1) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hl, h1, h2⟩
      exact ⟨(val_le_iff (by omega) hl).mp h1, by have := (val_le_iff hl hj).mp h2; omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, (val_le_iff (by omega) (by omega)).mpr h1,
        (val_le_iff (by omega) hj).mpr (by omega)⟩
  rw [this, Nat.card_Ico]

theorem card_filter_Ico_val {V : Finset ℝ} {i j : ℕ} (hij : i ≤ j) (hj : j < V.card) :
    (V.filter (fun y => val V i ≤ y ∧ y < val V j)).card = j - i := by
  rw [card_filter_eq_range]
  have : (Finset.range V.card).filter (fun l => val V i ≤ val V l ∧ val V l < val V j) =
      Finset.Ico i j := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hl, h1, h2⟩
      exact ⟨(val_le_iff (by omega) hl).mp h1, (val_lt_iff hl hj).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, (val_le_iff (by omega) (by omega)).mpr h1, val_lt h2 hj⟩
  rw [this, Nat.card_Ico]

/-! ### Ranks -/

/-- The rank (number of smaller elements) of a value in `V`. -/
noncomputable def rank (V : Finset ℝ) (y : ℝ) : ℕ := (V.filter (· < y)).card

theorem rank_val {V : Finset ℝ} {i : ℕ} (hi : i < V.card) : rank V (val V i) = i :=
  card_filter_lt_val hi

theorem exists_eq_val {V : Finset ℝ} {y : ℝ} (hy : y ∈ V) : ∃ i < V.card, val V i = y := by
  rw [← image_val V] at hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  exact ⟨i, Finset.mem_range.mp hi, rfl⟩

theorem rank_lt_card {V : Finset ℝ} {y : ℝ} (hy : y ∈ V) : rank V y < V.card := by
  obtain ⟨i, hi, rfl⟩ := exists_eq_val hy
  rw [rank_val hi]; exact hi

theorem val_rank {V : Finset ℝ} {y : ℝ} (hy : y ∈ V) : val V (rank V y) = y := by
  obtain ⟨i, hi, rfl⟩ := exists_eq_val hy
  rw [rank_val hi]

/-! ### Quantiles at normalized ranks -/

/-- The value at normalized rank `s`: `Q(s) = val V ⌈s |V|⌉` (clamped at the largest value). -/
noncomputable def Qf (V : Finset ℝ) (s : ℝ) : ℝ := val V ⌈s * V.card⌉₊

theorem Qf_mono (V : Finset ℝ) : Monotone (Qf V) := by
  intro s t hst
  exact val_mono V (Nat.ceil_mono (mul_le_mul_of_nonneg_right hst (Nat.cast_nonneg _)))

theorem Qf_mem {V : Finset ℝ} (hV : 0 < V.card) (s : ℝ) : Qf V s ∈ V := val_mem hV _

/-! ### Cells of normalized ranks -/

/-- Counting indices `i < N` with `i m < b N`. -/
theorem card_range_filter_mul_lt {N m b : ℕ} (hm : 0 < m) (hb : b ≤ m) :
    ((Finset.range N).filter (fun i => i * m < b * N)).card = ⌈(b : ℝ) * N / m⌉₊ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have : (Finset.range N).filter (fun i => i * m < b * N) = Finset.range ⌈(b : ℝ) * N / m⌉₊ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    rw [Nat.lt_ceil, lt_div_iff₀ hm']
    constructor
    · rintro ⟨-, h⟩; exact_mod_cast h
    · intro h
      have h' : i * m < b * N := by exact_mod_cast h
      refine ⟨?_, h'⟩
      by_contra hN
      push Not at hN
      have : N * m ≤ i * m := Nat.mul_le_mul_right m hN
      have : b * N ≤ m * N := Nat.mul_le_mul_right N hb
      nlinarith
  rw [this, Finset.card_range]

/-- The indices in cell `a` of `m` cells. -/
theorem card_cell {N m a : ℕ} (hm : 0 < m) (ha : a < m) :
    (((Finset.range N).filter (fun i => i * m / N = a)).card : ℝ) ≤ N / m + 1 ∧
      (N : ℝ) / m - 1 ≤ ((Finset.range N).filter (fun i => i * m / N = a)).card := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
      zero_div, zero_add, zero_le_one, zero_sub, Left.neg_nonpos_iff, true_and]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hsplit : (Finset.range N).filter (fun i => i * m < (a + 1) * N) =
      (Finset.range N).filter (fun i => i * m / N = a) ∪
        (Finset.range N).filter (fun i => i * m < a * N) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range]
    constructor
    · rintro ⟨hi, h⟩
      by_cases h' : i * m < a * N
      · exact Or.inr ⟨hi, h'⟩
      · left
        refine ⟨hi, ?_⟩
        push Not at h'
        have h1 : a ≤ i * m / N := (Nat.le_div_iff_mul_le hN).mpr (by linarith)
        have h2 : i * m / N < a + 1 := (Nat.div_lt_iff_lt_mul hN).mpr (by linarith)
        omega
    · rintro (⟨hi, h⟩ | ⟨hi, h⟩)
      · refine ⟨hi, ?_⟩
        have := Nat.lt_mul_div_succ (i * m) hN
        rw [h] at this
        nlinarith
      · exact ⟨hi, by nlinarith⟩
  have hdisj : Disjoint ((Finset.range N).filter (fun i => i * m / N = a))
      ((Finset.range N).filter (fun i => i * m < a * N)) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    have := Nat.div_mul_le_self (i * m) N
    rw [h1] at this
    nlinarith
  have hc := Finset.card_union_of_disjoint hdisj
  rw [← hsplit, card_range_filter_mul_lt hm (by omega),
    card_range_filter_mul_lt hm ha.le] at hc
  have e1 := Nat.le_ceil ((((a + 1 : ℕ) : ℝ)) * N / m)
  have e2 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) * N / m)
  have e3 := Nat.le_ceil (((a : ℕ) : ℝ) * N / m)
  have e4 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ ((a : ℕ) : ℝ) * N / m)
  have hc' : (⌈((a + 1 : ℕ) : ℝ) * N / m⌉₊ : ℝ) =
      ((Finset.range N).filter (fun i => i * m / N = a)).card + ⌈((a : ℕ) : ℝ) * N / m⌉₊ := by
    exact_mod_cast hc
  have hid : ((a + 1 : ℕ) : ℝ) * N / m = (a : ℝ) * N / m + N / m := by push_cast; ring
  rw [hid] at e1 e2 hc'
  constructor <;> linarith

/-! ### Cells of points -/

/-- The cell (of `m` cells of normalized rank) of a value of `V`. -/
noncomputable def cellOf (V : Finset ℝ) (m : ℕ) (y : ℝ) : ℕ := rank V y * m / V.card

/-- The points of `P` in cell `a` of `m` cells of normalized rank (in the order by `x`). -/
noncomputable def cellPts (P : Finset Pt) (x : Pt → ℝ) (m a : ℕ) : Finset Pt :=
  P.filter (fun p => cellOf (P.image x) m (x p) = a)

theorem cellOf_lt {V : Finset ℝ} {y : ℝ} (hy : y ∈ V) {m : ℕ} (hm : 0 < m) : cellOf V m y < m := by
  unfold cellOf
  have h := rank_lt_card hy
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  exact Nat.mul_lt_mul_of_pos_right h hm |>.trans_eq (Nat.mul_comm _ _)

theorem rank_mono (V : Finset ℝ) {y z : ℝ} (h : y ≤ z) : rank V y ≤ rank V z :=
  Finset.card_le_card (Finset.monotone_filter_right _ (fun _ _ hw => lt_of_lt_of_le hw h))

theorem cellOf_mono (V : Finset ℝ) (m : ℕ) {y z : ℝ} (h : y ≤ z) : cellOf V m y ≤ cellOf V m z :=
  Nat.div_le_div_right (Nat.mul_le_mul_right m (rank_mono V h))

theorem cellOf_div (V : Finset ℝ) {m₀ r : ℕ} (hr : 0 < r) (y : ℝ) :
    cellOf V (m₀ * r) y / r = cellOf V m₀ y := by
  unfold cellOf
  rw [Nat.div_div_eq_div_mul, ← Nat.mul_assoc, Nat.mul_div_mul_right _ _ hr]

theorem card_cellPts {P : Finset Pt} {x : Pt → ℝ} (hx : InjOn x P) {m a : ℕ} (hm : 0 < m)
    (ha : a < m) :
    ((cellPts P x m a).card : ℝ) ≤ P.card / m + 1 ∧
      (P.card : ℝ) / m - 1 ≤ (cellPts P x m a).card := by
  have hVN : (P.image x).card = P.card := Finset.card_image_of_injOn hx
  have : (cellPts P x m a).card =
      ((Finset.range P.card).filter (fun i => i * m / P.card = a)).card := by
    unfold cellPts
    rw [card_filter_comp hx (fun y => cellOf (P.image x) m y = a), card_filter_eq_range, hVN]
    congr 1
    refine Finset.filter_congr (fun i hi => ?_)
    rw [cellOf, rank_val (by rw [hVN]; exact Finset.mem_range.mp hi), hVN]
  rw [this]
  exact card_cell hm ha

theorem mem_cellPts_bounds {P : Finset Pt} {x : Pt → ℝ} {m a : ℕ} (hm : 0 < m) {p : Pt}
    (hp : p ∈ cellPts P x m a) :
    Qf (P.image x) (a / m) ≤ x p ∧ x p ≤ Qf (P.image x) ((a + 1) / m) := by
  have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
  have hc : cellOf (P.image x) m (x p) = a := (Finset.mem_filter.mp hp).2
  set V := P.image x with hV
  have hy : x p ∈ V := Finset.mem_image_of_mem x hpP
  set ρ := rank V (x p) with hρ
  have hN : 0 < V.card := Finset.card_pos.mpr ⟨_, hy⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  unfold cellOf at hc
  rw [← hρ] at hc
  have h1 : a * V.card ≤ ρ * m := by
    have := Nat.div_mul_le_self (ρ * m) V.card
    rw [hc] at this; exact this
  have h2 : ρ * m < (a + 1) * V.card := by
    have := Nat.lt_mul_div_succ (ρ * m) hN
    rw [hc] at this; linarith
  rw [← val_rank hy]
  constructor
  · apply val_mono
    rw [Nat.ceil_le, div_mul_eq_mul_div, div_le_iff₀ hm']
    exact_mod_cast h1
  · apply val_mono
    refine le_of_lt (Nat.lt_ceil.mpr ?_)
    rw [div_mul_eq_mul_div, lt_div_iff₀ hm']
    exact_mod_cast h2

/-! ### Ordered collinear triples -/

/-- Collinear triples of points of `P`, ordered by increasing `x`. -/
noncomputable def orderedTriples (P : Finset Pt) (x : Pt → ℝ) : Finset (Pt × Pt × Pt) :=
  (P ×ˢ P ×ˢ P).filter (fun t => x t.1 < x t.2.1 ∧ x t.2.1 < x t.2.2 ∧
    Collinear ℝ ({t.1, t.2.1, t.2.2} : Set Pt))

theorem mem_orderedTriples {P : Finset Pt} {x : Pt → ℝ} {t : Pt × Pt × Pt} :
    t ∈ orderedTriples P x ↔ (t.1 ∈ P ∧ t.2.1 ∈ P ∧ t.2.2 ∈ P) ∧ x t.1 < x t.2.1 ∧
      x t.2.1 < x t.2.2 ∧ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set Pt) := by
  simp only [orderedTriples, Finset.mem_filter, Finset.mem_product]

/-- The pair bound, for triples determined by a pair and a third point on its line. -/
theorem card_filter_le_of_line {k : ℕ} {P : Finset Pt} (hP : NoKCollinear k P)
    {T : Finset (Pt × Pt × Pt)} (f : Pt × Pt × Pt → Pt × Pt) (g : Pt × Pt × Pt → Pt)
    (hdet : ∀ t ∈ T, ∀ t' ∈ T, f t = f t' → g t = g t' → t = t')
    (hline : ∀ t ∈ T, (f t).1 ∈ P ∧ (f t).2 ∈ P ∧ (f t).1 ≠ (f t).2 ∧ g t ∈ P ∧
      g t ≠ (f t).1 ∧ g t ≠ (f t).2 ∧ g t ∈ line[ℝ, (f t).1, (f t).2])
    (X : Finset (Pt × Pt)) :
    (T.filter (fun t => f t ∈ X)).card ≤ (k - 3) * X.card := by
  calc (T.filter (fun t => f t ∈ X)).card
      ≤ (k - 3) * ((T.filter (fun t => f t ∈ X)).image f).card := by
        apply Finset.card_le_mul_card_image
        intro b hb
        obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp hb
        have ht₀T := (Finset.mem_filter.mp ht₀).1
        obtain ⟨h1, h2, h12, -⟩ := hline t₀ ht₀T
        calc _ ≤ (P.filter (fun r => r ≠ (f t₀).1 ∧ r ≠ (f t₀).2 ∧
                r ∈ line[ℝ, (f t₀).1, (f t₀).2])).card := by
              apply Finset.card_le_card_of_injOn g
              · intro t ht
                simp only [Finset.coe_filter, mem_ofPred_eq, Finset.mem_filter] at ht ⊢
                obtain ⟨⟨htT, -⟩, hft⟩ := ht
                obtain ⟨-, -, -, hg, hg1, hg2, hgl⟩ := hline t htT
                rw [hft] at hg1 hg2 hgl
                exact ⟨hg, hg1, hg2, hgl⟩
              · intro t ht t' ht' hgg
                simp only [Finset.coe_filter, mem_ofPred_eq, Finset.mem_filter] at ht ht'
                exact hdet t ht.1.1 t' ht'.1.1 (ht.2.trans ht'.2.symm) hgg
          _ ≤ k - 3 := pair_bound hP h1 h2 h12
    _ ≤ (k - 3) * X.card := by
        refine Nat.mul_le_mul_left _ (Finset.card_le_card ?_)
        intro b hb
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
        exact (Finset.mem_filter.mp ht).2

theorem orderedTriples_line {P : Finset Pt} {x : Pt → ℝ} {t : Pt × Pt × Pt}
    (ht : t ∈ orderedTriples P x) :
    t.2.2 ∈ line[ℝ, t.1, t.2.1] ∧ t.2.1 ∈ line[ℝ, t.1, t.2.2] ∧ t.1 ∈ line[ℝ, t.2.1, t.2.2] ∧
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  obtain ⟨-, h1, h2, hcol⟩ := mem_orderedTriples.mp ht
  have n12 : t.1 ≠ t.2.1 := fun h => by rw [h] at h1; exact lt_irrefl _ h1
  have n13 : t.1 ≠ t.2.2 := fun h => by rw [h] at h1; exact lt_irrefl _ (h1.trans h2)
  have n23 : t.2.1 ≠ t.2.2 := fun h => by rw [h] at h2; exact lt_irrefl _ h2
  refine ⟨hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) n12,
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) n13,
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) n23, n12, n13, n23⟩

theorem card_orderedTriples_filter_12 {k : ℕ} {P : Finset Pt} (hP : NoKCollinear k P)
    (x : Pt → ℝ) (X : Finset (Pt × Pt)) :
    ((orderedTriples P x).filter (fun t => (t.1, t.2.1) ∈ X)).card ≤ (k - 3) * X.card :=
  card_filter_le_of_line hP (fun t => (t.1, t.2.1)) (fun t => t.2.2)
    (fun t _ t' _ h1 h2 => by
      simp only [Prod.mk.injEq] at h1
      exact Prod.ext h1.1 (Prod.ext h1.2 h2))
    (fun t ht => by
      obtain ⟨⟨hp1, hp2, hp3⟩, -⟩ := mem_orderedTriples.mp ht
      obtain ⟨hl, -, -, n12, n13, n23⟩ := orderedTriples_line ht
      exact ⟨hp1, hp2, n12, hp3, n13.symm, n23.symm, hl⟩) X

theorem card_orderedTriples_filter_13 {k : ℕ} {P : Finset Pt} (hP : NoKCollinear k P)
    (x : Pt → ℝ) (X : Finset (Pt × Pt)) :
    ((orderedTriples P x).filter (fun t => (t.1, t.2.2) ∈ X)).card ≤ (k - 3) * X.card :=
  card_filter_le_of_line hP (fun t => (t.1, t.2.2)) (fun t => t.2.1)
    (fun t _ t' _ h1 h2 => by
      simp only [Prod.mk.injEq] at h1
      exact Prod.ext h1.1 (Prod.ext h2 h1.2))
    (fun t ht => by
      obtain ⟨⟨hp1, hp2, hp3⟩, -⟩ := mem_orderedTriples.mp ht
      obtain ⟨-, hl, -, n12, n13, n23⟩ := orderedTriples_line ht
      exact ⟨hp1, hp3, n13, hp2, n12.symm, n23, hl⟩) X

theorem card_orderedTriples_filter_23 {k : ℕ} {P : Finset Pt} (hP : NoKCollinear k P)
    (x : Pt → ℝ) (X : Finset (Pt × Pt)) :
    ((orderedTriples P x).filter (fun t => (t.2.1, t.2.2) ∈ X)).card ≤ (k - 3) * X.card :=
  card_filter_le_of_line hP (fun t => (t.2.1, t.2.2)) (fun t => t.1)
    (fun t _ t' _ h1 h2 => by
      simp only [Prod.mk.injEq] at h1
      exact Prod.ext h2 (Prod.ext h1.1 h1.2))
    (fun t ht => by
      obtain ⟨⟨hp1, hp2, hp3⟩, -⟩ := mem_orderedTriples.mp ht
      obtain ⟨-, -, hl, n12, n13, n23⟩ := orderedTriples_line ht
      exact ⟨hp2, hp3, n23, hp1, n12, n13, hl⟩) X

/-- Every collinear `3`-subset can be ordered by `x`. -/
theorem card_collinearTriples_le {P : Finset Pt} {x : Pt → ℝ} (hx : InjOn x P) :
    (collinearTriples P).card ≤ (orderedTriples P x).card := by
  refine Finset.card_le_card_of_surjOn (fun t => ({t.1, t.2.1, t.2.2} : Finset Pt)) ?_
  intro S hS
  simp only [collinearTriples, Finset.coe_filter, mem_ofPred_eq, Finset.mem_powersetCard] at hS
  obtain ⟨⟨hSP, hS3⟩, hcol⟩ := hS
  have key : ∀ p q r, p ∈ S → q ∈ S → r ∈ S → x p < x q → x q < x r →
      S ∈ (fun t : Pt × Pt × Pt => ({t.1, t.2.1, t.2.2} : Finset Pt)) ''
        (orderedTriples P x : Set (Pt × Pt × Pt)) := by
    intro p q r hp hq hr h1 h2
    have n12 : p ≠ q := fun h => by rw [h] at h1; exact lt_irrefl _ h1
    have n13 : p ≠ r := fun h => by rw [h] at h1; exact lt_irrefl _ (h1.trans h2)
    have n23 : q ≠ r := fun h => by rw [h] at h2; exact lt_irrefl _ h2
    have hsub : ({p, q, r} : Finset Pt) ⊆ S := by
      simp [Finset.insert_subset_iff, hp, hq, hr]
    have hc : ({p, q, r} : Finset Pt).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [n12, n13]), Finset.card_pair n23]
    have heq : ({p, q, r} : Finset Pt) = S :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hc, hS3])
    refine ⟨(p, q, r), ?_, heq⟩
    rw [Finset.mem_coe, mem_orderedTriples]
    refine ⟨⟨hSP hp, hSP hq, hSP hr⟩, h1, h2, ?_⟩
    have : (({p, q, r} : Finset Pt) : Set Pt) = ({p, q, r} : Set Pt) := by simp
    rw [← this, heq]
    exact hcol
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hS3
  have ha : a ∈ ({a, b, c} : Finset Pt) := by simp
  have hb : b ∈ ({a, b, c} : Finset Pt) := by simp
  have hc : c ∈ ({a, b, c} : Finset Pt) := by simp
  have xab : x a ≠ x b := fun h => hab (hx (hSP ha) (hSP hb) h)
  have xac : x a ≠ x c := fun h => hac (hx (hSP ha) (hSP hc) h)
  have xbc : x b ≠ x c := fun h => hbc (hx (hSP hb) (hSP hc) h)
  rcases lt_or_gt_of_ne xab with h1 | h1 <;> rcases lt_or_gt_of_ne xac with h2 | h2 <;>
    rcases lt_or_gt_of_ne xbc with h3 | h3
  · exact key a b c ha hb hc h1 h3
  · exact key a c b ha hc hb h2 h3
  · exact absurd (h1.trans h3) (not_lt.mpr h2.le)
  · exact key c a b hc ha hb h2 h1
  · exact key b a c hb ha hc h1 h2
  · exact absurd (h3.trans h1) (not_lt.mpr h2.le)
  · exact key b c a hb hc ha h3 h2
  · exact key c b a hc hb ha h3 h1

/-- The quadratic lower bound (§2.2) for ordered collinear triples. -/
theorem card_orderedTriples_ge {k M : ℕ} (hM : 1 ≤ M) {P : Finset Pt} (hP : InF k M P)
    {x : Pt → ℝ} (hx : InjOn x P) (hN : 8 * M ≤ P.card) :
    (P.card : ℝ) ^ 2 / (16 * M) ≤ (orderedTriples P x).card := by
  have h := (quadratic_triples hP).trans (card_collinearTriples_le hx)
  set N := P.card with hNdef
  set h2 := N / 2 with hh2
  set q := (N - h2) / M with hq
  have e1 : N ≤ 2 * h2 + 1 := by omega
  have e2 : N - h2 < (q + 1) * M := by
    have := Nat.lt_mul_div_succ (N - h2) (show 0 < M by omega)
    rw [← hq] at this; linarith
  have e3 : h2 ≤ N := by omega
  have e4 : 2 * h2 ≤ N := by omega
  have r4 : 2 * (h2 : ℝ) ≤ N := by exact_mod_cast e4
  have r1 : (N : ℝ) ≤ 2 * h2 + 1 := by exact_mod_cast e1
  have r2 : (N : ℝ) - h2 < (q + 1) * M := by
    have : ((N - h2 : ℕ) : ℝ) < ((q + 1) * M : ℕ) := by exact_mod_cast e2
    push_cast [e3] at this; linarith
  have r3 : ((h2 * q : ℕ) : ℝ) ≤ (orderedTriples P x).card := by exact_mod_cast h
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN' : 8 * (M : ℝ) ≤ N := by exact_mod_cast hN
  push_cast at r3
  rw [div_le_iff₀ (by positivity)]
  have hq' : (N : ℝ) / 2 - M ≤ q * M := by nlinarith
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hh0 : (0 : ℝ) ≤ h2 := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hq' hh0]

/-! ### The counting step of "Choosing three intervals" -/

theorem card_le_floor_add_one {α : Type*} {s : Finset α} {B : ℝ} (h : (s.card : ℝ) ≤ B + 1)
    (_hB : 0 ≤ B) :
    s.card ≤ ⌊B⌋₊ + 1 := by
  have : (s.card : ℝ) < ⌊B⌋₊ + 1 + 1 := by linarith [Nat.lt_floor_add_one B]
  have : s.card < ⌊B⌋₊ + 1 + 1 := by exact_mod_cast this
  omega

set_option maxHeartbeats 1000000 in
/-- **Counting step** (paper, proof of Lemma 9, "Choosing three intervals"). Cut the normalized
ranks into `m = m₀ r` cells, grouped into `m₀` coarse cells. If only a fraction `δ` of the cells
are bad, then three good cells in increasing, distinct coarse cells meet `Ω(n²)` collinear
triples. (Triples with a point in a bad cell, or with two points in one coarse cell, are few by
the pair bound.) -/
theorem exists_good_triple {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) {P : Finset Pt}
    (hP : InF k M P) {x : Pt → ℝ} (hx : InjOn x P) {m₀ r : ℕ} (hr : 0 < r)
    (hm₀ : 256 * (k - 3) * M ≤ m₀) (good : ℕ → Prop) [DecidablePred good] {δ : ℝ}
    (hδ : δ * (384 * ((k - 3 : ℕ) : ℝ) * M) ≤ 1)
    (hbad : (((Finset.range (m₀ * r)).filter (fun a => ¬ good a)).card : ℝ) ≤
      δ * ((m₀ * r : ℕ) : ℝ))
    (hN : 8 * M ≤ P.card) (hNm : m₀ * r ≤ P.card) :
    ∃ a b c, a < m₀ * r ∧ b < m₀ * r ∧ c < m₀ * r ∧ good a ∧ good b ∧ good c ∧
      a / r < b / r ∧ b / r < c / r ∧
      (P.card : ℝ) ^ 2 / (32 * M * ((m₀ * r : ℕ) : ℝ) ^ 3) ≤
        (stripTriples (cellPts P x (m₀ * r) a) (cellPts P x (m₀ * r) b)
          (cellPts P x (m₀ * r) c)).card := by
  obtain ⟨m, hm⟩ : ∃ m, m = m₀ * r := ⟨_, rfl⟩
  obtain ⟨N, hNd⟩ : ∃ N, N = P.card := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = k - 3 := ⟨_, rfl⟩
  rw [← hm, ← hNd]
  rw [← hm] at hbad
  rw [← hK] at hm₀ hδ
  rw [← hNd] at hN
  rw [← hm, ← hNd] at hNm
  have hK1 : 1 ≤ K := by omega
  have hm₀pos : 0 < m₀ := by
    have : 0 < 256 * K * M := Nat.mul_pos (Nat.mul_pos (by norm_num) hK1) hM
    omega
  have hmpos : 0 < m := by rw [hm]; exact Nat.mul_pos hm₀pos hr
  have hNpos : 0 < N := by omega
  set V := P.image x with hV
  have hVN : V.card = N := by rw [hNd]; exact Finset.card_image_of_injOn hx
  obtain ⟨cell, hcell⟩ : ∃ f : Pt → ℕ, f = fun p => cellOf V m (x p) := ⟨_, rfl⟩
  have hcell_lt : ∀ p ∈ P, cell p < m := fun p hp => by
    rw [hcell]; exact cellOf_lt (Finset.mem_image_of_mem x hp) hmpos
  have hcoarse : ∀ p, cell p / r = cellOf V m₀ (x p) := fun p => by
    rw [hcell, hm]; exact cellOf_div V hr _
  have hcmono : ∀ p q, x p < x q → cell p / r ≤ cell q / r := fun p q h => by
    rw [hcoarse, hcoarse]; exact cellOf_mono V m₀ h.le
  have hcellPts : ∀ a, cellPts P x m a = P.filter (fun p => cell p = a) := fun a => by
    rw [hcell]; rfl
  -- reals
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hm₀r : (0 : ℝ) < m₀ := by exact_mod_cast hm₀pos
  have hm₀big : 256 * (K : ℝ) * M ≤ m₀ := by exact_mod_cast hm₀
  have hNmr : (m : ℝ) ≤ N := by exact_mod_cast hNm
  have hm₀m : (m₀ : ℝ) ≤ m := by
    have : m₀ ≤ m := by rw [hm]; exact Nat.le_mul_of_pos_right m₀ hr
    exact_mod_cast this
  have hδ0 : 0 ≤ δ := by
    have : (0 : ℝ) ≤ δ * m := le_trans (Nat.cast_nonneg _) hbad
    exact nonneg_of_mul_nonneg_left this hmr
  -- triples
  set T := orderedTriples P x with hT
  have hTlow : (N : ℝ) ^ 2 / (16 * M) ≤ T.card := by
    rw [hNd]; exact card_orderedTriples_ge hM hP hx (by rw [← hNd]; exact hN)
  -- bad points
  obtain ⟨BadPts, hBadPts⟩ : ∃ B, B = P.filter (fun p => ¬ good (cell p)) := ⟨_, rfl⟩
  have hBP : (BadPts.card : ℝ) ≤ 2 * δ * N := by
    have h1 : BadPts.card ≤ (⌊(N : ℝ) / m⌋₊ + 1) *
        ((Finset.range m).filter (fun a => ¬ good a)).card := by
      refine le_trans (Finset.card_le_mul_card_image BadPts _ (f := cell) ?_)
        (Nat.mul_le_mul_left _ ?_)
      · intro a ha
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
        rw [hBadPts] at hp
        have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
        refine card_le_floor_add_one ?_ (by positivity)
        refine le_trans ?_ (hNd ▸ (card_cellPts hx hmpos (hcell_lt p hpP)).1)
        refine Nat.cast_le.mpr (Finset.card_le_card ?_)
        intro q hq
        rw [hcellPts]
        rw [hBadPts] at hq
        simp only [Finset.mem_filter] at hq ⊢
        exact ⟨hq.1.1, hq.2⟩
      · refine Finset.card_le_card (fun a ha => ?_)
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
        simp only [hBadPts, Finset.mem_filter, Finset.mem_range] at hp ⊢
        exact ⟨hcell_lt p hp.1, hp.2⟩
    have h2 : (BadPts.card : ℝ) ≤ ((N : ℝ) / m + 1) * (δ * m) := by
      have h1' : (BadPts.card : ℝ) ≤ ((⌊(N : ℝ) / m⌋₊ : ℝ) + 1) *
          (((Finset.range m).filter (fun a => ¬ good a)).card : ℝ) := by exact_mod_cast h1
      refine h1'.trans (mul_le_mul (by linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ N / m)])
        hbad (Nat.cast_nonneg _)
        (by positivity))
    have : ((N : ℝ) / m + 1) * (δ * m) = δ * (N + m) := by field_simp
    nlinarith
  -- pairs in a common coarse cell
  obtain ⟨SameC, hSameC⟩ : ∃ C, C = (P ×ˢ P).filter (fun pq => cell pq.1 / r = cell pq.2 / r) :=
    ⟨_, rfl⟩
  have hSC : (SameC.card : ℝ) ≤ ((N : ℝ) / m₀ + 1) * N := by
    have h1 : SameC.card ≤ (⌊(N : ℝ) / m₀⌋₊ + 1) * N := by
      refine le_trans (Finset.card_le_mul_card_image SameC _ (f := (Prod.fst : Pt × Pt → Pt)) ?_)
        (Nat.mul_le_mul_left _ ?_)
      · intro p hp
        obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hp
        rw [hSameC] at hpq
        have hpP : pq.1 ∈ P := (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).1
        refine card_le_floor_add_one ?_ (by positivity)
        have hcl : cellOf V m₀ (x pq.1) < m₀ := cellOf_lt (Finset.mem_image_of_mem x hpP) hm₀pos
        refine le_trans ?_ (hNd ▸ (card_cellPts hx hm₀pos hcl).1)
        refine Nat.cast_le.mpr ?_
        refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
        · intro w hw
          simp only [Finset.coe_filter, mem_ofPred_eq, hSameC, Finset.mem_filter,
            Finset.mem_product] at hw
          simp only [cellPts, Finset.coe_filter, mem_ofPred_eq]
          refine ⟨hw.1.1.2, ?_⟩
          rw [← hcoarse, ← hcoarse, ← hw.1.2, hw.2]
        · intro w hw w' hw' h
          simp only [Finset.coe_filter, mem_ofPred_eq, hSameC, Finset.mem_filter] at hw hw'
          exact Prod.ext (hw.2.trans hw'.2.symm) h
      · rw [hNd]
        refine Finset.card_le_card (fun p hp => ?_)
        obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hp
        rw [hSameC] at hpq
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).1
    have h1' : (SameC.card : ℝ) ≤ ((⌊(N : ℝ) / m₀⌋₊ : ℝ) + 1) * N := by exact_mod_cast h1
    exact h1'.trans (mul_le_mul_of_nonneg_right
      (by linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ N / m₀)]) hNr.le)
  -- good triples
  obtain ⟨GoodT, hGoodT⟩ : ∃ G, G = T.filter (fun t => good (cell t.1) ∧ good (cell t.2.1) ∧
      good (cell t.2.2) ∧ cell t.1 / r < cell t.2.1 / r ∧ cell t.2.1 / r < cell t.2.2 / r) :=
    ⟨_, rfl⟩
  obtain ⟨B1, hB1⟩ : ∃ B, B = T.filter (fun t => (t.1, t.2.1) ∈ BadPts ×ˢ P) := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ B, B = T.filter (fun t => (t.1, t.2.1) ∈ P ×ˢ BadPts) := ⟨_, rfl⟩
  obtain ⟨B3, hB3⟩ : ∃ B, B = T.filter (fun t => (t.1, t.2.2) ∈ P ×ˢ BadPts) := ⟨_, rfl⟩
  obtain ⟨B4, hB4⟩ : ∃ B, B = T.filter (fun t => (t.1, t.2.1) ∈ SameC) := ⟨_, rfl⟩
  obtain ⟨B5, hB5⟩ : ∃ B, B = T.filter (fun t => (t.2.1, t.2.2) ∈ SameC) := ⟨_, rfl⟩
  have hcover : T ⊆ GoodT ∪ (B1 ∪ (B2 ∪ (B3 ∪ (B4 ∪ B5)))) := by
    intro t ht
    have ht' := mem_orderedTriples.mp ht
    obtain ⟨⟨hp1, hp2, hp3⟩, h12, h23, -⟩ := ht'
    rw [hGoodT, hB1, hB2, hB3, hB4, hB5]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, hBadPts, hSameC]
    by_cases g1 : good (cell t.1)
    · by_cases g2 : good (cell t.2.1)
      · by_cases g3 : good (cell t.2.2)
        · by_cases c12 : cell t.1 / r < cell t.2.1 / r
          · by_cases c23 : cell t.2.1 / r < cell t.2.2 / r
            · exact Or.inl ⟨ht, g1, g2, g3, c12, c23⟩
            · have := hcmono _ _ h23
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, ⟨hp2, hp3⟩, by omega⟩))))
          · have := hcmono _ _ h12
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, ⟨hp1, hp2⟩, by omega⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, hp1, hp3, g3⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨ht, hp1, hp2, g2⟩))
    · exact Or.inr (Or.inl ⟨ht, ⟨hp1, g1⟩, hp2⟩)
  have hTle : T.card ≤ GoodT.card + (B1.card + (B2.card + (B3.card + (B4.card + B5.card)))) := by
    refine (Finset.card_le_card hcover).trans ?_
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
  have hNoK := hP.1
  have e1 : B1.card ≤ K * (BadPts.card * N) := by
    rw [hB1, hK, hNd, ← Finset.card_product]; exact card_orderedTriples_filter_12 hNoK x _
  have e2 : B2.card ≤ K * (N * BadPts.card) := by
    rw [hB2, hK, hNd, ← Finset.card_product]; exact card_orderedTriples_filter_12 hNoK x _
  have e3 : B3.card ≤ K * (N * BadPts.card) := by
    rw [hB3, hK, hNd, ← Finset.card_product]; exact card_orderedTriples_filter_13 hNoK x _
  have e4 : B4.card ≤ K * SameC.card := by
    rw [hB4, hK]; exact card_orderedTriples_filter_12 hNoK x _
  have e5 : B5.card ≤ K * SameC.card := by
    rw [hB5, hK]; exact card_orderedTriples_filter_23 hNoK x _
  have hGood : (N : ℝ) ^ 2 / (32 * M) ≤ GoodT.card := by
    have hTle' : (T.card : ℝ) ≤ GoodT.card + (B1.card + (B2.card + (B3.card + (B4.card +
        B5.card)))) := by exact_mod_cast hTle
    have e1' : (B1.card : ℝ) ≤ K * (BadPts.card * N) := by exact_mod_cast e1
    have e2' : (B2.card : ℝ) ≤ K * (N * BadPts.card) := by exact_mod_cast e2
    have e3' : (B3.card : ℝ) ≤ K * (N * BadPts.card) := by exact_mod_cast e3
    have e4' : (B4.card : ℝ) ≤ K * SameC.card := by exact_mod_cast e4
    have e5' : (B5.card : ℝ) ≤ K * SameC.card := by exact_mod_cast e5
    have hN₀ : (m₀ : ℝ) ≤ N := hm₀m.trans hNmr
    -- `K · |bad points| · N ≤ 2 K δ N² ≤ N²/(192 M)`
    have f1 : (K : ℝ) * (BadPts.card * N) ≤ N ^ 2 / (192 * M) := by
      have : (K : ℝ) * (BadPts.card * N) ≤ K * (2 * δ * N * N) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBP hNr.le) (by positivity)
      have hδ' : δ * (384 * K * M) ≤ 1 := by exact_mod_cast hδ
      rw [le_div_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_right hδ' (sq_nonneg (N : ℝ))]
    -- `K · |common coarse pairs| ≤ 2 K N²/m₀ ≤ N²/(128 M)`
    have f2 : (K : ℝ) * SameC.card ≤ N ^ 2 / (128 * M) := by
      have h1 : (SameC.card : ℝ) ≤ 2 * N ^ 2 / m₀ := by
        refine hSC.trans ?_
        rw [le_div_iff₀ hm₀r]
        have : ((N : ℝ) / m₀ + 1) * N * m₀ = N * N + N * m₀ := by field_simp
        rw [this]; nlinarith
      have h2 : (K : ℝ) * (2 * N ^ 2 / m₀) ≤ N ^ 2 / (128 * M) := by
        rw [mul_div_assoc', div_le_div_iff₀ hm₀r (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left hm₀big (sq_nonneg (N : ℝ))]
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
    have : (N : ℝ) ^ 2 / (16 * M) = N ^ 2 / (32 * M) + 3 * (N ^ 2 / (192 * M)) +
        2 * (N ^ 2 / (128 * M)) + N ^ 2 / (64 * M) - N ^ 2 / (64 * M) - N ^ 2 / (64 * M) +
        N ^ 2 / (64 * M) := by field_simp; ring
    have hpos : 0 ≤ (N : ℝ) ^ 2 / (64 * M) := div_nonneg (sq_nonneg _) (by linarith)
    nlinarith
  -- pigeonhole
  have hmaps : ∀ t ∈ GoodT, (cell t.1, cell t.2.1, cell t.2.2) ∈
      Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m := by
    intro t ht
    rw [hGoodT] at ht
    obtain ⟨⟨hp1, hp2, hp3⟩, -⟩ := mem_orderedTriples.mp (Finset.mem_filter.mp ht).1
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨hcell_lt _ hp1, hcell_lt _ hp2, hcell_lt _ hp3⟩
  have hcardt : ((Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m).card : ℝ) = (m : ℝ) ^ 3 := by
    simp only [Finset.card_product, Finset.card_range]; push_cast; ring
  obtain ⟨y, -, hy⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps
    ⟨(0, 0, 0), by simp [hmpos]⟩ (b := (N : ℝ) ^ 2 / (32 * M * (m : ℝ) ^ 3)) (by
      rw [nsmul_eq_mul, hcardt]
      refine le_trans (le_of_eq ?_) hGood
      field_simp)
  have hpos : 0 < (N : ℝ) ^ 2 / (32 * M * (m : ℝ) ^ 3) :=
    div_pos (by positivity) (mul_pos (by linarith) (by positivity))
  obtain ⟨t₀, ht₀⟩ : (GoodT.filter (fun t => (cell t.1, cell t.2.1, cell t.2.2) = y)).Nonempty := by
    rw [← Finset.card_pos]
    exact_mod_cast hpos.trans_le hy
  obtain ⟨ht₀G, hy₀⟩ := Finset.mem_filter.mp ht₀
  rw [hGoodT] at ht₀G
  obtain ⟨ht₀T, g1, g2, g3, c12, c23⟩ := Finset.mem_filter.mp ht₀G
  obtain ⟨⟨hq1, hq2, hq3⟩, -⟩ := mem_orderedTriples.mp ht₀T
  rw [← hy₀] at hy
  refine ⟨cell t₀.1, cell t₀.2.1, cell t₀.2.2, hcell_lt _ hq1, hcell_lt _ hq2, hcell_lt _ hq3,
    g1, g2, g3, c12, c23, hy.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))⟩
  intro t ht
  obtain ⟨htG, hty⟩ := Finset.mem_filter.mp ht
  rw [hGoodT] at htG
  have htT := (Finset.mem_filter.mp htG).1
  simp only [Prod.mk.injEq] at hty
  obtain ⟨ha, hb, hc⟩ := hty
  obtain ⟨⟨hp1, hp2, hp3⟩, -, -, hcol⟩ := mem_orderedTriples.mp htT
  obtain ⟨-, -, -, n12, n13, n23⟩ := orderedTriples_line htT
  simp only [stripTriples, Finset.mem_filter, Finset.mem_product, hcellPts]
  exact ⟨⟨⟨hp1, ha⟩, ⟨hp2, hb⟩, ⟨hp3, hc⟩⟩, n12, n13, n23, hcol⟩

end AtomlessBlock

end BLBC
