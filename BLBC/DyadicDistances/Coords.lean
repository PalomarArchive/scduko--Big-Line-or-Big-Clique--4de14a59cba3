/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.Counting
public import BLBC.Projective

@[expose] public section

/-!
# Lemma 4 (dyadic distances): coordinate systems and counting tools

Paper reference: §2.4, proof of Lemma 4.

The proof of Lemma 4 is carried out twice: once in the coordinates `(x, y)` and once in the
coordinates `J(x, y) = (1/x, y/x)`. Rather than transporting the point set by `J`, we keep the
original finite set `Q` (with its visibility structure, islands and collinearities) and only
change the coordinates in which the estimates are made. The interface `Coords Q X Y` records what
the estimates use:
* `X` is positive and injective on `Q`;
* along a segment `a r b` of points of `Q` both coordinates interpolate with the same parameter;
* the points of `Q` with `(X, Y)` in a product of intervals form an island of `Q`.

Both coordinate systems are projective images of affine coordinates (`coords_proj`).

This file also contains the finite counting tools: points on a line through two points
(`lineSet`, bounded by the pair bound), the island bound in multiplicative form, splitting by a
threshold, and the exceptional pairs `badPairs` of the paper.
-/

open Set

namespace BLBC

open scoped Classical Pointwise

namespace DyadicDistances


/-! ### Affine functions and coordinate systems -/

/-- `f` is affine along segments. -/
def IsAff (f : Pt → ℝ) : Prop :=
  ∀ (z w : Pt) (a b : ℝ), a + b = 1 → f (a • z + b • w) = a * f z + b * f w

theorem isAff_affineMap (x : Pt →ᵃ[ℝ] ℝ) : IsAff (fun z => x z) := by
  intro z w a b hab
  have := Convex.combo_affine_apply (f := x) (x := z) (y := w) hab
  simpa [smul_eq_mul] using this

theorem isAff_const (c : ℝ) : IsAff (fun _ => c) := by
  intro z w a b hab
  simp only
  rw [← add_mul, hab, one_mul]

/-- An abstract coordinate system on a finite set `Q` (see the module docstring). -/
structure Coords (Q : Finset Pt) (X Y : Pt → ℝ) : Prop where
  pos : ∀ p ∈ Q, 0 < X p
  inj : Set.InjOn X Q
  interp : ∀ a ∈ Q, ∀ r ∈ Q, ∀ b ∈ Q, Sbtw ℝ a r b → ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    X r = (1 - t) * X a + t * X b ∧ Y r = (1 - t) * Y a + t * Y b
  island : ∀ I₁ I₂ : Set ℝ, Convex ℝ I₁ → Convex ℝ I₂ →
    ∃ D : Set Pt, Convex ℝ D ∧ ∀ p ∈ Q, (X p ∈ I₁ ∧ Y p ∈ I₂ ↔ p ∈ D)

/-- Combination formula for a ratio of affine functions. -/
theorem proj_combo {α l : Pt → ℝ} (hα : IsAff α) (hl : IsAff l) {z w : Pt} (hz : 0 < l z)
    (hw : 0 < l w) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    0 < l (a • z + b • w) ∧
    α (a • z + b • w) / l (a • z + b • w) =
      (a * l z / (a * l z + b * l w)) * (α z / l z) +
        (b * l w / (a * l z + b * l w)) * (α w / l w) := by
  have hD : 0 < a * l z + b * l w := by
    rcases ha.lt_or_eq with ha' | ha'
    · have := mul_pos ha' hz
      have := mul_nonneg hb hw.le
      linarith
    · subst ha'
      have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hw
  rw [hα z w a b hab, hl z w a b hab]
  refine ⟨hD, ?_⟩
  field_simp

/-- Projective coordinates `(α/l, β/l)` form a coordinate system. -/
theorem coords_proj {Q : Finset Pt} {α β l : Pt → ℝ} (hα : IsAff α) (hβ : IsAff β)
    (hl : IsAff l) (hlQ : ∀ p ∈ Q, 0 < l p) {X Y : Pt → ℝ} (hX : ∀ p ∈ Q, X p = α p / l p)
    (hY : ∀ p ∈ Q, Y p = β p / l p) (hpos : ∀ p ∈ Q, 0 < X p) (hinj : Set.InjOn X Q) :
    Coords Q X Y where
  pos := hpos
  inj := hinj
  interp a ha r hr b hb h := by
    obtain ⟨t, ⟨ht0, ht1⟩, hrt⟩ := h.wbtw
    rw [AffineMap.lineMap_apply_module] at hrt
    have hla := hlQ a ha
    have hlb := hlQ b hb
    obtain ⟨hlr, hXr⟩ := proj_combo hα hl hla hlb (by linarith : (0:ℝ) ≤ 1 - t) ht0
      (by ring)
    obtain ⟨-, hYr⟩ := proj_combo hβ hl hla hlb (by linarith : (0:ℝ) ≤ 1 - t) ht0
      (by ring)
    set D := (1 - t) * l a + t * l b with hD
    have hDpos : 0 < D := by
      rw [hD, ← hl a b (1 - t) t (by ring)]; exact hlr
    refine ⟨t * l b / D, by positivity, ?_, ?_, ?_⟩
    · rw [div_le_one hDpos]; nlinarith
    · rw [hX r hr, hX a ha, hX b hb, ← hrt, hXr]
      have : (1 - t) * l a / D = 1 - t * l b / D := by
        field_simp; ring
      rw [this]
    · rw [hY r hr, hY a ha, hY b hb, ← hrt, hYr]
      have : (1 - t) * l a / D = 1 - t * l b / D := by
        field_simp; ring
      rw [this]
  island I₁ I₂ h₁ h₂ := by
    refine ⟨{p | 0 < l p ∧ α p / l p ∈ I₁ ∧ β p / l p ∈ I₂}, ?_, ?_⟩
    · intro z hz w hw a b ha hb hab
      obtain ⟨hlz, hz₁, hz₂⟩ := hz
      obtain ⟨hlw, hw₁, hw₂⟩ := hw
      obtain ⟨hpos', hαc⟩ := proj_combo hα hl hlz hlw ha hb hab
      obtain ⟨-, hβc⟩ := proj_combo hβ hl hlz hlw ha hb hab
      have hD : 0 < a * l z + b * l w := by rw [← hl z w a b hab]; exact hpos'
      have hc1 : 0 ≤ a * l z / (a * l z + b * l w) := by positivity
      have hc2 : 0 ≤ b * l w / (a * l z + b * l w) := by positivity
      have hc12 : a * l z / (a * l z + b * l w) + b * l w / (a * l z + b * l w) = 1 := by
        field_simp
      refine ⟨hpos', ?_, ?_⟩
      · rw [hαc]; exact h₁ hz₁ hw₁ hc1 hc2 hc12
      · rw [hβc]; exact h₂ hz₂ hw₂ hc1 hc2 hc12
    · intro p hp
      simp only [mem_ofPred_eq, hX p hp, hY p hp, hlQ p hp, true_and]

namespace Coords

variable {Q : Finset Pt} {X Y : Pt → ℝ}

/-- Points of an island with coordinates in a product of intervals form an island. -/
theorem island_filter (hc : Coords Q X Y) {A : Finset Pt} (hA : IsIsland Q A) {I₁ I₂ : Set ℝ}
    (h₁ : Convex ℝ I₁) (h₂ : Convex ℝ I₂) (P : Pt → Prop) [DecidablePred P]
    (hP : ∀ p ∈ Q, P p ↔ X p ∈ I₁ ∧ Y p ∈ I₂) : IsIsland Q (A.filter P) := by
  obtain ⟨D, hD, hDQ⟩ := hc.island I₁ I₂ h₁ h₂
  have h := hA.inter_convex hD
  have : A.filter P = A.filter (· ∈ D) := by
    apply Finset.filter_congr
    intro p hp
    rw [hP p (hA.1 hp), hDQ p (hA.1 hp)]
  rw [this]
  exact h

theorem neg (hc : Coords Q X Y) : Coords Q X (fun p => -Y p) where
  pos := hc.pos
  inj := hc.inj
  interp a ha r hr b hb h := by
    obtain ⟨t, h0, h1, hx, hy⟩ := hc.interp a ha r hr b hb h
    exact ⟨t, h0, h1, hx, by rw [hy]; ring⟩
  island I₁ I₂ h₁ h₂ := by
    obtain ⟨D, hD, hDQ⟩ := hc.island I₁ (-I₂) h₁ h₂.neg
    refine ⟨D, hD, fun p hp => ?_⟩
    rw [← hDQ p hp, Set.mem_neg]

/-- The middle point of a segment has its `X` coordinate strictly between. -/
theorem btw (hc : Coords Q X Y) {a r b : Pt} (ha : a ∈ Q) (hr : r ∈ Q) (hb : b ∈ Q)
    (h : Sbtw ℝ a r b) (hab : X b < X a) : X b < X r ∧ X r < X a := by
  obtain ⟨t, h0, h1, hx, -⟩ := hc.interp a ha r hr b hb h
  have hra : X r ≠ X a := fun e => h.ne_left (hc.inj hr ha e)
  have hrb : X r ≠ X b := fun e => h.ne_right (hc.inj hr hb e)
  have e1 : X r - X b = (1 - t) * (X a - X b) := by rw [hx]; ring
  have e2 : X a - X r = t * (X a - X b) := by rw [hx]; ring
  have i1 : 0 ≤ (1 - t) * (X a - X b) := mul_nonneg (by linarith) (by linarith)
  have i2 : 0 ≤ t * (X a - X b) := mul_nonneg h0 (by linarith)
  constructor
  · exact lt_of_le_of_ne (by linarith) (fun e => hrb e.symm)
  · exact lt_of_le_of_ne (by linarith) hra

/-- The basic interpolation estimate: `|Y r - Y b| X a ≤ X r |Y a - Y b|` for `r` between
`a` and `b` (using `X b > 0`). -/
theorem interp_le (hc : Coords Q X Y) {a r b : Pt} (ha : a ∈ Q) (hr : r ∈ Q) (hb : b ∈ Q)
    (h : Sbtw ℝ a r b) : |Y r - Y b| * X a ≤ X r * |Y a - Y b| := by
  obtain ⟨t, h0, h1, hx, hy⟩ := hc.interp a ha r hr b hb h
  have e : Y r - Y b = (1 - t) * (Y a - Y b) := by rw [hy]; ring
  rw [e, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - t)]
  have hXb := hc.pos b hb
  have : (1 - t) * X a ≤ X r := by rw [hx]; nlinarith
  calc (1 - t) * |Y a - Y b| * X a = ((1 - t) * X a) * |Y a - Y b| := by ring
    _ ≤ X r * |Y a - Y b| := mul_le_mul_of_nonneg_right this (abs_nonneg _)

end Coords

/-! ### Points on a line through two points -/

/-- The points of `Q` on the line through `a, b`, other than `a, b`. -/
noncomputable def lineSet (Q : Finset Pt) (a b : Pt) : Finset Pt :=
  Q.filter (fun r => r ≠ a ∧ r ≠ b ∧ r ∈ line[ℝ, a, b])

theorem lineSet_card {k : ℕ} {Q : Finset Pt} (hQ : NoKCollinear k Q) {a b : Pt} (ha : a ∈ Q)
    (hb : b ∈ Q) : (lineSet Q a b).card ≤ k - 3 := by
  by_cases hab : a = b
  · subst hab
    have : lineSet Q a a = ∅ := by
      rw [lineSet, Finset.filter_eq_empty_iff]
      intro r _ hr
      have h3 := hr.2.2
      rw [Set.pair_eq_singleton] at h3
      simp at h3
      exact hr.1 h3
    rw [this]; simp
  · exact pair_bound hQ ha hb hab

theorem sbtw_mem_line {a r b : Pt} (h : Sbtw ℝ a r b) :
    a ∈ line[ℝ, r, b] ∧ b ∈ line[ℝ, a, r] ∧ r ∈ line[ℝ, a, b] := by
  have hcol : Collinear ℝ ({a, r, b} : Set Pt) := h.wbtw.collinear
  refine ⟨hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) h.ne_right,
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) h.left_ne,
    h.wbtw.mem_affineSpan⟩

/-- `a` lies on the line through the middle point `r` and the other end `b`. -/
theorem mem_lineSet_left {Q : Finset Pt} {a r b : Pt} (ha : a ∈ Q) (h : Sbtw ℝ a r b) :
    a ∈ lineSet Q r b :=
  Finset.mem_filter.mpr ⟨ha, h.left_ne, h.left_ne_right, (sbtw_mem_line h).1⟩

/-- `b` lies on the line through the other end `a` and the middle point `r`. -/
theorem mem_lineSet_right {Q : Finset Pt} {a r b : Pt} (hb : b ∈ Q) (h : Sbtw ℝ a r b) :
    b ∈ lineSet Q a r :=
  Finset.mem_filter.mpr ⟨hb, h.left_ne_right.symm, h.ne_right.symm, (sbtw_mem_line h).2.1⟩

/-! ### Counting tools -/

/-- Island bound in multiplicative form: `|W| ≤ M (#{q ∈ W : p does not see q} + 1)`. -/
theorem island_bound_mul {k M : ℕ} {P : Finset Pt} (hP : InF k M P) (hM : 1 ≤ M) {W : Finset Pt}
    (hW : IsIsland P W) {p : Pt} (hp : p ∈ P) (hpW : p ∉ W) :
    W.card ≤ M * ((W.filter (fun q => ¬ Sees P p q)).card + 1) := by
  have h1 := island_bound hP hW hp hpW
  have h2 := Nat.lt_mul_div_succ W.card (show 0 < M by omega)
  calc W.card ≤ M * (W.card / M + 1) := h2.le
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem card_filter_prod_right {α β : Type*} (A : Finset α) (B : Finset β) (R : α × β → Prop)
    [DecidablePred R] :
    ((A ×ˢ B).filter R).card = ∑ b ∈ B, (A.filter (fun a => R (a, b))).card := by
  rw [Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.card_filter]

theorem card_eq_sum_fiber {A B : Finset Pt} {S : Finset (Pt × Pt)}
    (hS : S ⊆ A ×ˢ B) : S.card = ∑ b ∈ B, (A.filter (fun a => (a, b) ∈ S)).card := by
  have : S = (A ×ˢ B).filter (· ∈ S) := by
    ext z; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hS h, h⟩, fun h => h.2⟩
  conv_lhs => rw [this]
  rw [card_filter_prod_right]

theorem card_le_of_subset_biUnion {α β : Type*} [DecidableEq β] {S : Finset β} {T : Finset α}
    {F : α → Finset β} {K : ℕ} (hS : S ⊆ T.biUnion F) (hF : ∀ t ∈ T, (F t).card ≤ K) :
    S.card ≤ T.card * K :=
  (Finset.card_le_card hS).trans (Finset.card_biUnion_le_card_mul T F K hF)

/-- Split a finite set by a threshold of an injective coordinate. -/
theorem exists_threshold {S : Finset Pt} {X : Pt → ℝ} (hX : Set.InjOn X S) {m : ℕ}
    (hm : m ≤ S.card) : ∃ t : ℝ, (S.filter (fun p => X p ≤ t)).card = m := by
  obtain ⟨S', hS'S, hS'c, hS'⟩ := exists_initial_segment hX hm
  rcases S'.eq_empty_or_nonempty with h | hne
  · subst h
    rcases S.eq_empty_or_nonempty with hS | hS
    · exact ⟨0, by simp [hS, ← hS'c]⟩
    · obtain ⟨p₀, hp₀, hmin⟩ := S.exists_min_image X hS
      refine ⟨X p₀ - 1, ?_⟩
      rw [← hS'c, Finset.card_empty, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp hle
      have := hmin p hp
      linarith
  · obtain ⟨a₀, ha₀, hmax⟩ := S'.exists_max_image X hne
    refine ⟨X a₀, ?_⟩
    rw [← hS'c]
    congr 1
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, hle⟩
      by_contra hpS
      have := hS' a₀ ha₀ p (Finset.mem_sdiff.mpr ⟨hp, hpS⟩)
      linarith
    · intro hp
      exact ⟨hS'S hp, hmax p hp⟩

/-- If every element `a` of `T` (with `X a > t`) has fewer than `r` elements of `A` strictly
between `t` and `X a`, then `T` has at most `r` elements. -/
theorem card_rank_lt {A : Finset Pt} {X : Pt → ℝ} (hX : Set.InjOn X A) (t : ℝ) (r : ℕ) :
    (A.filter (fun a => t < X a ∧
      (A.filter (fun a' => t < X a' ∧ X a' < X a)).card < r)).card ≤ r := by
  set T := A.filter (fun a => t < X a ∧
      (A.filter (fun a' => t < X a' ∧ X a' < X a)).card < r) with hT
  by_contra hlt
  push Not at hlt
  have hne : T.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨a₀, ha₀, hmax⟩ := T.exists_max_image X hne
  have ha₀' := Finset.mem_filter.mp ha₀
  have hsub : T.erase a₀ ⊆ A.filter (fun a' => t < X a' ∧ X a' < X a₀) := by
    intro a ha
    obtain ⟨hne, haT⟩ := Finset.mem_erase.mp ha
    have haT' := Finset.mem_filter.mp haT
    exact Finset.mem_filter.mpr ⟨haT'.1, haT'.2.1,
      lt_of_le_of_ne (hmax a haT) (fun e => hne (hX haT'.1 ha₀'.1 e))⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem ha₀] at this
  have := ha₀'.2.2
  omega

/-! ### Exceptional pairs -/

/-- `u, v` are *close* in the coordinate `X`: the ratio of their coordinates is less than 16. -/
def Close (X : Pt → ℝ) (u v : Pt) : Prop := X u < 16 * X v ∧ X v < 16 * X u

/-- Pairs `(i, h)` with some blocker `r` such that the triple `i, r, h` is exceptional in the
sense of the paper (`x_r > x_i / 16`). -/
noncomputable def badPairs (Q : Finset Pt) (X : Pt → ℝ) : Finset (Pt × Pt) :=
  (Q ×ˢ Q).filter (fun z => ∃ r ∈ Q, Sbtw ℝ z.1 r z.2 ∧ Close X z.1 r)

theorem badPairs_subset (Q : Finset Pt) (X : Pt → ℝ) : badPairs Q X ⊆ Q ×ˢ Q :=
  Finset.filter_subset _ _

theorem badPairs_mono {P Q : Finset Pt} {X X' : Pt → ℝ} (hQP : Q ⊆ P)
    (hcl : ∀ u ∈ Q, ∀ v ∈ Q, Close X u v → Close X' u v) : badPairs Q X ⊆ badPairs P X' := by
  intro z hz
  simp only [badPairs, Finset.mem_filter, Finset.mem_product] at hz ⊢
  obtain ⟨⟨h1, h2⟩, r, hr, hb, hcl'⟩ := hz
  exact ⟨⟨hQP h1, hQP h2⟩, r, hQP hr, hb, hcl _ h1 _ hr hcl'⟩

/-- The number of exceptional pairs is at most `2 K W n`, where `W` bounds the number of
points in any window `[d, 16 d]`. -/
theorem badPairs_card {k : ℕ} {Q : Finset Pt} (hQ : NoKCollinear k Q) {X : Pt → ℝ}
    (hpos : ∀ p ∈ Q, 0 < X p) {W : ℕ}
    (hW : ∀ d : ℝ, 0 < d → (Q.filter (fun p => d ≤ X p ∧ X p ≤ 16 * d)).card ≤ W) :
    (badPairs Q X).card ≤ Q.card * (2 * W) * (k - 3) := by
  set CP := (Q ×ˢ Q).filter (fun z => Close X z.1 z.2) with hCP
  have hCPc : CP.card ≤ Q.card * (2 * W) := by
    rw [hCP, card_filter_prod_right, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum (fun b hb => ?_)
    have hXb := hpos b hb
    have hsub : Q.filter (fun a => Close X (a, b).1 (a, b).2) ⊆
        Q.filter (fun p => X b / 16 ≤ X p ∧ X p ≤ 16 * (X b / 16)) ∪
          Q.filter (fun p => X b ≤ X p ∧ X p ≤ 16 * X b) := by
      intro a ha
      obtain ⟨haQ, h1, h2⟩ := Finset.mem_filter.mp ha
      simp only [Finset.mem_union, Finset.mem_filter]
      rcases le_total (X a) (X b) with h | h
      · left; exact ⟨haQ, by linarith, by linarith⟩
      · right; exact ⟨haQ, h, by linarith⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ W + W := add_le_add (hW _ (by positivity)) (hW _ hXb)
      _ = 2 * W := by ring
  have hsub : badPairs Q X ⊆
      CP.biUnion (fun z => (lineSet Q z.1 z.2).image (fun h => (z.1, h))) := by
    intro z hz
    simp only [badPairs, Finset.mem_filter, Finset.mem_product] at hz
    obtain ⟨⟨h1, h2⟩, r, hr, hb, hcl⟩ := hz
    simp only [Finset.mem_biUnion, Finset.mem_image]
    refine ⟨(z.1, r), ?_, z.2, mem_lineSet_right h2 hb, rfl⟩
    simp only [hCP, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨h1, hr⟩, hcl⟩
  calc (badPairs Q X).card ≤ CP.card * (k - 3) :=
        card_le_of_subset_biUnion hsub (fun z hz => by
          have hz' := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
          exact (Finset.card_image_le).trans (lineSet_card hQ hz'.1 hz'.2))
    _ ≤ Q.card * (2 * W) * (k - 3) := Nat.mul_le_mul_right _ hCPc

/-- The fibres of `badPairs` over the second point sum to its cardinality. -/
theorem sum_badPairs_fiber (Q : Finset Pt) (X : Pt → ℝ) :
    ∑ h ∈ Q, (Q.filter (fun i => (i, h) ∈ badPairs Q X)).card = (badPairs Q X).card :=
  (card_eq_sum_fiber (badPairs_subset Q X)).symm

end DyadicDistances

end BLBC
