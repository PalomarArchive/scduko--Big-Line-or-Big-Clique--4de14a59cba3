/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.AtomlessBlock.Ranks
public import BLBC.AtomlessBlock.Measure
public import BLBC.DyadicDistances
public import BLBC.MarginalDichotomy

@[expose] public section

/-!
# Lemma 9 (atomless block): the sequence-level argument

Paper reference: §5.1, proof of Lemma 9.

For an `FSeq` `S` with injective coordinates `x n`, we work with the values `Q_n(s)` at normalized
rank `s` (`Qs`), the normalized position `R_n(a, b, s)` of `Q_n(s)` in the block
`[Q_n(a), Q_n(b)]` (`Rs`), and a diagonal subsequence `ψ` along which all `R_n(a, b, s)` with
rational `a, b, s` converge (`IsDiag`).

Assuming, for a contradiction, that no block has an atomless limit (`¬ BlockConclusion S x`):
* Lemma 7 makes every limit of block distributions purely atomic (`purelyAtomic_of_not`);
* hence the limits `s ↦ R(u, v, s)` are locally constant off a null set (`volume_not_const`);
* Lemma 4 gives, in every rank interval, a proportional subinterval which is short compared with
  its distance to a fixed rank `t` (`exists_left_window`, `exists_right_window`);
* together, almost every rank `p < t` (resp. `p > t`) lies in a rank interval whose length is
  `o(distance to t)` (`volume_not_lft`, `volume_not_rgt`). This replaces the Lebesgue density
  argument of the paper by the porosity lemma `null_of_porous`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BLBC

open scoped Classical

namespace AtomlessBlock

/-! ### Ceilings of normalized ranks -/

section Ceil

variable {Ns : ℕ → ℕ}

theorem tendsto_ceil_div (hN : Tendsto Ns atTop atTop) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n => (⌈a * Ns n⌉₊ : ℝ) / Ns n) atTop (𝓝 a) := by
  have h1 : Tendsto (fun n => a + 1 / (Ns n : ℝ)) atTop (𝓝 (a + 0)) :=
    tendsto_const_nhds.add (tendsto_one_div_of_tendsto hN)
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [hN.eventually_ge_atTop 1] with n hn
    have hNr : (0 : ℝ) < Ns n := by exact_mod_cast hn
    rw [le_div_iff₀ hNr]
    exact Nat.le_ceil _
  · filter_upwards [hN.eventually_ge_atTop 1] with n hn
    have hNr : (0 : ℝ) < Ns n := by exact_mod_cast hn
    rw [div_le_iff₀ hNr, add_mul, one_div_mul_cancel hNr.ne']
    exact (Nat.ceil_lt_add_one (by positivity)).le

theorem eventually_ceil_lt (hN : Tendsto Ns atTop atTop) {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1) :
    ∀ᶠ n in atTop, ⌈b * Ns n⌉₊ < Ns n := by
  filter_upwards [hN.eventually_ge_atTop ⌈1 / (1 - b)⌉₊] with n hn
  have h1 : 1 / (1 - b) ≤ Ns n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rw [div_le_iff₀ (by linarith)] at h1
  have h2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ b * Ns n)
  have : (⌈b * Ns n⌉₊ : ℝ) < Ns n := by nlinarith
  exact_mod_cast this

theorem eventually_ceil_lt_ceil (hN : Tendsto Ns atTop atTop) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) : ∀ᶠ n in atTop, ⌈a * Ns n⌉₊ < ⌈b * Ns n⌉₊ := by
  filter_upwards [hN.eventually_ge_atTop ⌈1 / (b - a)⌉₊] with n hn
  have h1 : 1 / (b - a) ≤ Ns n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rw [div_le_iff₀ (by linarith)] at h1
  have h2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ a * Ns n)
  have h3 := Nat.le_ceil (b * Ns n)
  have : (⌈a * Ns n⌉₊ : ℝ) < ⌈b * Ns n⌉₊ := by nlinarith
  exact_mod_cast this

theorem ceil_mono_mul {a b : ℝ} (hab : a ≤ b) (N : ℕ) : ⌈a * N⌉₊ ≤ ⌈b * N⌉₊ :=
  Nat.ceil_mono (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _))

/-- Relative ranks converge. -/
theorem tendsto_ratio (hN : Tendsto Ns atTop atTop) {a s b : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hab : a < b) (e : ℝ) :
    Tendsto (fun n => ((⌈s * Ns n⌉₊ : ℝ) + e - ⌈a * Ns n⌉₊) /
      ((⌈b * Ns n⌉₊ : ℝ) + 1 - ⌈a * Ns n⌉₊)) atTop (𝓝 ((s - a) / (b - a))) := by
  have hb : 0 ≤ b := by linarith
  have hinv := tendsto_one_div_of_tendsto hN
  have hnum : Tendsto (fun n => (⌈s * Ns n⌉₊ : ℝ) / Ns n + e * (1 / Ns n) -
      (⌈a * Ns n⌉₊ : ℝ) / Ns n) atTop (𝓝 (s + e * 0 - a)) :=
    ((tendsto_ceil_div hN hs).add (hinv.const_mul e)).sub (tendsto_ceil_div hN ha)
  have hden : Tendsto (fun n => (⌈b * Ns n⌉₊ : ℝ) / Ns n + 1 * (1 / Ns n) -
      (⌈a * Ns n⌉₊ : ℝ) / Ns n) atTop (𝓝 (b + 1 * 0 - a)) :=
    ((tendsto_ceil_div hN hb).add (hinv.const_mul 1)).sub (tendsto_ceil_div hN ha)
  rw [mul_zero, add_zero] at hnum hden
  refine (hnum.div hden (by linarith)).congr' ?_
  filter_upwards [hN.eventually_ge_atTop 1] with n hn
  have hNr : (Ns n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < Ns n := by exact_mod_cast hn
    exact this.ne'
  have e1 : (⌈s * Ns n⌉₊ : ℝ) / Ns n + e * (1 / Ns n) - (⌈a * Ns n⌉₊ : ℝ) / Ns n =
      ((⌈s * Ns n⌉₊ : ℝ) + e - ⌈a * Ns n⌉₊) / Ns n := by ring
  have e2 : (⌈b * Ns n⌉₊ : ℝ) / Ns n + 1 * (1 / Ns n) - (⌈a * Ns n⌉₊ : ℝ) / Ns n =
      ((⌈b * Ns n⌉₊ : ℝ) + 1 - ⌈a * Ns n⌉₊) / Ns n := by ring
  simp only [Pi.div_apply]
  rw [e1, e2, div_div_div_cancel_right₀ hNr]

end Ceil

/-! ### Counting in blocks -/

theorem card_filter_vals {P : Finset Pt} {x : Pt → ℝ} (hx : InjOn x P) {i j : ℕ} (hij : i ≤ j)
    (hj : j < P.card) :
    (P.filter (fun p => val (P.image x) i ≤ x p ∧ x p ≤ val (P.image x) j)).card = j + 1 - i :=
  (card_filter_comp hx (fun y => val (P.image x) i ≤ y ∧ y ≤ val (P.image x) j)).trans
    (card_filter_Icc_val hij (by rw [Finset.card_image_of_injOn hx]; exact hj))

theorem card_filter_vals_lt {P : Finset Pt} {x : Pt → ℝ} (hx : InjOn x P) {i j : ℕ}
    (hij : i ≤ j) (hj : j < P.card) :
    (P.filter (fun p => val (P.image x) i ≤ x p ∧ x p < val (P.image x) j)).card = j - i :=
  (card_filter_comp hx (fun y => val (P.image x) i ≤ y ∧ y < val (P.image x) j)).trans
    (card_filter_Ico_val hij (by rw [Finset.card_image_of_injOn hx]; exact hj))

theorem countIn_block_Iic {P : Finset Pt} {x : Pt →ᵃ[ℝ] ℝ} {α β y : ℝ} (hαβ : α < β)
    (hy : y ≤ β) :
    countIn (fun p => (x p - α) / (β - α)) (slab P x α β)
      (Iic ((y - α) / (β - α))) = (P.filter (fun p => α ≤ x p ∧ x p ≤ y)).card := by
  unfold countIn slab
  rw [Finset.filter_filter]
  congr 1
  refine Finset.filter_congr (fun p _ => ?_)
  rw [mem_Iic, div_le_div_iff_of_pos_right (sub_pos.mpr hαβ)]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hy⟩, by linarith⟩

theorem countIn_block_Iio {P : Finset Pt} {x : Pt →ᵃ[ℝ] ℝ} {α β y : ℝ} (hαβ : α < β)
    (hy : y ≤ β) :
    countIn (fun p => (x p - α) / (β - α)) (slab P x α β)
      (Iio ((y - α) / (β - α))) = (P.filter (fun p => α ≤ x p ∧ x p < y)).card := by
  unfold countIn slab
  rw [Finset.filter_filter]
  congr 1
  refine Finset.filter_congr (fun p _ => ?_)
  rw [mem_Iio, div_lt_div_iff_of_pos_right (sub_pos.mpr hαβ)]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, (h2.trans_le hy).le⟩, by linarith⟩

/-! ### The sequence of quantiles -/

variable {k M : ℕ}

/-- The set of values of `x n` on `S.P n`. -/
noncomputable def Vs (S : FSeq k M) (x : ℕ → Pt →ᵃ[ℝ] ℝ) (n : ℕ) : Finset ℝ :=
  (S.P n).image (x n)

/-- The value at normalized rank `s`. -/
noncomputable def Qs (S : FSeq k M) (x : ℕ → Pt →ᵃ[ℝ] ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  Qf (Vs S x n) s

/-- The normalized position of `Q(s)` in the block `[Q(a), Q(b)]`. -/
noncomputable def Rs (S : FSeq k M) (x : ℕ → Pt →ᵃ[ℝ] ℝ) (n : ℕ) (a b s : ℝ) : ℝ :=
  (Qs S x n s - Qs S x n a) / (Qs S x n b - Qs S x n a)

section Sequence

variable {S : FSeq k M} {x : ℕ → Pt →ᵃ[ℝ] ℝ}

theorem card_Vs (hinj : ∀ n, InjOn (x n) (S.P n)) (n : ℕ) : (Vs S x n).card = (S.P n).card :=
  Finset.card_image_of_injOn (hinj n)

theorem Qs_eq (hinj : ∀ n, InjOn (x n) (S.P n)) (n : ℕ) (s : ℝ) :
    Qs S x n s = val (Vs S x n) ⌈s * (S.P n).card⌉₊ := by
  rw [Qs, Qf, card_Vs hinj]

theorem Qs_mono (n : ℕ) : Monotone (Qs S x n) := Qf_mono _

theorem exists_eq_Qs (n : ℕ) (s : ℝ) : ∃ p ∈ S.P n, x n p = Qs S x n s := by
  have hV : 0 < (Vs S x n).card := Finset.card_pos.mpr ((S.nonempty n).image _)
  obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp (Qf_mem hV s)
  exact ⟨p, hp, hpx⟩

theorem tendsto_card_comp {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (fun n => (S.P (φ n)).card) atTop atTop :=
  S.card_tendsto.comp hφ.tendsto_atTop

theorem eventually_Qs_lt (hinj : ∀ n, InjOn (x n) (S.P n)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) :
    ∀ᶠ n in atTop, Qs S x (φ n) a < Qs S x (φ n) b := by
  filter_upwards [eventually_ceil_lt_ceil (tendsto_card_comp hφ) ha hab,
    eventually_ceil_lt (tendsto_card_comp hφ) (ha.trans hab.le) hb] with n h1 h2
  rw [Qs_eq hinj, Qs_eq hinj]
  exact val_lt h1 (by rw [card_Vs hinj]; exact h2)

/-- A block `[Q(a), Q(b)]` has `⌈bN⌉ + 1 - ⌈aN⌉` points. -/
theorem card_slab_Qs (hinj : ∀ n, InjOn (x n) (S.P n)) {n : ℕ} {a b : ℝ} (hab : a ≤ b)
    (hb : ⌈b * (S.P n).card⌉₊ < (S.P n).card) :
    (slab (S.P n) (x n) (Qs S x n a) (Qs S x n b)).card =
      ⌈b * (S.P n).card⌉₊ + 1 - ⌈a * (S.P n).card⌉₊ := by
  unfold slab
  rw [Qs_eq hinj, Qs_eq hinj]
  exact card_filter_vals (hinj n) (ceil_mono_mul hab _) hb

/-! ### The diagonal subsequence -/

/-- `ψ` is a diagonal subsequence along which all (clamped) `R(a, b, s)`, `a, b, s ∈ ℚ`,
converge, with limits `Rl`. -/
def IsDiag (S : FSeq k M) (x : ℕ → Pt →ᵃ[ℝ] ℝ) (ψ : ℕ → ℕ) (Rl : ℚ × ℚ × ℚ → ℝ) : Prop :=
  StrictMono ψ ∧ ∀ w : ℚ × ℚ × ℚ,
    Tendsto (fun n => max 0 (min 1 (Rs S x (ψ n) w.1 w.2.1 w.2.2))) atTop (𝓝 (Rl w))

theorem exists_isDiag (S : FSeq k M) (x : ℕ → Pt →ᵃ[ℝ] ℝ) : ∃ ψ Rl, IsDiag S x ψ Rl := by
  obtain ⟨ψ, hψ, Rl, h⟩ := exists_diag
    (fun n (w : ℚ × ℚ × ℚ) => max 0 (min 1 (Rs S x n w.1 w.2.1 w.2.2)))
    (fun n w => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
  exact ⟨ψ, Rl, hψ, h⟩

theorem tendsto_Rs (hinj : ∀ n, InjOn (x n) (S.P n)) {ψ : ℕ → ℕ} {Rl : ℚ × ℚ × ℚ → ℝ}
    (hD : IsDiag S x ψ Rl) {a s b : ℚ} (ha : 0 ≤ a) (has : a ≤ s) (hsb : s ≤ b) (hab : a < b)
    (hb : b < 1) :
    Tendsto (fun n => Rs S x (ψ n) a b s) atTop (𝓝 (Rl (a, b, s))) := by
  refine (hD.2 (a, b, s)).congr' ?_
  filter_upwards [eventually_Qs_lt hinj hD.1 (a := (a : ℝ)) (b := (b : ℝ)) (by exact_mod_cast ha)
    (by exact_mod_cast hab) (by exact_mod_cast hb)] with n hn
  have h1 := Qs_mono (S := S) (x := x) (ψ n) (show (a : ℝ) ≤ s by exact_mod_cast has)
  have h2 := Qs_mono (S := S) (x := x) (ψ n) (show (s : ℝ) ≤ b by exact_mod_cast hsb)
  have hd : 0 < Qs S x (ψ n) b - Qs S x (ψ n) a := sub_pos.mpr hn
  have hR0 : 0 ≤ Rs S x (ψ n) a b s := div_nonneg (by linarith) hd.le
  have hR1 : Rs S x (ψ n) a b s ≤ 1 := by
    rw [Rs, div_le_one hd]; linarith
  rw [min_eq_right hR1, max_eq_right hR0]

theorem tendsto_Rs_comp (hinj : ∀ n, InjOn (x n) (S.P n)) {ψ : ℕ → ℕ} {Rl : ℚ × ℚ × ℚ → ℝ}
    (hD : IsDiag S x ψ Rl) {a s b : ℚ} (ha : 0 ≤ a) (has : a ≤ s) (hsb : s ≤ b) (hab : a < b)
    (hb : b < 1) {θ : ℕ → ℕ} (hθ : StrictMono θ) :
    Tendsto (fun n => Rs S x (ψ (θ n)) a b s) atTop (𝓝 (Rl (a, b, s))) :=
  (tendsto_Rs hinj hD ha has hsb hab hb).comp hθ.tendsto_atTop

/-! ### Lemma 7 makes block limits purely atomic -/

/-- The conclusion of Lemma 9 for `S` and `x` (the statement of `atomless_block`). -/
def BlockConclusion (S : FSeq k M) (x : ℕ → Pt →ᵃ[ℝ] ℝ) : Prop :=
  ∃ (c : ℝ) (φ : ℕ → ℕ) (α β : ℕ → ℝ) (ν : ProbabilityMeasure ℝ)
    (hB : ∀ n, (slab (S.P (φ n)) (x (φ n)) (α n) (β n)).Nonempty),
    0 < c ∧ StrictMono φ ∧ (∀ n, α n < β n) ∧
    (∀ n, ∃ p ∈ S.P (φ n), x (φ n) p = α n) ∧ (∀ n, ∃ p ∈ S.P (φ n), x (φ n) p = β n) ∧
    (∀ n, c * (S.P (φ n)).card ≤
      (slab (S.P (φ n)) (x (φ n)) (α n) (β n)).card) ∧
    Tendsto (fun n => empiricalPM (fun p => (x (φ n) p - α n) / (β n - α n))
      (slab (S.P (φ n)) (x (φ n)) (α n) (β n)) (hB n)) atTop (𝓝 ν) ∧
    Atomless (ν : Measure ℝ)

/-- If Lemma 9 fails, then by Lemma 7 every limit of block distributions is purely atomic. -/
theorem purelyAtomic_of_not (hk : 4 ≤ k) (hM : 1 ≤ M) (H : ¬ BlockConclusion S x) {c : ℝ}
    {φ : ℕ → ℕ} {α β : ℕ → ℝ} {ν : ProbabilityMeasure ℝ}
    (hB : ∀ n, (slab (S.P (φ n)) (x (φ n)) (α n) (β n)).Nonempty)
    (hc : 0 < c) (hφ : StrictMono φ) (hαβ : ∀ n, α n < β n)
    (hα : ∀ n, ∃ p ∈ S.P (φ n), x (φ n) p = α n) (hβ : ∀ n, ∃ p ∈ S.P (φ n), x (φ n) p = β n)
    (hcard : ∀ n, c * (S.P (φ n)).card ≤
      (slab (S.P (φ n)) (x (φ n)) (α n) (β n)).card)
    (hν : Tendsto (fun n => empiricalPM (fun p => (x (φ n) p - α n) / (β n - α n))
      (slab (S.P (φ n)) (x (φ n)) (α n) (β n)) (hB n)) atTop (𝓝 ν)) :
    PurelyAtomic (ν : Measure ℝ) := by
  have hBisl : ∀ n, IsIsland (S.P (φ n))
      (slab (S.P (φ n)) (x (φ n)) (α n) (β n)) := fun n =>
    ⟨Finset.filter_subset _ _, (x (φ n)) ⁻¹' Icc (α n) (β n),
      (convex_Icc _ _).affine_preimage _, by
        ext p
        simp only [slab, Finset.coe_filter, mem_ofPred_eq, mem_inter_iff,
          Finset.mem_coe, mem_preimage, mem_Icc]⟩
  let S₁ : FSeq k M := ⟨fun n => slab (S.P (φ n)) (x (φ n)) (α n) (β n),
    fun n => (S.inF _).island (hBisl n), hB,
    tendsto_card_of_ge (g := fun n => (S.P (φ n)).card) hc
      (S.card_tendsto.comp hφ.tendsto_atTop) hcard⟩
  have hy : ∀ n, ∃ y : Pt →ᵃ[ℝ] ℝ, ∀ p, y p = (x (φ n) p - α n) / (β n - α n) := fun n =>
    ⟨(β n - α n)⁻¹ • (x (φ n) - AffineMap.const ℝ Pt (α n)), fun p => by
      simp [div_eq_inv_mul]⟩
  choose y hy using hy
  have hlimy : Tendsto (fun n => empiricalPM (y n) (S₁.P n) (S₁.nonempty n)) atTop (𝓝 ν) := by
    refine hν.congr (fun n => ?_)
    have : (fun p => (x (φ n) p - α n) / (β n - α n)) = ⇑(y n) :=
      funext (fun p => (hy n p).symm)
    simp only [this]
    rfl
  have hyR : ∀ n, ∀ p ∈ S₁.P n, y n p ∈ Icc (-1 : ℝ) 1 := by
    intro n p hp
    have hp' : p ∈ slab (S.P (φ n)) (x (φ n)) (α n) (β n) := hp
    simp only [slab, Finset.mem_filter] at hp'
    obtain ⟨-, h1, h2⟩ := hp'
    have hd : 0 < β n - α n := sub_pos.mpr (hαβ n)
    rw [hy n p]
    constructor
    · have : 0 ≤ (x (φ n) p - α n) / (β n - α n) := div_nonneg (by linarith) hd.le
      linarith
    · rw [div_le_one hd]; linarith
  rcases marginal_dichotomy hk hM S₁ y 1 hyR hlimy with h | h
  · exact h
  · exact absurd ⟨c, φ, α, β, ν, hB, hc, hφ, hαβ, hα, hβ, hcard, hν, h⟩ H

/-- Exact counts in a block `[Q(a), Q(b)]` at a single index. -/
theorem block_counts (hinj : ∀ n, InjOn (x n) (S.P n)) {n : ℕ} {a s b : ℝ} (has : a ≤ s)
    (hsb : s ≤ b) (hlt : Qs S x n a < Qs S x n b)
    (hb : ⌈b * (S.P n).card⌉₊ < (S.P n).card) :
    ((slab (S.P n) (x n) (Qs S x n a) (Qs S x n b)).card : ℝ) =
        (⌈b * (S.P n).card⌉₊ : ℝ) + 1 - ⌈a * (S.P n).card⌉₊ ∧
    (countIn (fun p => (x n p - Qs S x n a) / (Qs S x n b - Qs S x n a))
        (slab (S.P n) (x n) (Qs S x n a) (Qs S x n b))
        (Iic (Rs S x n a b s)) : ℝ) = (⌈s * (S.P n).card⌉₊ : ℝ) + 1 - ⌈a * (S.P n).card⌉₊ ∧
    (countIn (fun p => (x n p - Qs S x n a) / (Qs S x n b - Qs S x n a))
        (slab (S.P n) (x n) (Qs S x n a) (Qs S x n b))
        (Iio (Rs S x n a b s)) : ℝ) = (⌈s * (S.P n).card⌉₊ : ℝ) + 0 - ⌈a * (S.P n).card⌉₊ := by
  have has' := ceil_mono_mul has (S.P n).card
  have hsb' := ceil_mono_mul hsb (S.P n).card
  have hQ : Qs S x n s ≤ Qs S x n b := Qs_mono n hsb
  refine ⟨?_, ?_, ?_⟩
  · rw [card_slab_Qs hinj (has.trans hsb) hb, Nat.cast_sub (by omega)]
    push_cast; ring
  · rw [Rs, countIn_block_Iic hlt hQ, Qs_eq hinj, Qs_eq hinj, Vs,
      card_filter_vals (hinj n) has' (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  · rw [Rs, countIn_block_Iio hlt hQ, Qs_eq hinj, Qs_eq hinj, Vs,
      card_filter_vals_lt (hinj n) has' (by omega), Nat.cast_sub has']
    ring

/-- **Limits of blocks.** Along a subsequence, the distributions of the block `[Q(a), Q(b)]`
converge to a purely atomic `ν`, and `R(a, b, s)` converges to `z` whenever the relative rank
`(s - a)/(b - a)` lies strictly between `ν(-∞, z)` and `ν(-∞, z]`. -/
theorem block_limit (hk : 4 ≤ k) (hM : 1 ≤ M) (hinj : ∀ n, InjOn (x n) (S.P n))
    (H : ¬ BlockConclusion S x) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b < 1) :
    ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∃ ν : ProbabilityMeasure ℝ, PurelyAtomic (ν : Measure ℝ) ∧
      ∀ s z : ℝ, a ≤ s → s ≤ b → ((ν : Measure ℝ) (Iio z)).toReal < (s - a) / (b - a) →
        (s - a) / (b - a) < ((ν : Measure ℝ) (Iic z)).toReal →
        Tendsto (fun n => Rs S x (ψ (θ n)) a b s) atTop (𝓝 z) := by
  have hN := tendsto_card_comp (S := S) hψ
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ((eventually_ceil_lt_ceil hN ha hab).and
    (eventually_ceil_lt hN (ha.trans hab.le) hb))
  obtain ⟨φ, hφd⟩ : ∃ φ : ℕ → ℕ, φ = fun n => ψ (n + n₀) := ⟨_, rfl⟩
  have hφ : StrictMono φ := by
    rw [hφd]; exact hψ.comp (strictMono_id.add_const n₀)
  have hcond : ∀ n, ⌈a * (S.P (φ n)).card⌉₊ < ⌈b * (S.P (φ n)).card⌉₊ ∧
      ⌈b * (S.P (φ n)).card⌉₊ < (S.P (φ n)).card := fun n => by
    rw [hφd]; exact hn₀ (n + n₀) (by omega)
  have hlt : ∀ n, Qs S x (φ n) a < Qs S x (φ n) b := fun n => by
    rw [Qs_eq hinj, Qs_eq hinj]
    exact val_lt (hcond n).1 (by rw [card_Vs hinj]; exact (hcond n).2)
  have hB : ∀ n, (slab (S.P (φ n)) (x (φ n)) (Qs S x (φ n) a)
      (Qs S x (φ n) b)).Nonempty := fun n => by
    obtain ⟨p, hp, hpx⟩ := exists_eq_Qs (S := S) (x := x) (φ n) a
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hpx.ge, hpx.le.trans (hlt n).le⟩⟩
  have hcard : ∀ n, (b - a) / 2 * (S.P (φ n)).card ≤ (slab (S.P (φ n)) (x (φ n))
      (Qs S x (φ n) a) (Qs S x (φ n) b)).card := fun n => by
    rw [(block_counts hinj (n := φ n) (s := a) le_rfl hab.le (hlt n) (hcond n).2).1]
    have h1 := Nat.le_ceil (b * (S.P (φ n)).card)
    have h2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ a * (S.P (φ n)).card)
    have : (0 : ℝ) ≤ (S.P (φ n)).card := Nat.cast_nonneg _
    nlinarith
  obtain ⟨θ, ν, hθ, hlim⟩ := exists_subseq_tendsto_empiricalPM
    (fun n p => (x (φ n) p - Qs S x (φ n) a) / (Qs S x (φ n) b - Qs S x (φ n) a))
    (fun n => slab (S.P (φ n)) (x (φ n)) (Qs S x (φ n) a) (Qs S x (φ n) b)) hB
    (K := Icc (0 : ℝ) 1) isCompact_Icc (fun n p hp => by
      simp only [slab, Finset.mem_filter] at hp
      have hd := sub_pos.mpr (hlt n)
      exact ⟨div_nonneg (by linarith [hp.2.1]) hd.le, by rw [div_le_one hd]; linarith [hp.2.2]⟩)
  have hpa : PurelyAtomic (ν : Measure ℝ) :=
    purelyAtomic_of_not hk hM H (φ := fun n => φ (θ n)) (fun n => hB (θ n))
      (by linarith : 0 < (b - a) / 2) (hφ.comp hθ) (fun n => hlt (θ n))
      (fun n => exists_eq_Qs _ _) (fun n => exists_eq_Qs _ _) (fun n => hcard (θ n)) hlim
  refine ⟨fun n => θ n + n₀, (strictMono_id.add_const n₀).comp hθ, ν, hpa, ?_⟩
  intro s z has hsb hz1 hz2
  have hNθ := tendsto_card_comp (S := S) (hφ.comp hθ)
  have key : Tendsto (fun n => Rs S x (φ (θ n)) a b s) atTop (𝓝 z) := by
    refine tendsto_of_quantile hlim
      (lo := fun i => ((⌈s * (S.P (φ (θ i))).card⌉₊ : ℝ) + 1 - ⌈a * (S.P (φ (θ i))).card⌉₊) /
        ((⌈b * (S.P (φ (θ i))).card⌉₊ : ℝ) + 1 - ⌈a * (S.P (φ (θ i))).card⌉₊))
      (hi := fun i => ((⌈s * (S.P (φ (θ i))).card⌉₊ : ℝ) + 0 - ⌈a * (S.P (φ (θ i))).card⌉₊) /
        ((⌈b * (S.P (φ (θ i))).card⌉₊ : ℝ) + 1 - ⌈a * (S.P (φ (θ i))).card⌉₊))
      (tendsto_ratio hNθ ha (ha.trans has) hab 1) (tendsto_ratio hNθ ha (ha.trans has) hab 0)
      (Eventually.of_forall (fun i => ?_)) (Eventually.of_forall (fun i => ?_)) hz1 hz2
    · obtain ⟨e1, e2, -⟩ := block_counts hinj (n := φ (θ i)) has hsb (hlt (θ i)) (hcond (θ i)).2
      rw [e1, e2]
      have hpos : (0 : ℝ) < (⌈b * (S.P (φ (θ i))).card⌉₊ : ℝ) + 1 -
          ⌈a * (S.P (φ (θ i))).card⌉₊ := by
        have : (⌈a * (S.P (φ (θ i))).card⌉₊ : ℝ) < ⌈b * (S.P (φ (θ i))).card⌉₊ := by
          exact_mod_cast (hcond (θ i)).1
        linarith
      rw [div_mul_cancel₀ _ hpos.ne']
    · obtain ⟨e1, -, e3⟩ := block_counts hinj (n := φ (θ i)) has hsb (hlt (θ i)) (hcond (θ i)).2
      rw [e1, e3]
      have hpos : (0 : ℝ) < (⌈b * (S.P (φ (θ i))).card⌉₊ : ℝ) + 1 -
          ⌈a * (S.P (φ (θ i))).card⌉₊ := by
        have : (⌈a * (S.P (φ (θ i))).card⌉₊ : ℝ) < ⌈b * (S.P (φ (θ i))).card⌉₊ := by
          exact_mod_cast (hcond (θ i)).1
        linarith
      rw [div_mul_cancel₀ _ hpos.ne']
  subst hφd
  exact key

/-- The ranks `s ∈ (u, v)` lying strictly inside a rational interval on which the limit
`R(u, v, ·)` is constant. -/
def constSet (Rl : ℚ × ℚ × ℚ → ℝ) (u v : ℚ) : Set ℝ :=
  {s | ∃ p₁ p₂ : ℚ, u ≤ p₁ ∧ (p₁ : ℝ) < s ∧ s < p₂ ∧ p₂ ≤ v ∧ Rl (u, v, p₁) = Rl (u, v, p₂)}

/-- **Intervals of constancy.** If Lemma 9 fails, then for every rational block `[u, v]` the
limit `R(u, v, ·)` is locally constant at almost every rank of `(u, v)`. -/
theorem volume_not_const (hk : 4 ≤ k) (hM : 1 ≤ M) (hinj : ∀ n, InjOn (x n) (S.P n))
    (H : ¬ BlockConclusion S x) {ψ : ℕ → ℕ} {Rl : ℚ × ℚ × ℚ → ℝ} (hD : IsDiag S x ψ Rl)
    {u v : ℚ} (hu : 0 ≤ u) (huv : u < v) (hv : v < 1) :
    volume (Ioo (u : ℝ) v \ constSet Rl u v) = 0 := by
  have hu' : (0 : ℝ) ≤ u := by exact_mod_cast hu
  have huv' : (u : ℝ) < v := by exact_mod_cast huv
  obtain ⟨θ, hθ, ν, hpa, hq⟩ := block_limit hk hM hinj H hD.1 hu' huv'
    (by exact_mod_cast hv)
  refine measure_mono_null ?_ (volume_Ioo_diff_atoms hpa huv'.le)
  rintro s ⟨hs, hns⟩
  refine ⟨hs, fun hsJ => hns ?_⟩
  rw [mem_iUnion₂] at hsJ
  obtain ⟨z, -, hsz⟩ := hsJ
  have hvu : (0 : ℝ) < v - u := by linarith
  have hval : ∀ p : ℚ, (u : ℝ) + (v - u) * ((ν : Measure ℝ) (Iio z)).toReal < p →
      (p : ℝ) < u + (v - u) * ((ν : Measure ℝ) (Iic z)).toReal → u ≤ p → p ≤ v →
      Rl (u, v, p) = z := by
    intro p h1 h2 h3 h4
    have h3' : (u : ℝ) ≤ p := by exact_mod_cast h3
    have h4' : (p : ℝ) ≤ v := by exact_mod_cast h4
    have hz' := hq p z h3' h4' (by rw [lt_div_iff₀ hvu]; linarith)
      (by rw [div_lt_iff₀ hvu]; linarith)
    exact tendsto_nhds_unique (tendsto_Rs_comp hinj hD hu h3 h4 huv hv hθ) hz'
  obtain ⟨p₁, hp₁a, hp₁b⟩ := exists_rat_btwn (max_lt hsz.1 hs.1)
  obtain ⟨p₂, hp₂a, hp₂b⟩ := exists_rat_btwn (lt_min hsz.2 hs.2)
  have e1 := le_max_left (u + (v - u) * ((ν : Measure ℝ) (Iio z)).toReal) (u : ℝ)
  have e2 := le_max_right (u + (v - u) * ((ν : Measure ℝ) (Iio z)).toReal) (u : ℝ)
  have e3 := min_le_left (u + (v - u) * ((ν : Measure ℝ) (Iic z)).toReal) (v : ℝ)
  have e4 := min_le_right (u + (v - u) * ((ν : Measure ℝ) (Iic z)).toReal) (v : ℝ)
  have hp₁u : u ≤ p₁ := by exact_mod_cast (e2.trans hp₁a.le)
  have hp₂v : p₂ ≤ v := by exact_mod_cast (hp₂b.le.trans e4)
  have hp₁v : p₁ ≤ v := by exact_mod_cast (hp₁b.trans hs.2).le
  have hp₂u : u ≤ p₂ := by exact_mod_cast (hs.1.trans hp₂a).le
  refine ⟨p₁, p₂, hp₁u, hp₁b, hp₂a, hp₂v, ?_⟩
  rw [hval p₁ (by linarith) (by linarith [hsz.2]) hp₁u hp₁v,
    hval p₂ (by linarith [hsz.1]) (by linarith) hp₂u hp₂v]

/-! ### Good rank intervals next to a rank `t` -/

/-- `[lo, hi]` is a good rank interval to the left of the rank `t`: along `ψ`, the length of
`[Q(lo), Q(hi)]` is `o(Q(t) - Q(hi))`. -/
def Lft (S : FSeq k M) (x : ℕ → Pt →ᵃ[ℝ] ℝ) (ψ : ℕ → ℕ) (t lo hi : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, 0 < Qs S x (ψ n) t - Qs S x (ψ n) hi ∧
    Qs S x (ψ n) hi - Qs S x (ψ n) lo ≤ η * (Qs S x (ψ n) t - Qs S x (ψ n) hi)

/-- `[lo, hi]` is a good rank interval to the right of the rank `t`: along `ψ`, the length of
`[Q(lo), Q(hi)]` is `o(Q(lo) - Q(t))`. -/
def Rgt (S : FSeq k M) (x : ℕ → Pt →ᵃ[ℝ] ℝ) (ψ : ℕ → ℕ) (t lo hi : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, 0 < Qs S x (ψ n) lo - Qs S x (ψ n) t ∧
    Qs S x (ψ n) hi - Qs S x (ψ n) lo ≤ η * (Qs S x (ψ n) lo - Qs S x (ψ n) t)

theorem lft_mono {ψ : ℕ → ℕ} {t lo hi lo' hi' : ℝ} (h : Lft S x ψ t lo hi) (hlo : lo ≤ lo')
    (hhi : hi' ≤ hi) : Lft S x ψ t lo' hi' := by
  intro η hη
  filter_upwards [h η hη] with n ⟨h1, h2⟩
  have e1 := Qs_mono (S := S) (x := x) (ψ n) hlo
  have e2 := Qs_mono (S := S) (x := x) (ψ n) hhi
  refine ⟨by linarith, ?_⟩
  have := mul_le_mul_of_nonneg_left (show Qs S x (ψ n) t - Qs S x (ψ n) hi ≤
    Qs S x (ψ n) t - Qs S x (ψ n) hi' by linarith) hη.le
  linarith

theorem rgt_mono {ψ : ℕ → ℕ} {t lo hi lo' hi' : ℝ} (h : Rgt S x ψ t lo hi) (hlo : lo ≤ lo')
    (hhi : hi' ≤ hi) : Rgt S x ψ t lo' hi' := by
  intro η hη
  filter_upwards [h η hη] with n ⟨h1, h2⟩
  have e1 := Qs_mono (S := S) (x := x) (ψ n) hlo
  have e2 := Qs_mono (S := S) (x := x) (ψ n) hhi
  refine ⟨by linarith, ?_⟩
  have := mul_le_mul_of_nonneg_left (show Qs S x (ψ n) lo - Qs S x (ψ n) t ≤
    Qs S x (ψ n) lo' - Qs S x (ψ n) t by linarith) hη.le
  linarith

/-- An interval of constancy of `R(u, v, ·)` is a good interval to the left of `t` if the block
`[u, v]` is at most half of `[u, t]` in the limit. -/
theorem lft_of_const (hinj : ∀ n, InjOn (x n) (S.P n)) {ψ : ℕ → ℕ} {Rl : ℚ × ℚ × ℚ → ℝ}
    (hD : IsDiag S x ψ Rl) {u v t p₁ p₂ : ℚ} (hu : 0 ≤ u) (huv : u < v) (hvt : v < t)
    (ht : t < 1) (hR : Rl (u, t, v) ≤ 1 / 2) (h1 : u ≤ p₁) (h12 : p₁ ≤ p₂) (h2 : p₂ ≤ v)
    (hc : Rl (u, v, p₁) = Rl (u, v, p₂)) : Lft S x ψ t p₁ p₂ := by
  intro η hη
  have e1 := (tendsto_Rs hinj hD hu huv.le hvt.le (huv.trans hvt) ht).eventually
    (gt_mem_nhds (show Rl (u, t, v) < 2 / 3 by linarith))
  have hdiff : Tendsto (fun n => Rs S x (ψ n) u v p₂ - Rs S x (ψ n) u v p₁) atTop
      (𝓝 (Rl (u, v, p₂) - Rl (u, v, p₁))) :=
    (tendsto_Rs hinj hD hu (h1.trans h12) h2 huv (hvt.trans ht)).sub
      (tendsto_Rs hinj hD hu h1 (h12.trans h2) huv (hvt.trans ht))
  rw [hc, sub_self] at hdiff
  have e2 := hdiff.eventually (gt_mem_nhds (show (0 : ℝ) < η / 2 by positivity))
  have e3 := eventually_Qs_lt hinj hD.1 (a := (u : ℝ)) (b := (v : ℝ)) (by exact_mod_cast hu)
    (by exact_mod_cast huv) (by exact_mod_cast (hvt.trans ht))
  filter_upwards [e1, e2, e3] with n hn1 hn2 hn3
  have m1 := Qs_mono (S := S) (x := x) (ψ n) (show (u : ℝ) ≤ p₁ by exact_mod_cast h1)
  have m2 := Qs_mono (S := S) (x := x) (ψ n) (show (p₁ : ℝ) ≤ p₂ by exact_mod_cast h12)
  have m3 := Qs_mono (S := S) (x := x) (ψ n) (show (p₂ : ℝ) ≤ v by exact_mod_cast h2)
  have m4 := Qs_mono (S := S) (x := x) (ψ n) (show (v : ℝ) ≤ t by exact_mod_cast hvt.le)
  have hA : 0 < Qs S x (ψ n) v - Qs S x (ψ n) u := sub_pos.mpr hn3
  have hT : 0 < Qs S x (ψ n) t - Qs S x (ψ n) u := by linarith
  rw [Rs, div_lt_iff₀ hT] at hn1
  rw [Rs, Rs, ← sub_div, div_lt_iff₀ hA] at hn2
  refine ⟨by linarith, ?_⟩
  have hD' : (Qs S x (ψ n) v - Qs S x (ψ n) u) / 2 ≤ Qs S x (ψ n) t - Qs S x (ψ n) p₂ := by
    linarith
  have := mul_le_mul_of_nonneg_left hD' hη.le
  nlinarith

/-- An interval of constancy of `R(u, v, ·)` is a good interval to the right of `t` if the block
`[t, u]` is at least half of `[t, v]` in the limit. -/
theorem rgt_of_const (hinj : ∀ n, InjOn (x n) (S.P n)) {ψ : ℕ → ℕ} {Rl : ℚ × ℚ × ℚ → ℝ}
    (hD : IsDiag S x ψ Rl) {t u v p₁ p₂ : ℚ} (ht : 0 ≤ t) (htu : t < u) (huv : u < v)
    (hv : v < 1) (hR : 1 / 2 ≤ Rl (t, v, u)) (h1 : u ≤ p₁) (h12 : p₁ ≤ p₂) (h2 : p₂ ≤ v)
    (hc : Rl (u, v, p₁) = Rl (u, v, p₂)) : Rgt S x ψ t p₁ p₂ := by
  intro η hη
  have hu : 0 ≤ u := ht.trans htu.le
  have e1 := (tendsto_Rs hinj hD ht htu.le huv.le (htu.trans huv) hv).eventually
    (lt_mem_nhds (show 1 / 3 < Rl (t, v, u) by linarith))
  have hdiff : Tendsto (fun n => Rs S x (ψ n) u v p₂ - Rs S x (ψ n) u v p₁) atTop
      (𝓝 (Rl (u, v, p₂) - Rl (u, v, p₁))) :=
    (tendsto_Rs hinj hD hu (h1.trans h12) h2 huv hv).sub
      (tendsto_Rs hinj hD hu h1 (h12.trans h2) huv hv)
  rw [hc, sub_self] at hdiff
  have e2 := hdiff.eventually (gt_mem_nhds (show (0 : ℝ) < η / 2 by positivity))
  have e3 := eventually_Qs_lt hinj hD.1 (a := (t : ℝ)) (b := (u : ℝ)) (by exact_mod_cast ht)
    (by exact_mod_cast htu) (by exact_mod_cast (huv.trans hv))
  have e4 := eventually_Qs_lt hinj hD.1 (a := (u : ℝ)) (b := (v : ℝ)) (by exact_mod_cast hu)
    (by exact_mod_cast huv) (by exact_mod_cast hv)
  filter_upwards [e1, e2, e3, e4] with n hn1 hn2 hn3 hn4
  have m1 := Qs_mono (S := S) (x := x) (ψ n) (show (u : ℝ) ≤ p₁ by exact_mod_cast h1)
  have hA : 0 < Qs S x (ψ n) v - Qs S x (ψ n) u := sub_pos.mpr hn4
  have hT : 0 < Qs S x (ψ n) v - Qs S x (ψ n) t := by linarith
  rw [Rs, lt_div_iff₀ hT] at hn1
  rw [Rs, Rs, ← sub_div, div_lt_iff₀ hA] at hn2
  refine ⟨by linarith, ?_⟩
  have hD' : (Qs S x (ψ n) v - Qs S x (ψ n) u) / 2 ≤ Qs S x (ψ n) p₁ - Qs S x (ψ n) t := by
    linarith
  have := mul_le_mul_of_nonneg_left hD' hη.le
  nlinarith

/-! ### Dyadic windows (Lemma 4) -/

/-- A run of consecutive indices in `[ia, ib]` whose values satisfy an order-convex property, of
length at least the number of such indices. -/
theorem exists_window_finite {P : Finset Pt} {x : Pt → ℝ} (hx : InjOn x P) {ia ib : ℕ}
    (hab : ia ≤ ib) (hb : ib < P.card) (g : ℝ → Prop) [DecidablePred g]
    (hg : ∀ y₁ y₂ y, g y₁ → g y₂ → y₁ ≤ y → y ≤ y₂ → g y) {c : ℝ} (hc : 0 < c)
    (hcount : c * ((ib : ℝ) + 1 - ia) ≤ (P.filter (fun p =>
      (val (P.image x) ia ≤ x p ∧ x p ≤ val (P.image x) ib) ∧ g (x p))).card) :
    ∃ j₀ j₁, ia ≤ j₀ ∧ j₀ ≤ j₁ ∧ j₁ ≤ ib ∧ c * ((ib : ℝ) + 1 - ia) ≤ (j₁ : ℝ) + 1 - j₀ ∧
      ∀ i, j₀ ≤ i → i ≤ j₁ → g (val (P.image x) i) := by
  have hVc : (P.image x).card = P.card := Finset.card_image_of_injOn hx
  obtain ⟨I, hI⟩ : ∃ I, I = (Finset.range (P.image x).card).filter (fun i =>
      (val (P.image x) ia ≤ val (P.image x) i ∧ val (P.image x) i ≤ val (P.image x) ib) ∧
        g (val (P.image x) i)) := ⟨_, rfl⟩
  have hIc : (P.filter (fun p => (val (P.image x) ia ≤ x p ∧ x p ≤ val (P.image x) ib) ∧
      g (x p))).card = I.card := by
    rw [card_filter_comp hx (fun y => (val (P.image x) ia ≤ y ∧ y ≤ val (P.image x) ib) ∧ g y),
      card_filter_eq_range, hI]
  rw [hIc] at hcount
  have hpos : (0 : ℝ) < I.card := by
    have : (0 : ℝ) < (ib : ℝ) + 1 - ia := by
      have : (ia : ℝ) ≤ ib := by exact_mod_cast hab
      linarith
    exact lt_of_lt_of_le (mul_pos hc this) hcount
  have hIne : I.Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
  have hmem : ∀ j ∈ I, j < P.card ∧ ia ≤ j ∧ j ≤ ib ∧ g (val (P.image x) j) := by
    intro j hj
    rw [hI] at hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨hj, ⟨h1, h2⟩, h3⟩ := hj
    rw [hVc] at hj
    refine ⟨hj, (val_le_iff (by rw [hVc]; omega) (by rw [hVc]; exact hj)).mp h1,
      (val_le_iff (by rw [hVc]; exact hj) (by rw [hVc]; exact hb)).mp h2, h3⟩
  obtain ⟨-, h0a, -, hg0⟩ := hmem _ (I.min'_mem hIne)
  obtain ⟨-, -, h1b, hg1⟩ := hmem _ (I.max'_mem hIne)
  have h01 : I.min' hIne ≤ I.max' hIne := I.min'_le _ (I.max'_mem hIne)
  refine ⟨I.min' hIne, I.max' hIne, h0a, h01, h1b, ?_, ?_⟩
  · have hsub : I ⊆ Finset.Icc (I.min' hIne) (I.max' hIne) := fun j hj =>
      Finset.mem_Icc.mpr ⟨I.min'_le j hj, I.le_max' j hj⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    have h' : (I.card : ℝ) ≤ ((I.max' hIne + 1 - I.min' hIne : ℕ) : ℝ) := by exact_mod_cast this
    rw [Nat.cast_sub (by omega)] at h'
    push_cast at h'
    linarith
  · intro i hi0 hi1
    exact hg _ _ _ hg0 hg1 (val_mono _ hi0) (val_mono _ hi1)

/-- Lemma 4 in the form used here: a dyadic window of values on one side of `T` gives a run of
`Ω(ib - ia)` consecutive indices whose values are mutually closer than their distance to `T`. -/
def DyWin (k M : ℕ) (c : ℝ) : Prop :=
  ∀ P : Finset Pt, InF k M P → ∀ x : Pt →ᵃ[ℝ] ℝ, InjOn x P → ∀ ia ib : ℕ, ia ≤ ib →
    ib < P.card → ∀ T σ : ℝ, (σ = 1 ∨ σ = -1) →
    (∀ i, ia ≤ i → i ≤ ib → 0 < σ * (val (P.image x) i - T)) →
    ∃ j₀ j₁, ia ≤ j₀ ∧ j₀ ≤ j₁ ∧ j₁ ≤ ib ∧ c * ((ib : ℝ) + 1 - ia) ≤ (j₁ : ℝ) + 1 - j₀ ∧
      ∀ i i', j₀ ≤ i → i ≤ j₁ → j₀ ≤ i' → i' ≤ j₁ →
        |val (P.image x) i' - val (P.image x) i| ≤ σ * (val (P.image x) i - T)

theorem exists_dyWin (hk : 4 ≤ k) (hM : 1 ≤ M) : ∃ c, 0 < c ∧ DyWin k M c := by
  obtain ⟨c, hc, hdy⟩ := dyadic_distances hk hM
  refine ⟨c, hc, ?_⟩
  intro P hP x hx ia ib hab hb T σ hσ hpos
  have hVc : (P.image x).card = P.card := Finset.card_image_of_injOn hx
  obtain ⟨P', hP'⟩ : ∃ P', P' = P.filter (fun p => val (P.image x) ia ≤ x p ∧
      x p ≤ val (P.image x) ib) := ⟨_, rfl⟩
  have hP'isl : IsIsland P P' := by
    refine ⟨by rw [hP']; exact Finset.filter_subset _ _,
      x ⁻¹' Icc (val (P.image x) ia) (val (P.image x) ib), (convex_Icc _ _).affine_preimage _,
      ?_⟩
    rw [hP']
    ext p
    simp only [Finset.coe_filter, mem_ofPred_eq, mem_inter_iff, Finset.mem_coe, mem_preimage,
      mem_Icc]
  have hP'card : P'.card = ib + 1 - ia := by rw [hP']; exact card_filter_vals hx hab hb
  obtain ⟨y, hy⟩ : ∃ y : Pt →ᵃ[ℝ] ℝ, ∀ p, y p = σ * (x p - T) :=
    ⟨σ • (x - AffineMap.const ℝ Pt T), fun p => by simp⟩
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hypos : ∀ p ∈ P', 0 < y p := by
    intro p hp
    rw [hP'] at hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨hpP, h1, h2⟩ := hp
    obtain ⟨i, hi, hix⟩ := exists_eq_val (Finset.mem_image_of_mem x hpP)
    rw [hy, ← hix]
    rw [← hix] at h1 h2
    refine hpos i ?_ ?_
    · exact (val_le_iff (by rw [hVc]; omega) hi).mp h1
    · exact (val_le_iff hi (by rw [hVc]; exact hb)).mp h2
  have hyinj : InjOn y P' := by
    intro p hp q hq hpq
    rw [hy, hy] at hpq
    have hxpq : x p = x q := by
      have := mul_left_cancel₀ hσ0 hpq
      linarith
    exact hx (hP'isl.1 hp) (hP'isl.1 hq) hxpq
  obtain ⟨d, hd, hcount⟩ := hdy P' (hP.island hP'isl) y hypos hyinj
  have hfilt : P'.filter (fun p => d ≤ y p ∧ y p ≤ 2 * d) = P.filter (fun p =>
      (val (P.image x) ia ≤ x p ∧ x p ≤ val (P.image x) ib) ∧
        (d ≤ σ * (x p - T) ∧ σ * (x p - T) ≤ 2 * d)) := by
    ext p
    simp only [hP', Finset.mem_filter, hy]
    tauto
  rw [hfilt, hP'card, Nat.cast_sub (by omega)] at hcount
  push_cast at hcount
  obtain ⟨j₀, j₁, h0, h01, h1, hlen, hg⟩ := exists_window_finite hx hab hb
    (fun z => d ≤ σ * (z - T) ∧ σ * (z - T) ≤ 2 * d) (by
      intro y₁ y₂ z hy₁ hy₂ hz₁ hz₂
      rcases hσ with rfl | rfl
      · constructor <;> linarith [hy₁.1, hy₂.2]
      · constructor <;> linarith [hy₂.1, hy₁.2]) hc hcount
  refine ⟨j₀, j₁, h0, h01, h1, hlen, fun i i' hi0 hi1 hi0' hi1' => ?_⟩
  obtain ⟨g1, g2⟩ := hg i hi0 hi1
  obtain ⟨g1', g2'⟩ := hg i' hi0' hi1'
  rw [abs_le]
  rcases hσ with rfl | rfl
  · constructor <;> linarith
  · constructor <;> linarith

/-- Along a subsequence, rational ranks `a ≤ u < v ≤ b` with `v - u ≥ c (b - a)/2` whose values
are mutually closer than their distance to `Q(t)`. -/
theorem exists_window_seq {c : ℝ} (hc : 0 < c) (hDW : DyWin k M c)
    (hinj : ∀ n, InjOn (x n) (S.P n)) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {a b t σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (ha : 0 ≤ a) (hab : a < b) (hb : b < 1)
    (hpos : ∀ᶠ n in atTop, ∀ i, ⌈a * (S.P (ψ n)).card⌉₊ ≤ i → i ≤ ⌈b * (S.P (ψ n)).card⌉₊ →
      0 < σ * (val (Vs S x (ψ n)) i - Qs S x (ψ n) t)) :
    ∃ u v : ℚ, a ≤ u ∧ u < v ∧ (v : ℝ) ≤ b ∧ c / 2 * (b - a) ≤ v - u ∧
      ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∀ᶠ n in atTop,
        |Qs S x (ψ (θ n)) v - Qs S x (ψ (θ n)) u| ≤
          σ * (Qs S x (ψ (θ n)) u - Qs S x (ψ (θ n)) t) ∧
        |Qs S x (ψ (θ n)) u - Qs S x (ψ (θ n)) v| ≤
          σ * (Qs S x (ψ (θ n)) v - Qs S x (ψ (θ n)) t) := by
  have hN := tendsto_card_comp (S := S) hψ
  have hex : ∀ n, ∃ j₀ j₁ : ℕ, (⌈b * (S.P (ψ n)).card⌉₊ < (S.P (ψ n)).card ∧
      ∀ i, ⌈a * (S.P (ψ n)).card⌉₊ ≤ i → i ≤ ⌈b * (S.P (ψ n)).card⌉₊ →
        0 < σ * (val (Vs S x (ψ n)) i - Qs S x (ψ n) t)) →
      ⌈a * (S.P (ψ n)).card⌉₊ ≤ j₀ ∧ j₀ ≤ j₁ ∧ j₁ ≤ ⌈b * (S.P (ψ n)).card⌉₊ ∧
      c * ((⌈b * (S.P (ψ n)).card⌉₊ : ℝ) + 1 - ⌈a * (S.P (ψ n)).card⌉₊) ≤ (j₁ : ℝ) + 1 - j₀ ∧
      ∀ i i', j₀ ≤ i → i ≤ j₁ → j₀ ≤ i' → i' ≤ j₁ →
        |val (Vs S x (ψ n)) i' - val (Vs S x (ψ n)) i| ≤
          σ * (val (Vs S x (ψ n)) i - Qs S x (ψ n) t) := by
    intro n
    by_cases hcond : ⌈b * (S.P (ψ n)).card⌉₊ < (S.P (ψ n)).card ∧
        ∀ i, ⌈a * (S.P (ψ n)).card⌉₊ ≤ i → i ≤ ⌈b * (S.P (ψ n)).card⌉₊ →
          0 < σ * (val (Vs S x (ψ n)) i - Qs S x (ψ n) t)
    · obtain ⟨j₀, j₁, h⟩ := hDW (S.P (ψ n)) (S.inF _) (x (ψ n)) (hinj _) _ _
        (ceil_mono_mul hab.le _) hcond.1 (Qs S x (ψ n) t) σ hσ hcond.2
      exact ⟨j₀, j₁, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hcond⟩
  choose j₀ j₁ hj using hex
  have hw := ((eventually_ceil_lt hN (ha.trans hab.le) hb).and hpos).mono (fun n hn => hj n hn)
  obtain ⟨u, v, hau, huv, hvb, hlen, θ, hθ, hθev⟩ := exists_window_limit
    (N := fun n => (S.P (ψ n)).card) (j₀ := j₀) (j₁ := j₁) hN ha hab hc
    (hw.mono fun n h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
  refine ⟨u, v, hau, huv, hvb, hlen, θ, hθ, ?_⟩
  filter_upwards [hθev, hθ.tendsto_atTop.eventually hw] with n hn hwn
  obtain ⟨h1, h2⟩ := hn
  obtain ⟨-, -, -, -, hpair⟩ := hwn
  have huv' := ceil_mono_mul (show (u : ℝ) ≤ v by exact_mod_cast huv.le) (S.P (ψ (θ n))).card
  rw [Qs_eq hinj _ (u : ℝ), Qs_eq hinj _ (v : ℝ)]
  exact ⟨hpair _ _ h1 (huv'.trans h2) (h1.trans huv') h2,
    hpair _ _ (h1.trans huv') h2 h1 (huv'.trans h2)⟩

variable {ψ : ℕ → ℕ} {Rl : ℚ × ℚ × ℚ → ℝ}

/-- Windows to the left of `t`: inside every rank interval `[a, b]` left of `t` there is a
proportional rational subinterval `[u, v]` with `R(u, t, v) ≤ 1/2` in the limit. -/
theorem exists_left_window {c : ℝ} (hc : 0 < c) (hDW : DyWin k M c)
    (hinj : ∀ n, InjOn (x n) (S.P n)) (hD : IsDiag S x ψ Rl) {a b t : ℚ} (ha : 0 ≤ a)
    (hab : a < b) (hbt : b < t) (ht : t < 1) :
    ∃ u v : ℚ, a ≤ u ∧ u < v ∧ v ≤ b ∧ c / 2 * ((b : ℝ) - a) ≤ (v : ℝ) - u ∧
      Rl (u, t, v) ≤ 1 / 2 := by
  have hN := tendsto_card_comp (S := S) hD.1
  have hb0 : (0 : ℝ) ≤ b := by exact_mod_cast (ha.trans hab.le)
  have ht0 : (0 : ℝ) ≤ t := by exact_mod_cast (ha.trans (hab.trans hbt).le)
  obtain ⟨u, v, hau, huv, hvb, hlen, θ, hθ, hev⟩ := exists_window_seq hc hDW hinj hD.1
    (a := a) (b := b) (t := t) (σ := -1) (Or.inr rfl) (by exact_mod_cast ha)
    (by exact_mod_cast hab) (by exact_mod_cast (hbt.trans ht)) (by
      filter_upwards [eventually_ceil_lt_ceil hN hb0 (show (b : ℝ) < t by exact_mod_cast hbt),
        eventually_ceil_lt hN ht0 (show (t : ℝ) < 1 by exact_mod_cast ht)] with n h1 h2
      intro i _ hi
      rw [Qs_eq hinj]
      have := val_lt (V := Vs S x (ψ n)) (show i < ⌈(t : ℝ) * (S.P (ψ n)).card⌉₊ by omega)
        (by rw [card_Vs hinj]; exact h2)
      linarith)
  have hau' : a ≤ u := by exact_mod_cast hau
  have hvb' : v ≤ b := by exact_mod_cast hvb
  have hu0 : 0 ≤ u := ha.trans hau'
  have hvt : v < t := hvb'.trans_lt hbt
  refine ⟨u, v, hau', huv, hvb', hlen, ?_⟩
  refine le_of_tendsto (tendsto_Rs_comp hinj hD hu0 huv.le hvt.le (huv.trans hvt) ht hθ) ?_
  filter_upwards [hev, eventually_Qs_lt hinj (hD.1.comp hθ) (a := (u : ℝ)) (b := (t : ℝ))
    (by exact_mod_cast hu0) (by exact_mod_cast (huv.trans hvt)) (by exact_mod_cast ht)]
    with n hn hlt
  obtain ⟨-, h2⟩ := hn
  have hlt' : Qs S x (ψ (θ n)) u < Qs S x (ψ (θ n)) t := hlt
  rw [Rs, div_le_iff₀ (sub_pos.mpr hlt')]
  have := le_abs_self (Qs S x (ψ (θ n)) u - Qs S x (ψ (θ n)) v)
  have := neg_abs_le (Qs S x (ψ (θ n)) u - Qs S x (ψ (θ n)) v)
  linarith

/-- Windows to the right of `t`: inside every rank interval `[a, b]` right of `t` there is a
proportional rational subinterval `[u, v]` with `R(t, v, u) ≥ 1/2` in the limit. -/
theorem exists_right_window {c : ℝ} (hc : 0 < c) (hDW : DyWin k M c)
    (hinj : ∀ n, InjOn (x n) (S.P n)) (hD : IsDiag S x ψ Rl) {t a b : ℚ} (ht : 0 ≤ t)
    (hta : t < a) (hab : a < b) (hb : b < 1) :
    ∃ u v : ℚ, a ≤ u ∧ u < v ∧ v ≤ b ∧ c / 2 * ((b : ℝ) - a) ≤ (v : ℝ) - u ∧
      1 / 2 ≤ Rl (t, v, u) := by
  have hN := tendsto_card_comp (S := S) hD.1
  have ha0 : (0 : ℝ) ≤ a := by exact_mod_cast (ht.trans hta.le)
  have ht0 : (0 : ℝ) ≤ t := by exact_mod_cast ht
  obtain ⟨u, v, hau, huv, hvb, hlen, θ, hθ, hev⟩ := exists_window_seq hc hDW hinj hD.1
    (a := a) (b := b) (t := t) (σ := 1) (Or.inl rfl) ha0
    (by exact_mod_cast hab) (by exact_mod_cast hb) (by
      filter_upwards [eventually_ceil_lt_ceil hN ht0 (show (t : ℝ) < a by exact_mod_cast hta),
        eventually_ceil_lt hN (ha0.trans (show (a : ℝ) ≤ b by exact_mod_cast hab.le))
          (show (b : ℝ) < 1 by exact_mod_cast hb)] with n h1 h2
      intro i hi hib
      rw [Qs_eq hinj]
      have := val_lt (V := Vs S x (ψ n)) (show ⌈(t : ℝ) * (S.P (ψ n)).card⌉₊ < i by omega)
        (by rw [card_Vs hinj]; omega)
      linarith)
  have hau' : a ≤ u := by exact_mod_cast hau
  have hvb' : v ≤ b := by exact_mod_cast hvb
  have htu : t < u := hta.trans_le hau'
  have hv1 : v < 1 := hvb'.trans_lt hb
  refine ⟨u, v, hau', huv, hvb', hlen, ?_⟩
  refine ge_of_tendsto (tendsto_Rs_comp hinj hD ht htu.le huv.le (htu.trans huv) hv1 hθ) ?_
  filter_upwards [hev, eventually_Qs_lt hinj (hD.1.comp hθ) (a := (t : ℝ)) (b := (u : ℝ))
    (by exact_mod_cast ht) (by exact_mod_cast htu) (by exact_mod_cast (huv.trans hv1))]
    with n hn hlt
  obtain ⟨h1, -⟩ := hn
  have hlt' : Qs S x (ψ (θ n)) t < Qs S x (ψ (θ n)) u := hlt
  have m := Qs_mono (S := S) (x := x) (ψ (θ n)) (show (u : ℝ) ≤ v by exact_mod_cast huv.le)
  have hpos : 0 < Qs S x (ψ (θ n)) v - Qs S x (ψ (θ n)) t := by linarith
  rw [Rs, le_div_iff₀ hpos]
  have := le_abs_self (Qs S x (ψ (θ n)) v - Qs S x (ψ (θ n)) u)
  linarith

/-! ### Almost every rank lies in a good interval -/

/-- If Lemma 9 fails, almost every rank `p ∈ (0, t)` lies in a good interval left of `t`. -/
theorem volume_not_lft (hk : 4 ≤ k) (hM : 1 ≤ M) {c : ℝ} (hc : 0 < c) (hDW : DyWin k M c)
    (hinj : ∀ n, InjOn (x n) (S.P n)) (H : ¬ BlockConclusion S x) (hD : IsDiag S x ψ Rl) {t : ℚ}
    (ht1 : t < 1) :
    volume (Ioo 0 (t : ℝ) \ {p | ∃ lo hi, lo < p ∧ p < hi ∧ Lft S x ψ t lo hi}) = 0 := by
  obtain ⟨E, hE⟩ : ∃ E, E = Ioo 0 (t : ℝ) \ {p | ∃ lo hi, lo < p ∧ p < hi ∧ Lft S x ψ t lo hi} :=
    ⟨_, rfl⟩
  rw [← hE]
  have hEsub : E = E ∩ Ioo 0 (t : ℝ) := by
    rw [hE]; exact (inter_eq_left.mpr sdiff_subset).symm
  rw [hEsub]
  refine null_of_porous (c := min c 1 / 2) (by positivity) (by linarith [min_le_right c 1]) ?_
  intro a b ha hab hbt
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hbt' : b < t := by exact_mod_cast hbt
  obtain ⟨u, v, hau, huv, hvb, hlen, hR⟩ := exists_left_window hc hDW hinj hD ha'.le hab hbt' ht1
  have hu0 : 0 ≤ u := ha'.le.trans hau
  have hvt : v < t := hvb.trans_lt hbt'
  refine ⟨u, v, hau, huv, hvb, ?_, ?_⟩
  · have hab' : (a : ℝ) < b := by exact_mod_cast hab
    have : min c 1 / 2 * ((b : ℝ) - a) ≤ c / 2 * ((b : ℝ) - a) :=
      mul_le_mul_of_nonneg_right (by linarith [min_le_left c 1]) (by linarith)
    linarith
  · refine measure_mono_null ?_ (volume_not_const hk hM hinj H hD hu0 huv (hvt.trans ht1))
    rintro s ⟨hsE, hsuv⟩
    refine ⟨hsuv, fun hsC => ?_⟩
    obtain ⟨p₁, p₂, h1, hp1s, hsp2, h2, hc'⟩ := hsC
    rw [hE] at hsE
    have h12 : p₁ ≤ p₂ := by exact_mod_cast (hp1s.trans hsp2).le
    exact hsE.2 ⟨p₁, p₂, hp1s, hsp2,
      lft_of_const hinj hD hu0 huv hvt ht1 hR h1 h12 h2 hc'⟩

/-- If Lemma 9 fails, almost every rank `p ∈ (t, 1)` lies in a good interval right of `t`. -/
theorem volume_not_rgt (hk : 4 ≤ k) (hM : 1 ≤ M) {c : ℝ} (hc : 0 < c) (hDW : DyWin k M c)
    (hinj : ∀ n, InjOn (x n) (S.P n)) (H : ¬ BlockConclusion S x) (hD : IsDiag S x ψ Rl) {t : ℚ}
    (ht0 : 0 < t) :
    volume (Ioo (t : ℝ) 1 \ {p | ∃ lo hi, lo < p ∧ p < hi ∧ Rgt S x ψ t lo hi}) = 0 := by
  obtain ⟨E, hE⟩ : ∃ E, E = Ioo (t : ℝ) 1 \ {p | ∃ lo hi, lo < p ∧ p < hi ∧ Rgt S x ψ t lo hi} :=
    ⟨_, rfl⟩
  rw [← hE]
  have hEsub : E = E ∩ Ioo (t : ℝ) 1 := by
    rw [hE]; exact (inter_eq_left.mpr sdiff_subset).symm
  rw [hEsub]
  refine null_of_porous (c := min c 1 / 2) (by positivity) (by linarith [min_le_right c 1]) ?_
  intro a b ha hab hb1
  have ha' : t < a := by exact_mod_cast ha
  have hb1' : b < 1 := by exact_mod_cast hb1
  obtain ⟨u, v, hau, huv, hvb, hlen, hR⟩ :=
    exists_right_window hc hDW hinj hD ht0.le ha' hab hb1'
  have htu : t < u := ha'.trans_le hau
  have hv1 : v < 1 := hvb.trans_lt hb1'
  refine ⟨u, v, hau, huv, hvb, ?_, ?_⟩
  · have hab' : (a : ℝ) < b := by exact_mod_cast hab
    have : min c 1 / 2 * ((b : ℝ) - a) ≤ c / 2 * ((b : ℝ) - a) :=
      mul_le_mul_of_nonneg_right (by linarith [min_le_left c 1]) (by linarith)
    linarith
  · refine measure_mono_null ?_
      (volume_not_const hk hM hinj H hD (ht0.le.trans htu.le) huv hv1)
    rintro s ⟨hsE, hsuv⟩
    refine ⟨hsuv, fun hsC => ?_⟩
    obtain ⟨p₁, p₂, h1, hp1s, hsp2, h2, hc'⟩ := hsC
    rw [hE] at hsE
    have h12 : p₁ ≤ p₂ := by exact_mod_cast (hp1s.trans hsp2).le
    exact hsE.2 ⟨p₁, p₂, hp1s, hsp2,
      rgt_of_const hinj hD ht0.le htu huv hv1 hR h1 h12 h2 hc'⟩

end Sequence

end AtomlessBlock

end BLBC
