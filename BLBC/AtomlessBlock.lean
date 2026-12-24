/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.AtomlessBlock.Sequence
public import BLBC.ThreeStrips

@[expose] public section

/-!
# Lemma 9 (atomless block)

Paper reference: §5.1, Lemma 9 (`lem:atomless-block`).

Proof (by contradiction, following the paper with two simplifications). Suppose no block has an
atomless limit (`¬ BlockConclusion S x`). Then (`AtomlessBlock/Sequence.lean`):
* by Lemma 7 every limit of rescaled block distributions is purely atomic, so along a diagonal
  subsequence `ψ` the limits `R(u, v, ·)` of normalized positions are locally constant off a null
  set (intervals of constancy);
* by Lemma 4, every rank interval left (right) of a rank `t` contains a proportional subinterval
  which is short compared with its distance to `t`; with the previous point and the porosity
  lemma `null_of_porous` (in place of the Lebesgue density theorem), almost every rank `p < t`
  (`p > t`) lies in a rank interval of length `o(distance to Q(t))` (`volume_not_lft`,
  `volume_not_rgt`).

Cut the ranks into `m = m₀ r` cells grouped into `m₀ = 256 (k - 3) M` coarse cells; for large `r`
only a small fraction of the cells are bad (`exists_few_bad_cells`). For large `n`, the counting
step `exists_good_triple` (pair bound and quadratic lower bound) gives three good cells in
distinct coarse cells meeting `Ω(n²)` collinear triples, while the cells are strips of density
`1/(2m)` whose half-widths are at most `η` times their separations (separated by the coarse grid
points `t = i/m₀`). This contradicts Proposition 8 (`three_strips`); see
`false_of_few_bad_cells`.

The paper instead passes to a limit `τ` of collinear-triple measures on `[0, 1]³` and chooses a
box of positive `τ`-mass; the cell counting above is the finitary version of that step.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BLBC

open scoped Classical

namespace AtomlessBlock

/-- Two strips on either side of a value `qt`, each of width small compared with its distance
to `qt`, are separated: their half-widths are small compared with the distance of their
centers. -/
theorem sep_ineq {qa qa1 qb qb1 qt η : ℝ} (hη : 0 < η) (ha : qa ≤ qa1) (hb : qb ≤ qb1)
    (hL1 : 0 < qt - qa1) (hL2 : qa1 - qa ≤ η * (qt - qa1)) (hR1 : 0 < qb - qt)
    (hR2 : qb1 - qb ≤ η * (qb - qt)) :
    (qa + qa1) / 2 < (qb + qb1) / 2 ∧ (qa1 - qa) / 2 ≤ η * ((qb + qb1) / 2 - (qa + qa1) / 2) ∧
      (qb1 - qb) / 2 ≤ η * ((qb + qb1) / 2 - (qa + qa1) / 2) := by
  have h1 : qt - qa1 ≤ (qb + qb1) / 2 - (qa + qa1) / 2 := by linarith
  have h2 : qb - qt ≤ (qb + qb1) / 2 - (qa + qa1) / 2 := by linarith
  have e1 := mul_le_mul_of_nonneg_left h1 hη.le
  have e2 := mul_le_mul_of_nonneg_left h2 hη.le
  have p1 := mul_pos hη hL1
  have p2 := mul_pos hη hR1
  exact ⟨by linarith, by linarith, by linarith⟩

variable {k M : ℕ}

theorem mem_cellPts_Qs {S : FSeq k M} {x : ℕ → Pt →ᵃ[ℝ] ℝ} {n m a : ℕ} (hm : 0 < m) {p : Pt}
    (hp : p ∈ cellPts (S.P n) (x n) m a) :
    Qs S x n ((a : ℝ) / (m : ℝ)) ≤ x n p ∧ x n p ≤ Qs S x n (((a : ℝ) + 1) / (m : ℝ)) :=
  mem_cellPts_bounds hm hp

/-- **The final contradiction with Proposition 8.** If only a small fraction of the cells are
bad, three good cells in distinct coarse cells are strips violating Proposition 8. -/
theorem false_of_few_bad_cells (hk : 4 ≤ k) (hM : 1 ≤ M) {S : FSeq k M}
    {x : ℕ → Pt →ᵃ[ℝ] ℝ} (hinj : ∀ n, InjOn (x n) (S.P n)) {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    {m₀ r : ℕ} (hr : 0 < r) (hm₀ : 256 * (k - 3) * M ≤ m₀)
    (hbad : (((Finset.range (m₀ * r)).filter
      (fun a => ¬ CellGood m₀ r (Lft S x ψ) (Rgt S x ψ) a)).card : ℝ) ≤
        1 / (384 * ((k - 3 : ℕ) : ℝ) * M) * ((m₀ * r : ℕ) : ℝ)) : False := by
  have hK : (0 : ℝ) < ((k - 3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 3 by omega)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hm₀pos : 0 < m₀ :=
    lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)) hm₀
  have hmpos : 0 < m₀ * r := Nat.mul_pos hm₀pos hr
  have hm' : (0 : ℝ) < ((m₀ * r : ℕ) : ℝ) := by exact_mod_cast hmpos
  obtain ⟨η, hη, N₀, H8⟩ := three_strips hk hM (1 / (2 * ((m₀ * r : ℕ) : ℝ))) (by positivity)
    (1 / (64 * (M : ℝ) * ((m₀ * r : ℕ) : ℝ) ^ 3)) (by positivity)
  have hN := tendsto_card_comp (S := S) hψ
  -- for large `n`, every good cell has its good intervals at precision `η`
  have hgood : ∀ᶠ n in atTop, ∀ a ∈ Finset.range (m₀ * r),
      CellGood m₀ r (Lft S x ψ) (Rgt S x ψ) a → ∀ i ∈ Finset.Ico 1 m₀,
      (a / r < i → 0 < Qs S x (ψ n) ((i : ℝ) / m₀) -
          Qs S x (ψ n) (((a : ℝ) + 1) / ((m₀ * r : ℕ) : ℝ)) ∧
        Qs S x (ψ n) (((a : ℝ) + 1) / ((m₀ * r : ℕ) : ℝ)) -
          Qs S x (ψ n) ((a : ℝ) / ((m₀ * r : ℕ) : ℝ)) ≤
        η * (Qs S x (ψ n) ((i : ℝ) / m₀) - Qs S x (ψ n) (((a : ℝ) + 1) / ((m₀ * r : ℕ) : ℝ)))) ∧
      (i ≤ a / r → 0 < Qs S x (ψ n) ((a : ℝ) / ((m₀ * r : ℕ) : ℝ)) -
          Qs S x (ψ n) ((i : ℝ) / m₀) ∧
        Qs S x (ψ n) (((a : ℝ) + 1) / ((m₀ * r : ℕ) : ℝ)) -
          Qs S x (ψ n) ((a : ℝ) / ((m₀ * r : ℕ) : ℝ)) ≤
        η * (Qs S x (ψ n) ((a : ℝ) / ((m₀ * r : ℕ) : ℝ)) - Qs S x (ψ n) ((i : ℝ) / m₀))) := by
    rw [Filter.eventually_all_finset]
    intro a _
    by_cases hga : CellGood m₀ r (Lft S x ψ) (Rgt S x ψ) a
    · have hall : ∀ᶠ n in atTop, ∀ i ∈ Finset.Ico 1 m₀,
          (a / r < i → 0 < Qs S x (ψ n) ((i : ℝ) / m₀) -
              Qs S x (ψ n) (((a : ℝ) + 1) / ((m₀ * r : ℕ) : ℝ)) ∧
            Qs S x (ψ n) (((a : ℝ) + 1) / ((m₀ * r : ℕ) : ℝ)) -
              Qs S x (ψ n) ((a : ℝ) / ((m₀ * r : ℕ) : ℝ)) ≤
            η * (Qs S x (ψ n) ((i : ℝ) / m₀) -
              Qs S x (ψ n) (((a : ℝ) + 1) / ((m₀ * r : ℕ) : ℝ)))) ∧
          (i ≤ a / r → 0 < Qs S x (ψ n) ((a : ℝ) / ((m₀ * r : ℕ) : ℝ)) -
              Qs S x (ψ n) ((i : ℝ) / m₀) ∧
            Qs S x (ψ n) (((a : ℝ) + 1) / ((m₀ * r : ℕ) : ℝ)) -
              Qs S x (ψ n) ((a : ℝ) / ((m₀ * r : ℕ) : ℝ)) ≤
            η * (Qs S x (ψ n) ((a : ℝ) / ((m₀ * r : ℕ) : ℝ)) -
              Qs S x (ψ n) ((i : ℝ) / m₀))) := by
        rw [Filter.eventually_all_finset]
        intro i hi
        obtain ⟨hL, hR⟩ := hga i hi
        by_cases hai : a / r < i
        · filter_upwards [hL hai η hη] with n hn
          exact ⟨fun _ => hn, fun h => absurd h (not_le.mpr hai)⟩
        · filter_upwards [hR (not_lt.mp hai) η hη] with n hn
          exact ⟨fun h => absurd h hai, fun _ => hn⟩
      filter_upwards [hall] with n hn _
      exact hn
    · exact Eventually.of_forall (fun n h => absurd h hga)
  obtain ⟨n, hgn, hN₀, h8M, h2m⟩ := (hgood.and ((hN.eventually_ge_atTop N₀).and
    ((hN.eventually_ge_atTop (8 * M)).and (hN.eventually_ge_atTop (2 * (m₀ * r)))))).exists
  -- three good cells in distinct coarse cells, meeting many collinear triples
  obtain ⟨a, b, c, ha, hb, hc, hga, hgb, hgc, hab, hbc, htri⟩ := exists_good_triple hk hM
    (S.inF (ψ n)) (hinj (ψ n)) hr hm₀ (CellGood m₀ r (Lft S x ψ) (Rgt S x ψ))
    (δ := 1 / (384 * ((k - 3 : ℕ) : ℝ) * M))
    (le_of_eq (one_div_mul_cancel (ne_of_gt (mul_pos (mul_pos (by norm_num) hK) hM0))))
    hbad h8M (by omega)
  -- the strips
  obtain ⟨Xc, hXc⟩ : ∃ Xc : ℕ → ℝ, Xc = fun j : ℕ => (Qs S x (ψ n) ((j : ℝ) / ((m₀ * r : ℕ) : ℝ)) +
      Qs S x (ψ n) (((j : ℝ) + 1) / ((m₀ * r : ℕ) : ℝ))) / 2 := ⟨_, rfl⟩
  obtain ⟨rc, hrc⟩ : ∃ rc : ℕ → ℝ, rc = fun j : ℕ =>
      (Qs S x (ψ n) (((j : ℝ) + 1) / ((m₀ * r : ℕ) : ℝ)) -
        Qs S x (ψ n) ((j : ℝ) / ((m₀ * r : ℕ) : ℝ))) / 2 := ⟨_, rfl⟩
  have hcellmono : ∀ j : ℕ, Qs S x (ψ n) ((j : ℝ) / ((m₀ * r : ℕ) : ℝ)) ≤
      Qs S x (ψ n) (((j : ℝ) + 1) / ((m₀ * r : ℕ) : ℝ)) := fun j =>
    Qs_mono _ (div_le_div_of_nonneg_right (by linarith) hm'.le)
  have hpair : ∀ j j', j < m₀ * r → j' < m₀ * r → CellGood m₀ r (Lft S x ψ) (Rgt S x ψ) j →
      CellGood m₀ r (Lft S x ψ) (Rgt S x ψ) j' → j / r < j' / r →
      Xc j < Xc j' ∧ rc j ≤ η * (Xc j' - Xc j) ∧ rc j' ≤ η * (Xc j' - Xc j) := by
    intro j j' hj hj' hgj hgj' hjj'
    have hj'm : j' / r < m₀ := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj')
    have hi : j / r + 1 ∈ Finset.Ico 1 m₀ := Finset.mem_Ico.mpr ⟨Nat.le_add_left 1 _, by omega⟩
    have hL := (hgn j (Finset.mem_range.mpr hj) hgj (j / r + 1) hi).1 (by omega)
    have hR := (hgn j' (Finset.mem_range.mpr hj') hgj' (j / r + 1) hi).2 (by omega)
    simp only [hXc, hrc]
    exact sep_ineq hη (hcellmono j) (hcellmono j') hL.1 hL.2 hR.1 hR.2
  have hidx_lt : ∀ i : Fin 3, ![a, b, c] i < m₀ * r := by
    intro i; fin_cases i <;> simp [ha, hb, hc]
  have hidx_good : ∀ i : Fin 3, CellGood m₀ r (Lft S x ψ) (Rgt S x ψ) (![a, b, c] i) := by
    intro i; fin_cases i <;> simp [hga, hgb, hgc]
  have hidx_mono : ∀ i j : Fin 3, i < j → ![a, b, c] i / r < ![a, b, c] j / r := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
  have hNpos : (0 : ℝ) < (S.P (ψ n)).card := by exact_mod_cast (S.nonempty (ψ n)).card_pos
  have h2m' : (2 * ((m₀ * r : ℕ) : ℝ)) ≤ (S.P (ψ n)).card := by exact_mod_cast h2m
  have H8' := H8 (S.P (ψ n)) (S.inF _) hN₀ (x (ψ n))
    (fun i => cellPts (S.P (ψ n)) (x (ψ n)) (m₀ * r) (![a, b, c] i))
    (fun i => Xc (![a, b, c] i)) (fun i => rc (![a, b, c] i))
    (fun i => Finset.filter_subset _ _)
    (fun i => by
      have h := (card_cellPts (hinj (ψ n)) hmpos (hidx_lt i)).2
      have e : 1 / (2 * ((m₀ * r : ℕ) : ℝ)) * (S.P (ψ n)).card ≤
          ((S.P (ψ n)).card : ℝ) / ((m₀ * r : ℕ) : ℝ) - 1 := by
        rw [div_sub_one hm'.ne', le_div_iff₀ hm']
        have : 1 / (2 * ((m₀ * r : ℕ) : ℝ)) * (S.P (ψ n)).card * ((m₀ * r : ℕ) : ℝ) =
            ((S.P (ψ n)).card : ℝ) / 2 := by
          field_simp
        rw [this]
        linarith
      exact e.trans h)
    (fun i p hp => by
      have h := mem_cellPts_Qs (S := S) (x := x) (n := ψ n) hmpos hp
      simp only [hXc, hrc]
      rw [abs_le]
      constructor <;> linarith [h.1, h.2])
    (fun i j hij => by
      rcases lt_or_gt_of_ne hij with h | h
      · exact (hpair _ _ (hidx_lt i) (hidx_lt j) (hidx_good i) (hidx_good j)
          (hidx_mono i j h)).1.ne
      · exact (hpair _ _ (hidx_lt j) (hidx_lt i) (hidx_good j) (hidx_good i)
          (hidx_mono j i h)).1.ne')
    (fun i j hij => by
      rcases lt_or_gt_of_ne hij with h | h
      · obtain ⟨h1, h2, -⟩ := hpair _ _ (hidx_lt i) (hidx_lt j) (hidx_good i) (hidx_good j)
          (hidx_mono i j h)
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h1)]
        exact h2
      · obtain ⟨h1, -, h3⟩ := hpair _ _ (hidx_lt j) (hidx_lt i) (hidx_good j) (hidx_good i)
          (hidx_mono j i h)
        rw [abs_of_pos (sub_pos.mpr h1)]
        exact h3)
  have H8'' : ((stripTriples (cellPts (S.P (ψ n)) (x (ψ n)) (m₀ * r) a)
      (cellPts (S.P (ψ n)) (x (ψ n)) (m₀ * r) b)
      (cellPts (S.P (ψ n)) (x (ψ n)) (m₀ * r) c)).card : ℝ) ≤
      1 / (64 * (M : ℝ) * ((m₀ * r : ℕ) : ℝ) ^ 3) * ((S.P (ψ n)).card : ℝ) ^ 2 := H8'
  have hpos : 0 < 1 / (64 * (M : ℝ) * ((m₀ * r : ℕ) : ℝ) ^ 3) * ((S.P (ψ n)).card : ℝ) ^ 2 := by
    positivity
  have heq : ((S.P (ψ n)).card : ℝ) ^ 2 / (32 * M * ((m₀ * r : ℕ) : ℝ) ^ 3) =
      2 * (1 / (64 * (M : ℝ) * ((m₀ * r : ℕ) : ℝ) ^ 3) * ((S.P (ψ n)).card : ℝ) ^ 2) := by
    field_simp
    ring
  linarith

/-- The conclusion of Lemma 9 holds for `S` and `x`. -/
theorem blockConclusion_of_injOn (hk : 4 ≤ k) (hM : 1 ≤ M) (S : FSeq k M)
    (x : ℕ → Pt →ᵃ[ℝ] ℝ) (hinj : ∀ n, InjOn (x n) (S.P n)) : BlockConclusion S x := by
  by_contra H
  obtain ⟨c, hc, hDW⟩ := exists_dyWin hk hM
  obtain ⟨ψ, Rl, hD⟩ := exists_isDiag S x
  obtain ⟨m₀, hm₀d⟩ : ∃ m₀ : ℕ, m₀ = 256 * (k - 3) * M := ⟨_, rfl⟩
  have hm₀ : 0 < m₀ := by
    rw [hm₀d]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)
  have hm₀' : (0 : ℚ) < m₀ := by exact_mod_cast hm₀
  have hK : (0 : ℝ) < ((k - 3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 3 by omega)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hL : ∀ i ∈ Finset.Ico 1 m₀, volume (Ioo 0 ((i : ℝ) / m₀) \
      {p | ∃ lo hi, lo < p ∧ p < hi ∧ Lft S x ψ ((i : ℝ) / m₀) lo hi}) = 0 := by
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    have ht1 : (i : ℚ) / m₀ < 1 := by
      rw [div_lt_one hm₀']; exact_mod_cast hi'.2
    have h := volume_not_lft hk hM hc hDW hinj H hD ht1
    have e : (((i : ℚ) / m₀ : ℚ) : ℝ) = (i : ℝ) / m₀ := by push_cast; rfl
    rw [e] at h
    exact h
  have hR : ∀ i ∈ Finset.Ico 1 m₀, volume (Ioo ((i : ℝ) / m₀) 1 \
      {p | ∃ lo hi, lo < p ∧ p < hi ∧ Rgt S x ψ ((i : ℝ) / m₀) lo hi}) = 0 := by
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    have ht0 : 0 < (i : ℚ) / m₀ := by
      have : (0 : ℚ) < i := by exact_mod_cast hi'.1
      positivity
    have h := volume_not_rgt hk hM hc hDW hinj H hD ht0
    have e : (((i : ℚ) / m₀ : ℚ) : ℝ) = (i : ℝ) / m₀ := by push_cast; rfl
    rw [e] at h
    exact h
  obtain ⟨r, hr, hbad⟩ := exists_few_bad_cells hm₀ (Lft := Lft S x ψ) (Rgt := Rgt S x ψ)
    (fun _ _ _ _ _ h h1 h2 => lft_mono h h1 h2) (fun _ _ _ _ _ h h1 h2 => rgt_mono h h1 h2)
    hL hR (δ := 1 / (384 * ((k - 3 : ℕ) : ℝ) * M))
    (one_div_pos.mpr (mul_pos (mul_pos (by norm_num) hK) hM0))
  exact false_of_few_bad_cells hk hM hinj hD.1 hr hm₀d.ge hbad

end AtomlessBlock

/-- **Lemma 9** (atomless block). If affine coordinates `xₙ` take distinct values
on `Pₙ ∈ 𝓕`, then along a subsequence there are consecutive blocks `Bₙ = [αₙ, βₙ]` (with `αₙ, βₙ`
attained) of size `Ω(n)` on which the rescaled coordinate `(x - αₙ)/(βₙ - αₙ)` has an atomless
limiting distribution. -/
theorem atomless_block {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) (S : FSeq k M)
    (x : ℕ → Pt →ᵃ[ℝ] ℝ) (hinj : ∀ n, Set.InjOn (x n) (S.P n)) :
    ∃ (c : ℝ) (φ : ℕ → ℕ) (α β : ℕ → ℝ) (ν : ProbabilityMeasure ℝ)
      (hB : ∀ n, (slab (S.P (φ n)) (x (φ n)) (α n) (β n)).Nonempty),
      0 < c ∧ StrictMono φ ∧ (∀ n, α n < β n) ∧
      (∀ n, ∃ p ∈ S.P (φ n), x (φ n) p = α n) ∧ (∀ n, ∃ p ∈ S.P (φ n), x (φ n) p = β n) ∧
      (∀ n, c * (S.P (φ n)).card ≤ (slab (S.P (φ n)) (x (φ n)) (α n) (β n)).card) ∧
      Tendsto (fun n => empiricalPM (fun p => (x (φ n) p - α n) / (β n - α n))
        (slab (S.P (φ n)) (x (φ n)) (α n) (β n)) (hB n)) atTop (𝓝 ν) ∧
      Atomless (ν : Measure ℝ) :=
  AtomlessBlock.blockConclusion_of_injOn hk hM S x hinj

end BLBC
