/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.DyadicDistances.Separated

@[expose] public section

/-!
# Lemma 4 (dyadic distances): magnitudes (2.4) and the forward inequality (2.5)

Paper reference: §2.4, proof of Lemma 4, "Reversing the order", from (2.4) through (2.5).

Everything is stated for a coordinate system `Coords Q X Y` whose last point `q` (smallest `X`)
has `Y q = 0` and few exceptional pairs.
* `magnitude_count`, `magnitude_bound`: (2.4), the magnitudes `|y|` are spread out;
* `forward_count`, `forward_bound`: (2.5), `|y_j| > 4 |y_h|` for most pairs `j < h`.
-/

open Set

namespace BLBC

open scoped Classical

namespace DyadicDistances


/-! ### Magnitudes (2.4) -/

/-- Blockers between the last point `q` (with `y_q = 0`) and a point of the strip
`d ≤ y ≤ 2d` lie in `|y| ≤ d/8`, unless the triple is exceptional. -/
theorem magnitude_count {k M : ℕ} (hM : 1 ≤ M) {Q : Finset Pt} (hQ : InF k M Q) {X Y : Pt → ℝ}
    (hc : Coords Q X Y) {q : Pt} (hq : q ∈ Q) (hYq : Y q = 0) (hXq : ∀ i ∈ Q, X q ≤ X i)
    {d : ℝ} (hd : 0 < d) :
    (Q.filter (fun i => d ≤ Y i ∧ Y i ≤ 2 * d)).card ≤
      M * ((Q.filter (fun i => |Y i| ≤ d / 8)).card * (k - 3) +
        (Q.filter (fun i => (i, q) ∈ badPairs Q X)).card + 1) := by
  set S := Q.filter (fun i => d ≤ Y i ∧ Y i ≤ 2 * d) with hS
  set T := Q.filter (fun i => |Y i| ≤ d / 8) with hT
  set E := Q.filter (fun i => (i, q) ∈ badPairs Q X) with hE
  have hSi : IsIsland Q S :=
    hc.island_filter (isIsland_self Q) convex_univ (convex_Icc d (2 * d)) _
      (fun p _ => by simp [Set.mem_Icc])
  have hqS : q ∉ S := by
    intro h
    have := (Finset.mem_filter.mp h).2.1
    rw [hYq] at this
    linarith
  have h1 := island_bound_mul hQ hM hSi hq hqS
  have hcov : S.filter (fun i => ¬ Sees Q q i ∧ (i, q) ∉ badPairs Q X) ⊆
      T.biUnion (fun j => lineSet Q j q) := by
    intro i hi
    obtain ⟨hiS, hns, hnb⟩ := Finset.mem_filter.mp hi
    obtain ⟨hiQ, hdi, hi2⟩ := Finset.mem_filter.mp hiS
    have hne : q ≠ i := by
      intro e; rw [← e, hYq] at hdi; linarith
    obtain ⟨j, hjQ, hsb⟩ := exists_blocker_of_not_sees hne hns
    have hsb' : Sbtw ℝ i j q := sbtw_comm.mp hsb
    have hXqi : X q < X i := lt_of_le_of_ne (hXq i hiQ) (fun e => hne (hc.inj hq hiQ e))
    have hncl : ¬ Close X i j := by
      intro hcl
      apply hnb
      simp only [badPairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hiQ, hq⟩, j, hjQ, hsb', hcl⟩
    have hXj := hc.btw hiQ hjQ hq hsb' hXqi
    have hXi := hc.pos i hiQ
    have hXj0 := hc.pos j hjQ
    have h16 : 16 * X j ≤ X i := by
      by_contra h
      push Not at h
      exact hncl ⟨h, by linarith⟩
    have hil := hc.interp_le hiQ hjQ hq hsb'
    rw [hYq, sub_zero, sub_zero] at hil
    have hYi : |Y i| ≤ 2 * d := by rw [abs_of_nonneg (by linarith)]; exact hi2
    have hYj : |Y j| ≤ d / 8 := by
      have a1 : |Y j| * X i ≤ X j * (2 * d) :=
        hil.trans (mul_le_mul_of_nonneg_left hYi hXj0.le)
      have a2 : X j * (2 * d) * 16 ≤ X i * (2 * d) := by nlinarith
      have a3 : |Y j| * X i ≤ d / 8 * X i := by linarith
      exact le_of_mul_le_mul_right a3 hXi
    simp only [Finset.mem_biUnion]
    exact ⟨j, Finset.mem_filter.mpr ⟨hjQ, hYj⟩, mem_lineSet_left hiQ hsb'⟩
  have hsplit : S.filter (fun i => ¬ Sees Q q i) ⊆
      S.filter (fun i => ¬ Sees Q q i ∧ (i, q) ∉ badPairs Q X) ∪ E := by
    intro i hi
    obtain ⟨hiS, hns⟩ := Finset.mem_filter.mp hi
    by_cases hb : (i, q) ∈ badPairs Q X
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiS).1, hb⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiS, hns, hb⟩)
  have h2 : (S.filter (fun i => ¬ Sees Q q i)).card ≤ T.card * (k - 3) + E.card := by
    calc _ ≤ _ := Finset.card_le_card hsplit
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ T.card * (k - 3) + E.card := by
        gcongr
        exact card_le_of_subset_biUnion hcov
          (fun j hj => lineSet_card hQ.1 (Finset.mem_filter.mp hj).1 hq)
  calc S.card ≤ M * ((S.filter (fun i => ¬ Sees Q q i)).card + 1) := h1
    _ ≤ _ := by gcongr

/-- **Equation (2.4).** If the windows `[d, 16d]` of `X` contain few points, the last point `q`
has `Y q = 0` and few exceptional pairs, then every strip `d ≤ y ≤ 2d` contains fewer than
`β |Q|` points. -/
theorem magnitude_bound {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) {β : ℝ} (hβ : 0 < β) :
    ∃ δ > 0, ∃ N₀ : ℝ, ∀ (Q : Finset Pt) (X Y : Pt → ℝ) (q : Pt) (W e : ℕ),
      InF k M Q → Coords Q X Y →
      (∀ d : ℝ, 0 < d → (Q.filter (fun p => d ≤ X p ∧ X p ≤ 16 * d)).card ≤ W) →
      q ∈ Q → Y q = 0 → (∀ i ∈ Q, X q ≤ X i) →
      (Q.filter (fun i => (i, q) ∈ badPairs Q X)).card ≤ e →
      N₀ ≤ Q.card → (W : ℝ) ≤ δ * Q.card → (e : ℝ) ≤ δ * Q.card →
      ∀ d : ℝ, 0 < d → ((Q.filter (fun i => d ≤ Y i ∧ Y i ≤ 2 * d)).card : ℝ) < β * Q.card := by
  set K := k - 3 with hKdef
  have hK : 1 ≤ K := by omega
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  set α : ℝ := β / (8 * M * K) with hα
  have hα0 : 0 < α := by positivity
  have hβα : β = α * (8 * M * K) := by rw [hα]; field_simp
  obtain ⟨δs, hδs, Ns, hNs⟩ := separated_arith hK hM hα0
  refine ⟨min (β / (4 * M)) δs, by positivity, max Ns (4 * M * K / β), ?_⟩
  intro Q X Y q W e hQ hc hW hq hYq hXq he hn hWn hen d hd
  by_contra hcon
  push Not at hcon
  set n := Q.card with hndef
  set S := Q.filter (fun i => d ≤ Y i ∧ Y i ≤ 2 * d) with hS
  set T := Q.filter (fun i => |Y i| ≤ d / 8) with hT
  have hmc := magnitude_count hM hQ hc hq hYq hXq hd
  have hmc' : (S.card : ℝ) ≤ M * (T.card * K + e + 1) := by
    have : S.card ≤ M * (T.card * K + e + 1) := hmc.trans (by gcongr)
    exact_mod_cast this
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hn4 : 4 * M * K ≤ β * n := by
    have := (le_max_right _ _).trans hn
    rw [div_le_iff₀ hβ] at this; linarith
  have hMK : (M:ℝ) ≤ M * K := by nlinarith
  have hen' : M * (e : ℝ) ≤ β * n / 4 := by
    have := hen.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn0)
    calc M * (e:ℝ) ≤ M * (β / (4 * M) * n) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = β * n / 4 := by field_simp
  have hTlow : 4 * α * n ≤ T.card := by
    have h1 : β * n ≤ 2 * (M * K * T.card) := by nlinarith
    have hMK0 : (0:ℝ) < 2 * (M * K) := by positivity
    have : 4 * α * n * (2 * (M * K)) ≤ T.card * (2 * (M * K)) := by
      rw [hβα] at h1; nlinarith
    exact le_of_mul_le_mul_right this hMK0
  have hSlow : 4 * α * n ≤ S.card := by
    have : 4 * α ≤ β := by rw [hβα]; nlinarith
    nlinarith
  have h2an : 1 ≤ 2 * α * n := by
    have : 1 * (4 * M * K) ≤ 2 * α * n * (4 * M * K) := by
      rw [hβα] at hn4; nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  have hSi : IsIsland Q S :=
    hc.island_filter (isIsland_self Q) convex_univ (convex_Icc d (2 * d)) _
      (fun p _ => by simp [Set.mem_Icc])
  have hTi : IsIsland Q T :=
    hc.island_filter (isIsland_self Q) convex_univ (convex_Icc (-(d / 8)) (d / 8)) _
      (fun p _ => by simp [Set.mem_Icc, abs_le])
  obtain ⟨A, B, hAi, hBi, hsub, hAB, hAc, hBc⟩ := median_split hc hTi hSi
  set s := min (T.card / 2) (S.card / 2) with hsdef
  have hs : α * n ≤ s := by
    have hT2 : T.card ≤ 2 * (T.card / 2) + 1 := by omega
    have hS2 : S.card ≤ 2 * (S.card / 2) + 1 := by omega
    have hT2' : (T.card : ℝ) ≤ 2 * ((T.card / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hT2
    have hS2' : (S.card : ℝ) ≤ 2 * ((S.card / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hS2
    rw [hsdef, Nat.cast_min]
    exact le_min (by linarith) (by linarith)
  have hsepAB : ∀ a ∈ A, ∀ b ∈ B,
      X b < X a ∧ 7 * d / 8 ≤ |Y a - Y b| ∧ |Y a - Y b| ≤ 3 * (7 * d / 8) := by
    intro a ha b hb
    refine ⟨hAB a ha b hb, ?_⟩
    have key : ∀ u v : ℝ, |u| ≤ d / 8 → d ≤ v → v ≤ 2 * d →
        7 * d / 8 ≤ |u - v| ∧ |u - v| ≤ 3 * (7 * d / 8) := by
      intro u v hu hv1 hv2
      obtain ⟨hu1, hu2⟩ := abs_le.mp hu
      constructor
      · rw [abs_sub_comm]; exact le_abs.mpr (Or.inl (by linarith))
      · exact abs_le.mpr ⟨by linarith, by linarith⟩
    rcases hsub with ⟨hAT, hBS⟩ | ⟨hAS, hBT⟩
    · have ha' := (Finset.mem_filter.mp (hAT ha)).2
      have hb' := (Finset.mem_filter.mp (hBS hb)).2
      exact key _ _ ha' hb'.1 hb'.2
    · have ha' := (Finset.mem_filter.mp (hAS ha)).2
      have hb' := (Finset.mem_filter.mp (hBT hb)).2
      rw [abs_sub_comm]
      exact key _ _ hb' ha'.1 ha'.2
  apply hNs n s W ((le_max_left _ _).trans hn) hs
    (hWn.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn0))
  intro r
  obtain ⟨J, h1, h2⟩ :=
    separated_count hM hQ hc hW hAi hBi (by positivity : (0:ℝ) < 7 * d / 8) hsepAB r
  exact ⟨J, mul_self_le_of_mul_le hAc hBc h1, h2⟩

/-! ### The forward inequality (2.5) -/

/-- For each `h`, the island `W_h = {i : x_i > x_h, |y_i| ≤ 4|y_h|}` is small unless `h` has
many exceptional pairs. Summed over `h` this bounds the pairs violating (2.5). -/
theorem forward_count {k M : ℕ} (hM : 1 ≤ M) {Q : Finset Pt} (hQ : InF k M Q) {X Y : Pt → ℝ}
    (hc : Coords Q X Y) {V : ℕ}
    (hV : ∀ d : ℝ, 0 < d → (Q.filter (fun i => d ≤ |Y i| ∧ |Y i| ≤ 2 * d)).card ≤ V)
    (hZ : (Q.filter (fun i => Y i = 0)).card ≤ V) :
    ((Q ×ˢ Q).filter (fun z => X z.2 < X z.1 ∧ |Y z.1| ≤ 4 * |Y z.2|)).card ≤
      M * ((badPairs Q X).card + Q.card * (V * (k - 3) + 1)) := by
  rw [card_filter_prod_right, ← sum_badPairs_fiber]
  have hper : ∀ h ∈ Q, (Q.filter (fun i => X (i, h).2 < X (i, h).1 ∧
      |Y (i, h).1| ≤ 4 * |Y (i, h).2|)).card ≤
      M * ((Q.filter (fun i => (i, h) ∈ badPairs Q X)).card + (V * (k - 3) + 1)) := by
    intro h hh
    set Wh := Q.filter (fun i => X (i, h).2 < X (i, h).1 ∧ |Y (i, h).1| ≤ 4 * |Y (i, h).2|)
      with hWh
    set E := Q.filter (fun i => (i, h) ∈ badPairs Q X) with hE
    have hWi : IsIsland Q Wh :=
      hc.island_filter (isIsland_self Q) (convex_Ioi (X h))
        (convex_Icc (-(4 * |Y h|)) (4 * |Y h|)) _ (fun p _ => by simp [Set.mem_Icc, abs_le])
    have hhW : h ∉ Wh := fun hw => lt_irrefl _ (Finset.mem_filter.mp hw).2.1
    have h1 := island_bound_mul hQ hM hWi hh hhW
    set Vh := Q.filter (fun j => 11 * |Y h| ≤ 16 * |Y j| ∧ 16 * |Y j| ≤ 22 * |Y h|) with hVh
    have hVhc : Vh.card ≤ V := by
      by_cases hy : Y h = 0
      · refine le_trans (Finset.card_le_card ?_) hZ
        intro j hj
        obtain ⟨hjQ, -, h2⟩ := Finset.mem_filter.mp hj
        rw [hy, abs_zero] at h2
        exact Finset.mem_filter.mpr
          ⟨hjQ, abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))⟩
      · have hpos : 0 < 11 * |Y h| / 16 := by have := abs_pos.mpr hy; positivity
        refine le_trans (Finset.card_le_card ?_) (hV _ hpos)
        intro j hj
        obtain ⟨hjQ, h1, h2⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨hjQ, by linarith, by linarith⟩
    have hcov : Wh.filter (fun i => ¬ Sees Q h i ∧ (i, h) ∉ badPairs Q X) ⊆
        Vh.biUnion (fun j => lineSet Q j h) := by
      intro i hi
      obtain ⟨hiW, hns, hnb⟩ := Finset.mem_filter.mp hi
      obtain ⟨hiQ, hXhi, hYi⟩ := Finset.mem_filter.mp hiW
      simp only at hXhi hYi
      have hne : h ≠ i := fun e => by rw [e] at hXhi; exact lt_irrefl _ hXhi
      obtain ⟨j, hjQ, hsb⟩ := exists_blocker_of_not_sees hne hns
      have hsb' : Sbtw ℝ i j h := sbtw_comm.mp hsb
      have hXj := hc.btw hiQ hjQ hh hsb' hXhi
      have hncl : ¬ Close X i j := by
        intro hcl
        apply hnb
        simp only [badPairs, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hiQ, hh⟩, j, hjQ, hsb', hcl⟩
      have hXi := hc.pos i hiQ
      have hXj0 := hc.pos j hjQ
      have h16 : 16 * X j ≤ X i := by
        by_contra hh'
        push Not at hh'
        exact hncl ⟨hh', by linarith⟩
      have hil := hc.interp_le hiQ hjQ hh hsb'
      have htri : |Y i - Y h| ≤ 5 * |Y h| := by
        calc |Y i - Y h| ≤ |Y i| + |Y h| := abs_sub _ _
          _ ≤ 5 * |Y h| := by linarith
      have hYh0 := abs_nonneg (Y h)
      have hjh : 16 * |Y j - Y h| ≤ 5 * |Y h| := by
        have a1 : |Y j - Y h| * X i ≤ X j * (5 * |Y h|) :=
          hil.trans (mul_le_mul_of_nonneg_left htri hXj0.le)
        have a2 : 16 * (X j * (5 * |Y h|)) ≤ X i * (5 * |Y h|) := by nlinarith
        have a3 : (16 * |Y j - Y h|) * X i ≤ (5 * |Y h|) * X i := by nlinarith
        exact le_of_mul_le_mul_right a3 hXi
      have hb1 := abs_sub_abs_le_abs_sub (Y h) (Y j)
      have hb2 := abs_sub_abs_le_abs_sub (Y j) (Y h)
      rw [abs_sub_comm (Y h) (Y j)] at hb1
      simp only [Finset.mem_biUnion]
      exact ⟨j, Finset.mem_filter.mpr ⟨hjQ, by linarith, by linarith⟩,
        mem_lineSet_left hiQ hsb'⟩
    have hsplit : Wh.filter (fun i => ¬ Sees Q h i) ⊆
        Wh.filter (fun i => ¬ Sees Q h i ∧ (i, h) ∉ badPairs Q X) ∪ E := by
      intro i hi
      obtain ⟨hiW, hns⟩ := Finset.mem_filter.mp hi
      by_cases hb : (i, h) ∈ badPairs Q X
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiW).1, hb⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiW, hns, hb⟩)
    have h2 : (Wh.filter (fun i => ¬ Sees Q h i)).card ≤ E.card + V * (k - 3) := by
      calc _ ≤ _ := Finset.card_le_card hsplit
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ Vh.card * (k - 3) + E.card := by
          gcongr
          exact card_le_of_subset_biUnion hcov
            (fun j hj => lineSet_card hQ.1 (Finset.mem_filter.mp hj).1 hh)
        _ ≤ V * (k - 3) + E.card := by gcongr
        _ = E.card + V * (k - 3) := by ring
    calc Wh.card ≤ M * ((Wh.filter (fun q => ¬ Sees Q h q)).card + 1) := h1
      _ ≤ M * ((E.card + V * (k - 3)) + 1) := Nat.mul_le_mul_left _ (Nat.add_le_add_right h2 1)
      _ = M * (E.card + (V * (k - 3) + 1)) := by ring
  calc ∑ h ∈ Q, _ ≤ ∑ h ∈ Q, M * ((Q.filter (fun i => (i, h) ∈ badPairs Q X)).card +
          (V * (k - 3) + 1)) := Finset.sum_le_sum hper
    _ = M * (∑ h ∈ Q, (Q.filter (fun i => (i, h) ∈ badPairs Q X)).card +
          Q.card * (V * (k - 3) + 1)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]

/-- **Equation (2.5)** in quantitative form: all but `O((W + β n + 1) n)` pairs `j, h` with
`x_h < x_j` satisfy `|y_j| > 4 |y_h|`. -/
theorem forward_bound {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) {β : ℝ} (hβ : 0 < β) :
    ∃ δ > 0, ∃ N₀ : ℝ, ∀ (Q : Finset Pt) (X Y : Pt → ℝ) (q : Pt) (W e : ℕ),
      InF k M Q → Coords Q X Y →
      (∀ d : ℝ, 0 < d → (Q.filter (fun p => d ≤ X p ∧ X p ≤ 16 * d)).card ≤ W) →
      q ∈ Q → Y q = 0 → (∀ i ∈ Q, X q ≤ X i) →
      (Q.filter (fun i => (i, q) ∈ badPairs Q X)).card ≤ e →
      (Q.filter (fun i => Y i = 0)).card ≤ k →
      N₀ ≤ Q.card → (W : ℝ) ≤ δ * Q.card → (e : ℝ) ≤ δ * Q.card →
      (((Q ×ˢ Q).filter (fun z => X z.2 < X z.1 ∧ |Y z.1| ≤ 4 * |Y z.2|)).card : ℝ) ≤
        M * (Q.card * (2 * W) * (k - 3 : ℕ) +
          Q.card * ((2 * β * Q.card + k) * (k - 3 : ℕ) + 1)) := by
  obtain ⟨δ, hδ, N₀, H⟩ := magnitude_bound hk hM hβ
  refine ⟨δ, hδ, N₀, ?_⟩
  intro Q X Y q W e hQ hc hW hq hYq hXq he hZ hn hWn hen
  have hplus := H Q X Y q W e hQ hc hW hq hYq hXq he hn hWn hen
  have hminus := H Q X (fun p => -Y p) q W e hQ hc.neg hW hq (by simp [hYq]) hXq he hn hWn hen
  beta_reduce at hminus
  set n := Q.card with hndef
  set V := ⌊2 * β * n⌋₊ + k with hV
  have hVb : ∀ d : ℝ, 0 < d → (Q.filter (fun i => d ≤ |Y i| ∧ |Y i| ≤ 2 * d)).card ≤ V := by
    intro d hd
    have h1 := hplus d hd
    have h2 := hminus d hd
    have hsub : Q.filter (fun i => d ≤ |Y i| ∧ |Y i| ≤ 2 * d) ⊆
        Q.filter (fun i => d ≤ Y i ∧ Y i ≤ 2 * d) ∪
          Q.filter (fun i => d ≤ -Y i ∧ -Y i ≤ 2 * d) := by
      intro i hi
      obtain ⟨hiQ, h1, h2⟩ := Finset.mem_filter.mp hi
      rcases le_total 0 (Y i) with hy | hy
      · rw [abs_of_nonneg hy] at h1 h2
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiQ, h1, h2⟩)
      · rw [abs_of_nonpos hy] at h1 h2
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiQ, h1, h2⟩)
    have hc' : ((Q.filter (fun i => d ≤ |Y i| ∧ |Y i| ≤ 2 * d)).card : ℝ) ≤ 2 * β * n := by
      have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h4 : ((Q.filter (fun i => d ≤ |Y i| ∧ |Y i| ≤ 2 * d)).card : ℝ) ≤
          (Q.filter (fun i => d ≤ Y i ∧ Y i ≤ 2 * d)).card +
            (Q.filter (fun i => d ≤ -Y i ∧ -Y i ≤ 2 * d)).card := by exact_mod_cast h3
      linarith
    have := Nat.le_floor hc'
    omega
  have hZV : (Q.filter (fun i => Y i = 0)).card ≤ V := by omega
  have hF := forward_count hM hQ hc hVb hZV
  have hbp := badPairs_card hQ.1 hc.pos hW
  have hF' : (((Q ×ˢ Q).filter (fun z => X z.2 < X z.1 ∧ |Y z.1| ≤ 4 * |Y z.2|)).card : ℝ) ≤
      M * (n * (2 * W) * (k - 3 : ℕ) + n * (V * (k - 3 : ℕ) + 1)) := by
    exact_mod_cast hF.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hbp _))
  have hVr : (V : ℝ) ≤ 2 * β * n + k := by
    rw [hV]
    push_cast
    have := Nat.floor_le (by positivity : (0:ℝ) ≤ 2 * β * n)
    linarith
  calc _ ≤ _ := hF'
    _ ≤ _ := by gcongr

end DyadicDistances

end BLBC
