/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.ThreeStrips.Narrowing
public import BLBC.ThreeStrips.Atoms

@[expose] public section

/-!
# Proposition 8 (three strips)

Paper reference: §4, Proposition 8 (`prop:three-strips`).

The extremal quotient `Λ = Lam k M` is the least `λ ≥ 0` with a uniform bound
`e³ ≤ (λ + ε)³ (a₀ a₁ a₂)²` (`UpperBound`). If `Λ > 0`, a near-extremal sequence exists; along a
subsequence the height distributions converge, the limits are purely atomic
(`heights_purelyAtomic`), and at one late configuration the finite contradiction
(`finite_contradiction`) applies. Hence `Λ = 0` (`Lam_eq_zero`), which is the proposition for
configurations whose strip coordinate is the first coordinate (`three_strips_conf`); an affine
change of coordinates gives `three_strips`.

For fixed `k, M` and positive `c, ε`, there exist `η > 0` and `N` that work uniformly for
every `P ∈ 𝓕_{k,M}` of size at least `N`, every affine strip coordinate, and every triple of
subsets satisfying the density and separation hypotheses. Applying this estimate along a
sequence in the same family gives the paper's bound `o(n²)`; `scripts/Guards.lean` proves it
(`three_strips_sequential`).
-/

open Set Filter Topology MeasureTheory

namespace BLBC

open scoped Classical

namespace ThreeStrips

/-! ### The extremal quotient -/

/-- The uniform upper bound with constant `λ`. -/
def UpperBound (k M : ℕ) (lam : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ (P : Finset Pt) (A : Fin 3 → Finset Pt) (X r : Fin 3 → ℝ),
      Conf k M c η P A X r → N ≤ P.card →
      (tri A : ℝ) ^ 3 ≤ (lam + ε) ^ 3 * (((A 0).card : ℝ) * (A 1).card * (A 2).card) ^ 2

theorem upperBound_k (k M : ℕ) : UpperBound k M k := by
  intro c _ ε hε
  refine ⟨1, one_pos, 0, fun P A X r hconf _ => ?_⟩
  refine (tri_cube_le hconf.inF.1 hconf.sub).trans ?_
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  gcongr
  linarith

/-- The extremal quotient `Λ`. -/
noncomputable def Lam (k M : ℕ) : ℝ := sInf {lam : ℝ | 0 ≤ lam ∧ UpperBound k M lam}

theorem Lam_nonneg (k M : ℕ) : 0 ≤ Lam k M :=
  le_csInf ⟨k, Nat.cast_nonneg _, upperBound_k k M⟩
    (fun x (hx : x ∈ {lam : ℝ | 0 ≤ lam ∧ UpperBound k M lam}) => hx.1)

theorem Lam_bdd (k M : ℕ) : BddBelow {lam : ℝ | 0 ≤ lam ∧ UpperBound k M lam} :=
  ⟨0, fun x (hx : x ∈ {lam : ℝ | 0 ≤ lam ∧ UpperBound k M lam}) => hx.1⟩

theorem Lam_le (k M : ℕ) : Lam k M ≤ k :=
  csInf_le (Lam_bdd k M) ⟨Nat.cast_nonneg _, upperBound_k k M⟩

theorem upperBound_Lam (k M : ℕ) : UpperBound k M (Lam k M) := by
  intro c hc ε hε
  obtain ⟨lam, ⟨hl0, hlU⟩, hlt⟩ := exists_lt_of_csInf_lt
    (s := {lam : ℝ | 0 ≤ lam ∧ UpperBound k M lam}) ⟨k, Nat.cast_nonneg _, upperBound_k k M⟩
    (show Lam k M < Lam k M + ε / 2 by linarith)
  obtain ⟨η, hη, N, hN⟩ := hlU c hc (ε / 2) (by linarith)
  refine ⟨η, hη, N, fun P A X r hconf hcard => (hN P A X r hconf hcard).trans ?_⟩
  have h1 : lam + ε / 2 ≤ Lam k M + ε := by linarith
  have h2 : 0 ≤ lam + ε / 2 := by linarith
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h2 h1 3) (sq_nonneg _)

theorem not_upperBound_of_lt {k M : ℕ} {lam : ℝ} (h0 : 0 ≤ lam) (hlt : lam < Lam k M) :
    ¬ UpperBound k M lam :=
  fun hU => absurd (csInf_le (Lam_bdd k M) ⟨h0, hU⟩) (not_le.mpr hlt)

/-! ### Choosing the affine coordinates for Lemma A -/

theorem exists_affine_T (a0 a1 b0 b1 b2 : ℝ) (ha : a1 ≠ 0) (hb : b2 ≠ 0) :
    ∃ T : Pt ≃ᵃ[ℝ] Pt, ∀ p, (T p).1 = a0 + a1 * p.1 ∧ (T p).2 = b0 + (b1 * p.1 + b2 * p.2) := by
  have hdet : a1 * b2 - 0 * b1 ≠ 0 := by simp [ha, hb]
  refine ⟨(mat2Equiv a1 0 b1 b2 hdet).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ Pt (a0, b0)), fun p => ?_⟩
  rw [AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv, mat2Equiv_apply,
    AffineEquiv.constVAdd_apply, vadd_eq_add]
  exact ⟨by simp only [Prod.fst_add]; ring, by simp only [Prod.snd_add]⟩

theorem exists_big_weight (X : Fin 3 → ℝ) (i : Fin 3) :
    ∃ j, j ≠ i ∧ |wt X i| ≤ 2 * |wt X j| := by
  have hsum : wt X 0 + wt X 1 + wt X 2 = 0 := by simp only [wt_zero, wt_one, wt_two]; ring
  fin_cases i
  · rcases le_total |wt X 1| |wt X 2| with h | h
    · refine ⟨2, by decide, ?_⟩
      have : |wt X 0| ≤ |wt X 1| + |wt X 2| := by
        rw [show wt X 0 = -(wt X 1 + wt X 2) by linarith, abs_neg]; exact abs_add_le _ _
      simp only [Fin.zero_eta, Fin.isValue]; linarith
    · refine ⟨1, by decide, ?_⟩
      have : |wt X 0| ≤ |wt X 1| + |wt X 2| := by
        rw [show wt X 0 = -(wt X 1 + wt X 2) by linarith, abs_neg]; exact abs_add_le _ _
      simp only [Fin.zero_eta, Fin.isValue]; linarith
  · rcases le_total |wt X 0| |wt X 2| with h | h
    · refine ⟨2, by decide, ?_⟩
      have : |wt X 1| ≤ |wt X 0| + |wt X 2| := by
        rw [show wt X 1 = -(wt X 0 + wt X 2) by linarith, abs_neg]; exact abs_add_le _ _
      simp only [Fin.mk_one, Fin.isValue]; linarith
    · refine ⟨0, by decide, ?_⟩
      have : |wt X 1| ≤ |wt X 0| + |wt X 2| := by
        rw [show wt X 1 = -(wt X 0 + wt X 2) by linarith, abs_neg]; exact abs_add_le _ _
      simp only [Fin.mk_one, Fin.isValue]; linarith
  · rcases le_total |wt X 0| |wt X 1| with h | h
    · refine ⟨1, by decide, ?_⟩
      have : |wt X 2| ≤ |wt X 0| + |wt X 1| := by
        rw [show wt X 2 = -(wt X 0 + wt X 1) by linarith, abs_neg]; exact abs_add_le _ _
      simp only [Fin.reduceFinMk, Fin.isValue]; linarith
    · refine ⟨0, by decide, ?_⟩
      have : |wt X 2| ≤ |wt X 0| + |wt X 1| := by
        rw [show wt X 2 = -(wt X 0 + wt X 1) by linarith, abs_neg]; exact abs_add_le _ _
      simp only [Fin.reduceFinMk, Fin.isValue]; linarith

theorem strip_coord_bound {X r : Fin 3 → ℝ} {η : ℝ} (hne : ∀ i j, i ≠ j → X i ≠ X j)
    (hratio : ∀ i j, i ≠ j → r i ≤ η * |X i - X j|) {i j : Fin 3} (hij : j ≠ i) {x : ℝ}
    (hx : |x - X i| ≤ r i) : |(x - X i) / (X j - X i)| ≤ η := by
  have hd : X j - X i ≠ 0 := sub_ne_zero.mpr (hne j i hij)
  rw [abs_div, div_le_iff₀ (abs_pos.mpr hd), abs_sub_comm (X j)]
  exact hx.trans (hratio i j (Ne.symm hij))

/-- Lemma A for one index of a sequence of configurations. -/
theorem atoms_of_configs {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) {c δ : ℝ} (hc : 0 < c)
    (hδ : δ ≤ 1 / 2) (P : ℕ → Finset Pt) (A : ℕ → Fin 3 → Finset Pt) (X r : ℕ → Fin 3 → ℝ)
    (η : ℕ → ℝ) (hconf : ∀ n, Conf k M c (η n) (P n) (A n) (X n) (r n))
    (hη : Tendsto η atTop (𝓝 0)) (hη2 : ∀ n, η n ≤ 1 / 2)
    (hcard : Tendsto (fun n => (P n).card) atTop atTop)
    (H l0 l1 : ℕ → ℝ) (hH : ∀ n, 0 < H n) (hwit : ∀ n, Wit (A n) (X n) δ (H n) (l0 n) (l1 n))
    (hA : ∀ n i, (A n i).Nonempty) (i : Fin 3) {α : ProbabilityMeasure EReal}
    (hlim : Tendsto (fun n => empiricalPM (fun p => ((Yh (X n) (l0 n) (l1 n) (H n) i p : ℝ) :
      EReal)) (A n i) (hA n i)) atTop (𝓝 α)) :
    nonatomicPart (α : Measure EReal) (range ((↑) : ℝ → EReal)) = 0 := by
  choose j hj using fun n => exists_big_weight (X n) i
  have hXd : ∀ n, X n (j n) - X n i ≠ 0 := fun n => sub_ne_zero.mpr ((hconf n).ne _ _ (hj n).1)
  have hwi : ∀ n, wt (X n) i ≠ 0 := fun n => wt_ne_zero (hconf n).ne i
  have hwj : ∀ n, wt (X n) (j n) ≠ 0 := fun n => wt_ne_zero (hconf n).ne (j n)
  choose T hT using fun n => exists_affine_T (-(X n i) / (X n (j n) - X n i))
    (1 / (X n (j n) - X n i)) (-(wt (X n) i * l0 n) / H n) (-(wt (X n) i * l1 n) / H n)
    (wt (X n) i / H n) (one_div_ne_zero (hXd n)) (div_ne_zero (hwi n) (hH n).ne')
  have hT1 : ∀ n p, (T n p).1 = (p.1 - X n i) / (X n (j n) - X n i) := fun n p => by
    rw [(hT n p).1]; field_simp; ring
  have hT2 : ∀ n p, (T n p).2 = Yh (X n) (l0 n) (l1 n) (H n) i p := fun n p => by
    rw [(hT n p).2, Yh]; field_simp; ring
  set G : ℕ → Finset Pt := fun n => (A n (j n)).filter
    (fun p => |wt (X n) (j n) * (p.2 - (l0 n + l1 n * p.1))| ≤ H n) with hGdef
  have hδ' : 1 / 2 ≤ 1 - δ := by linarith
  refine heights_purelyAtomic hk hM P (fun n => (hconf n).inF) hcard T (fun n => A n i) G
    (fun n => (hconf n).sub i) (fun n => (Finset.filter_subset _ _).trans ((hconf n).sub (j n)))
    (c := c / 2) (by linarith) (fun n => ?_) (fun n => ?_) (fun n => hA n i) η hη
    (fun n => (hη2 n).trans (by norm_num)) (fun n p hp => ?_) (fun n p hp => ?_)
    (hlim.congr (fun n => ?_))
  · have := (hconf n).dens i
    have h0 : (0 : ℝ) ≤ (P n).card := Nat.cast_nonneg _
    linarith
  · have h1 := (hconf n).dens (j n)
    have h2 := hwit n (j n)
    have h0 : (0 : ℝ) ≤ (P n).card := Nat.cast_nonneg _
    have h3 : (1 / 2) * ((A n (j n)).card : ℝ) ≤ (1 - δ) * (A n (j n)).card :=
      mul_le_mul_of_nonneg_right hδ' (Nat.cast_nonneg _)
    simp only [hGdef]
    nlinarith
  · rw [hT1]
    exact strip_coord_bound (hconf n).ne (hconf n).ratio (hj n).1 ((hconf n).strip i p hp)
  · obtain ⟨hpA, hpH⟩ := Finset.mem_filter.mp hp
    constructor
    · rw [hT1]
      have e : (p.1 - X n i) / (X n (j n) - X n i) - 1 =
          -((p.1 - X n (j n)) / (X n i - X n (j n))) := by
        have : X n i - X n (j n) ≠ 0 := sub_ne_zero.mpr ((hconf n).ne _ _ (hj n).1.symm)
        have h2 := hXd n
        field_simp
        ring
      rw [e, abs_neg]
      exact (strip_coord_bound (hconf n).ne (hconf n).ratio (hj n).1.symm
        ((hconf n).strip (j n) p hpA)).trans (hη2 n)
    · rw [hT2, Yh, abs_div, abs_of_pos (hH n), div_le_iff₀ (hH n), abs_mul]
      have h2 := (hj n).2
      rw [abs_mul] at hpH
      have : |wt (X n) i| * |p.2 - (l0 n + l1 n * p.1)| ≤
          2 * |wt (X n) (j n)| * |p.2 - (l0 n + l1 n * p.1)| :=
        mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      linarith
  · show empiricalPM _ _ _ = empiricalPM _ _ _
    congr 1
    funext p
    rw [hT2]

/-! ### A positive scale below finitely many positive numbers -/

theorem exists_pos_le_all (F : Finset ℝ) (hF : ∀ x ∈ F, 0 < x) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ x ∈ F, m ≤ x := by
  obtain ⟨x0, hx0, hmin⟩ := (insert 1 F).exists_min_image id (Finset.insert_nonempty 1 F)
  refine ⟨x0, ?_, hmin 1 (Finset.mem_insert_self _ _),
    fun x hx => hmin x (Finset.mem_insert_of_mem hx)⟩
  rcases Finset.mem_insert.mp hx0 with h | h
  · rw [h]; norm_num
  · exact hF x0 h

theorem exists_tau (S : Fin 3 → Finset ℝ) : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / 4 ∧
    (∀ i, ∀ a ∈ S i, ∀ b ∈ S i, a ≠ b → 2 * τ ≤ |a - b|) ∧
    (∀ a ∈ S 0, ∀ b ∈ S 1, ∀ d ∈ S 2, a + b + d ≠ 0 → 4 * τ ≤ |a + b + d|) := by
  set F1 : Finset ℝ := Finset.univ.biUnion (fun i : Fin 3 =>
    ((S i ×ˢ S i).filter (fun z => z.1 ≠ z.2)).image (fun z => |z.1 - z.2|)) with hF1
  set F2 : Finset ℝ := ((S 0 ×ˢ S 1 ×ˢ S 2).filter (fun z => z.1 + z.2.1 + z.2.2 ≠ 0)).image
    (fun z => |z.1 + z.2.1 + z.2.2|) with hF2
  obtain ⟨m, hm0, hm1, hm⟩ := exists_pos_le_all (F1 ∪ F2) (by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨i, -, hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hz).2)
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      exact abs_pos.mpr (Finset.mem_filter.mp hz).2)
  refine ⟨m / 4, by positivity, by linarith, fun i a ha b hb hab => ?_,
    fun a ha b hb d hd hs => ?_⟩
  · have : |a - b| ∈ F1 ∪ F2 := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,
      Finset.mem_univ _, Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩⟩)
    have := hm _ this
    linarith
  · have : |a + b + d| ∈ F1 ∪ F2 := Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(a, b, d), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,
        Finset.mem_product.mpr ⟨hb, hd⟩⟩, hs⟩, rfl⟩)
    have := hm _ this
    linarith

/-! ### The remainder is eventually small -/

theorem remainder_eventually {A : ℕ → Finset Pt} (hA : ∀ n, (A n).Nonempty) (Y : ℕ → Pt → ℝ)
    {α : ProbabilityMeasure EReal}
    (hlim : Tendsto (fun n => empiricalPM (fun p => ((Y n p : ℝ) : EReal)) (A n) (hA n)) atTop
      (𝓝 α))
    (S : Finset ℝ) {θ τ R : ℝ} (hτ : 0 < τ)
    (hS : ((α : Measure EReal) (range ((↑) : ℝ → EReal) \ (↑) '' (S : Set ℝ))).toReal < θ) :
    ∀ᶠ n in atTop, (((A n).filter (fun p => |Y n p| ≤ R ∧ ∀ a ∈ S, τ ≤ |Y n p - a|)).card : ℝ) <
      θ * (A n).card := by
  set E : Set ℝ := {y | |y| ≤ R ∧ ∀ a ∈ S, τ ≤ |y - a|} with hE
  have hEc : IsClosed E := by
    have h1 : IsClosed {y : ℝ | |y| ≤ R} := isClosed_le continuous_abs continuous_const
    have h2 : IsClosed {y : ℝ | ∀ a ∈ S, τ ≤ |y - a|} := by
      have : {y : ℝ | ∀ a ∈ S, τ ≤ |y - a|} = ⋂ a ∈ S, {y : ℝ | τ ≤ |y - a|} := by
        ext y; simp
      rw [this]
      exact isClosed_biInter (fun a _ => isClosed_le continuous_const
        (continuous_abs.comp (continuous_id.sub continuous_const)))
    exact h1.inter h2
  have hEcpt : IsCompact E := Metric.isCompact_of_isClosed_isBounded hEc
    ((Metric.isBounded_Icc (-R) R).subset (fun y hy => abs_le.mp hy.1))
  have hF : IsClosed (((↑) : ℝ → EReal) '' E) :=
    (hEcpt.image continuous_coe_real_ereal).isClosed
  have hsub : ((↑) : ℝ → EReal) '' E ⊆ range ((↑) : ℝ → EReal) \ (↑) '' (S : Set ℝ) := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨⟨y, rfl⟩, ?_⟩
    rintro ⟨a, ha, hay⟩
    have hay' : a = y := EReal.coe_injective hay
    have := hy.2 a ha
    rw [hay', sub_self, abs_zero] at this
    linarith
  have hle : ((α : Measure EReal) ((↑) '' E)).toReal < θ :=
    lt_of_le_of_lt (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)) hS
  filter_upwards [eventually_countIn_lt_of_isClosed hlim hF hle] with n hn
  have e : countIn (fun p => ((Y n p : ℝ) : EReal)) (A n) ((↑) '' E) =
      ((A n).filter (fun p => |Y n p| ≤ R ∧ ∀ a ∈ S, τ ≤ |Y n p - a|)).card := by
    unfold countIn
    congr 1
    exact Finset.filter_congr (fun p _ => EReal.coe_injective.mem_set_image)
  rw [e] at hn
  exact hn

/-! ### The contradiction along a convergent sequence -/

set_option maxHeartbeats 800000 in
theorem limit_contradiction {k M : ℕ} {Λ C δ ξ σ0 κ θ : ℝ} (hΛ : 0 < Λ) (hΛk : Λ ≤ k)
    (hUB : UpperBound k M Λ)
    (hC : C = (2 * k / Λ) ^ 3) (hδ : δ = 1 / (9 * C)) (hξ : ξ = δ ^ 2 / 10000)
    (hσ0 : σ0 = 1 - ξ / 16) (hκ : κ = ξ / 16) (hθ : θ = ξ / (24 * C))
    {c : ℝ} (hc : 0 < c)
    (P : ℕ → Finset Pt) (A : ℕ → Fin 3 → Finset Pt) (X r : ℕ → Fin 3 → ℝ) (η : ℕ → ℝ)
    (hconf : ∀ n, Conf k M c (η n) (P n) (A n) (X n) (r n))
    (hη : Tendsto η atTop (𝓝 0)) (hη0 : ∀ n, 0 ≤ η n)
    (hcard : Tendsto (fun n => (P n).card) atTop atTop)
    (hext : ∀ n, (σ0 * Λ) ^ 3 * (((A n 0).card : ℝ) * (A n 1).card * (A n 2).card) ^ 2 ≤
      (tri (A n) : ℝ) ^ 3)
    (H l0 l1 : ℕ → ℝ) (hH : ∀ n, 0 < H n) (hwit : ∀ n, Wit (A n) (X n) δ (H n) (l0 n) (l1 n))
    (hmin : ∀ n l0' l1', ¬ Wit (A n) (X n) δ (H n / 2) l0' l1')
    (hA : ∀ n i, (A n i).Nonempty) (α : Fin 3 → ProbabilityMeasure EReal)
    (hlim : ∀ i, Tendsto (fun n => empiricalPM (fun p => ((Yh (X n) (l0 n) (l1 n) (H n) i p : ℝ) :
      EReal)) (A n i) (hA n i)) atTop (𝓝 (α i)))
    (hatom : ∀ i, nonatomicPart (α i : Measure EReal) (range ((↑) : ℝ → EReal)) = 0) :
    False := by
  obtain ⟨hk0, hC8, hδ0, hδ1, hξ0, hξ1, hσ1, hσ2, hκ0, hθ0, -, -, -, -⟩ :=
    constants_facts hΛ hΛk hC hδ hξ hσ0 hκ hθ
  have hCpos : 0 < C := by linarith
  have hθpos : 0 < θ := by rw [hθ]; positivity
  have hκpos : 0 < κ := by rw [hκ]; positivity
  choose S hS using fun i => exists_finite_atoms (α i : Measure EReal) (hatom i) hθpos
  obtain ⟨τ, hτ, hτ4, hgap, hsep⟩ := exists_tau S
  obtain ⟨Smax, hSmaxdef⟩ : ∃ Smax : ℝ, Smax = ∑ i, ∑ a ∈ S i, |a| := ⟨_, rfl⟩
  have hSmax : ∀ i, ∀ a ∈ S i, |a| ≤ Smax := fun i a ha => by
    rw [hSmaxdef]
    exact (Finset.single_le_sum (fun a _ => abs_nonneg a) ha).trans
      (Finset.single_le_sum (f := fun i => ∑ a ∈ S i, |a|)
        (fun i _ => Finset.sum_nonneg (fun a _ => abs_nonneg a)) (Finset.mem_univ i))
  have hSmax0 : 0 ≤ Smax := by
    rw [hSmaxdef]; exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun a _ => abs_nonneg a))
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 6 * (Smax + τ) + 1 := ⟨_, rfl⟩
  obtain ⟨ϖ, hϖdef⟩ : ∃ ϖ : ℝ, ϖ = θ / (∑ i, ((S i).card : ℝ) + 1) := ⟨_, rfl⟩
  have hden : 0 < ∑ i, ((S i).card : ℝ) + 1 := by
    have : 0 ≤ ∑ i, ((S i).card : ℝ) := Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)
    linarith
  have hϖ0 : 0 < ϖ := by rw [hϖdef]; exact div_pos hθpos hden
  have hϖS : ∀ i, ϖ * (S i).card ≤ θ := by
    intro i
    have hsum : ((S i).card : ℝ) ≤ ∑ i, ((S i).card : ℝ) + 1 := by
      have := Finset.single_le_sum (f := fun i => ((S i).card : ℝ))
        (fun i _ => Nat.cast_nonneg _) (Finset.mem_univ i)
      linarith
    rw [hϖdef, div_mul_eq_mul_div, div_le_iff₀ hden]
    exact mul_le_mul_of_nonneg_left hsum hθ0
  obtain ⟨η0, hη0pos, N0, hN0⟩ := hUB (c * ϖ) (mul_pos hc hϖ0) (κ * Λ) (mul_pos hκpos hΛ)
  -- eventual events
  have hE : ∀ᶠ n in atTop, ∀ i, (((A n i).filter (fun p => |Yh (X n) (l0 n) (l1 n) (H n) i p| ≤ R ∧
      ∀ a ∈ S i, τ ≤ |Yh (X n) (l0 n) (l1 n) (H n) i p - a|)).card : ℝ) < θ * (A n i).card :=
    eventually_all.mpr (fun i => remainder_eventually (fun n => hA n i)
      (fun n => Yh (X n) (l0 n) (l1 n) (H n) i) (hlim i) (S i) hτ (hS i))
  have hST : 0 < Smax + τ := by linarith
  have e1 := hη.eventually_lt_const hη0pos
  have e2 := hη.eventually_lt_const (show (0 : ℝ) < 1 / 8 by norm_num)
  have e3 := hη.eventually_lt_const (show (0 : ℝ) < τ / (6 * (Smax + τ)) by positivity)
  have e4 := hη.eventually_lt_const (show (0 : ℝ) < 1 / (8 * (Smax + 1)) by positivity)
  have e5 := hcard.eventually_ge_atTop N0
  obtain ⟨n, hEn, h1, h2, h3, h4, h5⟩ := (hE.and (e1.and (e2.and (e3.and (e4.and e5))))).exists
  have hητ : 6 * η n * (Smax + τ) ≤ τ := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 6 * (Smax + τ))).mp h3
    linarith
  have hηS : 2 * η n * Smax ≤ 1 / 4 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * (Smax + 1))).mp h4
    nlinarith [hη0 n]
  refine finite_contradiction (hconf n) (fun i => (hA n i).card_pos) hΛ hΛk hC hδ hξ hσ0 hκ hθ
    (hext n) (hH n)
    (hwit n) (hmin n) S hτ hτ4 hSmax hSmax0 hgap hsep (by rw [hRdef]; linarith)
    (by rw [hRdef]; linarith) (hη0 n) h2.le hητ hηS (fun i => (hEn i).le) hϖ0.le hϖS
    (fun B hB hBd => ?_)
  have hconfB : Conf k M (c * ϖ) η0 (P n) B (X n) (r n) :=
    { inF := (hconf n).inF
      sub := fun i => (hB i).trans ((hconf n).sub i)
      dens := fun i => by
        have h6 := (hconf n).dens i
        have h7 := hBd i
        have : c * ϖ * (P n).card = ϖ * (c * (P n).card) := by ring
        rw [this]
        exact (mul_le_mul_of_nonneg_left h6 hϖ0.le).trans h7
      strip := fun i p hp => (hconf n).strip i p (hB i hp)
      ne := (hconf n).ne
      ratio := fun i j hij => ((hconf n).ratio i j hij).trans
        (mul_le_mul_of_nonneg_right h1.le (abs_nonneg _)) }
  have := hN0 (P n) B (X n) (r n) hconfB h5
  calc (tri B : ℝ) ^ 3 ≤ (Λ + κ * Λ) ^ 3 * (((B 0).card : ℝ) * (B 1).card * (B 2).card) ^ 2 :=
        this
    _ = (Λ * (1 + κ)) ^ 3 * (((B 0).card : ℝ) * (B 1).card * (B 2).card) ^ 2 := by ring

/-! ### `Λ = 0` -/

theorem tendsto_inv_add_two : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)

set_option maxHeartbeats 800000 in
theorem Lam_eq_zero {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) : Lam k M = 0 := by
  by_contra hne
  have hΛ : 0 < Lam k M := lt_of_le_of_ne (Lam_nonneg k M) (Ne.symm hne)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (2 * k / Lam k M) ^ 3 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (9 * C) := ⟨_, rfl⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, ξ = δ ^ 2 / 10000 := ⟨_, rfl⟩
  obtain ⟨σ0, hσ0⟩ : ∃ σ0 : ℝ, σ0 = 1 - ξ / 16 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = ξ / 16 := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = ξ / (24 * C) := ⟨_, rfl⟩
  obtain ⟨hk0, hC8, hδ0, hδ1, hξ0, hξ1, hσ1, hσ2, hκ0, hθ0, -, -, -, -⟩ :=
    constants_facts hΛ (Lam_le k M) hC hδ hξ hσ0 hκ hθ
  have hσlt : σ0 * Lam k M < Lam k M := by
    have : σ0 < 1 := by rw [hσ0]; linarith
    nlinarith
  have hnot := not_upperBound_of_lt (by positivity) hσlt
  unfold UpperBound at hnot
  push Not at hnot
  obtain ⟨c, hc, ε', hε', hseq⟩ := hnot
  have hδc : 0 < (1 - δ) * c := mul_pos (by linarith) hc
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, N₁ = ⌈(k : ℝ) / ((1 - δ) * c)⌉₊ := ⟨_, rfl⟩
  choose P A X r hconf hcardm hext' using fun m : ℕ =>
    hseq (1 / ((m : ℝ) + 2)) (by positivity) (m + N₁)
  have hkA : ∀ m, (k : ℝ) ≤ (1 - δ) * (A m 0).card := by
    intro m
    have h1 : (k : ℝ) / ((1 - δ) * c) ≤ N₁ := by rw [hN₁]; exact Nat.le_ceil _
    have h2 : (N₁ : ℝ) ≤ (P m).card := by exact_mod_cast (Nat.le_add_left N₁ m).trans (hcardm m)
    have h3 := (hconf m).dens 0
    rw [div_le_iff₀ hδc] at h1
    have h4 : (1 - δ) * (c * (P m).card) ≤ (1 - δ) * (A m 0).card :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    nlinarith
  have hApos : ∀ m i, (A m i).Nonempty := by
    intro m i
    have h1 : (k : ℝ) / ((1 - δ) * c) ≤ N₁ := by rw [hN₁]; exact Nat.le_ceil _
    have h2 : (N₁ : ℝ) ≤ (P m).card := by exact_mod_cast (Nat.le_add_left N₁ m).trans (hcardm m)
    have h3 := (hconf m).dens i
    have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
    rw [div_le_iff₀ hδc] at h1
    have : (0 : ℝ) < (A m i).card := by nlinarith
    exact Finset.card_pos.mp (by exact_mod_cast this)
  have hext : ∀ m, (σ0 * Lam k M) ^ 3 *
      (((A m 0).card : ℝ) * (A m 1).card * (A m 2).card) ^ 2 ≤ (tri (A m) : ℝ) ^ 3 := by
    intro m
    refine le_trans ?_ (hext' m).le
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 3)
      (sq_nonneg _)
  choose H l0 l1 hH hwit hmin using fun m =>
    exists_good_H (by omega : 2 ≤ k) (hconf m).inF.1 (hconf m).sub
      (wt_ne_zero (hconf m).ne 0) hδ0.le (hkA m)
  obtain ⟨α, φ, hφ, hφlim⟩ := CompactSpace.tendsto_subseq (fun m (i : Fin 3) =>
    empiricalPM (fun p => ((Yh (X m) (l0 m) (l1 m) (H m) i p : ℝ) : EReal)) (A m i) (hApos m i))
  have hlim := tendsto_pi_nhds.mp hφlim
  have hη : Tendsto (fun n => 1 / ((φ n : ℕ) + 2 : ℝ)) atTop (𝓝 0) :=
    tendsto_inv_add_two.comp hφ.tendsto_atTop
  have hcard : Tendsto (fun n => (P (φ n)).card) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_id
    exact (hφ.id_le n).trans ((Nat.le_add_right _ _).trans (hcardm (φ n)))
  have hη2 : ∀ n, 1 / ((φ n : ℕ) + 2 : ℝ) ≤ 1 / 2 := fun n => by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ (φ n : ℕ) := Nat.cast_nonneg _
    linarith
  have hatom : ∀ i, nonatomicPart (α i : Measure EReal) (range ((↑) : ℝ → EReal)) = 0 :=
    fun i => atoms_of_configs hk hM hc (by linarith) (fun n => P (φ n)) (fun n => A (φ n))
      (fun n => X (φ n)) (fun n => r (φ n)) (fun n => 1 / ((φ n : ℕ) + 2 : ℝ))
      (fun n => hconf (φ n)) hη hη2 hcard (fun n => H (φ n)) (fun n => l0 (φ n))
      (fun n => l1 (φ n)) (fun n => hH (φ n)) (fun n => hwit (φ n))
      (fun n i => hApos (φ n) i) i (hlim i)
  exact limit_contradiction hΛ (Lam_le k M) (upperBound_Lam k M) hC hδ hξ hσ0 hκ hθ hc
    (fun n => P (φ n)) (fun n => A (φ n)) (fun n => X (φ n)) (fun n => r (φ n))
    (fun n => 1 / ((φ n : ℕ) + 2 : ℝ)) (fun n => hconf (φ n)) hη (fun n => by positivity)
    hcard (fun n => hext (φ n)) (fun n => H (φ n)) (fun n => l0 (φ n)) (fun n => l1 (φ n))
    (fun n => hH (φ n)) (fun n => hwit (φ n)) (fun n => hmin (φ n)) (fun n i => hApos (φ n) i)
    α hlim hatom

/-! ### Proposition 8 with strip coordinate `p.1` -/

theorem three_strips_conf {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) :
    ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
      ∀ (P : Finset Pt) (A : Fin 3 → Finset Pt) (X r : Fin 3 → ℝ),
        Conf k M c η P A X r → N ≤ P.card → (tri A : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
  intro c hc ε hε
  have hU := upperBound_Lam k M
  rw [Lam_eq_zero hk hM] at hU
  obtain ⟨η, hη, N, hN⟩ := hU c hc ε hε
  refine ⟨η, hη, N, fun P A X r hconf hcard => ?_⟩
  have h := hN P A X r hconf hcard
  rw [zero_add] at h
  have ha : ∀ i, ((A i).card : ℝ) ≤ P.card := fun i => by
    exact_mod_cast Finset.card_le_card (hconf.sub i)
  have hprod : ((A 0).card : ℝ) * (A 1).card * (A 2).card ≤ (P.card : ℝ) ^ 3 := by
    have h0 : (0 : ℝ) ≤ (A 0).card := Nat.cast_nonneg _
    have h1 : (0 : ℝ) ≤ (A 1).card := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (A 2).card := Nat.cast_nonneg _
    calc ((A 0).card : ℝ) * (A 1).card * (A 2).card ≤ (P.card : ℝ) * P.card * P.card := by
          gcongr
          · exact hconf.sub 0
          · exact hconf.sub 1
          · exact hconf.sub 2
      _ = (P.card : ℝ) ^ 3 := by ring
  have hsq : (((A 0).card : ℝ) * (A 1).card * (A 2).card) ^ 2 ≤ ((P.card : ℝ) ^ 3) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hprod 2
  have hcube : (tri A : ℝ) ^ 3 ≤ (ε * (P.card : ℝ) ^ 2) ^ 3 := by
    calc (tri A : ℝ) ^ 3 ≤ ε ^ 3 * (((A 0).card : ℝ) * (A 1).card * (A 2).card) ^ 2 := h
      _ ≤ ε ^ 3 * ((P.card : ℝ) ^ 3) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (ε * (P.card : ℝ) ^ 2) ^ 3 := by ring
  by_contra hlt
  push Not at hlt
  have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : (3 : ℕ) ≠ 0)
  linarith

/-! ### General affine strip coordinate -/

theorem collinear_map3 (E : Pt ≃ᵃ[ℝ] Pt) {a b c : Pt} (h : Collinear ℝ ({a, b, c} : Set Pt)) :
    Collinear ℝ ({E a, E b, E c} : Set Pt) := by
  have := (btwEquivOn_affineEquiv E).collinear_image (subset_univ _) h
  simpa [image_insert_eq, image_singleton] using this

theorem tri_image (E : Pt ≃ᵃ[ℝ] Pt) (A : Fin 3 → Finset Pt) :
    tri (fun i => (A i).image E) = tri A := by
  unfold tri
  symm
  refine Finset.card_nbij' (fun t => (E t.1, E t.2.1, E t.2.2))
    (fun t => (E.symm t.1, E.symm t.2.1, E.symm t.2.2)) (fun t ht => ?_) (fun t ht => ?_)
    (fun t _ => ?_) (fun t _ => ?_)
  · obtain ⟨⟨m1, m2, m3⟩, n12, n13, n23, hcol⟩ := stripTriples_mem.mp (Finset.mem_coe.mp ht)
    refine Finset.mem_coe.mpr (stripTriples_mem.mpr ⟨⟨Finset.mem_image_of_mem _ m1,
      Finset.mem_image_of_mem _ m2, Finset.mem_image_of_mem _ m3⟩, E.injective.ne n12,
      E.injective.ne n13, E.injective.ne n23, collinear_map3 E hcol⟩)
  · obtain ⟨⟨m1, m2, m3⟩, n12, n13, n23, hcol⟩ := stripTriples_mem.mp (Finset.mem_coe.mp ht)
    obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp m1
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp m2
    obtain ⟨d, hd, hde⟩ := Finset.mem_image.mp m3
    refine Finset.mem_coe.mpr (stripTriples_mem.mpr ⟨⟨?_, ?_, ?_⟩, E.symm.injective.ne n12,
      E.symm.injective.ne n13, E.symm.injective.ne n23, collinear_map3 E.symm hcol⟩)
    · show E.symm t.1 ∈ A 0
      rw [← hae, E.symm_apply_apply]; exact ha
    · show E.symm t.2.1 ∈ A 1
      rw [← hbe, E.symm_apply_apply]; exact hb
    · show E.symm t.2.2 ∈ A 2
      rw [← hde, E.symm_apply_apply]; exact hd
  · simp only [AffineEquiv.symm_apply_apply]
  · simp only [AffineEquiv.apply_symm_apply]

theorem affineMap_apply_eq (x : Pt →ᵃ[ℝ] ℝ) (p : Pt) :
    x p = x.linear ((1 : ℝ), (0 : ℝ)) * p.1 + x.linear ((0 : ℝ), (1 : ℝ)) * p.2 + x 0 := by
  have h1 : x p = x.linear p + x 0 := by
    have := congrFun (AffineMap.decomp x) p
    simpa using this
  have h2 : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [h1]
  conv_lhs => rw [h2]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

end ThreeStrips

open ThreeStrips

/-- **Proposition 8** (three strips), uniform form. Sets `A₀, A₁, A₂ ⊆ P ∈ 𝓕` of density at
least `c`, lying in strips `|x - Xᵢ| ≤ rᵢ` with distinct centers and
`rᵢ ≤ η |Xᵢ - Xⱼ|`, span at most `ε n²` collinear triples (one point in each). -/
theorem three_strips {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M) :
    ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
      ∀ P : Finset Pt, InF k M P → N ≤ P.card →
      ∀ (x : Pt →ᵃ[ℝ] ℝ) (A : Fin 3 → Finset Pt) (X r : Fin 3 → ℝ),
        (∀ i, A i ⊆ P) → (∀ i, c * P.card ≤ (A i).card) →
        (∀ i, ∀ p ∈ A i, |x p - X i| ≤ r i) →
        (∀ i j, i ≠ j → X i ≠ X j) → (∀ i j, i ≠ j → r i ≤ η * |X i - X j|) →
        ((stripTriples (A 0) (A 1) (A 2)).card : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
  intro c hc ε hε
  obtain ⟨η, hη, N, hN⟩ := three_strips_conf hk hM c hc ε hε
  refine ⟨min η (1 / 4), lt_min hη (by norm_num), N,
    fun P hP hNP x A X r hA hdens hstrip hne hratio => ?_⟩
  have hratio' : ∀ i j, i ≠ j → r i ≤ η * |X i - X j| := fun i j hij =>
    (hratio i j hij).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
  have hratio4 : ∀ i j, i ≠ j → r i ≤ 1 / 4 * |X i - X j| := fun i j hij =>
    (hratio i j hij).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
  have hε0 : (0 : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by positivity
  by_cases hemp : ∀ i, (A i).Nonempty
  swap
  · push Not at hemp
    obtain ⟨i, hi⟩ := hemp
    have hi' : A i = ∅ := by simpa [Finset.not_nonempty_iff_eq_empty] using hi
    have : stripTriples (A 0) (A 1) (A 2) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem (fun t ht => ?_)
      obtain ⟨⟨m1, m2, m3⟩, -⟩ := stripTriples_mem.mp ht
      have hall : ∀ j : Fin 3, ∃ q, q ∈ A j := by
        intro j
        fin_cases j
        exacts [⟨_, m1⟩, ⟨_, m2⟩, ⟨_, m3⟩]
      obtain ⟨q, hq⟩ := hall i
      rw [hi'] at hq
      simp at hq
    rw [this]
    simpa using hε0
  obtain ⟨a1, ha1⟩ : ∃ a1 : ℝ, a1 = x.linear ((1 : ℝ), (0 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ b1 : ℝ, b1 = x.linear ((0 : ℝ), (1 : ℝ)) := ⟨_, rfl⟩
  have hx : ∀ p, x p = a1 * p.1 + b1 * p.2 + x 0 := fun p => by
    rw [ha1, hb1]; exact affineMap_apply_eq x p
  have hdet : a1 * a1 - b1 * (-b1) ≠ 0 := by
    intro h0
    have hab : a1 ^ 2 + b1 ^ 2 = 0 := by linarith
    have hα : a1 = 0 := by nlinarith [sq_nonneg a1, sq_nonneg b1]
    have hβ : b1 = 0 := by nlinarith [sq_nonneg a1, sq_nonneg b1]
    obtain ⟨p0, hp0⟩ := hemp 0
    obtain ⟨p1, hp1⟩ := hemp 1
    have h0 := hstrip 0 p0 hp0
    have h1 := hstrip 1 p1 hp1
    rw [hx, hα, hβ] at h0 h1
    simp only [zero_mul, add_zero, zero_add] at h0 h1
    have r0 := hratio4 0 1 (by decide)
    have r1 := hratio4 1 0 (by decide)
    rw [abs_sub_comm (X 1)] at r1
    have : |X 0 - X 1| ≤ |x 0 - X 0| + |x 0 - X 1| := by
      calc |X 0 - X 1| = |(x 0 - X 1) - (x 0 - X 0)| := by ring_nf
        _ ≤ |x 0 - X 1| + |x 0 - X 0| := abs_sub _ _
        _ = |x 0 - X 0| + |x 0 - X 1| := by ring
    have hpos : 0 < |X 0 - X 1| := abs_pos.mpr (sub_ne_zero.mpr (hne 0 1 (by decide)))
    linarith
  set E : Pt ≃ᵃ[ℝ] Pt := (mat2Equiv a1 b1 (-b1) a1 hdet).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ Pt (x 0, (0 : ℝ))) with hEdef
  have hE1 : ∀ p, (E p).1 = x p := by
    intro p
    rw [hEdef, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv, mat2Equiv_apply,
      AffineEquiv.constVAdd_apply, vadd_eq_add, Prod.fst_add, hx p]
    ring
  have hconf : Conf k M c η (P.image E) (fun i => (A i).image E) X r :=
    { inF := inF_map_affineEquiv E hP
      sub := fun i => Finset.image_subset_image (hA i)
      dens := fun i => by
        rw [Finset.card_image_of_injective _ E.injective,
          Finset.card_image_of_injective _ E.injective]
        exact hdens i
      strip := fun i q hq => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        rw [hE1]
        exact hstrip i p hp
      ne := hne
      ratio := hratio' }
  have hcardE : (P.image E).card = P.card := Finset.card_image_of_injective _ E.injective
  have := hN _ _ _ _ hconf (by rw [hcardE]; exact hNP)
  rw [tri_image, hcardE] at this
  exact this

end BLBC
