/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.CountingMeasure

@[expose] public section

/-!
# Lemma 13 (counting limit)

Paper reference: §6.2, Lemma 13 (`lem:counting-limit`), stated as in the paper:

> Let `ξₙ` be locally finite counting measures on `ℝ²` with uniformly bounded mass on each
> compact set. There is a subsequence converging vaguely to a locally finite counting measure
> `ξ`. Suppose also that for some fixed `D` and each fixed ellipse `E`,
> `ξₙ(2E) ≤ D (1 + ξₙ(E))` for all sufficiently large `n`. Then every vague subsequential limit
> satisfies the same inequality for every ellipse.

* `integral ξ f = ∑ₚ ξ({p}) f(p)` and `VagueTendsto ξ η`: convergence of integrals of every
  continuous compactly supported `f` (the definition of vague convergence).
* `counting_limit_exists`: the first assertion.
* `VagueTendsto.mass_le_of_isCompact`, `VagueTendsto.mass_le_of_isOpen`: the compact-set and
  open-set bounds for vague convergence that the paper's proof invokes. For integer-valued
  measures they say `ξₙ(K) ≤ ξ(K)` and `ξ(G) ≤ ξₙ(G)` for all large `n`.
* `counting_limit_doubling_real`: the second assertion, for a real constant `D` as in the paper;
  `counting_limit_doubling`: the same for a natural number `D`, the form used in Proposition 14.

**Proof of the first assertion.** The paper enumerates the points in nested closed disks. We use
disjoint shells. Enumerate the points of `ξₙ` with multiplicity, shell by shell: index `(j, k)` is
the `k`-th point (if any) with `⌊‖p‖⌋ = j`, a flagged point of the compact set
`Bool × closedBall 0 (j + 1)`. A countable product of compact metrizable spaces is sequentially
compact, so along a subsequence every coordinate converges (the paper's diagonal subsequence). The
limit family, read as a counting measure, is `ξ`. The integral of a function supported in
`closedBall 0 R` is a sum over finitely many indices, and each summand converges, since flags are
eventually constant and the points converge.

**Compact-set and open-set bounds.** Test against `max 0 (1 - dist(·, S)/ε)`, which is `1` on
`S` and vanishes outside the `ε`-neighborhood of `S`; for `S = K` and small `ε` that
neighborhood carries no extra mass of the limit, and for `S` the (finite) set of limit points
in `G` it lies inside `G`.
-/

open Set Filter Topology

namespace BLBC

namespace CountingMeasure

/-! ### Counting measures from flagged families -/

/-- The counting measure placing one unit at `(e i).2` for each `i` with flag `(e i).1`. -/
noncomputable def ofFamily {I : Type*} (e : I → Bool × Pt)
    (hfin : ∀ s, Bornology.IsBounded s → {i | (e i).1 = true ∧ (e i).2 ∈ s}.Finite) :
    CountingMeasure where
  mult q := {i | e i = (true, q)}.ncard
  locFin s hs := by
    refine ((hfin s hs).image fun i => (e i).2).subset ?_
    rintro q ⟨hq, hq'⟩
    obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero hq'
    have hi' : e i = (true, q) := hi
    exact ⟨i, ⟨by rw [hi'], by rw [hi']; exact hq⟩, show (e i).2 = q by rw [hi']⟩

/-! ### Finitely many indices are relevant for a bounded set -/

/-- The indices `(j, k)` with `j ≤ N` and `k < B j`. -/
def box (B : ℕ → ℕ) (N : ℕ) : Set (ℕ × ℕ) := {i | i.1 ≤ N ∧ i.2 < B i.1}

theorem finite_box (B : ℕ → ℕ) (N : ℕ) : (box B N).Finite := by
  refine ((Set.finite_Iic N).prod (Set.finite_Iio (∑ j ∈ Finset.range (N + 1), B j))).subset ?_
  rintro i ⟨hi1, hi2⟩
  refine ⟨hi1, ?_⟩
  simp only [Set.mem_Iio]
  exact hi2.trans_le (Finset.single_le_sum (fun j _ => Nat.zero_le _)
    (Finset.mem_range.mpr (by omega)))

/-- Shell condition for a flagged family: flagged points of index `(j, k)` have norm `≥ j`
and `k < B j`. -/
def ShellBound (e : ℕ × ℕ → Bool × Pt) (B : ℕ → ℕ) : Prop :=
  ∀ i, (e i).1 = true → (i.1 : ℝ) ≤ ‖(e i).2‖ ∧ i.2 < B i.1

theorem ShellBound.mem_box {e : ℕ × ℕ → Bool × Pt} {B : ℕ → ℕ} (he : ShellBound e B)
    {i : ℕ × ℕ} (hi : (e i).1 = true) {R : ℝ} (hR : ‖(e i).2‖ ≤ R) : i ∈ box B ⌈R⌉₊ := by
  obtain ⟨h1, h2⟩ := he i hi
  refine ⟨?_, h2⟩
  have : (i.1 : ℝ) ≤ ⌈R⌉₊ := h1.trans (hR.trans (Nat.le_ceil R))
  exact_mod_cast this

theorem ShellBound.finite {e : ℕ × ℕ → Bool × Pt} {B : ℕ → ℕ} (he : ShellBound e B)
    {s : Set Pt} (hs : Bornology.IsBounded s) :
    {i | (e i).1 = true ∧ (e i).2 ∈ s}.Finite := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall 0
  exact (finite_box B ⌈R⌉₊).subset fun i hi =>
    he.mem_box hi.1 (mem_closedBall_zero_iff.mp (hR hi.2))

/-! ### Enumerating a counting measure shell by shell -/

variable (ξ : CountingMeasure)

theorem norm_lt_of_floor_eq {p : Pt} {j : ℕ} (h : ⌊‖p‖⌋₊ = j) : ‖p‖ < j + 1 := by
  rw [← h]; exact Nat.lt_floor_add_one _

/-- Support points of `ξ` in the shell `⌊‖p‖⌋ = j`. -/
noncomputable def shellPts (j : ℕ) : Finset Pt :=
  (Set.Finite.subset (ξ.locFin (Metric.closedBall (0 : Pt) (j + 1)) Metric.isBounded_closedBall)
    (show {p : Pt | ⌊‖p‖⌋₊ = j} ∩ Function.support ξ.mult ⊆ _ from fun _ hp =>
      ⟨mem_closedBall_zero_iff.mpr (norm_lt_of_floor_eq hp.1).le, hp.2⟩)).toFinset

theorem mem_shellPts {j : ℕ} {p : Pt} : p ∈ ξ.shellPts j ↔ ⌊‖p‖⌋₊ = j ∧ ξ.mult p ≠ 0 := by
  simp [shellPts]

/-- The support points of shell `j`, each repeated according to its multiplicity. -/
noncomputable def copies (j : ℕ) : Finset (Σ _ : Pt, ℕ) :=
  (ξ.shellPts j).sigma fun q => Finset.range (ξ.mult q)

theorem mem_copies {j : ℕ} {x : Σ _ : Pt, ℕ} :
    x ∈ ξ.copies j ↔ (⌊‖x.1‖⌋₊ = j ∧ ξ.mult x.1 ≠ 0) ∧ x.2 < ξ.mult x.1 := by
  rw [copies, Finset.mem_sigma, mem_shellPts, Finset.mem_range]

theorem card_copies_le (j : ℕ) :
    (ξ.copies j).card ≤ ξ.mass (Metric.closedBall (0 : Pt) (j + 1)) := by
  rw [copies, Finset.card_sigma]
  simp only [Finset.card_range]
  refine ξ.sum_le_mass _ (fun p hp => ?_) (ξ.locFin _ Metric.isBounded_closedBall)
  rw [Finset.mem_coe, mem_shellPts] at hp
  exact mem_closedBall_zero_iff.mpr (norm_lt_of_floor_eq hp.1).le

/-- The shell-by-shell enumeration of `ξ`: index `(j, k)` is the `k`-th copy in shell `j`. -/
noncomputable def enum (i : ℕ × ℕ) : Bool × Pt :=
  if h : i.2 < (ξ.copies i.1).card then
    (true, ((ξ.copies i.1).equivFin.symm ⟨i.2, h⟩).1.1)
  else (false, 0)

theorem enum_shell {i : ℕ × ℕ} (hi : (ξ.enum i).1 = true) :
    ⌊‖(ξ.enum i).2‖⌋₊ = i.1 ∧ i.2 < (ξ.copies i.1).card := by
  unfold enum at hi ⊢
  split_ifs at hi ⊢ with h
  · have hm := ξ.mem_copies.mp ((ξ.copies i.1).equivFin.symm ⟨i.2, h⟩).2
    exact ⟨hm.1.1, h⟩

theorem norm_enum_le (i : ℕ × ℕ) : ‖(ξ.enum i).2‖ ≤ i.1 + 1 := by
  by_cases hi : (ξ.enum i).1 = true
  · exact (norm_lt_of_floor_eq (ξ.enum_shell hi).1).le
  · have : ξ.enum i = (false, 0) := by
      unfold enum at hi ⊢
      split_ifs at hi ⊢
      · simp at hi
      · rfl
    rw [this, norm_zero]; positivity

theorem shellBound_enum {B : ℕ → ℕ}
    (hB : ∀ j : ℕ, ξ.mass (Metric.closedBall (0 : Pt) (j + 1)) ≤ B j) :
    ShellBound ξ.enum B := fun i hi => by
  obtain ⟨h1, h2⟩ := ξ.enum_shell hi
  refine ⟨?_, h2.trans_le ((ξ.card_copies_le _).trans (hB _))⟩
  rw [← h1]
  exact Nat.floor_le (norm_nonneg _)

/-- The enumeration lists each point exactly as often as its multiplicity. -/
theorem mult_eq_ncard_enum (q : Pt) : ξ.mult q = {i | ξ.enum i = (true, q)}.ncard := by
  set j0 := ⌊‖q‖⌋₊
  have hmemP : ∀ c, c < ξ.mult q → (⟨q, c⟩ : Σ _ : Pt, ℕ) ∈ ξ.copies j0 := by
    intro c hc
    exact ξ.mem_copies.mpr ⟨⟨rfl, Nat.ne_zero_of_lt hc⟩, hc⟩
  calc ξ.mult q = (↑(Finset.range (ξ.mult q)) : Set ℕ).ncard := by simp
    _ = {i | ξ.enum i = (true, q)}.ncard := by
      apply Set.ncard_congr (fun c hc =>
        (j0, ((ξ.copies j0).equivFin ⟨⟨q, c⟩, hmemP c (by simpa using hc)⟩ : ℕ)))
      · intro c hc
        simp only [Set.mem_ofPred_eq, enum]
        rw [dite_eq_left_of_eq_true (eq_true (Fin.isLt _))]
        simp
      · intro c c' hc hc' h
        simp only [Prod.mk.injEq, true_and] at h
        have := (ξ.copies j0).equivFin.injective (Fin.ext h)
        simpa using this
      · rintro ⟨j, k⟩ hi
        simp only [Set.mem_ofPred_eq, enum] at hi
        split_ifs at hi with h
        · simp only [Prod.mk.injEq, true_and] at hi
          set y := (ξ.copies j).equivFin.symm ⟨k, h⟩ with hy
          have hym := y.2
          obtain ⟨⟨q', c'⟩, hy'⟩ := y
          simp only at hi
          subst q'
          replace hym := ξ.mem_copies.mp hym
          have hj : j0 = j := hym.1.1
          subst hj
          refine ⟨c', by simpa using hym.2, ?_⟩
          have hk : ((ξ.copies j0).equivFin ⟨⟨q, c'⟩, hy'⟩ : ℕ) = k := by
            rw [hy, Equiv.apply_symm_apply]
          simp only [Prod.mk.injEq, true_and]
          exact hk
        · simp at hi

/-! ### Integrals against counting measures and vague convergence -/

/-- `∫ f dξ = ∑ₚ ξ({p}) f(p)`. For `f` with bounded support this is a finite sum. -/
noncomputable def integral (ξ : CountingMeasure) (f : Pt → ℝ) : ℝ :=
  ∑ᶠ p, (ξ.mult p : ℝ) * f p

/-- Vague convergence: convergence against every continuous compactly supported function. -/
def VagueTendsto (ξ : ℕ → CountingMeasure) (η : CountingMeasure) : Prop :=
  ∀ f : Pt → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun n => (ξ n).integral f) atTop (𝓝 (η.integral f))

theorem support_mul_subset (ξ : CountingMeasure) (f : Pt → ℝ) :
    Function.support (fun p => (ξ.mult p : ℝ) * f p) ⊆
      Function.support ξ.mult ∩ Function.support f := by
  intro p hp
  rw [Function.mem_support] at hp
  exact ⟨fun h => hp (by simp [h]), fun h => hp (by simp [h])⟩

theorem mass_cast_eq_sum (ξ : CountingMeasure) {s : Set Pt}
    (hs : (s ∩ Function.support ξ.mult).Finite) :
    (ξ.mass s : ℝ) = ∑ p ∈ hs.toFinset, (ξ.mult p : ℝ) := by
  rw [ξ.mass_eq_sum hs, Nat.cast_sum]

/-- A nonnegative test function that is `≥ 1` on `K` has integral at least `ξ(K)`. -/
theorem mass_le_integral (ξ : CountingMeasure) {f : Pt → ℝ} {K S : Set Pt}
    (hf0 : ∀ p, 0 ≤ f p) (hf1 : ∀ p ∈ K, 1 ≤ f p) (hK : Bornology.IsBounded K)
    (hS : Bornology.IsBounded S) (hfS : Function.support f ⊆ S) :
    (ξ.mass K : ℝ) ≤ ξ.integral f := by
  classical
  have hU := ξ.locFin (K ∪ S) (hK.union hS)
  have hKf := ξ.locFin K hK
  have hsub : Function.support (fun p => (ξ.mult p : ℝ) * f p) ⊆ ↑hU.toFinset := by
    intro p hp
    have := support_mul_subset ξ f hp
    rw [Set.Finite.coe_toFinset]
    exact ⟨Or.inr (hfS this.2), this.1⟩
  rw [integral, finsum_eq_sum_of_support_subset _ hsub, ξ.mass_cast_eq_sum hKf]
  calc ∑ p ∈ hKf.toFinset, (ξ.mult p : ℝ)
      ≤ ∑ p ∈ hKf.toFinset, (ξ.mult p : ℝ) * f p := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [Set.Finite.mem_toFinset] at hp
        have := hf1 p hp.1
        have h0 : (0 : ℝ) ≤ ξ.mult p := Nat.cast_nonneg _
        nlinarith
    _ ≤ ∑ p ∈ hU.toFinset, (ξ.mult p : ℝ) * f p := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (hf0 p)
        rw [Set.Finite.mem_toFinset] at hp ⊢
        exact ⟨Or.inl hp.1, hp.2⟩

/-- A test function with values in `[0, 1]` supported in `S` has integral at most `ξ(S)`. -/
theorem integral_le_mass (ξ : CountingMeasure) {f : Pt → ℝ} {S : Set Pt}
    (hf1 : ∀ p, f p ≤ 1) (hS : Bornology.IsBounded S)
    (hfS : Function.support f ⊆ S) : ξ.integral f ≤ ξ.mass S := by
  have hSf := ξ.locFin S hS
  have hsub : Function.support (fun p => (ξ.mult p : ℝ) * f p) ⊆ ↑hSf.toFinset := by
    intro p hp
    have := support_mul_subset ξ f hp
    rw [Set.Finite.coe_toFinset]
    exact ⟨hfS this.2, this.1⟩
  rw [integral, finsum_eq_sum_of_support_subset _ hsub, ξ.mass_cast_eq_sum hSf]
  refine Finset.sum_le_sum fun p _ => ?_
  have h0 : (0 : ℝ) ≤ ξ.mult p := Nat.cast_nonneg _
  nlinarith [hf1 p]

/-- The integral as a finite sum over the relevant indices of an enumeration. -/
theorem integral_eq_sum_box {e : ℕ × ℕ → Bool × Pt} {B : ℕ → ℕ} (ζ : CountingMeasure)
    (he : ∀ q, ζ.mult q = {i | e i = (true, q)}.ncard) (hB : ShellBound e B)
    {f : Pt → ℝ} {R : ℝ} (hf : Function.support f ⊆ Metric.closedBall 0 R) :
    ζ.integral f =
      ∑ i ∈ (finite_box B ⌈R⌉₊).toFinset, if (e i).1 = true then f (e i).2 else 0 := by
  classical
  set I := (finite_box B ⌈R⌉₊).toFinset with hI
  set J := I.filter (fun i => (e i).1 = true) with hJ
  rw [← Finset.sum_filter, ← hJ, Finset.sum_comp f (fun i => (e i).2)]
  rw [integral, finsum_eq_sum_of_support_subset _ (s := J.image (fun i => (e i).2)) ?_]
  · refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hfq : f q = 0
    · simp [hfq]
    have hqR : ‖q‖ ≤ R := mem_closedBall_zero_iff.mp (hf hfq)
    have hcount : {i | e i = (true, q)}.ncard = (J.filter (fun i => (e i).2 = q)).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext i
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, hJ, hI,
        Set.Finite.mem_toFinset]
      constructor
      · intro h
        have hi1 : (e i).1 = true := by rw [h]
        have hi2 : (e i).2 = q := by rw [h]
        exact ⟨⟨hB.mem_box hi1 (hi2 ▸ hqR), hi1⟩, hi2⟩
      · rintro ⟨⟨-, h1⟩, h2⟩
        exact Prod.ext h1 h2
    rw [nsmul_eq_mul, he, hcount]
  · intro q hq
    have hq' := support_mul_subset ζ f hq
    have h1 := hq'.1
    rw [Function.mem_support, he] at h1
    obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero h1
    have hi' : e i = (true, q) := hi
    have hi1 : (e i).1 = true := by rw [hi']
    have hi2 : (e i).2 = q := by rw [hi']
    rw [Finset.coe_image]
    refine ⟨i, ?_, hi2⟩
    rw [Finset.mem_coe, hJ, Finset.mem_filter, hI, Set.Finite.mem_toFinset]
    exact ⟨hB.mem_box hi1 (hi2 ▸ mem_closedBall_zero_iff.mp (hf hq'.2)), hi1⟩

/-! ### Compact-set and open-set bounds for vague convergence -/

/-- The test function `max 0 (1 - dist(·, S)/ε)`. -/
noncomputable def bump (S : Set Pt) (ε : ℝ) (p : Pt) : ℝ := max 0 (1 - Metric.infDist p S / ε)

theorem continuous_bump (S : Set Pt) (ε : ℝ) : Continuous (bump S ε) :=
  continuous_const.max (continuous_const.sub ((Metric.continuous_infDist_pt S).div_const ε))

theorem bump_nonneg (S : Set Pt) (ε : ℝ) (p : Pt) : 0 ≤ bump S ε p := le_max_left _ _

theorem bump_le_one (S : Set Pt) {ε : ℝ} (hε : 0 < ε) (p : Pt) : bump S ε p ≤ 1 := by
  refine max_le zero_le_one ?_
  have := div_nonneg (Metric.infDist_nonneg (x := p) (s := S)) hε.le
  linarith

theorem bump_eq_one {S : Set Pt} (ε : ℝ) {p : Pt} (hp : p ∈ S) : bump S ε p = 1 := by
  simp [bump, Metric.infDist_zero_of_mem hp]

/-- `{p | dist(p, S) ≤ ε}`, compact for compact nonempty `S`. -/
theorem support_bump_subset (S : Set Pt) {ε : ℝ} (hε : 0 < ε) :
    Function.support (bump S ε) ⊆ {p | Metric.infDist p S ≤ ε} := by
  intro p hp
  rw [Function.mem_support] at hp
  by_contra h
  apply hp
  rw [Set.mem_ofPred_eq, not_le] at h
  refine le_antisymm (max_le le_rfl ?_) (bump_nonneg _ _ _)
  rw [sub_nonpos, le_div_iff₀ hε]
  linarith

theorem isCompact_infDist_le {S : Set Pt} (hS : IsCompact S) (hne : S.Nonempty) (ε : ℝ) :
    IsCompact {p | Metric.infDist p S ≤ ε} := by
  refine (hS.cthickening (r := ε)).of_isClosed_subset
    (isClosed_le (Metric.continuous_infDist_pt S) continuous_const) fun p hp => ?_
  obtain ⟨y, hy, hdist⟩ := hS.exists_infDist_eq_dist hne p
  exact Metric.mem_cthickening_of_dist_le p y ε S hy (hdist ▸ hp)

theorem hasCompactSupport_bump {S : Set Pt} (hS : IsCompact S) (hne : S.Nonempty) {ε : ℝ}
    (hε : 0 < ε) : HasCompactSupport (bump S ε) :=
  HasCompactSupport.intro (isCompact_infDist_le hS hne ε) fun p hp => by
    by_contra h
    exact hp (support_bump_subset S hε h)

/-- **Compact-set bound.** Under vague convergence, `ξₙ(K) ≤ ξ(K)` for all large `n`. -/
theorem VagueTendsto.mass_le_of_isCompact {ξ : ℕ → CountingMeasure} {η : CountingMeasure}
    (hv : VagueTendsto ξ η) {K : Set Pt} (hK : IsCompact K) :
    ∀ᶠ n in atTop, (ξ n).mass K ≤ η.mass K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact Eventually.of_forall fun n => by simp [mass]
  -- choose `ε` so that the `ε`-neighborhood of `K` carries no extra `η`-mass
  have hS := η.locFin _ (isCompact_infDist_le hK hne 1).isBounded
  obtain ⟨δ, hδ, hδlt⟩ := exists_pos_lt_of_finite
    (S := (fun p => Metric.infDist p K) '' (({p | Metric.infDist p K ≤ 1} ∩
      Function.support η.mult) \ K))
    ((hS.sdiff (t := K)).image _)
    (by
      rintro _ ⟨p, hp, rfl⟩
      exact (hK.isClosed.notMem_iff_infDist_pos hne).mp hp.2)
  set ε := min δ 1 with hεdef
  have hε : 0 < ε := lt_min hδ one_pos
  have hT : Bornology.IsBounded {p | Metric.infDist p K ≤ ε} :=
    (isCompact_infDist_le hK hne ε).isBounded
  have hηT : η.mass {p | Metric.infDist p K ≤ ε} ≤ η.mass K := by
    refine η.mass_le_mass (fun p hp => ?_) (η.locFin K hK.isBounded)
    by_contra hpK
    have h1 : Metric.infDist p K ≤ 1 := hp.1.trans (min_le_right _ _)
    have := hδlt _ ⟨p, ⟨⟨h1, hp.2⟩, hpK⟩, rfl⟩
    have h2 : Metric.infDist p K ≤ ε := hp.1
    linarith [min_le_left δ 1]
  have hlim := hv _ (continuous_bump K ε) (hasCompactSupport_bump hK hne hε)
  have hup : η.integral (bump K ε) ≤ η.mass K :=
    (η.integral_le_mass (bump_le_one K hε) hT
      (support_bump_subset K hε)).trans (by exact_mod_cast hηT)
  filter_upwards [hlim.eventually (gt_mem_nhds (show η.integral (bump K ε) <
    η.integral (bump K ε) + 1 / 2 by linarith))] with n hn
  have hlow : ((ξ n).mass K : ℝ) ≤ (ξ n).integral (bump K ε) :=
    (ξ n).mass_le_integral (bump_nonneg K ε) (fun p hp => (bump_eq_one ε hp).ge)
      hK.isBounded hT (support_bump_subset K hε)
  have : ((ξ n).mass K : ℝ) < η.mass K + 1 := by linarith
  exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)

/-- **Open-set bound.** Under vague convergence, `ξ(G) ≤ ξₙ(G)` for all large `n`, for bounded
open `G`. -/
theorem VagueTendsto.mass_le_of_isOpen {ξ : ℕ → CountingMeasure} {η : CountingMeasure}
    (hv : VagueTendsto ξ η) {G : Set Pt} (hG : IsOpen G) (hGb : Bornology.IsBounded G) :
    ∀ᶠ n in atTop, η.mass G ≤ (ξ n).mass G := by
  have hF := η.locFin G hGb
  set F := G ∩ Function.support η.mult with hFdef
  rcases F.eq_empty_or_nonempty with hF0 | hne
  · refine Eventually.of_forall fun n => ?_
    rw [show η.mass G = 0 from η.mass_eq_zero fun p hp => by
      by_contra h; exact (hF0 ▸ (⟨hp, h⟩ : p ∈ F) : p ∈ (∅ : Set Pt))]
    exact Nat.zero_le _
  -- a point outside `G`
  obtain ⟨R, hR⟩ := hGb.subset_closedBall 0
  have hGc : (Gᶜ).Nonempty := by
    refine ⟨((|R| + 1 : ℝ), (0 : ℝ)), fun h => ?_⟩
    have := mem_closedBall_zero_iff.mp (hR h)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero,
      abs_of_pos (by positivity : (0 : ℝ) < |R| + 1)] at this
    have := (le_max_left _ _).trans this
    linarith [le_abs_self R]
  obtain ⟨δ, hδ, hδlt⟩ := exists_pos_lt_of_finite (S := (fun q => Metric.infDist q Gᶜ) '' F)
    (hF.image _)
    (by
      rintro _ ⟨q, hq, rfl⟩
      exact (hG.isClosed_compl.notMem_iff_infDist_pos hGc).mp (by simpa using hq.1))
  set ε := δ / 2 with hεdef
  have hε : 0 < ε := by positivity
  have hFc : IsCompact F := hF.isCompact
  have hsubG : {p | Metric.infDist p F ≤ ε} ⊆ G := by
    intro p hp
    obtain ⟨q, hq, hdist⟩ := hFc.exists_infDist_eq_dist hne p
    by_contra hpG
    have h1 := hδlt _ ⟨q, hq, rfl⟩
    have h2 : Metric.infDist q Gᶜ ≤ dist q p := Metric.infDist_le_dist_of_mem hpG
    have h3 : dist p q ≤ ε := hdist ▸ hp
    rw [dist_comm] at h3
    linarith
  have hlim := hv _ (continuous_bump F ε) (hasCompactSupport_bump hFc hne hε)
  have hlow : (η.mass G : ℝ) ≤ η.integral (bump F ε) := by
    have h1 : η.mass G ≤ η.mass F :=
      η.mass_le_mass (fun p hp => hp) (hF.subset inter_subset_left)
    exact (by exact_mod_cast h1 : (η.mass G : ℝ) ≤ η.mass F).trans
      (η.mass_le_integral (bump_nonneg F ε) (fun p hp => (bump_eq_one ε hp).ge)
        (hF.isBounded) hGb ((support_bump_subset F hε).trans hsubG))
  filter_upwards [hlim.eventually (lt_mem_nhds (show η.integral (bump F ε) - 1 / 2 <
    η.integral (bump F ε) by linarith))] with n hn
  have hup : (ξ n).integral (bump F ε) ≤ (ξ n).mass G :=
    (ξ n).integral_le_mass (bump_le_one F hε) hGb
      ((support_bump_subset F hε).trans hsubG)
  have : (η.mass G : ℝ) < (ξ n).mass G + 1 := by linarith
  exact Nat.lt_succ_iff.mp (by exact_mod_cast this)

/-! ### Eventually doubling sequences -/

/-- For each fixed ellipse `E`, `ξₙ(2E) ≤ D (1 + ξₙ(E))` for all sufficiently large `n`. -/
def EventuallyDoubling (ξ : ℕ → CountingMeasure) (D : ℕ) : Prop :=
  ∀ (A : Pt ≃ₗ[ℝ] Pt) (c : Pt), ∀ᶠ n in atTop,
    (ξ n).mass (ellipse A c 2) ≤ D * (1 + (ξ n).mass (ellipse A c 1))

/-- Measures that all satisfy (6.1) are eventually doubling. -/
theorem EventuallyDoubling.of_forall {ξ : ℕ → CountingMeasure} {D : ℕ}
    (hD : ∀ n, (ξ n).Doubling D) : EventuallyDoubling ξ D := fun A c =>
  Eventually.of_forall fun n => hD n A c

end CountingMeasure

open CountingMeasure

/-! ### Lemma 13 -/

/-- **Lemma 13** (counting limit), first assertion. Locally finite counting measures with uniformly
bounded mass on each compact set have a subsequence converging vaguely to a locally finite counting
measure. -/
theorem counting_limit_exists (ξ : ℕ → CountingMeasure)
    (hbd : ∀ K : Set Pt, IsCompact K → ∃ B : ℕ, ∀ n, (ξ n).mass K ≤ B) :
    ∃ (φ : ℕ → ℕ) (η : CountingMeasure), StrictMono φ ∧ VagueTendsto (fun n => ξ (φ n)) η := by
  choose B hB using fun j : ℕ => hbd (Metric.closedBall (0 : Pt) (j + 1)) (isCompact_closedBall _ _)
  set E : ℕ → (ℕ × ℕ → Bool × Pt) := fun n => (ξ n).enum with hEdef
  set S : Set (ℕ × ℕ → Bool × Pt) :=
    Set.pi univ (fun i => univ ×ˢ Metric.closedBall (0 : Pt) (i.1 + 1)) with hSdef
  have hS : IsCompact S :=
    isCompact_univ_pi fun i => isCompact_univ.prod (isCompact_closedBall _ _)
  have hES : ∀ n, E n ∈ S := fun n i _ =>
    ⟨trivial, mem_closedBall_zero_iff.mpr ((ξ n).norm_enum_le i)⟩
  obtain ⟨e, -, φ, hφ, hlim⟩ := hS.tendsto_subseq hES
  have hcoord : ∀ i, Tendsto (fun n => E (φ n) i) atTop (𝓝 (e i)) := fun i =>
    tendsto_pi_nhds.mp hlim i
  have hflag : ∀ i, ∀ᶠ n in atTop, (E (φ n) i).1 = (e i).1 := fun i => by
    have h := (continuous_fst.tendsto _).comp (hcoord i)
    rw [nhds_discrete Bool] at h
    exact tendsto_pure.mp h
  have hpt : ∀ i, Tendsto (fun n => (E (φ n) i).2) atTop (𝓝 (e i).2) := fun i =>
    (continuous_snd.tendsto _).comp (hcoord i)
  have hEB : ∀ n, ShellBound (E n) B := fun n => (ξ n).shellBound_enum fun j => hB j n
  have heB : ShellBound e B := by
    intro i hi
    have hev : ∀ᶠ n in atTop, (E (φ n) i).1 = true := (hflag i).mono fun n hn => hn.trans hi
    obtain ⟨n, hn⟩ := hev.exists
    refine ⟨?_, (hEB (φ n) i hn).2⟩
    exact (isClosed_le continuous_const continuous_norm).mem_of_tendsto (hpt i)
      (hev.mono fun n hn => (hEB (φ n) i hn).1)
  let η := ofFamily e fun s hs => heB.finite hs
  refine ⟨φ, η, hφ, fun f hf hfc => ?_⟩
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_closedBall 0
  have hfR : Function.support f ⊆ Metric.closedBall 0 R := (subset_tsupport f).trans hR
  have hη := integral_eq_sum_box η (fun q => rfl) heB hfR
  have hξ : ∀ n, (ξ (φ n)).integral f = ∑ i ∈ (finite_box B ⌈R⌉₊).toFinset,
      if (E (φ n) i).1 = true then f (E (φ n) i).2 else 0 := fun n =>
    integral_eq_sum_box (ξ (φ n)) (ξ (φ n)).mult_eq_ncard_enum (hEB (φ n)) hfR
  simp only [hξ, hη]
  refine tendsto_finsetSum _ fun i _ => ?_
  by_cases hi : (e i).1 = true
  · simp only [hi, ite_true]
    refine ((hf.tendsto _).comp (hpt i)).congr' ?_
    filter_upwards [hflag i] with n hn
    simp [hn.trans hi]
  · simp only [hi]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hflag i] with n hn
    simp [hn, hi]

/-- **Lemma 13** (counting limit), second assertion, with a real constant `D` as in the paper. If
for each fixed ellipse `E` the inequality `ξₙ(2E) ≤ D (1 + ξₙ(E))` holds for all large `n`, then
every vague limit satisfies it for every ellipse. -/
theorem counting_limit_doubling_real {ξ : ℕ → CountingMeasure} {η : CountingMeasure} {D : ℝ}
    (hv : VagueTendsto ξ η)
    (hD : ∀ (A : Pt ≃ₗ[ℝ] Pt) (c : Pt), ∀ᶠ n in atTop,
      ((ξ n).mass (ellipse A c 2) : ℝ) ≤ D * (1 + (ξ n).mass (ellipse A c 1)))
    (A : Pt ≃ₗ[ℝ] Pt) (c : Pt) :
    (η.mass (ellipse A c 2) : ℝ) ≤ D * (1 + η.mass (ellipse A c 1)) := by
  -- `E' = (1 + ε) E` carries no more `η`-mass than `E`
  have hS := η.locFin _ (isBounded_ellipse A c 2)
  obtain ⟨δ, hδ, hδlt⟩ := exists_pos_lt_of_finite
    (S := (fun p => qf (A.symm (p - c)) - 1) ''
      ((ellipse A c 2 ∩ Function.support η.mult) \ ellipse A c 1))
    ((hS.sdiff (t := ellipse A c 1)).image _)
    (by
      rintro _ ⟨p, hp, rfl⟩
      have := hp.2
      rw [mem_ellipse_iff] at this
      simp only [one_pow, not_le] at this
      linarith)
  set ε : ℝ := min (δ / 3) 1 with hεdef
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hεδ : ε ≤ δ / 3 := min_le_left _ _
  have hmass : η.mass (ellipse A c (1 + ε)) ≤ η.mass (ellipse A c 1) := by
    refine η.mass_le_mass (fun p hp => ?_) (η.locFin _ (isBounded_ellipse A c 1))
    by_contra hp1
    have hp2 : p ∈ ellipse A c 2 := ellipse_mono A c (by positivity) (by linarith) hp.1
    have h1 := hδlt _ ⟨p, ⟨⟨hp2, hp.2⟩, hp1⟩, rfl⟩
    have h2 := mem_ellipse_iff.mp hp.1
    nlinarith
  -- the doubling inequality for `E'`, written with radii `1 + ε` and `2 (1 + ε)`
  have hε' : (0 : ℝ) < 1 + ε := by positivity
  have hD' : ∀ᶠ n in atTop, ((ξ n).mass (ellipse A c (2 * (1 + ε))) : ℝ) ≤
      D * (1 + (ξ n).mass (ellipse A c (1 + ε))) := by
    have := hD ((LinearEquiv.smulOfNeZero ℝ Pt (1 + ε) hε'.ne').trans A) c
    simpa only [ellipse_scale A c hε', mul_one, mul_comm (1 + ε) 2] using this
  have hGb : Bornology.IsBounded (openEllipse A c (2 * (1 + ε))) :=
    (isBounded_ellipse A c (2 * (1 + ε))).subset (openEllipse_subset _ _ _)
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := ((hv.mass_le_of_isCompact (isCompact_ellipse A c (1 + ε))).and
    (hv.mass_le_of_isOpen (isOpen_openEllipse A c (2 * (1 + ε))) hGb) |>.and hD').exists
  -- `D ≥ 0`, since a mass is at most `D` times a positive number
  have hD0 : 0 ≤ D := by
    by_contra hneg
    have h1 : (0 : ℝ) ≤ (ξ n).mass (ellipse A c (2 * (1 + ε))) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) < 1 + (ξ n).mass (ellipse A c (1 + ε)) := by positivity
    nlinarith [not_le.mp hneg]
  have h2E : η.mass (ellipse A c 2) ≤ (ξ n).mass (ellipse A c (2 * (1 + ε))) :=
    calc η.mass (ellipse A c 2) ≤ η.mass (openEllipse A c (2 * (1 + ε))) :=
          η.mass_mono (ellipse_subset_openEllipse A c (by norm_num) (by linarith)) hGb
      _ ≤ (ξ n).mass (openEllipse A c (2 * (1 + ε))) := hn2
      _ ≤ (ξ n).mass (ellipse A c (2 * (1 + ε))) :=
          (ξ n).mass_mono (openEllipse_subset _ _ _) (isBounded_ellipse _ _ _)
  have hn1' : ((ξ n).mass (ellipse A c (1 + ε)) : ℝ) ≤ η.mass (ellipse A c (1 + ε)) := by
    exact_mod_cast hn1
  have hmass' : (η.mass (ellipse A c (1 + ε)) : ℝ) ≤ η.mass (ellipse A c 1) := by
    exact_mod_cast hmass
  calc (η.mass (ellipse A c 2) : ℝ) ≤ (ξ n).mass (ellipse A c (2 * (1 + ε))) := by
        exact_mod_cast h2E
    _ ≤ D * (1 + (ξ n).mass (ellipse A c (1 + ε))) := hn3
    _ ≤ D * (1 + η.mass (ellipse A c (1 + ε))) := by gcongr
    _ ≤ D * (1 + η.mass (ellipse A c 1)) := by gcongr

/-- **Lemma 13** (counting limit), second assertion, for a natural number `D`, the form used in
Proposition 14: every vague limit of eventually doubling counting measures satisfies the doubling
inequality for every ellipse. -/
theorem counting_limit_doubling {ξ : ℕ → CountingMeasure} {η : CountingMeasure} {D : ℕ}
    (hv : VagueTendsto ξ η) (hD : EventuallyDoubling ξ D) : η.Doubling D := by
  intro A c
  have h := counting_limit_doubling_real (D := D) hv
    (fun A c => (hD A c).mono fun n hn => by exact_mod_cast hn) A c
  exact_mod_cast h

end BLBC
