/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.Basic

@[expose] public section

/-!
# Empirical measures, atoms, lines, and counting measures: definitions

Paper reference: §3.1 (empirical measures, atoms, the nonatomic part) and §6.2 (ellipses and
locally finite counting measures).

* `empirical f P`, `empiricalPM f P`: the distribution `|P|⁻¹ ∑_{p ∈ P} δ_{f(p)}`; `toRE` embeds
  the plane in the compactification `ℝ × [-∞, ∞]` used in §3.
* `nonatomicPart`, `PurelyAtomic`, `Atomless`, `InSupport`.
* `IsLine`, `square R`, and `FSeq k M`: a sequence of sets in `𝓕_{k,M}` whose sizes tend to
  infinity.
* `ellipse`, `CountingMeasure` (with `mass`, `IsInfinite`, and the doubling inequality (6.1),
  `Doubling`).

Weak convergence is Mathlib's topology on `MeasureTheory.ProbabilityMeasure`; Prokhorov's
theorem is the instance `CompactSpace (ProbabilityMeasure E)` for compact `E`, and `EReal` is
compact.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BLBC

/-! ### Empirical measures -/

/-- The empirical distribution of `f` on the finite set `P`:
`f_# μ_P = |P|⁻¹ ∑_{p ∈ P} δ_{f(p)}`. -/
noncomputable def empirical {α : Type*} [MeasurableSpace α] (f : Pt → α) (P : Finset Pt) :
    Measure α :=
  ((P.card : ℝ≥0∞)⁻¹) • ∑ p ∈ P, Measure.dirac (f p)

theorem empirical_univ {α : Type*} [MeasurableSpace α] (f : Pt → α) {P : Finset Pt}
    (hP : P.Nonempty) : empirical f P univ = 1 := by
  have hc : (P.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hP.card_pos.ne'
  simp only [empirical, smul_apply, FunLike.coe_sum, Finset.sum_apply, measure_univ,
    Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hc (by simp)

/-- The empirical distribution as a probability measure (for nonempty `P`). -/
noncomputable def empiricalPM {α : Type*} [MeasurableSpace α] (f : Pt → α) (P : Finset Pt)
    (hP : P.Nonempty) : ProbabilityMeasure α :=
  ⟨empirical f P, ⟨empirical_univ f hP⟩⟩

/-- Recording a point with an extended-real second coordinate, as in Lemma 5 (`[0,1] × ℝ̄`). -/
def toRE (p : Pt) : ℝ × EReal := (p.1, (p.2 : EReal))

theorem toRE_fst (p : Pt) : (toRE p).1 = p.1 := rfl

theorem continuous_toRE : Continuous toRE :=
  continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd)

/-! ### Atoms and the nonatomic part -/

/-- The nonatomic part `μ_na`: the restriction of `μ` to the complement of its atoms. -/
noncomputable def nonatomicPart {α : Type*} [MeasurableSpace α] (μ : Measure α) : Measure α :=
  μ.restrict {z | μ {z} = 0}

/-- `μ` is purely atomic: its nonatomic part vanishes. -/
def PurelyAtomic {α : Type*} [MeasurableSpace α] (μ : Measure α) : Prop :=
  nonatomicPart μ = 0

/-- `μ` is atomless. -/
def Atomless {α : Type*} [MeasurableSpace α] (μ : Measure α) : Prop :=
  ∀ z, μ {z} = 0

/-- `z` is in the support of `μ`: every open ball about `z` has positive mass. -/
def InSupport {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α] (μ : Measure α) (z : α) :
    Prop :=
  ∀ ε > 0, 0 < μ (Metric.ball z ε)

theorem nonatomicPart_le {α : Type*} [MeasurableSpace α] (μ : Measure α) : nonatomicPart μ ≤ μ :=
  Measure.restrict_le_self

theorem nonatomicPart_singleton {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) (z : α) : nonatomicPart μ {z} = 0 := by
  rw [nonatomicPart, Measure.restrict_apply (measurableSet_singleton z)]
  by_cases hz : μ {z} = 0
  · exact measure_mono_null inter_subset_left hz
  · have : {z} ∩ {w | μ {w} = 0} = ∅ := by
      ext w
      simp only [mem_inter_iff, mem_singleton_iff, mem_ofPred_eq, mem_empty_iff_false,
        iff_false, not_and]
      rintro rfl
      exact hz
    rw [this, measure_empty]

theorem measurableSet_setOf_measure_singleton_eq_zero {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] :
    MeasurableSet {z | μ {z} = 0} := by
  have : {z | μ {z} = 0} = {z | 0 < μ {z}}ᶜ := by
    ext z; simp [pos_iff_ne_zero]
  rw [this]
  exact (Measure.countable_meas_pos_of_disjoint_iUnion (fun z => measurableSet_singleton z)
    (fun x y hxy => Set.disjoint_singleton.mpr hxy)).measurableSet.compl

/-- The nonatomic part commutes with injective measurable maps. -/
theorem nonatomicPart_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] (μ : Measure α) [IsFiniteMeasure μ]
    {g : α → β} (hg : Measurable g) (hinj : Function.Injective g) {G : Set β}
    (hG : MeasurableSet G) : nonatomicPart (μ.map g) G = nonatomicPart μ (g ⁻¹' G) := by
  unfold nonatomicPart
  rw [Measure.restrict_apply hG,
    Measure.map_apply hg (hG.inter (measurableSet_setOf_measure_singleton_eq_zero _)),
    Measure.restrict_apply (hg hG)]
  congr 1
  ext z
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
  rw [Measure.map_apply hg (measurableSet_singleton _)]
  have : g ⁻¹' {g z} = {z} := by
    ext w; simp [hinj.eq_iff]
  rw [this]

/-! ### Lines -/

/-- A (real, affine) line in the plane. -/
def IsLine (L : Set Pt) : Prop :=
  ∃ a b c : ℝ, (a, b) ≠ (0, 0) ∧ L = {p | a * p.1 + b * p.2 = c}

theorem IsLine.isClosed {L : Set Pt} (hL : IsLine L) : IsClosed L := by
  obtain ⟨a, b, c, -, rfl⟩ := hL
  exact isClosed_eq (by fun_prop) continuous_const

/-- The closed square `[-R, R]²`. -/
def square (R : ℝ) : Set Pt := Icc (-R) R ×ˢ Icc (-R) R

theorem isCompact_square (R : ℝ) : IsCompact (square R) := isCompact_Icc.prod isCompact_Icc

/-! ### Sequences in `𝓕` -/

/-- A sequence of sets in `𝓕_{k,M}` whose sizes tend to infinity. -/
structure FSeq (k M : ℕ) where
  P : ℕ → Finset Pt
  inF : ∀ n, InF k M (P n)
  nonempty : ∀ n, (P n).Nonempty
  card_tendsto : Tendsto (fun n => (P n).card) atTop atTop

/-! ### Ellipses and locally finite counting measures (§6.2) -/

/-- The ellipse `c + A(ρ · closed unit disk)`. With `ρ = 1` this is a general (closed, filled,
nondegenerate) ellipse `E`; with `ρ = 2` it is its concentric double `2E`. -/
def ellipse (A : Pt ≃ₗ[ℝ] Pt) (c : Pt) (ρ : ℝ) : Set Pt :=
  {p | ∃ v : Pt, v.1 ^ 2 + v.2 ^ 2 ≤ ρ ^ 2 ∧ p = c + A v}

/-- A locally finite counting measure on the plane: a multiplicity function with finitely many
support points in each bounded set. -/
structure CountingMeasure where
  mult : Pt → ℕ
  locFin : ∀ s : Set Pt, Bornology.IsBounded s → (s ∩ Function.support mult).Finite

namespace CountingMeasure

/-- The mass `ξ(s)` of a set `s` that meets the support in finitely many points, in particular
of a bounded set; then it is the sum of the multiplicities (`mass_eq_sum` in
`BLBC/CountingMeasure.lean`). If `s` meets the support in infinitely many points, the finite-sum
convention gives `0`, so `mass` is only used for sets of the first kind. -/
noncomputable def mass (ξ : CountingMeasure) (s : Set Pt) : ℕ :=
  ∑ᶠ p ∈ s, ξ.mult p

/-- `ξ` is infinite: it has infinitely many support points. -/
def IsInfinite (ξ : CountingMeasure) : Prop :=
  (Function.support ξ.mult).Infinite

/-- The doubling inequality (6.1): `ξ(2E) ≤ D (1 + ξ(E))` for every ellipse `E`. -/
def Doubling (ξ : CountingMeasure) (D : ℕ) : Prop :=
  ∀ (A : Pt ≃ₗ[ℝ] Pt) (c : Pt), ξ.mass (ellipse A c 2) ≤ D * (1 + ξ.mass (ellipse A c 1))

end CountingMeasure

end BLBC
