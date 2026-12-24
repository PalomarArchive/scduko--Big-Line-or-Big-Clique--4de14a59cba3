/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.InteriorSupport
public import BLBC.CountingLimit

@[expose] public section

/-!
# Proposition 14 (ellipse measure)

Paper reference: §6.2, Proposition 14 (`prop:ellipse-measure`).

> If `𝓕` contains arbitrarily large sets, there exist a constant `D` and an infinite locally
> finite counting measure `ξ` on `ℝ²` such that every ellipse `E` satisfies
> `ξ(2E) ≤ D (1 + ξ(E))`.

**Proof (following the paper).** Put `D = 1 + 33 A` with `A` from Lemma 11 (`strip_gap`) and
`T = D + 1`. (The paper uses `32` equally spaced cones and `D = 1 + 32 A`. We index the cones
by the `33` angles `jπ/16`, `|j| ≤ 16`, which give the same `32` directions since `j = ±16`
coincide; this avoids reducing angles modulo `2π`.) Take `Pₙ, μ` from
Lemma 12 (`interior_support`) and `p` in the interior of the support of `μ`.

* `exists_radius_finset`: `rₙ` is the Euclidean distance from `p` to the `T`-th nearest point of
  `Pₙ`; `rₙ → 0` since every disk about `p` eventually contains `T` points
  (`eventually_many_near`).
* `resc`: `ξₙ = ∑_{z ∈ Pₙ} δ_{(z - p)/rₙ}`; `ξₙ(B(0,1/2)) < T ≤ ξₙ(B(0,1))`.
* Covering the annulus (`exists_sector`): in coordinates `u` sending `E` to the unit disk, the
  annulus `1 < |u| ≤ 2` is covered by the sectors `{s < -1/2}` of the rotated cones
  `𝒞 = {|t| ≤ (s + 3)/5}`; inside a cone the middle strip `|s| ≤ 1/2` lies in the unit disk.
* `cone_bound`, `doubling_bound`: Lemma 11 applied to the islands `Pₙ ∩ 𝒞` gives
  `ξₙ(2E) ≤ D (1 + ξₙ(E))` as soon as `N₋ ≤ N₊` in every cone.
* `eventually_gap`: for fixed `E` and cone, `N₋ ≤ N₊` eventually: the part `s < -1/2` shrinks to
  `p`, where `μ` has no atom, whereas the part `s > 1/2` eventually contains a fixed open set of
  positive `μ`-mass near `p`.
* Iterating the doubling inequality on doubles of `B(0, 1/2)` bounds `ξₙ` uniformly on compact
  sets; Lemma 13 (`counting_limit_exists`, `counting_limit_doubling`) gives a vague limit `ξ`
  satisfying the doubling inequality with `ξ(B(0,1)) ≥ T > D`, so `ξ` is infinite
  (`mass_le_of_finite`).
-/

open MeasureTheory Set Filter Topology

namespace BLBC

namespace EllipseMeasure

/-- The coordinate `s` of the rotated frame with direction `θ` (the paper's `s`, pointing away
from the direction `(cos θ, sin θ)`). -/
noncomputable def sig (θ : ℝ) (u : Pt) : ℝ := -(Real.cos θ * u.1 + Real.sin θ * u.2)

/-- The coordinate `t` of the rotated frame with direction `θ`. -/
noncomputable def tau (θ : ℝ) (u : Pt) : ℝ := -(Real.sin θ * u.1) + Real.cos θ * u.2

/-- The cone `{|t| ≤ (s + 3)/5}`. -/
def cone (θ : ℝ) : Set Pt := {u | |tau θ u| ≤ (sig θ u + 3) / 5}

/-- The part `s < -1/2` of the cone. -/
def sector (θ : ℝ) : Set Pt := {u | u ∈ cone θ ∧ sig θ u < -1 / 2}

theorem sig_sq_add_tau_sq (θ : ℝ) (u : Pt) : sig θ u ^ 2 + tau θ u ^ 2 = qf u := by
  simp only [sig, tau, qf]
  linear_combination (u.1 ^ 2 + u.2 ^ 2) * Real.sin_sq_add_cos_sq θ

theorem sig_add (θ : ℝ) (u v : Pt) : sig θ (u + v) = sig θ u + sig θ v := by
  simp only [sig, Prod.fst_add, Prod.snd_add]; ring

theorem tau_add (θ : ℝ) (u v : Pt) : tau θ (u + v) = tau θ u + tau θ v := by
  simp only [tau, Prod.fst_add, Prod.snd_add]; ring

theorem sig_smul (θ a : ℝ) (u : Pt) : sig θ (a • u) = a * sig θ u := by
  simp only [sig, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem tau_smul (θ a : ℝ) (u : Pt) : tau θ (a • u) = a * tau θ u := by
  simp only [tau, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem sig_sub (θ : ℝ) (u v : Pt) : sig θ (u - v) = sig θ u - sig θ v := by
  simp only [sig, Prod.fst_sub, Prod.snd_sub]; ring

theorem tau_sub (θ : ℝ) (u v : Pt) : tau θ (u - v) = tau θ u - tau θ v := by
  simp only [tau, Prod.fst_sub, Prod.snd_sub]; ring

/-- `s` as a linear functional. -/
noncomputable def sigLin (θ : ℝ) : Pt →ₗ[ℝ] ℝ :=
  -(Real.cos θ • LinearMap.fst ℝ ℝ ℝ + Real.sin θ • LinearMap.snd ℝ ℝ ℝ)

theorem sigLin_apply (θ : ℝ) (u : Pt) : sigLin θ u = sig θ u := by
  simp [sigLin, sig]

theorem convex_cone (θ : ℝ) : Convex ℝ (cone θ) := by
  intro x hx y hy a b ha hb hab
  simp only [cone, mem_ofPred_eq] at hx hy ⊢
  rw [sig_add, tau_add, sig_smul, sig_smul, tau_smul, tau_smul]
  rw [abs_le] at hx hy ⊢
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left hx2 ha, mul_le_mul_of_nonneg_left hy2 hb]

theorem neg_three_le_sig {θ : ℝ} {u : Pt} (hu : u ∈ cone θ) : -3 ≤ sig θ u := by
  have := (abs_nonneg (tau θ u)).trans hu
  linarith

/-- The middle strip of the cone lies in the unit disk. -/
theorem qf_le_one_of_mem_cone {θ : ℝ} {u : Pt} (hu : u ∈ cone θ) (hs : |sig θ u| ≤ 1 / 2) :
    qf u ≤ 1 := by
  rw [← sig_sq_add_tau_sq θ u]
  have h1 := abs_le.mp hs
  have h2 := abs_le.mp (show |tau θ u| ≤ (sig θ u + 3) / 5 from hu)
  nlinarith

/-- The sector is bounded. -/
theorem qf_le_of_mem_sector {θ : ℝ} {u : Pt} (hu : u ∈ sector θ) : qf u ≤ 4 ^ 2 := by
  rw [← sig_sq_add_tau_sq θ u]
  have h0 := neg_three_le_sig hu.1
  have h1 := hu.2
  have h2 := abs_le.mp (show |tau θ u| ≤ (sig θ u + 3) / 5 from hu.1)
  nlinarith

/-- The finite set of directions. -/
def dirs : Finset ℤ := Finset.Icc (-16) 16

/-- The angle of the `j`-th direction. -/
noncomputable def ang (j : ℤ) : ℝ := j * Real.pi / 16

/-- **Covering the annulus**: the sectors in the directions `jπ/16`, `|j| ≤ 16`, cover the annulus
between radii `1` and `2`. -/
theorem exists_sector {u : Pt} (h1 : 1 < qf u) (h2 : qf u ≤ 2 ^ 2) :
    ∃ j ∈ dirs, u ∈ sector (ang j) := by
  set z : ℂ := ⟨u.1, u.2⟩ with hz
  have hu0 : z ≠ 0 := by
    intro h
    have e1 : u.1 = 0 := by simpa [hz] using congrArg Complex.re h
    have e2 : u.2 = 0 := by simpa [hz] using congrArg Complex.im h
    simp [qf, e1, e2] at h1
    linarith
  have hnorm : ‖z‖ ^ 2 = qf u := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [hz, qf]; ring
  have hn0 : 0 ≤ ‖z‖ := norm_nonneg _
  have hn1 : 1 < ‖z‖ := by nlinarith
  have hn2 : ‖z‖ ≤ 2 := by nlinarith
  set α := Complex.arg z with hα
  have hcos : u.1 = ‖z‖ * Real.cos α := by
    rw [hα, Complex.cos_arg hu0]; field_simp; rfl
  have hsin : u.2 = ‖z‖ * Real.sin α := by
    rw [hα, Complex.sin_arg]; field_simp; rfl
  set j : ℤ := round (α * 16 / Real.pi) with hj
  have hpi := Real.pi_pos
  have hround := abs_sub_round (α * 16 / Real.pi)
  rw [← hj] at hround
  have hαlo := Complex.neg_pi_lt_arg z
  have hαhi := Complex.arg_le_pi z
  rw [← hα] at hαlo hαhi
  have hx : |α - ang j| ≤ Real.pi / 32 := by
    have e : α - ang j = (Real.pi / 16) * (α * 16 / Real.pi - j) := by
      simp only [ang]; field_simp
    rw [e, abs_mul, abs_of_pos (by positivity)]
    calc Real.pi / 16 * |α * 16 / Real.pi - j| ≤ Real.pi / 16 * (1 / 2) := by gcongr
      _ = Real.pi / 32 := by ring
  refine ⟨j, ?_, ?_⟩
  · have hb : |(j : ℝ)| ≤ 33 / 2 := by
      have hy : |α * 16 / Real.pi| ≤ 16 := by
        rw [abs_le]; constructor
        · rw [le_div_iff₀ hpi]; linarith
        · rw [div_le_iff₀ hpi]; linarith
      have := abs_sub_abs_le_abs_sub (j : ℝ) (α * 16 / Real.pi)
      rw [abs_sub_comm] at this
      linarith
    have hj1 : j ≤ 16 := by
      have : (j : ℝ) < 17 := by linarith [(abs_le.mp hb).2]
      have : j < 17 := by exact_mod_cast this
      omega
    have hj2 : -16 ≤ j := by
      have : (-17 : ℝ) < j := by linarith [(abs_le.mp hb).1]
      have : (-17 : ℤ) < j := by exact_mod_cast this
      omega
    simp only [dirs, Finset.mem_Icc]
    exact ⟨hj2, hj1⟩
  · set x := α - ang j with hxdef
    have hsig : sig (ang j) u = -(‖z‖ * Real.cos x) := by
      rw [hxdef, Real.cos_sub, sig, hcos, hsin]; ring
    have htau : tau (ang j) u = ‖z‖ * Real.sin x := by
      rw [hxdef, Real.sin_sub, tau, hcos, hsin]; ring
    have hpi' : Real.pi < 3.15 := Real.pi_lt_d2
    have hxs : |x| ≤ 1 / 10 := by linarith
    have hx2 : x ^ 2 ≤ 1 / 100 := by
      have := sq_abs x
      nlinarith [abs_nonneg x]
    have hc := Real.one_sub_sq_div_two_le_cos (x := x)
    have hc1 := Real.cos_le_one x
    have hs := (Real.abs_sin_le_abs (x := x)).trans hxs
    refine ⟨?_, ?_⟩
    · simp only [cone, mem_ofPred_eq]
      rw [hsig, htau, abs_mul, abs_of_nonneg hn0]
      nlinarith [abs_nonneg (Real.sin x)]
    · rw [hsig]
      nlinarith

/-! ### The strip estimate in cones (finitary part) -/

/-- The normalized coordinates `u = L⁻¹((z - p)/r - c)` as an affine map. -/
noncomputable def uMap (L : Pt ≃ₗ[ℝ] Pt) (c p : Pt) (r : ℝ) : Pt →ᵃ[ℝ] Pt where
  toFun z := L.symm (r⁻¹ • (z - p) - c)
  linear := L.symm.toLinearMap ∘ₗ (r⁻¹ • LinearMap.id)
  map_vadd' z v := by
    simp only [vadd_eq_add, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.smul_apply, LinearMap.id_coe, id_eq]
    rw [← map_add]
    congr 1
    rw [add_sub_assoc, smul_sub, smul_add, smul_sub]
    abel

theorem uMap_apply (L : Pt ≃ₗ[ℝ] Pt) (c p : Pt) (r : ℝ) (z : Pt) :
    uMap L c p r z = L.symm (r⁻¹ • (z - p) - c) := rfl

open scoped Classical

/-- The conclusion of Lemma 11, second assertion (`strip_gap`), for the constant `A`. -/
def StripBound (k M A : ℕ) : Prop :=
  ∀ P : Finset Pt, InF k M P → ∀ s : Pt →ᵃ[ℝ] ℝ,
      (∀ p ∈ P, -3 ≤ s p) →
      (P.filter (fun p => s p < -1/2)).card ≤ (P.filter (fun p => 1/2 < s p)).card →
      (P.filter (fun p => s p < -1/2)).card ≤
        A * (1 + (P.filter (fun p => |s p| ≤ 1/2)).card)

/-- Lemma 11 applied to the island cut out by one cone. -/
theorem cone_bound {k M A : ℕ} (hA : StripBound k M A) {P : Finset Pt} (hP : InF k M P)
    (f : Pt →ᵃ[ℝ] Pt) (θ : ℝ)
    (hgap : (P.filter (fun z => f z ∈ sector θ)).card ≤
      (P.filter (fun z => f z ∈ cone θ ∧ 1 / 2 < sig θ (f z))).card) :
    (P.filter (fun z => f z ∈ sector θ)).card ≤
      A * (1 + (P.filter (fun z => qf (f z) ≤ 1 ^ 2)).card) := by
  set W := P.filter (fun z => z ∈ f ⁻¹' cone θ) with hWdef
  have hW : InF k M W :=
    hP.island ((isIsland_self P).inter_convex ((convex_cone θ).affine_preimage f))
  set s : Pt →ᵃ[ℝ] ℝ := (sigLin θ).toAffineMap.comp f with hsdef
  have hs : ∀ z, s z = sig θ (f z) := fun z => sigLin_apply θ (f z)
  have e1 : W.filter (fun z => s z < -1/2) = P.filter (fun z => f z ∈ sector θ) := by
    ext z
    simp only [hWdef, Finset.mem_filter, hs, mem_preimage]
    simp only [sector, mem_ofPred_eq]
    tauto
  have e2 : W.filter (fun z => 1/2 < s z) =
      P.filter (fun z => f z ∈ cone θ ∧ 1 / 2 < sig θ (f z)) := by
    ext z
    simp only [hWdef, Finset.mem_filter, hs, mem_preimage]
    tauto
  have e3 : (W.filter (fun z => |s z| ≤ 1/2)).card ≤
      (P.filter (fun z => qf (f z) ≤ 1 ^ 2)).card := by
    refine Finset.card_le_card fun z hz => ?_
    simp only [hWdef, Finset.mem_filter, hs, mem_preimage] at hz ⊢
    exact ⟨hz.1.1, by rw [one_pow]; exact qf_le_one_of_mem_cone hz.1.2 hz.2⟩
  have key := hA W hW s (fun z hz => by
      rw [hs]; exact neg_three_le_sig (Finset.mem_filter.mp hz).2) (by rw [e1, e2]; exact hgap)
  rw [e1] at key
  exact key.trans (by gcongr)

/-- Adding the cone bounds over all directions: the doubling inequality for one ellipse. -/
theorem doubling_bound {k M A : ℕ} (hA : StripBound k M A) {P : Finset Pt} (hP : InF k M P)
    (f : Pt →ᵃ[ℝ] Pt)
    (hgap : ∀ j ∈ dirs, (P.filter (fun z => f z ∈ sector (ang j))).card ≤
      (P.filter (fun z => f z ∈ cone (ang j) ∧ 1 / 2 < sig (ang j) (f z))).card) :
    (P.filter (fun z => qf (f z) ≤ 2 ^ 2)).card ≤
      (1 + dirs.card * A) * (1 + (P.filter (fun z => qf (f z) ≤ 1 ^ 2)).card) := by
  set N := (P.filter (fun z => qf (f z) ≤ 1 ^ 2)).card with hN
  have hsub : P.filter (fun z => qf (f z) ≤ 2 ^ 2) ⊆ P.filter (fun z => qf (f z) ≤ 1 ^ 2) ∪
      dirs.biUnion (fun j => P.filter (fun z => f z ∈ sector (ang j))) := by
    intro z hz
    rw [Finset.mem_filter] at hz
    rw [Finset.mem_union]
    by_cases h1 : qf (f z) ≤ 1 ^ 2
    · exact Or.inl (Finset.mem_filter.mpr ⟨hz.1, h1⟩)
    · right
      obtain ⟨j, hj, hjs⟩ := exists_sector (by rw [one_pow] at h1; linarith) hz.2
      exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hz.1, hjs⟩⟩
  calc (P.filter (fun z => qf (f z) ≤ 2 ^ 2)).card
      ≤ N + (dirs.biUnion (fun j => P.filter (fun z => f z ∈ sector (ang j)))).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    _ ≤ N + ∑ j ∈ dirs, (P.filter (fun z => f z ∈ sector (ang j))).card := by
        gcongr; exact Finset.card_biUnion_le
    _ ≤ N + ∑ j ∈ dirs, A * (1 + N) := by
        gcongr with j hj
        exact cone_bound hA hP f (ang j) (hgap j hj)
    _ ≤ (1 + dirs.card * A) * (1 + N) := by
        rw [Finset.sum_const, smul_eq_mul]
        nlinarith

/-! ### Counting measures of finite sets -/

/-- The counting measure of a finite set (multiplicity `1` on its points). -/
noncomputable def ofFinset (Q : Finset Pt) : CountingMeasure where
  mult w := if w ∈ Q then 1 else 0
  locFin s _ := Q.finite_toSet.subset fun w hw => by
    by_contra h
    have h' : w ∉ Q := fun hq => h hq
    exact hw.2 (by simp [h'])

theorem mass_ofFinset (Q : Finset Pt) (s : Set Pt) :
    (ofFinset Q).mass s = (Q.filter (· ∈ s)).card := by
  unfold CountingMeasure.mass
  rw [finsum_mem_eq_sum_of_inter_support_eq _ (t := Q.filter (· ∈ s)), Finset.card_eq_sum_ones]
  · refine Finset.sum_congr rfl fun w hw => ?_
    simp [ofFinset, (Finset.mem_filter.mp hw).1]
  · ext w
    simp only [ofFinset, mem_inter_iff, Function.mem_support, ne_eq, ite_eq_right_iff,
      Classical.not_imp, Finset.coe_filter, mem_ofPred_eq]
    tauto

/-- The rescaled counting measure `∑_{z ∈ Q} δ_{(z - p)/r}`. -/
noncomputable def resc (Q : Finset Pt) (p : Pt) (r : ℝ) : CountingMeasure :=
  ofFinset (Q.image (fun z => r⁻¹ • (z - p)))

theorem mass_resc (Q : Finset Pt) (p : Pt) {r : ℝ} (hr : r ≠ 0) (s : Set Pt) :
    (resc Q p r).mass s = (Q.filter (fun z => r⁻¹ • (z - p) ∈ s)).card := by
  rw [resc, mass_ofFinset, Finset.filter_image, Finset.card_image_of_injective]
  intro a b h
  have := smul_right_injective Pt (inv_ne_zero hr) h
  simpa using this

theorem mass_resc_ellipse (Q : Finset Pt) (p : Pt) {r : ℝ} (hr : r ≠ 0) (L : Pt ≃ₗ[ℝ] Pt)
    (c : Pt) (ρ : ℝ) :
    (resc Q p r).mass (ellipse L c ρ) = (Q.filter (fun z => qf (uMap L c p r z) ≤ ρ ^ 2)).card := by
  rw [mass_resc Q p hr]
  congr 1
  refine Finset.filter_congr fun z _ => ?_
  rw [mem_ellipse_iff, uMap_apply]

theorem qf_inv_smul_le_iff {r : ℝ} (hr : 0 < r) (v : Pt) (ρ : ℝ) :
    qf (r⁻¹ • v) ≤ ρ ^ 2 ↔ qf v ≤ (r * ρ) ^ 2 := by
  rw [qf_smul, inv_pow, inv_mul_le_iff₀ (by positivity), mul_pow]

theorem mass_resc_disk (Q : Finset Pt) (p : Pt) {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    (resc Q p r).mass (disk ρ) = (Q.filter (fun z => qf (z - p) ≤ (r * ρ) ^ 2)).card := by
  rw [disk, mass_resc_ellipse Q p hr.ne']
  congr 1
  refine Finset.filter_congr fun z _ => ?_
  rw [uMap_apply, LinearEquiv.refl_symm, LinearEquiv.refl_apply, sub_zero,
    qf_inv_smul_le_iff hr]

theorem mass_resc_le (Q : Finset Pt) (p : Pt) {r : ℝ} (hr : r ≠ 0) (s : Set Pt) :
    (resc Q p r).mass s ≤ Q.card := by
  rw [mass_resc Q p hr]
  exact Finset.card_filter_le _ _

/-! ### Normalisation by the `T`-th nearest point -/

/-- The radius `r` of the `T`-th nearest point of `Q` to `p` (Euclidean distance, ties counted
separately): fewer than `T` points within `r/2`, at least `T` within `r`, and `r` is minimal. -/
theorem exists_radius_finset (Q : Finset Pt) (p : Pt) {T : ℕ} (hT : 2 ≤ T) (hQ : T ≤ Q.card) :
    ∃ r > 0, (Q.filter (fun z => qf (z - p) ≤ (r / 2) ^ 2)).card < T ∧
      T ≤ (Q.filter (fun z => qf (z - p) ≤ r ^ 2)).card ∧
      ∀ ε > 0, T ≤ (Q.filter (fun z => qf (z - p) ≤ ε ^ 2)).card → r ≤ ε := by
  have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
  set V := (Q.image (fun z => qf (z - p))).filter
    (fun v => T ≤ (Q.filter (fun z => qf (z - p) ≤ v)).card) with hV
  have hVne : V.Nonempty := by
    set vm := (Q.image (fun z => qf (z - p))).max' (hQne.image _)
    refine ⟨vm, Finset.mem_filter.mpr ⟨Finset.max'_mem _ _, ?_⟩⟩
    rw [Finset.filter_true_of_mem fun z hz =>
      Finset.le_max' _ _ (Finset.mem_image_of_mem (fun z => qf (z - p)) hz)]
    exact hQ
  set v₀ := V.min' hVne
  have hkey : ∀ v, T ≤ (Q.filter (fun z => qf (z - p) ≤ v)).card → v₀ ≤ v := by
    intro v hv
    set F := Q.filter (fun z => qf (z - p) ≤ v) with hF
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    set v' := (F.image (fun z => qf (z - p))).max' (hFne.image _)
    obtain ⟨z₀, hz₀, hz₀v⟩ := Finset.mem_image.mp (Finset.max'_mem (F.image (fun z => qf (z - p)))
      (hFne.image _))
    have hv'v : v' ≤ v := by
      calc v' = qf (z₀ - p) := hz₀v.symm
        _ ≤ v := (Finset.mem_filter.mp hz₀).2
    have hcnt : F.card ≤ (Q.filter (fun z => qf (z - p) ≤ v')).card := by
      refine Finset.card_le_card fun z hz => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hz).1,
          Finset.le_max' _ _ (Finset.mem_image_of_mem (fun z => qf (z - p)) hz)⟩
    have hv'V : v' ∈ V := by
      refine Finset.mem_filter.mpr ⟨?_, by omega⟩
      exact Finset.mem_image.mpr ⟨z₀, (Finset.mem_filter.mp hz₀).1, hz₀v⟩
    exact (Finset.min'_le V v' hv'V).trans hv'v
  have hv₀V : v₀ ∈ V := Finset.min'_mem V hVne
  have hTv₀ : T ≤ (Q.filter (fun z => qf (z - p) ≤ v₀)).card := (Finset.mem_filter.mp hv₀V).2
  have hv₀pos : 0 < v₀ := by
    by_contra hneg
    push Not at hneg
    have : (Q.filter (fun z => qf (z - p) ≤ v₀)).card ≤ 1 := by
      calc (Q.filter (fun z => qf (z - p) ≤ v₀)).card ≤ ({p} : Finset Pt).card := by
            refine Finset.card_le_card fun z hz => ?_
            have h := (Finset.mem_filter.mp hz).2
            have : z - p = 0 := by
              by_contra hne
              have := qf_pos hne
              linarith
            simp [sub_eq_zero.mp this]
        _ = 1 := Finset.card_singleton p
    omega
  refine ⟨Real.sqrt v₀, Real.sqrt_pos.mpr hv₀pos, ?_, ?_, ?_⟩
  · have e : (Real.sqrt v₀ / 2) ^ 2 = v₀ / 4 := by
      rw [div_pow, Real.sq_sqrt hv₀pos.le]; ring
    rw [e]
    by_contra h
    push Not at h
    have := hkey _ h
    linarith
  · rwa [Real.sq_sqrt hv₀pos.le]
  · intro ε hε h
    calc Real.sqrt v₀ ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt (hkey _ h)
      _ = ε := Real.sqrt_sq hε.le

/-! ### Asymptotics: positive fractions in open sets, `o(n)` near an atomless point -/

theorem qf_le_of_dist_lt {z p : Pt} {ε : ℝ} (h : dist z p < ε / 2) : qf (z - p) ≤ ε ^ 2 := by
  rw [dist_eq_norm] at h
  have h1 : |(z - p).1| < ε / 2 := by
    have := norm_fst_le (z - p); rw [Real.norm_eq_abs] at this; linarith
  have h2 : |(z - p).2| < ε / 2 := by
    have := norm_snd_le (z - p); rw [Real.norm_eq_abs] at this; linarith
  have h0 : 0 ≤ ‖z - p‖ := norm_nonneg _
  unfold qf
  have e1 := sq_abs (z - p).1
  have e2 := sq_abs (z - p).2
  nlinarith [abs_nonneg (z - p).1, abs_nonneg (z - p).2]

/-- Every disk about a support point eventually contains at least `T` points. -/
theorem eventually_many_near {P : ℕ → Finset Pt} {hP : ∀ n, (P n).Nonempty}
    {μ : ProbabilityMeasure Pt}
    (hlim : Tendsto (fun n => empiricalPM id (P n) (hP n)) atTop (𝓝 μ))
    (hcard : Tendsto (fun n => (P n).card) atTop atTop) {p : Pt}
    (hp : InSupport (μ : Measure Pt) p) (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, T ≤ ((P n).filter (fun z => qf (z - p) ≤ ε ^ 2)).card := by
  set m := ((μ : Measure Pt) (Metric.ball p (ε / 2))).toReal with hm
  have hm0 : 0 < m := ENNReal.toReal_pos (hp _ (by positivity)).ne' (measure_ne_top _ _)
  have h1 := eventually_lt_countIn_of_isOpen (f := fun _ => id) hlim Metric.isOpen_ball
    (show m / 2 < m by linarith)
  have h2 := hcard.eventually_ge_atTop ⌈2 * T / m⌉₊
  filter_upwards [h1, h2] with n hn1 hn2
  have h3 : (2 * T / m : ℝ) ≤ (P n).card := (Nat.le_ceil _).trans (by exact_mod_cast hn2)
  have h4 : (T : ℝ) ≤ m / 2 * (P n).card := by
    rw [div_le_iff₀ hm0] at h3; linarith
  have h5 : countIn id (P n) (Metric.ball p (ε / 2)) ≤
      ((P n).filter (fun z => qf (z - p) ≤ ε ^ 2)).card :=
    Finset.card_le_card fun z hz => by
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, qf_le_of_dist_lt (Metric.mem_ball.mp hz.2)⟩
  have : (T : ℝ) < countIn id (P n) (Metric.ball p (ε / 2)) := by
    have := hn1; linarith
  exact_mod_cast (show (T : ℝ) ≤ ((P n).filter (fun z => qf (z - p) ≤ ε ^ 2)).card by
    exact this.le.trans (by exact_mod_cast h5))

/-- A crude operator-norm bound for linear maps of the plane (sup norm). -/
theorem norm_linear_le (L : Pt →ₗ[ℝ] Pt) (v : Pt) :
    ‖L v‖ ≤ (‖L ((1 : ℝ), (0 : ℝ))‖ + ‖L ((0 : ℝ), (1 : ℝ))‖) * ‖v‖ := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have h1 : |v.1| ≤ ‖v‖ := by have := norm_fst_le v; rwa [Real.norm_eq_abs] at this
  have h2 : |v.2| ≤ ‖v‖ := by have := norm_snd_le v; rwa [Real.norm_eq_abs] at this
  calc ‖L v‖ = ‖v.1 • L ((1 : ℝ), (0 : ℝ)) + v.2 • L ((0 : ℝ), (1 : ℝ))‖ := by
        conv_lhs => rw [hv]
        rw [map_add, map_smul, map_smul]
    _ ≤ |v.1| * ‖L ((1 : ℝ), (0 : ℝ))‖ + |v.2| * ‖L ((0 : ℝ), (1 : ℝ))‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖v‖ * ‖L ((1 : ℝ), (0 : ℝ))‖ + ‖v‖ * ‖L ((0 : ℝ), (1 : ℝ))‖ := by gcongr
    _ = _ := by ring

open scoped ENNReal in
/-- **Main asymptotic estimate.** In each fixed cone, eventually `N₋ ≤ N₊`: the part `s < -1/2`
shrinks to `p`, where `μ` has no atom, while the part `s > 1/2` eventually contains a fixed open
set of positive `μ`-mass. -/
theorem eventually_gap {P : ℕ → Finset Pt} {hP : ∀ n, (P n).Nonempty}
    {μ : ProbabilityMeasure Pt}
    (hlim : Tendsto (fun n => empiricalPM id (P n) (hP n)) atTop (𝓝 μ))
    {p : Pt} {ρ : ℝ} (hρ : 0 < ρ)
    (hsupp : ∀ q ∈ Metric.ball p ρ, InSupport (μ : Measure Pt) q)
    (hatom : (μ : Measure Pt) {p} = 0)
    {r : ℕ → ℝ} (hrpos : ∀ n, 0 < r n) (hr0 : ∀ ε > 0, ∀ᶠ n in atTop, r n ≤ ε)
    (L : Pt ≃ₗ[ℝ] Pt) (c : Pt) (θ : ℝ) :
    ∀ᶠ n in atTop, ((P n).filter (fun z => uMap L c p (r n) z ∈ sector θ)).card ≤
      ((P n).filter (fun z => uMap L c p (r n) z ∈ cone θ ∧
        1 / 2 < sig θ (uMap L c p (r n) z))).card := by
  -- the open set `G`: a fixed open cone at `p`, away from `p`
  set cL := ‖L ((1 : ℝ), (0 : ℝ))‖ + ‖L ((0 : ℝ), (1 : ℝ))‖ with hcL
  have hcL0 : 0 ≤ cL := by positivity
  set d := ρ / (4 * (cL + 1)) with hd
  have hd0 : 0 < d := by positivity
  set g : Pt → Pt := fun z => L.symm (z - p) with hg
  have hgc : Continuous g :=
    (continuous_linearEquiv L.symm).comp (continuous_id.sub continuous_const)
  have hsigc : Continuous (sig θ) := by unfold sig; fun_prop
  have htauc : Continuous (tau θ) := by unfold tau; fun_prop
  obtain ⟨G, hG⟩ : ∃ G : Set Pt, G = {z | d < sig θ (g z) ∧ 6 * |tau θ (g z)| < sig θ (g z)} :=
    ⟨_, rfl⟩
  have hGo : IsOpen G := hG ▸
    (isOpen_lt continuous_const (hsigc.comp hgc)).inter
      (isOpen_lt (continuous_const.mul (htauc.comp hgc).abs) (hsigc.comp hgc))
  set v₀ : Pt := (-(2 * d) * Real.cos θ, -(2 * d) * Real.sin θ) with hv₀
  set q : Pt := p + L v₀ with hq
  have hqG : q ∈ G := by
    have hgq : g q = v₀ := by simp [hg, hq]
    have hs : sig θ v₀ = 2 * d := by
      simp only [hv₀, sig]
      linear_combination (2 * d) * Real.sin_sq_add_cos_sq θ
    have ht : tau θ v₀ = 0 := by simp only [hv₀, tau]; ring
    rw [hG]
    show d < sig θ (g q) ∧ 6 * |tau θ (g q)| < sig θ (g q)
    rw [hgq, hs, ht, abs_zero, mul_zero]
    constructor <;> linarith
  have hqball : q ∈ Metric.ball p ρ := by
    rw [Metric.mem_ball, dist_eq_norm, hq, add_sub_cancel_left]
    have h1 := norm_linear_le L.toLinearMap v₀
    have h2 : ‖v₀‖ ≤ 2 * d := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      have hc := Real.abs_cos_le_one θ
      have hs := Real.abs_sin_le_one θ
      refine max_le ?_ ?_
      · rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * d)]
        nlinarith
      · rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * d)]
        nlinarith
    calc ‖L v₀‖ ≤ cL * ‖v₀‖ := h1
      _ ≤ cL * (2 * d) := by gcongr
      _ < ρ := by
        rw [hd]
        have : cL * (2 * (ρ / (4 * (cL + 1)))) = ρ * cL / (2 * (cL + 1)) := by
          field_simp; ring
        rw [this, div_lt_iff₀ (by positivity)]
        nlinarith
  have hGpos : 0 < (μ : Measure Pt) G := by
    obtain ⟨ε, hε, hεG⟩ := Metric.isOpen_iff.mp hGo q hqG
    exact (hsupp q hqball ε hε).trans_le (measure_mono hεG)
  set m := ((μ : Measure Pt) G).toReal with hm
  have hm0 : 0 < m := ENNReal.toReal_pos hGpos.ne' (measure_ne_top _ _)
  -- a closed disk about `p` of small mass
  obtain ⟨δ, hδ, hδm⟩ : ∃ δ > 0, ((μ : Measure Pt) (Metric.closedBall p δ)).toReal < m / 2 := by
    have ht := tendsto_measure_cthickening_of_isClosed (μ := (μ : Measure Pt)) (s := {p})
      ⟨1, one_pos, measure_ne_top _ _⟩ isClosed_singleton
    rw [hatom] at ht
    have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ENNReal.ofReal (m / 2) from
      ENNReal.ofReal_pos.mpr (by positivity)))
    obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨ε / 2, by positivity, ?_⟩
    have := hεb (show dist (ε / 2) 0 < ε by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
    rw [Metric.cthickening_singleton _ (by positivity)] at this
    exact ENNReal.toReal_lt_of_lt_ofReal this
  -- the sector is bounded on the scale `r n`
  obtain ⟨R0, hR0⟩ := (isBounded_ellipse L c 4).subset_closedBall 0
  set a := sig θ (L.symm c) with ha
  set b := tau θ (L.symm c) with hb
  have h1 := hr0 (δ / (|R0| + 1)) (by positivity)
  have h2 := hr0 (d / (30 * (|a| + |b| + 1))) (by positivity)
  have h3 := eventually_countIn_lt_of_isClosed (f := fun _ => id) hlim Metric.isClosed_closedBall
    hδm
  have h4 := eventually_lt_countIn_of_isOpen (f := fun _ => id) hlim hGo
    (show m / 2 < m by linarith)
  filter_upwards [h1, h2, h3, h4] with n hn1 hn2 hn3 hn4
  have hr := hrpos n
  have hA : ((P n).filter (fun z => uMap L c p (r n) z ∈ sector θ)).card ≤
      countIn id (P n) (Metric.closedBall p δ) := by
    refine Finset.card_le_card fun z hz => ?_
    rw [Finset.mem_filter] at hz ⊢
    refine ⟨hz.1, ?_⟩
    have hw : (r n)⁻¹ • (z - p) ∈ ellipse L c 4 :=
      mem_ellipse_iff.mpr (qf_le_of_mem_sector hz.2)
    have hn := mem_closedBall_zero_iff.mp (hR0 hw)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_le_iff₀ hr] at hn
    rw [id, Metric.mem_closedBall, dist_eq_norm]
    have : r n * R0 ≤ δ := by
      calc r n * R0 ≤ r n * (|R0| + 1) := by gcongr; linarith [le_abs_self R0]
        _ ≤ δ / (|R0| + 1) * (|R0| + 1) := by gcongr
        _ = δ := div_mul_cancel₀ _ (by positivity)
    linarith
  have hB : countIn id (P n) G ≤ ((P n).filter (fun z => uMap L c p (r n) z ∈ cone θ ∧
        1 / 2 < sig θ (uMap L c p (r n) z))).card := by
    refine Finset.card_le_card fun z hz => ?_
    have hz' := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨hz'.1, ?_⟩
    have hzG := hz'.2
    rw [hG] at hzG
    obtain ⟨hS, hU⟩ : d < sig θ (g z) ∧ 6 * |tau θ (g z)| < sig θ (g z) := hzG
    have hu : uMap L c p (r n) z = (r n)⁻¹ • g z - L.symm c := by
      simp [uMap_apply, hg, map_sub, map_smul]
    have hsu : sig θ (uMap L c p (r n) z) = (r n)⁻¹ * sig θ (g z) - a := by
      rw [hu, sig_sub, sig_smul]
    have htu : tau θ (uMap L c p (r n) z) = (r n)⁻¹ * tau θ (g z) - b := by
      rw [hu, tau_sub, tau_smul]
    set ι := (r n)⁻¹ with hιdef
    have hι : 0 < ι := inv_pos.mpr hr
    have hιd : 30 * (|a| + |b| + 1) ≤ ι * d := by
      rw [le_div_iff₀ (by positivity)] at hn2
      calc 30 * (|a| + |b| + 1) = ι * (r n * (30 * (|a| + |b| + 1))) := by
            rw [hιdef, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
        _ ≤ ι * d := by gcongr
    have hιS : ι * d ≤ ι * sig θ (g z) := by gcongr
    have hιU : 6 * (ι * |tau θ (g z)|) < ι * sig θ (g z) := by nlinarith
    have habs : |ι * tau θ (g z) - b| ≤ ι * |tau θ (g z)| + |b| := by
      calc |ι * tau θ (g z) - b| ≤ |ι * tau θ (g z)| + |b| := abs_sub _ _
        _ = ι * |tau θ (g z)| + |b| := by rw [abs_mul, abs_of_pos hι]
    have e1 := le_abs_self a
    have e2 := neg_abs_le a
    have e3 := abs_nonneg b
    refine ⟨?_, ?_⟩
    · show |tau θ _| ≤ (sig θ _ + 3) / 5
      rw [hsu, htu]
      linarith
    · rw [hsu]
      linarith
  have hlt : (countIn id (P n) (Metric.closedBall p δ) : ℝ) < countIn id (P n) G := by
    linarith
  have hlt' : countIn id (P n) (Metric.closedBall p δ) < countIn id (P n) G := by
    exact_mod_cast hlt
  omega

/-! ### Passing to a counting measure -/

theorem eventuallyDoubling_radius {ξ : ℕ → CountingMeasure} {D : ℕ}
    (hD : CountingMeasure.EventuallyDoubling ξ D) (A : Pt ≃ₗ[ℝ] Pt) (c : Pt) {r : ℝ}
    (hr : 0 < r) :
    ∀ᶠ n in atTop, (ξ n).mass (ellipse A c (2 * r)) ≤ D * (1 + (ξ n).mass (ellipse A c r)) := by
  have := hD ((LinearEquiv.smulOfNeZero ℝ Pt r hr.ne').trans A) c
  simpa only [ellipse_scale A c hr, mul_one, mul_comm r 2] using this

theorem closedBall_subset_disk {R : ℝ} {i : ℕ} (hi : 4 * (|R| + 1) < 2 ^ i) :
    Metric.closedBall (0 : Pt) R ⊆ disk (2 ^ i * (1 / 2)) := by
  intro x hx
  rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hx
  have hR := le_abs_self R
  have h1 : |x.1| ≤ |R| + 1 := by linarith [(le_max_left _ _).trans hx]
  have h2 : |x.2| ≤ |R| + 1 := by linarith [(le_max_right _ _).trans hx]
  have h1' := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h2' := pow_le_pow_left₀ (abs_nonneg _) h2 2
  have h3 : 2 * (|R| + 1) ≤ 2 ^ i * (1 / 2) := by linarith
  have h3' := pow_le_pow_left₀ (by positivity) h3 2
  rw [mem_disk, qf, ← sq_abs x.1, ← sq_abs x.2]
  nlinarith

end EllipseMeasure

open EllipseMeasure

/-- **Proposition 14** (ellipse measure). If `𝓕_{k,M}` contains arbitrarily large sets, there
are a constant `D` and an infinite locally finite counting measure `ξ` on `ℝ²` such that
`ξ(2E) ≤ D (1 + ξ(E))` for every ellipse `E`. -/
theorem ellipse_measure {k M : ℕ} (hk : 4 ≤ k) (hM : 1 ≤ M)
    (hunb : ∀ N : ℕ, ∃ P : Finset Pt, InF k M P ∧ N ≤ P.card) :
    ∃ (D : ℕ) (ξ : CountingMeasure), ξ.IsInfinite ∧ ξ.Doubling D := by
  obtain ⟨A, hA1, hA⟩ := strip_gap hk hM
  have hA' : StripBound k M A := hA
  obtain ⟨S, -, μ, -, hlim, hline, hint⟩ := interior_support hk hM hunb
  set D := 1 + dirs.card * A with hD
  set T := D + 1 with hT
  have hdirs : dirs.card = 33 := by rfl
  have hT2 : 2 ≤ T := by rw [hT, hD, hdirs]; omega
  obtain ⟨p, hp⟩ := hint
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have hsupp : ∀ q ∈ Metric.ball p ρ, InSupport (μ : Measure Pt) q := fun q hq => hball hq
  have hatom : (μ : Measure Pt) {p} = 0 := by
    refine measure_mono_null (t := {z : Pt | 1 * z.1 + 0 * z.2 = p.1}) ?_
      (hline _ ⟨1, 0, p.1, by simp, rfl⟩)
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    simp
  -- the radii `r n` of the `T`-th nearest point
  have hrad : ∀ n, ∃ r > 0, T ≤ (S.P n).card →
      ((S.P n).filter (fun z => qf (z - p) ≤ (r / 2) ^ 2)).card < T ∧
      T ≤ ((S.P n).filter (fun z => qf (z - p) ≤ r ^ 2)).card ∧
      ∀ ε > 0, T ≤ ((S.P n).filter (fun z => qf (z - p) ≤ ε ^ 2)).card → r ≤ ε := by
    intro n
    by_cases h : T ≤ (S.P n).card
    · obtain ⟨r, hr, h1, h2, h3⟩ := exists_radius_finset (S.P n) p hT2 h
      exact ⟨r, hr, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose r hrpos hrprop using hrad
  have hbig : ∀ᶠ n in atTop, T ≤ (S.P n).card := S.card_tendsto.eventually_ge_atTop T
  have hr0 : ∀ ε > 0, ∀ᶠ n in atTop, r n ≤ ε := fun ε hε => by
    filter_upwards [hbig, eventually_many_near hlim S.card_tendsto
      (hsupp p (Metric.mem_ball_self hρ)) T hε] with n h1 h2
    exact (hrprop n h1).2.2 ε hε h2
  -- the rescaled counting measures
  set ξ : ℕ → CountingMeasure := fun n => resc (S.P n) p (r n) with hξ
  have hED : CountingMeasure.EventuallyDoubling ξ D := by
    intro L c
    have hgap := (Finset.eventually_all dirs).2 fun j _ =>
      eventually_gap hlim hρ hsupp hatom hrpos hr0 L c (ang j)
    filter_upwards [hgap] with n hn
    simp only [hξ]
    rw [mass_resc_ellipse _ _ (hrpos n).ne', mass_resc_ellipse _ _ (hrpos n).ne']
    exact doubling_bound hA' (S.inF n) (uMap L c p (r n)) hn
  -- uniform bounds on compact sets
  have hiter : ∀ i : ℕ, ∀ᶠ n in atTop,
      (ξ n).mass (disk (2 ^ i * (1 / 2))) ≤ CountingMeasure.iterBound D (T - 1) i := by
    intro i
    induction i with
    | zero =>
      filter_upwards [hbig] with n hn
      have := (hrprop n hn).1
      simp only [hξ, CountingMeasure.iterBound, pow_zero, one_mul]
      rw [mass_resc_disk _ _ (hrpos n), show r n * (1 / 2) = r n / 2 by ring]
      omega
    | succ i ih =>
      filter_upwards [ih, eventuallyDoubling_radius hED (LinearEquiv.refl ℝ Pt) 0
        (r := 2 ^ i * (1 / 2)) (by positivity)] with n h1 h2
      rw [show (2 : ℝ) ^ (i + 1) * (1 / 2) = 2 * (2 ^ i * (1 / 2)) by ring]
      simp only [CountingMeasure.iterBound]
      exact h2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left h1 _))
  have hbd : ∀ K : Set Pt, IsCompact K → ∃ B : ℕ, ∀ n, (ξ n).mass K ≤ B := by
    intro K hK
    obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (4 * (|R0| + 1)) (one_lt_two : (1 : ℝ) < 2)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hiter i)
    refine ⟨CountingMeasure.iterBound D (T - 1) i + ∑ m ∈ Finset.range N, (S.P m).card,
      fun n => ?_⟩
    by_cases hn : N ≤ n
    · have h1 := (ξ n).mass_mono (hR0.trans (closedBall_subset_disk hi))
        (isBounded_ellipse _ _ _)
      have h2 := hN n hn
      omega
    · have h1 : (ξ n).mass K ≤ (S.P n).card := mass_resc_le _ _ (hrpos n).ne' _
      have h2 : (S.P n).card ≤ ∑ m ∈ Finset.range N, (S.P m).card :=
        Finset.single_le_sum (f := fun m => (S.P m).card) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
      omega
  -- the vague limit (Lemma 13)
  obtain ⟨φ, η, hφ, hv⟩ := counting_limit_exists ξ hbd
  have hηD : η.Doubling D := counting_limit_doubling hv
    (fun L c => hφ.tendsto_atTop.eventually (hED L c))
  have hT1 : T ≤ η.mass (disk 1) := by
    obtain ⟨n, hn1, hn2⟩ := ((hφ.tendsto_atTop.eventually hbig).and
      (hv.mass_le_of_isCompact (isCompact_ellipse (LinearEquiv.refl ℝ Pt) 0 1))).exists
    have h := (hrprop (φ n) hn1).2.1
    have e : (ξ (φ n)).mass (disk 1) =
        ((S.P (φ n)).filter (fun z => qf (z - p) ≤ r (φ n) ^ 2)).card := by
      simp only [hξ]
      rw [mass_resc_disk _ _ (hrpos _), mul_one]
    have hn2' : (ξ (φ n)).mass (disk 1) ≤ η.mass (disk 1) := hn2
    omega
  refine ⟨D, η, ?_, hηD⟩
  by_contra h
  have := η.mass_le_of_finite hηD (Set.not_infinite.mp h) (disk 1)
  omega

end BLBC
