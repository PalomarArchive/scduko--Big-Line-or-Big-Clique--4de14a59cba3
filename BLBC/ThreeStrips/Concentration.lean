/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import Mathlib

@[expose] public section

/-!
# Proposition 8 (three strips): the concentration inequality for weights on finite triples

Paper reference: §4, proof of Proposition 8, "Weights on finite triples" and "Comparing two
triples".

This file is pure finite real analysis. Atoms of the three limiting height distributions are
replaced by finitely many cluster centers `S₀, S₁, S₂ ⊆ ℝ` with masses `βᵢ`, and the weights
`u(z)` live on the triples `z ∈ S₀ × S₁ × S₂` with sum `0` (so any two entries determine the
third). From `u(z)³ ≤ (β₀(z₀) β₁(z₁) β₂(z₂))²` we get, by the arithmetic–geometric mean
inequality, `m = ∑ u ≤ 1 - (2/3) fᵢ`, and by the Hellinger/Cauchy–Schwarz estimate together with
the sign identity (4.7), `m² - ∑ u² ≤ 12 √(3 (1 - m))`.
-/

open Finset

namespace BLBC

namespace ThreeStrips

/-- The sign identity (4.7): for two triples with zero sum, the comparison signs
`sᵢ = sign(zᵢ - z'ᵢ)` satisfy `s₁s₂ + s₁s₃ + s₂s₃ = -1` if the triples differ, and `0` if not.
("Two distinct triples with sum `0` must differ in both directions.") -/
theorem sign_identity (z z' : Fin 3 → ℝ) (hz : z 0 + z 1 + z 2 = 0)
    (hz' : z' 0 + z' 1 + z' 2 = 0) :
    Real.sign (z 0 - z' 0) * Real.sign (z 1 - z' 1) +
        Real.sign (z 0 - z' 0) * Real.sign (z 2 - z' 2) +
        Real.sign (z 1 - z' 1) * Real.sign (z 2 - z' 2) =
      if z = z' then 0 else -1 := by
  have h3 : z 2 - z' 2 = -((z 0 - z' 0) + (z 1 - z' 1)) := by linarith
  split_ifs with h
  · subst h; simp
  have hne : z 0 - z' 0 ≠ 0 ∨ z 1 - z' 1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply h
    funext i
    fin_cases i <;> simp <;> linarith [hcon.1, hcon.2]
  rw [h3]
  set a := z 0 - z' 0
  set b := z 1 - z' 1
  rcases lt_trichotomy a 0 with ha | ha | ha <;> rcases lt_trichotomy b 0 with hb | hb | hb <;>
    rcases lt_trichotomy (a + b) 0 with hab | hab | hab
  all_goals
    first
    | (exfalso; linarith)
    | (simp only [ha, hb, Real.sign_zero] at hne ⊢; exact absurd rfl (by tauto))
    | (simp [Real.sign_of_neg, Real.sign_of_pos, ha, hb, hab, Real.sign_zero, neg_pos.mpr]; done)
    | (rw [Real.sign_of_neg ha, Real.sign_of_neg hb, Real.sign_of_pos (by linarith)]; norm_num)
    | (rw [Real.sign_of_pos ha, Real.sign_of_pos hb, Real.sign_of_neg (by linarith)]; norm_num)

/-! ### Arithmetic–geometric mean inequalities in polynomial form -/

theorem cube_sum_ge {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27 * (x * y * z) ≤ (x + y + z) ^ 3 := by
  nlinarith [mul_nonneg hx (sq_nonneg (y - z)), mul_nonneg hy (sq_nonneg (z - x)),
    mul_nonneg hz (sq_nonneg (x - y)), mul_nonneg (add_nonneg (add_nonneg hx hy) hz)
      (add_nonneg (add_nonneg (sq_nonneg (x - y)) (sq_nonneg (y - z))) (sq_nonneg (z - x)))]

/-- Three-term AM–GM: `u³ ≤ xyz` implies `3u ≤ x + y + z`. -/
theorem amgm3 {u x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : u ^ 3 ≤ x * y * z) : 3 * u ≤ x + y + z := by
  by_contra hlt
  push Not at hlt
  have h0 : 0 ≤ x + y + z := by positivity
  have h1 : (x + y + z) ^ 3 < (3 * u) ^ 3 := by
    exact pow_lt_pow_left₀ hlt h0 (by norm_num)
  nlinarith [cube_sum_ge hx hy hz]

/-- Four-term AM–GM: `u³ ≤ abc` implies `4u ≤ a + b + 2 √(cu)`. -/
theorem amgm4 {u a b c : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : u ^ 3 ≤ a * b * c) : 4 * u ≤ a + b + 2 * Real.sqrt (c * u) := by
  set s := Real.sqrt (c * u) with hs
  set t := Real.sqrt (a * b) with ht
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = c * u := Real.sq_sqrt (by positivity)
  have ht2 : t ^ 2 = a * b := Real.sq_sqrt (by positivity)
  have hab : 2 * t ≤ a + b := by
    have := Real.sqrt_le_sqrt (show a * b ≤ ((a + b) / 2) ^ 2 by nlinarith [sq_nonneg (a - b)])
    rw [Real.sqrt_sq (by positivity)] at this
    linarith
  -- `u⁴ ≤ t² s²`, hence `u² ≤ t s`
  have h4 : (u ^ 2) ^ 2 ≤ (t * s) ^ 2 := by
    have : u ^ 4 ≤ u * (a * b * c) := by
      have := mul_le_mul_of_nonneg_left h hu
      nlinarith
    calc (u ^ 2) ^ 2 = u ^ 4 := by ring
      _ ≤ u * (a * b * c) := this
      _ = t ^ 2 * s ^ 2 := by rw [ht2, hs2]; ring
      _ = (t * s) ^ 2 := by ring
  have h2 : u ^ 2 ≤ t * s := by
    by_contra hlt
    push Not at hlt
    have h0 : 0 ≤ t * s := by positivity
    nlinarith
  have hts : 2 * u ≤ t + s := by nlinarith [sq_nonneg (t - s)]
  linarith

/-! ### The Hellinger / sign estimate for one pair of coordinates -/

section Pair

variable {ι : Type*}

/-- `∑_{p ∈ D} ν(p) G(p) = ∑_{z ∈ T} u(z) G(q z)` for the pushforward `ν` of `u` under `q`. -/
theorem sum_push (T : Finset ι) (D : Finset (ℝ × ℝ)) (q : ι → ℝ × ℝ) (hq : ∀ z ∈ T, q z ∈ D)
    (u : ι → ℝ) (G : ℝ × ℝ → ℝ) :
    ∑ p ∈ D, (∑ z ∈ T with q z = p, u z) * G p = ∑ z ∈ T, u z * G (q z) := by
  rw [← Finset.sum_fiberwise_of_maps_to hq (fun z => u z * G (q z))]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun z hz => ?_)
  rw [(Finset.mem_filter.mp hz).2]

/-- The bilinear form `I(φ, ψ) = ∑_{p, p'} φ(p) ψ(p') sign(p₁ - p'₁) sign(p₂ - p'₂)`. -/
noncomputable def signForm (D : Finset (ℝ × ℝ)) (φ ψ : ℝ × ℝ → ℝ) : ℝ :=
  ∑ p ∈ D, ∑ p' ∈ D, φ p * ψ p' * (Real.sign (p.1 - p'.1) * Real.sign (p.2 - p'.2))

theorem abs_sign_mul_le (a b : ℝ) : |Real.sign a * Real.sign b| ≤ 1 := by
  rw [abs_mul]
  have h1 : |Real.sign a| ≤ 1 := by
    rcases Real.sign_apply_eq a with h | h | h <;> rw [h] <;> norm_num
  have h2 : |Real.sign b| ≤ 1 := by
    rcases Real.sign_apply_eq b with h | h | h <;> rw [h] <;> norm_num
  calc |Real.sign a| * |Real.sign b| ≤ 1 * 1 := by
        exact mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = 1 := by norm_num

theorem abs_signForm_le (D : Finset (ℝ × ℝ)) (φ ψ : ℝ × ℝ → ℝ) :
    |signForm D φ ψ| ≤ (∑ p ∈ D, |φ p|) * ∑ p ∈ D, |ψ p| := by
  unfold signForm
  rw [Finset.sum_mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p _ => ?_))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p' _ => ?_))
  rw [abs_mul, abs_mul]
  have := abs_sign_mul_le (p.1 - p'.1) (p.2 - p'.2)
  have h0 : 0 ≤ |φ p| * |ψ p'| := by positivity
  nlinarith

theorem signForm_sub_left (D : Finset (ℝ × ℝ)) (φ φ' ψ : ℝ × ℝ → ℝ) :
    signForm D (fun p => φ p - φ' p) ψ = signForm D φ ψ - signForm D φ' ψ := by
  unfold signForm
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun p' _ => ?_)
  ring

theorem signForm_sub_right (D : Finset (ℝ × ℝ)) (φ ψ ψ' : ℝ × ℝ → ℝ) :
    signForm D φ (fun p => ψ p - ψ' p) = signForm D φ ψ - signForm D φ ψ' := by
  unfold signForm
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun p' _ => ?_)
  ring

/-- Antisymmetry: `∑_{a, a'} β(a) β(a') sign(a - a') = 0`. -/
theorem sum_sign_antisymm (S : Finset ℝ) (β : ℝ → ℝ) :
    ∑ a ∈ S, ∑ a' ∈ S, β a * β a' * Real.sign (a - a') = 0 := by
  have h : ∑ a ∈ S, ∑ a' ∈ S, β a * β a' * Real.sign (a - a') =
      -∑ a ∈ S, ∑ a' ∈ S, β a * β a' * Real.sign (a - a') := by
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    rw [show a' - a = -(a - a') by ring, Real.sign_neg]
    ring
  linarith

/-- Independent sampling: the sign form of a product measure vanishes. -/
theorem signForm_product (S S' : Finset ℝ) (β β' : ℝ → ℝ) :
    signForm (S ×ˢ S') (fun p => β p.1 * β' p.2) (fun p => β p.1 * β' p.2) = 0 := by
  unfold signForm
  have : ∀ p ∈ S ×ˢ S', ∑ p' ∈ S ×ˢ S', β p.1 * β' p.2 * (β p'.1 * β' p'.2) *
      (Real.sign (p.1 - p'.1) * Real.sign (p.2 - p'.2)) =
      ∑ a' ∈ S, ∑ b' ∈ S', (β p.1 * β a' * Real.sign (p.1 - a')) *
        (β' p.2 * β' b' * Real.sign (p.2 - b')) := by
    intro p _
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun a' _ => Finset.sum_congr rfl (fun b' _ => ?_))
    ring
  rw [Finset.sum_congr rfl this, Finset.sum_product]
  have h2 : ∀ a ∈ S, ∀ b ∈ S', ∑ a' ∈ S, ∑ b' ∈ S', (β a * β a' * Real.sign (a - a')) *
      (β' b * β' b' * Real.sign (b - b')) =
      (∑ a' ∈ S, β a * β a' * Real.sign (a - a')) *
        (∑ b' ∈ S', β' b * β' b' * Real.sign (b - b')) := by
    intro a _ b _
    rw [Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => h2 a ha b hb))]
  simp_rw [← Finset.sum_mul_sum]
  rw [sum_sign_antisymm, zero_mul]

/-- **Hellinger / Cauchy–Schwarz estimate for one pair of coordinates.** If the weights `u`
on `T` push forward under the injective map `q` to `ν` on `S × S'`, and `4m ≤ 2 + 2 ∑ √(π u)`
(four-term AM–GM), then the sign form of `ν` is at most `4 √(3(1-m))` in absolute value. -/
theorem pair_hellinger {ι : Type*} (T : Finset ι) (S S' : Finset ℝ) (β β' : ℝ → ℝ)
    (hβ : ∀ a, 0 ≤ β a) (hβ' : ∀ b, 0 ≤ β' b) (hS : ∑ a ∈ S, β a ≤ 1)
    (hS' : ∑ b ∈ S', β' b ≤ 1)
    (q : ι → ℝ × ℝ) (hq : ∀ z ∈ T, q z ∈ S ×ˢ S') (hinj : Set.InjOn q T)
    (u : ι → ℝ) (hu : ∀ z, 0 ≤ u z) (hm1 : ∑ z ∈ T, u z ≤ 1)
    (h4 : 4 * ∑ z ∈ T, u z ≤ 2 + 2 * ∑ z ∈ T, Real.sqrt (β (q z).1 * β' (q z).2 * u z)) :
    |∑ z ∈ T, ∑ z' ∈ T, u z * u z' *
        (Real.sign ((q z).1 - (q z').1) * Real.sign ((q z).2 - (q z').2))|
      ≤ 4 * Real.sqrt (3 * (1 - ∑ z ∈ T, u z)) := by
  classical
  set D := S ×ˢ S' with hD
  set m := ∑ z ∈ T, u z with hm
  set ν : ℝ × ℝ → ℝ := fun p => ∑ z ∈ T with q z = p, u z with hν
  set ρ : ℝ × ℝ → ℝ := fun p => β p.1 * β' p.2 with hρ
  have hν0 : ∀ p, 0 ≤ ν p := fun p => Finset.sum_nonneg (fun z _ => hu z)
  have hρ0 : ∀ p, 0 ≤ ρ p := fun p => mul_nonneg (hβ _) (hβ' _)
  have hm0 : 0 ≤ m := Finset.sum_nonneg (fun z _ => hu z)
  have hνsum : ∑ p ∈ D, ν p = m := by
    have := sum_push T D q hq u (fun _ => 1)
    simpa using this
  have hρsum : ∑ p ∈ D, ρ p ≤ 1 := by
    rw [hD, Finset.sum_product]
    have : ∑ a ∈ S, ∑ b ∈ S', ρ (a, b) = (∑ a ∈ S, β a) * ∑ b ∈ S', β' b := by
      rw [Finset.sum_mul_sum]
    rw [this]
    calc (∑ a ∈ S, β a) * ∑ b ∈ S', β' b ≤ 1 * 1 :=
          mul_le_mul hS hS' (Finset.sum_nonneg (fun b _ => hβ' b)) zero_le_one
      _ = 1 := one_mul 1
  have hνq : ∀ z ∈ T, ν (q z) = u z := by
    intro z hz
    have : T.filter (fun z' => q z' = q z) = {z} := by
      ext z'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hz', h⟩; exact hinj hz' hz h
      · rintro rfl; exact ⟨hz, rfl⟩
    simp only [hν, this, Finset.sum_singleton]
  -- the affinity `∑ √(ν ρ)` is large
  have hsq : ∑ z ∈ T, Real.sqrt (β (q z).1 * β' (q z).2 * u z) ≤
      ∑ p ∈ D, Real.sqrt (ν p * ρ p) := by
    have himg : T.image q ⊆ D := by
      intro p hp
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
      exact hq z hz
    calc ∑ z ∈ T, Real.sqrt (β (q z).1 * β' (q z).2 * u z)
        = ∑ z ∈ T, Real.sqrt (ν (q z) * ρ (q z)) := by
          refine Finset.sum_congr rfl (fun z hz => ?_)
          rw [hνq z hz, hρ]
          ring_nf
      _ = ∑ p ∈ T.image q, Real.sqrt (ν p * ρ p) := by rw [Finset.sum_image hinj]
      _ ≤ ∑ p ∈ D, Real.sqrt (ν p * ρ p) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => Real.sqrt_nonneg _)
  -- the squared Hellinger distance
  have hH : ∑ p ∈ D, (Real.sqrt (ν p) - Real.sqrt (ρ p)) ^ 2 ≤ 3 * (1 - m) := by
    have e : ∀ p, (Real.sqrt (ν p) - Real.sqrt (ρ p)) ^ 2 =
        ν p + ρ p - 2 * Real.sqrt (ν p * ρ p) := by
      intro p
      rw [sub_sq, Real.sq_sqrt (hν0 p), Real.sq_sqrt (hρ0 p), Real.sqrt_mul (hν0 p)]
      ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hνsum]
    linarith
  -- the `ℓ¹` distance
  have hL1 : ∑ p ∈ D, |ν p - ρ p| ≤ 2 * Real.sqrt (3 * (1 - m)) := by
    have hfac : ∀ p, |ν p - ρ p| =
        |Real.sqrt (ν p) - Real.sqrt (ρ p)| * (Real.sqrt (ν p) + Real.sqrt (ρ p)) := by
      intro p
      have h1 : ν p - ρ p = (Real.sqrt (ν p) - Real.sqrt (ρ p)) *
          (Real.sqrt (ν p) + Real.sqrt (ρ p)) := by
        have := Real.sq_sqrt (hν0 p); have := Real.sq_sqrt (hρ0 p); nlinarith
      rw [h1, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq D
      (fun p => |Real.sqrt (ν p) - Real.sqrt (ρ p)|) (fun p => Real.sqrt (ν p) + Real.sqrt (ρ p))
    have hP : ∑ p ∈ D, (Real.sqrt (ν p) + Real.sqrt (ρ p)) ^ 2 ≤ 4 := by
      have : ∀ p, (Real.sqrt (ν p) + Real.sqrt (ρ p)) ^ 2 ≤ 2 * (ν p + ρ p) := by
        intro p
        have := Real.sq_sqrt (hν0 p); have := Real.sq_sqrt (hρ0 p)
        nlinarith [sq_nonneg (Real.sqrt (ν p) - Real.sqrt (ρ p))]
      calc ∑ p ∈ D, (Real.sqrt (ν p) + Real.sqrt (ρ p)) ^ 2 ≤ ∑ p ∈ D, 2 * (ν p + ρ p) :=
            Finset.sum_le_sum (fun p _ => this p)
        _ = 2 * (∑ p ∈ D, ν p + ∑ p ∈ D, ρ p) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ 4 := by rw [hνsum]; linarith
    have hsq2 : ∑ p ∈ D, |Real.sqrt (ν p) - Real.sqrt (ρ p)| ^ 2 ≤ 3 * (1 - m) := by
      simp_rw [sq_abs]; exact hH
    have h12 : (∑ p ∈ D, |ν p - ρ p|) ^ 2 ≤ 2 ^ 2 * (3 * (1 - m)) := by
      simp_rw [hfac]
      refine hCS.trans ?_
      have h0 : 0 ≤ ∑ p ∈ D, |Real.sqrt (ν p) - Real.sqrt (ρ p)| ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have h0' : 0 ≤ 3 * (1 - m) := by linarith
      nlinarith
    have h0 : 0 ≤ ∑ p ∈ D, |ν p - ρ p| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    calc ∑ p ∈ D, |ν p - ρ p| = Real.sqrt ((∑ p ∈ D, |ν p - ρ p|) ^ 2) := (Real.sqrt_sq h0).symm
      _ ≤ Real.sqrt (2 ^ 2 * (3 * (1 - m))) := Real.sqrt_le_sqrt h12
      _ = 2 * Real.sqrt (3 * (1 - m)) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  -- the sign form of `ν` is the double sum over `T`
  have hI : signForm D ν ν = ∑ z ∈ T, ∑ z' ∈ T, u z * u z' *
      (Real.sign ((q z).1 - (q z').1) * Real.sign ((q z).2 - (q z').2)) := by
    have e1 : signForm D ν ν = ∑ p ∈ D, ν p * ∑ p' ∈ D, ν p' *
        (Real.sign (p.1 - p'.1) * Real.sign (p.2 - p'.2)) := by
      unfold signForm
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p' _ => ?_)
      ring
    rw [e1, sum_push T D q hq u]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [sum_push T D q hq u (fun p' => Real.sign ((q z).1 - p'.1) * Real.sign ((q z).2 - p'.2)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z' _ => ?_)
    ring
  rw [← hI]
  have hdecomp : signForm D ν ν = signForm D (fun p => ν p - ρ p) ν +
      signForm D ρ (fun p => ν p - ρ p) + signForm D ρ ρ := by
    rw [signForm_sub_left, signForm_sub_right]; ring
  have hρρ : signForm D ρ ρ = 0 := signForm_product S S' β β'
  have hA := abs_signForm_le D (fun p => ν p - ρ p) ν
  have hB := abs_signForm_le D ρ (fun p => ν p - ρ p)
  have hνabs : ∑ p ∈ D, |ν p| = m := by
    rw [← hνsum]; exact Finset.sum_congr rfl (fun p _ => abs_of_nonneg (hν0 p))
  have hρabs : ∑ p ∈ D, |ρ p| ≤ 1 := by
    rw [Finset.sum_congr rfl (fun p _ => abs_of_nonneg (hρ0 p))]; exact hρsum
  rw [hνabs] at hA
  have hL0 : 0 ≤ ∑ p ∈ D, |ν p - ρ p| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hA' : |signForm D (fun p => ν p - ρ p) ν| ≤ ∑ p ∈ D, |ν p - ρ p| := by
    refine hA.trans ?_
    nlinarith
  have hB' : |signForm D ρ (fun p => ν p - ρ p)| ≤ ∑ p ∈ D, |ν p - ρ p| := by
    refine hB.trans ?_
    nlinarith
  rw [hdecomp, hρρ, add_zero]
  calc |signForm D (fun p => ν p - ρ p) ν + signForm D ρ (fun p => ν p - ρ p)|
      ≤ |signForm D (fun p => ν p - ρ p) ν| + |signForm D ρ (fun p => ν p - ρ p)| :=
        abs_add_le _ _
    _ ≤ 2 * ∑ p ∈ D, |ν p - ρ p| := by linarith
    _ ≤ 4 * Real.sqrt (3 * (1 - m)) := by linarith

end Pair

/-! ### The concentration inequality -/

/-- The triples of cluster centers with sum `0`. -/
noncomputable def zeroTriples (S0 S1 S2 : Finset ℝ) : Finset (ℝ × ℝ × ℝ) :=
  (S0 ×ˢ S1 ×ˢ S2).filter (fun z => z.1 + z.2.1 + z.2.2 = 0)

theorem mem_zeroTriples {S0 S1 S2 : Finset ℝ} {z : ℝ × ℝ × ℝ} :
    z ∈ zeroTriples S0 S1 S2 ↔
      (z.1 ∈ S0 ∧ z.2.1 ∈ S1 ∧ z.2.2 ∈ S2) ∧ z.1 + z.2.1 + z.2.2 = 0 := by
  simp [zeroTriples, Finset.mem_product]

theorem sum_proj_le {ι : Type*} (T : Finset ι) (S S' : Finset ℝ) (β β' : ℝ → ℝ)
    (hβ : ∀ a, 0 ≤ β a) (hβ' : ∀ b, 0 ≤ β' b) (q : ι → ℝ × ℝ) (hq : ∀ z ∈ T, q z ∈ S ×ˢ S')
    (hinj : Set.InjOn q T) :
    ∑ z ∈ T, β (q z).1 * β' (q z).2 ≤ (∑ a ∈ S, β a) * ∑ b ∈ S', β' b := by
  classical
  have himg : T.image q ⊆ S ×ˢ S' := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    exact hq z hz
  calc ∑ z ∈ T, β (q z).1 * β' (q z).2 = ∑ p ∈ T.image q, β p.1 * β' p.2 := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ p ∈ S ×ˢ S', β p.1 * β' p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg himg
          (fun p _ _ => mul_nonneg (hβ _) (hβ' _))
    _ = (∑ a ∈ S, β a) * ∑ b ∈ S', β' b := by
        rw [Finset.sum_product, Finset.sum_mul_sum]

theorem prod_le_of_sum_le {s s' f f' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') (hf : 0 ≤ f)
    (hf' : 0 ≤ f') (h : s ≤ 1 - f) (h' : s' ≤ 1 - f') : s * s' ≤ 1 - f ∧ s * s' ≤ 1 - f' := by
  constructor <;> nlinarith

/-- **Concentration inequality** (paper: "Weights on finite triples" and "Comparing two
triples"). Masses `βᵢ` on finite sets `Sᵢ` with `∑ βᵢ ≤ 1 - fᵢ`, and weights `u` on the
zero-sum triples with `u³ ≤ (β₀β₁β₂)²`. Then `m = ∑ u ≤ 1 - (2/3) fᵢ` for each `i`, and
`m² - ∑ u² ≤ 12 √(3(1-m))`. -/
theorem concentration (S0 S1 S2 : Finset ℝ) (β0 β1 β2 : ℝ → ℝ)
    (h0 : ∀ a, 0 ≤ β0 a) (h1 : ∀ a, 0 ≤ β1 a) (h2 : ∀ a, 0 ≤ β2 a)
    (f0 f1 f2 : ℝ) (hf0 : 0 ≤ f0) (hf1 : 0 ≤ f1) (hf2 : 0 ≤ f2)
    (hs0 : ∑ a ∈ S0, β0 a ≤ 1 - f0) (hs1 : ∑ a ∈ S1, β1 a ≤ 1 - f1)
    (hs2 : ∑ a ∈ S2, β2 a ≤ 1 - f2)
    (u : ℝ × ℝ × ℝ → ℝ) (hu : ∀ z, 0 ≤ u z)
    (hcube : ∀ z ∈ zeroTriples S0 S1 S2, u z ^ 3 ≤ (β0 z.1 * β1 z.2.1 * β2 z.2.2) ^ 2) :
    (∑ z ∈ zeroTriples S0 S1 S2, u z ≤ 1 - 2 / 3 * f0) ∧
    (∑ z ∈ zeroTriples S0 S1 S2, u z ≤ 1 - 2 / 3 * f1) ∧
    (∑ z ∈ zeroTriples S0 S1 S2, u z ≤ 1 - 2 / 3 * f2) ∧
    (∑ z ∈ zeroTriples S0 S1 S2, u z) ^ 2 - ∑ z ∈ zeroTriples S0 S1 S2, u z ^ 2 ≤
      12 * Real.sqrt (3 * (1 - ∑ z ∈ zeroTriples S0 S1 S2, u z)) := by
  classical
  set T := zeroTriples S0 S1 S2 with hT
  set m := ∑ z ∈ T, u z with hm
  have hTsum : ∀ z ∈ T, z.2.2 = -z.1 - z.2.1 := by
    intro z hz; have := (mem_zeroTriples.mp hz).2; linarith
  have hTmem : ∀ z ∈ T, z.1 ∈ S0 ∧ z.2.1 ∈ S1 ∧ z.2.2 ∈ S2 := fun z hz =>
    (mem_zeroTriples.mp hz).1
  -- the three projections are injective on `T`
  have inj01 : Set.InjOn (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)) T := by
    intro z hz z' hz' h
    simp only [Prod.mk.injEq] at h
    have := hTsum z hz; have := hTsum z' hz'
    exact Prod.ext h.1 (Prod.ext h.2 (by linarith))
  have inj02 : Set.InjOn (fun z : ℝ × ℝ × ℝ => (z.1, z.2.2)) T := by
    intro z hz z' hz' h
    simp only [Prod.mk.injEq] at h
    have := hTsum z hz; have := hTsum z' hz'
    exact Prod.ext h.1 (Prod.ext (by linarith) h.2)
  have inj12 : Set.InjOn (fun z : ℝ × ℝ × ℝ => (z.2.1, z.2.2)) T := by
    intro z hz z' hz' h
    simp only [Prod.mk.injEq] at h
    have := hTsum z hz; have := hTsum z' hz'
    exact Prod.ext (by linarith) (Prod.ext h.1 h.2)
  have m01 : ∀ z ∈ T, (z.1, z.2.1) ∈ S0 ×ˢ S1 := fun z hz =>
    Finset.mem_product.mpr ⟨(hTmem z hz).1, (hTmem z hz).2.1⟩
  have m02 : ∀ z ∈ T, (z.1, z.2.2) ∈ S0 ×ˢ S2 := fun z hz =>
    Finset.mem_product.mpr ⟨(hTmem z hz).1, (hTmem z hz).2.2⟩
  have m12 : ∀ z ∈ T, (z.2.1, z.2.2) ∈ S1 ×ˢ S2 := fun z hz =>
    Finset.mem_product.mpr ⟨(hTmem z hz).2.1, (hTmem z hz).2.2⟩
  have sb0 : 0 ≤ ∑ a ∈ S0, β0 a := Finset.sum_nonneg (fun a _ => h0 a)
  have sb1 : 0 ≤ ∑ a ∈ S1, β1 a := Finset.sum_nonneg (fun a _ => h1 a)
  have sb2 : 0 ≤ ∑ a ∈ S2, β2 a := Finset.sum_nonneg (fun a _ => h2 a)
  have P01 := sum_proj_le T S0 S1 β0 β1 h0 h1 _ m01 inj01
  have P02 := sum_proj_le T S0 S2 β0 β2 h0 h2 _ m02 inj02
  have P12 := sum_proj_le T S1 S2 β1 β2 h1 h2 _ m12 inj12
  simp only at P01 P02 P12
  obtain ⟨Q01a, Q01b⟩ := prod_le_of_sum_le sb0 sb1 hf0 hf1 hs0 hs1
  obtain ⟨Q02a, Q02b⟩ := prod_le_of_sum_le sb0 sb2 hf0 hf2 hs0 hs2
  obtain ⟨Q12a, Q12b⟩ := prod_le_of_sum_le sb1 sb2 hf1 hf2 hs1 hs2
  -- three-term AM–GM
  have hcube' : ∀ z ∈ T, u z ^ 3 ≤
      (β0 z.1 * β1 z.2.1) * (β0 z.1 * β2 z.2.2) * (β1 z.2.1 * β2 z.2.2) := by
    intro z hz
    have := hcube z hz
    calc u z ^ 3 ≤ (β0 z.1 * β1 z.2.1 * β2 z.2.2) ^ 2 := this
      _ = _ := by ring
  have hA3 : 3 * m ≤ ∑ z ∈ T, β0 z.1 * β1 z.2.1 + ∑ z ∈ T, β0 z.1 * β2 z.2.2 +
      ∑ z ∈ T, β1 z.2.1 * β2 z.2.2 := by
    rw [hm, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun z hz => ?_)
    exact amgm3 (mul_nonneg (h0 _) (h1 _)) (mul_nonneg (h0 _) (h2 _))
      (mul_nonneg (h1 _) (h2 _)) (hcube' z hz)
  have hm0 : 0 ≤ m := Finset.sum_nonneg (fun z _ => hu z)
  have hb0 : ∑ a ∈ S0, β0 a ≤ 1 := by linarith
  have hb1 : ∑ a ∈ S1, β1 a ≤ 1 := by linarith
  have hb2 : ∑ a ∈ S2, β2 a ≤ 1 := by linarith
  have T01 : ∑ z ∈ T, β0 z.1 * β1 z.2.1 ≤ 1 := by nlinarith
  have T02 : ∑ z ∈ T, β0 z.1 * β2 z.2.2 ≤ 1 := by nlinarith
  have T12 : ∑ z ∈ T, β1 z.2.1 * β2 z.2.2 ≤ 1 := by nlinarith
  have r0 : m ≤ 1 - 2 / 3 * f0 := by linarith
  have r1 : m ≤ 1 - 2 / 3 * f1 := by linarith
  have r2 : m ≤ 1 - 2 / 3 * f2 := by linarith
  refine ⟨r0, r1, r2, ?_⟩
  have hm1 : m ≤ 1 := by linarith
  -- four-term AM–GM and the pair estimates
  have I01 := pair_hellinger T S0 S1 β0 β1 h0 h1 hb0 hb1 _ m01 inj01 u hu hm1 (by
    have : ∀ z ∈ T, 4 * u z ≤ β0 z.1 * β2 z.2.2 + β1 z.2.1 * β2 z.2.2 +
        2 * Real.sqrt (β0 z.1 * β1 z.2.1 * u z) := fun z hz =>
      amgm4 (hu z) (mul_nonneg (h0 _) (h2 _)) (mul_nonneg (h1 _) (h2 _))
        (mul_nonneg (h0 _) (h1 _)) (by have := hcube' z hz; nlinarith)
    have hs := Finset.sum_le_sum this
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum] at hs
    simp only
    linarith)
  have I02 := pair_hellinger T S0 S2 β0 β2 h0 h2 hb0 hb2 _ m02 inj02 u hu hm1 (by
    have : ∀ z ∈ T, 4 * u z ≤ β0 z.1 * β1 z.2.1 + β1 z.2.1 * β2 z.2.2 +
        2 * Real.sqrt (β0 z.1 * β2 z.2.2 * u z) := fun z hz =>
      amgm4 (hu z) (mul_nonneg (h0 _) (h1 _)) (mul_nonneg (h1 _) (h2 _))
        (mul_nonneg (h0 _) (h2 _)) (by have := hcube' z hz; nlinarith)
    have hs := Finset.sum_le_sum this
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum] at hs
    simp only
    linarith)
  have I12 := pair_hellinger T S1 S2 β1 β2 h1 h2 hb1 hb2 _ m12 inj12 u hu hm1 (by
    have : ∀ z ∈ T, 4 * u z ≤ β0 z.1 * β1 z.2.1 + β0 z.1 * β2 z.2.2 +
        2 * Real.sqrt (β1 z.2.1 * β2 z.2.2 * u z) := fun z hz =>
      amgm4 (hu z) (mul_nonneg (h0 _) (h1 _)) (mul_nonneg (h0 _) (h2 _))
        (mul_nonneg (h1 _) (h2 _)) (by have := hcube' z hz; nlinarith)
    have hs := Finset.sum_le_sum this
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum] at hs
    simp only
    linarith)
  simp only at I01 I02 I12
  -- the sign identity
  have hsign : ∀ z ∈ T, ∀ z' ∈ T,
      Real.sign (z.1 - z'.1) * Real.sign (z.2.1 - z'.2.1) +
        Real.sign (z.1 - z'.1) * Real.sign (z.2.2 - z'.2.2) +
        Real.sign (z.2.1 - z'.2.1) * Real.sign (z.2.2 - z'.2.2) =
      -1 + if z = z' then 1 else 0 := by
    intro z hz z' hz'
    have hsz := (mem_zeroTriples.mp hz).2
    have hsz' := (mem_zeroTriples.mp hz').2
    have := sign_identity ![z.1, z.2.1, z.2.2] ![z'.1, z'.2.1, z'.2.2]
      (by simpa using hsz) (by simpa using hsz')
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at this
    rw [this]
    by_cases hzz : z = z'
    · subst hzz; simp
    · have hv : ¬ (![z.1, z.2.1, z.2.2] = ![z'.1, z'.2.1, z'.2.2]) := by
        intro hv
        apply hzz
        have e0 := congrFun hv 0
        have e1 := congrFun hv 1
        have e2 := congrFun hv 2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at e0 e1 e2
        exact Prod.ext e0 (Prod.ext e1 e2)
      simp [hv, hzz]
  have hsum : ∑ z ∈ T, ∑ z' ∈ T, u z * u z' *
      (Real.sign (z.1 - z'.1) * Real.sign (z.2.1 - z'.2.1)) +
      ∑ z ∈ T, ∑ z' ∈ T, u z * u z' *
      (Real.sign (z.1 - z'.1) * Real.sign (z.2.2 - z'.2.2)) +
      ∑ z ∈ T, ∑ z' ∈ T, u z * u z' *
      (Real.sign (z.2.1 - z'.2.1) * Real.sign (z.2.2 - z'.2.2)) =
      -(m ^ 2 - ∑ z ∈ T, u z ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have : ∀ z ∈ T, (∑ z' ∈ T, u z * u z' *
        (Real.sign (z.1 - z'.1) * Real.sign (z.2.1 - z'.2.1)) +
        ∑ z' ∈ T, u z * u z' * (Real.sign (z.1 - z'.1) * Real.sign (z.2.2 - z'.2.2)) +
        ∑ z' ∈ T, u z * u z' * (Real.sign (z.2.1 - z'.2.1) * Real.sign (z.2.2 - z'.2.2))) =
        -(u z * m) + u z ^ 2 := by
      intro z hz
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have e : ∀ z' ∈ T, u z * u z' * (Real.sign (z.1 - z'.1) * Real.sign (z.2.1 - z'.2.1)) +
          u z * u z' * (Real.sign (z.1 - z'.1) * Real.sign (z.2.2 - z'.2.2)) +
          u z * u z' * (Real.sign (z.2.1 - z'.2.1) * Real.sign (z.2.2 - z'.2.2)) =
          -(u z * u z') + u z * (if z = z' then u z' else 0) := by
        intro z' hz'
        rw [← mul_add, ← mul_add, hsign z hz z' hz']
        split_ifs with hzz
        · subst hzz; ring
        · ring
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq]
      simp [hz]
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.sum_mul]
    ring
  have key : m ^ 2 - ∑ z ∈ T, u z ^ 2 ≤ |∑ z ∈ T, ∑ z' ∈ T, u z * u z' *
      (Real.sign (z.1 - z'.1) * Real.sign (z.2.1 - z'.2.1))| +
      |∑ z ∈ T, ∑ z' ∈ T, u z * u z' * (Real.sign (z.1 - z'.1) * Real.sign (z.2.2 - z'.2.2))| +
      |∑ z ∈ T, ∑ z' ∈ T, u z * u z' *
        (Real.sign (z.2.1 - z'.2.1) * Real.sign (z.2.2 - z'.2.2))| := by
    have a1 := neg_abs_le (∑ z ∈ T, ∑ z' ∈ T, u z * u z' *
      (Real.sign (z.1 - z'.1) * Real.sign (z.2.1 - z'.2.1)))
    have a2 := neg_abs_le (∑ z ∈ T, ∑ z' ∈ T, u z * u z' *
      (Real.sign (z.1 - z'.1) * Real.sign (z.2.2 - z'.2.2)))
    have a3 := neg_abs_le (∑ z ∈ T, ∑ z' ∈ T, u z * u z' *
      (Real.sign (z.2.1 - z'.2.1) * Real.sign (z.2.2 - z'.2.2)))
    linarith
  linarith

end ThreeStrips

end BLBC
