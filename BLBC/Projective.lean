/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import BLBC.Basic

@[expose] public section

/-!
# Maps preserving betweenness: affine and projective changes of coordinates

Paper reference: §2.1 (invertible affine maps preserve visibility, islands and `𝓕`) and §2.3
(the projective transformations `J(x, y) = (1/x, y/x)` on `x > 0` and
`Ψ_d(x, y) = (x/(x+d), y/(x+d))` on `x > -d`).

`BtwEquivOn g h H H'` abstracts the common feature: a bijection `g : H → H'` between convex
regions with inverse `h`, which preserves and reflects weak betweenness. Any such map preserves
visibility, islands, collinearity, bounded collinearity, and membership in `𝓕_{k,M}`
(`BtwEquivOn.inF_image`). Instances: invertible affine maps (`btwEquivOn_affineEquiv`), `J`
(`btwEquivOn_J`) and `Ψ_d` (`btwEquivOn_Psi`). Finally, explicit linear changes of coordinates
(`mat2Equiv`, `diagEquiv`), and `exists_affineEquiv_fst`, which makes a nonconstant affine
function the first coordinate of an affine change of coordinates.
-/

open Set

namespace BLBC

open scoped Classical

/-- `g : H → H'` is a bijection of convex regions (with inverse `h`) preserving and reflecting
weak betweenness. -/
structure BtwEquivOn (g h : Pt → Pt) (H H' : Set Pt) : Prop where
  convex_dom : Convex ℝ H
  convex_cod : Convex ℝ H'
  mapsTo : MapsTo g H H'
  mapsTo_inv : MapsTo h H' H
  left_inv : ∀ p ∈ H, h (g p) = p
  right_inv : ∀ p ∈ H', g (h p) = p
  wbtw_iff : ∀ p ∈ H, ∀ r ∈ H, ∀ q ∈ H, Wbtw ℝ (g p) (g r) (g q) ↔ Wbtw ℝ p r q

namespace BtwEquivOn

variable {g h : Pt → Pt} {H H' : Set Pt}

theorem injOn (e : BtwEquivOn g h H H') : InjOn g H := fun p hp q hq hpq => by
  rw [← e.left_inv p hp, ← e.left_inv q hq, hpq]

/-- The inverse of a betweenness equivalence is one. -/
theorem symm (e : BtwEquivOn g h H H') : BtwEquivOn h g H' H where
  convex_dom := e.convex_cod
  convex_cod := e.convex_dom
  mapsTo := e.mapsTo_inv
  mapsTo_inv := e.mapsTo
  left_inv := e.right_inv
  right_inv := e.left_inv
  wbtw_iff p hp r hr q hq := by
    rw [← e.wbtw_iff _ (e.mapsTo_inv hp) _ (e.mapsTo_inv hr) _ (e.mapsTo_inv hq),
      e.right_inv p hp, e.right_inv r hr, e.right_inv q hq]

/-- Composition of betweenness equivalences. -/
theorem comp {g₂ h₂ : Pt → Pt} {H'' : Set Pt} (e : BtwEquivOn g h H H')
    (e₂ : BtwEquivOn g₂ h₂ H' H'') : BtwEquivOn (g₂ ∘ g) (h ∘ h₂) H H'' where
  convex_dom := e.convex_dom
  convex_cod := e₂.convex_cod
  mapsTo := e₂.mapsTo.comp e.mapsTo
  mapsTo_inv := e.mapsTo_inv.comp e₂.mapsTo_inv
  left_inv p hp := by
    simp only [Function.comp_apply, e₂.left_inv _ (e.mapsTo hp), e.left_inv p hp]
  right_inv p hp := by
    simp only [Function.comp_apply, e.right_inv _ (e₂.mapsTo_inv hp), e₂.right_inv p hp]
  wbtw_iff p hp r hr q hq := by
    simp only [Function.comp_apply]
    rw [e₂.wbtw_iff _ (e.mapsTo hp) _ (e.mapsTo hr) _ (e.mapsTo hq), e.wbtw_iff p hp r hr q hq]

theorem sbtw_iff (e : BtwEquivOn g h H H') {p r q : Pt} (hp : p ∈ H) (hr : r ∈ H)
    (hq : q ∈ H) : Sbtw ℝ (g p) (g r) (g q) ↔ Sbtw ℝ p r q := by
  unfold Sbtw
  rw [e.wbtw_iff p hp r hr q hq, e.injOn.ne_iff hr hp, e.injOn.ne_iff hr hq]

/-- Betweenness equivalences preserve visibility. -/
theorem sees_image_iff (e : BtwEquivOn g h H H') {P : Finset Pt} (hP : (P : Set Pt) ⊆ H)
    {p q : Pt} (hp : p ∈ H) (hq : q ∈ H) : Sees (P.image g) (g p) (g q) ↔ Sees P p q := by
  unfold Sees
  rw [e.injOn.ne_iff hp hq]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h' r hr hb
    exact h' (g r) (Finset.mem_image_of_mem g hr) ((e.sbtw_iff hp (hP hr) hq).mpr hb)
  · intro h' r' hr' hb
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
    exact h' r hr ((e.sbtw_iff hp (hP hr) hq).mp hb)

/-- The image of a convex subset of `H` is convex. -/
theorem convex_image (e : BtwEquivOn g h H H') {C : Set Pt} (hC : Convex ℝ C) :
    Convex ℝ (g '' (C ∩ H)) := by
  intro u hu v hv a b ha hb hab
  obtain ⟨x, ⟨hxC, hxH⟩, rfl⟩ := hu
  obtain ⟨y, ⟨hyC, hyH⟩, rfl⟩ := hv
  set w := a • g x + b • g y
  have hwseg : w ∈ segment ℝ (g x) (g y) := ⟨a, b, ha, hb, hab, rfl⟩
  have hwH' : w ∈ H' := e.convex_cod.segment_subset (e.mapsTo hxH) (e.mapsTo hyH) hwseg
  have hhw : h w ∈ H := e.mapsTo_inv hwH'
  have hbtw : Wbtw ℝ (g x) (g (h w)) (g y) := by
    rw [e.right_inv w hwH']; exact mem_segment_iff_wbtw.mp hwseg
  rw [e.wbtw_iff x hxH _ hhw y hyH] at hbtw
  refine ⟨h w, ⟨hC.segment_subset hxC hyC (mem_segment_iff_wbtw.mpr hbtw), hhw⟩, ?_⟩
  exact e.right_inv w hwH'

/-- Betweenness equivalences preserve islands. -/
theorem isIsland_image (e : BtwEquivOn g h H H') {P W : Finset Pt} (hP : (P : Set Pt) ⊆ H)
    (hW : IsIsland P W) : IsIsland (P.image g) (W.image g) := by
  obtain ⟨hWP, C, hC, hWC⟩ := hW
  refine ⟨Finset.image_subset_image hWP, g '' (C ∩ H), e.convex_image hC, ?_⟩
  ext z
  simp only [Finset.coe_image, mem_image, Finset.mem_coe, mem_inter_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have := (Set.ext_iff.mp hWC w).mp hw
    exact ⟨⟨w, this.1, rfl⟩, ⟨w, ⟨this.2, hP this.1⟩, rfl⟩⟩
  · rintro ⟨⟨p, hp, rfl⟩, ⟨c, ⟨hcC, hcH⟩, hcp⟩⟩
    have hcp' : c = p := e.injOn hcH (hP hp) hcp
    subst hcp'
    exact ⟨c, (Set.ext_iff.mp hWC c).mpr ⟨hp, hcC⟩, rfl⟩

/-- Betweenness equivalences preserve collinearity. -/
theorem collinear_image (e : BtwEquivOn g h H H') {S : Set Pt} (hS : S ⊆ H)
    (hcol : Collinear ℝ S) : Collinear ℝ (g '' S) := by
  by_cases hsub : ∃ a ∈ S, ∃ b ∈ S, a ≠ b
  · obtain ⟨a, ha, b, hb, hab⟩ := hsub
    apply collinear_of_subset_line (p := g a) (q := g b)
    rintro _ ⟨c, hc, rfl⟩
    have hcol3 : Collinear ℝ ({a, b, c} : Set Pt) :=
      hcol.subset (by simp [Set.insert_subset_iff, ha, hb, hc])
    have hg3 : Collinear ℝ ({g a, g b, g c} : Set Pt) := by
      rcases hcol3.wbtw_or_wbtw_or_wbtw with hw | hw | hw
      · exact ((e.wbtw_iff _ (hS ha) _ (hS hb) _ (hS hc)).mpr hw).collinear
      · have := ((e.wbtw_iff _ (hS hb) _ (hS hc) _ (hS ha)).mpr hw).collinear
        refine this.subset ?_
        intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto
      · have := ((e.wbtw_iff _ (hS hc) _ (hS ha) _ (hS hb)).mpr hw).collinear
        refine this.subset ?_
        intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto
    exact hg3.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp)
      ((e.injOn.ne_iff (hS ha) (hS hb)).mpr hab)
  · push Not at hsub
    have : (g '' S).Subsingleton := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [hsub a ha b hb]
    rcases this.eq_empty_or_singleton with h | ⟨x, h⟩
    · rw [h]; exact collinear_empty ℝ Pt
    · rw [h]; exact collinear_singleton ℝ x

theorem noKCollinear_image (e : BtwEquivOn g h H H') {k : ℕ} {P : Finset Pt}
    (hP : (P : Set Pt) ⊆ H) (hno : NoKCollinear k P) : NoKCollinear k (P.image g) := by
  intro S' hS' hcard hcol
  have hS'H' : (S' : Set Pt) ⊆ H' := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (hS' hz)
    exact e.mapsTo (hP hp)
  apply hno (S'.image h)
  · intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (hS' hz)
    rw [e.left_inv q (hP hq)]; exact hq
  · rw [Finset.card_image_of_injOn (e.symm.injOn.mono hS'H'), hcard]
  · rw [Finset.coe_image]; exact e.symm.collinear_image hS'H' hcol

/-- Betweenness equivalences preserve membership in `𝓕_{k,M}`. -/
theorem inF_image (e : BtwEquivOn g h H H') {k M : ℕ} {P : Finset Pt}
    (hP : (P : Set Pt) ⊆ H) (hF : InF k M P) : InF k M (P.image g) := by
  refine ⟨e.noKCollinear_image hP hF.1, fun W' hW' hW'c p' hp' hp'W' => ?_⟩
  have hPH' : ((P.image g : Finset Pt) : Set Pt) ⊆ H' := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    exact e.mapsTo (hP hp)
  have hback : (P.image g).image h = P := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; rw [e.left_inv p (hP hp)]; exact hp
    · intro hx; exact ⟨g x, ⟨x, hx, rfl⟩, e.left_inv x (hP hx)⟩
  have hW := e.symm.isIsland_image hPH' hW'
  rw [hback] at hW
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
  have hpH := hP hp
  have hW'H' : (W' : Set Pt) ⊆ H' := fun z hz => hPH' (hW'.1 hz)
  have hcard : (W'.image h).card = M := by
    rw [Finset.card_image_of_injOn (e.symm.injOn.mono hW'H'), hW'c]
  have hpW : p ∉ W'.image h := by
    intro hpW
    obtain ⟨z, hz, hzp⟩ := Finset.mem_image.mp hpW
    apply hp'W'
    rw [← hzp, e.right_inv z (hW'H' hz)]; exact hz
  obtain ⟨q, hq, hnot⟩ := hF.2 _ hW hcard p hp hpW
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hq
  refine ⟨z, hz, fun hsee => hnot ?_⟩
  have hzH := e.mapsTo_inv (hW'H' hz)
  rw [← e.sees_image_iff hP hpH hzH, e.right_inv z (hW'H' hz)]
  exact hsee

/-- A betweenness equivalence may be replaced by a map agreeing with it on the domain. -/
theorem congr {g' : Pt → Pt} (e : BtwEquivOn g h H H') (hgg' : ∀ p ∈ H, g p = g' p) :
    BtwEquivOn g' h H H' where
  convex_dom := e.convex_dom
  convex_cod := e.convex_cod
  mapsTo p hp := hgg' p hp ▸ e.mapsTo hp
  mapsTo_inv := e.mapsTo_inv
  left_inv p hp := by rw [← hgg' p hp, e.left_inv p hp]
  right_inv p hp := by rw [← hgg' _ (e.mapsTo_inv hp), e.right_inv p hp]
  wbtw_iff p hp r hr q hq := by
    rw [← hgg' p hp, ← hgg' r hr, ← hgg' q hq, e.wbtw_iff p hp r hr q hq]

end BtwEquivOn

/-- An invertible affine map restricts to a betweenness equivalence between convex regions it
maps onto each other. -/
theorem btwEquivOn_affineEquiv_restrict (A : Pt ≃ᵃ[ℝ] Pt) {H H' : Set Pt} (hH : Convex ℝ H)
    (hH' : Convex ℝ H') (hmaps : MapsTo A H H') (hmaps' : MapsTo A.symm H' H) :
    BtwEquivOn A A.symm H H' where
  convex_dom := hH
  convex_cod := hH'
  mapsTo := hmaps
  mapsTo_inv := hmaps'
  left_inv p _ := A.symm_apply_apply p
  right_inv p _ := A.apply_symm_apply p
  wbtw_iff _ _ _ _ _ _ := A.wbtw_map_iff

/-! ### Invertible affine maps (§2.1) -/

theorem btwEquivOn_affineEquiv (A : Pt ≃ᵃ[ℝ] Pt) : BtwEquivOn A A.symm univ univ where
  convex_dom := convex_univ
  convex_cod := convex_univ
  mapsTo := mapsTo_univ _ _
  mapsTo_inv := mapsTo_univ _ _
  left_inv p _ := A.symm_apply_apply p
  right_inv p _ := A.apply_symm_apply p
  wbtw_iff _ _ _ _ _ _ := A.wbtw_map_iff

/-- Invertible affine maps preserve membership in `𝓕_{k,M}`. -/
theorem inF_map_affineEquiv {k M : ℕ} (A : Pt ≃ᵃ[ℝ] Pt) {P : Finset Pt} (hP : InF k M P) :
    InF k M (P.image A) :=
  (btwEquivOn_affineEquiv A).inF_image (subset_univ _) hP

/-! ### The projective map `J(x, y) = (1/x, y/x)` (§2.3) -/

/-- `J(x,y) = (1/x, y/x)`; in homogeneous coordinates it swaps the first and last entries. -/
noncomputable def J (p : Pt) : Pt := (1 / p.1, p.2 / p.1)

/-- The open right half-plane `x > 0`. -/
def rightHalf : Set Pt := {p | 0 < p.1}

theorem convex_rightHalf : Convex ℝ rightHalf :=
  convex_halfSpace_gt (f := fun p : Pt => p.1) (LinearMap.fst ℝ ℝ ℝ).isLinear 0

theorem J_mem {p : Pt} (hp : p ∈ rightHalf) : J p ∈ rightHalf := by
  simp only [rightHalf, mem_ofPred_eq, J] at hp ⊢; positivity

theorem J_J {p : Pt} (hp : p ∈ rightHalf) : J (J p) = p := by
  simp only [rightHalf, mem_ofPred_eq] at hp
  simp only [J]
  ext <;> field_simp

/-- Paper §2.3: `J((1-t)p + tq) = (1-θ)J(p) + θJ(q)` with
`θ = t x(q) / ((1-t)x(p) + t x(q))`. -/
theorem J_lineMap {p q : Pt} (hp : 0 < p.1) (hq : 0 < q.1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    J (AffineMap.lineMap p q t) =
      AffineMap.lineMap (J p) (J q) (t * q.1 / ((1 - t) * p.1 + t * q.1)) := by
  have hD : 0 < (1 - t) * p.1 + t * q.1 := by
    rcases eq_or_lt_of_le ht0 with rfl | ht0
    · simpa using hp
    · nlinarith
  have hD' : ((1 - t) • p + t • q).1 = (1 - t) * p.1 + t * q.1 := by simp
  have hN : ((1 - t) • p + t • q).2 = (1 - t) * p.2 + t * q.2 := by simp
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
  ext
  · simp only [J, hD', Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp
    ring
  · simp only [J, hD', hN, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp
    ring

theorem J_wbtw {p r q : Pt} (hp : 0 < p.1) (hq : 0 < q.1) (h : Wbtw ℝ p r q) :
    Wbtw ℝ (J p) (J r) (J q) := by
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := h
  have hD : 0 < (1 - t) * p.1 + t * q.1 := by
    rcases eq_or_lt_of_le ht0 with rfl | ht0
    · simpa using hp
    · nlinarith
  refine ⟨t * q.1 / ((1 - t) * p.1 + t * q.1), ⟨by positivity, ?_⟩,
    (J_lineMap hp hq ht0 ht1).symm⟩
  rw [div_le_one hD]
  nlinarith

/-- `J` is a betweenness equivalence of the half-plane `x > 0` with itself. Hence it preserves
visibility, islands and `𝓕` in both directions. -/
theorem btwEquivOn_J : BtwEquivOn J J rightHalf rightHalf where
  convex_dom := convex_rightHalf
  convex_cod := convex_rightHalf
  mapsTo _ hp := J_mem hp
  mapsTo_inv _ hp := J_mem hp
  left_inv _ hp := J_J hp
  right_inv _ hp := J_J hp
  wbtw_iff p hp r hr q hq := by
    refine ⟨fun h => ?_, J_wbtw hp hq⟩
    have := J_wbtw (J_mem hp) (J_mem hq) h
    rwa [J_J hp, J_J hr, J_J hq] at this

/-! ### The order-preserving map `Ψ_d(x, y) = (x/(x+d), y/(x+d))` (§2.3) -/

/-- `Ψ_d(x,y) = (x/(x+d), y/(x+d))`, defined for `x > -d`. -/
noncomputable def Psi (d : ℝ) (p : Pt) : Pt := (p.1 / (p.1 + d), p.2 / (p.1 + d))

/-- The half-plane `x > -d`. -/
def halfGt (d : ℝ) : Set Pt := {p | -d < p.1}

/-- The half-plane `x < 1`. -/
def halfLtOne : Set Pt := {p | p.1 < 1}

/-- Paper: "Since `x + d > 0`, we may put `(X,Y) = J(x+d, y)`. Then `Ψ_d(x,y) = (1 - dX, Y)`."
For `d > 0` this factors `Ψ_d` as an affine equivalence after `J` and a translation before `J`. -/
theorem psi_eq (d : ℝ) (p : Pt) (hp : p ∈ halfGt d) :
    Psi d p = (fun z : Pt => (1 - d * z.1, z.2)) (J (p.1 + d, p.2)) := by
  simp only [halfGt, mem_ofPred_eq] at hp
  have : p.1 + d ≠ 0 := by linarith
  simp only [Psi, J]
  ext
  · simp only; field_simp; ring
  · simp only

/-- `Ψ_d` is a betweenness equivalence from `x > -d` onto `x < 1` (for `d > 0`). Hence `Ψ_d`
preserves visibility, islands and `𝓕` on `x > -d`. -/
theorem btwEquivOn_Psi {d : ℝ} (hd : 0 < d) :
    ∃ h : Pt → Pt, BtwEquivOn (Psi d) h (halfGt d) halfLtOne := by
  -- translation `T(x,y) = (x+d, y)`
  let T : Pt ≃ᵃ[ℝ] Pt := AffineEquiv.constVAdd ℝ Pt ((d, 0) : Pt)
  -- affine map `A(X,Y) = (1 - dX, Y)`
  let Al : Pt ≃ₗ[ℝ] Pt := LinearEquiv.prodCongr
    (LinearEquiv.smulOfNeZero ℝ ℝ (-d) (by linarith)) (LinearEquiv.refl ℝ ℝ)
  let A : Pt ≃ᵃ[ℝ] Pt := Al.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ Pt ((1, 0) : Pt))
  have hT : ∀ p : Pt, T p = (p.1 + d, p.2) := fun p => by
    simp [T, Prod.ext_iff, add_comm]
  have hTs : ∀ p : Pt, T.symm p = (p.1 - d, p.2) := fun p => by
    apply T.injective; rw [T.apply_symm_apply, hT]; simp
  have hA : ∀ z : Pt, A z = (1 - d * z.1, z.2) := fun z => by
    simp [A, Al, Prod.ext_iff]; ring
  have hAs : ∀ z : Pt, A.symm z = ((1 - z.1) / d, z.2) := fun z => by
    apply A.injective; rw [A.apply_symm_apply, hA]; ext <;> simp; field_simp; ring
  have e1 : BtwEquivOn T T.symm (halfGt d) rightHalf :=
    btwEquivOn_affineEquiv_restrict T
      (convex_halfSpace_gt (f := fun p : Pt => p.1) (LinearMap.fst ℝ ℝ ℝ).isLinear _)
      convex_rightHalf
      (fun p hp => by simp only [halfGt, rightHalf, mem_ofPred_eq, hT] at hp ⊢; linarith)
      (fun p hp => by simp only [halfGt, rightHalf, mem_ofPred_eq, hTs] at hp ⊢; linarith)
  have e3 : BtwEquivOn A A.symm rightHalf halfLtOne :=
    btwEquivOn_affineEquiv_restrict A convex_rightHalf
      (convex_halfSpace_lt (f := fun p : Pt => p.1) (LinearMap.fst ℝ ℝ ℝ).isLinear _)
      (fun p hp => by simp only [rightHalf, halfLtOne, mem_ofPred_eq, hA] at hp ⊢; nlinarith)
      (fun p hp => by
        simp only [rightHalf, halfLtOne, mem_ofPred_eq, hAs] at hp ⊢
        exact div_pos (by linarith) hd)
  refine ⟨_, (e1.comp (btwEquivOn_J.comp e3)).congr (fun p hp => ?_)⟩
  simp only [Function.comp_apply, hT, hA]
  exact (psi_eq d p hp).symm

/-! ### Explicit linear equivalences of the plane -/

/-- The linear map with matrix `[[a, b], [c, d]]`. -/
def mat2 (a b c d : ℝ) : Pt →ₗ[ℝ] Pt :=
  (a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ).prod
    (c • LinearMap.fst ℝ ℝ ℝ + d • LinearMap.snd ℝ ℝ ℝ)

@[simp] theorem mat2_apply (a b c d : ℝ) (p : Pt) :
    mat2 a b c d p = (a * p.1 + b * p.2, c * p.1 + d * p.2) := by
  simp [mat2]

/-- The invertible linear map with matrix `[[a, b], [c, d]]`. -/
noncomputable def mat2Equiv (a b c d : ℝ) (h : a * d - b * c ≠ 0) : Pt ≃ₗ[ℝ] Pt :=
  LinearEquiv.ofLinearMap (mat2 a b c d)
    (mat2 (d / (a * d - b * c)) (-b / (a * d - b * c)) (-c / (a * d - b * c))
      (a / (a * d - b * c)))
    (LinearMap.ext fun p => by
      have hinv := mul_inv_cancel₀ h
      simp only [LinearMap.coe_comp, Function.comp_apply, mat2_apply, LinearMap.id_coe, id_eq]
      refine Prod.ext ?_ ?_
      · dsimp only; linear_combination p.1 * hinv
      · dsimp only; linear_combination p.2 * hinv)
    (LinearMap.ext fun p => by
      have hinv := mul_inv_cancel₀ h
      simp only [LinearMap.coe_comp, Function.comp_apply, mat2_apply, LinearMap.id_coe, id_eq]
      refine Prod.ext ?_ ?_
      · dsimp only; linear_combination p.1 * hinv
      · dsimp only; linear_combination p.2 * hinv)

@[simp] theorem mat2Equiv_apply (a b c d : ℝ) (h : a * d - b * c ≠ 0) (p : Pt) :
    mat2Equiv a b c d h p = (a * p.1 + b * p.2, c * p.1 + d * p.2) := by
  simp [mat2Equiv, LinearEquiv.coe_ofLinearMap]

theorem mat2Equiv_symm_apply (a b c d : ℝ) (h : a * d - b * c ≠ 0) (p : Pt) :
    (mat2Equiv a b c d h).symm p =
      ((d * p.1 - b * p.2) / (a * d - b * c), (-c * p.1 + a * p.2) / (a * d - b * c)) := by
  simp only [mat2Equiv, LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap, mat2_apply]
  ext <;> ring

/-- The diagonal linear map `(x, y) ↦ (a x, d y)`. -/
noncomputable def diagEquiv (a d : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) : Pt ≃ₗ[ℝ] Pt :=
  mat2Equiv a 0 0 d (by simpa using mul_ne_zero ha hd)

@[simp] theorem diagEquiv_symm_apply (a d : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) (p : Pt) :
    (diagEquiv a d ha hd).symm p = (p.1 / a, p.2 / d) := by
  simp only [diagEquiv, mat2Equiv_symm_apply]
  ext <;> simp <;> field_simp

/-! ### Completing an affine coordinate -/

/-- A nonconstant affine coordinate is the first coordinate of an affine change of
coordinates. -/
theorem exists_affineEquiv_fst (s : Pt →ᵃ[ℝ] ℝ) {p q : Pt} (hpq : s p ≠ s q) :
    ∃ T : Pt ≃ᵃ[ℝ] Pt, ∀ z, (T z).1 = s z := by
  set α := s.linear (1, 0) with hα
  set β := s.linear (0, 1) with hβ
  have hlin : ∀ z : Pt, s.linear z = α * z.1 + β * z.2 := by
    intro z
    have : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hα, ← hβ]
    ring
  have hs : ∀ z, s z = s.linear z + s 0 := fun z => by
    have := congrFun s.decomp z
    simpa using this
  have hαβ : α ^ 2 + β ^ 2 ≠ 0 := by
    intro h0
    have hα0 : α = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    have hβ0 : β = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    apply hpq
    rw [hs p, hs q, hlin p, hlin q, hα0, hβ0]
    ring
  let L : Pt →ₗ[ℝ] Pt :=
    s.linear.prod ((-β) • LinearMap.fst ℝ ℝ ℝ + α • LinearMap.snd ℝ ℝ ℝ)
  have hL : ∀ z, L z = (α * z.1 + β * z.2, -β * z.1 + α * z.2) := by
    intro z
    simp [L, hlin]
  have hinj : Function.Injective L := by
    intro z w hzw
    rw [hL, hL, Prod.mk.injEq] at hzw
    obtain ⟨h1, h2⟩ := hzw
    have e1 : (α ^ 2 + β ^ 2) * (z.1 - w.1) = 0 := by linear_combination α * h1 - β * h2
    have e2 : (α ^ 2 + β ^ 2) * (z.2 - w.2) = 0 := by linear_combination β * h1 + α * h2
    ext
    · have := (mul_eq_zero.mp e1).resolve_left hαβ; linarith
    · have := (mul_eq_zero.mp e2).resolve_left hαβ; linarith
  refine ⟨(LinearEquiv.ofInjectiveEndo L hinj).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ Pt ((s 0, 0) : Pt)), fun z => ?_⟩
  have h1 : (LinearEquiv.ofInjectiveEndo L hinj) z = L z := rfl
  simp only [AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv, h1,
    AffineEquiv.constVAdd_apply, vadd_eq_add, Prod.fst_add, hL, hs z, hlin]
  ring

end BLBC
