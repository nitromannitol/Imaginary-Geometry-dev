import IGBlueprint.Lib.N35_3FinRebConj

/-!
# Node 35.3: the driver of the branch to the second target

Two radial flows whose domains correspond under one automorphism at all times up to `p` have drivers which correspond
under the moving automorphism, on lifted angles.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

namespace Reb

/-- The domains of the flow of `W'` correspond to those of `W` up to time `p`. -/
structure Chain (W W' : Angle) (a : ℂ) (θ : ℝ) (p : ℝ≥0) : Prop where
  cW : Continuous W
  cW' : Continuous W'
  ha : a ∈ radialDomain W p
  ne : a ≠ 0
  dom : ∀ t ≤ p, ∃ s : ℝ≥0, mob35 θ (cis (-θ) * a) '' radialDomain W' s = radialDomain W t
  zero : W' 0 = lift35 θ (cis (-θ) * a) (W 0)

variable {W W' : Angle} {a : ℂ} {θ : ℝ} {p : ℝ≥0}

/-- The algebra behind the change of driver. -/
theorem rate_radQ {q : ℂ} (hq : 1 - q ≠ 0) (hq' : 1 - star q ≠ 0) (_hn : 1 - q * star q ≠ 0) :
    ((rate q : ℝ) : ℂ)^2 * radQ (-(q * ((1 - star q)/(1 - q)))) =
      radQ q - Complex.I * (radialDerivFactor q).im := by
  have h1 : ((rate q : ℝ) : ℂ) = (1 - q * star q)/((1 - q)*(1 - star q)) := by
    unfold rate
    push_cast
    rw [← Complex.mul_conj, map_sub, map_one, ← Complex.star_def, ← Complex.ofReal_pow,
      ← star_mul_self, mul_comm (star q) q]
  have h2 : radQ (-(q * ((1 - star q)/(1 - q)))) = (1 - 2*q + q * star q)/(1 - q * star q) := by
    unfold radQ
    have e1 : 1 + -(q * ((1 - star q)/(1 - q))) = (1 - 2*q + q * star q)/(1 - q) := by
      field_simp
      ring
    have e2 : 1 - -(q * ((1 - star q)/(1 - q))) = (1 - q * star q)/(1 - q) := by
      field_simp
      ring
    rw [e1, e2, div_div_div_cancel_right₀ hq]
  have h3 : star (radialDerivFactor q) = 2/(1 - star q)^2 - 1 := by
    unfold radialDerivFactor
    rw [Complex.star_def, map_sub, map_div₀, map_pow, map_sub, map_one, Complex.conj_ofNat]
  rw [im_eq, h3, h1, h2]
  unfold radQ radialDerivFactor
  have hI := Complex.I_ne_zero
  field_simp
  ring

theorem radQ_inj {x y : ℂ} (hx : 1 - x ≠ 0) (hy : 1 - y ≠ 0) (h : radQ x = radQ y) : x = y := by
  unfold radQ at h
  rw [div_eq_div_iff hx hy] at h
  linear_combination h/2

theorem one_sub_ne' {z : ℂ} (hz : z ∈ D) : 1 - z ≠ 0 := fun h => by
  have := mem_D.1 hz
  rw [← sub_eq_zero.1 h, norm_one] at this
  exact lt_irrefl _ this

/-- The centre of the first disk seen from the second. -/
theorem tip_ratio {Θ : ℝ} {C : ℂ} (hC : C ∈ D) (w : ℝ) {q : ℂ}
    (hq : q = cis Θ * C * cis (-w)) :
    C * (mobi35 Θ C (cis w))⁻¹ = q * ((1 - star q)/(1 - q)) := by
  have h0 := cne Θ
  have h1 := cne w
  have hn : ‖cis (-Θ) * cis w‖ ≤ 1 := by rw [ncis, IGBlueprint.Lib.norm_cis]
  have h2 := sub_pos hC hn
  have h3 := star_ne_zero.2 h2
  rw [star_sub, star_one, star_mul, star_star, star_mul, cstar, cstar] at h3
  have e1 : 1 - q = 1 - (cis w)⁻¹ * (cis (-Θ))⁻¹ * C := by
    rw [hq, cneg, cneg, inv_inv]
    ring
  have e2 : star q = star C * (cis (-Θ) * cis w) := by
    rw [hq, star_mul, star_mul, cstar, cstar, cneg, cneg, inv_inv]
    ring
  rw [← e1] at h3
  rw [e2]
  unfold mobi35
  have e3 : cis (-Θ) * cis w - C = cis (-Θ) * cis w * (1 - q) := by
    rw [e1, cneg]
    field_simp
  have e4 : q = C * (cis (-Θ) * cis w)⁻¹ := by
    rw [hq, cneg, cneg, mul_inv, inv_inv]
    ring
  rw [e3, inv_div]
  have h4 := cne (-Θ)
  nth_rewrite 2 [e4]
  field_simp

namespace Chain

variable (h : Chain W W' a θ p)
include h

theorem clk_mono : MonotoneOn (clk W a) (Icc 0 (p:ℝ)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (contOn_clk h.cW h.ha) ?_ ?_
  · rw [interior_Icc]
    exact fun u hu => (hasDerivAt_clk h.cW h.ha hu).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro u hu
    rw [(hasDerivAt_clk h.cW h.ha hu).deriv]
    positivity

theorem clk_strict : StrictMonoOn (clk W a) (Icc 0 (p:ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (contOn_clk h.cW h.ha) ?_
  rw [interior_Icc]
  intro u hu
  rw [(hasDerivAt_clk h.cW h.ha hu).deriv]
  exact pow_pos (rate_pos (img_mem h.ha (Ioo_subset_Icc_self hu))) 2

theorem clk_nonneg {u : ℝ} (hu : u ∈ Icc 0 (p:ℝ)) : 0 ≤ clk W a u := by
  have h1 := h.clk_mono (left_mem_Icc.2 p.2) hu hu.1
  rwa [clk_zero h.ha] at h1

theorem cD : cis (-θ) * a ∈ D := by rw [mem_D, ncis]; exact mem_D.1 (dom_D h.ha)

/-- The two inverse maps at corresponding times. -/
theorem conj {t : ℝ≥0} (ht : t ≤ p) :
    mob35 θ (cis (-θ) * a) '' radialDomain W' (clk W a t).toNNReal = radialDomain W t ∧
    ∀ d ∈ D, mob35 θ (cis (-θ) * a) (radialInv W' (clk W a t).toNNReal d) =
      radialInv W t (mob35 (ang W a θ t) (cen W a θ t) d) := by
  obtain ⟨s, hs⟩ := h.dom t ht
  obtain ⟨h1, h2⟩ := conj_at h.cW h.cW' (dom_le h.ha ht) θ hs
  rw [← h1, Real.toNNReal_coe]
  exact ⟨hs, h2⟩

theorem pos_back {u : ℝ} (hu : u ∈ Icc 0 (p:ℝ)) :
    -(cis (-θ) * a) ∈ radialDomain W' (clk W a u).toNNReal ∧
      pos W' (-(cis (-θ) * a)) (clk W a u) = -cen W a θ u := by
  have hu' : (u.toNNReal : ℝ) = u := Real.coe_toNNReal _ hu.1
  have ht : u.toNNReal ≤ p := Real.toNNReal_le_iff_le_coe.2 hu.2
  obtain ⟨-, h1⟩ := h.conj ht
  rw [hu'] at h1
  have hC : cen W a θ u ∈ D := cen_mem h.ha θ hu.2
  have h2 := h1 _ (neg_mem hC)
  have h3 : mob35 (ang W a θ u) (cen W a θ u) (-cen W a θ u) = 0 := by simp [mob35]
  rw [h3, radialInv_zero (wc h.cW _)] at h2
  have hs := radialInv_spec (wc h.cW' (clk W a u).toNNReal) (neg_mem hC)
  have h4 := congrArg (mobi35 θ (cis (-θ) * a)) h2
  rw [mobi_mob h.cD (mem_D.1 (dom_D hs.1)).le, mobi_zero] at h4
  rw [h4] at hs
  exact hs

theorem cen_ne {u : ℝ} (hu : u ∈ Icc 0 (p:ℝ)) : cen W a θ u ≠ 0 := by
  have ht : u.toNNReal ≤ p := Real.toNNReal_le_iff_le_coe.2 hu.2
  intro h0
  have h1 : pos W a u = 0 := (mul_eq_zero.1 h0).resolve_left (cne _)
  have h2 := radialInv_radialMap (dom_le h.ha ht)
  rw [show radialMap W u.toNNReal a = 0 from h1, radialInv_zero (wc h.cW _)] at h2
  exact h.ne h2.symm

theorem cis_driver {u : ℝ} (hu : u ∈ Ioo 0 (p:ℝ)) :
    cis (W' (clk W a u).toNNReal) = cis (lift35 (ang W a θ u) (cen W a θ u) (W u.toNNReal)) := by
  have hu' := Ioo_subset_Icc_self hu
  have hC : cen W a θ u ∈ D := cen_mem h.ha θ hu.2.le
  set b := -(cis (-θ) * a) with hb
  have hp : b ∈ radialDomain W' (clk W a p).toNNReal := (h.pos_back (right_mem_Icc.2 p.2)).1
  have hcp : ((clk W a p).toNNReal : ℝ) = clk W a p := Real.coe_toNNReal _ (h.clk_nonneg (right_mem_Icc.2 p.2))
  have hS : clk W a u ∈ Ioo 0 ((clk W a p).toNNReal : ℝ) := by
    rw [hcp]
    constructor
    · have := h.clk_strict (left_mem_Icc.2 p.2) hu' hu.1
      rwa [clk_zero h.ha] at this
    · exact h.clk_strict hu' (right_mem_Icc.2 p.2) hu.2
  have d1 := (hasDerivAt_pos hp hS).scomp u (hasDerivAt_clk h.cW h.ha hu)
  have d2 := (hasDerivAt_cen h.cW h.ha θ hu).neg
  have d3 : HasDerivAt (fun x => -cen W a θ x) _ u := d1.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhds hu.1 hu.2) fun x hx => (h.pos_back hx).2.symm)
  have e := d3.unique d2
  set q := radialImageFactor W u a with hqd
  have hq : q ∈ D := img_mem h.ha hu'
  have hq1 := one_sub_ne' hq
  have hq2 : 1 - star q ≠ 0 := one_sub_ne' (by rw [mem_D, norm_star]; exact mem_D.1 hq)
  have hq3 : 1 - q * star q ≠ 0 := by
    refine one_sub_ne' ?_
    rw [mem_D, norm_mul, norm_star]
    nlinarith [mem_D.1 hq, norm_nonneg q]
  have hqe : q = cis (ang W a θ u) * cen W a θ u * cis (-W u.toNNReal) := by rw [mob_cen]; rfl
  have hr := tip_ratio hC (W u.toNNReal) hqe
  have hK := rate_radQ hq1 hq2 hq3
  rw [← hr] at hK
  rw [img_eq, (h.pos_back hu').2, Complex.real_smul, Complex.ofReal_pow, ← hK] at e
  have hC0 := h.cen_ne hu'
  have hrt : ((rate q : ℝ) : ℂ)^2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (rate_pos hq).ne')
  have e2 : radQ (-cen W a θ u * cis (-W' (clk W a u).toNNReal)) =
      radQ (-(cen W a θ u * (mobi35 (ang W a θ u) (cen W a θ u) (cis (W u.toNNReal)))⁻¹)) := by
    refine mul_left_cancel₀ hrt (mul_left_cancel₀ (neg_ne_zero.2 hC0) ?_)
    linear_combination e
  have hu1 : ‖mobi35 (ang W a θ u) (cen W a θ u) (cis (W u.toNNReal))‖ = 1 := by
    rw [← cis_lift hC, IGBlueprint.Lib.norm_cis]
  have e3 := radQ_inj (one_sub_ne' (by
      rw [mem_D, norm_mul, IGBlueprint.Lib.norm_cis, mul_one, norm_neg]; exact mem_D.1 hC))
    (one_sub_ne' (by
      rw [mem_D, norm_neg, norm_mul, norm_inv, hu1, inv_one, mul_one]; exact mem_D.1 hC)) e2
  rw [neg_mul, neg_inj] at e3
  have e4 := mul_left_cancel₀ hC0 e3
  rw [cneg] at e4
  rw [cis_lift hC]
  exact inv_injective e4

end Chain

end Reb

end IGBlueprint.Lib.N35_3
