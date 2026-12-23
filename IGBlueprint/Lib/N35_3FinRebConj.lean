import IGBlueprint.Lib.N35_3FinRebFlow
import IGBlueprint.Lib.N28_2AccessBoundary

/-!
# Node 35.3: two normalized charts of one domain

If the automorphism `mob35 θ c` carries the domain of a second radial flow at time `s` to the domain of the first at
time `t`, then `s` is the value of the clock and the two inverse maps differ by the moving automorphism.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

namespace Reb

variable {W W' : Angle} {a : ℂ}

theorem deriv_inv_pos (hW : Continuous W) {t : ℝ≥0} (ha : a ∈ radialDomain W t) :
    HasDerivAt (radialInv W t) (Complex.exp (-ldr W a t)) (pos W a t) := by
  have hc := wc hW t
  have hp := pos_mem ha (le_refl (t:ℝ))
  have h1 := radialMap_deriv_inverse hc ha
  have h2 := radialMap_deriv_exp_integral hc ha
  rw [h1.deriv] at h2
  have h3 := ((radialInv_differentiableOn hc).differentiableAt (RadGen.isOpen_D.mem_nhds hp)).hasDerivAt
  refine h3.congr_deriv ?_
  have e : pos W a t = radialMap W t a := by rw [pos, Real.toNNReal_coe]
  rw [Complex.exp_neg, e]
  exact inv_eq_iff_eq_inv.1 h2

theorem inv_pos_eq {t : ℝ≥0} (ha : a ∈ radialDomain W t) :
    radialInv W t (pos W a t) = a := by
  rw [pos, Real.toNNReal_coe]
  exact radialInv_radialMap ha

/-- The exponential of the logarithmic derivative, its phase removed. -/
theorem phase (θ : ℝ) (u : ℝ) :
    cis (-θ) * Complex.exp (-ldr W a u) * cis (ang W a θ u) = Complex.exp ((-(ldr W a u).re : ℝ) : ℂ) := by
  unfold cis ang
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination Complex.re_add_im (ldr W a u)

theorem conj_at (hW : Continuous W) (hW' : Continuous W') {t s : ℝ≥0} (ha : a ∈ radialDomain W t) (θ : ℝ)
    (hdom : mob35 θ (cis (-θ) * a) '' radialDomain W' s = radialDomain W t) :
    (s:ℝ) = clk W a t ∧ ∀ d ∈ D, mob35 θ (cis (-θ) * a) (radialInv W' s d) =
      radialInv W t (mob35 (ang W a θ t) (cen W a θ t) d) := by
  have hc := wc hW t
  have hc' := wc hW' s
  have h0 : (0:ℂ) ∈ D := mem_ball_self one_pos
  have haD := dom_D ha
  set c := cis (-θ) * a with hcd
  have hcD : c ∈ D := by rw [mem_D, hcd, ncis]; exact mem_D.1 haD
  set Θ := ang W a θ t with hΘ
  set C := cen W a θ t with hC
  have hCD : C ∈ D := cen_mem ha θ le_rfl
  set p : ℂ → ℂ := fun d => mobi35 θ c (radialInv W t (mob35 Θ C d)) with hp
  have hbij := RadGen.bijOn_radialInv hc
  have hbij' := RadGen.bijOn_radialInv hc'
  have hle : ∀ {z : ℂ}, z ∈ D → ‖z‖ ≤ 1 := fun hz => (mem_D.1 hz).le
  have hdt : ∀ {z}, z ∈ radialDomain W t → z ∈ D := fun hz => dom_D hz
  have hm : ∀ d ∈ D, radialInv W t (mob35 Θ C d) ∈ radialDomain W t := fun d hd => hbij.mapsTo (mob_lt hCD hd)
  have hpd : DifferentiableOn ℂ p (ball 0 1) := by
    intro d hd
    have h1 := (hasDerivAt_mob (θ := Θ) hCD (hle hd)).differentiableAt
    have h2 := (radialInv_differentiableOn hc).differentiableAt (RadGen.isOpen_D.mem_nhds (mob_lt (θ := Θ) hCD hd))
    have h3 := (hasDerivAt_mobi (θ := θ) hcD (hle (hdt (hm d hd)))).differentiableAt
    exact ((h3.comp _ h2).comp d h1).differentiableWithinAt
  have hpi : InjOn p (ball 0 1) := by
    intro x hx y hy h
    have h1 := congrArg (mob35 θ c) h
    simp only [hp] at h1
    rw [mob_mobi hcD (hle (hdt (hm x hx))), mob_mobi hcD (hle (hdt (hm y hy)))] at h1
    have h2 := hbij.injOn (mob_lt hCD hx) (mob_lt hCD hy) h1
    have h3 := congrArg (mobi35 Θ C) h2
    rwa [mobi_mob hCD (hle hx), mobi_mob hCD (hle hy)] at h3
  have hp0 : p 0 = 0 := by
    simp only [hp]
    rw [mob_zero, hC, hΘ, mob_cen, inv_pos_eq ha]
    have h1 := mobi_mob (θ := θ) hcD (d := 0) (by simp)
    rwa [mob_zero, hcd, cneg, mul_inv_cancel_left₀ (cne θ), ← cneg, ← hcd] at h1
  have him : radialInv W' s '' ball 0 1 = p '' ball 0 1 := by
    rw [show radialInv W' s '' ball 0 1 = radialDomain W' s from hbij'.image_eq]
    ext x
    constructor
    · intro hx
      have h1 : mob35 θ c x ∈ radialDomain W t := hdom ▸ mem_image_of_mem _ hx
      obtain ⟨y, hy, hye⟩ := hbij.surjOn h1
      refine ⟨mobi35 Θ C y, mobi_lt hCD hy, ?_⟩
      simp only [hp]
      rw [mob_mobi hCD (hle hy), hye, mobi_mob hcD (hle (dom_D hx))]
    · rintro ⟨d, hd, rfl⟩
      have h1 := hm d hd
      rw [← hdom] at h1
      obtain ⟨x, hx, hxe⟩ := h1
      simp only [hp]
      rwa [← hxe, mobi_mob hcD (hle (dom_D hx))]
  obtain ⟨l, hl, hle'⟩ := N28_2.eq_rotation_of_same_image (radialInv_differentiableOn hc') hpd hbij'.injOn hpi
    (radialInv_zero hc') hp0 him
  -- the derivatives at the centre
  have hn1 : (1:ℂ) - star c * c ≠ 0 := one_sub_star_ne hcD
  have hP : HasDerivAt p (Complex.exp ((-(clk W a t) : ℝ) : ℂ)) 0 := by
    have h1 := hasDerivAt_mob (θ := Θ) hCD (d := 0) (by simp)
    have e1 : mob35 Θ C 0 = pos W a t := by rw [mob_zero]; exact mob_cen θ t
    have h2 := deriv_inv_pos hW ha
    rw [← e1] at h2
    have e2 : radialInv W t (mob35 Θ C 0) = a := by rw [e1, inv_pos_eq ha]
    have h3 := hasDerivAt_mobi (θ := θ) hcD (y := a) (hle haD)
    rw [← e2] at h3
    refine ((h3.comp _ h2).comp 0 h1).congr_deriv ?_
    rw [e2, ← hcd, mul_zero, add_zero, one_pow, div_one, star_mul_self, star_mul_self]
    have e3 : ‖C‖ = ‖pos W a t‖ := by rw [hC, cen, ncis]
    have e4 : ‖c‖ = ‖a‖ := by rw [hcd, ncis]
    rw [e3, e4]
    have p1 := one_sub_sq_pos ha (le_refl (t:ℝ))
    have p2 : 0 < 1 - ‖a‖^2 := by nlinarith [norm_nonneg a, mem_D.1 haD]
    have e5 : Real.exp (-(clk W a t)) = Real.exp (-(ldr W a t).re) * ((1 - ‖pos W a t‖^2)/(1 - ‖a‖^2)) := by
      rw [clk, show -((ldr W a t).re + Real.log (1 - ‖a‖^2) - Real.log (1 - ‖pos W a t‖^2)) =
        -(ldr W a t).re + (Real.log (1 - ‖pos W a t‖^2) - Real.log (1 - ‖a‖^2)) by ring, Real.exp_add,
        Real.exp_sub, Real.exp_log p1, Real.exp_log p2]
    rw [← Complex.ofReal_exp, e5, Complex.ofReal_mul, Complex.ofReal_exp, ← phase θ t]
    have p3 : ((1:ℂ) - ((‖a‖^2 : ℝ) : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.2 p2.ne'
    push_cast at p3 ⊢
    field_simp
    rw [hΘ]
    ring
  have hG : HasDerivAt (radialInv W' s) (Complex.exp ((-(s:ℝ) : ℝ) : ℂ)) 0 := by
    rw [Complex.ofReal_neg]
    exact radialInv_hasDerivAt_zero hc'
  have hE : HasDerivAt (radialInv W' s) (Complex.exp ((-(clk W a t) : ℝ) : ℂ) * l) 0 := by
    have h1 : HasDerivAt (fun z : ℂ => l * z) l 0 := by simpa using (hasDerivAt_id (0:ℂ)).const_mul l
    have h2 : HasDerivAt p (Complex.exp ((-(clk W a t) : ℝ) : ℂ)) (l * 0) := by rwa [mul_zero]
    refine (h2.comp 0 h1).congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem (RadGen.isOpen_D.mem_nhds h0) fun z hz => hle' z hz
  have hk := hG.unique hE
  rw [← Complex.ofReal_exp, ← Complex.ofReal_exp] at hk
  have hk1 := congrArg norm hk
  rw [norm_mul, hl, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le] at hk1
  have hs := Real.exp_injective hk1
  have hs' : (s:ℝ) = clk W a t := by linarith
  refine ⟨hs', fun d hd => ?_⟩
  have hl1 : l = 1 := by
    rw [hk1] at hk
    exact (mul_eq_left₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')).1 hk.symm
  have h4 := hle' d hd
  rw [hl1, one_mul] at h4
  rw [h4]
  exact mob_mobi hcD (hle (hdt (hm d hd)))

end Reb

end IGBlueprint.Lib.N35_3
