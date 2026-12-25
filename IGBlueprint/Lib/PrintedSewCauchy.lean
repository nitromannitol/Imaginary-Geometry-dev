import Mathlib
import IGBlueprint.Lib.PrintedSewSolve

/-! # Sewing a sphere: Cauchy's theorem along the curve

For `H` holomorphic on the inner side and the curve, the integral of `H` along the curve
vanishes. The Cauchy transforms on two nearby circles glue to an entire function vanishing at
infinity. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real Interval

namespace IGBlueprint.PrintedIV.Sew

namespace Annular

variable {phi : ℂ → ℂ} {a b : ℝ} (A : Annular phi a b)
include A

theorem curve_cauchy (hor : (inside phi).Nonempty) {r1 r2 : ℝ} (h0 : 0 < r1) (ha1 : a < r1)
    (h1 : r1 < 1) (h2 : 1 < r2) (hb2 : r2 < b) {H : ℂ → ℂ}
    (hH : ∀ u ∈ inside phi ∪ phi '' ann r1 r2, DifferentiableAt ℂ H u) :
    (∮ w in C(0, 1), H (phi w) * deriv phi w) = 0 := by
  have hsub : ann r1 r2 ⊆ ann a b := fun w hw => ⟨ha1.trans hw.1, hw.2.trans hb2⟩
  have A' : Annular phi r1 r2 := ⟨h1, h2, A.hd.mono hsub, A.hi.mono hsub⟩
  set f : ℂ → ℂ := fun z => H (phi z) with hfdef
  have hf : DifferentiableOn ℂ f (ann r1 r2) := by
    intro z hz
    have h3 : DifferentiableAt ℂ H (phi z) := hH _ (Or.inr ⟨z, hz, rfl⟩)
    exact (h3.comp z (A.hd.differentiableAt
      ((isOpen_ann a b).mem_nhds (hsub hz)))).differentiableWithinAt
  set s := (r1 + 1) / 2 with hs
  set t := (1 + r2) / 2 with ht
  have hs0 : 0 < s := by rw [hs]; linarith
  have hsr : r1 < s := by rw [hs]; linarith
  have hs1 : s < 1 := by rw [hs]; linarith
  have ht1 : 1 < t := by rw [ht]; linarith
  have htr : t < r2 := by rw [ht]; linarith
  have ht0 : (0:ℝ) ≤ t := zero_le_one.trans ht1.le
  set m : ℂ → ℂ := fun w => f w * deriv phi w with hm
  have hsU : ∀ x : ℝ, r1 < x → x < r2 → sphere (0:ℂ) x ⊆ ann r1 r2 := by
    intro x hx1 hx2 w hw
    have : ‖w‖ = x := mem_sphere_zero_iff_norm.1 hw
    exact ⟨this.symm ▸ hx1, this.symm ▸ hx2⟩
  have hmc : ∀ x : ℝ, r1 < x → x < r2 → ContinuousOn m (sphere 0 x) := fun x hx1 hx2 =>
    (hf.continuousOn.mono (hsU x hx1 hx2)).mul
      (A'.continuousOn_deriv.mono (hsU x hx1 hx2))
  have msc := hmc s hsr (hs1.trans h2)
  have mtc := hmc t (h1.trans ht1) htr
  obtain ⟨hin, hout, hcases⟩ := A.sides hor
  -- the two transforms differ by `H` on the collar
  have hcollar : ∀ z ∈ ann s t, cau phi m t (phi z) - H (phi z) = cau phi m s (phi z) := by
    intro z hz
    have e1 := A'.split_disk hf hs0 hsr hs1 ht1 htr hz
    have e2 := A'.split_curve hf hs0 hsr hs1 ht1 htr hz (hs1.trans ht1).le le_rfl hz.2.ne
    have e3 := A'.split_curve hf hs0 hsr hs1 ht1 htr hz le_rfl (hs1.trans ht1).le hz.1.ne'
    rw [e2, e3]
    have e4 : H (phi z) = cau id f t z - cau id f s z := e1
    rw [e4]
    ring
  classical
  set Φ : ℂ → ℂ := fun u =>
    if u ∈ inside phi then cau phi m t u - H u else cau phi m s u with hΦ
  have hsr2 : s < r2 := hs1.trans h2
  have hsb : s < b := hsr2.trans hb2
  have has : a < s := ha1.trans hsr
  have hat : a < t := A.ha.trans ht1
  have htb : t < b := htr.trans hb2
  have hsnorm : ∀ x : ℝ, a < x → x < b → x ≠ 1 → 0 ≤ x → ∀ u, u ∈ phi '' sphere 0 x →
      (x < 1 → u ∈ inside phi) ∧ (1 < x → u ∉ curve phi ∧ wind phi u = 0) := by
    rintro x hxa hxb - hx0 u ⟨w, hw, rfl⟩
    have hwn : ‖w‖ = x := mem_sphere_zero_iff_norm.1 hw
    exact ⟨fun h => hin w (by rw [hwn]; exact hxa) (norm_nonneg w) (by rw [hwn]; exact h),
      fun h => hout w (by rw [hwn]; exact h) (by rw [hwn]; exact hxb)⟩
  have hsopen : IsOpen (inside phi) := by
    have e : inside phi = {u | u ∉ curve phi ∧ wind phi u = 1} := by
      ext u
      exact mem_inside_iff phi u
    rw [e]
    exact A.isOpen_side 1
  have houter : ∀ u, u ∉ curve phi → u ∉ inside phi → wind phi u = 0 := by
    intro u hu hni
    rcases hcases u hu with h | h
    · exact absurd ((mem_inside_iff phi u).2 ⟨hu, h⟩) hni
    · exact h
  have hΦd : Differentiable ℂ Φ := by
    intro u
    by_cases hu : u ∈ inside phi
    · have hut : u ∉ phi '' sphere 0 t := fun h => by
        have h3 := (hsnorm t hat htb ht1.ne' ht0 u h).2 ht1
        exact one_ne_zero (((mem_inside_iff phi u).1 hu).2.symm.trans h3.2)
      have hd := (A.differentiableAt_cau_phi ht0 hat htb mtc hut).sub (hH u (Or.inl hu))
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [hsopen.mem_nhds hu] with v hv
      simp only [hΦ, if_pos hv, Pi.sub_apply]
    · by_cases huc : u ∈ curve phi
      · obtain ⟨z0, hz0, rfl⟩ := huc
        have hz0n : ‖z0‖ = 1 := mem_sphere_zero_iff_norm.1 hz0
        have hz0m : z0 ∈ ann s t := ⟨hz0n.symm ▸ hs1, hz0n.symm ▸ ht1⟩
        have hstU : ann s t ⊆ ann a b := fun w hw => ⟨has.trans hw.1, hw.2.trans htb⟩
        have hus : phi z0 ∉ phi '' sphere 0 s := fun h => by
          obtain ⟨w, hw, he⟩ := h
          have hwn : ‖w‖ = s := mem_sphere_zero_iff_norm.1 hw
          have hwU : w ∈ ann a b := ⟨by rw [hwn]; exact has, by rw [hwn]; exact hsb⟩
          have := A.hi hwU (A.sphere_subset A.ha A.hb hz0) he
          exact hs1.ne (hwn.symm.trans (this.symm ▸ hz0n))
        have hd := A.differentiableAt_cau_phi hs0.le has hsb msc hus
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [(A.isOpen_image (isOpen_ann s t) hstU).mem_nhds
          (mem_image_of_mem phi hz0m)] with v hv
        obtain ⟨z, hz, rfl⟩ := hv
        by_cases h : phi z ∈ inside phi
        · simp only [hΦ, if_pos h]
          exact hcollar z hz
        · simp only [hΦ, if_neg h]
      · have huo : u ∈ {u | u ∉ curve phi ∧ wind phi u = 0} := ⟨huc, houter u huc hu⟩
        have hus : u ∉ phi '' sphere 0 s := fun h =>
          hu ((hsnorm s has hsb hs1.ne hs0.le u h).1 hs1)
        have hd := A.differentiableAt_cau_phi hs0.le has hsb msc hus
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [(A.isOpen_side 0).mem_nhds huo] with v hv
        have h : v ∉ inside phi := fun h =>
          one_ne_zero (((mem_inside_iff phi v).1 h).2.symm.trans hv.2)
        simp only [hΦ, if_neg h]
  obtain ⟨R, hR0, hR⟩ := A.exists_far
  have hfar : ∀ᶠ u in cocompact ℂ, u ∉ inside phi := by
    filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop R] with u hu h
    exact one_ne_zero (((mem_inside_iff phi u).1 h).2.symm.trans (hR u hu).2)
  have hΦ0 : Tendsto Φ (cocompact ℂ) (𝓝 0) := by
    refine (A.tendsto_cau_phi hs0.le has hsb msc).congr' ?_
    filter_upwards [hfar] with u hu
    simp only [hΦ, if_neg hu]
  have hzero : ∀ u, Φ u = 0 := fun u => hΦd.apply_eq_of_tendsto_cocompact u hΦ0
  -- so the transform vanishes far away, and therefore the integral vanishes
  have hmsU : sphere (0:ℂ) s ⊆ ann a b := (hsU s hsr hsr2).trans hsub
  have hlim := tendsto_circle_cauchy (q := phi) (m := fun w => m w * phi w) hs0.le
    (A.continuousOn.mono hmsU) (msc.mul (A.continuousOn.mono hmsU))
  have hev : ∀ᶠ u in cocompact ℂ,
      (∮ w in C(0, s), m w) = ∮ w in C(0, s), m w * phi w / (phi w - u) := by
    filter_upwards [hfar, (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop R]
      with u hu huR
    have hus : u ∉ phi '' sphere 0 s := fun h =>
      hu ((hsnorm s has hsb hs1.ne hs0.le u h).1 hs1)
    have hne : ∀ w ∈ sphere (0:ℂ) s, phi w - u ≠ 0 := fun w hw h =>
      hus ⟨w, hw, sub_eq_zero.1 h⟩
    have h3 : cau phi m s u = 0 := by
      have := hzero u
      simpa only [hΦ, if_neg hu] using this
    have h4 : (∮ w in C(0, s), m w / (phi w - u)) = 0 := by
      have hc : (2 * π * I : ℂ)⁻¹ ≠ 0 := inv_ne_zero Complex.two_pi_I_ne_zero
      exact (mul_eq_zero.1 h3).resolve_left hc
    have i1 : CircleIntegrable m 0 s := msc.circleIntegrable hs0.le
    have i2 : CircleIntegrable (fun w => u * (m w / (phi w - u))) 0 s :=
      (continuousOn_const.mul (msc.div ((A.continuousOn.mono hmsU).sub continuousOn_const)
        hne)).circleIntegrable hs0.le
    have e : EqOn (fun w => m w * phi w / (phi w - u))
        (fun w => m w + u * (m w / (phi w - u))) (sphere 0 s) := by
      intro w hw
      have := hne w hw
      field_simp
      ring
    rw [circleIntegral.integral_congr hs0.le e, circleIntegral.integral_add i1 i2,
      circleIntegral.integral_const_mul, h4, mul_zero, add_zero]
  have hms : (∮ w in C(0, s), m w) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hlim
  have hmd : DifferentiableOn ℂ m (ann r1 r2) :=
    hf.mul (((A'.hd.analyticOnNhd (isOpen_ann r1 r2)).deriv).differentiableOn)
  have h5 := A'.circle_annulus_eq hs0 hsr hs1 ht1 htr hmd le_rfl hs1.le ht1.le
  exact h5.trans hms

end Annular

end IGBlueprint.PrintedIV.Sew
