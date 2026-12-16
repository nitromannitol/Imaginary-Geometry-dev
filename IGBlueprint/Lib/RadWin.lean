import IGBlueprint.Lib.SchrammWilson
import IGBlueprint.Lib.RadGen
import InteractingSLE.Foundations.Loewner.YuanCorollary13Slit
import QuantumZipper.Proofs.Thm18.ASepCentre

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.SW

open IGBlueprint IGBlueprint.Lib

/-! # Radial generation on a Schramm–Wilson window: domains and maps

On a window `[0, T]` of the radial driver `W`, the radial flow at every time `t ≤ T` is the
chart of the chordal flow at the chordal time `u t`, driven by `chordDriver`:
* `mem_radialDomain_iff`: `z` survives the radial flow to `t` iff its chart is outside the
  chordal hull at `u t`;
* `fwdMap_chart`: the centered chordal map at `u t` of the chart of `z` is the chart at time `t`
  of the radial map of `z`, centered at the chordal driver. -/

section Clock

variable {u : ℝ → ℝ} {T : ℝ}

theorem invClock_restrict (hT : 0 ≤ T) (hc : ContinuousOn u (Icc 0 T))
    (hm : StrictMonoOn u (Icc 0 T)) (h0 : u 0 = 0) {t : ℝ} (ht : t ∈ Icc 0 T) {v : ℝ}
    (hv : v ∈ Icc 0 (u t)) : invClock u t v = invClock u T v := by
  have hcT : ContinuousOn u (Icc 0 t) := hc.mono (Icc_subset_Icc_right ht.2)
  have h1 := invClock_spec ht.1 hcT h0 hv
  have hvT : v ∈ Icc 0 (u T) := ⟨hv.1, hv.2.trans
    (hm.monotoneOn ⟨ht.1, ht.2⟩ (right_mem_Icc.2 hT) ht.2)⟩
  have h2 := invClock_spec hT hc h0 hvT
  have hmem : invClock u t v ∈ Icc 0 T := ⟨h1.1.1, h1.1.2.trans ht.2⟩
  exact hm.injOn hmem h2.1 (h1.2.trans h2.2.symm)

end Clock

namespace IsWindow

variable {W : Angle} {T : ℝ} {θ A C u : ℝ → ℝ} (hw : IsWindow W T θ A C u)
include hw

/-- A window restricts to every initial interval. -/
theorem restrict {t : ℝ} (ht : t ∈ Icc 0 T) : IsWindow W t θ A C u := by
  have hs : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  exact ⟨ht.1, hw.cont.mono hs, fun s h => (hw.pole s (hs h)).mono hs, fun s h => hw.sep s (hs h),
    fun s h => hw.A_pos s (hs h), fun s h => (hw.A_deriv s (hs h)).mono hs,
    fun s h => (hw.C_deriv s (hs h)).mono hs, fun s h => (hw.u_deriv s (hs h)).mono hs, hw.u_zero⟩

theorem u_mem {t : ℝ} (ht : t ∈ Icc 0 T) : u t ∈ Icc 0 (u T) :=
  clock_mem hw.nonneg hw.strictMonoOn_u hw.u_zero ht

theorem chordDriver_restrict {t : ℝ} (ht : t ∈ Icc 0 T) {v : ℝ} (hv : v ∈ Icc 0 (u t)) :
    chordDriver A C θ W u t v = chordDriver A C θ W u T v := by
  have hwt := hw.restrict ht
  have hvT : v ∈ Icc 0 (u T) := ⟨hv.1, hv.2.trans (hw.u_mem ht).2⟩
  rw [hwt.chordDriver_eq hv, hw.chordDriver_eq hvT,
    invClock_restrict hw.nonneg hw.continuousOn_u hw.strictMonoOn_u hw.u_zero ht hv]

theorem chordDriver_zero : chordDriver A C θ W u T 0 = wch A C θ W 0 := by
  have := hw.chordDriver_clock (left_mem_Icc.2 hw.nonneg)
  rwa [hw.u_zero] at this

theorem mem_D_ne {ζ : ℂ} (hζ : ζ ∈ D) (a : ℝ) : cis a - ζ ≠ 0 := by
  intro h
  have : cis a = ζ := by linear_combination h
  have hn : ‖ζ‖ < 1 := by simpa [D, Metric.mem_ball, dist_zero_right] using hζ
  rw [← this, norm_cis] at hn
  exact lt_irrefl _ hn

theorem im_mob0_pos {z : ℂ} (hz : z ∈ D) : 0 < (mob (A 0) (C 0) (cis (θ 0)) z).im :=
  im_mob_pos (hw.A_pos 0 ⟨le_rfl, hw.nonneg⟩) (norm_cis _)
    (by simpa [D, Metric.mem_ball, dist_zero_right] using hz)

/-- Domain correspondence at every time of the window. -/
theorem diskSol_iff' {t : ℝ≥0} (ht : (t : ℝ) ≤ T) {z : ℂ} (hz : z ∈ D) :
    (∃ y, DiskSol W t z y) ↔ ∃ U, QuantumZipper.IsForwardSol (chordDriver A C θ W u T)
      (mob (A 0) (C 0) (cis (θ 0)) z) (u t) U := by
  have htm : (t : ℝ) ∈ Icc 0 T := ⟨t.coe_nonneg, ht⟩
  rw [(hw.restrict htm).diskSol_iff rfl hz]
  constructor
  · rintro ⟨U, hU⟩
    exact ⟨U, isForwardSol_congr (fun v hv => hw.chordDriver_restrict htm hv) hU⟩
  · rintro ⟨U, hU⟩
    exact ⟨U, isForwardSol_congr (fun v hv => (hw.chordDriver_restrict htm hv).symm) hU⟩

theorem mem_radialDomain_iff {t : ℝ≥0} (ht : (t : ℝ) ≤ T) {z : ℂ} (hz : z ∈ D) :
    z ∈ radialDomain W t ↔
      mob (A 0) (C 0) (cis (θ 0)) z ∉ QuantumZipper.fwdHull (chordDriver A C θ W u T) (u t) := by
  rw [InteractingSLE.YuanCorollary13.not_mem_fwdHull_iff hw.continuous_chordDriver
    (hw.u_mem ⟨t.coe_nonneg, ht⟩).1 (hw.im_mob0_pos hz)]
  exact hw.diskSol_iff' ht hz

/-- The chordal map of the chart is the chart of the radial map. -/
theorem fwdMap_chart {t : ℝ≥0} (ht : (t : ℝ) ≤ T) {z : ℂ} (hz : z ∈ radialDomain W t) :
    QuantumZipper.fwdMap (chordDriver A C θ W u T) (u t) (mob (A 0) (C 0) (cis (θ 0)) z) =
      mob (A t) (C t) (cis (θ t)) (radialMap W t z) - wch A C θ W t := by
  have htm : (t : ℝ) ∈ Icc 0 T := ⟨t.coe_nonneg, ht⟩
  have hwt := hw.restrict htm
  obtain ⟨y, hy⟩ := hz
  obtain ⟨hy0, hyD, hyd⟩ := hy
  have hξ : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt y (radField W s (y s)) (Icc 0 (t : ℝ)) s := hyd
  have hpξ : ∀ s ∈ Icc (0 : ℝ) t, cis (θ s) - y s ≠ 0 := fun s hs => hw.mem_D_ne (hyD hs) _
  have hwξ : ∀ s ∈ Icc (0 : ℝ) t, cis (W s.toNNReal) - y s ≠ 0 := fun s hs =>
    hw.mem_D_ne (hyD hs) _
  have hsol := hwt.isForwardSol_chart hξ hpξ hwξ
  have hsol' : QuantumZipper.IsForwardSol (chordDriver A C θ W u T)
      (mob (A 0) (C 0) (cis (θ 0)) z) (u t)
      (fun v => chart A C θ y (invClock u t v) - wch A C θ W (invClock u t v)) := by
    refine isForwardSol_congr (fun v hv => ?_) (by simpa only [chart, hy0] using hsol)
    rw [← hwt.chordDriver_eq hv, hw.chordDriver_restrict htm hv]
  have hutm : u t ∈ Icc 0 (u t) := ⟨(hw.u_mem htm).1, le_rfl⟩
  rw [QuantumZipper.ASep.fwdMap_eq_any hsol' hutm]
  have hinv : invClock u t (u t) = t :=
    invClock_clock hwt.nonneg hwt.continuousOn_u hwt.strictMonoOn_u hwt.u_zero
      (right_mem_Icc.2 hwt.nonneg)
  rw [hinv]
  have hmap : radialMap W t z = y t := by
    rw [radialMap_eq (⟨hy0, hyD, hyd⟩ : DiskSol W t z y)]
  rw [hmap]
  rfl

end IsWindow

/-! ### The Möbius chart near the boundary -/

theorem continuousAt_mob (A C : ℝ) {p ξ : ℂ} (h : p - ξ ≠ 0) : ContinuousAt (mob A C p) ξ := by
  unfold mob
  refine (continuousAt_const.mul ((continuousAt_const.mul (continuousAt_const.add
    continuousAt_id)).div (continuousAt_const.sub continuousAt_id) h)).add continuousAt_const

theorem tendsto_mob_pole {A C : ℝ} (hA : A ≠ 0) {p : ℂ} (hp : ‖p‖ = 1) :
    Tendsto (mob A C p) (𝓝[≠] p) (Bornology.cobounded ℂ) := by
  -- the distance to the pole tends to `0⁺`
  have hd : Tendsto (fun ξ : ℂ => ‖p - ξ‖) (𝓝[≠] p) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun ξ : ℂ => ‖p - ξ‖) (𝓝 p) (𝓝 ‖p - p‖) :=
        ((continuous_const.sub continuous_id).norm).tendsto p
      rw [sub_self, norm_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ξ hξ
      exact norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hξ))
  have hinv : Tendsto (fun ξ : ℂ => ‖p - ξ‖⁻¹) (𝓝[≠] p) atTop := tendsto_inv_nhdsGT_zero.comp hd
  -- near the pole `‖p + ξ‖ ≥ 1`
  have hnear : ∀ᶠ ξ in 𝓝[≠] p, 1 ≤ ‖p + ξ‖ := by
    have hc : Tendsto (fun ξ : ℂ => ‖p + ξ‖) (𝓝[≠] p) (𝓝 ‖p + p‖) :=
      ((continuous_const.add continuous_id).norm.tendsto p).mono_left nhdsWithin_le_nhds
    have h2 : ‖p + p‖ = 2 := by rw [← two_mul, norm_mul, hp]; norm_num
    rw [h2] at hc
    exact hc.eventually (le_mem_nhds (by norm_num))
  have hlow : Tendsto (fun ξ : ℂ => |A| * ‖p - ξ‖⁻¹ - |C|) (𝓝[≠] p) atTop :=
    tendsto_atTop_add_const_right _ _ (hinv.const_mul_atTop (abs_pos.2 hA))
  have hnorm : Tendsto (fun ξ : ℂ => ‖mob A C p ξ‖) (𝓝[≠] p) atTop := by
    refine tendsto_atTop_mono' _ ?_ hlow
    filter_upwards [hnear, self_mem_nhdsWithin] with ξ h1 hξ
    have hne : ‖p - ξ‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm hξ))
    have hmain : ‖(A : ℂ) * (I * (p + ξ) / (p - ξ))‖ = |A| * ‖p + ξ‖ * ‖p - ξ‖⁻¹ := by
      rw [norm_mul, norm_div, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        one_mul, div_eq_mul_inv, mul_assoc]
    have htri : ‖(A : ℂ) * (I * (p + ξ) / (p - ξ))‖ - ‖(C : ℂ)‖ ≤ ‖mob A C p ξ‖ := by
      have e : mob A C p ξ - C = (A : ℂ) * (I * (p + ξ) / (p - ξ)) := by unfold mob; ring
      have := norm_sub_le (mob A C p ξ) (C : ℂ)
      rw [e] at this
      linarith
    rw [hmain, Complex.norm_real, Real.norm_eq_abs] at htri
    have hpos : 0 ≤ ‖p - ξ‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
    have : |A| * ‖p - ξ‖⁻¹ ≤ |A| * ‖p + ξ‖ * ‖p - ξ‖⁻¹ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hpos h1) (abs_nonneg A)
    linarith
  simpa only [comap_norm_atTop] using tendsto_comap_iff.2 hnorm

theorem continuousOn_mobInv {A C : ℝ} (hA : 0 < A) (p : ℂ) :
    ContinuousOn (mobInv A C p) QuantumZipper.Hbar := by
  intro w hw
  have hne : (w - C) / A + I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    rw [Complex.add_im, im_q, Complex.I_im, Complex.zero_im] at this
    have hw' : 0 ≤ w.im := hw
    have : 0 ≤ w.im / A := div_nonneg hw' hA.le
    linarith
  unfold mobInv
  refine ContinuousAt.continuousWithinAt ?_
  refine continuousAt_const.mul (ContinuousAt.div ?_ ?_ hne)
  · exact ((continuousAt_id.sub continuousAt_const).div_const _).sub continuousAt_const
  · exact ((continuousAt_id.sub continuousAt_const).div_const _).add continuousAt_const

theorem tendsto_mobInv_cobounded {A C : ℝ} (hA : 0 < A) (p : ℂ) :
    Tendsto (mobInv A C p) (Bornology.cobounded ℂ) (𝓝 p) := by
  have hq : Tendsto (fun w : ℂ => (w - C) / A) (Bornology.cobounded ℂ)
      (Bornology.cobounded ℂ) := by
    have h1 : Tendsto (fun w : ℂ => ‖w‖) (Bornology.cobounded ℂ) atTop :=
      tendsto_norm_cobounded_atTop
    have h2 : Tendsto (fun w : ℂ => (‖w‖ - ‖(C : ℂ)‖) / A) (Bornology.cobounded ℂ) atTop :=
      (tendsto_atTop_add_const_right _ _ h1).atTop_div_const hA
    have h3 : Tendsto (fun w : ℂ => ‖(w - C) / A‖) (Bornology.cobounded ℂ) atTop := by
      refine tendsto_atTop_mono (fun w => ?_) h2
      rw [norm_div, show ‖(A : ℂ)‖ = A by simp [abs_of_pos hA]]
      exact div_le_div_of_nonneg_right (norm_sub_norm_le w (C : ℂ)) hA.le
    simpa only [comap_norm_atTop] using tendsto_comap_iff.2 h3
  have hinv : Tendsto (fun w : ℂ => ((w - C) / A)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp hq
  have hlim : Tendsto (fun w : ℂ => p * ((1 - I * ((w - C) / A)⁻¹) / (1 + I * ((w - C) / A)⁻¹)))
      (Bornology.cobounded ℂ) (𝓝 (p * ((1 - I * 0) / (1 + I * 0)))) :=
    tendsto_const_nhds.mul (((tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)).div
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv))) (by simp))
  simp only [mul_zero, sub_zero, add_zero, div_one, mul_one] at hlim
  refine hlim.congr' ?_
  have hbig : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, (w - C) / A ≠ 0 :=
    hq.eventually (Bornology.eventually_ne_cobounded 0)
  filter_upwards [hbig] with w hw
  unfold mobInv
  congr 1
  set q := (w - C) / (A : ℂ)
  have e1 : 1 - I * q⁻¹ = (q - I) * q⁻¹ := by field_simp
  have e2 : 1 + I * q⁻¹ = (q + I) * q⁻¹ := by field_simp
  rw [e1, e2, mul_div_mul_right _ _ (inv_ne_zero hw)]

end IGBlueprint.Lib.SW
