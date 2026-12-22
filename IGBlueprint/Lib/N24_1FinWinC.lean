import IGBlueprint.Lib.N24_1FinWinB
import IGBlueprint.Lib.N21_1SurvivorMean

/-!
# Node 24.1: the two logarithms and the profile of the pole, integrated
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric
open QuantumZipper (fwdMap fwdHull logDerivFwd)
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N24_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.N21_1Pair
  IGBlueprint.Lib.N21_1Survivor

variable {W : Angle} {T : ℝ} {θ A C u : ℝ → ℝ}

/-- A time integral of a function of the radial image. -/
theorem hasDerivWithinAt_radialInt {F : ℂ → ℂ} (hF : ContinuousOn F D) {t : ℝ≥0}
    (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (t : ℝ))) {ζ : ℂ}
    (hζ : ζ ∈ radialDomain W t) {s : ℝ} (hs : s ∈ Icc 0 (t : ℝ)) :
    HasDerivWithinAt (fun s => ∫ v in (0 : ℝ)..s, F (radialImageFactor W v ζ))
      (F (radialImageFactor W s ζ)) (Icc 0 (t : ℝ)) s := by
  have hg : ContinuousOn (fun v => F (radialImageFactor W v ζ)) (Icc 0 (t : ℝ)) :=
    hF.comp (image_continuousOn hW hζ) (image_mapsTo hζ)
  have : Fact (s ∈ Icc 0 (t : ℝ)) := ⟨hs⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hg.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc _) (hg _ hs)

theorem im_deriv {f : ℝ → ℂ} {f' : ℂ} {S : Set ℝ} {s : ℝ} (h : HasDerivWithinAt f f' S s) :
    HasDerivWithinAt (fun s => (f s).im) f'.im S s :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt s h

theorem re_deriv {f : ℝ → ℂ} {f' : ℂ} {S : Set ℝ} {s : ℝ} (h : HasDerivWithinAt f f' S s) :
    HasDerivWithinAt (fun s => (f s).re) f'.re S s :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s h

theorem mem_D_of_dom {t : ℝ≥0} {ζ : ℂ} (hζ : ζ ∈ radialDomain W t) : ζ ∈ D := by
  obtain ⟨y, hy0, hyD, -⟩ := hζ
  rw [← hy0]; exact hyD ⟨le_rfl, t.coe_nonneg⟩

variable (hw : IsWindow W T θ A C u)
include hw

/-- The chart point of a surviving point lies off the chordal hull. -/
theorem chart_mem {t : ℝ≥0} (ht : (t : ℝ) ≤ T) {ζ : ℂ} (hζ : ζ ∈ radialDomain W t) :
    mob (A 0) (C 0) (cis (θ 0)) ζ ∈
      QuantumZipper.H \ fwdHull (chordDriver A C θ W u T) (u t) :=
  ⟨hw.im_mob0_pos (mem_D_of_dom hζ),
    (hw.mem_radialDomain_iff ht (mem_D_of_dom hζ)).1 hζ⟩

theorem uderiv_rel {t : ℝ≥0} (ht : (t : ℝ) ≤ T) {ζ : ℂ} (hζ : ζ ∈ radialDomain W t) {s : ℝ}
    (hs : s ∈ Icc 0 (t : ℝ)) :
    ((udot A θ W s : ℝ) : ℂ) * (2 / Ph W T θ A C u ζ s ^ 2) =
      (A s * (1 + (zc θ W s : ℂ) ^ 2) / Ph W T θ A C u ζ s) ^ 2 / 2 := by
  have h0 := (point_facts hw ht hζ hs).2.1
  rw [uderiv_eq]
  field_simp
  ring

/-- **The derivative logarithms.** -/
theorem logDeriv_window {t : ℝ≥0} (ht : (t : ℝ) ≤ T) {ζ : ℂ} (hζ : ζ ∈ radialDomain W t) :
    (logDerivFwd (chordDriver A C θ W u T) (u t) (mob (A 0) (C 0) (cis (θ 0)) ζ)).im =
      (logDeriv (radialDomain W t) (radialMap W t) t ζ).im -
        (θ t + 2 * (Complex.log (1 - hp W θ ζ t)).im) +
        (θ 0 + 2 * (Complex.log (1 - hp W θ ζ 0)).im) := by
  have htT : (t : ℝ) ∈ Icc 0 T := ⟨t.coe_nonneg, ht⟩
  have hWt : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (t : ℝ)) :=
    hw.cont.mono (Icc_subset_Icc_right ht)
  have hz := chart_mem hw ht hζ
  have hD := hw.continuous_chordDriver
  have hut := (hw.u_mem htT).1
  set z := mob (A 0) (C 0) (cis (θ 0)) ζ with hzdef
  have hc : ContinuousOn (fun v => 2 / fwdMap (chordDriver A C θ W u T) v z ^ 2) (Icc 0 (u t)) :=
    continuousOn_const.div ((InteractingSLE.Ito.continuousOn_fwdMap_time' hD hut hz).pow 2)
      fun v hv => pow_ne_zero _ (InteractingSLE.Ito.fwdMap_ne_zero hD hut hz hv)
  set G : ℝ → ℝ := fun s => (∫ v in (0 : ℝ)..u s, 2 / fwdMap (chordDriver A C θ W u T) v z ^ 2).im +
    (∫ v in (0 : ℝ)..s, radialDerivFactor (radialImageFactor W v ζ)).im -
      (θ s + 2 * (Complex.log (1 - hp W θ ζ s)).im) with hG
  have hd : ∀ s ∈ Icc 0 (t : ℝ), HasDerivWithinAt G 0 (Icc 0 (t : ℝ)) s := by
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht⟩
    have h1 := im_deriv (hasDerivWithinAt_clock hw htT hc hs)
    have h2 := im_deriv (hasDerivWithinAt_radialInt continuousOn_radialDerivFactor hWt hζ hs)
    have h3 : HasDerivWithinAt θ (zc θ W s) (Icc 0 (t : ℝ)) s :=
      (hw.pole s hsT).mono (Icc_subset_Icc_right ht)
    have h4 := im_deriv (hasDerivWithinAt_log_hp hw ht hζ hs)
    refine ((h1.add h2).sub (h3.add (h4.const_mul 2))).congr_deriv ?_
    obtain ⟨hh, h0, hr, hk⟩ := point_facts hw ht hζ hs
    have hrel := logDeriv_rel hr hk hh
    have hu := uderiv_rel hw ht hζ hs
    have hf : radialDerivFactor (radialImageFactor W s ζ) =
        (radQ (radialImageFactor W s ζ) + 1) ^ 2 / 2 - 1 := by
      have hm : 1 - radialImageFactor W s ζ ≠ 0 := fun h => by
        have h' := mem_ball_zero_iff.1 (radialImageFactor_mem hs hζ)
        rw [← sub_eq_zero.1 h, norm_one] at h'
        exact lt_irrefl _ h'
      rw [radialDerivFactor, radQ]
      field_simp
      ring
    have hsm : udot A θ W s • (2 / fwdMap (chordDriver A C θ W u T) (u s) z ^ 2) =
        ((udot A θ W s : ℝ) : ℂ) * (2 / Ph W T θ A C u ζ s ^ 2) := by
      rw [Complex.real_smul]; rfl
    rw [hsm, hu, hf]
    set K := (A s : ℂ) * (1 + (zc θ W s : ℂ) ^ 2) / Ph W T θ A C u ζ s
    have h5 := congrArg Complex.im hrel
    have h6 : ((zc θ W s : ℂ) ^ 2 + 1) / 2 = (((zc θ W s ^ 2 + 1) / 2 : ℝ) : ℂ) := by push_cast; ring
    have h7 : ∀ x : ℂ, (2 * x).im = 2 * x.im := fun x => by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul]
    have h8 : (-(K ^ 2) / 2).im = -(K ^ 2 / 2).im := by rw [neg_div, Complex.neg_im]
    have h9 : (Complex.I * (zc θ W s : ℂ)).im = zc θ W s := by simp
    rw [h8, Complex.sub_im, Complex.sub_im, Complex.sub_im, h6, Complex.ofReal_im, h7, h9] at h5
    linarith
  have h := const_of_deriv t.coe_nonneg hd
  simp only [hG, hw.u_zero, intervalIntegral.integral_same, Complex.zero_im] at h
  rw [logDerivFwd, radialMap_logDeriv_integral hWt hζ, Complex.neg_im]
  linarith

/-- The pole of the chart. -/
theorem fwdMap_pole {t : ℝ≥0} (ht : (t : ℝ) ≤ T) {s : ℝ} (hs : s ∈ Icc 0 (t : ℝ)) :
    fwdMap (chordDriver A C θ W u T) (u s) (mob (A 0) (C 0) (cis (θ 0)) 0) =
      A s * (Complex.I - zc θ W s) := by
  have hWt : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (t : ℝ)) :=
    hw.cont.mono (Icc_subset_Icc_right ht)
  have h0 : (0 : ℂ) ∈ radialDomain W t := RadGen.zero_mem_radialDomain hWt
  have hcs : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs.1
  have h1 := hw.fwdMap_chart (t := s.toNNReal) (by rw [hcs]; exact hs.2.trans ht)
    (dom_of_le h0 hs)
  rw [hcs, RadGen.radialMap_zero (hWt.mono (Icc_subset_Icc_right (by rw [hcs]; exact hs.2))), IGBlueprint.Lib.RadialChordal.mob_zero _ _ (cis_ne_zero _), wch] at h1
  rw [IGBlueprint.Lib.RadialChordal.mob_zero _ _ (cis_ne_zero _), h1,
    IGBlueprint.Lib.RadialChordal.mob_zero _ _ (cis_ne_zero _)]
  push_cast; ring

/-- **The profile of the pole.** -/
theorem poleInt_window (σ b : ℝ) {t : ℝ≥0} (ht : (t : ℝ) ≤ T) {ζ : ℂ}
    (hζ : ζ ∈ radialDomain W t) :
    poleInt (chordDriver A C θ W u T) (mob (A 0) (C 0) (cis (θ 0)) 0) σ b (u t)
      (mob (A 0) (C 0) (cis (θ 0)) ζ) =
      σ * ((logRatio (radialDomain W t) (radialMap W t) t ζ).im - (θ t - θ 0) -
        2 * ((Complex.log (1 - hp W θ ζ t)).im - (Complex.log (1 - hp W θ ζ 0)).im)) +
        b * (logRatio (radialDomain W t) (radialMap W t) t ζ).re := by
  have htT : (t : ℝ) ∈ Icc 0 T := ⟨t.coe_nonneg, ht⟩
  have hWt : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (t : ℝ)) :=
    hw.cont.mono (Icc_subset_Icc_right ht)
  have hz := chart_mem hw ht hζ
  have hz0 := chart_mem hw ht (RadGen.zero_mem_radialDomain hWt)
  have hD := hw.continuous_chordDriver
  have hut := (hw.u_mem htT).1
  set z := mob (A 0) (C 0) (cis (θ 0)) ζ with hzdef
  set z₀ := mob (A 0) (C 0) (cis (θ 0)) 0 with hz0def
  have hc : ContinuousOn (fun v => (2 / fwdMap (chordDriver A C θ W u T) v z).im *
      poleSpeed (chordDriver A C θ W u T) z₀ σ b v) (Icc 0 (u t)) :=
    (Complex.continuous_im.comp_continuousOn (continuousOn_const.div
      (InteractingSLE.Ito.continuousOn_fwdMap_time' hD hut hz) fun v hv =>
        InteractingSLE.Ito.fwdMap_ne_zero hD hut hz hv)).mul (continuousOn_poleSpeed hD hut hz0)
  set G : ℝ → ℝ := fun s => (∫ v in (0 : ℝ)..u s,
    (2 / fwdMap (chordDriver A C θ W u T) v z).im * poleSpeed (chordDriver A C θ W u T) z₀ σ b v) -
      (σ * ((∫ v in (0 : ℝ)..s, radQ (radialImageFactor W v ζ)).im - θ s -
        2 * (Complex.log (1 - hp W θ ζ s)).im) +
        b * (∫ v in (0 : ℝ)..s, radQ (radialImageFactor W v ζ)).re) with hG
  have hd : ∀ s ∈ Icc 0 (t : ℝ), HasDerivWithinAt G 0 (Icc 0 (t : ℝ)) s := by
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht⟩
    have h1 := hasDerivWithinAt_clock hw htT hc hs
    have hI := hasDerivWithinAt_radialInt continuousOn_radialQ hWt hζ hs
    have h2 := im_deriv hI
    have h2' := re_deriv hI
    have h3 : HasDerivWithinAt θ (zc θ W s) (Icc 0 (t : ℝ)) s :=
      (hw.pole s hsT).mono (Icc_subset_Icc_right ht)
    have h4 := im_deriv (hasDerivWithinAt_log_hp hw ht hζ hs)
    refine (h1.sub ((((h2.sub h3).sub (h4.const_mul 2)).const_mul σ).add
      (h2'.const_mul b))).congr_deriv ?_
    obtain ⟨hh, h0, hr, hk⟩ := point_facts hw ht hζ hs
    have hrel := pole_rel σ b hr hk hh
    rw [← hrel, smul_eq_mul, poleSpeed, fwdMap_pole hw ht hs, udot]
    set Z := zc θ W s
    have hA : A s ≠ 0 := (hw.A_pos s hsT).ne'
    have hp1 : (0 : ℝ) < 1 + Z ^ 2 := by positivity
    have e1 : (1 : ℂ) / (A s * (Complex.I - Z)) =
        ((-Z / (A s * (1 + Z ^ 2)) : ℝ) : ℂ) + ((-1 / (A s * (1 + Z ^ 2)) : ℝ) : ℂ) * Complex.I := by
      have hne : Complex.I - (Z : ℂ) ≠ 0 := fun h => by
        have := congrArg Complex.im h
        simp at this
      have hA' : (A s : ℂ) ≠ 0 := by exact_mod_cast hA
      have hp' : (1 : ℂ) + Z ^ 2 ≠ 0 := by exact_mod_cast hp1.ne'
      push_cast
      field_simp
      linear_combination Complex.I_sq
    rw [e1]
    have e2 : (A s : ℂ) * (1 + (Z : ℂ) ^ 2) / Ph W T θ A C u ζ s =
        ((A s * (1 + Z ^ 2) / 2 : ℝ) : ℂ) * (2 / Ph W T θ A C u ζ s) := by
      push_cast; ring
    rw [e2, Complex.im_ofReal_mul]
    have e3 : (2 / fwdMap (chordDriver A C θ W u T) (u s) z).im = (2 / Ph W T θ A C u ζ s).im := rfl
    rw [e3]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    field_simp
    ring
  have h := const_of_deriv t.coe_nonneg hd
  simp only [hG, hw.u_zero, intervalIntegral.integral_same, Complex.zero_im, Complex.zero_re] at h
  rw [poleInt, radialMap_logRatio_integral hWt hζ]
  linear_combination h

end IGBlueprint.Lib.N24_1Fin
