import InteractingSLE.Spec.Restart.FlowStopIdentCMIIdent
import IGBlueprint.Fields

/-!
# Node 24.1: the source potential of an interior pole

`W` is a chordal driver, `z₀` a point of `ℍ` that stays alive. Its image `a_s` is the pole of the
radial chart. The profile `poleFun α b a w` is the harmonic function
`α (arg(1 - w/a) + arg(1 - w/ā)) + b log |(1 - w/a)/(1 - w/ā)|`, which vanishes on the real line.

* `poleInt_eq`: along the flow, `poleFun(a_s, w_s) - poleFun(a_0, w_0) = ∫ Im(2/f_u) e(u) du`;
* `greenPot_eq`: if a cutoff `F` equals `poleFun(z₀, ·)` near the hull, then the Green potential of
  its density in the complement of the hull is `F + ∫ Im(2/f_u) e(u) du`.
The second statement is the interior analogue of the identity `GB7a.compFun_eq_zero` for real marks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE InteractingSLE.Restart
open InteractingSLE.GB7a InteractingSLE.Restart.FlowStopIdentCMI
open QuantumZipper (H Hbar fwdMap fwdHull IsForwardSol greenH fwdMapInv)
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N24_1Fin

/-- The two logarithms at the pole. -/
def poleLog (a w : ℂ) : ℂ := Complex.log (1 - w / a)

/-- The harmonic profile of an interior pole. -/
def poleFun (α b : ℝ) (a w : ℂ) : ℝ :=
  ((α : ℂ) * (poleLog a w + poleLog (conj a) w) +
    Complex.I * b * (poleLog a w - poleLog (conj a) w)).im

/-- The speed of the profile. -/
def poleSpeed (W : ℝ → ℝ) (z₀ : ℂ) (α b : ℝ) (u : ℝ) : ℝ :=
  -2 * α * (1 / fwdMap W u z₀).re + 2 * b * (1 / fwdMap W u z₀).im

/-- The uncentred image of a point. -/
def unc (W : ℝ → ℝ) (u : ℝ) (z : ℂ) : ℂ := fwdMap W u z + W u

/-- The change of the profile, as a time integral. -/
def poleInt (W : ℝ → ℝ) (z₀ : ℂ) (α b : ℝ) (s : ℝ) (y : ℂ) : ℝ :=
  ∫ u in (0 : ℝ)..s, (2 / fwdMap W u y).im * poleSpeed W z₀ α b u

theorem slit_of_norm_lt {a w : ℂ} (h : ‖w‖ < ‖a‖) : 1 - w / a ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_of_norm_lt_one (z := -(w / a)) ?_ |> fun h => by
    simpa [sub_eq_add_neg] using h
  have ha : 0 < ‖a‖ := (norm_nonneg _).trans_lt h
  rw [norm_neg, norm_div, div_lt_one ha]
  exact h

theorem slit_of_real {a : ℂ} (ha : a.im ≠ 0) (x : ℝ) : 1 - (x : ℂ) / a ∈ Complex.slitPlane := by
  by_cases hx : x = 0
  · simp [hx]
  · refine Or.inr ?_
    have hn : Complex.normSq a ≠ 0 := by
      intro h
      rw [Complex.normSq_eq_zero] at h
      exact ha (by rw [h]; rfl)
    rw [Complex.sub_im, Complex.one_im, zero_sub, Complex.div_im]
    simp only [Complex.ofReal_im, zero_mul, zero_div, Complex.ofReal_re, zero_sub, neg_neg]
    exact div_ne_zero (mul_ne_zero hx ha) hn

/-- The profile vanishes on the real line. -/
theorem poleFun_real (α b : ℝ) {a : ℂ} (ha : a.im ≠ 0) (x : ℝ) : poleFun α b a x = 0 := by
  have hs := slit_of_real ha x
  have he : poleLog (conj a) (x : ℂ) = conj (poleLog a x) := by
    unfold poleLog
    rw [← Complex.log_conj _ (Complex.mem_slitPlane_iff_arg.1 hs).1]
    congr 1
    simp
  unfold poleFun
  rw [he]
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.conj_im, Complex.conj_re, Complex.add_re, Complex.sub_re,
    Complex.sub_im]
  ring

theorem continuousAt_poleFun (α b : ℝ) {a : ℂ} (ha : a.im ≠ 0) (x : ℝ) :
    ContinuousAt (poleFun α b a) (x : ℂ) := by
  have h : ∀ {c : ℂ}, c.im ≠ 0 → ContinuousAt (poleLog c) (x : ℂ) := fun {c} hc => by
    unfold poleLog
    exact ContinuousAt.clog (by fun_prop) (slit_of_real hc x)
  have h1 := h ha
  have h2 : ContinuousAt (poleLog (conj a)) (x : ℂ) := h (by simpa using ha)
  unfold poleFun
  exact Complex.continuous_im.continuousAt.comp
    ((continuousAt_const.mul (h1.add h2)).add (continuousAt_const.mul (h1.sub h2)))

section Flow

variable {W : ℝ → ℝ} {z₀ : ℂ} {α b t : ℝ}

theorem unc_zero (hW : Continuous W) {s : ℝ} (hs : 0 ≤ s) {y : ℂ} (hy : y ∈ H \ fwdHull W s) :
    unc W 0 y = y := by
  rw [unc, Ito.fwdMap_eq_sub_add_integral hW hs hy ⟨le_rfl, hs⟩]
  simp

theorem hasDerivWithinAt_unc (hW : Continuous W) {s : ℝ} (hs : 0 ≤ s) {y : ℂ}
    (hy : y ∈ H \ fwdHull W s) {u : ℝ} (hu : u ∈ Icc 0 s) :
    HasDerivWithinAt (fun u => unc W u y) (2 / fwdMap W u y) (Icc 0 s) u := by
  have hc : ContinuousOn (fun u => 2 / fwdMap W u y) (Icc 0 s) :=
    continuousOn_const.div (Ito.continuousOn_fwdMap_time' hW hs hy) fun u hu =>
      Ito.fwdMap_ne_zero hW hs hy hu
  have h1 : HasDerivWithinAt (fun u => y + ∫ r in (0 : ℝ)..u, 2 / fwdMap W r y)
      (2 / fwdMap W u y) (Icc 0 s) u := by
    have : Fact (u ∈ Icc 0 s) := ⟨hu⟩
    refine HasDerivWithinAt.const_add y ?_
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hc.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1)
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u) (hc u hu)
  refine h1.congr (fun r hr => ?_) ?_
  · rw [unc, Ito.fwdMap_eq_sub_add_integral hW hs hy hr]; ring
  · rw [unc, Ito.fwdMap_eq_sub_add_integral hW hs hy hu]; ring

theorem continuousOn_poleSpeed (hW : Continuous W) (ht : 0 ≤ t) (hz : z₀ ∈ H \ fwdHull W t) :
    ContinuousOn (poleSpeed W z₀ α b) (Icc 0 t) := by
  have h : ContinuousOn (fun u => 1 / fwdMap W u z₀) (Icc 0 t) :=
    continuousOn_const.div (Ito.continuousOn_fwdMap_time' hW ht hz) fun u hu =>
      Ito.fwdMap_ne_zero hW ht hz hu
  exact (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h)).add
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h))

theorem pole_im_pos (hW : Continuous W) {s : ℝ} (hs : 0 ≤ s) (hz : z₀ ∈ H \ fwdHull W s) :
    0 < (unc W s z₀).im := by
  have h : 0 < (fwdMap W s z₀).im := QuantumZipper.FwdHolo.mapsTo_fwdMap hW hs hz
  simpa [unc] using h

/-- One logarithm along the flow. -/
theorem hasDerivWithinAt_poleLog (hW : Continuous W) {s : ℝ} (hs : 0 ≤ s) {y : ℂ}
    (hy : y ∈ H \ fwdHull W s) {A : ℝ → ℂ} {ζ : ℂ} {u : ℝ} (hu : u ∈ Icc 0 s)
    (hA : HasDerivWithinAt A (2 / (A u - W u)) (Icc 0 s) u) (hA0 : A u ≠ 0) (hAW : A u - W u ≠ 0)
    (hlt : ‖unc W u y‖ < ‖A u‖) (hζ : ζ = 1 / (A u - W u)) :
    HasDerivWithinAt (fun u => poleLog (A u) (unc W u y))
      (-(2 / fwdMap W u y) * ζ - 2 * ζ / A u) (Icc 0 s) u := by
  have hw := hasDerivWithinAt_unc hW hs hy hu
  have hsl := slit_of_norm_lt hlt
  have h1 : HasDerivWithinAt (fun u => poleLog (A u) (unc W u y))
      (-((2 / fwdMap W u y * A u - unc W u y * (2 / (A u - W u))) / A u ^ 2) /
        (1 - unc W u y / A u)) (Icc 0 s) u :=
    HasDerivWithinAt.clog_real (f := fun u : ℝ => 1 - unc W u y / A u) ((hw.div hA hA0).const_sub 1) hsl
  refine h1.congr_deriv ?_
  have hf : fwdMap W u y ≠ 0 := Ito.fwdMap_ne_zero hW hs hy hu
  have hne : A u - unc W u y ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h] at hlt
    exact lt_irrefl _ hlt
  have hf' : fwdMap W u y = unc W u y - W u := by rw [unc]; ring
  have h2 : (1 : ℂ) - unc W u y / A u ≠ 0 := by
    rw [one_sub_div hA0]
    exact div_ne_zero hne hA0
  rw [hζ, hf'] 
  rw [hf'] at hf
  field_simp
  ring

/-- **The profile along the flow.** -/
theorem poleInt_eq (hW : Continuous W) {s : ℝ} (hs : 0 ≤ s) (hz : z₀ ∈ H \ fwdHull W s) {y : ℂ}
    (hy : y ∈ H \ fwdHull W s) (hlt : ∀ u ∈ Icc 0 s, ‖unc W u y‖ < ‖unc W u z₀‖) :
    poleInt W z₀ α b s y = poleFun α b (unc W s z₀) (unc W s y) - poleFun α b z₀ y := by
  set f : ℝ → ℝ := fun u => poleFun α b (unc W u z₀) (unc W u y) with hf
  have hzu : ∀ u ∈ Icc 0 s, 0 < (unc W u z₀).im := fun u hu =>
    pole_im_pos hW hu.1 (Ito.mem_diff_fwdHull_of_le hz hu.2)
  have hd : ∀ u ∈ Icc 0 s, HasDerivWithinAt f
      ((2 / fwdMap W u y).im * poleSpeed W z₀ α b u) (Icc 0 s) u := by
    intro u hu
    have ha := hasDerivWithinAt_unc hW hs hz hu
    have hc : unc W u z₀ - W u = fwdMap W u z₀ := by rw [unc]; ring
    have hc' : conj (unc W u z₀) - W u = conj (fwdMap W u z₀) := by
      rw [← hc, map_sub, Complex.conj_ofReal]
    have hn : fwdMap W u z₀ ≠ 0 := Ito.fwdMap_ne_zero hW hs hz hu
    have hn' : conj (fwdMap W u z₀) ≠ 0 := by simpa using hn
    have h0 : unc W u z₀ ≠ 0 := fun h => by
      have := hzu u hu
      rw [h] at this
      exact lt_irrefl _ this
    have h0' : conj (unc W u z₀) ≠ 0 := by simpa using h0
    have hac : HasDerivWithinAt (fun u => conj (unc W u z₀)) (2 / (conj (unc W u z₀) - W u))
        (Icc 0 s) u := by
      have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt u ha)
      refine h.congr_deriv ?_
      rw [hc']
      simp [Complex.conj_ofNat]
    have h1 := hasDerivWithinAt_poleLog hW hs hy hu (A := fun u => unc W u z₀)
      (ha.congr_deriv (by rw [hc])) h0 (by rw [hc]; exact hn) (hlt u hu) rfl
    have h2 := hasDerivWithinAt_poleLog hW hs hy hu (A := fun u => conj (unc W u z₀))
      hac h0' (by rw [hc']; exact hn') (by simpa using hlt u hu) rfl
    have h3 := ((h1.add h2).const_mul (α : ℂ)).add ((h1.sub h2).const_mul (Complex.I * b))
    have h4 := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt u h3
    refine h4.congr_deriv ?_
    rw [hc, hc', poleSpeed]
    set ω := 2 / fwdMap W u y
    have e1 : (1 : ℂ) / conj (fwdMap W u z₀) = conj (1 / fwdMap W u z₀) := by simp
    have e2 : 2 * (1 / conj (fwdMap W u z₀)) / conj (unc W u z₀) =
        conj (2 * (1 / fwdMap W u z₀) / unc W u z₀) := by simp [Complex.conj_ofNat]
    rw [e2, e1]
    set ζ := 1 / fwdMap W u z₀
    set ξ := 2 * ζ / unc W u z₀
    simp only [Complex.imCLM_apply, Complex.add_im, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_im,
      Complex.conj_re, Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im]
    ring
  have hcont : ContinuousOn (fun u => (2 / fwdMap W u y).im * poleSpeed W z₀ α b u) (Icc 0 s) :=
    (Complex.continuous_im.comp_continuousOn (continuousOn_const.div
      (Ito.continuousOn_fwdMap_time' hW hs hy) fun u hu => Ito.fwdMap_ne_zero hW hs hy hu)).mul
      (continuousOn_poleSpeed hW hs hz)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs
    (f := f) (fun u hu => (hd u hu).continuousWithinAt)
    (fun u hu => (hd u ⟨hu.1.le, hu.2.le⟩).hasDerivAt (Icc_mem_nhds hu.1 hu.2))
    (hcont.intervalIntegrable_of_Icc hs)
  rw [poleInt, h, hf]
  simp only
  rw [unc_zero hW hs hz, unc_zero hW hs hy]

end Flow

end IGBlueprint.Lib.N24_1Fin
