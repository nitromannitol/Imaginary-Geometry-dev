import IGBlueprint.Lib.N24_1FinPole

/-!
# Node 25.6: the profile of the pole along the flow, for an arbitrary branch

`poleInt_mod`: without any restriction on the position of the point, the change of the profile along
the flow is the difference of the principal profiles up to a multiple of `2πα`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE InteractingSLE.Restart
open InteractingSLE.GB7a InteractingSLE.Restart.FlowStopIdentCMI
open QuantumZipper (H Hbar fwdMap fwdHull IsForwardSol greenH fwdMapInv)
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N25_6Fin.Tube

open IGBlueprint.Lib.N24_1Fin

variable {W : ℝ → ℝ} {z₀ : ℂ} {α b t : ℝ}

/-- The speed of the logarithm of `1 - y_u / A_u`. -/
def logSpeed (W : ℝ → ℝ) (y : ℂ) (A : ℝ → ℂ) (u : ℝ) : ℂ :=
  -(2 / fwdMap W u y) * (1 / (A u - W u)) - 2 * (1 / (A u - W u)) / A u

theorem hasDerivWithinAt_ratio (hW : Continuous W) {s : ℝ} (hs : 0 ≤ s) {y : ℂ}
    (hy : y ∈ H \ fwdHull W s) {A : ℝ → ℂ} {u : ℝ} (hu : u ∈ Icc 0 s)
    (hA : HasDerivWithinAt A (2 / (A u - W u)) (Icc 0 s) u) (hA0 : A u ≠ 0) (hAW : A u - W u ≠ 0) :
    HasDerivWithinAt (fun u => 1 - unc W u y / A u)
      (logSpeed W y A u * (1 - unc W u y / A u)) (Icc 0 s) u := by
  have hw := hasDerivWithinAt_unc hW hs hy hu
  refine ((hw.div hA hA0).const_sub 1).congr_deriv ?_
  have hf : fwdMap W u y ≠ 0 := Ito.fwdMap_ne_zero hW hs hy hu
  have hf' : fwdMap W u y = unc W u y - W u := by rw [unc]; ring
  rw [logSpeed, hf']
  rw [hf'] at hf
  field_simp
  ring

theorem ratio_eq (hW : Continuous W) {s : ℝ} (hs : 0 ≤ s) {y : ℂ}
    (hy : y ∈ H \ fwdHull W s) {A : ℝ → ℂ}
    (hA : ∀ u ∈ Icc 0 s, HasDerivWithinAt A (2 / (A u - W u)) (Icc 0 s) u)
    (hA0 : ∀ u ∈ Icc 0 s, A u ≠ 0) (hAW : ∀ u ∈ Icc 0 s, A u - W u ≠ 0) :
    ContinuousOn (logSpeed W y A) (Icc 0 s) ∧
    1 - unc W s y / A s = (1 - y / A 0) * Complex.exp (∫ u in (0 : ℝ)..s, logSpeed W y A u) := by
  have hAc : ContinuousOn A (Icc 0 s) := fun u hu => (hA u hu).continuousWithinAt
  have h1 : ContinuousOn (fun u => 1 / (A u - W u)) (Icc 0 s) :=
    continuousOn_const.div (hAc.sub (Complex.continuous_ofReal.comp hW).continuousOn) hAW
  have hc : ContinuousOn (logSpeed W y A) (Icc 0 s) := by
    refine ContinuousOn.sub (ContinuousOn.mul (ContinuousOn.neg ?_) h1)
      ((continuousOn_const.mul h1).div hAc hA0)
    exact continuousOn_const.div (Ito.continuousOn_fwdMap_time' hW hs hy) fun u hu =>
      Ito.fwdMap_ne_zero hW hs hy hu
  refine ⟨hc, ?_⟩
  have hI : ∀ u ∈ Icc 0 s, HasDerivWithinAt (fun u => ∫ r in (0 : ℝ)..u, logSpeed W y A r)
      (logSpeed W y A u) (Icc 0 s) u := fun u hu => by
    have : Fact (u ∈ Icc 0 s) := ⟨hu⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hc.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1)
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u) (hc u hu)
  set Q : ℝ → ℂ := fun u => (1 - unc W u y / A u) *
    Complex.exp (-∫ r in (0 : ℝ)..u, logSpeed W y A r) with hQ
  have hd : ∀ u ∈ Icc 0 s, HasDerivWithinAt Q 0 (Icc 0 s) u := fun u hu => by
    have h := (hasDerivWithinAt_ratio hW hs hy hu (hA u hu) (hA0 u hu) (hAW u hu)).mul
      ((hI u hu).neg.cexp)
    refine h.congr_deriv ?_
    ring
  have hconst := constant_of_derivWithin_zero (f := Q) (a := 0) (b := s)
    (fun u hu => (hd u hu).differentiableWithinAt) (fun u hu =>
      (hd u ⟨hu.1, hu.2.le⟩).derivWithin (uniqueDiffOn_Icc (hu.1.trans_lt hu.2) u ⟨hu.1, hu.2.le⟩))
    s (right_mem_Icc.2 hs)
  simp only [hQ, intervalIntegral.integral_same, neg_zero, Complex.exp_zero, mul_one,
    unc_zero hW hs hy] at hconst
  rw [← hconst, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

theorem exists_log {x y l : ℂ} (hy : y ≠ 0) (h : x = y * Complex.exp l) :
    ∃ k : ℤ, Complex.log x = Complex.log y + l + k * (2 * Real.pi * Complex.I) := by
  have hx : x ≠ 0 := by rw [h]; exact mul_ne_zero hy (Complex.exp_ne_zero _)
  have h1 : Complex.exp (Complex.log x) = Complex.exp (Complex.log y + l) := by
    rw [Complex.exp_log hx, Complex.exp_add, Complex.exp_log hy, h]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  exact ⟨k, hk⟩

/-- **The change of the profile along the flow, up to the period.** -/
theorem poleInt_mod (hW : Continuous W) {s : ℝ} (hs : 0 ≤ s) (hz : z₀ ∈ H \ fwdHull W s) {y : ℂ}
    (hy : y ∈ H \ fwdHull W s) (hne : y ≠ z₀) : ∃ k : ℤ,
    poleInt W z₀ α b s y = poleFun α b (unc W s z₀) (unc W s y) - poleFun α b z₀ y +
      2 * Real.pi * α * k := by
  have hzu : ∀ u ∈ Icc 0 s, 0 < (unc W u z₀).im := fun u hu =>
    pole_im_pos hW hu.1 (Ito.mem_diff_fwdHull_of_le hz hu.2)
  have hc : ∀ u, unc W u z₀ - W u = fwdMap W u z₀ := fun u => by rw [unc]; ring
  have hc' : ∀ u, conj (unc W u z₀) - W u = conj (fwdMap W u z₀) := fun u => by
    rw [← hc, map_sub, Complex.conj_ofReal]
  have hn : ∀ u ∈ Icc 0 s, fwdMap W u z₀ ≠ 0 := fun u hu => Ito.fwdMap_ne_zero hW hs hz hu
  have h0 : ∀ u ∈ Icc 0 s, unc W u z₀ ≠ 0 := fun u hu h => by
    have := hzu u hu
    rw [h] at this
    exact lt_irrefl _ this
  have ha : ∀ u ∈ Icc 0 s, HasDerivWithinAt (fun u => unc W u z₀) (2 / (unc W u z₀ - W u))
      (Icc 0 s) u := fun u hu => (hasDerivWithinAt_unc hW hs hz hu).congr_deriv (by rw [hc])
  have hac : ∀ u ∈ Icc 0 s, HasDerivWithinAt (fun u => conj (unc W u z₀))
      (2 / (conj (unc W u z₀) - W u)) (Icc 0 s) u := fun u hu => by
    have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt u
      (hasDerivWithinAt_unc hW hs hz hu))
    refine h.congr_deriv ?_
    rw [hc']
    simp [Complex.conj_ofNat]
  obtain ⟨c1, e1⟩ := ratio_eq hW hs hy (A := fun u => unc W u z₀) ha h0
    fun u hu => by rw [hc]; exact hn u hu
  obtain ⟨c2, e2⟩ := ratio_eq hW hs hy (A := fun u => conj (unc W u z₀)) hac
    (fun u hu => by simpa using h0 u hu) fun u hu => by rw [hc']; simpa using hn u hu
  simp only [unc_zero hW hs hz] at e1 e2
  have hz0 : z₀ ≠ 0 := fun h => by
    have : 0 < z₀.im := hz.1
    rw [h] at this; exact lt_irrefl _ this
  have r1 : (1 : ℂ) - y / z₀ ≠ 0 := by
    rw [one_sub_div hz0]
    exact div_ne_zero (sub_ne_zero.2 hne.symm) hz0
  have r2 : (1 : ℂ) - y / conj z₀ ≠ 0 := by
    have hzc : conj z₀ ≠ 0 := by simpa using hz0
    rw [one_sub_div hzc]
    refine div_ne_zero (sub_ne_zero.2 fun h => ?_) hzc
    have h3 : 0 < z₀.im := hz.1
    have h4 : 0 < y.im := hy.1
    rw [← h, Complex.conj_im] at h4
    linarith
  obtain ⟨k1, l1⟩ := exists_log r1 e1
  obtain ⟨k2, l2⟩ := exists_log r2 e2
  set I1 := ∫ u in (0 : ℝ)..s, logSpeed W y (fun u => unc W u z₀) u with hI1
  set I2 := ∫ u in (0 : ℝ)..s, logSpeed W y (fun u => conj (unc W u z₀)) u with hI2
  -- the integral of the speed
  have key : poleInt W z₀ α b s y = ((α : ℂ) * (I1 + I2) + Complex.I * b * (I1 - I2)).im := by
    have i1 := c1.intervalIntegrable_of_Icc (μ := volume) hs
    have i2 := c2.intervalIntegrable_of_Icc (μ := volume) hs
    have e3 : (α : ℂ) * (I1 + I2) + Complex.I * b * (I1 - I2) = ∫ u in (0 : ℝ)..s,
        ((α : ℂ) * (logSpeed W y (fun u => unc W u z₀) u + logSpeed W y (fun u => conj (unc W u z₀)) u) +
          Complex.I * b * (logSpeed W y (fun u => unc W u z₀) u -
            logSpeed W y (fun u => conj (unc W u z₀)) u)) := by
      rw [intervalIntegral.integral_add ((i1.add i2).const_mul _) ((i1.sub i2).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add i1 i2, intervalIntegral.integral_sub i1 i2]
    rw [e3]
    have hint : IntervalIntegrable (fun u =>
        ((α : ℂ) * (logSpeed W y (fun u => unc W u z₀) u + logSpeed W y (fun u => conj (unc W u z₀)) u) +
          Complex.I * b * (logSpeed W y (fun u => unc W u z₀) u -
            logSpeed W y (fun u => conj (unc W u z₀)) u))) volume 0 s :=
      ((i1.add i2).const_mul _).add ((i1.sub i2).const_mul _)
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hint]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hs] at hu
    show (2 / fwdMap W u y).im * poleSpeed W z₀ α b u = _
    simp only [logSpeed, hc, hc', poleSpeed, Complex.imCLM_apply]
    set ω := 2 / fwdMap W u y
    have e1 : (1 : ℂ) / conj (fwdMap W u z₀) = conj (1 / fwdMap W u z₀) := by simp
    have e2 : 2 * (1 / conj (fwdMap W u z₀)) / conj (unc W u z₀) =
        conj (2 * (1 / fwdMap W u z₀) / unc W u z₀) := by simp [Complex.conj_ofNat]
    rw [e2, e1]
    set ζ := 1 / fwdMap W u z₀
    set ξ := 2 * ζ / unc W u z₀
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_im,
      Complex.conj_re, Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im]
    ring
  refine ⟨-(k1 + k2), ?_⟩
  rw [key]
  unfold poleFun poleLog
  rw [l1, l2]
  have p1 : ((k1 : ℂ) * (2 * Real.pi * Complex.I)).im = 2 * Real.pi * k1 := by simp; ring
  have p2 : ((k2 : ℂ) * (2 * Real.pi * Complex.I)).im = 2 * Real.pi * k2 := by simp; ring
  have p3 : ((k1 : ℂ) * (2 * Real.pi * Complex.I)).re = 0 := by simp
  have p4 : ((k2 : ℂ) * (2 * Real.pi * Complex.I)).re = 0 := by simp
  generalize (k1 : ℂ) * (2 * Real.pi * Complex.I) = P1 at p1 p3 ⊢
  generalize (k2 : ℂ) * (2 * Real.pi * Complex.I) = P2 at p2 p4 ⊢
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_re, Complex.sub_re, Complex.sub_im, p1, p2, p3, p4]
  push_cast
  ring

end IGBlueprint.Lib.N25_6Fin.Tube
