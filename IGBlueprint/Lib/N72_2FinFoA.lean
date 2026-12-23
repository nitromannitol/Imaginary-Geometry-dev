import IGBlueprint.Lib.N24_1FinPot

/-!
# Node 72.2, FollowStep: the pole along the flow for a branch of the logarithm

24.1 compares a radial path with a chord inside a half disk whose radius is small against the height of the pole; there the principal
logarithm of `1 - w/z₀` is a branch. Here the window is any open set `N` on which `1 - w/z₀` has a logarithm `ℓ` which is the principal one on
the real line.

* `brFun α b ℓ z₀`: the harmonic profile with the branch `ℓ`.
* `flow_exp`: the two factors `1 - f_s(y)/a_s`, `1 - f_s(y)/ā_s` along the flow, as exponentials.
* `brFun_flow`: the profile plus its time integral is the profile of the image pole, up to a multiple of `2πα`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE InteractingSLE.Restart
open InteractingSLE.GB7a InteractingSLE.Restart.FlowStopIdentCMI
open QuantumZipper (H Hbar fwdMap fwdHull IsForwardSol greenH fwdMapInv)
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N72_2Fin.Fo

open IGBlueprint.Lib.N24_1Fin

/-- The harmonic profile of a pole, with the branch `ℓ` at the pole and the principal branch at the reflected pole. -/
def brFun (α b : ℝ) (ℓ : ℂ → ℂ) (a w : ℂ) : ℝ :=
  ((α : ℂ) * (ℓ w + poleLog (conj a) w) + Complex.I * b * (ℓ w - poleLog (conj a) w)).im

theorem brFun_eq (α b : ℝ) (ℓ : ℂ → ℂ) (a w : ℂ) : brFun α b ℓ a w =
    α * ((ℓ w).im + (poleLog (conj a) w).im) + b * ((ℓ w).re - (poleLog (conj a) w).re) := by
  unfold brFun; simp

/-- In the closed upper half-plane the reflected pole has the principal branch. -/
theorem slit_conj {a w : ℂ} (ha : 0 < a.im) (hw : 0 ≤ w.im) : 1 - w / conj a ∈ Complex.slitPlane := by
  by_contra h
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
  have hc : conj a ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this; linarith
  obtain ⟨h1, h2⟩ := h
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im] at h1 h2
  have e : w = (((w / conj a).re : ℝ) : ℂ) * conj a := by
    have e1 : w / conj a = (((w / conj a).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp; linarith)
    rw [← e1, div_mul_cancel₀ _ hc]
  have := congrArg Complex.im e
  rw [Complex.im_ofReal_mul, Complex.conj_im] at this
  nlinarith

/-- Below the height of the pole the principal branch is defined. -/
theorem slit_low {a w : ℂ} (ha : 0 < a.im) (hw : w.im < a.im) : 1 - w / a ∈ Complex.slitPlane := by
  by_contra h
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
  have hc : a ≠ 0 := by
    intro h0
    rw [h0] at ha; simp at ha
  obtain ⟨h1, h2⟩ := h
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im] at h1 h2
  have e : w = (((w / a).re : ℝ) : ℂ) * a := by
    have e1 : w / a = (((w / a).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp; linarith)
    rw [← e1, div_mul_cancel₀ _ hc]
  have := congrArg Complex.im e
  rw [Complex.im_ofReal_mul] at this
  nlinarith

theorem exp_poleLog' {a w : ℂ} (h : 1 - w / a ∈ Complex.slitPlane) : Complex.exp (poleLog a w) = 1 - w / a := by
  rw [poleLog, Complex.exp_log (Complex.slitPlane_ne_zero h)]

section Flow

variable {W : ℝ → ℝ} {z₀ : ℂ} {α b t : ℝ}

/-- The complex speed of one factor. -/
def rate (W : ℝ → ℝ) (y : ℂ) (A : ℝ → ℂ) (u : ℝ) : ℂ :=
  -(2 / fwdMap W u y) * (1 / (A u - W u)) - 2 * (1 / (A u - W u)) / A u

/-- One factor along the flow. -/
theorem factor_exp (hW : Continuous W) {s : ℝ} (hs : 0 ≤ s) {y : ℂ} (hy : y ∈ H \ fwdHull W s) {A : ℝ → ℂ}
    (hA : ∀ u ∈ Icc 0 s, HasDerivWithinAt A (2 / (A u - W u)) (Icc 0 s) u) (hA0 : ∀ u ∈ Icc 0 s, A u ≠ 0)
    (hAW : ∀ u ∈ Icc 0 s, A u - W u ≠ 0) :
    1 - unc W s y / A s = (1 - y / A 0) * Complex.exp (∫ u in (0 : ℝ)..s, rate W y A u) := by
  have hAc : ContinuousOn A (Icc 0 s) := fun u hu => (hA u hu).continuousWithinAt
  have hWc : ContinuousOn (fun u => (W u : ℂ)) (Icc 0 s) := (Complex.continuous_ofReal.comp hW).continuousOn
  have hz : ContinuousOn (fun u => 1 / (A u - W u)) (Icc 0 s) := continuousOn_const.div (hAc.sub hWc) hAW
  have hf : ContinuousOn (fun u => 2 / fwdMap W u y) (Icc 0 s) := continuousOn_const.div
    (Ito.continuousOn_fwdMap_time' hW hs hy) fun _ hu => Ito.fwdMap_ne_zero hW hs hy hu
  have hrc : ContinuousOn (rate W y A) (Icc 0 s) :=
    (hf.neg.mul hz).sub ((continuousOn_const.mul hz).div hAc hA0)
  -- the factor times the inverse exponential is constant
  set I : ℝ → ℂ := fun v => ∫ u in (0 : ℝ)..v, rate W y A u with hI
  have hId : ∀ u ∈ Icc 0 s, HasDerivWithinAt I (rate W y A u) (Icc 0 s) u := fun u hu => by
    have : Fact (u ∈ Icc 0 s) := ⟨hu⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hrc.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1)
      (hrc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u) (hrc u hu)
  set Q : ℝ → ℂ := fun u => 1 - unc W u y / A u with hQ
  have hQd : ∀ u ∈ Icc 0 s, HasDerivWithinAt Q (Q u * rate W y A u) (Icc 0 s) u := fun u hu => by
    have hw := hasDerivWithinAt_unc hW hs hy hu
    have h1 := (hw.div (hA u hu) (hA0 u hu)).const_sub 1
    refine h1.congr_deriv ?_
    have hfn : fwdMap W u y ≠ 0 := Ito.fwdMap_ne_zero hW hs hy hu
    have hf' : fwdMap W u y = unc W u y - W u := by rw [unc]; ring
    have e0 := hA0 u hu
    have e1 := hAW u hu
    rw [hQ, rate]
    simp only
    rw [hf'] at hfn ⊢
    field_simp
    ring
  have hG : ∀ u ∈ Icc 0 s, HasDerivWithinAt (fun u => Q u * Complex.exp (-I u)) 0 (Icc 0 s) u := fun u hu => by
    have h1 := (hQd u hu).mul (hId u hu).neg.cexp
    refine h1.congr_deriv ?_
    ring
  have hconst := constant_of_derivWithin_zero (f := fun u => Q u * Complex.exp (-I u)) (a := 0) (b := s)
    (fun u hu => (hG u hu).differentiableWithinAt)
    (fun u hu => (hG u ⟨hu.1, hu.2.le⟩).derivWithin (uniqueDiffOn_Icc (hu.1.trans_lt hu.2) u ⟨hu.1, hu.2.le⟩))
    s ⟨hs, le_rfl⟩
  have hI0 : I 0 = 0 := intervalIntegral.integral_same
  have hQ0 : Q 0 = 1 - y / A 0 := by rw [hQ]; simp only; rw [unc_zero hW hs hy]
  simp only [hI0, neg_zero, Complex.exp_zero, mul_one, hQ0] at hconst
  show Q s = _
  rw [← hconst, mul_assoc, ← Complex.exp_add]
  simp [hI]

/-- The two complex speeds of the pole. -/
def rA (W : ℝ → ℝ) (z₀ y : ℂ) : ℝ → ℂ := rate W y fun u => unc W u z₀
def rB (W : ℝ → ℝ) (z₀ y : ℂ) : ℝ → ℂ := rate W y fun u => conj (unc W u z₀)

/-- What the flow gives for the pole and its reflection. -/
theorem pole_data (hW : Continuous W) {s : ℝ} (hs : 0 ≤ s) (hz : z₀ ∈ H \ fwdHull W s) :
    (∀ u ∈ Icc 0 s, HasDerivWithinAt (fun u => unc W u z₀) (2 / (unc W u z₀ - W u)) (Icc 0 s) u ∧
      HasDerivWithinAt (fun u => conj (unc W u z₀)) (2 / (conj (unc W u z₀) - W u)) (Icc 0 s) u ∧
      unc W u z₀ ≠ 0 ∧ conj (unc W u z₀) ≠ 0 ∧ unc W u z₀ - W u ≠ 0 ∧ conj (unc W u z₀) - W u ≠ 0) := by
  intro u hu
  have ha := hasDerivWithinAt_unc hW hs hz hu
  have hc : unc W u z₀ - W u = fwdMap W u z₀ := by rw [unc]; ring
  have hc' : conj (unc W u z₀) - W u = conj (fwdMap W u z₀) := by rw [← hc, map_sub, Complex.conj_ofReal]
  have hn : fwdMap W u z₀ ≠ 0 := Ito.fwdMap_ne_zero hW hs hz hu
  have hp := pole_im_pos hW hu.1 (Ito.mem_diff_fwdHull_of_le hz hu.2)
  have h0 : unc W u z₀ ≠ 0 := fun h => by rw [h] at hp; exact lt_irrefl _ hp
  refine ⟨by rw [hc]; exact ha, ?_, h0, by simpa using h0, by rw [hc]; exact hn, by rw [hc']; simpa using hn⟩
  have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt u ha)
  refine h.congr_deriv ?_
  rw [hc']
  simp [Complex.conj_ofNat]

theorem rate_cont (hW : Continuous W) {s : ℝ} (hs : 0 ≤ s) {y : ℂ} (hy : y ∈ H \ fwdHull W s) {A : ℝ → ℂ}
    (hA : ContinuousOn A (Icc 0 s)) (hA0 : ∀ u ∈ Icc 0 s, A u ≠ 0) (hAW : ∀ u ∈ Icc 0 s, A u - W u ≠ 0) :
    ContinuousOn (rate W y A) (Icc 0 s) := by
  have hWc : ContinuousOn (fun u => (W u : ℂ)) (Icc 0 s) := (Complex.continuous_ofReal.comp hW).continuousOn
  have hz : ContinuousOn (fun u => 1 / (A u - W u)) (Icc 0 s) := continuousOn_const.div (hA.sub hWc) hAW
  have hf : ContinuousOn (fun u => 2 / fwdMap W u y) (Icc 0 s) := continuousOn_const.div
    (Ito.continuousOn_fwdMap_time' hW hs hy) fun _ hu => Ito.fwdMap_ne_zero hW hs hy hu
  exact (hf.neg.mul hz).sub ((continuousOn_const.mul hz).div hA hA0)

/-- The time integral of the profile, in complex form. -/
theorem poleInt_rate (hW : Continuous W) {s : ℝ} (hs : 0 ≤ s) (hz : z₀ ∈ H \ fwdHull W s) {y : ℂ}
    (hy : y ∈ H \ fwdHull W s) : poleInt W z₀ α b s y =
      ((α : ℂ) * ((∫ u in (0 : ℝ)..s, rA W z₀ y u) + ∫ u in (0 : ℝ)..s, rB W z₀ y u) +
        Complex.I * b * ((∫ u in (0 : ℝ)..s, rA W z₀ y u) - ∫ u in (0 : ℝ)..s, rB W z₀ y u)).im := by
  have hp := pole_data hW hs hz
  have h1 : ContinuousOn (rA W z₀ y) (Icc 0 s) := rate_cont hW hs hy (fun u hu => (hp u hu).1.continuousWithinAt)
    (fun u hu => (hp u hu).2.2.1) fun u hu => (hp u hu).2.2.2.2.1
  have h2 : ContinuousOn (rB W z₀ y) (Icc 0 s) := rate_cont hW hs hy (fun u hu => (hp u hu).2.1.continuousWithinAt)
    (fun u hu => (hp u hu).2.2.2.1) fun u hu => (hp u hu).2.2.2.2.2
  have i1 := h1.intervalIntegrable_of_Icc hs (μ := volume)
  have i2 := h2.intervalIntegrable_of_Icc hs (μ := volume)
  rw [← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_sub i1 i2,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((i1.add i2).const_mul _) ((i1.sub i2).const_mul _), ← Complex.imCLM_apply,
    ← Complex.imCLM.intervalIntegral_comp_comm (((i1.add i2).const_mul _).add ((i1.sub i2).const_mul _)), poleInt]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hs] at hu
  have hc : unc W u z₀ - W u = fwdMap W u z₀ := by rw [unc]; ring
  have hc' : conj (unc W u z₀) - W u = conj (fwdMap W u z₀) := by rw [← hc, map_sub, Complex.conj_ofReal]
  simp only [rA, rB, rate]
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

/-- **The profile along the flow, for a branch.** Below the height of the image pole the profile plus its time integral is the profile of the
image pole, up to one integer. -/
theorem brFun_flow (hW : Continuous W) {s : ℝ} (hs : 0 ≤ s) (hz : z₀ ∈ H \ fwdHull W s) {y : ℂ}
    (hy : y ∈ H \ fwdHull W s) {ℓ : ℂ → ℂ} (hℓ : Complex.exp (ℓ y) = 1 - y / z₀)
    (hlow : (unc W s y).im < (unc W s z₀).im) : ∃ k : ℤ, ∀ α b : ℝ,
    brFun α b ℓ z₀ y + poleInt W z₀ α b s y = poleFun α b (unc W s z₀) (unc W s y) + α * (2 * Real.pi * k) := by
  have hp := pole_data hW hs hz
  have hz0 : unc W 0 z₀ = z₀ := unc_zero hW hs hz
  have hzp : 0 < z₀.im := hz.1
  have hyp : 0 < y.im := hy.1
  have hap := pole_im_pos hW hs hz
  have hup : 0 < (unc W s y).im := pole_im_pos hW hs hy
  have hA := factor_exp hW hs hy (A := fun u => unc W u z₀) (fun u hu => (hp u hu).1) (fun u hu => (hp u hu).2.2.1)
    fun u hu => (hp u hu).2.2.2.2.1
  have hB := factor_exp hW hs hy (A := fun u => conj (unc W u z₀)) (fun u hu => (hp u hu).2.1)
    (fun u hu => (hp u hu).2.2.2.1) fun u hu => (hp u hu).2.2.2.2.2
  simp only [hz0] at hA hB
  have s1 := slit_low hap hlow
  have s2 := slit_conj hap hup.le
  rw [← exp_poleLog' s1, ← hℓ, ← Complex.exp_add] at hA
  rw [← exp_poleLog' s2, ← exp_poleLog' (slit_conj hzp hyp.le), ← Complex.exp_add] at hB
  obtain ⟨k₁, h1⟩ := Complex.exp_eq_exp_iff_exists_int.1 hA
  obtain ⟨k₂, h2⟩ := Complex.exp_eq_exp_iff_exists_int.1 hB
  refine ⟨-k₁ - k₂, fun α b => ?_⟩
  rw [poleInt_rate hW hs hz hy, brFun, poleFun, h1, h2]
  have e1 : (∫ u in (0 : ℝ)..s, rate W y (fun u => unc W u z₀) u) = ∫ u in (0 : ℝ)..s, rA W z₀ y u := rfl
  have e2 : (∫ u in (0 : ℝ)..s, rate W y (fun u => conj (unc W u z₀)) u) = ∫ u in (0 : ℝ)..s, rB W z₀ y u := rfl
  rw [e1, e2]
  set I₁ := ∫ u in (0 : ℝ)..s, rA W z₀ y u
  set I₂ := ∫ u in (0 : ℝ)..s, rB W z₀ y u
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.intCast_re, Complex.intCast_im,
    Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  ring

end Flow

theorem real_mem_cl (u : ℝ) : (u : ℂ) ∈ closure H := by
  show (u : ℂ) ∈ closure QuantumZipper.H
  rw [closure_H]; exact mem_Hbar_of_im_eq_zero (by simp)

section Tend

variable {W : ℝ → ℝ} {t : ℝ} {z₀ : ℂ}

/-- The time integral of the profile tends to `0` at a real point. -/
theorem tendsto_poleInt (hW : Continuous W) (hz : z₀ ∈ H \ fwdHull W t) (α b : ℝ) {s : ℝ} (hs : s ∈ Icc 0 t) (a : ℝ) :
    Tendsto (poleInt W z₀ α b s) (𝓝[H \ fwdHull W s] (a : ℂ)) (𝓝 0) := by
  have ht : 0 ≤ t := hs.1.trans hs.2
  obtain ⟨Ce, hCe⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_poleSpeed (α := α) (b := b) hW ht hz).mono (Icc_subset_Icc le_rfl hs.2))
  have hlim : Tendsto (fun y : ℂ => Ce * y.im) (𝓝[H \ fwdHull W s] (a : ℂ)) (𝓝 0) := by
    have hc : Continuous fun y : ℂ => Ce * y.im := by fun_prop
    have := hc.tendsto (a : ℂ)
    simp only [Complex.ofReal_im, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Real.norm_eq_abs]
  exact abs_integral_kernel_le hW hs.1 hy hCe

theorem continuousOn_poleInt (hW : Continuous W) {s : ℝ} (hs : 0 ≤ s) (hz : z₀ ∈ H \ fwdHull W s) (α b : ℝ) :
    ContinuousOn (poleInt W z₀ α b s) (H \ fwdHull W s) := by
  have he := continuousOn_poleSpeed (α := α) (b := b) hW hs hz
  exact (Complex.continuous_im.comp_continuousOn (differentiableOn_flowInt hW hs he).continuousOn).congr
    fun y hy => (im_flowInt hW hs he hy).symm

/-- To the right of each boundary point there is one whose image is real, and in between the images lie in the hull. -/
theorem exists_right {s : ℝ} (hW : Continuous W) (hW0 : W 0 = 0) (hs : 0 ≤ s) {G : ℂ → ℂ} (hFeq : EqOn G (fwdMapInv W s) H)
    (hFc : ContinuousOn G Hbar) (hFR : ∀ x : ℂ, x.im = 0 → G x ∉ H \ fwdHull W s) (hGH : ∀ x : ℝ, G x ∈ Hbar)
    {x : ℝ} (hx : 0 < (G x).im) : ∃ c : ℝ, x < c ∧ (G c).im = 0 ∧ ∀ u ∈ Icc x c, G u ∈ closure (fwdHull W s) := by
  have hKh := isHPHull_fwdHull hW hs
  have hrc : Continuous fun u : ℝ => G u := by
    refine hFc.comp_continuous Complex.continuous_ofReal fun u => ?_
    exact mem_Hbar_of_im_eq_zero (by simp)
  have hmem : ∀ u : ℝ, 0 < (G u).im → G u ∈ fwdHull W s := fun u hu => by
    by_contra hK; exact hFR u (by simp) ⟨hu, hK⟩
  -- far boundary points have far images
  obtain ⟨M, hM⟩ := (isMapOut_fwdMap hW hW0 hs).exists_norm_sub_le hKh
  obtain ⟨r, hr⟩ := hKh.2.1.subset_closedBall 0
  have hfar : ∀ u : ℝ, |u| ≤ r + M + |W s| ∨ (G u).im = 0 := fun u => by
    by_contra hc
    push Not at hc
    have hpos : 0 < (G u).im := lt_of_le_of_ne (hGH u) (Ne.symm hc.2)
    have h1 : ‖G u‖ ≤ r := by simpa using hr (hmem u hpos)
    have hcl := real_mem_cl u
    have h2 : ‖(u : ℂ) + W s - G u‖ ≤ M := by
      have hne : (𝓝[H] (u : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
      have hlim : Tendsto (fun ξ : ℂ => ‖ξ + W s - G ξ‖) (𝓝[H] (u : ℂ)) (𝓝 ‖(u : ℂ) + W s - G u‖) := by
        have h3 : Tendsto G (𝓝[H] (u : ℂ)) (𝓝 (G u)) :=
          ((hFc _ (mem_Hbar_of_im_eq_zero (by simp))).mono QuantumZipper.H_subset_Hbar).tendsto
        exact (((tendsto_id.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds).sub h3).norm
      refine le_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with ξ hξ
      have h4 := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 hs hξ
      have h5 := hM _ h4
      rw [QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 hs hξ] at h5
      rw [hFeq hξ]; exact h5
    have h6 : ‖(u : ℂ)‖ ≤ ‖(u : ℂ) + W s - G u‖ + ‖G u‖ + ‖(W s : ℂ)‖ := by
      calc ‖(u : ℂ)‖ = ‖((u : ℂ) + W s - G u) + G u - W s‖ := by congr 1; ring
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h6
    linarith [hc.1]
  set S := {u : ℝ | x ≤ u ∧ (G u).im = 0} with hS
  have hSc : IsClosed S := (isClosed_le continuous_const continuous_id).inter
    (isClosed_eq (Complex.continuous_im.comp hrc) continuous_const)
  have hSn : S.Nonempty := by
    set v : ℝ := abs (r + M + abs (W s)) + 1 with hv
    refine ⟨max x v, le_max_left _ _, ?_⟩
    rcases hfar (max x v) with h | h
    · exfalso
      have h1 := le_max_right x v
      have h2 := le_abs_self (r + M + abs (W s))
      have h3 := le_abs_self (max x v)
      linarith
    · exact h
  have hSb : BddBelow S := ⟨x, fun u hu => hu.1⟩
  have hc := hSc.csInf_mem hSn hSb
  set c := sInf S with hcd
  have hxc : x < c := lt_of_le_of_ne hc.1 fun h => by
    have h1 := hc.2
    rw [← h] at h1
    linarith
  have hco : ∀ u ∈ Ico x c, G u ∈ fwdHull W s := fun u hu => by
    refine hmem u (lt_of_le_of_ne (hGH u) fun h => ?_)
    exact notMem_of_lt_csInf hu.2 hSb ⟨hu.1, h.symm⟩
  refine ⟨c, hxc, hc.2, fun u hu => ?_⟩
  have hcl : u ∈ closure (Ico x c) := by rw [closure_Ico hxc.ne]; exact hu
  exact map_mem_closure (f := fun u : ℝ => G u) hrc hcl hco

end Tend

end IGBlueprint.Lib.N72_2Fin.Fo
