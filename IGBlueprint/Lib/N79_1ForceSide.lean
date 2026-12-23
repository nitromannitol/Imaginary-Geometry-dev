import IGBlueprint.Lib.N23_1FinOde
import IGBlueprint.Lib.N23_1FinExclude
import IGBlueprint.Lib.N23_1FinMono
import IGBlueprint.Lib.N23_1FrontierInduction

/-! The force point of a radial Loewner chain separates the two sides: a boundary point of the circle between the driver
and the force point, flowed back, is born at the tip on the same side or is a circle point on that side at time 0. -/

set_option autoImplicit false

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1ForceSide
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin RadSew

variable {W X : Angle}

/-- The real boundary point stays real and off the driver back to a time `s`, where it meets the driver or `s = 0`. -/
theorem birth (hA : AllGen W) {t : ℝ≥0} {θ : ℝ} (h1 : W t < θ) (h2 : θ < W t + 2 * π) :
    ∃ s : ℝ≥0, s ≤ t ∧ (∀ u : ℝ≥0, s ≤ u → u ≤ t → (coverStep W u t θ).im = 0) ∧
      (∀ u : ℝ≥0, s < u → u ≤ t → (coverStep W u t θ).re - W u ∈ Ioo 0 (2 * π)) ∧
      (coverStep W s t θ).re - W s ∈ Icc 0 (2 * π) ∧
      ((coverStep W s t θ).re - W s ∈ Ioo 0 (2 * π) → s = 0) := by
  have him : (0 : ℝ) ≤ (θ : ℂ).im := by simp
  set f : ℝ≥0 → ℂ := fun u => coverStep W u t θ with hf
  have hfc : ContinuousOn f (Iic t) := continuousOn_coverStep hA t him
  have hgap : ContinuousOn (fun u : ℝ≥0 => (f u).re - W u) (Iic t) :=
    (Complex.continuous_re.comp_continuousOn hfc).sub hA.cont.continuousOn
  have hft : f t = θ := coverStep_self hA t him
  let good : ℝ≥0 → Prop := fun u => (f u).im = 0 ∧ (f u).re - W u ∈ Ioo 0 (2 * π)
  have hgt : good t := by
    refine ⟨by rw [hft]; simp, ?_⟩
    rw [hft, Complex.ofReal_re]
    exact ⟨by linarith, by linarith⟩
  set G : Set ℝ≥0 := {s | s ≤ t ∧ ∀ u, s ≤ u → u ≤ t → good u} with hG
  have htG : t ∈ G := ⟨le_rfl, fun u h h' => by rw [le_antisymm h' h]; exact hgt⟩
  have hbdd : BddBelow G := OrderBot.bddBelow G
  set s := sInf G with hs
  have hst : s ≤ t := csInf_le hbdd htG
  have habove : ∀ u, s < u → u ≤ t → good u := by
    intro u hu hut
    obtain ⟨g, hg, hgu⟩ := exists_lt_of_csInf_lt ⟨t, htG⟩ hu
    exact hg.2 u hgu.le hut
  -- closedness at `s`
  have hclosed : (f s).im = 0 ∧ (f s).re - W s ∈ Icc 0 (2 * π) := by
    rcases hst.lt_or_eq with h | h
    · have hne : (𝓝[Ioc s t] s).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc h.ne]
        exact left_mem_Icc.2 h.le
      have hsub : Ioc s t ⊆ Iic t := fun u hu => hu.2
      have t1 : Tendsto (fun u => (f u).im) (𝓝[Ioc s t] s) (𝓝 (f s).im) :=
        ((Complex.continuous_im.comp_continuousOn hfc) s hst).mono hsub
      have t2 : Tendsto (fun u => (f u).re - W u) (𝓝[Ioc s t] s) (𝓝 ((f s).re - W s)) :=
        (hgap s hst).mono hsub
      refine ⟨?_, ?_⟩
      · refine tendsto_nhds_unique t1 (tendsto_const_nhds.congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with u hu using (habove u hu.1 hu.2).1.symm
      · refine isClosed_Icc.mem_of_tendsto t2 ?_
        filter_upwards [self_mem_nhdsWithin] with u hu using Ioo_subset_Icc_self (habove u hu.1 hu.2).2
    · rw [h]
      exact ⟨hgt.1, Ioo_subset_Icc_self hgt.2⟩
  refine ⟨s, hst, fun u hu hut => ?_, fun u hu hut => (habove u hu hut).2, hclosed.2, fun hin => ?_⟩
  · rcases hu.lt_or_eq with h | h
    · exact (habove u h hut).1
    · rw [← h]; exact hclosed.1
  by_contra h0
  have hs0 : 0 < s := pos_iff_ne_zero.2 h0
  have hsin : Real.sin (((f s).re - W s) / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hin.1]) (by linarith [hin.2])).ne'
  obtain ⟨Θ, -, -, hΘ⟩ := coverStep_back hA hs0 hsin
  have hfs : f s = (((f s).re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using hclosed.1)
  -- a left neighbourhood of `s` is good
  have hreal : ∀ᶠ u in 𝓝[Iic s] s, (f u).im = 0 := by
    have h1 : Tendsto (fun u : ℝ≥0 => (u : ℝ)) (𝓝[Iic s] s) (𝓝[Iic (s : ℝ)] (s : ℝ)) :=
      NNReal.continuous_coe.continuousWithinAt.tendsto_nhdsWithin fun u hu => NNReal.coe_le_coe.2 hu
    filter_upwards [h1.eventually hΘ, self_mem_nhdsWithin] with u hu hus
    rw [Real.toNNReal_coe] at hu
    have e : f u = coverStep W u s (f s) := coverStep_comp hA hus hst him
    rw [e, hfs, hu, Complex.ofReal_im]
  have hnear : ∀ᶠ u in 𝓝[Iic s] s, (f u).re - W u ∈ Ioo 0 (2 * π) :=
    ((hgap s hst).mono (Iic_subset_Iic.2 hst)).eventually (isOpen_Ioo.mem_nhds hin)
  have hboth : ∀ᶠ u in 𝓝[Iic s] s, good u := hreal.and hnear
  obtain ⟨l, hl, hsub⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' hs0).1 hboth
  obtain ⟨m, hlm, hms⟩ := exists_between (show l < s from hl)
  have hmG : m ∈ G := by
    refine ⟨hms.le.trans hst, fun u hmu hut => ?_⟩
    rcases le_or_gt u s with h | h
    · exact hsub ⟨hlm.trans_le hmu, h⟩
    · exact habove u h hut
  exact absurd (csInf_le hbdd hmG) (not_le.2 hms)

/-- The gap between the boundary point and the force point does not shrink backwards. -/
theorem gap_back (hA : AllGen W) (hF : ForceEq W X) {t s : ℝ≥0} {θ σ : ℝ}
    (him : ∀ u : ℝ≥0, s ≤ u → u ≤ t → (coverStep W u t θ).im = 0)
    (hin : ∀ u : ℝ≥0, s < u → u ≤ t → (coverStep W u t θ).re - W u ∈ Ioo 0 (2 * π)) (hst : s ≤ t)
    (hmono : ∀ x y : ℝ, x ∈ Ioo 0 (2 * π) → y ∈ Ioo 0 (2 * π) → 0 < σ * (x - y) →
      σ * (Real.cot (x / 2) - Real.cot (y / 2)) ≤ 0)
    (ht : 0 < σ * (W t + X t - θ)) :
    σ * (W t + X t - θ) ≤ σ * (W s + X s - (coverStep W s t θ).re) := by
  set Θ : ℝ → ℝ := fun u => (coverStep W u.toNNReal t θ).re with hΘ
  set D : ℝ≥0 → ℝ := fun u => σ * (W u + X u - (coverStep W u t θ).re) with hD
  have hθt : (coverStep W t t θ).re = θ := by
    rw [coverStep_self hA t (by simp), Complex.ofReal_re]
  have hDt : D t = σ * (W t + X t - θ) := by simp only [hD, hθt]
  rw [← hDt] at ht ⊢
  show D t ≤ D s
  have hDc : ContinuousOn D (Iic t) :=
    continuousOn_const.mul ((hA.cont.add hF.cont).continuousOn.sub
      (Complex.continuous_re.comp_continuousOn (continuousOn_coverStep hA t (by simp))))
  have main : ∀ u1 : ℝ≥0, s < u1 → u1 ≤ t → D t ≤ D u1 := by
    intro u1 hsu hut
    set S : Set ℝ≥0 := Icc u1 t ∩ {b | D t ≤ D b} with hS
    have hSc : IsClosed S :=
      (hDc.mono fun b hb => hb.2).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hSne : S.Nonempty := ⟨t, ⟨hut, le_rfl⟩, show D t ≤ D t from le_rfl⟩
    have hSb : BddBelow S := OrderBot.bddBelow S
    obtain ⟨⟨hb1, hb2⟩, hbD⟩ := hSc.csInf_mem hSne hSb
    set b := sInf S with hb
    rcases hb1.lt_or_eq with hlt | heq
    swap
    · rw [heq]; exact hbD
    exfalso
    -- the gap is positive on a left neighbourhood of `b`
    have hpos : ∀ᶠ u in 𝓝[Iic b] b, 0 < D u :=
      ((hDc b hb2).mono (Iic_subset_Iic.2 hb2)).eventually
        (isOpen_Ioi.mem_nhds (show 0 < D b from ht.trans_le hbD))
    have hb0 : 0 < b := lt_of_le_of_lt bot_le hlt
    obtain ⟨l, hl, hsub⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' hb0).1 hpos
    obtain ⟨c, hcl, hcb⟩ := exists_between (max_lt (show l < b from hl) hlt)
    have hu1c : u1 < c := (le_max_right _ _).trans_lt hcl
    have hlc : l < c := (le_max_left _ _).trans_lt hcl
    have hsc : s < c := hsu.trans hu1c
    have hcb' : (c : ℝ) ≤ b := NNReal.coe_le_coe.2 hcb.le
    -- the flow of the boundary point between `c` and `b`
    have hmem : ∀ u ∈ Icc (c : ℝ) b, c ≤ u.toNNReal ∧ u.toNNReal ≤ b ∧ ((u.toNNReal : ℝ≥0) : ℝ) = u := by
      intro u hu
      have h0 : (0 : ℝ) ≤ u := c.coe_nonneg.trans hu.1
      refine ⟨?_, ?_, Real.coe_toNNReal _ h0⟩
      · exact Real.le_toNNReal_iff_coe_le h0 |>.2 hu.1
      · exact Real.toNNReal_le_iff_le_coe.2 hu.2
    set g : ℝ → ℝ := fun u => Real.cot ((Θ u - W u.toNNReal) / 2) with hg
    have hder : ∀ u ∈ Icc (c : ℝ) b, HasDerivWithinAt Θ (g u) (Iic u) u := by
      intro u hu
      obtain ⟨m1, m2, m3⟩ := hmem u hu
      have hsv : s < u.toNNReal := hsc.trans_le m1
      have hvt : u.toNNReal ≤ t := m2.trans hb2
      have hv0 : 0 < u.toNNReal := lt_of_le_of_lt bot_le hsv
      have hg' := hin _ hsv hvt
      have := hasDerivWithinAt_back hA hv0 hvt (him _ hsv.le hvt)
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [hg'.1]) (by linarith [hg'.2])).ne'
      rw [m3] at this
      exact this
    have hΘc : ContinuousOn Θ (Icc (c : ℝ) b) := by
      refine (Complex.continuous_re.comp_continuousOn (continuousOn_coverStep hA t (z := θ) (by simp))).comp
        continuous_real_toNNReal.continuousOn fun u hu => ?_
      exact (hmem u hu).2.1.trans hb2
    have hgc : ContinuousOn g (Icc (c : ℝ) b) := by
      have h1 : ContinuousOn (fun u : ℝ => (Θ u - W u.toNNReal) / 2) (Icc (c : ℝ) b) :=
        (hΘc.sub (hA.cont.comp continuous_real_toNNReal).continuousOn).div_const 2
      have h2 : ∀ u ∈ Icc (c : ℝ) b, Real.sin ((Θ u - W u.toNNReal) / 2) ≠ 0 := by
        intro u hu
        obtain ⟨m1, m2, -⟩ := hmem u hu
        have hg' := hin _ (hsc.trans_le m1) (m2.trans hb2)
        exact (Real.sin_pos_of_pos_of_lt_pi (by simp only [hΘ]; linarith [hg'.1])
          (by simp only [hΘ]; linarith [hg'.2])).ne'
      have := (Real.continuous_cos.comp_continuousOn h1).div (Real.continuous_sin.comp_continuousOn h1) h2
      exact this.congr fun u _ => by simp only [hg, Real.cot_eq_cos_div_sin, Function.comp, Pi.div_apply]
    have hgi : IntervalIntegrable g volume (c : ℝ) b :=
      (hgc.mono (by rw [uIcc_of_le hcb'])).intervalIntegrable
    have hΘint : ∫ u in (c : ℝ)..b, g u = Θ b - Θ c := by
      have hr := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := fun x => Θ (-x))
        (f' := fun x => -g (-x)) (neg_le_neg hcb')
        (hΘc.comp continuous_neg.continuousOn fun x hx => ⟨le_neg.1 hx.2, neg_le.1 hx.1⟩)
        (fun x hx => by
          have hx' : -x ∈ Icc (c : ℝ) b := ⟨le_neg.1 hx.2.le, neg_le.1 hx.1.le⟩
          have := (hder _ hx').comp x ((hasDerivAt_neg x).hasDerivWithinAt (s := Ioi x))
            (fun y hy => show -y ≤ -x from neg_le_neg (le_of_lt hy))
          simpa only [mul_neg_one, Function.comp_def] using this)
        ((hgc.comp continuous_neg.continuousOn fun x hx => by
          rw [uIcc_of_le (neg_le_neg hcb')] at hx
          exact ⟨le_neg.1 hx.2, neg_le.1 hx.1⟩).neg.intervalIntegrable)
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg, neg_neg, neg_neg] at hr
      linarith
    -- the force point
    have hci : ∀ v : ℝ≥0, IntervalIntegrable (fun u : ℝ => Real.cot (X u.toNNReal / 2)) volume 0 v :=
      fun v => GapContraction.intervalIntegrable_cot hF.cont (hF.coll v)
    have hXi : IntervalIntegrable (fun u : ℝ => Real.cot (X u.toNNReal / 2)) volume (c : ℝ) b :=
      (hci c).symm.trans (hci b)
    have hXint : ∫ u in (c : ℝ)..b, Real.cot (X u.toNNReal / 2) = (W b + X b) - (W c + X c) := by
      rw [hF.eqn b, hF.eqn c]
      have := intervalIntegral.integral_interval_sub_left (hci b) (hci c)
      unfold cotInt
      linarith
    have hae : ∀ᵐ u ∂volume.restrict (Icc (c : ℝ) b),
        σ * (Real.cot (X u.toNNReal / 2) - g u) ≤ 0 := by
      have h1 := (hF.coll b).1
      have h2 : ∀ᵐ u ∂volume.restrict (Icc (c : ℝ) b), X u.toNNReal ∈ Ioo 0 (2 * π) :=
        ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc c.coe_nonneg le_rfl) h1
      filter_upwards [h2, ae_restrict_mem measurableSet_Icc] with u hu hmu
      obtain ⟨m1, m2, -⟩ := hmem u hmu
      have hg' := hin _ (hsc.trans_le m1) (m2.trans hb2)
      have hDu : 0 < D u.toNNReal := hsub ⟨hlc.trans_le m1, m2⟩
      refine hmono _ _ hu hg' ?_
      have e : σ * (X u.toNNReal - (Θ u - W u.toNNReal)) = D u.toNNReal := by
        simp only [hD, hΘ]; ring
      simp only [hΘ] at e ⊢
      rw [e]; exact hDu
    have hint : ∫ u in (c : ℝ)..b, σ * (Real.cot (X u.toNNReal / 2) - g u) ≤ 0 := by
      rw [intervalIntegral.integral_of_le hcb', ← integral_Icc_eq_integral_Ioc]
      exact integral_nonpos_of_ae hae
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hXi hgi, hXint, hΘint] at hint
    have hDbc : D b ≤ D c := by
      have eb : Θ b = (coverStep W b t θ).re := by simp only [hΘ, Real.toNNReal_coe]
      have ec : Θ c = (coverStep W c t θ).re := by simp only [hΘ, Real.toNNReal_coe]
      rw [eb, ec] at hint
      simp only [hD]
      linarith
    have hcS : c ∈ S := ⟨⟨hu1c.le, hcb.le.trans hb2⟩, le_trans hbD hDbc⟩
    exact absurd (csInf_le hSb hcS) (not_le.2 hcb)
  rcases hst.lt_or_eq with h | h
  · have hne : (𝓝[Ioc s t] s).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc h.ne]
      exact left_mem_Icc.2 h.le
    refine ge_of_tendsto (x := 𝓝[Ioc s t] s) ((hDc s hst).mono fun u hu => hu.2) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu using main u hu.1 hu.2
  · rw [h]

theorem cot_half_antitone {x y : ℝ} (hx : x ∈ Ioo 0 (2 * π)) (hy : y ∈ Ioo 0 (2 * π)) (h : y < x) :
    Real.cot (x / 2) ≤ Real.cot (y / 2) := by
  have sx : 0 < Real.sin (x / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
  have sy : 0 < Real.sin (y / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_le_div_iff₀ sx sy]
  have h1 : 0 ≤ Real.sin (x / 2 - y / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hx.2, hy.1])
  rw [Real.sin_sub] at h1
  linarith

/-- **Between the driver and the force point** a boundary point comes from the tip on the lower side, or from the
circle arc between driver and force point at time 0. -/
theorem side_low (hA : AllGen W) (hF : ForceEq W X) {t : ℝ≥0} {θ : ℝ} (h1 : W t < θ) (h2 : θ < W t + X t) :
    (∃ s ≤ t, radialCoverInv W t θ = radialCoverTip W s) ∨
      ∃ a : ℝ, W 0 < a ∧ a < W 0 + X 0 ∧ radialCoverInv W t θ = a := by
  obtain ⟨s, hst, him, hin, hcl, h0⟩ := birth hA h1 (h2.trans_le (by linarith [(hF.mem t).2]))
  have hg := gap_back hA hF (σ := 1) him hin hst
    (fun x y hx hy h => by
      have := cot_half_antitone hx hy (show y < x by linarith)
      linarith) (by linarith)
  have hstep : radialCoverInv W t θ = radialCoverInv W s (coverStep W s t θ) := by
    have := coverInv_step hA hst (z := θ) (by simp)
    exact this
  have hre : coverStep W s t θ = (((coverStep W s t θ).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simpa using him s le_rfl hst)
  have h2π : (coverStep W s t θ).re - W s ≠ 2 * π := fun h => by linarith [(hF.mem s).2]
  by_cases h : (coverStep W s t θ).re - W s = 0
  · refine Or.inl ⟨s, hst, ?_⟩
    rw [hstep, hre, show (coverStep W s t θ).re = W s by linarith]
    rfl
  · have hs0 : s = 0 := h0 ⟨lt_of_le_of_ne hcl.1 (Ne.symm h), lt_of_le_of_ne hcl.2 h2π⟩
    refine Or.inr ⟨(coverStep W s t θ).re, ?_, ?_, ?_⟩
    · have := lt_of_le_of_ne hcl.1 (Ne.symm h)
      rw [hs0] at this ⊢; linarith
    · rw [hs0] at hg ⊢; linarith
    · have hg0 : diskGenerated W 0 := by
        have := hA.gen 0 0
        rwa [N23_1Fin.shiftW_zero] at this
      rw [hstep, hs0, radialCoverInv_zero hA.cont hg0 (coverStep_im hA (by simp))]
      rw [hs0] at hre
      exact hre

/-- **Beyond the force point** it comes from the tip on the upper side, or from the other circle arc. -/
theorem side_high (hA : AllGen W) (hF : ForceEq W X) {t : ℝ≥0} {θ : ℝ} (h1 : W t + X t < θ)
    (h2 : θ < W t + 2 * π) :
    (∃ s ≤ t, radialCoverInv W t θ = radialCoverTip W s + 2 * π) ∨
      ∃ a : ℝ, W 0 + X 0 < a ∧ a < W 0 + 2 * π ∧ radialCoverInv W t θ = a := by
  obtain ⟨s, hst, him, hin, hcl, h0⟩ := birth hA (show W t < θ by linarith [(hF.mem t).1]) h2
  have hg := gap_back hA hF (σ := -1) him hin hst
    (fun x y hx hy h => by
      have := cot_half_antitone hy hx (show x < y by linarith)
      linarith) (by linarith)
  have hstep : radialCoverInv W t θ = radialCoverInv W s (coverStep W s t θ) := by
    have := coverInv_step hA hst (z := θ) (by simp)
    exact this
  have hre : coverStep W s t θ = (((coverStep W s t θ).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simpa using him s le_rfl hst)
  have h00 : (coverStep W s t θ).re - W s ≠ 0 := fun h => by linarith [(hF.mem s).1]
  by_cases h : (coverStep W s t θ).re - W s = 2 * π
  · refine Or.inl ⟨s, hst, ?_⟩
    have hgs : diskGenerated W s := by
      have := hA.gen 0 s
      rwa [N23_1Fin.shiftW_zero] at this
    have e := (radialCoverInv_spec hA.cont hgs).2.2.2.2.2.2 (W s : ℂ) 1
    have ec : (((coverStep W s t θ).re : ℝ) : ℂ) = (W s : ℂ) + 2 * π * (1 : ℤ) := by
      rw [show (coverStep W s t θ).re = W s + 2 * π by linarith]
      push_cast; ring
    rw [hstep, hre, ec, e]
    unfold radialCoverTip
    push_cast; ring
  · have hs0 : s = 0 := h0 ⟨lt_of_le_of_ne hcl.1 (Ne.symm h00), lt_of_le_of_ne hcl.2 h⟩
    refine Or.inr ⟨(coverStep W s t θ).re, ?_, ?_, ?_⟩
    · rw [hs0] at hg ⊢; linarith
    · have := lt_of_le_of_ne hcl.2 h
      rw [hs0] at this ⊢; linarith
    · have hg0 : diskGenerated W 0 := by
        have := hA.gen 0 0
        rwa [N23_1Fin.shiftW_zero] at this
      rw [hstep, hs0, radialCoverInv_zero hA.cont hg0 (coverStep_im hA (by simp))]
      rw [hs0] at hre
      exact hre

end IGBlueprint.Lib.N79_1ForceSide

#print axioms IGBlueprint.Lib.N79_1ForceSide.side_low
#print axioms IGBlueprint.Lib.N79_1ForceSide.side_high
