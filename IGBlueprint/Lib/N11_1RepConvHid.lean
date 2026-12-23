import IGBlueprint.Lib.N11_1RepConvFlow
import IGBlueprint.Lib.N15_1RetD
import InteractingSLE.Spec.Restart.FCAux79SideSignCorner

/-! # Node 11.1, `Conv`: the hidden interval

The real points between the images of `0-` and `0+` after the time `u` are sent by the inverse map to the piece
`η [u, s]` of the trace. A barrier which is small on this piece bounds the angle of the interval. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv IsForwardSol)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE InteractingSLE.MartChar.RealFlow

namespace IGBlueprint.Lib.N11_1Rep

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {r x u s : ℝ}

/-- The images of `0+` and `0-`. -/
def bp (W : ℝ → ℝ) (r : ℝ) : ℝ := rightImg W 0 r - W r
def bm (W : ℝ → ℝ) (r : ℝ) : ℝ := -rightImg (fun s => -W s) 0 r - W r

theorem bp_nonneg (hW : Continuous W) (hr : 0 ≤ r) : 0 ≤ bp W r := sub_nonneg.2 (le_rightImg hW 0 hr)
theorem bm_nonpos (hW : Continuous W) (hr : 0 ≤ r) : bm W r ≤ 0 := by
  have := le_rightImg (w := fun s => -W s) hW.neg 0 hr
  unfold bm; linarith

theorem toLT (hη : IsLoewnerTrace W η) (T : ℝ) : IsLoewnerTraceLT W T η :=
  ⟨hη.1, hη.2.1.mono fun _ h => h.1, fun t h0 _ => hη.2.2 t h0⟩

/-- **The hidden interval lands on the trace.** -/
theorem land (hη : IsLoewnerTrace W η) (hW : Continuous W) (h0 : W 0 = 0) (hr : 0 ≤ r)
    (hx : x ∈ Ioo (bm W r) (bp W r)) : extendFrom QuantumZipper.H (fwdMapInv W r) (x : ℂ) ∈ η '' Icc 0 r := by
  have hL := toLT hη (r + 1)
  have hr1 : r < r + 1 := lt_add_one r
  by_contra hn
  have him := (N15_1.extendFrom_real_LT hL hW h0 hr hr1 x).resolve_left hn
  set y : ℝ := (extendFrom QuantumZipper.H (fwdMapInv W r) (x : ℂ)).re with hy
  have hye : extendFrom QuantumZipper.H (fwdMapInv W r) (x : ℂ) = y := Complex.ext (by simp [hy]) (by simp [him])
  have hlim : Tendsto (fwdMapInv W r) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (y : ℂ)) := by
    rw [← hye]
    exact (hL.hasBdryLimits hW h0 hr hr1).tendsto (ofReal_mem_Hbar x)
  rw [hye] at hn
  have : (𝓝[QuantumZipper.H] (x : ℂ)).NeBot := Exist.StagedLaw.neBot_nhdsWithin_H_real x
  have hev : ∀ᶠ w in 𝓝[QuantumZipper.H] (x : ℂ), fwdMapInv W r w ∈ QuantumZipper.H \ fwdHull W r :=
    eventually_nhdsWithin_of_forall fun w hw => QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW h0 hr hw
  have hy0 : y ≠ 0 := fun h => hn ⟨0, ⟨le_rfl, hr⟩, by rw [hη.1, h, Complex.ofReal_zero]⟩
  obtain ⟨v, hv⟩ := GB7a.exists_isForwardSol_of_mem_closure hW h0 hL hr hr1 hy0 hn
    (mem_closure_of_tendsto hlim hev)
  have hvr : v r = x := by
    have h1 := tendsto_fwdMap_of_isForwardSol hW hr hv
    have h2 : Tendsto (fwdMapInv W r) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝[QuantumZipper.H] (y : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, hev.mono fun _ h => h.1⟩
    refine tendsto_nhds_unique (h1.comp h2) ?_
    refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (QuantumZipper.RS.fwdMap_fwdMapInv hW h0 hr hw).symm
  rcases lt_or_gt_of_ne hy0 with h | h
  · have := Sec7.SideHeightBox.le_neg_rightImg_of_isForwardSol hW h0 hr h hv
    rw [hvr, Complex.ofReal_re] at this
    exact absurd hx.1 (not_lt.2 this)
  · have := Restart.FCAux79.rightImg_sub_le_of_isForwardSol hW h0 hr h hv
    rw [hvr, Complex.ofReal_re] at this
    exact absurd hx.2 (not_lt.2 this)

/-- **The hidden interval after the time `u` lands on the piece after `u`.** -/
theorem land_shift (hη : IsLoewnerTrace W η) (hW : Continuous W) (h0 : W 0 = 0) (hu : 0 ≤ u) (hus : u ≤ s)
    (hx : x ∈ Ioo (bm (shiftDrive W u) (s - u)) (bp (shiftDrive W u) (s - u))) :
    ∃ t ∈ Icc u s, Tendsto (fwdMapInv W s) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (η t)) := by
  obtain ⟨h1, h2⟩ := hη.isLoewnerTrace_shift_and_extendFrom hW h0 hu
  have hV := QuantumZipper.RS.continuous_shiftDrive hW u
  have hr : 0 ≤ s - u := sub_nonneg.2 hus
  obtain ⟨t, ht, he⟩ := land h1 hV (QuantumZipper.RS.shiftDrive_zero W u) hr hx
  refine ⟨u + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  have h3 := ((toLT h1 (s - u + 1)).hasBdryLimits hV (QuantumZipper.RS.shiftDrive_zero W u) hr (lt_add_one _)).tendsto (ofReal_mem_Hbar x)
  rw [← he] at h3
  have h4 : loewnerTip (shiftDrive W u) t ∈ Hbar := by
    have : (𝓝[QuantumZipper.H] (x : ℂ)).NeBot := Exist.StagedLaw.neBot_nhdsWithin_H_real x
    refine isClosed_Hbar.mem_of_tendsto h3 (eventually_nhdsWithin_of_forall fun w hw => ?_)
    exact QuantumZipper.H_subset_Hbar (QuantumZipper.RS.fwdMapInv_mem_H hV (QuantumZipper.RS.shiftDrive_zero W u) hr hw)
  have h5 := ((toLT hη (u + 1)).hasBdryLimits hW h0 hu (lt_add_one _)).tendsto h4
  rw [h2 t ht.1] at h5
  have h6 : Tendsto (fwdMapInv (shiftDrive W u) (s - u)) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝[QuantumZipper.H] (loewnerTip (shiftDrive W u) t)) :=
    tendsto_nhdsWithin_iff.2 ⟨h3, eventually_nhdsWithin_of_forall fun w hw =>
      QuantumZipper.RS.fwdMapInv_mem_H hV (QuantumZipper.RS.shiftDrive_zero W u) hr hw⟩
  refine (h5.comp h6).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have := QuantumZipper.RS.fwdMapInv_add_shift hW h0 hu hr hw
  rw [add_sub_cancel] at this
  exact this.symm

/-! ### The barrier -/

theorem harm_arg (b : ℝ) : InnerProductSpace.HarmonicOnNhd (fun w : ℂ => (w - (b : ℝ)).arg) QuantumZipper.H := fun w hw => by
  have h1 : 0 < (w - (b : ℝ)).im := by simpa using (show 0 < w.im from hw)
  have h2 : AnalyticAt ℂ (fun w : ℂ => Complex.log (w - (b : ℝ))) w :=
    (analyticAt_id.sub analyticAt_const).clog (Complex.mem_slitPlane_iff.2 (Or.inr h1.ne'))
  have h3 := h2.harmonicAt_im
  simpa only [Complex.log_im] using h3

theorem tendsto_arg_left {b x : ℝ} (h : b < x) : Tendsto (fun w : ℂ => (w - (b : ℝ)).arg) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 0) := by
  have h1 : (x : ℂ) - (b : ℝ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using h))
  have h2 : ContinuousAt (fun w : ℂ => (w - (b : ℝ)).arg) (x : ℂ) :=
    (Complex.continuousAt_arg h1).comp (f := fun w : ℂ => w - (b : ℝ)) (continuousAt_id.sub continuousAt_const)
  have h3 : ((x : ℂ) - (b : ℝ)).arg = 0 := by
    rw [← Complex.ofReal_sub, Complex.arg_ofReal_of_nonneg (sub_nonneg.2 h.le)]
  have := h2.tendsto.mono_left (nhdsWithin_le_nhds (s := QuantumZipper.H))
  rwa [h3] at this

theorem tendsto_arg_right {b x : ℝ} (h : x < b) : Tendsto (fun w : ℂ => (w - (b : ℝ)).arg) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 Real.pi) := by
  have h1 : -((x : ℂ) - (b : ℝ)) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using h))
  have h2 : ContinuousAt (fun w : ℂ => (-(w - (b : ℝ))).arg + Real.pi) (x : ℂ) :=
    ((Complex.continuousAt_arg h1).comp (f := fun w : ℂ => -(w - (b : ℝ)))
      (continuousAt_id.sub continuousAt_const).neg).add continuousAt_const
  have h3 : (-((x : ℂ) - (b : ℝ))).arg = 0 := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_neg, Complex.arg_ofReal_of_nonneg (by linarith)]
  have h4 := h2.tendsto.mono_left (nhdsWithin_le_nhds (s := QuantumZipper.H))
  rw [h3, zero_add] at h4
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have h5 : 0 < (w - (b : ℝ)).im := by simpa using (show 0 < w.im from hw)
  rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos h5]
  ring

/-- **The barrier bound.** A function which is small on the piece of the trace after `u` bounds the angle at which
the hidden interval is seen. -/
theorem hid_le (hη : IsLoewnerTrace W η) (hW : Continuous W) (h0 : W 0 = 0) (hu : 0 ≤ u) (hus : u ≤ s)
    {B : ℂ → ℂ} {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R)
    (hB : DifferentiableOn ℂ B (QuantumZipper.H \ fwdHull W s)) (hB0 : ∀ z ∈ QuantumZipper.H \ fwdHull W s, B z ≠ 0)
    (hBR : ∀ z ∈ QuantumZipper.H \ fwdHull W s, ‖B z‖ ≤ R)
    (hc : ∀ t ∈ Icc u s, ContinuousAt B (η t)) (hBδ : ∀ t ∈ Icc u s, ‖B (η t)‖ ≤ δ)
    {w : ℂ} (hw : w ∈ QuantumZipper.H) :
    ((w - (bp (shiftDrive W u) (s - u) : ℝ)).arg - (w - (bm (shiftDrive W u) (s - u) : ℝ)).arg) * Real.log (R / δ) ≤
      Real.pi * Real.log (R / ‖B (fwdMapInv W s w)‖) := by
  have hs : 0 ≤ s := hu.trans hus
  have hR : 0 < R := hδ.trans hδR
  have hV := QuantumZipper.RS.continuous_shiftDrive hW u
  have hr : 0 ≤ s - u := sub_nonneg.2 hus
  set p := bp (shiftDrive W u) (s - u) with hp
  set q := bm (shiftDrive W u) (s - u) with hq
  have hqp : q ≤ p := (bm_nonpos hV hr).trans (bp_nonneg hV hr)
  set Λ := Real.log (R / δ) with hΛ
  have hΛ0 : 0 < Λ := Real.log_pos ((one_lt_div hδ).2 hδR)
  have hF := isConformalBijection_fwdMapInv hW h0 hs
  have hmem : ∀ v ∈ QuantumZipper.H, fwdMapInv W s v ∈ QuantumZipper.H \ fwdHull W s := fun v hv =>
    QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW h0 hs hv
  have hop : IsOpen (QuantumZipper.H \ fwdHull W s) := QuantumZipper.FwdHolo.isOpen_compl_fwdHull hW hs
  have hpos : ∀ v ∈ QuantumZipper.H, 0 < ‖B (fwdMapInv W s v)‖ := fun v hv => norm_pos_iff.2 (hB0 _ (hmem v hv))
  have hd0 : ∀ v ∈ QuantumZipper.H, 0 ≤ (v - (p : ℝ)).arg - (v - (q : ℝ)).arg ∧
      (v - (p : ℝ)).arg - (v - (q : ℝ)).arg ≤ Real.pi := fun v hv => by
    have h1 : 0 ≤ (v - (q : ℝ)).arg := Complex.arg_nonneg_iff.2 (by simpa using (show 0 < v.im from hv).le)
    exact ⟨sub_nonneg.2 (arg_sub_mono hv hqp), by linarith [Complex.arg_le_pi (v - (p : ℝ))]⟩
  have hlog : ∀ v ∈ QuantumZipper.H, Real.log ‖B (fwdMapInv W s v)‖ ≤ Real.log R := fun v hv =>
    Real.log_le_log (hpos v hv) (hBR _ (hmem v hv))
  have key := le_zero_of_harmonicOnNhd_H {p, q}
    (f := fun v => Λ * ((v - (p : ℝ)).arg - (v - (q : ℝ)).arg) +
      Real.pi * (Real.log ‖B (fwdMapInv W s v)‖ - Real.log R)) (fun v hv => ?_) ?_ (fun x hx ε hε => ?_) w hw
  · rw [Real.log_div hR.ne' (hpos w hw).ne']
    linarith
  · have h1 := ((harm_arg p v hv).sub (harm_arg q v hv)).const_smul (c := Λ)
    have h2 : AnalyticAt ℂ (fun v => B (fwdMapInv W s v)) v :=
      (hB.analyticAt (hop.mem_nhds (hmem v hv))).comp
        (hF.1.analyticAt (QuantumZipper.isOpen_H.mem_nhds hv))
    have h3 := ((h2.harmonicAt_log_norm (hB0 _ (hmem v hv))).sub
      (InnerProductSpace.harmonicAt_const (Real.log R))).const_smul (c := Real.pi)
    exact h1.add h3
  · refine ⟨Λ * Real.pi, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have h1 := mul_le_mul_of_nonneg_left (hd0 v hv).2 hΛ0.le
    have h2 := mul_nonneg Real.pi_pos.le (sub_nonneg.2 (hlog v hv))
    show Λ * _ + _ ≤ _
    linarith
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    by_cases hin : x ∈ Ioo q p
    · obtain ⟨t, ht, hlim⟩ := land_shift hη hW h0 hu hus hin
      have h1 := ((hc t ht).tendsto.comp hlim).norm
      have h2 : ‖B (η t)‖ < δ * Real.exp (ε / Real.pi) := by
        refine (hBδ t ht).trans_lt (lt_mul_of_one_lt_right hδ (Real.one_lt_exp_iff.2 (div_pos hε Real.pi_pos)))
      filter_upwards [h1.eventually (gt_mem_nhds h2), self_mem_nhdsWithin] with v hv hvH
      have h3 := Real.log_le_log (hpos v hvH) (le_of_lt hv)
      rw [Real.log_mul hδ.ne' (Real.exp_pos _).ne', Real.log_exp] at h3
      have h4 := mul_le_mul_of_nonneg_left (hd0 v hvH).2 hΛ0.le
      have h5 := mul_le_mul_of_nonneg_left h3 Real.pi_pos.le
      have h6 : Real.pi * (Real.log δ + ε / Real.pi) = Real.pi * Real.log δ + ε := by
        rw [mul_add, mul_div_cancel₀ _ Real.pi_pos.ne']
      have h7 : Λ = Real.log R - Real.log δ := Real.log_div hR.ne' hδ.ne'
      rw [h6] at h5
      have h8 : Λ * Real.pi = Real.pi * Real.log R - Real.pi * Real.log δ := by rw [h7]; ring
      show Λ * _ + Real.pi * (_ - _) ≤ ε
      rw [mul_sub Real.pi]
      linarith
    · have h1 : Tendsto (fun v : ℂ => Λ * ((v - (p : ℝ)).arg - (v - (q : ℝ)).arg)) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 0) := by
        rcases lt_or_gt_of_ne hx.1 with h | h
        · have h' : x < q := lt_of_le_of_ne (not_lt.1 fun h2 => hin ⟨h2, h⟩) hx.2
          simpa using ((tendsto_arg_right h).sub (tendsto_arg_right h')).const_mul Λ
        · simpa using ((tendsto_arg_left h).sub (tendsto_arg_left (hqp.trans_lt h))).const_mul Λ
      filter_upwards [h1.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with v hv hvH
      have h2 := mul_nonneg Real.pi_pos.le (sub_nonneg.2 (hlog v hvH))
      show Λ * _ + _ ≤ ε
      linarith

end IGBlueprint.Lib.N11_1Rep
