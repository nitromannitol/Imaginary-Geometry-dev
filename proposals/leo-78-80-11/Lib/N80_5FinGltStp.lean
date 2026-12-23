import IGBlueprint.Lib.N80_5FinGltHgt
import IGBlueprint.Lib.N80_5FinStbRay

/-!
# Node 80.5, lift along a growth step: the integer is the same

`onLift_growth`: if `J` is grown from `I` along a line, and both are carried by the ray `e`, then the integers of the two lifts are the same.
On the strip of `J` the lifted inverse chart of the radial path (`glue`) and the step of the logarithm at infinity (`extLogs_step`) are one
function, so the difference of the two heights is the difference of the two values of the driver.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical NNReal

namespace IGBlueprint.Lib.N80_5FinGlt

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N80_3Fin.Grw IGBlueprint.Lib.N80_3Fin.Clk IGBlueprint.Lib.N80_3Fin.Edg

/-! ### Rays which are only given up to a time -/

/-- A generated ray and a ray given up to `T`, with one prefix. -/
theorem geo_match {g e : PlaneRay} {T : ℝ} (hg : g.generated) (hgeo : e.geometricTo T) (hs : g.prefixTo T = e.prefixTo T) :
    (∀ t ≤ T, g.η t = e.η t) ∧ ∃ n : ℤ, ∀ t ≤ T, g.U t = e.U t + n * fullTurn := by
  set f : PlaneRay := bare (e.absolute T) with hf
  have ha := N30_1PastGeometry.geometricTo_absolute hgeo le_rfl
  have hfg : f.geometricTo T := by
    obtain ⟨h1, h2, h3, h4⟩ := ha
    exact ⟨h1, h2, h3, fun s hs => ⟨⟨le_rfl, Real.two_pi_pos.le⟩, (h4 s hs).2.1, (h4 s hs).2.2.1, (h4 s hs).2.2.2⟩⟩
  have cm : ∀ {X : Type} [TopologicalSpace X] {φ : ℝ → X}, ContinuousOn φ (Iic T) → Continuous (φ ∘ min T) := fun {X} _ {φ} hφ =>
    hφ.comp_continuous (continuous_const.min continuous_id) fun x => min_le_left T x
  have hreg : f ∈ N22_1.PrefixRegular :=
    N22_1.prefixRegular_of_cont ⟨⟨cm hgeo.2.1, cm hgeo.2.2.1⟩, continuous_const⟩ ha.1
  have hpre : (bare g).prefixTo T = f.prefixTo T := by
    have h1 : f.prefixTo T = e.prefixTo T := N27_1.StopAgree.prefixTo_absolute (e := e) le_rfl
    rw [h1]
    exact hs
  have h2 := (N27_1.StoppedRead.eq_of_prefixTo_to (bare_gen hg T) hfg (bare_reg hg) hreg hpre).2
  have h3 : ∀ t ≤ T, g.η t = e.η t := fun t ht => (h2 ht).trans (N27_1.StopAgree.absolute_eta_of_le ht)
  exact ⟨h3, N27_1.StoppedRead.U_shift_of_prefix_to (hg T) hgeo h3⟩

/-! ### The logarithms of one step -/

/-- The two logarithms of the inverse radial map have the same imaginary part. -/
theorem ratio_im {W : Angle} (hW : Continuous W) {t : ℝ≥0} (hg : diskGenerated W t) {ζ : ℂ} (hζ : ζ ∈ D) :
    (logRatio D (radialInv W t) (-(t : ℝ)) ζ).im = (N23_1.radialCoverLog W t ζ).im := by
  have hW' : ContinuousOn (fun u : ℝ => W u.toNNReal) (Icc 0 (t : ℝ)) := (hW.comp continuous_real_toNNReal).continuousOn
  obtain ⟨a1, a2, a3⟩ := logRatio_radialInv hW'
  obtain ⟨b1, b2, b3⟩ := N23_1.radialCoverLog_spec hW hg
  have h0 : (0 : ℂ) ∈ D := Metric.mem_ball_self one_pos
  have h1 := N79_Arms.const_turns (S := D) (f := fun z => (logRatio D (radialInv W t) (-(t : ℝ)) z - N23_1.radialCoverLog W t z).im)
    (convex_ball (0 : ℂ) 1).isPreconnected
    (Complex.continuous_im.comp_continuousOn (a1.continuousOn.sub (b1.mono subset_closure))) (fun z hz => by
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((a3 z hz).trans (b3 z (subset_closure hz)).symm)
      refine ⟨n, ?_⟩
      show (_ - _ : ℂ).im = _
      rw [hn, add_sub_cancel_left]
      simp) hζ h0
  simp only [a2, b2] at h1
  rw [Complex.sub_im] at h1
  have h2 : (((-(t : ℝ) : ℝ) : ℂ) - (-(t : ℝ) : ℂ)).im = 0 := by simp
  linarith [h1.trans h2]

/-! ### The outer logarithm -/

theorem near_outer {m : ℝ} (hm : 0 < m) {J : AnnularCut} (hJ : J.modulus = m) : (𝓝[J.openStrip] (J.modulus : ℂ)).NeBot := by
  subst hJ
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  have h : J.openStrip = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
  rw [h, Complex.closure_preimage_re, closure_Ioo hm.ne]
  show ((J.modulus : ℝ) : ℂ).re ∈ Icc 0 J.modulus
  simpa using hm.le

theorem outer_same {I J : AnnularCut} (hI : I.marked) (hJ : J.marked) (ho : J.outer = I.outer) {Φ : ℂ → ℂ}
    (hc : ContinuousOn Φ J.openStrip) (hΦ : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w)
    (hr : Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ))) {w : ℂ} (hw : w ∈ J.openStrip) :
    J.diskLog w = I.diskLog (Φ w) ∧ (J.diskLift w).im = (I.diskLift (Φ w)).im := by
  have hlog : ∀ w ∈ J.openStrip, J.diskLog w = I.diskLog (Φ w) := fun w hw => by
    unfold AnnularCut.diskLog
    rw [ho, (hΦ w hw).2]
  refine ⟨hlog w hw, ?_⟩
  obtain ⟨a1, a2, a3⟩ := N78_Member.diskLift_spec J hJ
  obtain ⟨b1, b2, b3⟩ := N78_Member.diskLift_spec I hI
  have hcf : ContinuousOn (fun w => (J.diskLift w - I.diskLift (Φ w)).im) J.openStrip :=
    Complex.continuous_im.comp_continuousOn (a1.continuousOn.sub (b1.continuousOn.comp hc fun w hw => (hΦ w hw).1))
  have hn : ∀ w ∈ J.openStrip, ∃ n : ℤ, (J.diskLift w - I.diskLift (Φ w)).im = n * (2 * π) := fun w hw => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (((a2 w hw).trans (hlog w hw)).trans (b2 _ (hΦ w hw).1).symm)
    exact ⟨n, by rw [hn, add_sub_cancel_left]; simp⟩
  have := near_outer hJ.2.2.2.1 (J := J) rfl
  have hl : Tendsto (fun w => (J.diskLift w - I.diskLift (Φ w)).im) (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 0) := by
    have h1 : Tendsto (fun w => I.diskLift (Φ w)) (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 0) :=
      b3.comp (tendsto_nhdsWithin_iff.2 ⟨hr, eventually_nhdsWithin_of_forall fun w hw => (hΦ w hw).1⟩)
    have h2 := (Complex.continuous_im.tendsto _).comp (a3.sub h1)
    simpa [Function.comp_def] using h2
  have h3 : (J.diskLift w - I.diskLift (Φ w)).im = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun w' hw' => ?_)) hl
    exact N79_Arms.const_turns (N79_2.convex_strip J.modulus).isPreconnected hcf hn hw hw'
  rw [Complex.sub_im] at h3
  linarith

/-! ### The step -/

/-- **The integer is the same**, on a generated ray. -/
theorem onLift_gen {I J : AnnularCut} (hI : I.marked) (hJ : J.marked) {e : PlaneRay} (he : e.generated)
    (h1 : I.stub = e.prefixTo I.time) (h2 : J.stub = e.prefixTo J.time) {A : Curve} (hA : A.Simple) (hAs : A.start = I.start false)
    (hAt : A.trace ⊆ I.strip ∪ I.base) {s : ℝ} (hg : I.growthCut A s J) {k : ℤ} (hk : OnLift I e k) : OnLift J e k := by
  obtain ⟨ho, -, -, ht, -, T, hT, hst, Φ, hc, hΦ, hr, hd, -, -⟩ := hg
  obtain ⟨σ, hC, hσ⟩ := piece_of hI he h1 h2 ht hA hAs hAt hT hst
  have tip : ∀ {K : AnnularCut}, K.marked → K.stub = e.prefixTo K.time → K.readsTip e := fun {K} hK hs => by
    obtain ⟨f, hf, hs', htip⟩ := hK.2.2.2.2.2.2.2.1
    obtain ⟨-, i2, i3⟩ := same_end hf he (hs'.symm.trans hs)
    unfold AnnularCut.readsTip at htip ⊢; rw [← i2, ← i3]; exact htip
  set t : ℝ≥0 := (J.time - I.time).toNNReal with htdef
  have htc : (t : ℝ) = J.time - I.time := Real.coe_toNNReal _ (sub_pos.2 ht).le
  have htJ : J.time = I.time + t := by rw [htc]; ring
  set W := (e.inward I.time).W with hWdef
  have hWt : W t = e.w I.time - (e.U J.time - e.U I.time) := by rw [htJ]; rfl
  have hcis : cis (W t) = cis (e.w J.time) := by rw [hWdef, N28_1Fin.cis_inward, cis_w, htJ]
  obtain ⟨Θ, θ, S, hθ⟩ := strip_chart_at hI he h1 (tip hI h1) (c := e.w I.time) rfl
  obtain ⟨Θ', θ', S', hθ'⟩ := strip_chart_at hJ he h2 (tip hJ h2) hcis
  have hglue := glue hI he h1 S hJ S' htJ hθ hC (hσ.trans htc.symm) hθ' hc hΦ hd
  obtain ⟨n, hn⟩ := height_spec hI he h1 S
  obtain ⟨n', hn'⟩ := height_spec hJ he h2 S'
  have hA' := N28_1Fin.inward_allGen he I.time
  -- the integers agree
  have hnn : (n' : ℝ) * (2 * π) = n * (2 * π) := by
    have hm := hJ.2.2.2.1
    set w : ℂ := ((J.modulus / 2 : ℝ) : ℂ) with hwdef
    have hw : w ∈ J.openStrip := by
      show ((J.modulus / 2 : ℝ) : ℂ).re ∈ Ioo 0 J.modulus
      rw [Complex.ofReal_re]; constructor <;> linarith
    obtain ⟨hw', hlp⟩ := hΦ w hw
    rw [← hn' w hw, ← hn _ hw']
    obtain ⟨hdl, hdi⟩ := outer_same hI hJ ho hc hΦ hr hw
    set z := value (J.logPoint w) with hz
    have hzI : value (I.logPoint (Φ w)) = z := by rw [hlp]
    set ζ := Complex.exp (Complex.I * Θ' w) with hζdef
    have hζ : ζ = e.jCoord J.time z := (S'.exp w hw).trans (jCoord_read hJ hw).symm
    have hζm := N21_3.jCoord_mem (rec_disk he J.time) (read_ext hJ he h2 hw)
    have hζc := N21_3.chart_jCoord (rec_disk he J.time) (read_ext hJ he h2 hw)
    rw [← hz, ← hζ] at hζm hζc
    have hO : (0 : ℝ) ≤ (Θ' w).im := S'.im w (Ioo_subset_Ico_self hw)
    have hGζ : radialInv W t ζ = e.jCoord I.time z := by
      rw [← hzI, jCoord_read hI hw', ← S.exp _ hw', ← hglue w hw]
      exact ((N23_1.radialCoverInv_spec hA'.cont (hA'.gen0 t)).2.2.2.2.2.1 _ hO).symm
    have hξm := N21_3.jCoord_mem (rec_disk he I.time) (read_ext hI he h1 hw')
    have hξc := N21_3.chart_jCoord (rec_disk he I.time) (read_ext hI he h1 hw')
    rw [hzI, ← hGζ] at hξm hξc
    have hstep := (N29_1.extLogs_step he I.time t ζ hζm.1).1
    rw [← htJ] at hstep
    unfold N21_3.extQ at hstep
    rw [N21_3.extDisc_of_ne _ hζm.2, hζc, N21_3.extDisc_of_ne _ hξm.2, hξc] at hstep
    have hQ := congrArg Complex.im hstep
    rw [Complex.sub_im, Complex.sub_im, ratio_im hA'.cont (hA'.gen0 t) hζm.1] at hQ
    have hR := congrArg Complex.re (hglue w hw)
    unfold N23_1.radialCoverInv at hR
    rw [Complex.sub_re, ← hζdef, Complex.I_mul_re] at hR
    have e1 : cutHeight J e w = (J.diskLift w).im + (rLog J.outer (J.diskLog w)).im - (qLog e J.time z).im := by
      unfold cutHeight cutLog; rw [Complex.sub_im, Complex.add_im]
    have e2 : cutHeight I e (Φ w) = (I.diskLift (Φ w)).im + (rLog I.outer (I.diskLog (Φ w))).im - (qLog e I.time z).im := by
      unfold cutHeight cutLog; rw [Complex.sub_im, Complex.add_im, hzI]
    have e3 : ((t : ℝ) : ℂ).im = 0 := Complex.ofReal_im _
    rw [e1, e2, hdi, hdl, ho]
    unfold qLog
    linarith
  have := strip_near hI.2.2.2.1 I.driver
  have l1 := tendsto_nhds_unique (height_lim hI S hn I.driver) hk
  have l2 := height_lim hJ S' hn' J.driver
  unfold OnLift
  convert l2 using 2
  rw [hθ', hWt, hnn]
  rw [hθ] at l1
  linarith

/-- **LIFT ALONG A GROWTH STEP.** The integers of the lifts of `I` and of the grown cut `J` on one ray are the same. -/
theorem onLift_growth {I J : AnnularCut} (hI : I.marked) {e : PlaneRay} (he : e.geometricTo J.time)
    (h2 : J.stub = e.prefixTo J.time) {A : Curve} (hA : A.Simple) (hAs : A.start = I.start false)
    (hAt : A.trace ⊆ I.strip ∪ I.base) {s : ℝ} (hg : I.growthCut A s J) {k : ℤ} : OnLift I e k ↔ OnLift J e k := by
  have hJ := hg.2.1
  obtain ⟨g, hgg, hgs⟩ := N80_5FinStb.marked_ray hJ
  obtain ⟨h3, n, h4⟩ := geo_match hgg he (hgs.symm.trans h2)
  have ht : I.time ≤ J.time := hg.2.2.2.1.le
  have hIs := (N80_5FinStb.stub_on hI hgg (hgs ▸ hg.2.2.2.2.1.1)).2
  have up : ∀ k, OnLift I e k → OnLift J e k := fun k hk => by
    have h5 : OnLift I g (k + n) := onLift_congr (fun t h => h3 t (h.trans ht)) (h4 _ ht) hk
    have h6 := onLift_gen hI hJ hgg hIs hgs hA hAs hAt hg h5
    have h7 := onLift_congr (e := e) (e' := g) (n := -n) (fun t h => (h3 t h).symm) (by rw [h4 _ le_rfl]; push_cast; ring) h6
    rwa [add_neg_cancel_right] at h7
  refine ⟨up k, fun hk => ?_⟩
  -- the integer of `I` exists
  have tip : I.readsTip g := by
    obtain ⟨f, hf, hs', htip⟩ := hI.2.2.2.2.2.2.2.1
    obtain ⟨-, i2, i3⟩ := same_end hf hgg (hs'.symm.trans hIs)
    unfold AnnularCut.readsTip at htip ⊢; rw [← i2, ← i3]; exact htip
  obtain ⟨Θ, θ, S, hθ⟩ := strip_chart_at hI hgg hIs tip (cis_w g I.time).symm
  obtain ⟨m, hm⟩ := height_spec hI hgg hIs S
  have h5 : OnLift I g (-m) := by
    unfold OnLift
    convert height_lim hI S hm I.driver using 2
    rw [hθ]; unfold fullTurn; push_cast; ring
  have h6 := onLift_congr (e := e) (e' := g) (n := -n) (fun t h => (h3 t (h.trans ht)).symm) (by rw [h4 _ ht]; push_cast; ring) h5
  rwa [onLift_unique hJ.2.2.2.1 hk (up _ h6)]

end IGBlueprint.Lib.N80_5FinGlt
