import IGBlueprint.Lib.PrintedP8dArcLate
import IGBlueprint.Lib.N27_5GroundedBank
import IGBlueprint.Lib.N30_4FinBanBk
import IGBlueprint.Lib.N26_1FinRecover
import IGBlueprint.Lib.N26_2Hvalue
import IGBlueprint.Lib.PrintedP5LineDefs

/-!
The gluing: a field which is grounded on the ray at a time has the flow line values on every simple
arc of the ray up to that time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal Real Classical N25Bank
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

namespace IGBlueprint.PrintedIV.P8d
open IGBlueprint IGBlueprint.Lib N27_1 N27_1.Q025 N27_1.Q025.Items N21_3 N29_1 N25_6 N27_5
  N29_7 IGBlueprint.PrintedP5

/-- A continuous logarithm of a holomorphic function is holomorphic. -/
theorem diff_of_exp {f G : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S) (hf : DifferentiableOn ℂ f S)
    (hG : ContinuousOn G S) (he : ∀ z ∈ S, exp (G z) = f z) : DifferentiableOn ℂ G S := by
  intro z0 hz0
  have hGc : ContinuousAt G z0 := hG.continuousAt (hS.mem_nhds hz0)
  have hf0 : f z0 ≠ 0 := by rw [← he z0 hz0]; exact exp_ne_zero _
  have hfd : DifferentiableAt ℂ f z0 := (hf z0 hz0).differentiableAt (hS.mem_nhds hz0)
  have h1 : f z0 / f z0 ∈ slitPlane := by rw [div_self hf0]; exact one_mem_slitPlane
  have hl : DifferentiableAt ℂ (fun z => G z0 + log (f z / f z0)) z0 :=
    ((hfd.div_const _).clog h1).const_add _
  refine (hl.congr_of_eventuallyEq ?_).differentiableWithinAt
  have hsub : Tendsto (fun z => G z - G z0) (𝓝 z0) (𝓝 0) := by
    have h0 := (hGc.sub (continuousAt_const (y := G z0))).tendsto
    simpa [Pi.sub_def] using h0
  have him : ∀ᶠ z in 𝓝 z0, ‖G z - G z0‖ < 1 := by
    simpa using hsub.eventually (Metric.ball_mem_nhds _ one_pos)
  filter_upwards [him, hS.mem_nhds hz0] with z hz hzS
  have h2 : f z / f z0 = exp (G z - G z0) := by rw [exp_sub, he z hzS, he z0 hz0]
  have h3 := abs_lt.1 ((abs_im_le_norm (G z - G z0)).trans_lt hz)
  have h4 := Real.pi_gt_three
  rw [h2, log_exp (by linarith [h3.1]) (by linarith [h3.2])]
  ring

theorem ofFun_congr {f g : ℝ → Sph} (h : EqOn f g (Icc 0 1)) : Curve.ofFun f = Curve.ofFun g := by
  unfold Curve.ofFun
  congr 1
  congr 1
  funext p
  exact propext (forall_congr' fun u => by rw [h u.2])

/-- **The flow line values of a grounded field** on every simple arc of the ray. -/
theorem offLine_of (hS : CommonArc) (hC : ArcCanon) {p : Seed} (hp : p.good) (hk4 : p.q < 4)
    {e : PlaneRay} (h : N27_5.GoodRay e) (hcan : e.canonical) {t : ℝ} {U A : Window}
    (hUne : (points U).Nonempty) (hU : ZBAdmissible U) (hAU : A ≤ U)
    (hA : points A = points U \ e.trace t) {m : ℂ → ℝ} (hm : Harmonic (points U) m)
    (hK : IsCompact (e.trace t)) (hKU : e.trace t ⊆ points U) {M0 : Fld U}
    (j : ℤ) (hgr : (e.addIndex j).grounded p m t M0) (a : OffRay) (J : Set ℝ) (hJ : J ⊆ Iic t)
    (hpos : ∀ u ≤ t, a.pos u = e.η u) (hu : ∀ u ≤ t, a.u u = e.tipLog u) (c : ℝ) (M : Fld U)
    (hM : ∀ z ∈ points A, hvalue M z = hvalue M0 z - c) :
    offLine p a J (c - j * p.r) 0 (e.trace t) M := by
  intro s r hsr hsub hinj
  have hrt : r ≤ t := hJ (hsub ⟨hsr.le, le_rfl⟩)
  have hinj' : InjOn e.η (Icc s r) := by
    intro x hx y hy hxy
    refine hinj hx hy ?_
    rw [hpos x (hx.2.trans hrt), hpos y (hy.2.trans hrt), hxy]
  set b : OffRay := ⟨e.tipLog⟩ with hb
  have hbpos : b.pos = e.η := by
    funext u; exact h.exp_tip u
  obtain ⟨E, T, hcanE, hbanks, hpre⟩ := hC b s r hsr
    (by rw [hbpos]; exact (continuous_eta h).continuousOn) (by rw [hbpos]; exact hinj')
  have hpiece : b.piece s r = Curve.ofFun fun u => pt (e.η (s + (r - s) * u)) := by
    unfold OffRay.piece Passage.piece
    refine ofFun_congr fun u _ => ?_
    change pt (b.pos _) = _
    rw [hbpos]
  have hbs : b.pos s = e.η s := by rw [hbpos]
  have hE : ArcCopy e s r E T := ⟨hsr, hinj', hcanE, by rw [hpre, hpiece, hbs]⟩
  have has : a.pos s = e.η s := hpos s (hsr.le.trans hrt)
  have hapiece : a.piece s r = b.piece s r := by
    rw [hpiece]
    unfold OffRay.piece Passage.piece
    refine ofFun_congr fun u hu' => ?_
    change pt (a.pos _) = _
    have h1 : s + (r - s) * u ≤ t := by
      have := mul_le_mul_of_nonneg_left hu'.2 (sub_nonneg.2 hsr.le)
      linarith
    rw [hpos _ h1]
  obtain ⟨n, hn⟩ := chart_late hS hp hk4 h hcan hE
  refine ⟨E, T, n, hcanE, hbanks p.q hp.1, by rw [hapiece, has, ← hbs]; exact hpre, ?_⟩
  intro f G R hR hfc hfi hfd hfm hGc hG hbd ρ0 hρ0
  obtain ⟨hbank, hgr'⟩ := hgr
  have hee : (e.addIndex j).addIndex (-j) = e := by
    unfold PlaneRay.addIndex
    rcases e with ⟨eU, eX, eη⟩
    congr 1
    funext v
    push_cast
    ring
  have hbt : e.hasBanks p t := by
    have h1 := (N26_1.addIndex_hasBanks_and_mean hp (-j) (e := e.addIndex j) (s := t) hK.isClosed
      hbank).1
    rwa [hee] at h1
  have hmean : ∀ z ∈ e.outside t, (e.addIndex j).mean p t z = e.mean p t z + j * p.r :=
    (N26_1.addIndex_hasBanks_and_mean hp j hK.isClosed hbt).2
  have hfm' : ∀ z ∈ halfDisk R, f z ∈ points U ∧ f z ∉ e.trace t := fun z hz => hfm hz
  have hfA : ∀ z ∈ halfDisk R, f z ∈ points A := fun z hz => by rw [hA]; exact hfm' z hz
  have htrace : ∀ u ≤ t, e.η u ∈ e.trace t := fun u hu' => mem_insert_of_mem _ ⟨u, hu', rfl⟩
  have hopen : IsOpen (halfDisk R) := QuantumZipper.isOpen_H.inter isOpen_ball
  have hGd : DifferentiableOn ℂ G (halfDisk R) :=
    diff_of_exp hopen hfd (hGc.mono subset_closure) fun z hz => hG z (subset_closure hz)
  have hreal : ∀ y ∈ Icc (-R) R, (y : ℂ) ∈ closure (halfDisk R) := by
    have h1 : ∀ y ∈ Ioo (-R) R, (y : ℂ) ∈ closure (halfDisk R) := by
      intro y hy
      have hyR : |y| < R := abs_lt.2 hy
      have htend : Tendsto (fun ε : ℝ => (y : ℂ) + (ε : ℂ) * I) (𝓝[>] 0) (𝓝 (y : ℂ)) := by
        have h2 : Continuous (fun ε : ℝ => (y : ℂ) + (ε : ℂ) * I) :=
          continuous_const.add (continuous_ofReal.mul continuous_const)
        simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hyR)] with ε hε
      refine ⟨?_, ?_⟩
      · show 0 < ((y : ℂ) + (ε : ℂ) * I).im
        simpa using hε.1
      · rw [mem_ball_zero_iff]
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε.1]
        linarith [hε.2]
    intro y hy
    have h2 : (y : ℂ) ∈ closure ((fun v : ℝ => (v : ℂ)) '' Ioo (-R) R) := by
      refine image_closure_subset_closure_image continuous_ofReal ⟨y, ?_, rfl⟩
      rw [closure_Ioo (by linarith : -R ≠ R)]; exact hy
    refine closure_minimal ?_ isClosed_closure h2
    rintro _ ⟨v, hv, rfl⟩
    exact h1 v hv
  have hrealO : ∀ y ∈ Ioo (-R) R, (y : ℂ) ∈ closure (halfDisk R) := fun y hy =>
    hreal y ⟨hy.1.le, hy.2.le⟩
  -- the time of a boundary point
  choose! σ hσ using hbd
  have hση : ∀ y ∈ Ioo (-R) R, e.η (σ y) = f y := by
    intro y hy
    obtain ⟨hmem, hGy⟩ := hσ y hy
    have h1 := hG y (hrealO y hy)
    rw [hGy, hu _ (hmem.2.le.trans hrt), h.exp_tip] at h1
    exact h1
  have hfR : ContinuousOn (fun y : ℝ => f y) (Ioo (-R) R) :=
    hfc.comp continuous_ofReal.continuousOn fun y hy => hrealO y hy
  have hσc : ContinuousOn σ (Ioo (-R) R) := by
    refine continuousOn_of_comp_arc (continuous_eta h).continuousOn hinj'
      (fun y hy => Ioo_subset_Icc_self (hσ y hy).1) ?_
    exact hfR.congr fun y hy => hση y hy
  have hσi : InjOn σ (Ioo (-R) R) := by
    intro x hx y hy hxy
    have h1 : f x = f y := by rw [← hση x hx, ← hση y hy, hxy]
    exact ofReal_injective (hfi (hrealO x hx) (hrealO y hy) h1)
  have hσm : StrictMonoOn σ (Ioo (-R) R) ∨ StrictAntiOn σ (Ioo (-R) R) := by
    exact hσc.strictMonoOn_of_injOn_Ioo (by linarith) hσi
  -- a plateau about the trace
  obtain ⟨ψ, hψ⟩ := N26_1Fin.exists_plateau hK hKU
  have hgrφ := hgr' ψ hψ
  obtain ⟨V, hVo, hKV, hψV⟩ := hψ.2.2.2
  set g : ℂ → ℝ := fun z => hvalue M (f z) - (E.mean (Seed.flow p.q 0 0) T (f z - a.pos s)
    + p.A * (G z).im + p.b * (G z).re + (0 + n * period p.q - (c - j * p.r))) with hg
  obtain ⟨g0, hg0, hrep0⟩ := Lib.N22_1.grounded_represents_harmonic (e := e.addIndex j) p t hU hAU hA hm hK hKU
    ⟨hbank, hgr'⟩
  have hv0 : ∀ z ∈ points A, hvalue M0 z = g0 z := fun z hz =>
    N26_2.hvalue_eq A.isOpen hAU hg0 hrep0 hz
  have htrE := hE.trace_exterior h
  have htrEq : E.trace T = (fun z => z + e.η s) ⁻¹' (e.η '' Icc s r) := by
    ext z; exact htrE.1 z
  have hEo : IsOpen (E.outside T) := by
    refine IsClosed.isOpen_compl (self := ?_)
    rw [htrEq]
    exact (isCompact_Icc.image (continuous_eta h)).isClosed.preimage (continuous_id.add continuous_const)
  have hfη : ∀ z ∈ halfDisk R, f z - e.η s ∈ E.outside T := by
    intro z hz hc
    obtain ⟨v, hv, he⟩ := (htrE.1 _).1 hc
    rw [sub_add_cancel] at he
    exact (hfm' z hz).2 (he ▸ htrace v (hv.2.trans hrt))
  have hharm : Harmonic (halfDisk R) g := by
    have h1 : Harmonic (halfDisk R) (g0 ∘ f) :=
      harmonicOnNhd_comp_holo A.isOpen hopen hg0 hfd fun z hz => hfA z hz
    have h2 : Harmonic (halfDisk R) ((E.mean (Seed.flow p.q 0 0) T) ∘ (fun z => f z - e.η s)) := by
      have h3 := (hbanks p.q hp.1).1
      exact harmonicOnNhd_comp_holo hEo hopen h3 (hfd.sub_const _) hfη
    intro z hz
    have hGa : AnalyticAt ℂ G z := (hGd.analyticOnNhd hopen) z hz
    have h5 := (((h1 z hz).sub (InnerProductSpace.harmonicAt_const c)).sub
      (((h2 z hz).add ((hGa.harmonicAt_im).const_smul (c := p.A))).add
        ((hGa.harmonicAt_re).const_smul (c := p.b)))).sub
      (InnerProductSpace.harmonicAt_const (0 + n * period p.q - (c - j * p.r)))
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h5
    filter_upwards [hopen.mem_nhds hz] with w hw
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, hg,
      hM _ (hfA w hw), hv0 _ (hfA w hw), has]
    ring
  have h0 : ∀ y ∈ Ioo (-R) R, Tendsto g (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0) := by
    intro y hy
    obtain ⟨hσy, -⟩ := hσ y hy
    obtain ⟨s0, hs0, hs0'⟩ := exists_between hσy.1
    obtain ⟨s1, hs1, hs1'⟩ := exists_between hσy.2
    have hfy : f y ∈ V := by
      rw [← hση y hy]; exact hKV (htrace _ (hσy.2.le.trans hrt))
    have h1 : ∀ᶠ v in 𝓝 y, v ∈ Ioo (-R) R ∧ σ v ∈ Ioo s0 s1 :=
      (isOpen_Ioo.eventually_mem hy).and
        ((hσc.continuousAt (isOpen_Ioo.mem_nhds hy)).eventually (Ioo_mem_nhds hs0' hs1))
    have h2 : ∀ᶠ z in 𝓝[closure (halfDisk R)] (y : ℂ), f z ∈ V :=
      (hfc (y : ℂ) (hrealO y hy)).eventually (hVo.mem_nhds hfy)
    obtain ⟨d1, hd1, k1⟩ := Metric.eventually_nhds_iff.1 h1
    obtain ⟨d2, hd2, k2⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h2)
    have hyR : |y| < R := abs_lt.2 hy
    set ρ : ℝ := min (min (d1 / 2) (d2 / 2)) ((R - |y|) / 2) with hρ
    have hρ0' : 0 < ρ := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    have e1 : ρ ≤ d1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have e2 : ρ ≤ d2 / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have e3 : ρ ≤ (R - |y|) / 2 := min_le_right _ _
    set B : ℂ → ℂ := fun w => (y : ℂ) + (ρ : ℂ) * w with hB
    have hBc : Continuous B := continuous_const.add (continuous_const.mul continuous_id)
    have hBd : DifferentiableOn ℂ B (halfDisk 1) := fun w _ =>
      ((differentiableAt_id.const_mul _).const_add _).differentiableWithinAt
    have hBn : ∀ w ∈ halfDisk 1, dist (B w) y < ρ := by
      intro w hw
      have hw1 : ‖w‖ < 1 := by simpa using hw.2
      rw [dist_eq_norm, hB]
      simp only [add_sub_cancel_left]
      rw [norm_mul, Complex.norm_of_nonneg hρ0'.le]
      exact mul_lt_of_lt_one_right hρ0' hw1
    have hBm : MapsTo B (halfDisk 1) (halfDisk R) := by
      intro w hw
      refine ⟨?_, ?_⟩
      · have h3 : 0 < w.im := hw.1
        show 0 < (B w).im
        simpa [hB] using mul_pos hρ0' h3
      · rw [mem_ball_zero_iff]
        have h3 := hBn w hw
        rw [dist_eq_norm] at h3
        have h4 := norm_le_norm_add_norm_sub' (B w) (y : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs] at h4
        linarith
    have hBr : ∀ x ∈ Ioo (-1 : ℝ) 1, y + ρ * x ∈ Ioo (-R) R ∧ dist (y + ρ * x) y < d1 := by
      intro x hx
      have h3 : |ρ * x| < ρ := by
        rw [abs_mul, abs_of_pos hρ0']; exact mul_lt_of_lt_one_right hρ0' (abs_lt.2 hx)
      have h4 := abs_lt.1 h3
      have h5 := le_abs_self y
      have h6 := neg_abs_le y
      refine ⟨⟨by linarith [h4.1], by linarith [h4.2]⟩, ?_⟩
      rw [Real.dist_eq, add_sub_cancel_left]; linarith
    have hBx : ∀ x : ℝ, B x = ((y + ρ * x : ℝ) : ℂ) := by
      intro x; simp only [hB]; push_cast; ring
    have hBw : ∀ x ∈ Ioo (-1 : ℝ) 1,
        Tendsto B (𝓝[halfDisk 1] (x : ℂ)) (𝓝[closure (halfDisk R)] ((y + ρ * x : ℝ) : ℂ)) := by
      intro x _
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [← hBx]; exact hBc.continuousAt.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun w hw => subset_closure (hBm hw)
    set τ : ℝ → ℝ := fun x => σ (y + ρ * x) with hτ
    have haff : ContinuousOn (fun x => y + ρ * x) (Ioo (-1 : ℝ) 1) :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    have hτc : ContinuousOn τ (Ioo (-1) 1) := hσc.comp haff fun x hx => (hBr x hx).1
    have hlt : ∀ a b : ℝ, a < b → y + ρ * a < y + ρ * b := fun a b h => by
      linarith [mul_lt_mul_of_pos_left h hρ0']
    have hmono : ∃ dir : Bool,
        if dir then StrictMonoOn τ (Ioo (-1) 1) else StrictAntiOn τ (Ioo (-1) 1) := by
      rcases hσm with hm' | hm'
      · refine ⟨true, ?_⟩
        simp only [if_true]
        exact fun a ha b hb h => hm' (hBr a ha).1 (hBr b hb).1 (hlt a b h)
      · refine ⟨false, ?_⟩
        simp only [Bool.false_eq_true, if_false]
        exact fun a ha b hb h => hm' (hBr a ha).1 (hBr b hb).1 (hlt a b h)
    obtain ⟨dir, hdir⟩ := hmono
    have hoff : MapsTo (fun w => f (B w)) (halfDisk 1) (e.η '' Icc s r)ᶜ := by
      rintro w hw ⟨v, hv, he⟩
      refine (hfm' _ (hBm hw)).2 ?_
      have h7 := htrace v (hv.2.trans hrt)
      rwa [he] at h7
    have hflim : ∀ x ∈ Ioo (-1 : ℝ) 1,
        Tendsto (fun w => f (B w)) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (e.η (τ x))) := by
      intro x hx
      rw [hτ]; simp only; rw [hση _ (hBr x hx).1]
      exact (hfc _ (hrealO _ (hBr x hx).1)).tendsto.comp (hBw x hx)
    have SF : SideChart e s r (fun w => f (B w)) (fun w => G (B w)) τ dir := by
      refine ⟨hfd.comp hBd hBm, fun a ha b hb h => ?_, hoff, hτc, hdir,
        ⟨s0, s1, hs0, hs0'.trans hs1, hs1', fun x hx => (k1 (hBr x hx).2).2⟩, hflim,
        hGd.comp hBd hBm, fun w hw => hG _ (subset_closure (hBm hw)), fun x hx => ?_⟩
      · have h3 := hfi (subset_closure (hBm ha)) (subset_closure (hBm hb)) h
        simp only [hB, add_right_inj] at h3
        exact mul_left_cancel₀ (by exact_mod_cast hρ0'.ne') h3
      · have hv := (hBr x hx).1
        obtain ⟨hmem, hGv⟩ := hσ _ hv
        have h3 : e.tipLog (τ x) = G ((y + ρ * x : ℝ) : ℂ) := by
          rw [hτ]; simp only; rw [hGv, hu _ (hmem.2.le.trans hrt)]
        rw [h3]
        exact (hGc _ (hrealO _ hv)).tendsto.comp (hBw x hx)
    have h00 : (0:ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have L1 := hn _ _ _ _ SF t hrt hbt
      (fun w hw => (hfm' _ (hBm hw)).2) 0 h00
    have hBA : BankChartHyp[points A, (1:ℝ), fun w => f (B w)] := by
      refine ⟨one_pos, SF.diff, SF.inj, fun w hw => hfA _ (hBm hw), fun x hx L hL hLc => ?_⟩
      have h3 : e.η (τ x) ∉ L := fun hc => by
        have h4 := hL hc
        rw [hA] at h4
        obtain ⟨hmem, -⟩ := hσ _ (hBr x hx).1
        exact h4.2 (htrace _ (hmem.2.le.trans hrt))
      exact (hflim x hx).eventually (hLc.isClosed.isOpen_compl.mem_nhds h3)
    have hOne : ∀ z ∈ (fun w => f (B w)) '' halfDisk 1, ψ z = 1 := by
      rintro _ ⟨w, hw, rfl⟩
      refine hψV (k2 ?_ (subset_closure (hBm hw)))
      exact (hBn w hw).trans_le (by linarith)
    obtain ⟨g1, hg1, hrep1, hodd⟩ := N27_5GroundedBank.grounded_bank_oddAcross (e := e.addIndex j) p t hUne hU hAU
      hA hm hK hKU hψ ⟨hbank, hgr'⟩ hBA hOne
    have hv1 : ∀ z ∈ points A, hvalue M0 z = g1 z := fun z hz =>
      N26_2.hvalue_eq A.isOpen hAU hg1 hrep1 hz
    have L2 := N27_5GroundedBank.oddAcross_base_limit hodd (x := 0) h00
    have hH : 𝓝[IGBlueprint.H] (((0:ℝ)) : ℂ) = 𝓝[halfDisk 1] (((0:ℝ)) : ℂ) := by
      refine nhdsWithin_eq_nhdsWithin' (s := ball (0:ℂ) 1)
        (by simpa using Metric.ball_mem_nhds (0:ℂ) one_pos) ?_
      rw [show halfDisk 1 = IGBlueprint.H ∩ ball (0:ℂ) 1 from rfl, inter_assoc, inter_self]
    rw [hH] at L2
    have L3 := L2.add L1
    rw [add_zero] at L3
    have hC' : Tendsto (fun z : ℂ => (z - y) / ρ) (𝓝[IGBlueprint.H] (y : ℂ))
        (𝓝[halfDisk 1] (((0:ℝ)) : ℂ)) := by
      have hCc : Continuous (fun z : ℂ => (z - y) / ρ) :=
        (continuous_id.sub continuous_const).div_const _
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h3 := (hCc.tendsto (y : ℂ)).mono_left (nhdsWithin_le_nhds (s := IGBlueprint.H))
        simpa using h3
      · have hev : ∀ᶠ z in 𝓝[IGBlueprint.H] (y : ℂ), dist z (y : ℂ) < ρ :=
          mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hρ0')
        filter_upwards [hev, self_mem_nhdsWithin] with z hz hzH
        refine ⟨?_, ?_⟩
        · show 0 < ((z - y) / ρ).im
          rw [Complex.div_ofReal_im]
          have h3 : 0 < z.im := hzH
          simp only [sub_im, ofReal_im, sub_zero]
          exact div_pos h3 hρ0'
        · rw [mem_ball_zero_iff, norm_div, Complex.norm_of_nonneg hρ0'.le, div_lt_one hρ0',
            ← dist_eq_norm]
          exact hz
    refine (L3.comp hC').congr' ?_
    have hev : ∀ᶠ z in 𝓝[IGBlueprint.H] (y : ℂ), dist z (y : ℂ) < ρ :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hρ0')
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hzH
    have h3 : B ((z - y) / ρ) = z := by
      have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0'.ne'
      simp only [hB]; field_simp; ring
    have hzR : z ∈ halfDisk R := by
      refine ⟨hzH, ?_⟩
      rw [mem_ball_zero_iff]
      rw [dist_eq_norm] at hz
      have h4 := norm_le_norm_add_norm_sub' z (y : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h4
      linarith
    have h4 := hfA z hzR
    have h5 : hvalue M0 (f z) = g1 (f z) := hv1 _ h4
    have h6 := hmean (f z) (hfm' z hzR).2
    simp only [Function.comp_apply, Pi.sub_apply, h3, hg, hM _ h4, h5, has, h6]
    ring
  exact N30_4Fin.odd_of_tendsto hharm h0 hρ0

end IGBlueprint.PrintedIV.P8d
