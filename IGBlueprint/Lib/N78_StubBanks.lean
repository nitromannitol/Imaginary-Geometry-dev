import IGBlueprint.Lib.N78_CutMap
import IGBlueprint.Lib.N78_MemberTip
import IGBlueprint.Lib.N43_2FinEx
import IGBlueprint.Lib.N79_GrownArms
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N14_2Traversal
import IGBlueprint.Lib.N1_1Lift

/-! Node 78.1, the marked cut of a stub (lem:annobserver). If the two banks of the stub are read at
    time
`s` (`banksAt`) and the tip is new, then the ring map of the disc minus the stub gives an annular
    cut
which is `marked`, `separated` and has `stubMark`: the driver is read at the tip,
    the force at the point
where the two banks meet, and along the inner circle each bank is read monotonically. -/

noncomputable section

namespace IGBlueprint.Lib.N78_StubBanks
open IGBlueprint IGBlueprint.Lib Set Metric Complex Filter Topology
open IGBlueprint.Lib.N4_3Rep IGBlueprint.Lib.N78_CutMap
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

/-- A curve drawn by `G` which is also drawn by `F` along a nondecreasing change of time is read on
the representative of `F` along a continuous nondecreasing function. -/
theorem reread {F G : ℝ → Sph} {ψ : ℝ → ℝ} (hF : ContinuousOn F unitInterval)
    (hG : ContinuousOn G unitInterval) (hψ : ContinuousOn ψ unitInterval)
    (hmaps : MapsTo ψ unitInterval unitInterval) (hmono : MonotoneOn ψ unitInterval) (h1 : ψ 1 = 1)
    (h : Curve.ofFun G = Curve.ofFun (F ∘ ψ)) (hF01 : F 0 ≠ F 1) (hne : F (ψ 0) ≠ F 1) :
    ∃ m : ℝ → ℝ, ContinuousOn m (Icc 0 1) ∧ MonotoneOn m (Icc 0 1) ∧ m 1 = 1 ∧
      m 0 = (Phi (N5_2.rawOf F) (projIcc 0 1 zero_le_one (ψ 0)) : ℝ) ∧ (ψ 0 = 0 → m 0 = 0) ∧
      ∀ x ∈ Icc (0:ℝ) 1, m x ∈ Icc (0:ℝ) 1 ∧ G x = (Curve.ofFun F).run (m x) := by
  have hH : ContinuousOn (F ∘ ψ) unitInterval := hF.comp hψ hmaps
  set pF := N5_2.rawOf F with hpF
  set pG := N5_2.rawOf G with hpG
  set pH := N5_2.rawOf (F ∘ ψ) with hpH
  have eF : ∀ u : unitInterval, pF u = F u := N1_2.ofFun_spec hF
  have eG : ∀ u : unitInterval, pG u = G u := N1_2.ofFun_spec hG
  have eH : ∀ u : unitInterval, pH u = F (ψ u) := N1_2.ofFun_spec hH
  have hcurve : Curve.ofRaw pG = Curve.ofRaw pH := h
  have h0m : (0:ℝ) ∈ unitInterval := unitInterval.zero_mem
  have h1m : (1:ℝ) ∈ unitInterval := unitInterval.one_mem
  have hGH0 : pG 0 = pH 0 := by rw [← start_ofRaw pG, ← start_ofRaw pH, hcurve]
  have hGH1 : pG 1 = pH 1 := by rw [← finish_ofRaw pG, ← finish_ofRaw pH, hcurve]
  have LF : 0 < Curve.clock pF 1 := by
    refine N14_2.clock_of_distinct ?_
    rw [eF 0, eF 1]; exact hF01
  have LH : 0 < Curve.clock pH 1 := by
    refine N14_2.clock_of_distinct ?_
    rw [eH 0, eH 1, show ((1 : unitInterval) : ℝ) = 1 from rfl, h1]
    exact hne
  have LG : 0 < Curve.clock pG 1 := by
    refine N14_2.clock_of_distinct ?_
    rw [hGH0, hGH1, eH 0, eH 1, show ((1 : unitInterval) : ℝ) = 1 from rfl, h1]
    exact hne
  let ψI : unitInterval → unitInterval := fun y => ⟨ψ y, hmaps y.2⟩
  have hψI : Continuous ψI :=
    (hψ.comp_continuous continuous_subtype_val fun y => y.2).subtype_mk _
  have hfib : ∀ a b : unitInterval, Phi pH a = Phi pH b → Phi pF (ψI a) = Phi pF (ψI b) := by
    intro a b hab
    wlog hle : a ≤ b generalizing a b
    · exact (this b a hab.symm (le_of_not_ge hle)).symm
    have hψab : ψI a ≤ ψI b := hmono a.2 b.2 hle
    have hc : ∀ t : unitInterval, ψI a ≤ t → t ≤ ψI b → pF t = pF (ψI a) := by
      intro t ht1 ht2
      have hab' : (a:ℝ) ≤ b := hle
      obtain ⟨y, hy, e⟩ := intermediate_value_Icc hab'
        (hψ.mono (Icc_subset_Icc a.2.1 b.2.2)) (show (t:ℝ) ∈ Icc (ψ a) (ψ b) from ⟨ht1, ht2⟩)
      have hyI : y ∈ unitInterval := Icc_subset_Icc a.2.1 b.2.2 hy
      have := N1_1.const_of_Phi_eq LH hle hab (t := ⟨y, hyI⟩) ⟨hy.1, hy.2⟩
      rw [eH, eH] at this
      rw [eF, eF, ← e]
      exact this
    have := N1_1.clock_eq_of_const pF hψab hc
    refine Subtype.ext ?_
    rw [Phi_coe pF LF, Phi_coe pF LF, this]
  obtain ⟨q, hqc, hq⟩ := N1_1.exists_lift_Phi LH ((Phi_continuous pF).comp hψI) hfib
  simp only [Function.comp_apply] at hq
  have hqm : Monotone q := by
    intro s t hst
    obtain ⟨y, rfl⟩ := Phi_surj pH LH s
    obtain ⟨y', rfl⟩ := Phi_surj pH LH t
    rcases le_total y y' with hy | hy
    · rw [hq, hq]
      exact Phi_mono pF (hmono y.2 y'.2 hy)
    · rw [le_antisymm hst (Phi_mono pH hy)]
  let m : ℝ → ℝ := fun x => (q (Phi pG (projIcc 0 1 zero_le_one x)) : ℝ)
  have m0 : m 0 = (Phi pF (ψI 0) : ℝ) := by
    show (q (Phi pG (projIcc 0 1 zero_le_one 0)) : ℝ) = _
    rw [projIcc_left, show (⟨0, left_mem_Icc.2 zero_le_one⟩ : unitInterval) = 0 from rfl,
      Phi_zero pG LG]
    conv_lhs => rw [← Phi_zero pH LH]
    rw [hq]
  have hψ0 : projIcc 0 1 zero_le_one (ψ 0) = ψI 0 := projIcc_of_mem _ (hmaps h0m)
  refine ⟨m, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_subtype_val.comp (hqc.comp ((Phi_continuous pG).comp
      continuous_projIcc))).continuousOn
  · intro x _ y _ hxy
    exact hqm (Phi_mono pG (monotone_projIcc _ hxy))
  · show (q (Phi pG (projIcc 0 1 zero_le_one 1)) : ℝ) = 1
    rw [projIcc_right, show (⟨1, right_mem_Icc.2 zero_le_one⟩ : unitInterval) = 1 from rfl,
      Phi_one pG LG, ← Phi_one pH LH, hq,
      show ψI 1 = 1 from Subtype.ext h1, Phi_one pF LF]
    rfl
  · rw [m0, hψ0]
  · intro h00
    rw [m0, show ψI 0 = 0 from Subtype.ext h00, Phi_zero pF LF]
    rfl
  · intro x hx
    set u : unitInterval := ⟨x, hx⟩ with hu
    have mx : m x = (q (Phi pG u) : ℝ) := by
      show (q (Phi pG (projIcc 0 1 zero_le_one x)) : ℝ) = _
      rw [projIcc_of_mem _ hx]
    refine ⟨mx ▸ (q _).2, ?_⟩
    obtain ⟨y, hy⟩ := Phi_surj pH LH (Phi pG u)
    have e1 : (Curve.ofFun G).run (Phi pG u) = G x := N5_2.run_Phi hG LG u
    have e2 : (Curve.ofFun (F ∘ ψ)).run (Phi pH y) = F (ψ y) := N5_2.run_Phi hH LH y
    have e3 : (Curve.ofFun F).run (Phi pF (ψI y)) = F (ψ y) := N5_2.run_Phi hF LF (ψI y)
    rw [mx, ← hy, hq, e3, ← e2, hy, ← h, e1]

/-- The inner circle of the cut, read in the mapping-out chart of the stub: one turn backwards. -/
theorem inner_read {M : OuterObservation} (hM : M.good) {e : PlaneRay} (he : e.generated) {s L : ℝ}
    {f : ℂ → ℂ} (hF : stubFill (e.prefixTo s) ⊆ M.region)
    (h : RingData (chartSet M (e.prefixTo s)) L f) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictAnti θ ∧ (∀ y, θ (y + 2 * Real.pi) = θ y - 2 * Real.pi) ∧
      ∀ y : ℝ, cutMap M L f (pt (Complex.exp ((y:ℂ) * I - (L:ℂ)))) = e.inv s (cpt (θ y)) := by
  set S := e.prefixTo s with hS
  set r := Real.exp (-L) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := h.lt_one
  have htr : S.trace = pt '' e.trace s := by
    obtain ⟨p, h1, h2⟩ := N23_1.prefix_trace_raw he s
    rw [hS, h1, N4_7Dim.trace_ofRaw, h2]
  have hU : unboundedComp (e.trace s) = connectedComponentIn S.traceᶜ pole := by
    unfold unboundedComp; rw [htr]
  set m : ℂ → Sph := fun z => cutMap M L f (pt z) with hm
  have hE := cutMap_extended hM hF h
  have hcl : ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ 1 → pt z ∈ closure (pt '' Ann r 1) := fun z h1 h2 => by
    rw [closure_ring hr0 hr1]
    exact mem_image_of_mem _ ⟨h1, h2⟩
  have hmc : ContinuousOn m {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
    hE.2.comp OnePoint.continuous_coe.continuousOn fun z hz => hcl z hz.1 hz.2
  have hfb : ∀ z ∈ Ann r 1, f z ∈ ball (0:ℂ) 1 := fun z hz => (h.bij.mapsTo hz).1
  have hmA : ∀ z ∈ Ann r 1, m z = M.diskChart (pt (f z)) := fun z hz => cutMap_pt hz
  have hmreg : ∀ z ∈ Ann r 1, m z ∈ M.region \ stubFill S := fun z hz =>
    hE.1.2.2.1.mapsTo (mem_image_of_mem pt hz)
  have hmi : InjOn m (Ann r 1) := fun x hx y hy e' => by
    rw [hmA x hx, hmA y hy] at e'
    exact h.bij.injOn hx hy (chart_inj hM (hfb x hx) (hfb y hy) e')
  have hmU : MapsTo m (Ann r 1) (unboundedComp (e.trace s)) := fun z hz => by
    rw [hU]
    exact not_not.1 (hmreg z hz).2
  have hmp : ∀ z ∈ Ann r 1, m z ≠ pole := fun z hz h' =>
    pole_notMem_region hM (h' ▸ (hmreg z hz).1)
  have hmd : DifferentiableOn ℂ (fun z => value (m z)) (Ann r 1) := by
    have hk : DifferentiableOn ℂ (fun u => value (M.diskChart (pt u))) (ball 0 1) := fun u hu =>
      ((chart_extended hM).1.2.2.2.2 u (mem_image_of_mem _ hu)
        (chart_ne hM hu)).differentiableWithinAt
    refine (hk.comp h.diff hfb).congr fun z hz => ?_
    show value (m z) = value (M.diskChart (pt (f z)))
    rw [hmA z hz]
  have hin : ∀ z : ℂ, ‖z‖ = r → m z ∉ unboundedComp (e.trace s) := by
    intro z hz h'
    have hzc : pt z ∈ closure (pt '' Ann r 1) := hcl z hz.ge (hz.le.trans hr1.le)
    have hmz : m z = M.diskChart (pt (f z)) := by
      show cutMap M L f (pt z) = _
      unfold cutMap
      rw [if_pos (show pt z ∈ closure (pt '' AnnularCut.ring L) from hzc), value_pt]
    have := (h.inner (mem_sphere_zero_iff_norm.2 hz)).2
    rw [hmz] at h'
    rw [hU] at h'
    exact this h'
  obtain ⟨G, θ, -, hθc, hθa, hθp, -, hGv, -, hGt⟩ :=
    N79_Arms.chart e he s r hr0 hr1 m hmc hmi hmU hmp hmd hin
  refine ⟨θ, hθc, hθa, hθp, fun y => ?_⟩
  set z := N79_Boundary.ringPt r y with hz
  have hzr : ‖z‖ = r := by
    rw [hz]; unfold N79_Boundary.ringPt
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hexp : Complex.exp ((y:ℂ) * I - (L:ℂ)) = z := by
    rw [hz]; unfold N79_Boundary.ringPt
    rw [sub_eq_add_neg, Complex.exp_add, mul_comm, hr, ofReal_exp, ofReal_neg]
  rw [hexp]
  have hsub : Ann r 1 ⊆ {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := fun w hw => ⟨hw.1.le, hw.2.le⟩
  have hzC : z ∈ {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := ⟨hzr.ge, hzr.le.trans hr1.le⟩
  have hne : NeBot (𝓝[Ann r 1] z) := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
    exact hcl z hzr.ge (hzr.le.trans hr1.le)
  have hv : Extended (e.inv s) disc (unboundedComp (e.trace s)) :=
    (N24_5Ray.atTip_of_generated he s).1.1
  have hdc : ∀ a : ℂ, ‖a‖ ≤ 1 → pt a ∈ closure disc := fun a ha => by
    refine image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ ?_)
    rw [show D = ball (0:ℂ) 1 by ext w; simp [D], closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.2 ha
  have hcis : ∀ u : ℝ, ‖cis u‖ = 1 := fun u => by
    unfold cis
    exact Complex.norm_exp_ofReal_mul_I u
  have t1 : Tendsto m (𝓝[Ann r 1] z) (𝓝 (m z)) := (hmc z hzC).mono hsub
  have t2 : Tendsto (fun w => e.inv s (pt (G w))) (𝓝[Ann r 1] z) (𝓝 (e.inv s (cpt (θ y)))) := by
    have hc := hv.2 (cpt (θ y)) (hdc _ (hcis _).le)
    refine Tendsto.comp hc (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (OnePoint.continuous_coe.tendsto _).comp (hGt y)
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact hdc _ (hGv w hw).1.le
  refine tendsto_nhds_unique (t1.congr' ?_) t2
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (hGv w hw).2.symm

/-- The reading of one bank of the stub along the mapping-out circle. -/
theorem side_read {e : PlaneRay} (he : e.generated) {s : ℝ} (side : Side) :
    ContinuousOn (fun x : ℝ => e.inv s (cpt (e.v s + x * (e.X s - side.select 0 fullTurn))))
      unitInterval := by
  have hv : Extended (e.inv s) disc (unboundedComp (e.trace s)) :=
    (N24_5Ray.atTip_of_generated he s).1.1
  refine hv.2.comp ?_ fun x _ => ?_
  · unfold cpt cis
    exact (OnePoint.continuous_coe.comp (by fun_prop)).continuousOn
  · refine image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ ?_)
    rw [show D = ball (0:ℂ) 1 by ext w; simp [D], closure_ball _ one_ne_zero]
    refine mem_closedBall_zero_iff.2 (le_of_eq ?_)
    unfold cis
    exact Complex.norm_exp_ofReal_mul_I _

/-- **The marked cut of a stub.** -/
theorem exists_cut {M : OuterObservation} (hM : M.good) {e : PlaneRay} (he : e.generated) {s L : ℝ}
    {f : ℂ → ℂ} (hb : e.banksAt s) (h0 : e.η s ≠ 0) (h1 : e.η s ∉ e.η '' Iio s)
    (hF : stubFill (e.prefixTo s) ⊆ M.region)
    (h : RingData (chartSet M (e.prefixTo s)) L f) :
    ∃ d φ : ℝ,
      let I : AnnularCut := ⟨M, e.prefixTo s, s, L, d, φ⟩
      I.marked ∧ I.separated ∧ I.stubMark ∧ I.driver ∈ Ico 0 fullTurn := by
  have hπ := Real.pi_pos
  obtain ⟨hX, hbank⟩ := hb
  set X := e.X s with hXdef
  have hX0 : 0 < X := hX.1
  have hX1 : X < 2 * Real.pi := hX.2
  set F : ℝ → Sph := fun t => pt (N24_5Ray.arcFun e s t) with hFdef
  have hFc : ContinuousOn F unitInterval := OnePoint.continuous_coe.continuousOn.comp
    (N24_5Ray.continuousOn_arcFun he s) (fun _ _ => mem_univ _)
  have hpre : e.prefixTo s = Curve.ofFun F := by
    unfold PlaneRay.prefixTo
    congr 1
    funext t
    simp only [hFdef, N24_5Ray.arcFun]
    split_ifs <;> rfl
  have hF0 : F 0 = pt 0 := by simp [hFdef, N24_5Ray.arcFun]
  have hF1 : F 1 = pt (e.η s) := by norm_num [hFdef, N24_5Ray.arcFun]
  have hF01 : F 0 ≠ F 1 := fun e' => h0 (OnePoint.coe_injective (hF0.symm.trans (e'.trans hF1)
      |>.symm))
  set G : Side → ℝ → Sph := fun side x => e.inv s (cpt (e.v s + x * (X - side.select 0 fullTurn)))
    with hG
  have hGc : ∀ side, ContinuousOn (G side) unitInterval := fun side => side_read he side
  have harc : ∀ side, e.outerArc s side = Curve.ofFun (G side) := fun side => rfl
  -- a full bank
  have full : ∀ side, e.outerArc s side = e.prefixTo s →
      ∃ m : ℝ → ℝ, ContinuousOn m (Icc 0 1) ∧ MonotoneOn m (Icc 0 1) ∧ m 1 = 1 ∧ m 0 = 0 ∧
        ∀ x ∈ Icc (0:ℝ) 1, m x ∈ Icc (0:ℝ) 1 ∧ G side x = (e.prefixTo s).run (m x) := by
    intro side hs
    obtain ⟨m, hc, hmo, hm1, -, hm0, hr⟩ := reread (F := F) (G := G side) (ψ := id) hFc (hGc side)
      continuousOn_id (mapsTo_id _) monotoneOn_id rfl
      (by rw [Function.comp_id, ← harc, hs, hpre]) hF01 hF01
    exact ⟨m, hc, hmo, hm1, hm0 rfl, fun x hx => ⟨(hr x hx).1, hpre ▸ (hr x hx).2⟩⟩
  -- a bank from the time `r`
  have part : ∀ side r, r < s → e.outerArc s side = e.portion r s →
      ∃ m : ℝ → ℝ, ContinuousOn m (Icc 0 1) ∧ MonotoneOn m (Icc 0 1) ∧ m 1 = 1 ∧
        m 0 = (Phi (N5_2.rawOf F) (projIcc 0 1 zero_le_one (Real.exp (r - s))) : ℝ) ∧
        ∀ x ∈ Icc (0:ℝ) 1, m x ∈ Icc (0:ℝ) 1 ∧ G side x = (e.prefixTo s).run (m x) := by
    intro side r hr hs
    set ψ : ℝ → ℝ := fun x => Real.exp ((r - s) * (1 - x)) with hψ
    have hψ0 : ψ 0 = Real.exp (r - s) := by simp [hψ]
    have hψ1 : ψ 1 = 1 := by simp [hψ]
    have hFψ : ∀ x, F (ψ x) = pt (e.η (r + (s - r) * x)) := fun x => by
      have hpos : ¬ ψ x ≤ 0 := not_le.2 (Real.exp_pos _)
      simp only [hFdef, N24_5Ray.arcFun, if_neg hpos]
      rw [hψ]
      simp only [Real.log_exp]
      congr 2; ring
    have hcur : Curve.ofFun (G side) = Curve.ofFun (F ∘ ψ) := by
      rw [← harc, hs]
      unfold PlaneRay.portion
      congr 1
      funext x
      exact (hFψ x).symm
    have hne : F (ψ 0) ≠ F 1 := by
      rw [hFψ, hF1, mul_zero, add_zero]
      exact fun e' => h1 ⟨r, hr, OnePoint.coe_injective e'⟩
    have hmaps : MapsTo ψ unitInterval unitInterval := fun x hx =>
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hx.2]))⟩
    have hmono : MonotoneOn ψ unitInterval := fun x _ y _ hxy =>
      Real.exp_le_exp.2 (by nlinarith)
    obtain ⟨m, hc, hmo, hm1, hm0, -, hr'⟩ := reread (F := F) (G := G side) (ψ := ψ) hFc (hGc side)
      (by rw [hψ]; fun_prop) hmaps hmono hψ1 hcur hF01 hne
    exact ⟨m, hc, hmo, hm1, by rw [hm0, hψ0], fun x hx => ⟨(hr' x hx).1, hpre ▸ (hr' x hx).2⟩⟩
  have banks : ∃ ma mb : ℝ → ℝ,
      (ContinuousOn ma (Icc 0 1) ∧ MonotoneOn ma (Icc 0 1) ∧ ma 1 = 1 ∧
        ∀ x ∈ Icc (0:ℝ) 1, ma x ∈ Icc (0:ℝ) 1 ∧ G Side.left x = (e.prefixTo s).run (ma x)) ∧
      (ContinuousOn mb (Icc 0 1) ∧ MonotoneOn mb (Icc 0 1) ∧ mb 1 = 1 ∧
        ∀ x ∈ Icc (0:ℝ) 1, mb x ∈ Icc (0:ℝ) 1 ∧ G Side.right x = (e.prefixTo s).run (mb x)) ∧
      (ma 0 ≠ mb 0 ∨ (ma 0 = 0 ∧ mb 0 = 0)) := by
    rcases hbank with ⟨-, hfull⟩ | ⟨v, u, side, hv, hu, -, hsu, hsv⟩
    · obtain ⟨ma, a1, a2, a3, a0, a4⟩ := full Side.left (hfull _)
      obtain ⟨mb, b1, b2, b3, b0, b4⟩ := full Side.right (hfull _)
      exact ⟨ma, mb, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, Or.inr ⟨a0, b0⟩⟩
    · have hvs : v < s := hv.1.1
      have huv : u < v := hu.1.1
      have hus : u < s := huv.trans hvs
      obtain ⟨mu, a1, a2, a3, a0, a4⟩ := part side u hus hsu
      obtain ⟨mv, b1, b2, b3, b0, b4⟩ := part side.opp v hvs hsv
      have hne : mu 0 ≠ mv 0 := by
        intro e'
        have LF : 0 < Curve.clock (N5_2.rawOf F) 1 := by
          refine N14_2.clock_of_distinct ?_
          have spec : ∀ u : unitInterval, N5_2.rawOf F u = F u := N1_2.ofFun_spec hFc
          rw [spec, spec]; exact hF01
        have hmem : ∀ r < s, Real.exp (r - s) ∈ Icc (0:ℝ) 1 := fun r hr =>
          ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
        rw [a0, b0, projIcc_of_mem _ (hmem u hus), projIcc_of_mem _ (hmem v hvs)] at e'
        have e'' := Subtype.ext (a1 := Phi (N5_2.rawOf F) ⟨_, hmem u hus⟩)
          (a2 := Phi (N5_2.rawOf F) ⟨_, hmem v hvs⟩) e'
        have hle : (⟨_, hmem u hus⟩ : unitInterval) ≤ ⟨_, hmem v hvs⟩ :=
          Real.exp_le_exp.2 (by linarith)
        have hconst : ∀ t ∈ Icc u v, e.η t = e.η u := by
          intro t ht
          have hts : t < s := ht.2.trans_lt hvs
          have := N1_1.const_of_Phi_eq LF hle e'' (t := ⟨_, hmem t hts⟩)
            ⟨Real.exp_le_exp.2 (by linarith [ht.1]), Real.exp_le_exp.2 (by linarith [ht.2])⟩
          have spec : ∀ u : unitInterval, N5_2.rawOf F u = F u := N1_2.ofFun_spec hFc
          rw [spec, spec] at this
          have val : ∀ r : ℝ, F (Real.exp (r - s)) = pt (e.η r) := fun r => by
            simp only [hFdef, N24_5Ray.arcFun, if_neg (not_le.2 (Real.exp_pos _)), Real.log_exp]
            congr 2; ring
          simp only [val] at this
          exact OnePoint.coe_injective this
        set t := (u + v) / 2 with ht
        have htu : u < t := by rw [ht]; linarith
        have htv : t < v := by rw [ht]; linarith
        have htm : t ∈ {r | r < v ∧ e.η r = e.η v} :=
          ⟨htv, (hconst t ⟨htu.le, htv.le⟩).trans (hconst v ⟨huv.le, le_rfl⟩).symm⟩
        exact absurd (hu.2 htm) (not_le.2 htu)
      cases side
      · exact ⟨mu, mv, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, Or.inl hne⟩
      · exact ⟨mv, mu, ⟨b1, b2, b3, b4⟩, ⟨a1, a2, a3, a4⟩, Or.inl hne.symm⟩
  obtain ⟨ma, mb, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, hab⟩ := banks
  obtain ⟨θ₀, hθc₀, hθa₀, hθp₀, hθ₀⟩ := inner_read hM he hF h
  set w := e.w s with hw
  have hvw : e.v s = w - X := rfl
  -- the driver is read at the tip, and is taken in the first turn
  have hθpn : ∀ (y : ℝ) (n : ℤ), θ₀ (y + n * (2 * Real.pi)) = θ₀ y - n * (2 * Real.pi) := by
    intro y n
    have hp : Function.Periodic (fun y => θ₀ y + y) (2 * Real.pi) := fun y => by
      show θ₀ (y + 2 * Real.pi) + (y + 2 * Real.pi) = θ₀ y + y
      rw [hθp₀]; ring
    have := hp.int_mul n y
    linarith
  have hsurj₀ : ∀ a : ℝ, ∃ y, θ₀ y = a := by
    intro a
    obtain ⟨n, hn⟩ := exists_nat_gt (|θ₀ 0 - a| / (2 * Real.pi))
    rw [div_lt_iff₀ (by positivity)] at hn
    have h1 : θ₀ (n * (2 * Real.pi)) = θ₀ 0 - n * (2 * Real.pi) := by
      have := hθpn 0 n
      simpa using this
    have h2 : θ₀ (-(n * (2 * Real.pi))) = θ₀ 0 + n * (2 * Real.pi) := by
      have := hθpn 0 (-n)
      push_cast at this
      simpa [neg_mul, sub_neg_eq_add] using this
    have h3 := abs_le.1 (le_of_lt hn)
    have hab' : -(n * (2 * Real.pi)) ≤ (n:ℝ) * (2 * Real.pi) := by
      have : (0:ℝ) ≤ n * (2 * Real.pi) := by positivity
      linarith
    obtain ⟨y, -, hy⟩ := intermediate_value_Icc' hab' hθc₀.continuousOn
      (show a ∈ Icc (θ₀ (n * (2 * Real.pi))) (θ₀ (-(n * (2 * Real.pi)))) by
        rw [h1, h2]; exact ⟨by linarith [h3.2], by linarith [h3.1]⟩)
    exact ⟨y, hy⟩
  obtain ⟨d₀, hd₀⟩ := hsurj₀ w
  set k : ℤ := ⌊d₀ / (2 * Real.pi)⌋ with hk
  set θ : ℝ → ℝ := fun y => θ₀ y - k * (2 * Real.pi) with hθdef
  have hθc : Continuous θ := hθc₀.sub continuous_const
  have hθa : StrictAnti θ := fun x y hxy => sub_lt_sub_right (hθa₀ hxy) _
  have hθp : ∀ y, θ (y + 2 * Real.pi) = θ y - 2 * Real.pi := fun y => by
    simp only [hθdef, hθp₀]; ring
  have hθ : ∀ y : ℝ, cutMap M L f (pt (Complex.exp ((y:ℂ) * I - (L:ℂ))))
      = e.inv s (cpt (θ y)) := fun y => by
    rw [hθ₀]
    have e1 : cpt (θ₀ y) = cpt (θ y) := by
      unfold cpt cis
      congr 1
      have e2 : (θ₀ y : ℂ) * I = (θ y : ℂ) * I + k * (2 * Real.pi * I) := by
        simp only [hθdef]; push_cast; ring
      rw [e2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [e1]
  have hsurj : ∀ a : ℝ, ∃ y, θ y = a := fun a => by
    obtain ⟨y, hy⟩ := hsurj₀ (a + k * (2 * Real.pi))
    exact ⟨y, by simp only [hθdef, hy]; ring⟩
  set d : ℝ := d₀ - k * (2 * Real.pi) with hddef
  have hd : θ d = w := by
    have := hθpn d₀ (-k)
    rw [show d₀ + ((-k : ℤ) : ℝ) * (2 * Real.pi) = d by rw [hddef]; push_cast; ring, hd₀] at this
    simp only [hθdef, this]; push_cast; ring
  have hd01 : d ∈ Ico 0 fullTurn := by
    have h2π : (0:ℝ) < 2 * Real.pi := by positivity
    have h1 := (le_div_iff₀ h2π).1 (Int.floor_le (d₀ / (2 * Real.pi)))
    have h2 := (div_lt_iff₀ h2π).1 (Int.lt_floor_add_one (d₀ / (2 * Real.pi)))
    rw [← hk] at h1 h2
    refine ⟨by rw [hddef]; linarith, show d < 2 * Real.pi by rw [hddef]; linarith⟩
  obtain ⟨c, hc⟩ := hsurj (w - X)
  have hdc : d < c := hθa.lt_iff_gt.1 (by rw [hc, hd]; linarith)
  have hcd : c < d + 2 * Real.pi := hθa.lt_iff_gt.1 (by rw [hθp, hc, hd]; linarith)
  set C : AnnularCut := ⟨M, e.prefixTo s, s, L, d, c⟩ with hC
  obtain ⟨hmap, hext, -, hfits⟩ := cut_map hM hF h C rfl rfl rfl
  have hlogθ : ∀ y : ℝ, C.logPoint (y * I) = e.inv s (cpt (θ y)) := fun y => by
    show C.map (pt (Complex.exp ((y:ℂ) * I - (L:ℂ)))) = _
    rw [hmap]
    exact hθ y
  have hfin : (e.prefixTo s).finish = pt (e.η s) := IGBlueprint.Lib.N43_2Fin.finish_prefixTo (he s)
  have htip : C.logPoint (C.driver * I) = C.stub.finish := by
    show C.logPoint (d * I) = (e.prefixTo s).finish
    rw [hlogθ, hd]
    have := (a4 1 (right_mem_Icc.2 zero_le_one)).2
    rw [a3] at this
    have e1 : G Side.left 1 = e.inv s (cpt w) := by
      show e.inv s (cpt (e.v s + 1 * (X - Side.left.select 0 fullTurn))) = _
      rw [show Side.left.select 0 fullTurn = 0 from rfl, hvw]
      congr 2; ring
    rw [← e1]
    exact this
  have hturn : c - d ∈ Ioo 0 fullTurn :=
    ⟨by linarith, show c - d < 2 * Real.pi by linarith⟩
  refine ⟨d, c, ⟨hM, hF, (isClosed_stubFill _).isCompact, h.pos, hext, htip,
    Ioo_subset_Icc_self hturn,
    ⟨e, he, rfl, N78_Member.readsTip_of_once C he rfl h.pos hext htip h0 h1⟩, hfits⟩, hturn, ?_,
        hd01⟩
  -- the two banks on the inner edge
  have h2X : 0 < 2 * Real.pi - X := by linarith
  set x1 : ℝ → ℝ := fun y => (θ y - (w - X)) / X with hx1
  set x2 : ℝ → ℝ := fun y => (w - X - θ y) / (2 * Real.pi - X) with hx2
  have hx1m : ∀ y ∈ Icc d c, x1 y ∈ Icc (0:ℝ) 1 := by
    intro y hy
    have h1' : θ y ≤ w := hd ▸ hθa.antitone hy.1
    have h2' : w - X ≤ θ y := hc ▸ hθa.antitone hy.2
    exact ⟨div_nonneg (by linarith) hX0.le, (div_le_one hX0).2 (by linarith)⟩
  have hx2m : ∀ y ∈ Icc c (d + fullTurn), x2 y ∈ Icc (0:ℝ) 1 := by
    intro y hy
    have h1' : θ y ≤ w - X := hc ▸ hθa.antitone hy.1
    have h2' : w - 2 * Real.pi ≤ θ y := by
      have := hθa.antitone (show y ≤ d + 2 * Real.pi from hy.2)
      rwa [hθp, hd] at this
    exact ⟨div_nonneg (by linarith) h2X.le, (div_le_one h2X).2 (by linarith)⟩
  have hx1d : x1 d = 1 := by
    simp only [hx1, hd]
    rw [show w - (w - X) = X by ring, div_self hX0.ne']
  have hx1c : x1 c = 0 := by simp only [hx1, hc, sub_self, zero_div]
  have hx2c : x2 c = 0 := by simp only [hx2, hc, sub_self, zero_div]
  have hx2e : x2 (d + fullTurn) = 1 := by
    simp only [hx2, fullTurn, hθp, hd]
    rw [show w - X - (w - 2 * Real.pi) = 2 * Real.pi - X by ring, div_self h2X.ne']
  have hlog1 : ∀ y ∈ Icc d c, C.logPoint (y * I) = (e.prefixTo s).run (ma (x1 y)) := by
    intro y hy
    rw [hlogθ, ← (a4 _ (hx1m y hy)).2]
    show _ = e.inv s (cpt (e.v s + x1 y * (X - Side.left.select 0 fullTurn)))
    rw [show Side.left.select 0 fullTurn = 0 from rfl, hvw, sub_zero]
    congr 2
    simp only [hx1]
    rw [div_mul_cancel₀ _ hX0.ne']; ring
  have hlog2 : ∀ y ∈ Icc c (d + fullTurn),
      C.logPoint (y * I) = (e.prefixTo s).run (mb (x2 y)) := by
    intro y hy
    rw [hlogθ, ← (b4 _ (hx2m y hy)).2]
    show _ = e.inv s (cpt (e.v s + x2 y * (X - Side.right.select 0 fullTurn)))
    rw [show Side.right.select 0 fullTurn = 2 * Real.pi from rfl, hvw]
    congr 2
    simp only [hx2]
    rw [show X - 2 * Real.pi = -(2 * Real.pi - X) by ring, mul_neg, div_mul_cancel₀ _ h2X.ne']; ring
  have hx1c' : ContinuousOn x1 (Icc d c) := by
    rw [hx1]; exact ((hθc.sub continuous_const).div_const _).continuousOn
  have hx2c' : ContinuousOn x2 (Icc c (d + fullTurn)) := by
    rw [hx2]; exact ((continuous_const.sub hθc).div_const _).continuousOn
  refine ⟨fun y => ma (x1 y), fun y => mb (x2 y),
    ⟨a1.comp hx1c' hx1m, ?_, ?_, fun y hy => ⟨(a4 _ (hx1m y hy)).1, hlog1 y hy⟩⟩,
    ⟨b1.comp hx2c' hx2m, ?_, ?_, fun y hy => ⟨(b4 _ (hx2m y hy)).1, hlog2 y hy⟩⟩, ?_⟩
  · intro p hp q hq hpq
    refine a2 (hx1m q hq) (hx1m p hp) ?_
    exact div_le_div_of_nonneg_right (by linarith [hθa.antitone hpq]) hX0.le
  · show ma (x1 d) = 1
    rw [hx1d, a3]
  · intro p hp q hq hpq
    refine b2 (hx2m p hp) (hx2m q hq) ?_
    exact div_le_div_of_nonneg_right (by linarith [hθa.antitone hpq]) h2X.le
  · show mb (x2 (d + fullTurn)) = 1
    rw [hx2e, b3]
  · show ma (x1 c) ≠ mb (x2 c) ∨ (ma (x1 c) = 0 ∧ mb (x2 c) = 0)
    rw [hx1c, hx2c]
    exact hab

end IGBlueprint.Lib.N78_StubBanks
