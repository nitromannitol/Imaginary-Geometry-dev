import IGBlueprint.Lib.N25_6TubeTrace
import IGBlueprint.Lib.N24_1Assembly
import IGBlueprint.Lib.N22_1CurveParts

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real NNReal ENNReal
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N24_1 SW WinDet ChartPath GapPath ChartAC
open InteractingSLE

/-- The forward capacity clock is the inverse of the actual clipped
radial clock at every time before the terminal radial cut. -/
theorem tubeTauCh_forward {o : Opening} (cfg : TubeClockConfig o) (hz : 0<o.z.im)
    (r : Radial) {t : ℝ≥0} (ht : t≤ cfg.time r) :
    let s := (tubeClockM cfg r t).toNNReal
    s≤tubeStopCap cfg r ∧ tubeTauCh cfg s r=t := by
  intro s
  have hε := tubeEps_pos (B:=cfg.bound) hz
  have hεπ := tubeEps_lt_pi (B:=cfg.bound) hz
  have hw := (continuous_wSafe o r).comp continuous_real_toNNReal
  have hT : 0≤(cfg.time r:ℝ) := (cfg.time r).2
  have huc : ContinuousOn (tubeClockM cfg r) (Icc 0 (cfg.time r:ℝ)) := fun v hv=>
    (hasDerivWithinAt_up hw hε hεπ hT hv).continuousWithinAt
  have hum : StrictMonoOn (tubeClockM cfg r) (Icc 0 (cfg.time r:ℝ)) :=
    (up_strictMonoOn (A0:=o.z.im) (y0:=o.pivot) hw hε hεπ hz).mono Icc_subset_Ici_self
  have hnon : 0≤tubeClockM cfg r t := up_nonneg hw hε hεπ hz t.2
  have hco : (s:ℝ)=tubeClockM cfg r t := Real.coe_toNNReal _ hnon
  refine ⟨Real.toNNReal_le_toNNReal (hum.monotoneOn ⟨t.2,NNReal.coe_le_coe.2 ht⟩
      (right_mem_Icc.2 hT) (NNReal.coe_le_coe.2 ht)),?_⟩
  have he := invClock_clock hT huc hum up_zero ⟨t.2,NNReal.coe_le_coe.2 ht⟩
  unfold tubeTauCh
  have he' : invClock (tubeClockM cfg r) ((cfg.time r:ℝ≥0):ℝ) (s:ℝ)=(t:ℝ) := by rw [hco]; exact he
  erw [he',min_eq_right (NNReal.coe_le_coe.2 ht),max_eq_right t.2,Real.toNNReal_coe]

/-- The completed chordal stage has exactly the original radial path
stopped at the actual inner edge. Equality includes the terminal tip,
and the change of clock is a genuine monotone reparametrization. -/
theorem tube_stage_through {o : Opening} {N : Nest} (hu : o.usable N)
    (cfg : TubeClockConfig o) {r : Radial} {a : Stage}
    (hTime : cfg.time r=o.exitClock N r) (hT : 0<cfg.time r)
    (hS : 0<tubeStopCap cfg r)
    (hTrace : IsGeneratingTrace (fun s=>tubeDrvM cfg r s) (tubeStopCap cfg r:ℝ≥0∞) (tubeTrace cfg r))
    (hBefore : ∀ s<tubeStopCap cfg r,pt (tubeTrace cfg r s)∉N.inner.edge.trace)
    (hHit : pt (tubeTrace cfg r (tubeStopCap cfg r))∈N.inner.edge.trace)
    (hgen : a.generated) (hWa : Continuous a.W) (hlife : (tubeStopCap cfg r:ℝ≥0∞)≤a.life)
    (hW : ∀ s<tubeStopCap cfg r,a.W s=tubeDrvM cfg r s) :
    a.path.through N.inner.edge.trace=o.toEdge N r := by
  have hz : 0<o.z.im := by linarith [hu.1.2.1,hu.1.2.2.1]
  let S := tubeStopCap cfg r
  have hη_lt : ∀ t<S,a.η t=tubeTrace cfg r t := by
    intro t ht
    have htlife : (t:ℝ≥0∞)<a.life := (ENNReal.coe_lt_coe.2 ht).trans_le hlife
    have h1 := InteractingSLE.LP.traceAt_eq_of_isGeneratingTrace hgen.1
      hWa.continuousOn (by rw [hW 0 hS,NNReal.coe_zero,tubeDrvM_zero cfg hz]) htlife
    have h2 := InteractingSLE.LP.traceAt_eq_of_isGeneratingTrace hTrace
      ((continuous_tubeDrvM cfg hz r).comp NNReal.continuous_coe).continuousOn
      (tubeDrvM_zero cfg hz r) (ENNReal.coe_lt_coe.2 ht)
    have h3 := InteractingSLE.LP.traceAt_congr (fun s hs=>hW s (hs.trans_lt ht))
    rw [←h1,h3,h2]
  have hη_eq : ∀ t≤S,a.η t=tubeTrace cfg r t := by
    intro t ht
    rcases ht.eq_or_lt with rfl|hlt
    · have hcont_a : ContinuousWithinAt a.η (Iio S) S :=
        (hgen.1.2.1 S hlife).mono fun u hu=>(ENNReal.coe_le_coe.2 hu.le).trans hlife
      have hcont_g : ContinuousWithinAt (tubeTrace cfg r) (Iio S) S :=
        (hTrace.2.1 S (show S∈{t:ℝ≥0|(t:ℝ≥0∞)≤(tubeStopCap cfg r:ℝ≥0∞)} from le_refl (S:ℝ≥0∞))).mono
          fun u hu=>ENNReal.coe_le_coe.2 hu.le
      haveI : (𝓝[<] S).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hS⟩
      exact tendsto_nhds_unique hcont_a.tendsto
        (hcont_g.tendsto.congr' (Eventually.mono self_mem_nhdsWithin fun u hu=>(hη_lt u hu).symm))
    · exact hη_lt t hlt
  have hthrough : a.path.through N.inner.edge.trace=a.segment S :=
    N24_1.through_eq_segment_of_good (PathMeasurable.good_of_generated hgen)
      (by rw [hη_eq S le_rfl];exact hHit)
      (fun t ht=>by rw [hη_eq t ht.le];exact hBefore t ht)
  rw [hthrough]
  let T := cfg.time r
  have hε := tubeEps_pos (B:=cfg.bound) hz
  have hεπ := tubeEps_lt_pi (B:=cfg.bound) hz
  have hw := (continuous_wSafe o r).comp continuous_real_toNNReal
  have huc : ContinuousOn (tubeClockM cfg r) (Icc 0 (T:ℝ)) := fun v hv=>
    (hasDerivWithinAt_up hw hε hεπ T.2 hv).continuousWithinAt
  have hum : StrictMonoOn (tubeClockM cfg r) (Icc 0 (T:ℝ)) :=
    (up_strictMonoOn (A0:=o.z.im) (y0:=o.pivot) hw hε hεπ hz).mono Icc_subset_Ici_self
  let φ (v : ℝ) := tubeClockM cfg r ((T:ℝ)*v)/(S:ℝ)
  let F (v : ℝ) := pt (a.η ((S:ℝ)*v).toNNReal)
  have hScoe : (S:ℝ)=tubeClockM cfg r T := Real.coe_toNNReal _ (up_nonneg hw hε hεπ hz T.2)
  have hMap : ∀ v∈unitInterval,(T:ℝ)*v∈Icc 0 (T:ℝ) :=
    fun v hv=>⟨mul_nonneg T.2 hv.1,mul_le_of_le_one_right T.2 hv.2⟩
  have hφmap : ∀ v∈unitInterval,φ v∈unitInterval := by
    intro v hv
    have h0 := hum.monotoneOn (left_mem_Icc.2 T.2) (hMap v hv) (hMap v hv).1
    rw [show tubeClockM cfg r 0=0 from up_zero] at h0
    refine ⟨div_nonneg h0 S.2,(div_le_one (NNReal.coe_pos.2 hS)).2 ?_⟩
    rw [hScoe]
    exact hum.monotoneOn (hMap v hv) (right_mem_Icc.2 T.2) (hMap v hv).2
  have hφc : ContinuousOn φ unitInterval :=
    (huc.comp (continuous_const.mul continuous_id).continuousOn hMap).div_const _
  have hφmono : MonotoneOn φ unitInterval := by
    intro v hv u hu hvu
    exact div_le_div_of_nonneg_right
      (hum.monotoneOn (hMap v hv) (hMap u hu) (mul_le_mul_of_nonneg_left hvu T.2)) S.2
  have hφ0 : φ 0=0 := by simp [φ,show tubeClockM cfg r 0=0 from up_zero]
  have hφ1 : φ 1=1 := by
    dsimp [φ];rw [mul_one,←hScoe,div_self (NNReal.coe_pos.2 hS).ne']
  have hFc : ContinuousOn F unitInterval :=
    (OnePoint.continuous_coe (X:=ℂ)).comp_continuousOn (hgen.1.2.1.comp
      (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)).continuousOn
      (fun v hv=>show ((((S:ℝ)*v).toNNReal:ℝ≥0):ℝ≥0∞)≤a.life from
        (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right S.2 hv.2))).trans hlife))
  change Curve.ofFun F=o.toEdge N r
  rw [←StrongMarkov.ofFun_comp' hFc hφmap hφc hφmono hφ0 hφ1]
  have he : EqOn (F∘φ) (fun v=>pt (o.inv (r.tip ((o.exitClock N r:ℝ)*v).toNNReal))) unitInterval := by
    intro v hv
    let t := ((T:ℝ)*v).toNNReal
    have ht : t≤T := Real.toNNReal_le_iff_le_coe.2 (hMap v hv).2
    have htcoe : (t:ℝ)=(T:ℝ)*v := Real.coe_toNNReal _ (hMap v hv).1
    let s := (tubeClockM cfg r t).toNNReal
    have hs : s≤S := (tubeTauCh_forward cfg hz r ht).1
    have hτ := (tubeTauCh_forward cfg hz r ht).2
    have he : ((S:ℝ)*φ v).toNNReal=s := by
      dsimp [φ,s];rw [mul_div_cancel₀ _ (NNReal.coe_pos.2 hS).ne',←htcoe]
    change pt (a.η ((S:ℝ)*φ v).toNNReal)=_
    rw [he,hη_eq s hs]
    unfold tubeTrace
    rw [hτ]
    change pt (o.inv (r.tip t))=_
    rw [←hTime]
  unfold Opening.toEdge
  exact N1_2.ofFun_congr he

end IGBlueprint.Lib.N25_6
