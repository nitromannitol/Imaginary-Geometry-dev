import IGBlueprint.Lib.N3_2VisitPhysical
import InteractingSLE.Spec.Sec7.Lemma71LRule

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE InteractingSLE.Supp9B
open QuantumZipper.CA Sec7.Lemma71L
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The complete bank visit clock stays strictly before its closing point.
Conversely a physical time away from that closing point bounds every
normalized visit time it contains. These are the native cut-rule's two
end conditions, including physical closing at infinity. -/
theorem actual_branch_visit_end {L R : ℝ≥0→ℂ} (hL : IsProperCurve L) (hR : IsProperCurve R)
    (hNo : Sec7.Lemma71I.NoCommonArc L R) {c y : Curve} (hc : c.Simple ∧ halfChord c)
    (hcL : c=completedTrace L ⊤) (hyR : y=completedTrace R ⊤)
    {p : Pocket} (hp : p.ofChord c) (hPaste : Pasted c y p.side) (hthin : N5_3.SideThin p.side y) :
    ∃ κ : ℝ→ℝ,IsVisitClock p.dom (fun z=>value (InverseOn p.chart (closure half) (pt z))) R
      (fun u=>properParam (p.branch y) u.toNNReal) κ ∧
      (∀ u,0≤u → EndOK (N4_5.cS 0 p.exit) (ENNReal.ofReal (κ u)) (Sec6.pathCoord R)) ∧
      (∀ T : ℝ≥0,EndOK (N4_5.cS 0 p.exit) T (Sec6.pathCoord R) →
        ∃ U : ℝ,∀ u,0≤u → κ u≤T → u≤U) := by
  obtain ⟨κ,hκ,hchart⟩ := actual_branch_visit_clock_with_image hL hR hNo hc hcL hyR hp hPaste hthin
  let B := p.branch y
  let Γ : ℝ→ℂ := fun u=>properParam B u.toNNReal
  let ω := N4_5.cS 0 p.exit
  have hY : y=N15_1.chordOf hR := hyR.trans (completedTrace_eq_properChord hR)
  have hfollow := hPaste.2.2.2.1 p hp rfl
  obtain ⟨hBs,hB0,hB1,hBsub,himage⟩ := N6_6Branch.branch_geometry hp hPaste.2.1 hfollow
  have hB : B.Simple ∧ halfChord B := ⟨hBs,hB0,hB1,hBsub⟩
  obtain ⟨hBP,_⟩ := properParam_proper hB
  have hpt (u : ℝ) : pt (Γ u)∈closure half := hBsub (by rw [properParam_pt hB]; exact N9_8.run_mem_trace _ _)
  have hexitH : p.exit∈closure half := by
    rw [Pocket.exit,hp.2.2.2.2.1.1.2.2]
    exact hc.2.2.2 (N9_8.run_mem_trace c _)
  have hRhalf (t : ℝ≥0) : pt (R t)∈closure half := N1_1.pt_mem_cl (hR.2.2.1 t)
  have hCS (z : ℂ) : N4_5.cS 0 (pt z)=cayley z := by change cayley (z+(0:ℂ))=cayley z; rw [add_zero]
  let C : ℝ≥0→ℂ := fun t=>cayley (R t)
  have hCc : Continuous C := by
    have h := (N4_5.continuousOn_cS 0).comp_continuous (N1_1.continuous_pt.comp hR.1) hRhalf
    exact h.congr (fun t=>hCS (R t))
  have hκ0 (u : ℝ) (hu : 0≤u) : 0≤κ u := hκ.2.2.1.trans (hκ.2.1.monotoneOn (mem_Ici.2 le_rfl) hu hu)
  have hbefore (u : ℝ) (hu : 0≤u) (v : ℝ≥0) (hv : v≤(κ u).toNNReal) : pt (R v)≠p.exit := by
    have hm : (pt (Γ u))∈B.trace := by rw [properParam_pt hB]; exact N9_8.run_mem_trace _ _
    have hm' : p.chart (pt (Γ u))∈(y.between p.entry p.exit).trace := by rw [←himage]; exact mem_image_of_mem _ hm
    obtain ⟨t,ht,he⟩ := (N15_1.trace_between_iff hfollow.1 _).1 hm'
    have htI : t∈unitInterval := ⟨(N17_2Step.firstTime_spec hfollow.1.1).1.1.trans ht.1,(ht.2.trans (N17_2Step.firstTime_spec hfollow.1.2.1).1.2)⟩
    have hpre : y.precedes (pt (R (κ u).toNNReal)) p.exit := by
      rw [←hchart u,←he]
      exact ⟨N9_8.run_mem_trace y t,hfollow.1.2.1,by rw [N15_1.firstTime_run hPaste.2.1 htI]; exact ht.2⟩
    intro h
    have hpre' := (N15_1.chord_precedes_pt hR v (κ u).toNNReal).2 hv
    rw [←hY,h] at hpre'
    have hft := le_antisymm hpre.2.2 hpre'.2.2
    have hev : pt (R (κ u).toNNReal)=p.exit := by
      rw [←(N17_2Step.firstTime_spec hpre.1).2,hft,(N17_2Step.firstTime_spec hpre.2.1).2]
    have hz : pt (Γ u)=pole := hp.2.2.2.2.1.2 (hpt u) N17_2Chart.pole_mem ((hchart u).trans hev)
    exact OnePoint.coe_ne_infty _ hz
  refine ⟨κ,hκ,?_,?_⟩
  · intro u hu
    let K := C '' Icc 0 (κ u).toNNReal
    have hKc : IsCompact K := isCompact_Icc.image hCc
    have hKne : K.Nonempty := ⟨_,mem_image_of_mem _ ⟨le_rfl,zero_le⟩⟩
    have hωK : ω∉K := by
      rintro ⟨v,hv,he⟩
      have he' : N4_5.cS 0 (pt (R v))=N4_5.cS 0 p.exit := by rw [hCS]; exact he
      exact hbefore u hu v hv.2 (N4_5.cS_injOn 0 (hRhalf v) hexitH he')
    have hδ : 0 < infDist ω K := (hKc.isClosed.notMem_iff_infDist_pos hKne).1 hωK
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt hδ
    refine ⟨m,fun r hr=>?_⟩
    have hr' : ((r:ℝ≥0):ℝ)≤κ u := by rwa [←ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_le_ofReal_iff (hκ0 u hu)] at hr
    have hmem : C (r:ℝ≥0)∈K := mem_image_of_mem _ ⟨zero_le,by rw [←NNReal.coe_le_coe,Real.coe_toNNReal _ (hκ0 u hu)]; exact hr'⟩
    change 1/((m:ℝ)+1)≤dist (C r) ω
    rw [dist_comm]
    exact (hm.trans_le (infDist_le_dist_of_mem hmem)).le
  · intro T hT
    obtain ⟨m,hm⟩ := hT
    let ε : ℝ := 1/((m:ℝ)+1)
    have hε : 0<ε := by dsimp [ε]; positivity
    have hcont : Continuous (fun t : ℝ≥0=>dist (C t) ω) := hCc.dist continuous_const
    have hclaim (u : ℝ) (hu : 0≤u) (huT : κ u≤T) : ε≤dist (C (κ u).toNNReal) ω := by
      by_contra hn
      have hlt : dist (C (κ u).toNNReal) ω<ε := lt_of_not_ge hn
      obtain ⟨δ,hδ,hball⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt : ContinuousAt (fun t=>dist (C t) ω) (κ u).toNNReal) _ (sub_pos.2 hlt)
      obtain ⟨r,hr,hrd⟩ := Sec7.Lemma71I.exists_nnrat_le_dist_lt (κ u).toNNReal hδ
      have hval := hball hrd
      rw [Real.dist_eq] at hval
      have hrT : ((r:ℝ≥0):ℝ≥0∞)≤(T:ℝ≥0∞) := by
        rw [ENNReal.coe_le_coe,←NNReal.coe_le_coe]
        have h := NNReal.coe_le_coe.2 hr
        rw [Real.coe_toNNReal _ (hκ0 u hu)] at h
        exact h.trans huT
      have hge := hm r hrT
      change ε≤dist (C r) ω at hge
      linarith [(abs_lt.1 hval).2]
    have hΓpole : Tendsto (fun u=>pt (Γ u)) atTop (𝓝 pole) :=
      N1_1.tendsto_pole_of_norm (hBP.2.2.2.comp tendsto_real_toNNReal_atTop)
    have hwithin : Tendsto (fun u=>pt (Γ u)) atTop (𝓝[closure half] pole) :=
      tendsto_nhdsWithin_iff.2 ⟨hΓpole,Eventually.of_forall hpt⟩
    have hcLim : Tendsto (fun u=>p.chart (pt (Γ u))) atTop (𝓝 p.exit) :=
      (hp.2.2.2.2.1.1.1.2 _ N17_2Chart.pole_mem).tendsto.comp hwithin
    have hcWithin : Tendsto (fun u=>p.chart (pt (Γ u))) atTop (𝓝[closure half] p.exit) :=
      tendsto_nhdsWithin_iff.2 ⟨hcLim,Eventually.of_forall fun u=>by rw [hchart]; exact hRhalf _⟩
    have hlim : Tendsto (fun u=>C (κ u).toNNReal) atTop (𝓝 ω) := by
      have h := ((N4_5.continuousOn_cS 0) _ hexitH).tendsto.comp hcWithin
      refine h.congr' (Eventually.of_forall fun u=>?_)
      change N4_5.cS 0 (p.chart (pt (Γ u)))=C (κ u).toNNReal
      rw [hchart]
      exact hCS _
    obtain ⟨U,hU⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hlim) ε hε)
    refine ⟨U,fun u hu huT=>le_of_not_gt fun hlt=>?_⟩
    exact (not_lt_of_ge (hclaim u hu huT)) (hU u hlt.le)

end IGBlueprint.Lib.N3_2
