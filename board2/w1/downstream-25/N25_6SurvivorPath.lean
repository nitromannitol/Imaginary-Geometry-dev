import IGBlueprint.Lib.N25_6RadialEscape
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N35_2Legal
import IGBlueprint.Lib.N21_1PairWindowRestart
import IGBlueprint.Lib.N20_2Acc

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N21_1Pair

/-- The original survivor has the continuous generated path and
initial driver of its actual circle word, on its full-measure event. -/
theorem survivor_path_data {q b C : ℝ} (hq : 0<q) {o : Opening} (hv : o.valid)
    {J : Measure DiskPair} (hJ : DiskSurvival q b C o.a J) :
    ∀ᵐ r∂J.map Prod.fst,r.life=⊤ ∧ r.valid ∧ Continuous r.W ∧ (∀ i,Continuous (r.V i)) ∧ r.W 0=o.a.w := by
  have hLife : ∀ᵐ r∂J.map Prod.fst,r.life=⊤ :=
    (ae_map_iff measurable_fst.aemeasurable (measurableSet_eq_fun RadTransfer.measurable_obs.snd.snd.fst measurable_const)).2 hJ.2.2.1
  rw [hJ.2.1.1] at hLife ⊢
  have hVal := ae_radial_valid_all (μ:=b/Real.sqrt q) hq hv.1.1
  obtain ⟨P,hP,F,X,hX,hXc,hL⟩ := exists_radialCode_experiment (μ:=b/Real.sqrt q) hq hv.1.1
    (N35_2.legal_not_killed hv.1)
  letI := hP
  have hPaths : ∀ᵐ r∂radial q (b/Real.sqrt q) o.a,Continuous r.W ∧ (∀ i,Continuous (r.V i)) ∧ r.W 0=o.a.w := by
    rw [←hL]
    apply ae_radial_of_experiment hX.2.1 hXc
    filter_upwards [hX.2.2.2.2] with x hx
    have hW := (radial_initial_state hx (codeNoise_zero x)).1
    exact ⟨(hXc x).1,(hXc x).2,hW⟩
  filter_upwards [hLife,hVal,hPaths] with r hr hv' hp
  exact ⟨hr,hv'.1,hp⟩

/-- On the actual successor law each admissible compact opening has
a finite first hit and a measurable curve read. A general legal word
is handled by conformal radius escape, without a convergence premise. -/
theorem survivor_tube_paths {q b C : ℝ} (hq : 0<q) {o : Opening} {N : Nest} (hu : o.usable N)
    {J : Measure DiskPair} (hJ : DiskSurvival q b C o.a J) :
    ∀ᵐ r∂J.map Prod.fst,Continuous r.tip ∧ (∀ s,N20_1T.tipM s r.W=r.tip s) ∧
      (∀ t,r.tip t∈closure D) ∧ r.tip 0=o.f 0 ∧ (∃ t,r.tip t∉o.f '' closure (points N.inner.inside)) := by
  have hz : 0<o.z.im := by linarith [hu.1.2.1,hu.1.2.2.1]
  have hz0 : o.z≠0 := fun he=>by simpa [he] using hz
  have hf0 : o.f 0=cis o.a.w := by
    unfold Opening.f Opening.poleImage
    field_simp [hz0,star_ne_zero.2 hz0] <;> ring
  obtain ⟨hK,h0⟩ := opening_inner_image_avoids_target o N hu.2.1 hz hu.2.2
  filter_upwards [survivor_path_data hq hu.1 hJ] with r hr
  have hGen (t : ℝ≥0) : diskGenerated r.W t := hr.2.1.2 t (hr.1.symm ▸ ENNReal.coe_lt_top)
  have htip : Continuous r.tip := by
    rw [continuous_iff_continuousOn_univ]
    exact hr.2.1.1.mono fun t _=>hr.1.symm ▸ ENNReal.coe_lt_top
  refine ⟨htip,fun t=>N20_1T.tipM_eq hr.2.2.1 (hGen t),?_,?_,radial_escapes_closed hr.2.2.1 hGen hK.isClosed h0⟩
  · intro t
    exact closure_mono N20_1.radialDomain_subset (N20_2.radialTip_mem_closure (hGen t))
  · rw [show r.tip 0=radialTip r.W 0 from rfl,N20_2.radialTip_time_zero (hGen 0),hr.2.2.2.2,hf0]

/-- The actual field and complete first-edge read on a punctured
restriction of a general surviving disk joint is measurable. -/
theorem aemeasurable_survivor_rawWindow {q b C : ℝ} (hq : 0<q) {o : Opening} {N : Nest}
    (hu : o.usable N) {J : Measure DiskPair} (hJ : DiskSurvival q b C o.a J) :
    AEMeasurable (rawWindowRead o N q b)
      (J.map (fun x : DiskPair=>(x.1,restrictField punctured x.2))) := by
  have hsub : punctured≤dWin := by
    change points punctured⊆points dWin
    rw [N21_2.points_punctured_disk,points_diskWin]
    exact fun _ hz=>hz.1
  have hm : Measurable (fun x : DiskPair=>(x.1,restrictField punctured x.2)) :=
    measurable_fst.prodMk ((N2_3R.measurable_restrictField hsub).comp measurable_snd)
  apply aemeasurable_rawWindowRead_of_escape o N hu q b
  rw [Measure.map_map measurable_fst hm]
  exact survivor_tube_paths hq hu hJ

end IGBlueprint.Lib.N25_6
