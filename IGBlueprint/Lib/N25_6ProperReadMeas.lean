import IGBlueprint.Lib.N25_6StoppedEdgeRead
import IGBlueprint.Lib.N25_6OpeningPrefixHit
import IGBlueprint.Lib.N25_6OpeningAbsoluteField
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N20_2Acc

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N22_1 N21_3

/-- Read the actual stopped opening on a fixed earlier history. The
compact-level law supplies continuity and admissibility only through
its own exit, which is sufficient for the complete read. -/
theorem aemeasurable_fromExit_fixed {U V : Window} (hVU : V ≤ U)
    {e : PlaneRay} {s : ℝ} (he : reciprocalDisk (e.trace s) s (e.inv s))
    {o : Opening} {N : Nest} (hu : o.usable N) (p : Seed)
    (hFit : MapsTo (localCoord (e.inv s) ∘ o.f)
      (closure (points N.outer.inside)) (points V))
    {L : Measure (ExitPair U)}
    (hGood : ∀ᵐ x ∂L, x.1 ∈ planeCont ∧ x.1.stoppedAt V ∧
      s ≤ x.1.exitTime V ∧ x.1.admissibleTo (x.1.exitTime V) ∧
      x.1.absolute s = e ∧ cis (x.1.w s) = o.f 0) :
    AEMeasurable (o.fromExit N p s) L := by
  have hz : 0 < o.z.im := by linarith [hu.1.2.1,hu.1.2.2.1]
  let S (x : ExitPair U) := (x.1.exitTime V-s).toNNReal
  have hS : AEMeasurable S L :=
    ((aemeasurable_exitTime measurable_fst (hGood.mono fun _ h=>h.1) V).sub_const s).real_toNNReal
  have hr : AEMeasurable (fun x : ExitPair U=>x.1.inward s) L := by
    have hm : Measurable (fun x : ExitPair U=>(planeContinuous x.1).inward s) :=
      measurable_inward_of_cont (R:=fun x : ExitPair U=>planeContinuous x.1) (s:=fun _=>s)
        (measurable_planeContinuous.comp measurable_fst) (fun _=>planeContinuous_cont _) measurable_const
    refine hm.aemeasurable.congr ?_
    filter_upwards [hGood] with x hx
    simp [planeContinuous,hx.1]
  have hPath := aemeasurable_toEdge_prefix hr hS o N hu (by
    filter_upwards [hGood] with x hx
    let r := x.1.inward s
    have hcap : (S x:ℝ)=x.1.exitTime V-s := Real.coe_toNNReal _ (sub_nonneg.2 hx.2.2.1)
    have hgen := (hx.2.2.2.1.1.2.2.2 s hx.2.2.1)
    have hTime (u : ℝ≥0) (hu : u≤S x) : s+(u:ℝ)≤x.1.exitTime V := by
      linarith [NNReal.coe_le_coe.2 hu,hcap]
    have hW : Continuous r.W :=
      continuous_const.sub ((hx.1.1.1.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
    have hcont : ContinuousOn r.tip (Icc 0 (S x)) :=
      hgen.2.2.1.mono fun u hu=>hTime u hu.2
    have hStep (u : ℝ≥0) (hu:u≤S x) := hgen.2.2.2 u (hTime u hu)
    have hD (u : ℝ≥0) (hu:u≤S x) : r.tip u∈closure D :=
      RadSew.tip_mem_closure hW (hStep u hu).1
    have h0 : r.tip 0=o.f 0 := by
      rw [show r.tip 0=radialTip r.W 0 from rfl,N20_2.radialTip_time_zero (hStep 0 (zero_le)).1]
      simpa [r,PlaneRay.inward] using hx.2.2.2.2.2
    have hInv : x.1.inv s=e.inv s := by
      have hh := exterior_chart_absolute (e:=x.1) (s:=s) (T:=s) le_rfl p
      rw [hx.2.2.2.2.1] at hh
      exact hh.1.symm
    have hEscape : r.tip (S x)∉o.f '' closure (points N.inner.inside) := by
      rintro ⟨v,hv,hvEq⟩
      have hread := congrArg value (hStep (S x) le_rfl).2.1
      rw [hInv,show s+(S x:ℝ)=x.1.exitTime V by linarith [hcap],←hvEq] at hread
      have h := hFit (closure_mono (N4_1.inner_subset_outer hu.2.1) hv)
      change value (e.inv s (pt (o.f v))) ∈ points V at h
      rw [hread] at h
      exact hx.2.1.1 h
    obtain ⟨T,hT,hTS,hHit,hPrev,hInside⟩ :=
      opening_first_hit_prefix o N hu.2.1 hz hu.2.2 r (S x) hcont hD h0 hEscape
    refine ⟨hcont,fun u hu=>N20_1T.tipM_eq hW (hStep u hu).1,hD,T,hT,hTS.le,hHit,hPrev,?_⟩
    intro u huT
    obtain ⟨hm,hEq⟩:=hInside u huT
    have hh := (opening_closed_specs o hz).2.2.1 _ (cap_closure_Hbar hu.2.1.1 hm)
    have hh' := hh.1
    rwa [hEq] at hh')
  let f := localCoord (e.inv s) ∘ o.f
  let g := fun z => o.windowTerm N p.q p.b z - e.chartTerm p s (f z)
  have hK : points N.middle.inside⊆closure (points N.outer.inside) :=
    (N4_1.middle_subset_outer hu.2.1).trans subset_closure
  have hF := N29_1.opening_full_disk o.a.w 0 0 o.z o.R o.x hz
  have hP : MapsTo o.f (points N.middle.inside) (puncDisc:Set ℂ) := by
    intro w hw
    have h := hF.2.mapsTo (N4_1.inside_le_hWin hu.2.1.2.1 hw)
    have hd : points dWin=D := by
      change interior D=D
      exact (show IsOpen D by unfold D;exact Metric.isOpen_ball).interior_eq
    rw [hd] at h
    exact ⟨h,((opening_sameBranch_specs o N hu).1.2.2 _ (hK hw)).1⟩
  have hChart := isConformalBijection_chart he
  have hdiff : DifferentiableOn ℂ f (points N.middle.inside) :=
    hChart.1.comp (hF.1.mono (N4_1.inside_le_hWin hu.2.1.2.1)) hP
  have hinj : InjOn f (points N.middle.inside) :=
    hChart.2.injOn.comp (hF.2.injOn.mono (N4_1.inside_le_hWin hu.2.1.2.1)) hP
  have hG : ContinuousOn g (points N.middle.inside) :=
    ((continuousOn_windowTerm o N hu p.q p.b).mono hK).sub
      ((PlaneTurn.continuousOn_chartTerm he p).comp hdiff.continuousOn
        (hChart.2.mapsTo.comp hP))
  have hM := N29_2.measurable_pullAdd_chartFamily (Ω:=Unit) (U:=U) (V:=N.middle.inside)
    (fun _=>f) (fun _=>g) (fun _=>hdiff) (fun _=>hinj)
    (fun _=> (hFit.mono_left hK).mono_right hVU) (fun _ _=>measurable_const)
    (fun _=>hG) (fun _ _=>measurable_const)
  have hFld : AEMeasurable (fun x : ExitPair U => (o.fromExit N p s x).2) L := by
    refine (hM.comp (measurable_snd.prodMk (measurable_const : Measurable fun _ : ExitPair U=>()))).aemeasurable.congr ?_
    filter_upwards [hGood] with x hx
    exact (fromExit_field_absolute hx.2.2.2.2.1 p o N).symm
  exact hPath.prodMk hFld

end IGBlueprint.Lib.N25_6
