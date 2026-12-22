import IGBlueprint.Lib.N25_6AbsoluteMarkedRead
import IGBlueprint.Lib.N25_6FieldTransport
import IGBlueprint.Lib.N25_6ExitClip
import IGBlueprint.Lib.N25_6OpeningFirstHit
import IGBlueprint.Lib.N22_1GroundClip

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N21_2 N21_3 N22_1 LQGMetric SupercriticalConformalCovariance

/-- A compact window read on the full raw punctured disk restart. -/
def rawWindowRead (o : Opening) (N : Nest) (q b : ℝ) (x : RawDiskPair) :=
  (o.toEdge N x.1,pullAdd N.middle.inside o.f (o.windowTerm N q b) x.2)

theorem rawWindowRead_eq {p : Seed} {o : Opening} {N : Nest} (hu : o.usable N)
    {e : PlaneRay} (he : e.generated) (s : ℝ) (g : PlaneField) :
    o.fromExit N p s (e,g)=rawWindowRead o N p.q p.b (absoluteDiskRead p s (e,g)) := by
  let K := closure (points N.outer.inside)
  have hN := hu.2.1
  have hz : 0<o.z.im := by linarith [hu.1.2.1,hu.1.2.2.1]
  have hMK : points N.middle.inside⊆K :=
    (N4_1.middle_subset_outer hN).trans subset_closure
  have hf : IsConformalBijection o.f H D := by
    have h : IsConformalBijection o.f H (points dWin) :=
      N29_1.opening_full_disk o.a.w 0 0 o.z o.R o.x hz
    rwa [show points dWin=D from Metric.isOpen_ball.interior_eq] at h
  have hfd := hf.1.mono (fun _ h=>N4_1.inside_le_hWin hN.2.1 h)
  have hfi := hf.2.injOn.mono (fun _ h=>N4_1.inside_le_hWin hN.2.1 h)
  have hfm : MapsTo o.f (points N.middle.inside) (points punctured) := by
    intro z hz
    rw [points_punctured_disk]
    exact ⟨hf.2.mapsTo (N4_1.inside_le_hWin hN.2.1 hz),
      ((opening_sameBranch_specs o N hu).1.2.2 z (hMK hz)).1⟩
  let f := localCoord (e.inv s)
  let a := fun z=>-e.chartTerm p s (f z)
  have hInv := ((he s).2.2.2 s le_rfl).2.1.1
  have hConf := isConformalBijection_chart hInv
  have hcd : DifferentiableOn ℂ f (points punctured) := by
    rw [points_punctured_disk];exact hConf.1
  have hci : InjOn f (points punctured) := by
    rw [points_punctured_disk];exact hConf.2.injOn
  have hce : MapsTo f (points punctured) (e.exterior s) := by
    rw [points_punctured_disk];exact fun z hz=>chart_mem_exterior hInv hz
  have ha : ContinuousOn a (points punctured) := by
    have hQ := (extLog_Q_spec hInv).1.continuousOn
    have hL := (extLog_L_spec hInv).1.continuousOn
    have hb : ContinuousOn (e.chartTerm p s) (e.exterior s) := by
      unfold PlaneRay.chartTerm
      exact ((((Complex.continuous_im.comp_continuousOn hQ).const_mul p.a).sub ((Complex.continuous_im.comp_continuousOn hL).const_mul p.σ)).add
        ((Complex.continuous_re.comp_continuousOn hQ).const_mul p.b)).add_const _ |>.sub continuousOn_const
    exact (hb.comp hcd.continuousOn hce).neg
  have hb := (continuousOn_windowTerm o N hu p.q p.b).mono hMK
  refine Prod.ext ?_ ?_
  · have htip := turnRadial_tip_eq (e.inward s) (-e.index s)
    have hturn : -(e.index s:ℝ)*fullTurn=2*π*(-e.index s:ℤ) := by
      unfold fullTurn
      push_cast
      ring
    change o.toEdge N (e.inward s)=o.toEdge N (turnRadial (-(e.index s:ℝ)*fullTurn) (e.inward s))
    unfold Opening.toEdge Opening.exitClock
    rw [hturn,htip]
  · change pullAdd N.middle.inside (f∘o.f)
      (fun z=>o.windowTerm N p.q p.b z-e.chartTerm p s (f (o.f z))) g =
      pullAdd N.middle.inside o.f (o.windowTerm N p.q p.b)
        (pullAdd punctured f a g)
    rw [N4_6FieldCompose.pullAdd_comp hcd hci (fun _ _=>by trivial) ha hfd hfi hfm hb (h:=g)]
    apply N4_6FieldRead.pullAdd_congr_on
    · intro z hz;rfl
    · intro z hz;dsimp [a];ring

/-- A genuine disk law read at calibration zero is exactly the same
compact read after restricting it to the punctured disk. -/
theorem toWindow_eq_raw {p : Seed} (o : Opening) (N : Nest) (hu : o.usable N)
    (hcal : o.calibration p.q p.b p.C=0) (x : DiskPair) :
    o.toWindow N p.q p.b p.C x=rawWindowRead o N p.q p.b (x.1,restrictField punctured x.2) := by
  have hz : 0<o.z.im := by linarith [hu.1.2.1,hu.1.2.2.1]
  have hf : IsConformalBijection o.f H D := by
    have h : IsConformalBijection o.f H (points dWin) :=
      N29_1.opening_full_disk o.a.w 0 0 o.z o.R o.x hz
    rwa [show points dWin=D from Metric.isOpen_ball.interior_eq] at h
  have hN := hu.2.1
  have hMK : points N.middle.inside⊆closure (points N.outer.inside) :=
    (N4_1.middle_subset_outer hN).trans subset_closure
  have hfd := hf.1.mono (fun _ h=>N4_1.inside_le_hWin hN.2.1 h)
  have hfi := hf.2.injOn.mono (fun _ h=>N4_1.inside_le_hWin hN.2.1 h)
  have hfm : MapsTo o.f (points N.middle.inside) (points punctured) := by
    intro z hz
    rw [points_punctured_disk]
    exact ⟨hf.2.mapsTo (N4_1.inside_le_hWin hN.2.1 hz),
      ((opening_sameBranch_specs o N hu).1.2.2 z (hMK hz)).1⟩
  have hsub : punctured≤dWin := by
    change points punctured⊆points dWin
    rw [points_punctured_disk,N21_1Pair.points_diskWin]
    exact fun _ hz=>hz.1
  refine Prod.ext rfl ?_
  unfold Opening.toWindow rawWindowRead
  simp only [hcal,sub_zero]
  exact pullAdd_source_restrict hsub hfd hfi hfm
    ((continuousOn_windowTerm o N hu p.q p.b).mono hMK) x.2

/-- If the actual compact tube fits in the proper exit window, its
first-edge observation finishes strictly before the compact exit.
The clipped physical field and curve read therefore equal the full
radial restart read at the actual marked cut. -/
theorem fromExit_clip_eq_raw {p : Seed} {o : Opening} {N : Nest} (hu : o.usable N)
    {e : PlaneRay} (he : e.generated) {V : Window} {s : ℝ}
    (hs : s≤e.exitTime V) (hExit : e.η (e.exitTime V)∉points V)
    (hMap : MapsTo (localCoord (e.inv s)∘o.f)
      (closure (points N.outer.inside)) (points V))
    (hrc : Continuous (e.inward s).tip)
    (hrD : ∀ t,(e.inward s).tip t∈closure D)
    (hr0 : (e.inward s).tip 0=o.f 0)
    (hrEnd : Tendsto (e.inward s).tip atTop (𝓝 0)) (g : PlaneField) :
    o.fromExit N p s (e.exitRay V,g)=
      rawWindowRead o N p.q p.b (absoluteDiskRead p s (e,g)) := by
  let T := o.exitClock N (e.inward s)
  have hz : 0<o.z.im := by linarith [hu.1.2.1,hu.1.2.2.1]
  obtain ⟨hT0,hHit,hPrev,hTube⟩ := opening_first_hit o N hu.2.1 hz hu.2.2 (e.inward s)
    hrc hrD hr0 hrEnd
  change pt (o.inv ((e.inward s).tip T))∈N.inner.edge.trace at hHit
  have hK : closure (points N.inner.inside)⊆closure (points N.outer.inside) :=
    closure_mono (N4_1.inner_subset_outer hu.2.1)
  have hStay (u : ℝ≥0) (huT : u≤T) : e.η (s+u)∈points V := by
    obtain ⟨hU,hf⟩ := hTube u huT
    have hstep := ((he (s+u)).2.2.2 s (by linarith [u.2])).2.2.2 u le_rfl
    have hread : localCoord (e.inv s) ((e.inward s).tip u)=e.η (s+u) :=
      congrArg value hstep.2.1
    have h := hMap (hK hU)
    change localCoord (e.inv s) (o.f (o.inv ((e.inward s).tip u)))∈points V at h
    rwa [hf,hread] at h
  have hBefore := tube_before_exit hs hExit hStay
  have hEdge := exitClock_clip o N hBefore.le hHit hPrev
  have htr : (e.exitRay V).trace s=e.trace s := by
    change (e.absolute (e.exitTime V)).trace s=_
    rw [trace_absolute,min_eq_right hs]
  have hi : (e.exitRay V).inv s=e.inv s := by unfold PlaneRay.inv;rw [htr]
  have hJ : (e.exitRay V).jCoord s=e.jCoord s := by unfold PlaneRay.jCoord PlaneRay.j;rw [hi]
  have hExt : (e.exitRay V).exterior s=e.exterior s := by
    change (e.absolute (e.exitTime V)).exterior s=_
    rw [exterior_absolute,min_eq_right hs]
  have hlog : (e.exitRay V).extLog s=e.extLog s := by unfold PlaneRay.extLog;rw [hExt]
  have hChart : (e.exitRay V).chartTerm p s=e.chartTerm p s := by
    funext z
    simp only [PlaneRay.chartTerm,hlog,hJ]
  have hEq : o.fromExit N p s (e.exitRay V,g)=o.fromExit N p s (e,g) := by
    unfold Opening.fromExit
    simp only [Prod.fst,Prod.snd,hi,hChart,hEdge.2.2]
  rw [hEq,rawWindowRead_eq hu he]

end IGBlueprint.Lib.N25_6
