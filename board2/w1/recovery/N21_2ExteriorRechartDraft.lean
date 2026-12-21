import IGBlueprint.Lib.N21_2AssemblyExterior

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_3 LQGMetric

theorem points_punctured_disk : points punctured=(puncDisc:Set ℂ) := by
  change interior (D \ {0})=_
  rw [(RadGen.isOpen_D.sdiff isClosed_singleton).interior_eq]
  rfl

/-- A whole-plane field whose exterior is an absolute disk pullback
has that very disk field as its punctured reciprocal rechart. -/
theorem exterior_rechart_eq (p : Seed) (hp : p.good) {e : PlaneRay} (he : e.generated)
    (s : ℝ) (g : PlaneField) (h : DiskField)
    (hExt : reduceField p.r (restrictField (physicalExterior e s) g)=
      reduceField p.r (pullAdd (physicalExterior e s) (e.jCoord s) (e.chartTerm p s) h)) :
    e.rechart p s (reduceField p.r g)=reduceField p.r (restrictField punctured h) := by
  let V := physicalExterior e s
  have hV : points V=e.exterior s := points_physicalExterior he s
  have hf := ((he s).2.2.2 s le_rfl).2.1.1
  let f := chart (e.inv s)
  let b := e.chartTerm p s
  have hfc := isConformalBijection_chart hf
  have hfd : DifferentiableOn ℂ f (points punctured) := by
    rw [points_punctured_disk];exact hfc.1
  have hfi : InjOn f (points punctured) := by
    rw [points_punctured_disk];exact hfc.2.injOn
  have hfm : MapsTo f (points punctured) (points V) := by
    rw [points_punctured_disk,hV];exact fun z hz=>chart_mem_exterior hf hz
  have hQ := (extLog_Q_spec hf).1.continuousOn
  have hL := (extLog_L_spec hf).1.continuousOn
  have hb : ContinuousOn b (points V) := by
    rw [hV]
    unfold b PlaneRay.chartTerm
    exact ((((Complex.continuous_im.comp_continuousOn hQ).const_mul p.a).sub ((Complex.continuous_im.comp_continuousOn hL).const_mul p.σ)).add
      ((Complex.continuous_re.comp_continuousOn hQ).const_mul p.b)).add_const _ |>.sub continuousOn_const
  have hcf : ContinuousOn (fun z=>-b (f z)) (points punctured) := (hb.comp hfd.continuousOn hfm).neg
  have htop : MapsTo f (points punctured) (points (⊤ : Window)) := fun _ _=>trivial
  have hJd : DifferentiableOn ℂ (e.jCoord s) (points V) := by rw [hV];exact differentiableOn_jCoord hf
  have hJi : InjOn (e.jCoord s) (points V) := by
    intro z hz w hw hzw
    rw [hV] at hz hw
    rw [← chart_jCoord hf hz,← chart_jCoord hf hw,hzw]
  have hJm : MapsTo (e.jCoord s) (points V) (points dWin) := by
    intro z hz
    rw [hV] at hz
    rw [N21_1Pair.points_diskWin]
    exact (jCoord_mem hf hz).1
  have hP (k : PlaneField) : pullAdd punctured f (fun z=>-b (f z)) k=
      pullAdd punctured f (fun z=>-b (f z)) (restrictField V k) := by
    rw [← pullAdd_id_restrict (U:=⊤) (V:=V) le_top,
      N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _) (show MapsTo id (points V) (points (⊤:Window)) from fun _ _=>trivial) continuousOn_const
        hfd hfi hfm hcf]
    apply N4_6FieldRead.pullAdd_congr_on
    · intro z hz;rfl
    · intro z hz;simp
  have hInverse : pullAdd punctured f (fun z=>-b (f z)) (pullAdd V (e.jCoord s) b h)=restrictField punctured h := by
    rw [N4_6FieldCompose.pullAdd_comp hJd hJi hJm hb hfd hfi hfm hcf,← pullAdd_id_restrict (U:=dWin) (V:=punctured) (by
      change points punctured⊆points dWin
      rw [points_punctured_disk,N21_1Pair.points_diskWin]
      exact fun _ hz=>hz.1)]
    apply N4_6FieldRead.pullAdd_congr_on
    · intro z hz
      rw [points_punctured_disk] at hz
      exact jCoord_chart hf hz
    · intro z hz;simp
  have hrep := rep_reduce_window (seed_r_pos hp) mass_entrancePlaneAnchor g
  unfold PlaneRay.rechart ModField.inChart
  change reduceField p.r (pullAdd punctured f (fun z=>-b (f z)) (reduceField p.r g).rep)=_
  rw [hrep,anchorField,pullAdd_shift_window hfd hfi htop hcf]
  have h1 : reduceField p.r (shift (pullAdd punctured f (fun z=>-b (f z)) g) ((-⌊g (unitTest ⊤)/p.r⌋:ℤ)*p.r))=
      reduceField p.r (pullAdd punctured f (fun z=>-b (f z)) g) :=
    (Quot.sound (show fieldCongr p.r _ _ from ⟨_,rfl⟩)).symm
  rw [h1,hP g]
  obtain ⟨j,hj⟩ := reduce_eq_iff_window.mp hExt
  rw [← hInverse,show pullAdd V (e.jCoord s) b h=shift (restrictField V g) (j*p.r) from hj,
    pullAdd_shift_window hfd hfi hfm hcf]
  exact Quot.sound ⟨j,rfl⟩

end IGBlueprint.Lib.N21_2
