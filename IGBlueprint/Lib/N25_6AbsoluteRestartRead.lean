import IGBlueprint.Lib.N21_2StopLiftRead
import IGBlueprint.Lib.N21_2AssemblyStep
import IGBlueprint.Lib.N22_1LiftTransport

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N21_2

/-- The selected real lift at a stop, restricted to its actual
physical exterior, is precisely the unreduced normalized radial
restart field transported into the plane. This strengthens the
quotient equality already used in the entrance assembly. -/
theorem selected_stop_physical (p : Seed) (hp : p.good)
    (x : EntranceSample) (n : ℕ) (s : ℝ) (hs : s=-(n:ℝ))
    (T : ℝ≥0) (e : PlaneRay) (heq : e=(sequenceCut n x.1).1)
    (he : e.generated)
    (hExt : reduceField p.r (restrictField (physicalExterior e s) x.2)=
      reduceField p.r (physicalAt p s (physicalExterior e s) (sequenceCut n x.1))) :
    restrictField (physicalExterior e (s+T)) (stopAbsoluteLift p n (s+T) x)=
      pullAdd (physicalExterior e (s+T)) (e.jCoord (s+T)) (e.chartTerm p (s+T))
        (shift ((e.inward s).rechart p.a p.σ p.b T (x.1 n).2)
          (normalHeight p ((e.inward s).W T))) := by
  subst s
  subst e
  let e := (sequenceCut n x.1).1
  let s : ℝ := -(n:ℝ)
  let V := physicalExterior e (s+T)
  have hV := points_physicalExterior he (s+T)
  have hle : V≤physicalExterior e s := physicalExterior_antitone he (by linarith [T.2])
  have hRaw := (cutAbsoluteLift_restrict p hp n x he hExt).2
  change restrictField (physicalExterior e s) (cutAbsoluteLift p n x)=
    pullAdd (physicalExterior e s) (e.jCoord s) (e.chartTerm p s) (x.1 n).2 at hRaw
  have hRest := congrArg (restrictField V) hRaw
  rw [restrictField_trans hle le_top,exterior_pull_restrict he p s hle
    (le_of_eq (points_physicalExterior he s))] at hRest
  have hT : (s+(T:ℝ)+(n:ℝ)).toNNReal=T := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (by dsimp [s];linarith [T.2])]
    dsimp [s]
    ring
  change restrictField V (stopAbsoluteLift p n (s+T) x)=_
  unfold stopAbsoluteLift
  change restrictField V (shift (cutAbsoluteLift p n x)
    (normalHeight p ((e.inward s).W (s+(T:ℝ)+(n:ℝ)).toNNReal)))=_
  rw [hT,restrict_shift le_top,hRest,←exterior_pull_step he p s T V (le_of_eq hV),
    exterior_pull_shift he p (s+T) V (le_of_eq hV)]

/-- The real field can be read back on the punctured disk without
taking another quotient, whenever its physical exterior is the actual
raw radial pullback. -/
theorem raw_exterior_rechart (p : Seed) {e : PlaneRay} (he : e.generated)
    (s : ℝ) (g : PlaneField) (h : DiskField)
    (hExt : restrictField (physicalExterior e s) g=
      pullAdd (physicalExterior e s) (e.jCoord s) (e.chartTerm p s) h) :
    pullAdd punctured (localCoord (e.inv s))
      (fun z=>-e.chartTerm p s (localCoord (e.inv s) z)) g=restrictField punctured h := by
  let V := physicalExterior e s
  have hV : points V=e.exterior s := points_physicalExterior he s
  have hf := ((he s).2.2.2 s le_rfl).2.1.1
  let f := N21_3.chart (e.inv s)
  let b := e.chartTerm p s
  have hfc := N21_3.isConformalBijection_chart hf
  have hfd : DifferentiableOn ℂ f (points punctured) := by
    rw [points_punctured_disk];exact hfc.1
  have hfi : InjOn f (points punctured) := by
    rw [points_punctured_disk];exact hfc.2.injOn
  have hfm : MapsTo f (points punctured) (points V) := by
    rw [points_punctured_disk,hV];exact fun z hz=>N21_3.chart_mem_exterior hf hz
  have hb : ContinuousOn b (points V) := by
    have hQ := (N21_3.extLog_Q_spec hf).1.continuousOn
    have hL := (N21_3.extLog_L_spec hf).1.continuousOn
    rw [hV]
    unfold b PlaneRay.chartTerm
    exact ((((Complex.continuous_im.comp_continuousOn hQ).const_mul p.a).sub ((Complex.continuous_im.comp_continuousOn hL).const_mul p.σ)).add
      ((Complex.continuous_re.comp_continuousOn hQ).const_mul p.b)).add_const _ |>.sub continuousOn_const
  have hcf : ContinuousOn (fun z=>-b (f z)) (points punctured) := (hb.comp hfd.continuousOn hfm).neg
  have hJd : DifferentiableOn ℂ (e.jCoord s) (points V) := by rw [hV];exact N21_3.differentiableOn_jCoord hf
  have hJi : InjOn (e.jCoord s) (points V) := by
    intro z hz w hw hzw
    rw [hV] at hz hw
    rw [← N21_3.chart_jCoord hf hz,← N21_3.chart_jCoord hf hw,hzw]
  have hJm : MapsTo (e.jCoord s) (points V) (points dWin) := by
    rw [hV,N21_1Pair.points_diskWin]
    exact fun z hz=>(N21_3.jCoord_mem hf hz).1
  have hsub : punctured≤dWin := by
    change points punctured⊆points dWin
    rw [points_punctured_disk,N21_1Pair.points_diskWin]
    exact fun _ hz=>hz.1
  change pullAdd punctured f (fun z=>-b (f z)) g=_
  calc
    _ = pullAdd punctured f (fun z=>-b (f z)) (restrictField V g) := by
      rw [←pullAdd_id_restrict (U:=⊤) (V:=V) le_top,
        N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _)
          (show MapsTo id (points V) (points (⊤:Window)) from fun _ _=>trivial)
          continuousOn_const hfd hfi hfm hcf]
      apply N4_6FieldRead.pullAdd_congr_on
      · intro z hz;rfl
      · intro z hz;simp
    _ = _ := by
      rw [hExt,N4_6FieldCompose.pullAdd_comp hJd hJi hJm hb hfd hfi hfm hcf,
        ←pullAdd_id_restrict hsub]
      apply N4_6FieldRead.pullAdd_congr_on
      · intro z hz
        rw [points_punctured_disk] at hz
        exact N21_3.jCoord_chart hf hz
      · intro z hz;simp

end IGBlueprint.Lib.N25_6
