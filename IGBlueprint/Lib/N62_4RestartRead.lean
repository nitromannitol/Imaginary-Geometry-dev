import IGBlueprint.Lib.N62_4LandingCode
import IGBlueprint.Lib.N4_6RestartActual
import IGBlueprint.Lib.N42_1WordReads

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N62_4
open InteractingSLE LocalExt N42_1WordReads N2_3 N4_6 N2_3KK

/-- The stopped driver history needs no force labels for its field chart. -/
def driverHist (a : Stage) (t : ℝ≥0) : DrivingHist 0 0 :=
  (t,fun q=>(StageLaw.reg a.W (min (q:ℝ≥0) t),fun _=>0,fun _=>0))

theorem measurable_driverHist : Measurable fun p : Stage × ℝ≥0=>driverHist p.1 p.2 := by
  unfold driverHist
  exact (WithTop.measurable_coe.comp measurable_snd).prodMk (measurable_pi_iff.2 fun q=>
    (measurable_Wtime.comp (measurable_fst.prodMk (measurable_const.min measurable_snd))).prodMk measurable_const)

/-- The measurable active-field read at a variable time. -/
def activeCode (k : ℝ) (a : Stage) (h : HField) (t : ℝ≥0) : HField :=
  restartField k (h,driverHist a t)

theorem measurable_activeCode (k : ℝ) : Measurable fun p : (Stage × ℝ≥0) × HField=>activeCode k p.1.1 p.2 p.1.2 :=
  (measurable_restartField k).comp (measurable_snd.prodMk (measurable_driverHist.comp measurable_fst))

/-- The arbitrary force labels in a recorded history do not change its
active field, since the chart depends only on the frozen driver. -/
theorem activeCode_eq {k : ℝ} {a : Stage} {h : HField} {t : ℝ≥0}
    (hc : Continuous a.W) (h0 : a.W 0=0) : activeCode k a h t=a.active k h t := by
  let K := driverHist a t
  have hK : histDrv K=fun r=>a.W (min r t) := by
    funext r
    exact histDrv_eq_of_continuousOn hc.continuousOn (fun q=>by simp [K,driverHist,StageLaw.reg_eq hc]) h0 r
  have ht : histTime K=t := rfl
  have hFc : Continuous a.toDrive.realDriver := hc.comp continuous_real_toNNReal
  have hF0 : a.toDrive.realDriver 0=0 := by simpa [Drive.realDriver] using h0
  rw [N37_3.active_eq _ hFc hF0]
  unfold activeCode restartField
  congr 1
  unfold histChart N37_3.lchart
  rw [show histTime (driverHist a t)=t from rfl,show histDrv (driverHist a t)=_ from hK]
  have hfc : Continuous (fun s : ℝ=>a.W (min s.toNNReal t)) :=
    hc.comp (continuous_real_toNNReal.min continuous_const)
  apply LocalExt.id_loewner_congr hfc.continuousOn hFc.continuousOn t.coe_nonneg (by linarith : (t:ℝ)<(t:ℝ)+1)
  intro s hs
  change a.W (min s.toNNReal t)=a.W s.toNNReal
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)]

/-- A Borel restart curve is read directly from the shifted frozen driver. -/
def futureDrive (a : Stage) (t : ℝ≥0) : Drive :=
  ⟨fun u=>StageLaw.reg a.W (t+u)-StageLaw.reg a.W t,fun _ _ _=>0,a.life-t⟩

def futureStage (a : Stage) (t : ℝ≥0) : Stage := ⟨futureDrive a t,StageLaw.ctrace (futureDrive a t)⟩

theorem measurable_futureStage : Measurable fun p : Stage × ℝ≥0=>futureStage p.1 p.2 := by
  have hW : Measurable fun p : Stage × ℝ≥0=>(futureDrive p.1 p.2).W := by
    apply measurable_pi_iff.2
    intro u
    exact (measurable_Wtime.comp (measurable_fst.prodMk (measurable_snd.add_const u))).sub measurable_Wtime
  have hl : Measurable fun p : Stage × ℝ≥0=>(futureDrive p.1 p.2).life :=
    (PathMeasurable.measurable_life.comp measurable_fst).sub (measurable_coe_nnreal_ennreal.comp measurable_snd)
  have hDc : ∀ p : Stage × ℝ≥0,Continuous (futureDrive p.1 p.2).W := fun p=>
    ((StageLaw.continuous_reg p.1.W).comp (continuous_const.add continuous_id)).sub continuous_const
  have hDm : Measurable fun p : Stage × ℝ≥0=>futureDrive p.1 p.2 := by
    apply StageLaw.measurable_of_comap
    refine hW.prodMk (measurable_const.prodMk (hl.prodMk ?_))
    convert measurable_const (a:=true) using 1
    funext p
    exact decide_eq_true ⟨hDc p,fun _ _=>continuous_const⟩
  apply StageLaw.measurable_of_comap
  refine hDm.prodMk ((measurable_ctrace_comp hW hl).prodMk ?_)
  convert measurable_const (a:=true) using 1
  funext p
  exact decide_eq_true (StageLaw.continuous_creg _)

def futureCode (a : Stage) (t : ℝ≥0) := Curve.ofRaw (PathMeasurable.raw (futureStage a t))

theorem measurable_futureCode : Measurable fun p : Stage × ℝ≥0=>futureCode p.1 p.2 :=
  PathMeasurable.measurable_path'.comp measurable_futureStage

/-- The explicitly read stage is generating when the actual generated
restart has exactly its driver and lifetime. -/
theorem futureStage_gen {a b : Stage} {t : ℝ≥0} (hc : Continuous a.W) (hb : b.generated)
    (hW : b.W=fun u=>a.W (t+u)-a.W t) (hl : b.life=a.life-t)
    (hη : b.η=StageLaw.ctrace b.toDrive) : futureStage a t∈N4_6Gen.Gen := by
  let d := futureStage a t
  have hW' : d.W=b.W := by simp [d,futureStage,futureDrive,StageLaw.reg_eq hc,hW]
  have hl' : d.life=b.life := hl.symm
  have hη' : d.η=b.η := by
    rw [hη]
    change StageLaw.ctrace d.toDrive=StageLaw.ctrace b.toDrive
    simp only [StageLaw.ctrace,hW',hl']
  have hd : d.generated := by
    unfold Stage.generated
    rw [hW',hl',hη']
    exact hb
  have hdc : Continuous d.W := ((StageLaw.continuous_reg a.W).comp (continuous_const.add continuous_id)).sub continuous_const
  have hd0 : d.W 0=0 := by simp [d,futureStage,futureDrive]
  exact ⟨⟨⟨hdc,fun _ _=>continuous_const,StageLaw.continuous_creg _⟩,hd0,
    PathMeasurable.good_of_generated hd⟩,hd.1,rfl⟩

/-- The Borel curve read equals the actual generated restart. -/
theorem futureCode_eq {a b : Stage} {t : ℝ≥0} (hc : Continuous a.W) (hb : b.generated)
    (hW : b.W=fun u=>a.W (t+u)-a.W t) (hl : b.life=a.life-t)
    (hη : b.η=StageLaw.ctrace b.toDrive) : futureCode a t=b.path := by
  let d := futureStage a t
  have hW' : d.W=b.W := by simp [d,futureStage,futureDrive,StageLaw.reg_eq hc,hW]
  have hl' : d.life=b.life := hl.symm
  have hη' : d.η=b.η := by
    rw [hη]
    change StageLaw.ctrace d.toDrive=StageLaw.ctrace b.toDrive
    simp only [StageLaw.ctrace,hW',hl']
  have hd := N4_6Gen.generated_of_mem (futureStage_gen hc hb hW hl hη)
  change Curve.ofRaw (PathMeasurable.raw d)=b.path
  rw [←PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hd)]
  unfold Stage.path Stage.fromTime Stage.endPoint
  rw [hl',hη']

end IGBlueprint.Lib.N62_4
