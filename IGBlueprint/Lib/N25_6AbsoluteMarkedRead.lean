import IGBlueprint.Lib.N25_6RawMarkedKernel
import IGBlueprint.Lib.N22_1AnchorSampler
import IGBlueprint.Lib.N21_2ExteriorRechart

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N21_2 N21_3 N22_1 LQGMetric

/-- Actual raw disk field, with the original lifted plane bank retained. -/
def rawDiskField (p : Seed) (e : PlaneRay) (s : ℝ) (F : PlaneField) : Fld punctured :=
  pullAdd punctured (localCoord (e.inv s))
    (fun z=>-e.chartTerm p s (localCoord (e.inv s) z)) F

def absoluteDiskRead (p : Seed) (s : ℝ) (x : PlaneRay×PlaneField) : RawDiskPair :=
  (turnRadial (-(x.1.index s:ℝ)*fullTurn) (x.1.inward s),rawDiskField p x.1 s x.2)

theorem rawDiskField_shift (p : Seed) {e : PlaneRay} (he : e.generated) (s : ℝ)
    (F : PlaneField) (c : ℝ) :
    rawDiskField p e s (shift F c)=shift (rawDiskField p e s F) c := by
  let f := localCoord (e.inv s)
  let b := fun z=>-e.chartTerm p s (f z)
  have hf := ((he s).2.2.2 s le_rfl).2.1.1
  have hconf := isConformalBijection_chart hf
  have hd : DifferentiableOn ℂ f (points punctured) := by
    rw [points_punctured_disk];exact hconf.1
  have hi : InjOn f (points punctured) := by
    rw [points_punctured_disk];exact hconf.2.injOn
  have hfm : MapsTo f (points punctured) (e.exterior s) := by
    rw [points_punctured_disk];exact fun z hz=>chart_mem_exterior hf hz
  have hb : ContinuousOn (e.chartTerm p s) (e.exterior s) := by
    have hQ := (extLog_Q_spec hf).1.continuousOn
    have hL := (extLog_L_spec hf).1.continuousOn
    unfold PlaneRay.chartTerm
    exact ((((Complex.continuous_im.comp_continuousOn hQ).const_mul p.a).sub ((Complex.continuous_im.comp_continuousOn hL).const_mul p.σ)).add
      ((Complex.continuous_re.comp_continuousOn hQ).const_mul p.b)).add_const _ |>.sub continuousOn_const
  exact pullAdd_shift_window (U:=⊤) hd hi (fun _ _=>by simp [points]) ((hb.comp hd.continuousOn hfm).neg) F c

/-- The raw marked turn on the true source is the literal absolute
disk field read of that source. All normalization integers cancel
exactly, including any difference between the anchor and stop. -/
theorem absoluteDiskRead_anchored (p : Seed) {e : PlaneRay} (hc : e∈N20_0.planeCont)
    (he : e.generated) (a : ℝ) (i : ℤ) (t : ℝ) (F : PlaneField) :
    let r := anchoredRay a i e
    let M := (t,r.absolute t)
    absoluteDiskRead p t (r,shift F (((i-e.index a:ℤ):ℝ)*p.r)) =
      rawMarkedTurn p (M,(e.inward t,rawDiskField p e t (shift F (-((e.index t:ℝ))*p.r)))) := by
  intro r M
  have hread := marked_read_inverse p hc a i t
  have hI : historyIndex M=e.index t+i-e.index a := hread.2
  have hridx : r.index t=historyIndex M := by
    dsimp [r]
    rw [anchoredRay,liftRay_index,hI]
    omega
  have hin : r.inward t=e.inward t := liftRay_inward e _ _
  change (turnRadial (-(r.index t:ℝ)*fullTurn) (r.inward t),
      rawDiskField p r t (shift F (((i-e.index a:ℤ):ℝ)*p.r)))=_
  unfold rawMarkedTurn
  rw [hridx,hin]
  refine Prod.ext rfl ?_
  change rawDiskField p e t (shift F (((i-e.index a:ℤ):ℝ)*p.r))=
    shift (rawDiskField p e t (shift F (-((e.index t:ℝ))*p.r))) ((historyIndex M:ℝ)*p.r)
  rw [rawDiskField_shift p he,rawDiskField_shift p he,shift_shift_window,hI]
  congr 1
  push_cast
  ring

/-- The explicit turned radial read stays in the continuous
path code on every continuous absolute plane ray. -/
theorem absoluteDiskRead_cont (p : Seed) (s : ℝ) (x : PlaneRay×PlaneField)
    (hc : x.1∈N20_0.planeCont) :
    Continuous (absoluteDiskRead p s x).1.W ∧
      ∀ i,Continuous ((absoluteDiskRead p s x).1.V i) := by
  let r := x.1.inward s
  have hU : Continuous r.W := by
    unfold r PlaneRay.inward
    exact continuous_const.sub ((hc.1.1.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
  have hX : Continuous (fun t : ℝ≥0=>x.1.X (s+t)) := hc.2.comp (continuous_const.add NNReal.continuous_coe)
  let c := -(x.1.index s:ℝ)*fullTurn
  change Continuous (turnRadial c r).W ∧ ∀ i,Continuous ((turnRadial c r).V i)
  refine ⟨hU.add continuous_const,?_⟩
  intro i
  by_cases hi : i=0
  · subst i
    change Continuous (fun t : ℝ≥0=>r.W t-x.1.X (s+t)+c)
    exact (hU.sub hX).add continuous_const
  · simpa [turnRadial,N20_1R.Sh,PlaneRay.inward,r,hi] using
      (continuous_const : Continuous (fun _ : ℝ≥0=>(0:ℝ)))

end IGBlueprint.Lib.N25_6
