import IGBlueprint.Lib.N22_1CanonicalGapVersion
import IGBlueprint.Lib.N22_1ExitRead

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 OneRad QuantumZipper.RS

/-- A total continuous gap continuation from a stopped ray and an
independent continuous-path future sample. -/
def canonicalExtendedGap (p : Seed) (V : Window) (e : PlaneRay) (w : CPath) (t : ℝ) :=
  let R := planeContinuous e
  let T := R.exitTime V
  extendedGap R T (canonicalGapVersion p.q p.ρ p.μ (R.X T,w)) t

theorem continuous_canonicalExtendedGap (p : Seed) (hp : p.good) (V : Window) (e : PlaneRay) (w : CPath) :
    Continuous (canonicalExtendedGap p V e w) :=
  continuous_extendedGap (planeContinuous_cont e).2 (continuous_canonicalGapVersion hp.2 _)
    (canonicalGapVersion_zero hp.2 _)

attribute [local irreducible] canonicalGapVersion

theorem measurable_canonicalExtendedGap (p : Seed) (hp : p.good) (V : Window) (t : ℝ) :
    Measurable (fun z : PlaneRay×CPath=>canonicalExtendedGap p V z.1 z.2 t) := by
  let R (e : PlaneRay) := planeContinuous e
  let T (e : PlaneRay) := (R e).exitTime V
  let Z (e : PlaneRay) := (R e).X (T e)
  have hR : Measurable R := measurable_planeContinuous
  have hT : Measurable T := measurable_exitTime_version V
  have hZ : Measurable Z := (measurable_planeEval hR (fun _=>planeContinuous_cont _) hT).2.1
  have hM : Measurable (fun e : PlaneRay=>(R e).X t) :=
    (measurable_planeEval hR (fun _=>planeContinuous_cont _) (measurable_const : Measurable (fun _ : PlaneRay=>t))).2.1
  have hm : Measurable (fun z : PlaneRay×CPath=>((Z z.1,z.2),(t-T z.1).toNNReal)) :=
    ((hZ.comp measurable_fst).prodMk measurable_snd).prodMk
      ((measurable_const.sub (hT.comp measurable_fst)).real_toNNReal)
  have hGap : Measurable (fun z : PlaneRay×CPath=>canonicalGapVersion p.q p.ρ p.μ (Z z.1,z.2) (t-T z.1).toNNReal) :=
    (measurable_canonicalGapVersion_eval (μ:=p.μ) hp.1 hp.2).comp hm
  unfold canonicalExtendedGap extendedGap
  exact Measurable.ite (measurableSet_le measurable_const (hT.comp measurable_fst)) (hM.comp measurable_fst) hGap

end IGBlueprint.Lib.N22_1
