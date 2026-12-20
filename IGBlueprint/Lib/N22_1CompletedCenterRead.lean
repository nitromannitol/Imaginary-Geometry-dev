import IGBlueprint.Lib.N22_1ExtendAngles
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N20_0Noise

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 QuantumZipper.RS RadTransfer

/-- Complete the center of a stopped ray with a single bilateral noise
sample. This choice is the same at every deterministic early cut. -/
def completedAbsoluteCenter (p : Seed) (V : Window) (e : PlaneRay) (w : CPath×CPath) (t : ℝ) :=
  extendedCenter p (planeContinuous e) ((planeContinuous e).exitTime V) (fun u=>bilateralNoise u w) t

theorem continuous_completedAbsoluteCenter (p : Seed) (V : Window) (e : PlaneRay) (w : CPath×CPath) :
    Continuous (completedAbsoluteCenter p V e w) :=
  continuous_extendedCenter p (planeContinuous_cont e).1.1 (planeContinuous_cont e).2 _
    (continuous_bilateralNoise w)

theorem measurable_completedAbsoluteCenter (p : Seed) (V : Window) (t : ℝ) :
    Measurable (fun z : PlaneRay×(CPath×CPath)=>completedAbsoluteCenter p V z.1 z.2 t) := by
  let R (z : PlaneRay×(CPath×CPath)) := planeContinuous z.1
  have hR : Measurable R := measurable_planeContinuous.comp measurable_fst
  let τ (z : PlaneRay×(CPath×CPath)) := min t ((planeContinuous z.1).exitTime V)
  have hτ : Measurable τ := measurable_const.min ((measurable_exitTime_version V).comp measurable_fst)
  have h := measurable_planeEval hR (fun z=>planeContinuous_cont z.1) hτ
  have hC : Measurable (fun z=>centerValue (R z) p (τ z)) := by
    simp_rw [centerValue_explicit,PlaneRay.V]
    exact (((measurable_const.add (h.1.const_mul _)).add
      ((h.1.add h.2.1).const_mul _)).add (hτ.const_mul _)).sub_const _
  have hβ : Measurable (Function.uncurry bilateralNoise) :=
    measurable_uncurry_of_continuous_of_measurable continuous_bilateralNoise measurable_bilateralNoise
  exact (hC.add ((measurable_bilateralNoise t).comp measurable_snd)).sub
    (hβ.comp (hτ.prodMk measurable_snd))

/-- All early cuts of the one absolute completed center read the
explicit Brownian completion of the corresponding stopped increment. -/
theorem completedAbsoluteCenter_increment (p : Seed) (V : Window) {e : PlaneRay}
    (he : e∈planeCont) {s : ℝ} (hs : s≤e.exitTime V)
    (w : CPath×CPath) (u : ℝ≥0) :
    completedAbsoluteCenter p V e w (s+u)-completedAbsoluteCenter p V e w s=
      centerValue e p (s+min u (e.exitTime V-s).toNNReal)-centerValue e p s+
      entranceFuture bilateralNoise s u w-
      entranceFuture bilateralNoise s (min u (e.exitTime V-s).toNNReal) w := by
  have ht : s+((min u (e.exitTime V-s).toNNReal:ℝ≥0):ℝ)=min (s+u) (e.exitTime V) := by
    rw [NNReal.coe_min,Real.coe_toNNReal _ (sub_nonneg.2 hs),add_min,add_sub_cancel]
  unfold completedAbsoluteCenter extendedCenter entranceFuture
  rw [planeContinuous,if_pos he,min_eq_left hs,ht]
  ring

end IGBlueprint.Lib.N22_1
