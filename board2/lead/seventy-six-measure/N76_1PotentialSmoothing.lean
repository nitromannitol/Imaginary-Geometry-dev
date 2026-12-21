import IGBlueprint.Lib.N76_1SourceMixture
import IGBlueprint.Lib.N76_1FreeWindowPotential
import LQGMetric.Field.CircleAvgVar

/-! The literal smooth-circle potential is the unit mollifier average
of the explicit unsmoothed circle logarithm. The product integration is
justified by the smooth compact test's actual logarithmic integrability. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory QuantumZipper LQGMetric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N76_1PotentialSmoothing

open N76_1SourceMixture N76_1CoupledProbe N76_1CircleRead N76_1TargetDensity N76_1FreeTransferArea

/-- The actual literal circle density, viewed as a whole-plane smooth
compact test for its logarithmic potential. -/
def literalTest {t : ℝ} (ht : 0<t) (z : ℂ) (r : ℝ) : TestC :=
  ⟨circleKernel t (z,r),circleKernel_smooth ht (z,r),circleKernel_compact ht (z,r),subset_univ _⟩

theorem literal_nonneg {t : ℝ} (ht : 0<t) (z : ℂ) (r : ℝ) (w : ℂ) : 0≤literalTest ht z r w := by
  change 0≤circleKernel t (z,r) w
  rw [←literal_kernel t z r]
  exact N76_1TargetSmooth.targetKernel_nonneg ht _ _

/-- Fubini for the actual source-circle mixture, including the
integrable logarithmic singularity at coincident points. -/
theorem logPot_literal {t r : ℝ} (ht : 0<t) (hr : 0<r) (z x : ℂ) :
    CircleAvg.logPot (literalTest ht z r) x =
      ∫ u,-Real.log (max r ‖z-(x-t • u)‖)∂weight volume (scaledBump 1) := by
  let φ := literalTest ht z r
  let T (p : ℂ × ℂ) := z+t • p.1+r • p.2
  let f (w : ℂ) := -Real.log ‖x-w‖
  have hT : Measurable T := (measurable_const.add (measurable_fst.const_smul t)).add (measurable_snd.const_smul r)
  have hf : Measurable f := (Real.measurable_log.comp (measurable_const.sub measurable_id).norm).neg
  have hDen : base.map T=weight volume φ := literal_law ht z r
  have hφ : ∀ w,0≤φ w := literal_nonneg ht z r
  have hI : Integrable f (weight volume φ) := by
    unfold weight
    apply (integrable_withDensity_iff_integrable_smul' φ.continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)).2
    simpa only [ENNReal.toReal_ofReal (hφ _),smul_eq_mul,mul_comm] using CircleAvg.integrable_log_mul_test φ x
  have hI' : Integrable (f ∘ T) base := by
    apply (integrable_map_measure hf.aestronglyMeasurable hT.aemeasurable).1
    rw [hDen]
    exact hI
  calc
    _ = ∫ w,f w∂weight volume φ := by
      unfold CircleAvg.logPot weight
      rw [GoodSample.integral_withDensity_ofReal φ.continuous.measurable hφ]
      congr 1;funext w;unfold f;ring
    _ = ∫ p,f (T p)∂base := by rw [←hDen,integral_map hT.aemeasurable hf.aestronglyMeasurable]
    _ = ∫ u,∫ v,f (T (u,v))∂circleUnif 0 1∂weight volume (scaledBump 1) := integral_prod (f ∘ T) hI'
    _ = _ := by
      apply integral_congr
      intro u
      have hM : Measurable (fun v : ℂ=>z+t • u+r • v) := measurable_const.add (measurable_id.const_smul r)
      rw [←integral_map hM.aemeasurable hf.aestronglyMeasurable,circle_map]
      unfold f
      rw [integral_neg]
      have eq : (fun w : ℂ=>Real.log ‖x-w‖)=fun w=>Real.log ‖w-x‖ := by funext w;rw [norm_sub_rev]
      rw [eq,integral_log_norm_sub_circleUnif _ _ hr]
      congr 3
      ring

/-- Concentric smooth differences have the mollified compact signed
potential exactly. -/
theorem logPot_increment {t r R : ℝ} (ht : 0<t) (hr : 0<r) (hrR : r≤R) (z x : ℂ) :
    CircleAvg.logPot (literalTest ht z r-literalTest ht z R:TestC) x=
      ∫ u,concPot z r R (x-t • u)∂weight volume (scaledBump 1) := by
  have hR := hr.trans_le hrR
  rw [CircleAvg.logPot_sub,logPot_literal ht hr,logPot_literal ht hR]
  have hi (s : ℝ) (hs : 0 < s) : Integrable (fun u : ℂ=>-Real.log (max s ‖z-(x-t • u)‖)) (weight volume (scaledBump 1)) := by
    have hc : Continuous (fun u : ℂ=>-Real.log (max s ‖z-(x-t • u)‖)) := by
      apply Continuous.neg
      exact (continuous_const.max (by fun_prop)).log (fun _=>ne_of_gt (hs.trans_le (le_max_left _ _)))
    unfold weight
    apply (integrable_withDensity_iff_integrable_smul' (scaledBump_smooth 1).continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)).2
    have hi := ((scaledBump_smooth 1).continuous.mul hc).integrable_of_hasCompactSupport (scaledBump_compact one_pos).mul_right
    simpa only [ENNReal.toReal_ofReal (N76_1MollifierMass.scaledBump_nonneg one_pos _),smul_eq_mul] using hi
  rw [←integral_sub (hi r hr) (hi R hR)]
  congr 1
  funext u
  unfold concPot
  ring

end IGBlueprint.Lib.N76_1PotentialSmoothing

#print axioms IGBlueprint.Lib.N76_1PotentialSmoothing.literalTest
#print axioms IGBlueprint.Lib.N76_1PotentialSmoothing.literal_nonneg
#print axioms IGBlueprint.Lib.N76_1PotentialSmoothing.logPot_literal
#print axioms IGBlueprint.Lib.N76_1PotentialSmoothing.logPot_increment
