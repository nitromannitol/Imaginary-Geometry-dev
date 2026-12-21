import IGBlueprint.Lib.N76_1CoupledProbe
import IGBlueprint.Lib.N4_6FieldCompose
import QuantumZipper.Proofs.GFF.CoordRegHarm

/-! The literal source circle test is a translated-center mixture of
unit-angle circles. The same source parameters are retained under a
conformal push of the entire smooth density. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Topology QuantumZipper
open scoped ENNReal

namespace IGBlueprint.Lib.N76_1SourceMixture

open N76_1CircleRead N76_1TargetSmooth N76_1CoupledProbe N76_1TargetDensity

/-- Parameterize a translated and rescaled uniform circle with the fixed
unit circle measure. -/
theorem circle_map (z : ℂ) (r : ℝ) :
    (circleUnif 0 1).map (fun v : ℂ=>z+r • v)=circleUnif z r := by
  have hm : Measurable (fun v : ℂ=>z+r • v) := measurable_const.add (measurable_id.const_smul r)
  unfold circleUnif
  rw [Measure.map_smul _ hm.aemeasurable,Measure.map_map hm (measurable_circleMap 0 1)]
  congr 2
  funext t
  simp [Function.comp_def,circleMap,Complex.real_smul]

/-- The frozen literal mollified circle and target convolution coincide
when the image circle is the corresponding Euclidean source circle. -/
theorem literal_kernel (t : ℝ) (z : ℂ) (r : ℝ) :
    targetKernel t ((circleUnif 0 1).map (fun v : ℂ=>z+r • v))=circleKernel t (z,r) := by
  rw [circle_map]
  funext w
  exact CoordReg.integral_circleUnif_eq_circleAverage
    ((scaledBump_smooth t).continuous.comp (continuous_const.sub continuous_id)).measurable z r

/-- The physical law of the literal source test. -/
theorem literal_law {t : ℝ} (ht : 0<t) (z : ℂ) (r : ℝ) :
    base.map (fun p : ℂ × ℂ=>z+t • p.1+r • p.2)=weight volume (circleKernel t (z,r)) := by
  have hm : Measurable (fun v : ℂ=>z+r • v) := measurable_const.add (measurable_id.const_smul r)
  have h := probe_law hm ht
  rw [literal_kernel] at h
  rw [show (fun p : ℂ × ℂ=>z+t • p.1+r • p.2)=probe (fun v : ℂ=>z+r • v) t by
    funext p;change z+t • p.1+r • p.2=(z+r • p.2)+t • p.1;abel]
  exact h

/-- Exact transformed density integrals using a single source radius and
translated centers. Only Borel extensions of the map are used. -/
theorem pushed_average {U V : Window} {F : ℂ→ℂ} (hFm : Measurable F)
    {t : ℝ} (ht : 0<t) (z : ℂ) (r : ℝ) (φ : Test V) (ψ : Test U)
    (hφ : ∀ w,φ w=circleKernel t (z,r) w)
    (hpush : ∀ a : ℂ→ℝ, (∫ w,a w*ψ w)=∫ w,a (F w)*φ w)
    (a : ℂ→ℝ) (ha : Measurable a) {C : ℝ} (hC : ∀ w,‖a w‖≤C) :
    (∫ w,a w*ψ w)=∫ u,∫ v,a (F (z+t • u+r • v))∂circleUnif 0 1∂weight volume (scaledBump 1) := by
  let T (p : ℂ × ℂ) := z+t • p.1+r • p.2
  have hT : Measurable T := (measurable_const.add (measurable_fst.const_smul t)).add (measurable_snd.const_smul r)
  let f (p : ℂ × ℂ) := a (F (T p))
  have hf : Measurable f := ha.comp (hFm.comp hT)
  letI : IsProbabilityMeasure base := base_probability
  letI : IsProbabilityMeasure (weight volume (scaledBump 1)) := bump_probability one_pos
  have hi : Integrable f base := Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ (fun p=>hC _))
  calc
    _ = ∫ w,a (F w)*circleKernel t (z,r) w := by rw [hpush]; congr 1;funext w;rw [hφ]
    _ = ∫ w,a (F w)∂weight volume (circleKernel t (z,r)) := by
      unfold weight
      rw [GoodSample.integral_withDensity_ofReal (circleKernel_smooth ht (z,r)).continuous.measurable]
      · congr 1;funext w;ring
      · intro w
        rw [←literal_kernel t z r]
        exact targetKernel_nonneg ht _ _
    _ = ∫ p,f p∂base := by
      rw [←literal_law ht z r]
      change (∫ w,(a ∘ F) w∂base.map T)=∫ p,f p∂base
      exact integral_map hT.aemeasurable (ha.comp hFm).aestronglyMeasurable
    _ = _ := integral_prod f hi

end IGBlueprint.Lib.N76_1SourceMixture

#print axioms IGBlueprint.Lib.N76_1SourceMixture.circle_map
#print axioms IGBlueprint.Lib.N76_1SourceMixture.literal_kernel
#print axioms IGBlueprint.Lib.N76_1SourceMixture.literal_law
#print axioms IGBlueprint.Lib.N76_1SourceMixture.pushed_average
