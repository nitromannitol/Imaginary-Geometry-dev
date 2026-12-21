import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N25_2
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! Conditional field means commute with the exact affine chart read.
All expectations are taken under the same probability measure, using
the actual pushed test and its deterministic additive correction. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory ProbabilityTheory Topology LQGMetric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1MeanTransport

open N4_6FieldCompose

/-- The mean evaluation of a Gaussian scalar marginal is its specified
mean, including the zero variance case. -/
theorem integral_of_scalar_law {U : Window} (P : Measure (Fld U)) [IsProbabilityMeasure P]
    (m : Fld U) (φ : Test U) (v : ℝ≥0)
    (h : P.map (fun g=>g φ)=gaussianReal (m φ) v) :
    Integrable (fun g=>g φ) P ∧ (∫ g,g φ∂P)=m φ := by
  have hm : Measurable fun g : Fld U=>g φ := measurable_distOn_apply φ
  have hg : HasGaussianLaw (fun g : Fld U=>g φ) P := by
    refine ⟨hm.aemeasurable,?_⟩
    rw [h]
    infer_instance
  refine ⟨hg.memLp_two.integrable one_le_two,?_⟩
  change (∫ g,id (g φ)∂P)=_
  rw [←integral_map hm.aemeasurable stronglyMeasurable_id.aestronglyMeasurable,h,integral_id_gaussianReal]

/-- An affine conformal pullback transports the mean of the probability
law with the exact same correction. -/
theorem mean_read {U V : Window} {f : ℂ→ℂ} {b : ℂ→ℝ}
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (points U)) (hb : ContinuousOn b (points V))
    (P : Measure (Fld U)) [IsProbabilityMeasure P] (m : Fld U) (M : Fld V)
    (hP : ∀ ψ : Test U, Integrable (fun g=>g ψ) P ∧ (∫ g,g ψ∂P)=m ψ)
    (hM : ∀ φ : Test V,M φ=∫ g,pullAdd V f b g φ∂P) : M=pullAdd V f b m := by
  obtain ⟨Q,hs,he,hint,hj⟩ := pullAdd_rule hd hi hm hb
  apply ContinuousLinearMap.ext
  intro φ
  have hv : (fun g : Fld U=>pullAdd V f b g φ)=fun g=>g (Q φ)+∫ z,b z*φ z := funext (fun g=>he g φ)
  rw [hM φ,he m φ,hv,integral_add (hP (Q φ)).1 (integrable_const _),(hP (Q φ)).2,integral_const]
  simp

end IGBlueprint.Lib.N42_1MeanTransport

#print axioms IGBlueprint.Lib.N42_1MeanTransport.integral_of_scalar_law
#print axioms IGBlueprint.Lib.N42_1MeanTransport.mean_read
