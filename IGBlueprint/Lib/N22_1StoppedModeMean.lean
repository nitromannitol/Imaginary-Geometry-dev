import IGBlueprint.Lib.N22_1CenterObservation
import IGBlueprint.Lib.N21_3FirstMode

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory Complex
open scoped Real
open LQGMetric
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_3

/-- The same three real modes are read from an absolute stopped mean;
no normalization at time zero or global path extension is needed. -/
theorem stopped_mode_mean {e : PlaneRay} {s R δ : ℝ} (p : Seed)
    (hR : 0<R) (hδ0 : 0≤δ) (hδ : δ<R⁻¹)
    (hK : e.trace s⊆closedBall (0:ℂ) R)
    (hf : reciprocalDisk (e.trace s) s (e.inv s))
    {b : ℂ→ℝ} (hbc : Continuous b) (hbs : ∀ x,δ<‖x‖→b x=0)
    (hbr : ∀ (c : Circle) (x : ℂ),b (c*x)=b x)
    (a f g : TestOn puncPlane) (ha : ∫ z,a z=1)
    (has : ∀ x,δ<‖x‖→a x=0) (har : ∀ (c : Circle) (x : ℂ),a (c*x)=a x)
    (hfr : ∀ z,f z=b z*z.re) (hgi : ∀ z,g z=b z*z.im)
    {M : PlaneField} (hM : Represents M (e.outside s) (e.mean p s)) :
    let C := ∫ z,b z*‖z‖^2
    let Z := deriv (firstH e p s) 0 * deriv (cInv e s) 0
    (M (planeTest a)=centerValue e p s) ∧
    (M (planeTest f)=Z.re/2*C) ∧ (M (planeTest g)= -Z.im/2*C) := by
  intro C Z
  have hB := (closedBall_subset_ball hδ).trans (recipBall_of_trace_subset hR hK hf)
  have hM' : Represents M (e.outside s) (fun z=>e.mean p s z+(0:ℤ)*p.r) := by simpa using hM
  refine ⟨center_mean_absolute p hR hδ hK hf a ha has har hM,?_,?_⟩
  · exact apply_fixed_re hf p hδ0 hB hbc hbs hbr f hfr hM'
  · have h := apply_fixed_im hf p hδ0 hB hbc hbs hbr g hgi hM'
    dsimp only [C,Z] at *
    linarith

end IGBlueprint.Lib.N22_1
