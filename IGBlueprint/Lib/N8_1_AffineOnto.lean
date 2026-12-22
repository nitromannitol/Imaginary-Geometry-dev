import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_FullChart
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N17_2Rev

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem continuous_aff8 {l : ℝ} (hl : 0 < l) (y : ℝ) : Continuous (aff8 l y) :=
  (N5_2.continuous_translate _).comp (N17_2Rev.continuous_dilation hl)

theorem aff8_pt (l y : ℝ) (z : ℂ) : aff8 l y (pt z) = pt ((l : ℂ) * z + y) := rfl

theorem mapsTo_aff8 {l : ℝ} (hl : 0 < l) (y : ℝ) :
    MapsTo (aff8 l y) (closure half) (closure half) := by
  refine MapsTo.closure_of_continuousOn ?_ (continuous_aff8 hl y).continuousOn
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨(l : ℂ) * z + y, ?_, (aff8_pt l y z).symm⟩
  show 0 < ((l : ℂ) * z + y).im
  simpa using mul_pos hl hz

theorem aff8_inv {l : ℝ} (hl : l ≠ 0) (y : ℝ) (q : Sph) :
    aff8 l⁻¹ (-y / l) (aff8 l y q) = q := by
  induction q using OnePoint.rec with
  | infty => rfl
  | coe z =>
      show aff8 l⁻¹ (-y / l) (aff8 l y (pt z)) = pt z
      rw [aff8_pt, aff8_pt]
      refine congrArg pt ?_
      have : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl
      push_cast
      field_simp
      ring

theorem AffineOnto {l : ℝ} (hl : 0 < l) (y : ℝ) :
    BijOn (aff8 l y) (closure half) (closure half) ∧
    ∀ x : ℝ, aff8 l y (realPt x) = realPt (l*x+y) := by
  refine ⟨?_, fun x => ?_⟩
  · have hright : ∀ q, aff8 l y (aff8 l⁻¹ (-y / l) q) = q := by
      intro q
      have h := aff8_inv (inv_ne_zero hl.ne') (-y / l) q
      rw [inv_inv, show -(-y / l) / l⁻¹ = y by field_simp] at h
      exact h
    exact InvOn.bijOn (f' := aff8 l⁻¹ (-y / l))
      ⟨fun q _ => aff8_inv hl.ne' y q, fun q _ => hright q⟩
      (mapsTo_aff8 hl y) (mapsTo_aff8 (inv_pos.2 hl) _)
  · show pt ((l : ℂ) * x + y) = pt ((l * x + y : ℝ) : ℂ)
    exact congrArg pt (by push_cast; ring)

end IGBlueprint.Lib.N8_1StageAlign
