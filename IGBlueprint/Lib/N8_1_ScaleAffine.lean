import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N7_4OppFactor
import IGBlueprint.Lib.N6_5Dilate
import IGBlueprint.Lib.N8_1_FullChart
import IGBlueprint.Lib.N8_1_AffineOnto
import IGBlueprint.Lib.N17_2Rev

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem ScaleAffine {s : Side} {C A B : Curve} {F : SphereMap} (hf : Continuous F)
    (ha : Free8 s A) (hb : Free8 s B) {d : ℝ} (hd : 0 < d)
    (he : B = A.map (dilation d)) (hc : Affine8 s C (F ∘ inc8 s B)) :
    Affine8 s C (F ∘ dilation d ∘ inc8 s A) := by
  have hA := (FullChart ha).1
  obtain ⟨hispA, -, -⟩ := N7_3Pocket.full_ray_pocket ha.1 ha.2.1 ha.2.2
  have hBfree : Disjoint B.realTrace s.opp.ray := by
    rw [disjoint_left]
    intro x hx hr
    exact disjoint_left.1 hb.2.2 hx ⟨x, hr, rfl⟩
  have hx : d * s.opp.sign ∈ s.opp.ray := by
    show 0 < s.opp.sign * (d * s.opp.sign)
    rw [show s.opp.sign * (d * s.opp.sign) = d * (s.opp.sign * s.opp.sign) by ring,
      show s.opp.sign * s.opp.sign = 1 by cases s <;> norm_num [Side.opp, Side.sign], mul_one]
    exact hd
  obtain ⟨hispB, -, -, -, b, hb0, hdil⟩ :=
    N7_4.incident_eq_dil_of_free hb.1 hb.2.1 hBfree hx
  have hispB' : N9_8.ispec (A.map (dilation d)) (d * s.opp.sign) (incident B (d * s.opp.sign)) := by
    rw [← he]
    exact hispB
  have hscale := N6_5.dilation_ispec_chart hd hispA hispB'
  have hkey : ∀ w ∈ closure half, inc8 s B (dilation b w) = dilation d (inc8 s A w) :=
    fun w hw => (hdil hw).symm.trans (hscale hw)
  obtain ⟨-, l, y, hl, heq⟩ := hc
  refine ⟨hf.comp_continuousOn ((N17_2Rev.continuous_dilation hd).comp_continuousOn hA),
    l / b, y / b, div_pos hl hb0, fun z hz => ?_⟩
  have hw : aff8 (l / b) (y / b) z ∈ closure half := mapsTo_aff8 (div_pos hl hb0) _ hz
  have haff : dilation b (aff8 (l / b) (y / b) z) = aff8 l y z := by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z =>
        show pt ((b : ℂ) * (((l / b : ℝ) : ℂ) * z + ((y / b : ℝ) : ℂ))) = pt ((l : ℂ) * z + y)
        refine congrArg pt ?_
        have : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb0.ne'
        push_cast
        field_simp
  rw [heq hz]
  show F (inc8 s B (aff8 l y z)) = F (dilation d (inc8 s A (aff8 (l / b) (y / b) z)))
  rw [← haff, hkey _ hw]

end IGBlueprint.Lib.N8_1StageAlign
