import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N7_4OppFactor
import IGBlueprint.Lib.N6_5Dilate
import IGBlueprint.Lib.N7_3GeomTermPiece
import IGBlueprint.Lib.N7_3GeomTermConnect
import IGBlueprint.Lib.N3_2FreeShore
import IGBlueprint.Lib.N9_8D

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

def ArcGood8 (s : Side) (u : Wall) (C : Curve) : Prop :=
  ∃ P : Pass, P.side = s ∧ P.data = u ∧ P.good ∧ P.arc = C

def Free8 (s : Side) (C : Curve) : Prop :=
  C.Simple ∧ halfChord C ∧ Disjoint C.trace s.opp.physicalRay

def inc8 (s : Side) (C : Curve) : SphereMap := (incident C s.opp.sign).chart

def aff8 (l y : ℝ) : SphereMap := translate (y : ℂ) ∘ dilation l

def Affine8 (s : Side) (C : Curve) (F : SphereMap) : Prop :=
  ContinuousOn F (closure half) ∧ ∃ l y : ℝ, 0 < l ∧
    EqOn (inc8 s C) (F ∘ aff8 l y) (closure half)

theorem FullChart {s : Side} {C : Curve} (hc : Free8 s C) :
    ContinuousOn (inc8 s C) (closure half) ∧ InjOn (inc8 s C) (closure half) ∧
    MapsTo (inc8 s C) (closure half) (closure half) ∧
    inc8 s C (pt 0) = pt 0 ∧ inc8 s C pole = pole ∧
    inc8 s C (realPt s.opp.sign) = realPt s.opp.sign := by
  obtain ⟨hs, hh, hd⟩ := hc
  obtain ⟨hisp, hside, -⟩ := N7_3Pocket.full_ray_pocket hs hh hd
  have hof := hisp.1
  have hav : Disjoint C.realTrace (incident C s.opp.sign).side.ray := by
    rw [hside, disjoint_left]
    intro x hx hr
    exact disjoint_left.1 hd hx ⟨x, hr, rfl⟩
  obtain ⟨h0, h1⟩ := N14_1.first_last hs hh.1 hh.2.1 hof hav
  have hsc := hof.2.2.2.2.1
  have hcont : ContinuousOn (inc8 s C) (closure half) := hsc.1.1.2
  have hsub : points (incident C s.opp.sign).dom ⊆ IGBlueprint.H :=
    fun w hw => (N9_8.dom_subset hof hw).1
  refine ⟨hcont, hsc.2, ?_, ?_, ?_, ?_⟩
  · refine MapsTo.closure_of_continuousOn (fun z hz => ?_) hcont
    exact image_mono hsub (hsc.1.1.1.2.2.1.mapsTo hz)
  · show (incident C s.opp.sign).chart (pt 0) = pt 0
    rw [hsc.1.2.1, h0]
    exact hh.1
  · show (incident C s.opp.sign).chart pole = pole
    rw [hsc.1.2.2, h1]
    exact hh.2.1
  · have := hisp.2.2.1
    rw [hside] at this
    exact this

end IGBlueprint.Lib.N8_1StageAlign
