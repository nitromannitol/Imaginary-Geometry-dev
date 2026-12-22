import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_FullChart
import IGBlueprint.Lib.N9_8D

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

def Uniform8 (F : SphereMap) (G : ℕ → SphereMap) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z ∈ closure half, dist (G n z) (F z) < ε

theorem RealInverse {F : SphereMap} {G : ℕ → SphereMap}
    (hc : ContinuousOn F (closure half)) (hi : InjOn F (closure half)) (hu : Uniform8 F G)
    {x : ℝ} {y : ℕ → ℝ}
    (ht : Tendsto (fun n => G n (realPt (y n))) atTop (𝓝 (F (realPt x)))) :
    Tendsto y atTop (𝓝 x) := by
  have h0 : Tendsto (fun n => dist (F (realPt (y n))) (G n (realPt (y n)))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hu ε hε] with n hn
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm]
    exact hn _ (N9_8.realPt_mem_closure_half _)
  have h1 : Tendsto (fun n => F (realPt (y n))) atTop (𝓝 (F (realPt x))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg)
      (fun n => dist_triangle _ (G n (realPt (y n))) _) ?_
    simpa using h0.add (tendsto_iff_dist_tendsto_zero.1 ht)
  haveI : CompactSpace (closure half) :=
    isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have hemb := (hc.restrict.isClosedEmbedding hi.injective).isEmbedding
  have h2 : Tendsto (fun n => (⟨realPt (y n), N9_8.realPt_mem_closure_half _⟩ : closure half))
      atTop (𝓝 ⟨realPt x, N9_8.realPt_mem_closure_half _⟩) :=
    hemb.tendsto_nhds_iff.2 h1
  have h3 : Tendsto (fun n => realPt (y n)) atTop (𝓝 (realPt x)) :=
    (continuous_subtype_val.tendsto _).comp h2
  have h4 : Tendsto (fun n => (y n : ℂ)) atTop (𝓝 (x : ℂ)) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff.2 h3
  have h5 := (Complex.continuous_re.tendsto _).comp h4
  simpa [Function.comp_def] using h5

end IGBlueprint.Lib.N8_1StageAlign
