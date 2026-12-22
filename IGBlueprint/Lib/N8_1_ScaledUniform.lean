import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_FoldUniform
import IGBlueprint.Lib.N8_1_UniformCompose
import IGBlueprint.Lib.N8_1_AffineOnto
import IGBlueprint.Lib.N8_1_AffineLimits
import IGBlueprint.Lib.N8_1_FullChart
/-! 8.1/75: dilated normalizations converge uniformly. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
theorem ScaledUniform {s : Side} {A : Curve} (ha : Free8 s A)
    {p : Chart8} {q : ℕ → Chart8} (h : Tendsto q atTop (𝓝 p))
    {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 1)) (hp : ∀ n, 0 < d n) :
    Uniform8 (foldChart p ∘ inc8 s A)
      (fun n => foldChart (q n) ∘ dilation (d n) ∘ inc8 s A) := by
  have hF := FullChart ha
  have haff : ∀ c : ℝ, aff8 c 0 = dilation c := by
    intro c
    funext q
    induction q using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt ((c : ℂ) * z + ((0 : ℝ) : ℂ)) = pt ((c : ℂ) * z)
      rw [Complex.ofReal_zero, add_zero]
  have hmap : ∀ n, MapsTo (dilation (d n) ∘ inc8 s A) (closure half) (closure half) := fun n => by
    rw [← haff]
    exact (mapsTo_aff8 (hp n) 0).comp hF.2.2.1
  have hin : Uniform8 (inc8 s A) (fun n => dilation (d n) ∘ inc8 s A) := by
    intro ε hε
    have h0 : Tendsto (fun n => Real.pi * |d n - 1|) atTop (𝓝 0) := by
      simpa using (hd.sub_const 1).abs.const_mul Real.pi
    filter_upwards [h0.eventually_lt_const hε] with n hn z hz
    exact ((AffineLimits (x := d n) (v := fun _ => d n) tendsto_const_nhds).2.2 _).trans_lt hn
  exact UniformCompose (continuous_foldChart p).continuousOn (FoldUniform h) hin hF.2.2.1 hmap

end IGBlueprint.Lib.N8_1StageAlign
