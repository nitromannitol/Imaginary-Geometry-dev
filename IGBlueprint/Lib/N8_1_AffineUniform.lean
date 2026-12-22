import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_AffineOnto
import IGBlueprint.Lib.N8_1_AffineLimits
import IGBlueprint.Lib.N8_1_RealInverse

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

local instance : CompactSpace N42_1ChartRead.K :=
  isCompact_iff_compactSpace.1 isClosed_closure.isCompact

theorem AffineUniform {l y : ℝ} {v w : ℕ → ℝ} (hl : 0 < l)
    (hv : Tendsto v atTop (𝓝 l)) (hw : Tendsto w atTop (𝓝 y)) :
    Uniform8 (aff8 l y) (fun n => aff8 (v n) (w n)) := by
  intro ε hε
  have htr : UniformContinuous (translate (y : ℂ)) :=
    CompactSpace.uniformContinuous_of_continuous (N5_2.continuous_translate _)
  obtain ⟨δ, hδ, hδt⟩ := Metric.uniformContinuous_iff.1 htr (ε / 2) (half_pos hε)
  have hratio : Tendsto (fun n => Real.pi * |v n / l - 1|) atTop (𝓝 0) := by
    have h := ((hv.div_const l).sub_const 1).abs.const_mul Real.pi
    simpa [div_self hl.ne'] using h
  have hcode : Tendsto (fun n => dist (translateCode (w n)) (translateCode y)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 (AffineLimits hw).1
  filter_upwards [hratio.eventually (gt_mem_nhds hδ),
    hcode.eventually (gt_mem_nhds (half_pos hε)), hv.eventually (lt_mem_nhds hl)]
    with n h1 h2 h3 z hz
  have hmem : dilation (v n) z ∈ closure half := by
    have h : aff8 (v n) 0 z ∈ closure half := mapsTo_aff8 h3 0 hz
    have he : aff8 (v n) 0 z = dilation (v n) z := by
      induction z using OnePoint.rec with
      | infty => rfl
      | coe z =>
          show pt (((v n : ℝ) : ℂ) * z + ((0 : ℝ) : ℂ)) = pt ((v n : ℂ) * z)
          exact congrArg pt (by simp)
    rwa [he] at h
  have hfac : dilation (v n) z = dilation (v n / l) (dilation l z) := by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z =>
        show pt ((v n : ℂ) * z) = pt (((v n / l : ℝ) : ℂ) * ((l : ℂ) * z))
        refine congrArg pt ?_
        have : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
        push_cast
        field_simp
  have hdil : dist (dilation (v n) z) (dilation l z) < δ := by
    rw [hfac]
    exact ((AffineLimits (x := v n / l) (v := fun _ => v n / l) tendsto_const_nhds).2.2 _).trans_lt h1
  have hA : dist (translate (w n : ℂ) (dilation (v n) z)) (translate (y : ℂ) (dilation (v n) z))
      < ε / 2 :=
    (ContinuousMap.dist_apply_le_dist (f := translateCode (w n)) (g := translateCode y)
      ⟨dilation (v n) z, hmem⟩).trans_lt h2
  have hB := hδt hdil
  calc dist (aff8 (v n) (w n) z) (aff8 l y z)
      ≤ dist (translate (w n : ℂ) (dilation (v n) z)) (translate (y : ℂ) (dilation (v n) z))
        + dist (translate (y : ℂ) (dilation (v n) z)) (translate (y : ℂ) (dilation l z)) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hA hB
    _ = ε := add_halves ε

end IGBlueprint.Lib.N8_1StageAlign
