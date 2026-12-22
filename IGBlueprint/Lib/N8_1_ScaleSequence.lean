import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_AffineLimits
import IGBlueprint.Lib.N8_1_ScaleAll
import IGBlueprint.Lib.N8_1_ScalePath

/-! Aligned fires along a sequence have converging paths. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1StageAlign

open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable


theorem ScaleSequence {k : ℝ} {s : Side} {w : Word} {v : ℕ → Word} {a : Stage} {b : ℕ → Stage}
    (ha : FireOK k s w a) (hb : ∀ n, FireOK k s (v n) (b n))
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0)) (hm : ∀ n, AlignAt w (v n) (ε n) a (b n)) :
    ∃ d : ℕ → ℝ≥0, Tendsto (fun n => (d n : ℝ)) atTop (𝓝 1) ∧
      (∀ n, ScaledHit w (v n) a (b n) (d n)) ∧
      (∀ n, (b n).life = ⊤ ↔ a.life = ⊤) ∧
      Tendsto (fun n => (b n).path) atTop (𝓝 a.path) := by
  choose d hd hs using fun n => ScaleAll ha (hb n) (hm n)
  have hd1 : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 1) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun n => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact hd n) he
  have hp := fun n => ScalePath (hs n) ha.1
  refine ⟨d, hd1, hs, fun n => (hp n).1, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have h0 : Tendsto (fun n => π/2 * (π * |(d n : ℝ) - 1|)) atTop (𝓝 0) := by
    simpa using ((hd1.sub_const 1).abs.const_mul π).const_mul (π/2)
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h0
  have hbound : ∀ z : Sph, sdist (dilation (d n) z) (id z) ≤ π/2 * (π * |(d n : ℝ) - 1|) := by
    intro z
    refine (CurveBorel.sdist_le_dist _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (AffineLimits (x := (d n : ℝ)) (v := fun _ => (d n : ℝ)) tendsto_const_nhds).2.2 z
  have := N8_2DownArc.dist_map_map_le (c := a.path) (f := dilation (d n)) (g := id)
    isCompact_univ (subset_univ _)
    (N61_1.continuous_dilation (NNReal.coe_pos.2 (hs n).pos).ne').continuousOn continuousOn_id
    (fun z _ => hbound z)
  rw [curve_map_id] at this
  rw [(hp n).2.2.1]
  exact this

end IGBlueprint.Lib.N8_1StageAlign
