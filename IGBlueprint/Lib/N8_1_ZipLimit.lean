import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_AffineLimits
import IGBlueprint.Lib.N8_1_ScalePath
import IGBlueprint.Lib.N8_1_ZCodeTip
import IGBlueprint.Lib.N8_1_ScaleSequence
import IGBlueprint.Lib.PocketExist

/-! Aligned finite fires have converging chart codes. -/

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


theorem ZipLimit {k : ℝ} {s : Side} {w : Word} {v : ℕ → Word} {a : Stage} {b : ℕ → Stage}
    (ha : FireOK k s w a) (hb : ∀ n, FireOK k s (v n) (b n))
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0)) (hm : ∀ n, AlignAt w (v n) (ε n) a (b n)) (ht : a.life ≠ ⊤) :
    Tendsto (fun n => zCode (b n)) atTop (𝓝 (zCode a)) := by
  obtain ⟨d, hd1, hs, htop, -⟩ := ScaleSequence ha hb he hm
  have htb : ∀ n, (b n).life ≠ ⊤ := fun n h => ht ((htop n).1 h)
  have hz := (ZCodeTip ha ht).1
  have hzb := fun n => (ZCodeTip (hb n) (htb n)).1
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous (zCode a).continuous) (η/3) (by positivity)
  have h0 : Tendsto (fun n => π * |(d n : ℝ) - 1|) atTop (𝓝 0) := by
    simpa using (hd1.sub_const 1).abs.const_mul π
  filter_upwards [h0.eventually (gt_mem_nhds (lt_min hδ (by positivity : 0 < η/3)))] with n hn
  refine (ContinuousMap.dist_lt_iff hη).2 fun y => ?_
  have hdn : (0 : ℝ) < d n := NNReal.coe_pos.2 (hs n).pos
  have hzK : dilation ((d n : ℝ))⁻¹ (y : Sph) ∈ closure half :=
    PocketExist.mapsTo_dil_closure (inv_pos.2 hdn) y.2
  set z : N42_1ChartRead.K := ⟨dilation ((d n : ℝ))⁻¹ (y : Sph), hzK⟩ with hzdef
  have hzy : dilation (d n) (z : Sph) = (y : Sph) := PocketExist.dilation_inv hdn _
  have hA : ∀ x : Sph, dist (dilation (d n) x) x ≤ π * |(d n : ℝ) - 1| :=
    (AffineLimits (x := (d n : ℝ)) (v := fun _ => (d n : ℝ)) tendsto_const_nhds).2.2
  have hTa : (a.life.toNNReal : ℝ≥0∞) ≤ a.life := ENNReal.coe_toNNReal_le_self
  have hp := ScalePath (hs n) ha.1
  have key : zCode (b n) y = dilation (d n) (zCode a z) := by
    rw [hzb n, hz, hp.2.1, ← hzy]
    exact hp.2.2.2 _ hTa ha.2.1 ha.2.2.1 z.2
  have h2 : dist (zCode a z) (zCode a y) < η/3 := by
    apply hu
    show dist (z : Sph) (y : Sph) < δ
    rw [← hzy, dist_comm]
    exact (hA _).trans_lt (hn.trans_le (min_le_left _ _))
  have h1 : dist (dilation (d n) (zCode a z)) (zCode a z) < η/3 :=
    (hA _).trans_lt (hn.trans_le (min_le_right _ _))
  rw [key]
  calc dist (dilation (d n) (zCode a z)) (zCode a y)
      ≤ dist (dilation (d n) (zCode a z)) (zCode a z) + dist (zCode a z) (zCode a y) :=
        dist_triangle _ _ _
    _ < η := by linarith

end IGBlueprint.Lib.N8_1StageAlign
