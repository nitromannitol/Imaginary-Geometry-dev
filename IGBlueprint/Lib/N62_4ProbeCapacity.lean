import IGBlueprint.Lib.N62_4FarStage
import IGBlueprint.Lib.N62_4SimpleCapacity
import IGBlueprint.Lib.N62_4ExteriorOrder

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open StrongMarkov N4_6ClockAlive N4_6PrefixGeom

/-- Every finite physical tip of the actual far probe lies outside the
chosen mark cutoff; its generated centered stage has continuous drive
and genuine record geometry. -/
theorem far_probe_capacity {k : ℝ} {E : Set (Word × (Curve × HField))} {j : ℕ}
    {w : Word} {x : ℝ} {c : Curve} {h : HField}
    (ht : FarProbeTest k E j w x c h) :
    let a := probeStage k w x h
    a.generated ∧ a.life=⊤ ∧ a.path.Simple ∧ Continuous a.W ∧ a.W 0=0 ∧
      N2_8.SimpleStage a ∧
      (∀ t : ℝ≥0,pt (a.η t+x)∈(physicalProbe k w x h).trace ∧
        (j:ℝ)<‖a.η t+x‖ ∧ a.η t+x∈QuantumZipper.Hbar) := by
  let a := probeStage k w x h
  obtain ⟨ha,haTop,haSimple,haMap⟩ := far_test_stage ht
  obtain ⟨hSimple,hFin,hDis,hMerge,hRestart,hE,hGraph,hForce⟩ := ht
  have hGen : a∈N4_6Gen.Gen := hRestart.1
  have hW := hGen.1.1.1
  have h0 := hGen.1.2.1
  have hLife : 0<a.life := by rw [haTop]; exact ENNReal.zero_lt_top
  have hL := clock_raw_pos_alive ha hW h0 hLife
  have hS := simple_stage_of_simple_path ha hW h0 haTop haSimple
  refine ⟨ha,haTop,haSimple,hW,h0,hS,?_⟩
  intro t
  have hη : pt (a.η t)∈a.path.trace := by
    rw [←run_cl_eq ha hL t]
    exact ⟨cl a t,cl_mem a t,rfl⟩
  have htrace : pt (a.η t+x)∈(physicalProbe k w x h).trace := by
    rw [haMap,N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl (N5_2.continuous_translate _).continuousOn]
    exact ⟨pt (a.η t),hη,rfl⟩
  refine ⟨htrace,?_,?_⟩
  · by_contra! hn
    exact disjoint_left.mp hDis htrace ⟨a.η t+x,mem_closedBall_zero_iff.mpr hn,rfl⟩
  · change 0≤(a.η t+(x:ℂ)).im
    simpa using ha.2.1 t (by rw [haTop]; exact le_top)

end IGBlueprint.Lib.N62_4
