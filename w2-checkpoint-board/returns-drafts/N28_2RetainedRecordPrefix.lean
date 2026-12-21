import IGBlueprint.Lib.N4_6ClockAlive
import IGBlueprint.Lib.N4_6PathTip

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N4_6ClockAlive N4_6PrefixGeom StrongMarkov N2_8

/-- A restarted reference of a simple original stage is injective in
its alive capacity clock, including its actual initial value. The
observed strictly positive live time has a proper canonical prefix. -/
theorem retained_record_prefix {a b : Stage}
    (ha : a.generated) (hb : b.generated)
    (haW : Continuous a.W) (hbW : Continuous b.W) (ha0 : a.W 0=0) (hb0 : b.W 0=0)
    (haS : SimpleStage a) {t : ℝ≥0} (ht0 : 0<t) (hbl : b.life=a.life-t)
    (hshift : ∀ u : ℝ≥0,(u:ℝ≥0∞)<b.life → b.W u=a.W (t+u)-a.W t)
    {T : ℝ≥0} (hT : (T:ℝ≥0∞)<b.life) :
    cl b T∈Ico (0:ℝ) 1 ∧ (b.path.part 0 (cl b T)).trace=pt '' (b.η '' Icc 0 T) ∧
    ∀ u∈Icc 0 T,cl b u∈Icc 0 (cl b T) ∧ b.path.run (cl b u)=pt (b.η u) := by
  have hbLife : 0<b.life := zero_le.trans_lt hT
  have hL := clock_raw_pos_alive hb hbW hb0 hbLife
  have htime (u : ℝ≥0) (hu : (u:ℝ≥0∞)<b.life) : ((t+u:ℝ≥0):ℝ≥0∞)<a.life := by
    rw [ENNReal.coe_add,add_comm]
    exact lt_tsub_iff_right.1 (hbl ▸ hu)
  have hInj : InjOn b.η {u : ℝ≥0 | (u:ℝ≥0∞)<b.life} := by
    intro u hu w hw he
    have hU := N4_6PathTip.tip_eq_before ha hb haW hbW ha0 hb0 ht0 hbl hshift hu
    have hW := N4_6PathTip.tip_eq_before ha hb haW hbW ha0 hb0 ht0 hbl hshift hw
    have hEq := hU.symm.trans ((congrArg (fun z=>a.zipChart t (pt z)) he).trans hW)
    exact add_left_cancel (haS.1 (htime u hu) (htime w hw) (OnePoint.coe_injective hEq))
  obtain ⟨r,hTr,hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hT
  have hcl : cl b T<cl b r := by
    refine lt_of_le_of_ne (cl_mono b (ENNReal.coe_lt_coe.1 hTr).le) ?_
    intro he
    have h := OnePoint.coe_injective ((run_cl_eq hb hL T).symm.trans
      ((congrArg b.path.run he).trans (run_cl_eq hb hL r)))
    exact (ENNReal.coe_lt_coe.1 hTr).ne (hInj hT hr h)
  refine ⟨⟨(cl_mem b T).1,hcl.trans_le (cl_mem b r).2⟩,?_,?_⟩
  · rw [←segment_eq_part_alive hb hL,N4_6PrefixGeom.trace_segment_generated hb]
    rfl
  · intro u hu
    exact ⟨⟨(cl_mem b u).1,cl_mono b hu.2⟩,run_cl_eq hb hL u⟩

end IGBlueprint.Lib.N28_2
