import IGBlueprint.Lib.N28_2PhysicalPrefix
import IGBlueprint.Lib.N28_2Overlap
import IGBlueprint.S27Order

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N4_3Rep N4_5B

/-- The actual record-cap parametrization has a canonical clock
which is strictly increasing over its entire recorded interval.
Both its boundary landings and its interior values read the very
same physical point with the exact original cap chart. -/
theorem record_segment_clock {R : RecordCap} {a b : Passage} {e : Side}
    (hR : R.valid e a b)
    (hc : ContinuousOn b.pos (Icc R.incoming R.finish))
    (hi : InjOn b.pos (Icc R.incoming R.finish)) :
    ∃ E : unitInterval ≃o unitInterval,
      ∀ u : unitInterval,
        let z := value ((R.segment b).run (E u))
        z∈closure (halfDisk R.chart.r) ∧
        R.chart.f z=b.pos (intervalTime R.incoming R.finish u) := by
  obtain ⟨hr,hLift,hOld,hFin,hTimes,⟨x,y,hReal,_⟩,hH,hClear,hIn,hEnd⟩ := hR
  let K := closure (halfDisk R.chart.r)
  have hK : IsCompact K := by
    have hsub : K⊆N6_3Nest.cdisk R.chart.r :=
      closure_minimal (N6_3Nest.halfDisk_sub_cdisk _) (N6_3Nest.isCompact_cdisk _).isClosed
    exact (N6_3Nest.isCompact_cdisk _).of_isClosed_subset isClosed_closure hsub
  have hSub : b.pos '' Icc R.incoming R.finish⊆R.chart.f '' K := by
    rintro _ ⟨t,ht,rfl⟩
    rcases ht.2.lt_or_eq with ht'|hEq
    · obtain ⟨z,hz,rfl⟩ := hIn t ⟨ht.1,ht'⟩
      refine ⟨z,?_,rfl⟩
      apply N6_3Nest.cdisk_sub_closure hReal.1
      rw [hr]
      have hzH := hz.1
      rw [show H=QuantumZipper.H from rfl,InteractingSLE.closure_H] at hzH
      exact ⟨hzH,(Metric.mem_ball_zero_iff.1 hz.2).le.trans (by norm_num)⟩
    · subst t
      obtain ⟨z,hz,rfl⟩ := hEnd
      refine ⟨z,N6_3Nest.cdisk_sub_closure hReal.1 ?_,rfl⟩
      rw [hr]
      have hzH := hz.1
      rw [show H=QuantumZipper.H from rfl,InteractingSLE.closure_H] at hzH
      exact ⟨hzH,(show ‖z‖=1 from Metric.mem_sphere_zero_iff_norm.1 hz.2).le.trans (by norm_num)⟩
  have hInv (z : ℂ) (hz : z∈R.chart.f '' K) :
      R.chart.inv z∈K ∧ R.chart.f (R.chart.inv z)=z :=
    Classical.epsilon_spec (by
      obtain ⟨w,hw,he⟩ := hz
      exact ⟨w,hw,he⟩)
  have hInvC : ContinuousOn R.chart.inv (R.chart.f '' K) := by
    refine (continuous_time_inverse hK hReal.2.1 hReal.2.2.1).congr ?_
    rintro _ ⟨z,hz,rfl⟩
    exact (hReal.2.2.1 (hInv _ (mem_image_of_mem _ hz)).1 hz
      (hInv _ (mem_image_of_mem _ hz)).2).trans
      (hReal.2.2.1.leftInvOn_invFunOn hz).symm
  let f := fun u : unitInterval => b.pos (intervalTime R.incoming R.finish u)
  have hf : Continuous f := hc.comp_continuous (intervalTime_continuous _ _) (intervalTime_mem hTimes.2.le)
  have hfK (u : unitInterval) : f u∈R.chart.f '' K :=
    hSub (mem_image_of_mem _ (intervalTime_mem hTimes.2.le u))
  let p : RawCurve := ⟨fun u=>pt (R.chart.inv (f u)),
    OnePoint.continuous_coe.comp (hInvC.comp_continuous hf hfK)⟩
  have hp : Function.Injective p := by
    intro u w h
    apply (intervalTime_strictMono hTimes.2).injective
    apply hi (intervalTime_mem hTimes.2.le u) (intervalTime_mem hTimes.2.le w)
    have he := congrArg R.chart.f (OnePoint.coe_injective h)
    rw [(hInv _ (hfK u)).2,(hInv _ (hfK w)).2] at he
    exact he
  have hP : R.segment b=Curve.ofRaw p := by
    unfold RecordCap.segment
    apply N1_2.ofFun_eq_ofRaw
    intro u
    change pt (R.chart.inv (b.pos (R.incoming+(R.finish-R.incoming)*(u:ℝ)))) =
      pt (R.chart.inv (b.pos (R.incoming+(u:ℝ)*(R.finish-R.incoming))))
    congr 3
    ring
  let E := StrictMono.orderIsoOfSurjective (Phi p)
    ((Phi_mono p).strictMono_of_injective (Phi_inj hp)) (Phi_surj p (clock_pos hp))
  have hE (u : unitInterval) : E u=Phi p u :=
    congrFun (StrictMono.coe_orderIsoOfSurjective _ _ _) u
  refine ⟨E,fun u=>?_⟩
  rw [hP,hE,run_Phi hp]
  exact hInv _ (hfK u)

end IGBlueprint.Lib.N28_2
