import IGBlueprint.Lib.N42_1LaunchMix
import IGBlueprint.Lib.N42_1Completion
import IGBlueprint.Lib.N42_1ExecuteExact
import IGBlueprint.Lib.N42_1Progress

/-! One actual outward stage: vertex exclusion, geometric propagation,
and exact code agreement. The ready branch uses the actual sampled
integrated path, the inactive branch is a literal real connector. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1StepGeometry
open N42_1OutwardCode N42_1Iteration N42_1ExecuteExact N42_1EventRead
open N42_1RecordAgreement N42_1FlowAdvance N42_1Completion N42_1SampleGeometry
open N42_1SegmentGeometry N42_1InfiniteGeometry N42_1FreshJoin N42_1LaunchMix
open N42_1LaunchSpec N42_1LiveChart N42_1RawRecords N42_1RayRecords
open N42_1Origin

theorem flowReads {k : ℝ} {c : Outward} {i : BoundaryTurn}
    (hC : LiveChart c.state.toCursor) (ha : FlowGood k c.state i.θ (c.state.strand k i.θ)) :
    FlowReads c k i := by
  let a := c.state.strand k i.θ
  let τ := i.test c.log a
  let t := min τ a.life
  have hr := ha.1
  have hg := hr.2.1
  have hW := hr.1.1
  have h0 := hr.2.2.1
  refine ⟨hW,hr.1.2.1,N4_3Start.eta_continuous hg,h0,hg,?_,?_⟩
  · intro htop
    have hL : a.life=⊤ := top_unique (htop.symm ▸ min_le_right _ _)
    obtain ⟨hStart,_,htr,_,_⟩ := infinite_geometry hg ha.2.2.2.1 hL
    exact ⟨htr,by rw [(mapped_ends htr hC.continuous).1,hStart,hC.tip]⟩
  · intro hfin
    let T := t.toNNReal
    have hTl : (T:ℝ≥0∞)≤a.life := (ENNReal.coe_toNNReal hfin).trans_le (min_le_right _ _)
    by_cases hT : T=0
    · have hTrace : (a.segment T).trace={pt 0} := by rw [hT,StrongMarkov.segment_zero hg,StrongMarkov.trace_c0]
      have hTr : (a.segment T).trace⊆closure half := by rw [hTrace];exact singleton_subset_iff.2 (N1_1.pt_mem_cl (by simp))
      have hStart : (a.segment T).start=realPt 0 :=
        mem_singleton_iff.1 (hTrace ▸ N9_8.run_mem_trace (a.segment T) (0:unitInterval))
      have hZi := zipChart_zero hW h0
      have hZ : EqOn (a.zipChart T) id (closure half) := by rwa [hT]
      refine ⟨hTr,by rw [(mapped_ends hTr hC.continuous).1,hStart,hC.tip],
        continuous_id.continuousOn.congr hZ,fun z hz=>by rw [hZ hz];exact hz,?_⟩
      intro z hz
      change a.zipChart T (pt z)=pt (a.unzip T z)
      rw [hT,hZi (subset_closure ⟨z,hz,rfl⟩),id_eq]
      exact congrArg pt (InteractingSLE.fwdMapInv_zero_time (hW.comp continuous_real_toNNReal)
        (by simpa [Drive.realDriver] using h0) hz).symm
    · obtain ⟨hStart,_,hTr,_,_,_⟩ := finite_piece ha (pos_iff_ne_zero.2 hT) hTl
      have hZ := N42_1ClosedChart.zipChart_closed hg hW h0 (pos_iff_ne_zero.2 hT) hTl
      exact ⟨hTr,by rw [(mapped_ends hTr hC.continuous).1,hStart,hC.tip],hZ.1,hZ.2.1,hZ.2.2.1⟩

theorem walkReads {k : ℝ} {c : Outward} {i : BoundaryTurn} (hC : LiveChart c.state.toCursor) :
    WalkReads c k i := by
  let s := Outward.forward (c.state.turn k i.θ) i.atTie
  let t := min (i.walk c.log s) (Outward.lengthToVertex (c.state.turn k i.θ) s)
  refine ⟨?_,?_⟩
  · intro _
    have htr : (alongRay s).trace⊆closure half := by
      intro z hz
      rcases ray_trace_cases s hz with h|h|⟨x,hx,h⟩
      · rw [h];exact N1_1.pt_mem_cl (by simp)
      · rw [h];exact N1_1.pole_mem_closure_half
      · rw [h];exact N1_1.pt_mem_cl (by simp)
    refine ⟨htr,?_⟩
    rw [(mapped_ends htr hC.continuous).1,N5_2.ray_along_start]
    exact hC.tip.symm
  · intro _
    let q := linePiece 0 (s.sign*t.toReal)
    have htr : q.trace⊆closure half := by
      rw [show q=linePiece 0 _ from rfl,line_trace]
      rintro _ ⟨x,hx,rfl⟩
      exact N1_1.pt_mem_cl (by simp)
    have h0 : q.start=realPt 0 := by
      rw [show q=linePiece 0 _ from rfl,←N42_1RecordOperations.linePiece_eq,N4_3Rep.start_ofRaw]
      exact congrArg realPt (zero_mul _)
    refine ⟨htr,?_⟩
    rw [(mapped_ends htr hC.continuous).1,h0]
    exact hC.tip.symm

/-- All geometric facts of a stage and its next literal step. The
vertex exclusion is for the actual current instruction, while the
new state has its actual live/complete invariant. -/
theorem step_geometry {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid)
    {u : BoundaryPlan} (hu : u.valid) {c : Outward} (hc : Geometry k b u c)
    (hLaunch : ∀ i,u[c.index]?=some i→c.state.runs k i.θ→FlowGood k c.state i.θ (c.state.strand k i.θ)) :
    c.avoidsVertices k u ∧ Geometry k b u (c.step k u) ∧
      c.state.past.trace⊆(c.step k u).state.past.trace := by
  refine ⟨?_,?_⟩
  · intro i hi hr
    have h := (hLaunch i hi hr).2.2.2.2.2.2.1
    intro a t ht htl
    exact h t ht (htl.trans (min_le_right _ _))
  by_cases hEnd : c.ended u
  · rw [Outward.step,if_pos hEnd]
    exact ⟨hc,subset_rfl⟩
  · have hlive : c.state.done=false := by
      cases h : c.state.done with
      | false => rfl
      | true => exact (hEnd (Or.inl h)).elim
    unfold Outward.step
    rw [if_neg hEnd]
    cases hi : u[c.index]? with
    | none => exact ⟨hc,subset_rfl⟩
    | some i =>
      dsimp only
      by_cases hr : c.state.runs k i.θ
      · rw [if_pos hr]
        exact flow_step hk hu hc (List.mem_of_getElem? hi) hlive (hLaunch i hi hr)
      · rw [if_neg hr]
        exact walk_step hk hb hu hc (List.mem_of_getElem? hi) hlive (fun h=>hr ⟨hlive,h⟩)

/-- The ready branch of the Borel launch event recovers the actual
strand of the frozen cursor with its own normalized field. -/
theorem launch_of_safe {k : ℝ} {u : BoundaryPlan} {c : Outward}
    {r : RecordCode} (hr : Matches r c)
    (hSafe : launchSafe k u (r,shift c.state.h (c.state.last*chi k))) :
    ∀ i,u[c.index]?=some i→c.state.runs k i.θ→FlowGood k c.state i.θ (c.state.strand k i.θ) := by
  intro i hi hs
  have hTurn := turn_matches (k:=k) (i:=i) hr
  have hready : ready (turnWord k i r) := by rw [hTurn];exact (ready_eq hs.2.1).2 hs.2
  have hidx : u[r.2.1]?=some i := by rwa [hr.2.1]
  have h := hSafe i hidx hready
  have hS : turnedSample k i (r,shift c.state.h (c.state.last*chi k))=c.state.strand k i.θ := by
    unfold turnedSample SwitchState.strand
    rw [hTurn,hr.2.2.1,N21_2.shift_shift_window]
    congr 2
    ring
  rw [hS] at h
  exact flowGood_of_carrier hr h

end IGBlueprint.Lib.N42_1StepGeometry

#print axioms IGBlueprint.Lib.N42_1StepGeometry.flowReads
#print axioms IGBlueprint.Lib.N42_1StepGeometry.walkReads
#print axioms IGBlueprint.Lib.N42_1StepGeometry.step_geometry
#print axioms IGBlueprint.Lib.N42_1StepGeometry.launch_of_safe
