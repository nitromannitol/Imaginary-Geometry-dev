import IGBlueprint.Lib.N10_7Cover

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! The first step of the first walk: it samples a stage exactly when the wall value at the
bottom is positive, and then its piece starts at the bottom end. -/

namespace IGBlueprint.Lib.N10_7

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_3Geometry

/-- With a nonpositive wall value at the bottom the first step samples no stage. -/
theorem not_stochastic_first_zero {r : SideRun} {h : HField} (hk : ordinary r.k)
    (hv : (r.u.inSide r.disk).valid) (hb : r.u.bottom ≤ 0) :
    ¬ r.stochastic h (false, 0) := by
  rintro ⟨_, hr⟩
  have hr' : (passWord r.k r.s (r.u.inSide r.disk)).ready := hr
  rw [N7_4.passWord_ready_iff hk hv] at hr'
  exact not_lt.2 hb hr'

/-- With a positive wall value at the bottom the first step samples a stage, and its piece
passes through the bottom end. -/
theorem stochastic_first_zero {r : SideRun} {h : HField} (hk : ordinary r.k)
    (hM : Middle r.M) (hf : WalkFacts r h) (hv : (r.u.inSide r.disk).valid)
    (hb : 0 < r.u.bottom) :
    r.stochastic h (false, 0) ∧ pt 0 ∈ (r.piece h (false, 0)).trace := by
  have hc : ContinuousOn r.disk.chart (closure half) :=
    N8_2Pocket.continuousOn_incident hM r.s
  have harc : (r.up h).arc.trace ⊆ closure half := hf.up_good.2.1.2.2
  have hentry : r.disk.chart (pt 0) = pt 0 := (disk_chart_ray hM).1
  have hw : ((r.up h).cursor 0).w = passWord r.k r.s (r.u.inSide r.disk) := rfl
  have hnd : ((r.up h).cursor 0).done = false := rfl
  have hrdy : ((r.up h).cursor 0).w.ready := by
    rw [hw, N7_4.passWord_ready_iff hk hv]
    exact hb
  have hlen : 0 < (r.up h).length := by
    have hmem : ((r.up h).cursor (r.up h).length).done = true :=
      Nat.sInf_mem (s := {n | ((r.up h).cursor n).done = true}) hf.up_good.1
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, hnd] at hmem
    exact Bool.false_ne_true hmem
  refine ⟨⟨hlen, hrdy⟩, ?_⟩
  have h1 := (past_step (r.up h) (hf.up_geom 0) (hf.up_geom 1) hnd (hf.up_gen 0 hnd)).2
  have h0 : ((r.up h).cursor 0).past.trace = {pt 0} := by
    have e := past_trace (r.up h) hf.up_geom hf.up_gen 0 (fun n hn => absurd hn (Nat.not_lt_zero n))
    rw [e]
    have : (⋃ n ∈ Iio (0 : ℕ), (segment (r.up h) n).trace) = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨n, hn, _⟩ := mem_iUnion₂.1 hx
      exact Nat.not_lt_zero n hn
    rw [this, insert_empty_eq]
  have hmem : pt 0 ∈ (segment (r.up h) 0).trace := by
    have hcon : IsPreconnected ((r.up h).cursor 1).past.trace :=
      isPreconnected_Icc.image _ (N1_2.continuousOn_run _)
    have hcl : IsClosed (segment (r.up h) 0).trace :=
      (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run _)).isClosed
    have hne : (segment (r.up h) 0).trace.Nonempty :=
      ⟨_, mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)⟩
    rw [h1, h0] at hcon
    obtain ⟨x, _, hx0, hxs⟩ := isPreconnected_closed_iff.1 hcon {pt 0} _ isClosed_singleton hcl
      Subset.rfl ⟨pt 0, Or.inl rfl, rfl⟩
      (hne.imp fun x hx => ⟨Or.inr hx, hx⟩)
    rw [mem_singleton_iff] at hx0
    exact hx0 ▸ hxs
  have hsub : (segment (r.up h) 0).trace ⊆ closure half :=
    (segment_trace_subset (r.up h) hf.up_geom hf.up_gen hlen).trans harc
  have hpiece : (r.piece h (false, 0)).trace = r.disk.chart '' (segment (r.up h) 0).trace := by
    show ((segment (r.up h) 0).map r.disk.chart).trace = _
    exact curve_trace_map isClosed_closure.isCompact hc hsub
  rw [hpiece]
  exact ⟨pt 0, hmem, hentry⟩

theorem pt_zero_mem_bottom_near (d : ℝ) : pt 0 ∈ End.bottom.near d := by
  show low (-d) (End.bottom.turn (pt 0))
  exact Or.inl (by simp [End.turn])

end IGBlueprint.Lib.N10_7
