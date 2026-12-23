import IGBlueprint.Lib.N65_1FinStp
import IGBlueprint.Lib.N59_1FinTrk
import IGBlueprint.Lib.N59_1FinTrkSpl
import IGBlueprint.Lib.N47_3FinOne
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N10_9MsFin

/-!
# Node 65.1, the glue: the run of the plan

`cut_test`, `run_one`: the cut stops the first line at its first time `t'` in the disk; the state there.
`run_two`: the held turn is one flow stage; its past is the old past followed by the image of the whole line. `after_join'`: the rest of a join.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Reg StrandOK Geo ftime flow_fin flow_top step_flow)
open IGBlueprint.Lib.N47_3Fin (hitTurn HP mv logG robT robT_eq eta_im mem_cl)
open IGBlueprint.Lib.N59_1Fin (outward_eq path_seg)

variable {d : Fusion} {c : Candidate} {m : ℚ × ℚ × ℚ} {b : ℝ} {t' : ℝ≥0}

theorem disk_closed (m : ℚ × ℚ × ℚ) : IsClosed (disk m) :=
  ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed

theorem Fit.valid (hF : Fit d c) : c.valid d.K d.w := by obtain ⟨r, h⟩ := hF.late; exact h.valid

theorem Fit.slit (hF : Fit d c) : N47_2Fin.Slit (slt d c) (c.walks d.K d.w d.g) := by obtain ⟨r, h⟩ := hF.late; exact h.slit

theorem outward_cont (hF : Fit d c) : Continuous c.outward := by
  rw [outward_eq hF.valid.1 hF.valid.2.1]; exact N5_2.continuous_translate _

theorem place_cont (hF : Fit d c) : ContinuousOn (place d c) (closure half) :=
  (outward_cont hF).comp_continuousOn hF.slit.geo.cont

/-- The state behind the cut. -/
structure Cutd (d : Fusion) (c : Candidate) (t' : ℝ≥0) (q : Outward) : Prop where
  done : q.state.done = false
  index : q.index = 1
  last : q.state.last = (Fusion.side d).θ
  chart : q.state.chart = (str d c).zipChart t'
  past : q.state.past = (str d c).segment t'
  log : ∃ e, q.log.getLast? = some e ∧ 0 < e.duration ∧ e.active.isSome ∧ e.naturalEnd = false

/-- The test of the cut. -/
theorem cut_test (hF : Fit d c) (hC : IsCut d c m t') :
    (shiftT (slt d c).log (cutT c (Fusion.side d) m)).test [] (str d c) = t' := by
  have hreg := hF.ok.reg
  have hc : ContinuousOn (fun z : ℂ => place d c (pt z)) {z | 0 ≤ z.im} :=
    (place_cont hF).comp OnePoint.continuous_coe.continuousOn fun z hz => mem_cl hz
  have hG : ∀ z : HP, logG c.outward ((slt d c).log ++ []) z = place d c (pt z) := fun z => by
    unfold logG
    rw [List.append_nil, hF.log z]; rfl
  show robT (disk m) (logG c.outward ((slt d c).log ++ [])) (str d c).η = _
  rw [robT_eq (disk_closed m) hc hG hreg.cont (eta_im hreg)]
  unfold HitProgram.firstHit
  refine le_antisymm (sInf_le ⟨t', hC.first.1, rfl⟩) (le_sInf ?_)
  rintro _ ⟨s, hs, rfl⟩
  exact ENNReal.coe_le_coe.2 (hC.first.2 hs)

/-- **The run stops at the time `t'`.** -/
theorem run_one (hF : Fit d c) (hC : IsCut d c m t') (hl : (t' : ℝ≥0∞) < (str d c).life) : Cutd d c t' (run d c m b 1) := by
  set i := shiftT (slt d c).log (cutT c (Fusion.side d) m) with hi
  have hreg := hF.ok.reg
  have e1 : run d c m b 1 = (ini d c).flow (dual d.K) i := by
    show Outward.step (dual d.K) [i, heldT d b] (ini d c) = _
    refine step_flow (fun h => ?_) rfl hF.runs
    rcases h with h | h
    · exact Bool.false_ne_true h
    · exact absurd h (by show ¬ 2 ≤ 0; norm_num)
  have e2 : i.test (ini d c).log ((ini d c).state.strand (dual d.K) i.θ) = t' := cut_test hF hC
  have e3 : ftime (ini d c) (dual d.K) i = t' := by
    unfold ftime; rw [e2]; exact min_eq_left hl.le
  have e4 : ftime (ini d c) (dual d.K) i < ⊤ := by rw [e3]; exact ENNReal.coe_lt_top
  have e5 : (ini d c).state.chart = id := N42_1Fin.translate_zero
  have e6 : (ini d c).state.strand (dual d.K) i.θ = str d c := rfl
  rw [e1, flow_fin e4, e3, e2, e6]
  have hseg : ((str d c).segment t').start = pt 0 := N47_3Fin.seg_start hreg
  refine ⟨rfl, ?_, rfl, ?_, ?_, _, List.getLast?_concat, ?_, rfl, ?_⟩
  · show (if (t' : ℝ≥0∞) ≤ (str d c).life then (ini d c).index + 1 else _) = 1
    rw [ite_eq_left hl.le]; rfl
  · show (ini d c).state.chart ∘ (str d c).zipChart (t' : ℝ≥0∞).toNNReal = _
    rw [e5, ENNReal.toNNReal_coe]; rfl
  · show (ini d c).state.past.join (((str d c).segment (t' : ℝ≥0∞).toNNReal).map (ini d c).state.chart) = _
    rw [e5, N1_1.map_id, ENNReal.toNNReal_coe]
    have h1 : (ini d c).state.past = Curve.const ((str d c).segment t').start := by
      rw [hseg]; exact congrArg Curve.const N7_3Fin.realPt_zero
    rw [h1, N7_4Fin.const_join_all]
  · exact ENNReal.coe_pos.2 hC.pos
  · exact decide_eq_false (not_le.2 hl)

/-- **The held turn.** -/
theorem run_two {q : Outward} (hq : Cutd d c t' q) (hr : run d c m b 1 = q) (hrun : q.state.runs (dual d.K) (heldT d b).θ)
    {v : Word} {s : Side} (hok : SideOK (dual d.K) s v (q.state.strand (dual d.K) (heldT d b).θ)) :
    run d c m b 2 = q.flow (dual d.K) (heldT d b) ∧
      (run d c m b 2).state.past = q.state.past.join ((q.state.strand (dual d.K) (heldT d b).θ).path.map q.state.chart) := by
  have e1 : run d c m b 2 = q.flow (dual d.K) (heldT d b) := by
    have h1 : run d c m b 2 = Outward.step (dual d.K) [shiftT (slt d c).log (cutT c (Fusion.side d) m), heldT d b] (run d c m b 1) := rfl
    rw [h1, hr]
    refine step_flow (fun h => ?_) (by rw [hq.index]; rfl) hrun
    rcases h with h | h
    · rw [hq.done] at h; exact Bool.false_ne_true h
    · rw [hq.index] at h; exact absurd h (by show ¬ 2 ≤ 1; norm_num)
  refine ⟨e1, ?_⟩
  rw [e1]
  have e2 : ftime q (dual d.K) (heldT d b) = (q.state.strand (dual d.K) (heldT d b).θ).life := by
    unfold ftime; exact min_eq_right le_top
  rcases lt_or_eq_of_le (le_top : ftime q (dual d.K) (heldT d b) ≤ ⊤) with ht | ht
  · rw [flow_fin ht, e2, path_seg hok.reg hok.pos (by rwa [e2] at ht)]
  · rw [flow_top ht]

/-- The rest of a join. -/
theorem after_join' {P Y : Curve} (h : P.finish = Y.start) (hP : P.trace.Nontrivial) : (P.join Y).after P = Y := by
  obtain ⟨a, ha, e1, e2⟩ := N60_4Fin.join_split h
  have h3 : 0 < N1_1.Lc (P.join Y) := by
    rcases (N1_1.Lc_nonneg (P.join Y)).lt_or_eq with h4 | h4
    · exact h4
    · exfalso
      obtain ⟨_, hx, _, hy, hxy⟩ := hP
      rw [← e1, N60_4Fin.part_tr _ le_rfl ha.1 ha.2] at hx hy
      obtain ⟨s, -, rfl⟩ := hx
      obtain ⟨r, -, rfl⟩ := hy
      exact hxy (N10_9Fin.run_const h4.symm s r)
  have h4 := N1_1.after_part (P.join Y) ha h3
  rwa [e1, e2] at h4

end IGBlueprint.Lib.N65_1Fin
