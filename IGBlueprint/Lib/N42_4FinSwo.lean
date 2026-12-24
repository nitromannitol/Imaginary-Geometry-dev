import IGBlueprint.Lib.N42_4FinRld
import IGBlueprint.Lib.N40_1FinPre
import IGBlueprint.Lib.N34_5FinAsmO

/-!
# Node 42.4: switched paths with own tests as walks

`plan l`: the walk with the angles and tests of the switching program `l`; its tests read the record from the log (`rcd`).
`sw_run`: as long as the switching program is not finished, both are in the same state.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (ftime flow_fin step_flow atStage_succ zeroStage cutStage)

/-- The record of a log. -/
def rcd (r : WordLog) : SwitchRecord := r.map fun e => (e.θ, e.active.getD zeroStage)

theorem measurable_rcd : Measurable rcd := by
  refine measurable_lmap ?_
  have h : Measurable fun e : WordEvent => (e.θ, e.active, e.direction, e.duration, e.naturalEnd, e.used) := comap_measurable _
  refine (measurable_fst.comp h).prodMk ?_
  have h2 : Measurable fun o : Option Stage => o.getD zeroStage := N34_5Fin.meas_opt measurable_id
  exact h2.comp ((measurable_fst.comp measurable_snd).comp h)

/-- The turn of a switch. -/
def tn (i : Switch) : BoundaryTurn := ⟨i.1, .right, fun r a => i.2 (rcd r) a, fun _ _ => ⊤⟩

def plan (l : List Switch) : BoundaryPlan := l.map tn

theorem tn_valid {i : Switch} (h : OwnTest.valid i.2) : (tn i).valid :=
  ⟨h.1.comp ((measurable_rcd.comp measurable_fst).prodMk measurable_snd), measurable_const, fun _ a b t hab => h.2 _ a b t hab⟩

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {i : Switch} {c : SwitchState} {o : Outward}

theorem step_done (hc : c.done = true) : (c.step k i).done = true := by
  unfold SwitchState.step
  rw [ite_eq_right fun h : c.runs k i.1 => Bool.noConfusion (hc.symm.trans h.1)]

/-- A step which does not finish the program is a cut before the lifetime. -/
theorem step_live (hd : (c.step k i).done = false) : c.runs k i.1 ∧ i.2 c.record (c.strand k i.1) < (c.strand k i.1).life := by
  have hr : c.runs k i.1 := by
    by_contra hr
    unfold SwitchState.step at hd
    rw [ite_eq_right hr] at hd
    exact Bool.noConfusion hd
  refine ⟨hr, ?_⟩
  unfold SwitchState.step at hd
  rw [ite_eq_left hr] at hd
  by_contra hlt
  have h1 : (c.strand k i.1).life ≤ i.2 c.record (c.strand k i.1) := not_lt.1 hlt
  unfold SwitchState.advance at hd
  by_cases h2 : min (i.2 c.record (c.strand k i.1)) (c.strand k i.1).life = ⊤
  · simp only [h2, ite_true] at hd
    exact Bool.noConfusion hd
  · simp only [h2, ite_false, h1, decide_true] at hd
    exact Bool.noConfusion hd

/-- The state after a cut before the lifetime. -/
theorem step_eq (hr : c.runs k i.1) (hlt : i.2 c.record (c.strand k i.1) < (c.strand k i.1).life) :
    c.step k i = N40_1Fin.cut c k i := by
  unfold SwitchState.step
  rw [ite_eq_left hr]
  unfold SwitchState.advance
  have h4 : min (i.2 c.record (c.strand k i.1)) (c.strand k i.1).life = i.2 c.record (c.strand k i.1) := min_eq_left hlt.le
  have h5 : i.2 c.record (c.strand k i.1) ≠ ⊤ := hlt.ne_top
  simp only [h4, h5, ite_false, not_le.2 hlt, decide_false]
  rfl

theorem sw_step (h : o.state = c) (hl : rcd o.log = c.record) (hi : u[o.index]? = some (tn i)) (hd : (c.step k i).done = false) :
    Goes k u o ∧ (o.step k u).state = c.step k i ∧ rcd (o.step k u).log = (c.step k i).record ∧ (o.step k u).index = o.index + 1 ∧
      ∃ e, (o.step k u).log.getLast? = some e ∧ e.duration = i.2 c.record (c.strand k i.1) ∧ e.active.isSome ∧ e.naturalEnd = false := by
  subst h
  obtain ⟨hr, hlt⟩ := step_live hd
  have ht : (tn i).test o.log (o.state.strand k (tn i).θ) = i.2 o.state.record (o.state.strand k i.1) := by
    show i.2 (rcd o.log) _ = _
    rw [hl]; rfl
  have hf : ftime o k (tn i) = i.2 o.state.record (o.state.strand k i.1) := by
    unfold ftime; rw [ht]; exact min_eq_left hlt.le
  have hg : Goes k u o := ⟨tn i, hi, hr, by rw [hf]; exact lt_of_lt_of_le hlt le_top⟩
  have e1 := step_flow hg.not_ended hi hr
  rw [flow_fin (by rw [hf]; exact lt_of_lt_of_le hlt le_top), hf, ht] at e1
  rw [e1, step_eq hr hlt]
  refine ⟨hg, rfl, ?_, ite_eq_left hlt.le, _, List.getLast?_concat, rfl, rfl, decide_eq_false (not_le.2 hlt)⟩
  show rcd (o.log ++ [_]) = o.state.record ++ [_]
  unfold rcd at hl ⊢
  rw [List.map_append, hl]
  refine congrArg (o.state.record ++ ·) ?_
  show [_] = [_]
  refine congrArg (fun x => [x]) ?_
  show (i.1, cutStage _ _) = _
  unfold cutStage
  rw [ite_eq_right hlt.ne_top]; rfl

/-- **The walk of a switching program.** -/
theorem sw_run (l : List Switch) (g : HField) : ∀ m ≤ l.length, ((SwitchState.start k b 0 g).run k (l.take m)).done = false →
    (Outward.atStage k b (plan l) g m).state = (SwitchState.start k b 0 g).run k (l.take m) ∧
      rcd (Outward.atStage k b (plan l) g m).log = ((SwitchState.start k b 0 g).run k (l.take m)).record ∧
      (Outward.atStage k b (plan l) g m).index = m ∧ ∀ j < m, Goes k (plan l) (Outward.atStage k b (plan l) g j) := by
  intro m
  induction m with
  | zero => exact fun _ _ => ⟨rfl, rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm hd
    have e : (SwitchState.start k b 0 g).run k (l.take (m + 1)) = ((SwitchState.start k b 0 g).run k (l.take m)).step k l[m] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hm]
      exact N40_1Fin.run_snoc _ _ _ _
    rw [e] at hd ⊢
    have hd0 : ((SwitchState.start k b 0 g).run k (l.take m)).done = false := by
      by_contra h
      rw [step_done (by simpa using h)] at hd
      exact Bool.noConfusion hd
    obtain ⟨h1, h2, h3, h4⟩ := ih (Nat.le_of_succ_le hm) hd0
    obtain ⟨g1, g2, g3, g4, -⟩ := sw_step (u := plan l) h1 h2 (by
      rw [h3]; unfold plan; rw [List.getElem?_map, List.getElem?_eq_getElem hm]; rfl) hd
    rw [atStage_succ]
    refine ⟨g2, g3, by rw [g4, h3], fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · exact h4 j h
    · exact g1

end IGBlueprint.Lib.N42_4Fin
