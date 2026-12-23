import IGBlueprint.Lib.N72_7FinKanWrd

/-!
# Node 72.7, `AngleStep`: the changed plan and one step of the two walks

`low a`, `lft a`: the log with the angles lowered or lifted by `a`. `sh a`: the turn with the angle lowered by `a`, which reads the lifted log. `Lk`: the relation of the
two walks. `lk_step`: one step keeps it, if the two strands are equal.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Kan

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin

variable {k a : ℝ} {c c' : Outward} {i : BoundaryTurn} {u : BoundaryPlan} {h : HField}

/-- The log with lower angles. -/
def low (a : ℝ) (l : WordLog) : WordLog := l.map fun e => ⟨e.θ - a, e.active, e.direction, e.duration, e.naturalEnd, e.used⟩

theorem low_low (a b : ℝ) (l : WordLog) : low a (low b l) = low (b + a) l := by
  unfold low
  rw [List.map_map]
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp_apply]
  congr 1; ring

theorem low_zero (l : WordLog) : low 0 l = l := by
  unfold low
  simp only [sub_zero]
  exact List.map_id' l

theorem lift_low (a : ℝ) (l : WordLog) : low (-a) (low a l) = l := by rw [low_low, add_neg_cancel, low_zero]

theorem low_lift (a : ℝ) (l : WordLog) : low a (low (-a) l) = l := by rw [low_low, neg_add_cancel, low_zero]

/-- The turn with the lower angle, which reads the lifted log. -/
def sh (a : ℝ) (i : BoundaryTurn) : BoundaryTurn := ⟨i.θ - a, i.atTie, fun r => i.test (low (-a) r), fun r => i.walk (low (-a) r)⟩

/-- The relation of the two walks. -/
structure Lk (k a : ℝ) (c c' : Outward) : Prop where
  done : c'.state.done = c.state.done
  chart : c'.state.chart = c.state.chart
  past : c'.state.past = c.state.past
  fld : c'.state.h = shift c.state.h (a * chi k)
  log : c'.log = low a c.log
  idx : c'.index = c.index
  wrd : c.state.done = false → ∀ φ, Wq (c.state.turn k φ) (c'.state.turn k (φ - a))

theorem Lk.src (h : Lk k a c c') (φ : ℝ) : shift c'.state.h ((φ - a) * chi k) = shift c.state.h (φ * chi k) := by
  rw [h.fld, N25_2Pin.shift_shift]
  congr 1; ring

theorem Lk.runs (h : Lk k a c c') (φ : ℝ) : c'.state.runs k (φ - a) ↔ c.state.runs k φ := by
  unfold SwitchState.runs
  rw [h.done]
  exact and_congr_right fun hd => (h.wrd hd φ).ready.symm

theorem Lk.ended (h : Lk k a c c') : c'.ended (u.map (sh a)) ↔ c.ended u := by
  unfold Outward.ended
  rw [h.done, h.idx, List.length_map]

/-- After a step the last angles differ by `a`. -/
theorem wq_next {v v' : Word} (h : Wq v v') (θ φ : ℝ) : Wq (turnW k v (φ - θ)) (turnW k v' (φ - a - (θ - a))) := by
  rw [sub_sub_sub_cancel_right]
  exact wq_turn h k _

theorem low_snoc (a : ℝ) (l : WordLog) (e : WordEvent) : low a (l ++ [e]) = low a l ++ [⟨e.θ - a, e.active, e.direction, e.duration, e.naturalEnd, e.used⟩] := by
  unfold low; rw [List.map_append]; rfl

theorem active_shift {v : Word} {A : Stage} (hr : Reg v A) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ A.life) (g : HField) (x : ℝ) :
    A.active k (shift g x) t = shift (A.active k g t) x := by
  have hW : Continuous A.toDrive.realDriver := hr.fr.1.comp continuous_real_toNNReal
  have hW0 : A.toDrive.realDriver 0 = 0 := by
    unfold Drive.realDriver
    rw [Real.toNNReal_zero]
    exact hr.zero
  obtain ⟨-, h2, h3, h4⟩ := hr.unzip ht
  have hu : Conf (A.unzip t) := ⟨h2, h4, h3⟩
  exact hu.pull_shift (continuousOn_const.mul (N37_3.continuousOn_logTerm hW hW0 t.coe_nonneg)) g x

theorem lk_flow (h : Lk k a c c') (hd : c.state.done = false) (hr : Reg (c.state.turn k i.θ) (c.state.strand k i.θ)) (h0 : 0 < (c.state.strand k i.θ).life)
    (hs : c'.state.strand k (i.θ - a) = c.state.strand k i.θ) : Lk k a (c.flow k i) (c'.flow k (sh a i)) := by
  have hT : (sh a i).test c'.log (c'.state.strand k (sh a i).θ) = i.test c.log (c.state.strand k i.θ) := by
    show i.test (low (-a) c'.log) (c'.state.strand k (i.θ - a)) = _
    rw [h.log, lift_low, hs]
  have hs' : c'.state.strand k (sh a i).θ = c.state.strand k i.θ := hs
  have hF : ftime c' k (sh a i) = ftime c k i := by unfold ftime; rw [hT, hs']
  rcases eq_or_ne (ftime c k i) ⊤ with ht | ht
  · rw [flow_top ht, flow_top (hF.trans ht), hT, hs', hF, h.chart, h.past, h.log, h.idx]
    refine ⟨rfl, rfl, rfl, h.fld, by rw [low_snoc]; rfl, rfl, fun h1 => absurd h1 (by simp)⟩
  · have ht' := lt_top_iff_ne_top.2 ht
    have hle : ((ftime c k i).toNNReal : ℝ≥0∞) ≤ (c.state.strand k i.θ).life := by rw [ENNReal.coe_toNNReal ht]; exact min_le_right _ _
    rw [flow_fin ht', flow_fin (hF ▸ ht'), hT, hs', hF, h.chart, h.past, h.log, h.idx]
    refine ⟨rfl, rfl, rfl, ?_, by rw [low_snoc]; rfl, rfl, fun _ φ => ?_⟩
    · show Stage.active _ k c'.state.h _ = _
      rw [h.fld]
      exact active_shift hr hle _ _
    · exact wq_next (wq_reword hr (h.wrd hd i.θ) h0 hle) _ _

theorem lk_walk (h : Lk k a c c') (hd : c.state.done = false) : Lk k a (c.goAlong k i) (c'.goAlong k (sh a i)) := by
  have hq : Wq (c.state.turn k i.θ) (c'.state.turn k (sh a i).θ) := h.wrd hd i.θ
  have hS : wside c' k (sh a i) = wside c k i := (forward_eq hq i.atTie).symm
  have hT : (sh a i).walk c'.log (wside c k i) = i.walk c.log (wside c k i) := by
    show i.walk (low (-a) c'.log) _ = _
    rw [h.log, lift_low]
  have hF : wtime c' k (sh a i) = wtime c k i := by unfold wtime; rw [hS, hT, vertex_eq hq]
  have hE : wend c' k (sh a i) = wend c k i := by unfold wend; rw [hS, hF]
  rcases eq_or_ne (wtime c k i) ⊤ with ht | ht
  · rw [walk_top ht, walk_top (hF.trans ht), hS, hT, hF, ← vertex_eq hq, h.chart, h.past, h.log, h.idx]
    exact ⟨rfl, rfl, rfl, h.fld, by rw [low_snoc]; rfl, rfl, fun h1 => absurd h1 (by simp)⟩
  · have ht' := lt_top_iff_ne_top.2 ht
    rw [walk_fin ht', walk_fin (hF ▸ ht'), hE, hS, hT, hF, ← vertex_eq hq, ← root_eq hq, h.chart, h.past, h.log, h.idx]
    refine ⟨rfl, rfl, rfl, ?_, by rw [low_snoc]; rfl, rfl, fun _ φ => wq_next (Wq.refl _) _ _⟩
    show pullAdd hWin _ _ c'.state.h = _
    rw [h.fld]
    exact (conf_shift _).pull_shift continuousOn_const _ _

/-- **One step of the two walks.** -/
theorem lk_step (h : Lk k a c c') (hg : ∀ i, u[c.index]? = some i → c.state.runs k i.θ →
      Reg (c.state.turn k i.θ) (c.state.strand k i.θ) ∧ 0 < (c.state.strand k i.θ).life ∧ c'.state.strand k (i.θ - a) = c.state.strand k i.θ) :
    Lk k a (c.step k u) (c'.step k (u.map (sh a))) := by
  by_cases he : c.ended u
  · rw [step_ended he, step_ended (h.ended.2 he)]; exact h
  have he' : ¬ c'.ended (u.map (sh a)) := fun h1 => he (h.ended.1 h1)
  obtain ⟨hd, i, -, hi⟩ := exists_turn he
  have hi' : (u.map (sh a))[c'.index]? = some (sh a i) := by rw [h.idx, List.getElem?_map, hi]; rfl
  by_cases hr : c.state.runs k i.θ
  · obtain ⟨g1, g2, g3⟩ := hg i hi hr
    rw [step_flow he hi hr, step_flow he' hi' ((h.runs i.θ).2 hr)]
    exact lk_flow h hd g1 g2 g3
  · rw [step_walk he hi hr, step_walk he' hi' fun h1 => hr ((h.runs i.θ).1 h1)]
    exact lk_walk h hd

end IGBlueprint.Lib.N72_7Fin.Kan
