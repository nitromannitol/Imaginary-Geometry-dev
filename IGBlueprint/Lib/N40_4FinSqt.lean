import IGBlueprint.Lib.N40_4FinSdt

/-!
# Node 40.4: records, logs and pasts of a switched path

`eqs_rec`: two fields with the same record after `m` pieces have the same earlier states up to the field. `eqs_past`: the same if the
traces of the pasts after each piece are the same. `log_rec`: the log of the walk of node 42.1 is a function of the record.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (atStage_succ step_flow flow_fin ftime cutStage)
open IGBlueprint.Lib.N42_4Fin

variable {k : ℝ} {ps : ℕ → Switch} {g g' : HField} {m : ℕ}

theorem live_prev (h : (sta k ps g (m + 1)).done = false) : (sta k ps g m).done = false := by
  by_contra h1
  rw [sta_succ, step_done (by simpa using h1)] at h
  exact Bool.noConfusion h

theorem live_le {j : ℕ} (hj : j ≤ m) (h : (sta k ps g m).done = false) : (sta k ps g j).done = false := by
  induction m with
  | zero => rwa [Nat.le_zero.1 hj]
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hj with h1 | rfl
    · exact ih (Nat.lt_succ_iff.1 h1) (live_prev h)
    · exact h

theorem eqs_zero : Eqs (sta k ps g 0) (sta k ps g' 0) := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Equal records, equal states.** -/
theorem eqs_rec (hF : Fair k ps g) (hF' : Fair k ps g') (h : (sta k ps g m).done = false) (h' : (sta k ps g' m).done = false)
    (hr : (sta k ps g m).record = (sta k ps g' m).record) : ∀ j ≤ m, Eqs (sta k ps g j) (sta k ps g' j) ∧
      (j < m → cta k (sta k ps g j) (ps j) = cta k (sta k ps g' j) (ps j) ∧
        ((sta k ps g j).strand k (ps j).1).readAt (cta k (sta k ps g j) (ps j)).toNNReal =
          ((sta k ps g' j).strand k (ps j).1).readAt (cta k (sta k ps g j) (ps j)).toNNReal) := by
  induction m with
  | zero =>
    intro j hj
    rw [Nat.le_zero.1 hj]
    exact ⟨eqs_zero, fun h => absurd h (lt_irrefl _)⟩
  | succ m ih =>
    have l := live_prev h
    have l' := live_prev h'
    rw [sta_succ] at h h'
    rw [sta_succ, sta_succ] at hr
    have h1 : (sta k ps g m).record = (sta k ps g' m).record := by
      have e := (live_step (hF.sound l) h).2.2.1
      have e' := (live_step (hF'.sound l') h').2.2.1
      rw [e, e'] at hr
      exact (List.append_inj' hr rfl).1
    have h2 := ih l l' h1
    have h3 := step_rec (h2 m le_rfl).1 (hF.sound l) (hF'.sound l') h h' hr
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with h4 | rfl
    · refine ⟨(h2 j (Nat.lt_succ_iff.1 h4)).1, fun _ => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 h4) with h5 | rfl
      · exact (h2 j h5.le).2 h5
      · exact ⟨h3.1, h3.2.1⟩
    · refine ⟨?_, fun h => absurd h (lt_irrefl _)⟩
      rw [sta_succ, sta_succ]; exact h3.2.2

/-- **Equal pasts, equal states.** -/
theorem eqs_past (hF : Fair k ps g) (hF' : Fair k ps g') (h : (sta k ps g m).done = false) (h' : (sta k ps g' m).done = false)
    (hp : ∀ j < m, 0 < cta k (sta k ps g j) (ps j) ∧ 0 < cta k (sta k ps g' j) (ps j) ∧
      (sta k ps g (j + 1)).past.trace = (sta k ps g' (j + 1)).past.trace) : Eqs (sta k ps g m) (sta k ps g' m) := by
  induction m with
  | zero => exact eqs_zero
  | succ m ih =>
    have l := live_prev h
    have l' := live_prev h'
    obtain ⟨p1, p2, p3⟩ := hp m (Nat.lt_succ_self m)
    have h1 := ih l l' fun j hj => hp j (hj.trans (Nat.lt_succ_self m))
    rw [sta_succ] at h h'
    rw [sta_succ, sta_succ]
    rw [sta_succ, sta_succ] at p3
    exact (step_det h1 (hF.sound l) (hF'.sound l') h h' p1 p2 p3).2.2

/-- The entry of the log. -/
def evt (x : ℝ × Stage) : WordEvent := ⟨x.1, some x.2, none, x.2.life, false, true⟩

/-- **The log of the walk is read from the record.** -/
theorem log_rec {N : ℕ} (hm : m ≤ N) (h : g ∈ Alv k ps m) : (wlk k ps N m g).log = (sta k ps g m).record.map evt := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have l : g ∈ Alv k ps m := live_prev h
    have h1 := ih (Nat.le_of_succ_le hm) l
    obtain ⟨e1, e2⟩ := wlk_eq (Nat.le_of_succ_le hm) l
    have hd : ((sta k ps g m).step k (ps m)).done = false := by have := h; unfold Alv at this; rwa [mem_ofPred_eq, sta_succ] at this
    have h3 : (wlk k ps N m g).index = m := by
      have ht : (seg ps (N + 1)).take m = seg ps m := seg_take ps (by omega)
      exact (sw_run (k := k) (b := gapHeights k) (seg ps (N + 1)) g m (by rw [seg_len]; omega) (by rw [ht]; exact l)).2.2.1
    have hi : (plan (seg ps (N + 1)))[(wlk k ps N m g).index]? = some (tn (ps m)) := by
      rw [h3]; unfold plan seg
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_range (by omega)]; rfl
    obtain ⟨hr, hlt⟩ := step_live hd
    set o := wlk k ps N m g with ho
    have ht : (tn (ps m)).test o.log (o.state.strand k (tn (ps m)).θ) = cta k (sta k ps g m) (ps m) := by
      show (ps m).2 (rcd o.log) _ = _
      rw [e1, e2]; rfl
    have hf : ftime o k (tn (ps m)) = cta k (sta k ps g m) (ps m) := by
      unfold ftime; rw [ht, e1]; exact min_eq_left hlt.le
    have hlt' : cta k (sta k ps g m) (ps m) < ⊤ := lt_of_lt_of_le hlt le_top
    have hg : Goes k (plan (seg ps (N + 1))) o := ⟨tn (ps m), hi, by rw [e1]; exact hr, by rw [hf]; exact hlt'⟩
    have hs : wlk k ps N (m + 1) g = o.step k (plan (seg ps (N + 1))) := atStage_succ m
    rw [hs, step_flow hg.not_ended hi (by rw [e1]; exact hr), flow_fin (by rw [hf]; exact hlt'), hf, ht, sta_succ, step_eq hr hlt]
    show o.log ++ [_] = (_ ++ [_]).map evt
    rw [List.map_append, ← h1, e1]
    refine congrArg (o.log ++ ·) ?_
    show [_] = [_]
    refine congrArg (fun x => [x]) ?_
    unfold evt cutStage
    rw [ite_eq_right hlt'.ne]
    have a1 : decide (((sta k ps g m).strand k (tn (ps m)).θ).life ≤ cta k (sta k ps g m) (ps m)) = false := decide_eq_false (not_le.2 hlt)
    have a2 : decide (cta k (sta k ps g m) (ps m) ≤ ((sta k ps g m).strand k (tn (ps m)).θ).life) = true := decide_eq_true hlt.le
    rw [a1, a2]
    have a3 : ((cta k (sta k ps g m) (ps m)).toNNReal : ℝ≥0∞) = cta k (sta k ps g m) (ps m) := ENNReal.coe_toNNReal hlt'.ne
    show _ = (⟨_, _, _, (((cta k (sta k ps g m) (ps m)).toNNReal : ℝ≥0) : ℝ≥0∞), false, true⟩ : WordEvent)
    rw [a3]
    rfl

/-- The new entry of the log. -/
theorem out_step (u : BoundaryPlan) (o : Outward) : (o.step k u).log = o.log ∨ ∃ i e, u[o.index]? = some i ∧
    (o.step k u).log = o.log ++ [e] ∧ (e.active.isSome → o.state.runs k i.θ ∧
      e.naturalEnd = decide ((o.state.strand k i.θ).life ≤ i.test o.log (o.state.strand k i.θ))) := by
  by_cases he : o.ended u
  · left; rw [N42_1Fin.step_ended he]
  obtain ⟨-, i, -, hi⟩ := N42_1Fin.exists_turn he
  right
  by_cases hr : o.state.runs k i.θ
  · rw [step_flow he hi hr]
    exact ⟨i, _, hi, rfl, fun _ => ⟨hr, rfl⟩⟩
  · rw [N42_1Fin.step_walk he hi hr]
    exact ⟨i, _, hi, rfl, fun h => absurd h (by simp)⟩

theorem out_len (N m : ℕ) (g : HField) : (wlk k ps N m g).log.length ≤ m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    have hs : wlk k ps N (m + 1) g = (wlk k ps N m g).step k (plan (seg ps (N + 1))) := atStage_succ m
    rw [hs]
    rcases out_step (k := k) (plan (seg ps (N + 1))) (wlk k ps N m g) with h | ⟨i, e, -, h, -⟩
    · rw [h]; omega
    · rw [h, List.length_append]; simpa using ih

theorem rec_len (h : g ∈ Alv k ps m) : (sta k ps g m).record.length = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 := ih (live_prev h)
    have hd : ((sta k ps g m).step k (ps m)).done = false := by have := h; unfold Alv at this; rwa [mem_ofPred_eq, sta_succ] at this
    obtain ⟨hr, hlt⟩ := step_live hd
    rw [sta_succ, step_eq hr hlt]
    show (_ ++ [_]).length = _
    rw [List.length_append, h1]; rfl

/-- **The log knows that the program is not finished.** -/
theorem alv_of_log {N : ℕ} (hm : m ≤ N) (h : g ∈ Alv k ps m) (hl : (wlk k ps N m g').log = (wlk k ps N m g).log) : g' ∈ Alv k ps m := by
  induction m with
  | zero => exact rfl
  | succ m ih =>
    have l : g ∈ Alv k ps m := live_prev h
    have hm' := Nat.le_of_succ_le hm
    have hlen : (wlk k ps N (m + 1) g').log.length = m + 1 := by
      rw [hl, log_rec hm h, List.length_map, rec_len h]
    have hs : ∀ g, wlk k ps N (m + 1) g = (wlk k ps N m g).step k (plan (seg ps (N + 1))) := fun g => atStage_succ m
    have hd : ((sta k ps g m).step k (ps m)).done = false := by have := h; unfold Alv at this; rwa [mem_ofPred_eq, sta_succ] at this
    have hr2 : (wlk k ps N (m + 1) g).log = (wlk k ps N m g).log ++ [evt (((ps m).1, RootData.stopped ((sta k ps g m).strand k (ps m).1)
        (N40_1Fin.tm (sta k ps g m) k (ps m))))] := by
      obtain ⟨hr, hlt⟩ := step_live hd
      rw [log_rec hm h, log_rec hm' l, sta_succ, step_eq hr hlt]
      unfold N40_1Fin.cut
      rw [List.map_append]; rfl
    rcases out_step (k := k) (plan (seg ps (N + 1))) (wlk k ps N m g') with e | ⟨i, e, e1, e2, e3⟩
    · rw [← hs] at e
      have := out_len (k := k) (ps := ps) N m g'
      rw [← e, hlen] at this
      omega
    · rw [← hs, hl, hr2] at e2
      obtain ⟨e4, e5⟩ := List.append_inj' e2 rfl
      have l' := ih hm' l e4.symm
      have e5 := List.singleton_injective e5
      rw [← e5] at e3
      obtain ⟨e6, e7⟩ := e3 rfl
      obtain ⟨f1, f2⟩ := wlk_eq hm' l'
      have h3 : (wlk k ps N m g').index = m := by
        have ht : (seg ps (N + 1)).take m = seg ps m := seg_take ps (by omega)
        exact (sw_run (k := k) (b := gapHeights k) (seg ps (N + 1)) g' m (by rw [seg_len]; omega) (by rw [ht]; exact l')).2.2.1
      have hi : (plan (seg ps (N + 1)))[(wlk k ps N m g').index]? = some (tn (ps m)) := by
        rw [h3]; unfold plan seg
        rw [List.getElem?_map, List.getElem?_map, List.getElem?_range (by omega)]; rfl
      rw [hi] at e1
      have e1 := (Option.some_injective _ e1).symm
      subst e1
      have hr : (sta k ps g' m).runs k (ps m).1 := by rw [← f1]; exact e6
      have ht : (tn (ps m)).test (wlk k ps N m g').log ((wlk k ps N m g').state.strand k (tn (ps m)).θ) = cta k (sta k ps g' m) (ps m) := by
        show (ps m).2 (rcd (wlk k ps N m g').log) _ = _
        rw [f1, f2]; rfl
      rw [ht, f1] at e7
      have hlt : cta k (sta k ps g' m) (ps m) < ((sta k ps g' m).strand k (ps m).1).life := not_le.1 (of_decide_eq_false e7.symm)
      show (sta k ps g' (m + 1)).done = false
      rw [sta_succ, step_eq hr hlt]; rfl

end IGBlueprint.Lib.N40_4Fin
