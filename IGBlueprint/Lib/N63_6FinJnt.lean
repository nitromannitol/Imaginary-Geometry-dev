import IGBlueprint.Lib.N63_6FinCut
import IGBlueprint.Lib.N62_7FinFac
import IGBlueprint.Lib.N62_7FinWnd
import IGBlueprint.Lib.N43_3FinSym
import IGBlueprint.Lib.N62_7FinAsm

/-!
# Node 63.6: the joined curves

`copy_ends`: the ends of a copy of a plain chord. `joined`: the stem with its first copies. `joined_agree`: agreement of the stems and
of the copies gives agreement of the joined curves; `joined_out`: after an exit of the stem nothing else matters.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit width_pos place_facts target_pole target_zero completed)

/-- The stem with its first `j` copies. -/
def joined (a : Arrival) (j : ℕ) : Curve := ((List.range j).map (cpy a)).foldl Curve.join a.stem

theorem joined_succ (a : Arrival) (j : ℕ) : joined a (j+1) = (joined a j).join (cpy a j) := by
  unfold joined
  rw [List.range_succ, List.map_append, List.foldl_append]
  rfl

theorem joined_zero (a : Arrival) : joined a 0 = a.stem := rfl

theorem joined_completed (a : Arrival) : completed N43_3Fin.flip N47_2Fin.jointGraph a = joined a (a.turns+1) := rfl

theorem index_turns {a b : Arrival} (E E' : SharedEnd) (h : E.integer a = E'.integer b) : a.turns = b.turns := by
  unfold SharedEnd.integer at h
  unfold Arrival.turns
  cases E.ori <;> cases E'.ori <;> simp only [Side.select] at h <;> split_ifs <;> omega

/-- The ends and the trace of the image of a curve in the closed half-plane. -/
theorem map_ends {c : Curve} {f : SphereMap} (hc : c.trace ⊆ closure half) (hf : ContinuousOn f (closure half)) :
    (c.map f).start = f c.start ∧ (c.map f).finish = f c.finish ∧ (c.map f).trace = f '' c.trace := by
  refine ⟨?_, ?_, N19_2.trace_map_eq hc hf⟩
  · rw [N17_2Chart.map_eq isClosed_closure.isCompact hc hf, N4_3Rep.start_ofRaw]
    show f (c.rep 0) = f (c.run ((0 : unitInterval) : ℝ)); rw [N1_2.run_eq_rep]
  · rw [N17_2Chart.map_eq isClosed_closure.isCompact hc hf, N4_3Rep.finish_ofRaw]
    show f (c.rep 1) = f (c.run ((1 : unitInterval) : ℝ)); rw [N1_2.run_eq_rep]

/-- A plain chord in the slit. -/
theorem slt_ends {a : Arrival} (S : Slit a.stem a.z a.x a.port a.seam) {j : ℕ} (hc : Plain (chd a j)) :
    (slt a j).start = pt 0 ∧ (slt a j).finish = (if j < a.turns then realPt (-a.width) else pole) ∧ (slt a j).trace ⊆ closure half ∧
      (slt a j).trace = (if j < a.turns then targetMap (-a.width) else id) '' (chd a j).trace := by
  have hw := width_pos S
  have hs : slt a j = if j < a.turns then (chd a j).map (targetMap (-a.width)) else chd a j := rfl
  rw [hs]
  split_ifs with h
  · have hT := N47_2Fin.turn_target (neg_ne_zero.2 hw.ne')
    obtain ⟨h1, h2, h3⟩ := map_ends hc.sub hT.cont.continuousOn
    refine ⟨by rw [h1, hc.start, target_zero hw], by rw [h2, hc.finish, target_pole], ?_, h3⟩
    rw [h3]; exact image_subset_iff.2 fun q hq => hT.maps' (hc.sub hq)
  · exact ⟨hc.start, hc.finish, hc.sub, (image_id _).symm⟩

theorem place_maps {a : Arrival} (S : Slit a.stem a.z a.x a.port a.seam) (s : Side) :
    MapsTo (a.place s) (closure half) (closure half) := S.mapsTo.comp (N62_7Fin.turn_entry a s).maps'

/-- **The ends of a copy.** -/
theorem copy_ends {a : Arrival} (S : Slit a.stem a.z a.x a.port a.seam) {j : ℕ} (hc : Plain (chd a j)) :
    (cpy a j).start = realPt a.x ∧ (j < a.turns → (cpy a j).finish = realPt a.x) ∧ (cpy a j).trace ⊆ closure half := by
  obtain ⟨p1, p2, p3, -⟩ := place_facts S a.chosen
  obtain ⟨h1, h2, h3, -⟩ := slt_ends S hc
  obtain ⟨g1, g2, g3⟩ := map_ends h3 p1
  have e : cpy a j = (slt a j).map (a.place a.chosen) := rfl
  rw [e]
  refine ⟨by rw [g1, h1, p2], fun h => by rw [g2, h2, ite_eq_left h, p3], ?_⟩
  rw [g3]; exact image_subset_iff.2 fun q hq => place_maps S _ (h3 hq)

/-- What is used about the pieces of one completed curve. -/
structure Pcs (a : Arrival) : Prop where
  slit : Slit a.stem a.z a.x a.port a.seam
  plain : ∀ j ≤ a.turns, Plain (chd a j)

theorem Pcs.joined {a : Arrival} (h : Pcs a) {j : ℕ} (hj : j ≤ a.turns + 1) :
    (joined a j).trace ⊆ closure half ∧ (j ≤ a.turns → (joined a j).finish = realPt a.x) := by
  induction j with
  | zero => exact ⟨h.slit.trace_sub.trans sdiff_subset, fun _ => h.slit.finish⟩
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨c1, c2, c3⟩ := copy_ends h.slit (h.plain j (by omega))
    have hj1 := h2 (by omega)
    have e := hj1.trans c1.symm
    rw [joined_succ]
    refine ⟨by rw [N7_3Fin.trace_join e]; exact union_subset h1 c3, fun hj' => ?_⟩
    rw [N43_3Fin.join_finish e]; exact c2 (by omega)

theorem Pcs.glue {a : Arrival} (h : Pcs a) {j : ℕ} (hj : j ≤ a.turns) :
    (N63_6Fin.joined a j).finish = (cpy a j).start :=
  ((h.joined (by omega)).2 hj).trans (copy_ends h.slit (h.plain j hj)).1.symm

variable {E E' : SharedEnd} {O : Region} {a b : Arrival}

/-- **Agreement of the pieces gives agreement of the joined curves.** -/
theorem joined_agree (r : Rm E O) (r' : Rm E' O) (h : Pcs a) (h' : Pcs b) (ht : a.turns = b.turns)
    (h0 : AgreeStop E E' O a.stem b.stem) (hc : ∀ j ≤ a.turns, AgreeStop E E' O (cpy a j) (cpy b j)) {j : ℕ}
    (hj : j ≤ a.turns + 1) : AgreeStop E E' O (joined a j) (joined b j) := by
  induction j with
  | zero => exact h0
  | succ j ih =>
    have hj1 : j ≤ a.turns := by omega
    rw [joined_succ, joined_succ]
    exact (ih (by omega)).join r r' (hc j hj1) (h.glue hj1) (h'.glue (ht ▸ hj1)) (h.joined (by omega)).1
      (copy_ends h.slit (h.plain j hj1)).2.2 (h'.joined (by omega)).1 (copy_ends h'.slit (h'.plain j (ht ▸ hj1))).2.2

/-- **After an exit of the stem the later pieces do not matter.** -/
theorem joined_out (r : Rm E O) (h : Pcs a) (h0 : ¬ a.stem.trace ⊆ E.room O) {j : ℕ} (hj : j ≤ a.turns + 1) :
    E.stop O (joined a j) = E.stop O a.stem ∧ ¬ (joined a j).trace ⊆ E.room O := by
  induction j with
  | zero => exact ⟨rfl, h0⟩
  | succ j ih =>
    have hj1 : j ≤ a.turns := by omega
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [joined_succ, N7_3Fin.trace_join (h.glue hj1), r.stop_join_out (h.glue hj1) (h.joined (by omega)).1 h2
      (copy_ends h.slit (h.plain j hj1)).2.2]
    exact ⟨h1, fun h3 => h2 (subset_union_left.trans h3)⟩

end IGBlueprint.Lib.N63_6Fin
