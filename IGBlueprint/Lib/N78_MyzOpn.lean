import IGBlueprint.Lib.N78_MyzTxt
import IGBlueprint.Lib.N78_MyzEnt
import IGBlueprint.Lib.N6_3Box
import IGBlueprint.Lib.DefectA06Cut

/-!
# Node 78.1, `WordStepT`: how the terminal word opens

`opensStep : OpensStep K`. The tip is off the edge, so the terminal word has at the tip the weights of the word of the chamber. If the second path moves this is the word of the line, and
the stub, a piece of the held path, cannot be in the lens: the tip is not read on the second path (`CutGood`). If the first path moves and the line is not stopped, then the tip
is read on the held path, so the entrance is not the start and the word is that of the line. If it is stopped, the entrance is the start, and the marks are away from 0.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Myz
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy
open IGBlueprint.Lib.N78_Muf (wOf)

attribute [-instance] IGBlueprint.curveTopology

/-- The data of a successful trial: a cut whose tip is off the second path, and a pair of lifted crossings. -/
theorem wOf_spec {e : Exp} {δ : Decor} {u D : ℝ} {j : Bool} {x : DirectedPair} {γ : Ray × Ray} (h : Succeeds e δ u D x γ) :
    let I := (wOf e δ u D j x γ).1
    I.marked ∧ I.separated ∧ I.stub.finish ∉ x.2.trace ∧ ∃ B : DirectedPair, crossProp I x B ∧ (wOf e δ u D j x γ).2 = pr B j := by
  obtain ⟨-, -, ⟨-, htip, hI, -, -⟩, -⟩ := id h
  have h1 : cutProp (obs e δ x γ) x (u - (cutLevel u D (obs e δ x γ) : ℝ)) (cut (obs e δ x γ) x (u - (cutLevel u D (obs e δ x γ) : ℝ))) :=
    Classical.epsilon_spec hI
  set I := cut (obs e δ x γ) x (u - (cutLevel u D (obs e δ x γ) : ℝ)) with hIdef
  have h2 : crossProp I x (Classical.epsilon (crossProp I x)) := Classical.epsilon_spec h1.2.2.2.2.2.2
  have h3 : wOf e δ u D j x γ = (I, pr (Classical.epsilon (crossProp I x)) j) := by
    show cxW j (trialMap e δ u D x γ 0) = _
    unfold trialMap
    rw [dite_eq_left h]
    rfl
  rw [h3]
  exact ⟨h1.2.2.2.1, h1.2.2.2.2.1, by rw [h1.2.1]; exact htip, _, h2, rfl⟩

/-- The start of the lens of the seeds is read on the held path. -/
theorem lens_start {x : DirectedPair} (hx : orderedLifts (liftA x) (liftB x) x) {j : Bool} {z : ℂ} (hz : Holds (pr x j) z) :
    look (lensAtSeed (pr x j) z) (pt 0) ∈ (pr x j).trace := by
  have h1 : ∃ l, gapLensProp (heldLift (pr x j)) (liftSeed (heldLift (pr x j)) z) l := (Classical.epsilon_spec hz).2
  have h2 : gapLensProp (heldLift (pr x j)) (liftSeed (heldLift (pr x j)) z) (lensAtSeed (pr x j) z) := Classical.epsilon_spec h1
  have h3 : ∃ a : Passage, a.lifts (pr x j) := by
    cases j
    · exact ⟨_, hx.1⟩
    · exact ⟨_, hx.2.1⟩
  exact look_start (SeedM.held_norm h3.choose_spec).1 h2.1

/-- The head of a live line misses the edge. -/
theorem head_off {S : Stop} {E : Set Sph} {X : Curve} (h : S.alive E X) : Disjoint (S.head X).trace E := by
  cases S with
  | none =>
    show Disjoint (Curve.const (pt 0)).trace E
    rw [DefectA06.trace_const, disjoint_singleton_left]; exact h
  | some S =>
    rw [show Stop.head (some S) X = S.cut X from ite_eq_left h.1.1]; exact h.2.1

theorem opensStep (K : Cond) : OpensStep K := by
  intro p P hp hP u hu δ hm hf ht e D j
  refine ⟨univ, fun S => Eventually.of_forall fun _ => mem_univ _, ?_⟩
  filter_upwards [N77_1Fin.lifts_ordered p P hP] with x hx hs
  intro Cn hCn S hS
  refine Eventually.of_forall fun h hK x' γ hW => ?_
  intro hGo hEd ha hT D₀ hD₀ hne v hv F hF s
  have hsp := wOf_spec (j := j) hW.2.1
  set w := wOf e δ u D j x' γ
  set E := edgeOf (lensM e j x) (obs e δ x' γ)
  set r := recAt p e j x Cn S h
  obtain ⟨-, hsuc, hpr, -, -, -, -⟩ := hW
  obtain ⟨hI, hsep, htip, B, hB, hw⟩ := hsp
  obtain ⟨hcr, -, -, hl1, hl2, -⟩ := hB
  -- the tip
  have hth : r.2 = S.head (lineAt p j h) := N6_3Box.through_eq_self ((head_off ha).mono_right hEd.1)
  have hoff : r.2.finish ∉ E := fun h1 => disjoint_left.1 (head_off ha) (hth ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) h1
  have h0 : pt 0 ∈ closure half := N78_2Mark.realPt_mem_closure 0
  have hch : D₀.chart (pt 0) = D₀.enter := (N79_1Rul.chart_strip hD₀.2.1).1.2.1
  have hen : D₀.enter ∉ w.1.oneEdge := fun h1 => hoff (hF.start ▸ (hF.edge _ h0).2 (hch.symm ▸ h1))
  have hcum : v.cum s 0 = (w.1.word p (!j) w.2 D₀).cum s 0 := by
    refine hv.2.1 s 0 le_rfl ?_
    rw [mul_zero]; exact hch.symm ▸ hen
  have hlook : look (lensM e j x) r.2.finish = w.1.logPoint (value D₀.enter) := by
    rw [← hF.start, hF.same _ h0, hch]
  have hstop : ∀ S' : PrefixStop, S = some S' → r.2.finish ∈ half ∧ w.1.logPoint (value D₀.enter) = w.1.stub.finish := by
    rintro S' rfl
    have h1 : r.2 = S'.cut (lineAt p j h) := hth.trans (ite_eq_left ha.1.1)
    exact ⟨h1 ▸ ha.2.2, by rw [← hlook, hth]; exact hT.2 (Option.some_ne_none _)⟩
  have hnone : S = none → r.2.finish = pt 0 := by
    intro h1
    have h2 : r.2.finish ∈ (Curve.const (pt 0)).trace := by rw [hth, h1]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    rwa [DefectA06.trace_const] at h2
  have hz : pt 0 ∉ half := StrongMarkov.pt_zero_not_mem_half
  have ho : w.1.ordered B := hcr.1
  rw [hcum]
  cases j
  · -- the second path moves
    have hA : w.2 = B.1 := hw
    rcases S with _ | S'
    · rw [ite_eq_left (hnone rfl)]; rfl
    · refine absurd ?_ htip
      rw [← (hstop S' rfl).2]
      exact enter_read (s := true) (A := w.2) (B := B.2) hI hsep (by rw [hA]; exact ho) hl2 hD₀ hne
  · -- the first path moves
    have hA : w.2 = B.2 := hw
    have ho' : w.1.ordered (B.1, w.2) := by rw [hA]; exact ho
    have hl2' : logCrossing w.1 true x'.2 w.2 := by rw [hA]; exact hl2
    rcases S with _ | S'
    · rw [ite_eq_left (hnone rfl)]
      have hns : D₀.enter ≠ w.1.start false := fun h1 => by
        refine htip ?_
        have h2 := lens_start hx hs.1
        have h3 : x'.2 = x.2 := hpr
        rw [hnone rfl, h1] at hlook
        have h4 : w.1.logPoint (value (w.1.start false)) = w.1.stub.finish := hI.2.2.2.2.2.1
        rw [h3, ← h4, ← hlook]; exact h2
      have e : w.1.word p (!true) w.2 D₀ = p.swap.word := (ite_eq_right (t := p.word) Bool.false_ne_true).trans (ite_eq_right hns)
      rw [e]; rfl
    · obtain ⟨h1, h2⟩ := hstop S' rfl
      rw [ite_eq_right fun h3 : r.2.finish = pt 0 => hz (h3 ▸ h1)]
      exact special_cum (B := B.1) hI ho' hl2' hD₀ htip (enter_start (B := B.1) hI ho' hl2' hD₀ htip h2) s

end IGBlueprint.Lib.N78_Myz
