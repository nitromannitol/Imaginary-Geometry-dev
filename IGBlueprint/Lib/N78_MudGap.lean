import IGBlueprint.Lib.N77_5Tips
import IGBlueprint.Lib.N78_MhdMis

/-!
# Node 78.1, `pair_agree_off`: one step between the two lines

`step_line`: under the conditional law of the second path, a fixed point of the log plane which lies on the lift of the second path lies on the
lift of the first path and on its translate by one turn. (In the chart of its lens every other point is missed by the chord.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N78_Mud

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5Tips

/-- A point between the two lines, not on both, is in the closure of one component of the gap. -/
theorem gap_comp {a : Passage} (ha : N34_3.ProperLine a) {w : ℂ}
    (hwa : w ∈ closure a.above) (hwb : w ∈ closure (a.translate 1).below)
    (hn : ¬ (w ∈ range a.pos ∧ w ∈ range (a.translate 1).pos)) :
    ∃ q ∈ a.gapRegion (a.translate 1), w ∈ closure (connectedComponentIn (a.gapRegion (a.translate 1)) q) := by
  have ha1 := translate_line ha 1
  by_cases c0 : w ∈ range a.pos
  · have c1 : w ∉ range (a.translate 1).pos := fun h => hn ⟨c0, h⟩
    have hO : w ∈ (a.translate 1).below := mem_below_of_closure ha1 hwb c1
    exact closure_comp (line29 ha) (S := a.above) (S' := a.below) (Or.inl ⟨rfl, rfl⟩)
      (fun y hy => ((sides ha).2.2.2.2 hy).1) (sides ha1).2.1 c0 hO
  have hO : w ∈ a.above := mem_above_of_closure ha hwa c0
  by_cases c1 : w ∈ range (a.translate 1).pos
  · have := closure_comp (line29 ha1) (S := (a.translate 1).below) (S' := (a.translate 1).above)
      (Or.inr ⟨rfl, rfl⟩) (fun y hy => ((sides ha1).2.2.2.2 hy).2) (sides ha).1 c1 hO
    rw [inter_comm] at this
    exact this
  · have hg : w ∈ a.gapRegion (a.translate 1) := ⟨hO, mem_below_of_closure ha1 hwb c1⟩
    exact ⟨w, hg, subset_closure (mem_connectedComponentIn hg)⟩

/-- In the chart of its lens the point is one point of the closed half plane, not an end, the same for every second path. -/
theorem lens_point {a : Passage} (ha : N34_3.ProperLine a) {l : Lens} (hl : l.incident a (a.translate 1)) {w : ℂ}
    (hwcl : w ∈ closure (points l.dom)) (hn : ¬ (w ∈ range a.pos ∧ w ∈ range (a.translate 1).pos)) :
    ∃ u ∈ closure half, u ≠ pt 0 ∧ u ≠ pole ∧ ∀ b : Passage, N34_3.ProperLine b → l.crosses b.packedLine →
      w ∈ range b.pos → u ∈ (l.traversal b.packedLine).trace := by
  obtain ⟨⟨-, hmaps, hcont, hbij, -⟩, ⟨q, hq, hdom⟩, hwalls⟩ := hl
  have hroom : packed w ∈ closure l.room :=
    image_closure_subset_closure_image N34_3.continuous_packed (mem_image_of_mem _ hwcl)
  have hex : ∃ u, u ∈ closure half ∧ l.chart u = packed w := hbij.surjOn hroom
  set u := InverseOn l.chart (closure half) (packed w) with hu_def
  have hu : u ∈ closure half ∧ l.chart u = packed w := Classical.epsilon_spec hex
  have hboth : packed w ∈ a.packedLine.trace → packed w ∈ (a.translate 1).packedLine.trace → False := fun h0 h1 =>
    hn ⟨mem_line_of_packed ha h0, mem_line_of_packed (translate_line ha 1) h1⟩
  refine ⟨u, hu.1, fun h => ?_, fun h => ?_, fun b hb hcross hwb => ?_⟩
  · have e : packed w = l.entry := by rw [← hu.2, h]; rfl
    exact hboth (e ▸ hwalls.1.1) (e ▸ hwalls.2.1.1)
  · have e : packed w = l.exit := by rw [← hu.2, h]; rfl
    exact hboth (e ▸ hwalls.1.2.1) (e ▸ hwalls.2.1.2.1)
  obtain ⟨t, ht⟩ := hwb
  have hmem : packed w ∈ (b.packedLine.between l.entry l.exit).trace := by
    rw [hcross.2.1]
    exact ⟨ht ▸ packed_mem_line hb t, hroom⟩
  have hsub : (b.packedLine.between l.entry l.exit).trace ⊆ l.chart '' closure half := by
    rw [hcross.2.1, hbij.image_eq]
    exact inter_subset_right
  have hinv := inverseOn_continuousOn (isClosed_closure.isCompact) hcont hbij.injOn
  rw [Lens.traversal, trace_map_on _ (hinv.mono hsub)]
  exact ⟨_, hmem, rfl⟩

/-- The chord of the pair word misses a point of the closed half plane which is not an end. -/
theorem word_miss {p : PairParameters} (hp : p.good) {u : Sph} (hu : u ∈ closure half) (h0 : u ≠ pt 0) (h1 : u ≠ pole) :
    ∀ᵐ c ∂chordal p.q p.word, u ∉ c.trace := by
  have hlam : 0 < lam p.q := N14_1.lam_pos' hp.1.1
  have hl : -2 < p.left := by
    have : 0 < (p.r - p.d) / lam p.q := div_pos (by linarith [hp.2.2]) hlam
    show -2 < (p.r - p.d) / lam p.q - 2
    linarith
  have hr : -2 < p.right := by
    have : 0 < p.d / lam p.q := div_pos hp.2.1 hlam
    show -2 < p.d / lam p.q - 2
    linarith
  have hc : ∀ (s : Side) (r : ℝ), 0 ≤ r → -2 < p.word.cum s r := fun s r h => by
    show -2 < (Word.adjacent p.left p.right).cum s r
    rw [cum_adj _ _ s h]
    cases s
    · exact hl
    · exact hr
  exact N78_Mhd.chordal_miss ⟨hp.1.1, hp.1.2.le⟩ (N37_3.adjacent_ready hl hr) hu h0 h1 fun s r h _ => hc s r h

/-- **One step.** A fixed point on the second line lies on the first line and on its next translate. -/
theorem step_line {p : PairParameters} (hp : p.good) {A : Curve} {M : Measure Curve} (h : pairComponents p A M) (w : ℂ) :
    ∀ᵐ B ∂M, w ∈ range (relativeLift (heldLift A) B).pos →
      w ∈ range (heldLift A).pos ∧ w ∈ range ((heldLift A).translate 1).pos := by
  obtain ⟨hcomp, hlaw, -, hae⟩ := h
  by_cases hn : w ∈ range (heldLift A).pos ∧ w ∈ range ((heldLift A).translate 1).pos
  · exact Eventually.of_forall fun _ _ => hn
  set a := heldLift A with haa
  by_cases hex : ∃ B, orderedLifts a (relativeLift a B) (A, B) ∧ w ∈ range (relativeLift a B).pos
  swap
  · filter_upwards [hae] with B hB hwb
    exact absurd ⟨B, hB.1, hwb⟩ hex
  obtain ⟨B₀, o₀, hw₀⟩ := hex
  have ha := properLine_of_line o₀.1.1
  have h01 := ordered_of o₀ 0
  rw [translate_zero, translate_zero, show (0:ℤ) + 1 = 1 from rfl] at h01
  obtain ⟨q, hq, hwq⟩ := gap_comp ha (h01.1.2.2.2 hw₀) (h01.2.2.2.1 hw₀) hn
  obtain ⟨l, hl, hld⟩ := hcomp _ ⟨q, hq, rfl⟩
  obtain ⟨u, hu, u0, u1, hpull⟩ := lens_point ha hl.1 (hld ▸ hwq) hn
  have hnull := word_miss hp hu u0 u1
  rw [← (hlaw l hl).2] at hnull
  filter_upwards [ae_of_ae_map (hlaw l hl).1 hnull, hae] with B hB hB' hwb
  exact absurd (hpull _ (properLine_of_line hB'.1.2.1.1) (hB'.2.1 l hl) hwb) hB

end IGBlueprint.Lib.N78_Mud
