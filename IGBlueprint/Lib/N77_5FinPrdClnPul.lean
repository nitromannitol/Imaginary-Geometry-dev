import IGBlueprint.Lib.N77_5FinPrdClnChn

/-!
# 77.5, clean ribbons: the second path at a point on one of the two lifts only

`Bad z a b`: over the point `z` the line `b` meets exactly one of `a` and its translate. `no_bad`: under the conditional law of the second
path this does not happen, for a fixed point `z`. (The proof of `N77_5Tips.single_visit_notMem`, with only the two neighbouring lifts.)
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N77_5FinPrd.Cln

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd IGBlueprint.Lib.N77_5Tips

/-- The point is on exactly one of the two lines. -/
def One (a : Passage) (w : ℂ) : Prop :=
  (w ∈ range a.pos ∧ w ∉ range (a.translate 1).pos) ∨ (w ∈ range (a.translate 1).pos ∧ w ∉ range a.pos)

/-- Over `z` the second line meets exactly one of the two lines. -/
def Bad (z : ℂ) (a b : Passage) : Prop := ∃ w, Complex.exp w = z ∧ w ∈ range b.pos ∧ One a w

theorem gap_closure' {a b : Passage} (ha : N34_3.ProperLine a) (h : Ordered a b) {w : ℂ} (hw : One a w) :
    ∃ q ∈ a.gapRegion (a.translate 1), w ∈ closure (connectedComponentIn (a.gapRegion (a.translate 1)) q) := by
  have ha1 := translate_line ha 1
  have h01 := h 0
  rw [translate_zero, show (0:ℤ)+1 = 1 from rfl] at h01
  rcases hw with ⟨hwn, hoff⟩ | ⟨hwn, hoff⟩
  · have hc : w ∈ closure (a.translate 1).below := closure_mono h01.2.1 (h01.1.2.2.1 hwn)
    have hO : w ∈ (a.translate 1).below := mem_below_of_closure ha1 hc hoff
    exact closure_comp (line29 ha) (S := a.above) (S' := a.below) (Or.inl ⟨rfl, rfl⟩)
      (fun y hy => ((sides ha).2.2.2.2 hy).1) (sides ha1).2.1 hwn hO
  · have hc : w ∈ closure a.above := closure_mono h01.1.2.1 (h01.2.2.2.2 hwn)
    have hO : w ∈ a.above := mem_above_of_closure ha hc hoff
    have := closure_comp (line29 ha1) (S := (a.translate 1).below) (S' := (a.translate 1).above)
      (Or.inr ⟨rfl, rfl⟩) (fun y hy => ((sides ha1).2.2.2.2 hy).2) (sides ha).1 hwn hO
    rw [inter_comm] at this
    exact this

/-- In the chart of its lens the point is a real point, the same for every second path. -/
theorem lens_pull' {a : Passage} (ha : N34_3.ProperLine a) {l : Lens}
    (hl : l.incident a (a.translate 1)) {w : ℂ} (hwcl : w ∈ closure (points l.dom)) (hw : One a w) :
    ∃ x : ℝ, x ≠ 0 ∧ ∀ b : Passage, N34_3.ProperLine b → l.crosses b.packedLine →
      w ∈ range b.pos → realPt x ∈ (l.traversal b.packedLine).trace := by
  obtain ⟨⟨-, hmaps, hcont, hbij, -⟩, ⟨q, hq, hdom⟩, hwalls⟩ := hl
  have hroom : packed w ∈ closure l.room :=
    image_closure_subset_closure_image N34_3.continuous_packed (mem_image_of_mem _ hwcl)
  have hex : ∃ u, u ∈ closure half ∧ l.chart u = packed w := hbij.surjOn hroom
  set u := InverseOn l.chart (closure half) (packed w) with hu_def
  have hu : u ∈ closure half ∧ l.chart u = packed w := Classical.epsilon_spec hex
  have hwgap : ∀ y ∈ points l.dom, y ∈ a.gapRegion (a.translate 1) := by
    intro y hy
    rw [hdom] at hy
    exact connectedComponentIn_subset _ _ hy
  have hwside : w ∉ a.gapRegion (a.translate 1) := by
    intro h
    rcases hw with ⟨hwn, -⟩ | ⟨hwn, -⟩
    · exact above_off ha h.1 hwn
    · exact below_off (translate_line ha 1) h.2 hwn
  have h1 : u ∉ half := by
    intro h
    obtain ⟨y, hy, e⟩ := hmaps h
    rw [hu.2] at e
    exact hwside (N34_3.packed_injective e ▸ hwgap y hy)
  have hboth : packed w ∈ a.packedLine.trace → packed w ∈ (a.translate 1).packedLine.trace → False := by
    intro h0 h1
    have m0 := mem_line_of_packed ha h0
    have m1 := mem_line_of_packed (translate_line ha 1) h1
    rcases hw with ⟨-, hoff⟩ | ⟨-, hoff⟩
    · exact hoff m1
    · exact hoff m0
  have h2 : u ≠ pt 0 := by
    intro h
    have e : packed w = l.entry := by rw [← hu.2, h]; rfl
    exact hboth (e ▸ hwalls.1.1) (e ▸ hwalls.2.1.1)
  have h3 : u ≠ pole := by
    intro h
    have e : packed w = l.exit := by rw [← hu.2, h]; rfl
    exact hboth (e ▸ hwalls.1.2.1) (e ▸ hwalls.2.1.2.1)
  obtain ⟨x, hx, hux⟩ := closure_half_real hu.1 h1 h2 h3
  refine ⟨x, hx, fun b hb hcross hwb => ?_⟩
  obtain ⟨t, ht⟩ := hwb
  have hmem : packed w ∈ (b.packedLine.between l.entry l.exit).trace := by
    rw [hcross.2.1]
    exact ⟨ht ▸ packed_mem_line hb t, hroom⟩
  have hsub : (b.packedLine.between l.entry l.exit).trace ⊆ l.chart '' closure half := by
    rw [hcross.2.1, hbij.image_eq]
    exact inter_subset_right
  have hinv := inverseOn_continuousOn (isClosed_closure.isCompact) hcont hbij.injOn
  rw [Lens.traversal, trace_map_on _ (hinv.mono hsub), ← hux]
  exact ⟨_, hmem, rfl⟩

/-- **For a fixed point the second path meets both lifts or none.** -/
theorem no_bad (p : PairParameters) (hp : p.good) {A : Curve} {M : Measure Curve} [IsProbabilityMeasure M] (h : pairComponents p A M) {z : ℂ}
    (hz : z ≠ 0) : ∀ᵐ B ∂M, orderedLifts (heldLift A) (relativeLift (heldLift A) B) (A, B) ∧ ¬ Bad z (heldLift A) (relativeLift (heldLift A) B) := by
  obtain ⟨hcomp, hlaw, -, hae⟩ := h
  have hA : (heldLift A).lifts A := by
    obtain ⟨B, hB⟩ := hae.exists
    exact hB.1.1
  have ha := properLine_of_line hA.1
  have key : ∀ w ∈ {w : ℂ | Complex.exp w = z}, ∀ᵐ B ∂M, ¬ (w ∈ range (relativeLift (heldLift A) B).pos ∧ One (heldLift A) w) := by
    intro w hw
    by_cases h1 : One (heldLift A) w
    swap
    · exact Eventually.of_forall fun B hB => h1 hB.2
    obtain ⟨B0, hB0⟩ := hae.exists
    obtain ⟨q, hq, hwq⟩ := gap_closure' ha (ordered_of hB0.1) h1
    obtain ⟨l, hl, hld⟩ := hcomp _ ⟨q, hq, rfl⟩
    obtain ⟨x, hx, hpull⟩ := lens_pull' ha hl.1 (hld ▸ hwq) h1
    have hnull := word_null p hp hx
    rw [← (hlaw l hl).2] at hnull
    filter_upwards [ae_of_ae_map (hlaw l hl).1 hnull, hae] with B hB hB' hwb
    exact hB (hpull _ (properLine_of_line hB'.1.2.1.1) (hB'.2.1 l hl) hwb.1)
  filter_upwards [(ae_ball_iff (countable_log hz)).2 key, hae] with B hB hB'
  exact ⟨hB'.1, fun ⟨w, h1, h2, h3⟩ => hB w h1 ⟨h2, h3⟩⟩

end IGBlueprint.Lib.N77_5FinPrd.Cln
