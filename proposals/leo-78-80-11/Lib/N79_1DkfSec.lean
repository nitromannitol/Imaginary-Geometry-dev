import IGBlueprint.Lib.N79_1DkfEnd
import IGBlueprint.Lib.N79_1FedSndFst
import IGBlueprint.Lib.N79_1DkfNst
import IGBlueprint.Lib.N79_1SndGap
import IGBlueprint.Lib.N80_3FinNodLin

/-!
# Node 79.1: the second line, and both lines up to every level

* `refFollows`, `tipLine`: the first line of the reference, without hypotheses.
* `lineReferenceSecond`: `line_reference_second` of `GaLines79` from `ForeGapStep`. The proof is the one of the other group (`SecondLine.lean`), with the field of the
  constant `refC p` for both lines, so no shift is needed.
* `stoppedLine`: a measurable choice of either line up to the level `x`.
* `drivenLines`: every line of the first path is driven, without hypotheses.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Dkf

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N80_3Fin.Nod
open IGBlueprint.Lib.N79_1FedSnd (refWordAt RefLineAt FollowsEdgeAt refWordAt_ordered snd_law)
open IGBlueprint.Lib.N79_1Fof (ForeGapStep)

/-- The first line of the reference is a line of the field. -/
theorem refFollows : N79_1CmnInn.RefFollows := refFollows_of diskFollowStep followsEdge

/-- `tip_lineBefore` without hypotheses. -/
theorem tipLine : N80_3Fin.Fol.TipLine := tipLine_of refFollows

/-- `FollowsEdgeAt` for the second line from the one open statement. -/
theorem followsEdgeAt_true (h : ForeGapStep) : FollowsEdgeAt true :=
  N79_1FedSnf.followsEdgeAt_true_of_parts h N79_1Fom.foreMoveStep (N79_1Pdv.stayRepeat_ref (N79_1FedSnf.diskRef_of_gap h))

/-- **The reference line `s` is a line of the field**, from the followed line in the disk and the line at the edge. -/
theorem line_follows {s : Bool} (hD : N79_1Trw.DiskRefAt s) (hE : FollowsEdgeAt s) {p : PairParameters} {I : AnnularCut} (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) {x : ℝ} (hx : x ∈ Ioo 0 I.modulus) {L : CircleWord → Measure DiskPair} (hL : N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) :
    ∀ᵐ y ∂L (refWordAt p I s), ∀ A : Curve, RefLineAt I x y.1 s A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 → I.follows p h s A := by
  filter_upwards [N79_1Trw.follows_smallR s hD p I hp hI hs ht x hx L hL, hE p I hp hI hs ht x hx L hL] with y hin hed
  intro A hA h hh
  refine ⟨fun t h1 h2 => ?_, hed A hA h hh⟩
  obtain ⟨c, z, δ, η, ε, a, b, g1, g2, g3, g4, g5, g6, g7, -, g8⟩ := hin A hA h hh t h1 h2 univ isOpen_univ (by
    obtain ⟨v, -, e⟩ := h2; exact ⟨v, mem_univ _, e⟩)
  have hU : points (win (Metric.ball c (ε : ℝ))) = Metric.ball c ε := Metric.isOpen_ball.interior_eq
  have hV : points (win (Metric.ball c (δ : ℝ))) = Metric.ball c δ := Metric.isOpen_ball.interior_eq
  refine ⟨c, z, δ, η, ε, a, b, g1, g2, g3, g4, g5, hV.symm ▸ g6, ?_, g8⟩
  rintro _ ⟨w, hw, rfl⟩
  have h3 := g7 (Metric.ball_subset_closedBall (hU ▸ hw))
  exact ⟨w, ⟨h3.1, h3.2.trans (by unfold mid; linarith [hx.2])⟩, rfl⟩

/-- **Either line in the reference**, coupled with the field of the collar. -/
theorem line_reference {s : Bool} (hD : N79_1Trw.DiskRefAt s) (hE : FollowsEdgeAt s) {p : PairParameters} {I : AnnularCut} (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) {x : ℝ} (hx : x ∈ Ioo 0 I.modulus) (hl : (refWordAt p I s).legal)
    (hc : ∃ G : Radial → Curve, Measurable G ∧ ∀ᵐ r ∂radial p.q 0 (refWordAt p I s), RefLineAt I x r s (G r)) :
    ∃ ν : Measure (Fld (collar I (mid I x)) × Curve), IsProbabilityMeasure ν ∧ ν.fst = (refLaw p I).map (toCollar p I (mid I x)) ∧
      ∀ᵐ y ∂ν, ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = y.1 → StoppedLine p I h s x y.2 ∧ (s = false → Driven I y.2) := by
  have hx' : mid I x ∈ Ioo 0 I.modulus := by unfold mid; exact ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
  obtain ⟨-, L, hL⟩ := N21_1Final.n21_1 p.q 0 (refC p) hp.1.1
  have ha := refWordAt_ordered p I hp hI hs ht s
  have hprob : IsProbabilityMeasure (L (refWordAt p I s)) := hL.1.2 _ ha
  have h1 : (L (refWordAt p I s)).map Prod.fst = radial p.q 0 (refWordAt p I s) := by
    simpa only [zero_div] using (hL.2 _ ha).1.1
  have h2 : (L (refWordAt p I s)).map Prod.snd = refLaw p I := snd_law p I hp hI hs ht hL s
  obtain ⟨hd, hi, hm, hb⟩ := ref_chart p I hp hI hs ht _ hx'
  have hT : Measurable (toCollar p I (mid I x)) := N27_1.measurable_pullAdd_fixed hd hi hm hb
  obtain ⟨G, hG, hline⟩ := hc
  let Ψ : DiskPair → Fld (collar I (mid I x)) × Curve := fun y => (toCollar p I (mid I x) y.2, G y.1)
  have hΨ : Measurable Ψ := (hT.comp measurable_snd).prodMk (hG.comp measurable_fst)
  refine ⟨(L (refWordAt p I s)).map Ψ, ⟨by rw [Measure.map_apply hΨ MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩, ?_, ?_⟩
  · change ((L (refWordAt p I s)).map Ψ).map Prod.fst = (refLaw p I).map (toCollar p I (mid I x))
    rw [Measure.map_map measurable_fst hΨ, ← h2, Measure.map_map hT measurable_snd]
    rfl
  · rw [← h1] at hline
    have hline' : ∀ᵐ y ∂L (refWordAt p I s), RefLineAt I x y.1 s (G y.1) := ae_of_ae_map measurable_fst.aemeasurable hline
    have hcont : ∀ᵐ y ∂L (refWordAt p I s), Continuous y.1.W ∧ ∀ i, Continuous (y.1.V i) := by
      have h := N24_2.ae_radial_cont (μ := 0) hp.1.1 hl
      rw [← h1] at h
      exact ae_of_ae_map measurable_fst.aemeasurable h
    have : StandardBorelSpace (Fld (collar I (mid I x))) := LQGMetric.standardBorelSpace_distOn _
    refine ae_map_pair hΨ hcont (q := fun z => ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = z.1 →
      StoppedLine p I h s x z.2 ∧ (s = false → Driven I z.2)) ?_
    filter_upwards [hline', line_follows hD hE hp hI hs ht hx hL] with y hy hf h hh
    refine ⟨⟨⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hf _ hy h hh⟩, hy.2.2.2.2.1, hy.2.2.2.2.2.1⟩, fun e => ?_⟩
    obtain ⟨e, -, hg, hst, t, htt, hj⟩ := hy.2.2.2.2.2.2.1 e
    exact ⟨e, hg, hst, t, htt, hj⟩

theorem diskRefAt_false : N79_1Trw.DiskRefAt false := N79_1Trw.disk_ref false (N79_1FedSnd.diskFollowAt_false.2 diskFollowStep)

/-- The first line in the reference, without hypotheses. -/
theorem first_reference {p : PairParameters} {I : AnnularCut} (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) {x : ℝ} (hx : x ∈ Ioo 0 I.modulus) :
  ∃ ν : Measure (Fld (collar I (mid I x)) × Curve), IsProbabilityMeasure ν ∧ ν.fst = (refLaw p I).map (toCollar p I (mid I x)) ∧
    ∀ᵐ y ∂ν, ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = y.1 → StoppedLine p I h false x y.2 ∧ (false = false → Driven I y.2) :=
  line_reference (s := false) diskRefAt_false (N79_1FedSnd.followsEdgeAt_false_of_disk diskFollowStep) hp hI hs ht hx (N79_1Fed.ref_legal hp hI hs ht) (by
    obtain ⟨G, hG, h⟩ := ref_line p I hp hI hs ht x hx
    exact ⟨G, hG, h.mono fun _ hr => N79_1FedSnd.refLineAt_false.2 hr⟩)

/-- The second line in the reference, from `ForeGapStep`. -/
theorem second_reference (h0 : ForeGapStep) {p : PairParameters} {I : AnnularCut} (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) {x : ℝ}
    (hx : x ∈ Ioo 0 I.modulus) :
  ∃ ν : Measure (Fld (collar I (mid I x)) × Curve), IsProbabilityMeasure ν ∧ ν.fst = (refLaw p I).map (toCollar p I (mid I x)) ∧
    ∀ᵐ y ∂ν, ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = y.1 → StoppedLine p I h true x y.2 ∧ (true = false → Driven I y.2) :=
  line_reference (s := true) (N79_1FedSnf.diskRef_of_gap h0) (followsEdgeAt_true h0) hp hI hs ht hx (N79_1FedSnf.fore_legal hp hI hs ht) (by
    obtain ⟨G, hG, h⟩ := N79_1FedSnf.fore_curve p I hp hI hs ht x hx
    exact ⟨G, hG, h.mono fun _ hy => ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1, hy.2.2.2.2.2.1, fun h => absurd h (by decide), hy.2.2.2.2.2.2⟩⟩)

/-- **`line_reference_second`** from `ForeGapStep`. -/
theorem lineReferenceSecond (h0 : ForeGapStep) : type_of% @QLines.line_reference_second := by
  intro p I hp hI hs ht x hx
  obtain ⟨ν, h1, h2, h3⟩ := second_reference h0 hp hI hs ht hx
  exact ⟨ν, h1, h2, h3.mono fun y hy h hh => (hy h hh).1⟩

/-- `line_reference_first`, proved without the open texts of `GaLines79`. -/
theorem lineReferenceFirst : type_of% @QLines.line_reference_first := by
  intro p I hp hI hs ht x hx
  obtain ⟨ν, h1, h2, h3⟩ := first_reference hp hI hs ht hx
  exact ⟨ν, h1, h2, h3.mono fun y hy h hh => ⟨(hy h hh).1, (hy h hh).2 rfl⟩⟩

end IGBlueprint.Lib.N79_1Dkf
