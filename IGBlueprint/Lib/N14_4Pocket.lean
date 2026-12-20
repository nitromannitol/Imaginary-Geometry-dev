import IGBlueprint.Lib.N14_1Right

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_4

open IGBlueprint N14_1

/-- The endpoint exclusions convert avoidance of the open physical shore into
avoidance of its real-coordinate ray by the entire trace. -/
theorem disjoint_realTrace_of_open {c : Curve} (hc : halfChord c) {s : Side}
    (ha : Disjoint c.openTrace s.physicalRay) : Disjoint c.realTrace s.ray := by
  refine Set.disjoint_left.2 fun r hr hsr => ?_
  have hp : realPt r ∈ s.physicalRay := ⟨r, hsr, rfl⟩
  obtain ⟨t, ht, he⟩ := (show realPt r ∈ c.trace from hr)
  rcases ht.1.lt_or_eq with ht0 | ht0
  · rcases ht.2.lt_or_eq with ht1 | ht1
    · exact Set.disjoint_left.1 ha ⟨t, ⟨ht0, ht1⟩, he⟩ hp
    · rw [ht1, show c.run 1 = pole from hc.2.1] at he
      exact OnePoint.coe_ne_infty _ he.symm
  · rw [← ht0, show c.run 0 = pt 0 from hc.1] at he
    have hr0 := N4_5D.realPt_inj (show realPt r = realPt 0 from he.symm)
    subst r
    simpa [Side.ray] using hsr

/-- The right pocket chart used for deleting the rightmost path is valid for
arbitrary ordered pairs, including samples for which record order was not assumed. -/
theorem right_chart_of_orderedPair {c d : Curve} (h : OrderedPair c d) :
    ∃ U ⊆ half, StripChart (betweenChart c (alongRay .right)) U (pt 0) pole ∧
      bank (betweenChart c (alongRay .right)) .left = c.openTrace ∧
      bank (betweenChart c (alongRay .right)) .right = Side.right.physicalRay := by
  have hc : halfChord c := h.1.1
  have hs : c.Simple := h.1.2.2.1
  have hav := disjoint_realTrace_of_open hc h.2.2.1
  obtain ⟨U, hf, hl, hr⟩ := betweenChart_spec_right_simple hs hc.1 hc.2.1 hc.2.2 hav
  obtain ⟨p, hp, _, _, _, hU⟩ := region_eq_pocket_side_simple .right hs hc.1 hc.2.1 hc.2.2
    hav hf hr hl (by
      obtain ⟨y, hy, h⟩ := reaches_upper_right hf hr
      exact ⟨y, show 0 < 1 * y by linarith, h⟩)
  refine ⟨U, ?_, hf, hl, hr⟩
  rw [hU]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨x, hx, he⟩ := hp.2.2.2.1
  have hz' : z ∈ points p.dom := hz
  rw [he] at hz'
  exact N17_2Chart.mem_half.2 ((connectedComponentIn_subset _ _ hz').1)

/-- The word in a right pocket has a legal empty left list and the recharted genuine
right list. In particular all cumulative lower bounds on the right are retained. -/
theorem legal_right_rechart {w : Word} (hw : w.legal) {f : SphereMap} {U : Region}
    (hf : StripChart f U (pt 0) pole) (hr : bank f .right = Side.right.physicalRay) :
    (⟨[], w.rechart f .right⟩ : Word).legal ∧
      (∀ l : ℝ, (∀ r, 0 ≤ r → l ≤ w.cum .right r) →
        ∀ r, 0 ≤ r → l ≤ (⟨[], w.rechart f .right⟩ : Word).cum .right r) := by
  let V : Word := ⟨[], w.rechart f .right⟩
  have hord : V.ordered := ordered_rechart_right hf hr hw.1
  have heach (r : ℝ) (hr0 : 0 ≤ r) : ∃ s ≥ 0, V.cum .right r = w.cum .right s := by
    rcases hr0.lt_or_eq with h | rfl
    · exact ⟨_, abs_nonneg _, cum_rechart_right hf hr hw.1 h⟩
    · obtain ⟨r₀, h₀, h₀pos⟩ := ((eventually_cum_zero V .right).and self_mem_nhdsWithin).exists
      exact ⟨_, abs_nonneg _, h₀.symm.trans (cum_rechart_right hf hr hw.1 h₀pos)⟩
  refine ⟨⟨hord, fun s r h => ?_⟩, fun l hl r h => ?_⟩
  · cases s
    · change -2 < (⟨[], w.rechart f .right⟩ : Word).cum .left r
      rw [cum_left_nil]; norm_num
    · obtain ⟨u, hu, he⟩ := heach r h
      rw [he]
      exact hw.2 .right u hu
  · obtain ⟨u, hu, he⟩ := heach r h
    exact he ▸ hl u hu

/-- Adding two to the genuine right reading, leaving the left list unchanged,
preserves legality. This is the word for the marginal after deleting the last path. -/
theorem legal_add_right_two {w : Word} (hw : w.legal) :
    (⟨w.left, (0, 2) :: w.right⟩ : Word).legal := by
  have h := legal_more' hw (a := 0) (b := 2) le_rfl zero_le_two
  refine ⟨⟨hw.1.1, hw.1.2.1, h.1.2.2.1, h.1.2.2.2⟩, fun s r hr => ?_⟩
  cases s
  · exact hw.2 .left r hr
  · exact h.2 .right r hr

/-- The recharted right list under this addition is obtained by prepending
exactly the same weight at zero. -/
theorem rechart_add_right_two (w : Word) (f : SphereMap) :
    (⟨w.left, (0, 2) :: w.right⟩ : Word).rechart f .right =
      (0, 2) :: w.rechart f .right := by
  simp [Word.rechart, Word.atSide, Side.select]

/-- The right-pocket marginal with the right outside increment from 14.1 is
the required resampling law for the shortened stack. The zero left mark can
be erased by the passive-slot theorem. -/
theorem right_pocket_marginal_eq {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal)
    {f : SphereMap} {U : Region} (hf : StripChart f U (pt 0) pole)
    (hr : bank f .right = Side.right.physicalRay) :
    chordIn f k ((⟨[], w.rechart f .right⟩ : Word).more 0 2) =
      chordIn f k (⟨[], (⟨w.left, (0, 2) :: w.right⟩ : Word).rechart f .right⟩ : Word) := by
  rw [rechart_add_right_two]
  let V : Word := ⟨[], (0, 2) :: w.rechart f .right⟩
  have hV : V.ordered := by
    simpa only [rechart_add_right_two] using ordered_rechart_right hf hr (legal_add_right_two hw).1
  have hins : (⟨[], w.rechart f .right⟩ : Word).more 0 2 = N15_3.insL V 0 0 := rfl
  rw [hins]
  unfold chordIn
  rw [N15_3.chordal_insL hk hV (n := 0) (z := 0) (by simp [V]) le_rfl
    (fun i => i.elim0) (fun i => i.elim0)]


end IGBlueprint.Lib.N14_4
