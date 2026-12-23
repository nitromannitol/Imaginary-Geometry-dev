import IGBlueprint.Lib.N42_2FinFollow
import IGBlueprint.Lib.N42_2_Carry

/-!
# Node 42.2: from the inverted coordinates back to the half plane

`part_seen`: a part of the mapped tip chord before its end is the image of a part of the tip chord
over which the inverted chart is seen, because the mapped tip chord avoids the past before its end.
`prefix_of_follow`: hence the mapped tip chord is an initial part of the old path.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N42_2

open IGBlueprint IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N35_3 (exchange_pt exchange_zero exchange_pole continuous_exchange)

variable {K : ℝ} {c : Outward}

/-- The end of the past is a point of the past. -/
theorem finish_mem (q : Curve) : q.finish ∈ q.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

/-- A point of the closed half plane whose image under the retained chart is off the past is seen. -/
theorem seen_of_off (hG : Geo c.state.chart c.state.past) {p : Sph} (hp : p ∈ closure half)
    (hoff : c.state.chart (exchange p) ∉ c.state.past.trace) :
    Seen422 c.state.chart c.state.past p := by
  rcases N7_3Fin.closed_cases hp with ⟨z, hz, rfl⟩ | rfl | ⟨y, rfl⟩
  · exact ⟨z, rfl, Or.inl hz⟩
  · refine absurd ?_ hoff
    rw [exchange_pole, hG.tip]
    exact finish_mem _
  · refine ⟨(y : ℂ), rfl, Or.inr ⟨Complex.ofReal_im y, ?_⟩⟩
    rw [Complex.ofReal_re]
    rcases eq_or_ne y 0 with h0 | h0
    · exact Or.inl h0
    · right
      rw [exchange_real h0] at hoff
      obtain ⟨s, hs⟩ := exists_side h0
      have := vis_of_not hG (ray_inv hs) hoff
      rwa [inv_neg_inv] at this

/-- **A part of the mapped tip chord before its end.** -/
theorem part_seen (hG : Geo c.state.chart c.state.past) (hd : Clean422 K c)
    (h0 : (c.tipChord K).run 0 = pt 0) (hsub : (c.tipChord K).trace ⊆ closure half) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) : ∃ T ∈ unitInterval,
      (D422 K c).part 0 t = ((c.tipChord K).part 0 T).map (c.state.chart ∘ exchange) ∧
      ∀ s ∈ Icc 0 T, Seen422 c.state.chart c.state.past ((c.tipChord K).run s) := by
  obtain ⟨hpole, hg, hfin, htr, hdis⟩ := hd
  set C := c.tipChord K with hC
  set g : SphereMap := c.state.chart ∘ exchange with hgd
  have hK : IsCompact C.trace := N5_4.isCompact_trace C
  have hm : ∀ u, C.rep u ∈ C.trace := N17_2Chart.rep_mem_trace C
  set r := N17_2Chart.comp g C.rep hg hm with hr
  have hD : D422 K c = Curve.ofRaw r := N17_2Chart.map_eq hK subset_rfl hg
  have hr0 : r 0 = pole := by
    show g (C.rep 0) = pole
    rw [← N17_2Chart.run_coe C 0]
    show c.state.chart (exchange (C.run ((0 : unitInterval) : ℝ))) = pole
    rw [Set.Icc.coe_zero, h0, exchange_zero, hG.inf]
  have hr1 : r 1 = c.state.past.finish := by
    show g (C.rep 1) = _
    rw [← N17_2Chart.run_coe C 1]
    show c.state.chart (exchange (C.run ((1 : unitInterval) : ℝ))) = _
    have : C.run ((1 : unitInterval) : ℝ) = pole := hpole
    rw [this, exchange_pole, hG.tip]
  have hL : 0 < Curve.clock r 1 := N15_1.clock_pos_of (p := r) (by
    rw [hr0, hr1]
    intro h
    exact hG.fin (h ▸ finish_mem _))
  obtain ⟨T, hT⟩ := N4_3Rep.Phi_surj r hL ⟨t, ht.1, ht.2.le⟩
  have hphr : ∀ s : unitInterval, StrongMarkov.phr r s = N4_3Rep.Phi r s := fun s => by
    unfold StrongMarkov.phr
    rw [projIcc_val]
  have hTt : StrongMarkov.phr r T = t := by rw [hphr, hT]
  refine ⟨T, T.2, ?_, fun s hs => ?_⟩
  · have h1 := StrongMarkov.part_ofRaw (p := r) hL unitInterval.zero_mem T.2 T.2.1
    rw [StrongMarkov.phr_zero hL, hTt] at h1
    rw [hD, h1, N17_2Raw.part_map hK subset_rfl hg 0 T]
    exact N1_2.ofFun_eq_ofRaw fun _ => rfl
  · have hsI : s ∈ unitInterval := ⟨hs.1, hs.2.trans T.2.2⟩
    refine seen_of_off hG (hsub ⟨s, hsI, rfl⟩) fun hmem => ?_
    refine disjoint_left.1 (hdis t ht) ?_ hmem
    rw [N15_1.trace_part _ le_rfl ht.1 ht.2.le]
    refine ⟨StrongMarkov.phr r s, ⟨(StrongMarkov.phr_mem r s).1, ?_⟩, ?_⟩
    · rw [← hTt]
      exact StrongMarkov.monotone_phr r hs.2
    · rw [hD, hphr ⟨s, hsI⟩, run_Phi' hL ⟨s, hsI⟩]
      show g (C.rep ⟨s, hsI⟩) = _
      rw [← N17_2Chart.run_coe C ⟨s, hsI⟩]
      rfl

/-- **The mapped tip chord is an initial part of the old path.** -/
theorem prefix_of_follow (hG : Geo c.state.chart c.state.past) (hd : Clean422 K c)
    (h0 : (c.tipChord K).run 0 = pt 0) (hsub : (c.tipChord K).trace ⊆ closure half) {d : Curve}
    (hF : ∀ T ∈ unitInterval,
      (∀ t ∈ Icc 0 T, Seen422 c.state.chart c.state.past ((c.tipChord K).run t)) →
      (((c.tipChord K).part 0 T).map (inv422 c.state.chart)).Prefix d) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) : ((D422 K c).part 0 t).Prefix (d.map exchange) := by
  obtain ⟨T, hT, e, hs⟩ := part_seen hG hd h0 hsub ht
  have h1 := map_prefix (F := exchange) continuous_exchange.continuousOn (hF T hT hs)
  have hpt : ((c.tipChord K).part 0 T).trace ⊆ closure half :=
    (trace_mono (StrongMarkov.prefix_self_part hT)).trans hsub
  rw [N17_2Chart.map_map (N5_4.isCompact_trace _) isCompact_univ subset_rfl
    ((continuousOn_inv hG).mono hpt) (mapsTo_univ _ _) continuous_exchange.continuousOn] at h1
  rw [e]
  have e2 : exchange ∘ inv422 c.state.chart = c.state.chart ∘ exchange := by
    funext x
    show exchange (exchange (c.state.chart (exchange x))) = _
    rw [N7_3Pocket.exchange_invol]
    rfl
  rwa [e2] at h1

end IGBlueprint.Lib.N42_2
