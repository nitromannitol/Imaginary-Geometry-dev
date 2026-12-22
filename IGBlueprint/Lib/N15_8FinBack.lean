import IGBlueprint.Lib.N15_8FinReach
import IGBlueprint.Lib.N15_8FinFirst
import IGBlueprint.Lib.N7_4FinD
import IGBlueprint.Lib.N7_4FinG
import IGBlueprint.Lib.N14_2Null
import IGBlueprint.Lib.N5_2FinM
import IGBlueprint.Lib.N15_4FinStop

/-!
# Node 15.8: the two lines of one field, from the second line

`swap_ae`, `swap_law`: the pair of lines read on the field seen from the second root.
`back_law`: the pair of the two lines is the image of an independent pair of the second line and a chord
of the word `far k ρ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Fin
open IGBlueprint.Lib.N5_3Fin (Good)

local notation "I" => unitInterval

variable {k ρ : ℝ}

/-- The line from `0`, read on the field seen from the root of the second line. -/
def lineX (k ρ : ℝ) (h : HField) : Curve := graphPath k ((stp k ρ).word k 0 0) (shiftField (-1) h)

theorem field_up (hk : 0 < k) : (((stp k ρ).word k 0 0).field k).map (shiftField 1) =
    ((stp k ρ).word k 1 0).field k := by
  have := isProb_paired hk (stp k ρ) 0 0
  have h := shift_law hk (stp_valid k ρ) (paired_gff hk (stp_valid k ρ)) 1
  rw [← N4_1.paired_snd' hk (N5_2.word_ordered (stp k ρ) k 0 0),
    Measure.map_map (measurable_shiftField 1) measurable_snd]
  exact h

theorem shift_down_up (h : HField) : shiftField (-1) (shiftField 1 h) = h := by
  have := N7_4Fin.shiftField_undo (-1) h
  rwa [neg_neg] at this

theorem field_down (hk : 0 < k) : (((stp k ρ).word k 1 0).field k).map (shiftField (-1)) =
    ((stp k ρ).word k 0 0).field k := by
  rw [← field_up hk, Measure.map_map (measurable_shiftField _) (measurable_shiftField _)]
  have : shiftField (-1) ∘ shiftField 1 = id := funext shift_down_up
  rw [this, Measure.map_id]

theorem lineY_down (h : HField) :
    lineY k ρ (shiftField (-1) h) = graphPath k ((stp k ρ).word k 1 0) h := by
  show graphPath k _ (shiftField 1 (shiftField (-1) h)) = _
  rw [N7_4Fin.shiftField_undo]

/-- **Almost sure properties of the two lines, seen from the second root.** -/
theorem swap_ae (hk : 0 < k) {S : Curve → Curve → Prop}
    (h : ∀ᵐ ω ∂paired k ((stp k ρ).word k 0 0), S ω.1 (lineY k ρ ω.2)) :
    ∀ᵐ ω ∂paired k ((stp k ρ).word k 1 0), S (lineX k ρ ω.2) ω.1 := by
  have o0 := N5_2.word_ordered (stp k ρ) k 0 0
  have o1 := N5_2.word_ordered (stp k ρ) k 1 0
  have h1 := N5_2Fin.ae_graph hk o0 (Q := fun ω => S ω.1 (lineY k ρ ω.2)) h
  rw [← field_down hk] at h1
  have h2 := ae_of_ae_map (measurable_shiftField (-1)).aemeasurable h1
  rw [← N4_1.paired_snd' hk o1] at h2
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable h2, (N15_6.fieldGraph_graphPath hk o1).2]
    with ω h3 h4
  have h3' : S (lineX k ρ ω.2) (lineY k ρ (shiftField (-1) ω.2)) := h3
  rw [lineY_down, h4] at h3'
  exact h3'

/-- **The joint law of the two lines, seen from the second root.** -/
theorem swap_law (hk : 0 < k) :
    (paired k ((stp k ρ).word k 0 0)).map (fun z => (z.1, lineY k ρ z.2)) =
      (paired k ((stp k ρ).word k 1 0)).map (fun z => (lineX k ρ z.2, z.1)) := by
  have o0 := N5_2.word_ordered (stp k ρ) k 0 0
  have o1 := N5_2.word_ordered (stp k ρ) k 1 0
  have g0 := N15_6.hasLawOn_graphPath hk o0
  have g1 := N15_6.hasLawOn_graphPath hk o1
  have m1 : AEMeasurable (lineY k ρ) (((stp k ρ).word k 0 0).field k) := by
    refine AEMeasurable.comp_aemeasurable ?_ (measurable_shiftField 1).aemeasurable
    rw [field_up hk]; exact g1.1
  have m2 : AEMeasurable (lineX k ρ) (((stp k ρ).word k 1 0).field k) := by
    refine AEMeasurable.comp_aemeasurable ?_ (measurable_shiftField (-1)).aemeasurable
    rw [field_down hk]; exact g0.1
  have hH : AEMeasurable (fun g => (graphPath k ((stp k ρ).word k 0 0) g, lineY k ρ g))
      (((stp k ρ).word k 0 0).field k) := g0.1.prodMk m1
  have hH' : AEMeasurable (fun g => (lineX k ρ g, graphPath k ((stp k ρ).word k 1 0) g))
      (((stp k ρ).word k 1 0).field k) := m2.prodMk g1.1
  have e1 : (paired k ((stp k ρ).word k 0 0)).map (fun z => (z.1, lineY k ρ z.2)) =
      (((stp k ρ).word k 0 0).field k).map
        (fun g => (graphPath k ((stp k ρ).word k 0 0) g, lineY k ρ g)) := by
    rw [← N4_1.paired_snd' hk o0] at hH ⊢
    rw [AEMeasurable.map_map_of_aemeasurable hH measurable_snd.aemeasurable]
    refine Measure.map_congr ?_
    filter_upwards [(N15_6.fieldGraph_graphPath hk o0).2] with ω h
    show (ω.1, lineY k ρ ω.2) = (graphPath k ((stp k ρ).word k 0 0) ω.2, lineY k ρ ω.2)
    rw [h]
  have e2 : (paired k ((stp k ρ).word k 1 0)).map (fun z => (lineX k ρ z.2, z.1)) =
      (((stp k ρ).word k 1 0).field k).map
        (fun g => (lineX k ρ g, graphPath k ((stp k ρ).word k 1 0) g)) := by
    rw [← N4_1.paired_snd' hk o1] at hH' ⊢
    rw [AEMeasurable.map_map_of_aemeasurable hH' measurable_snd.aemeasurable]
    refine Measure.map_congr ?_
    filter_upwards [(N15_6.fieldGraph_graphPath hk o1).2] with ω h
    show (lineX k ρ ω.2, ω.1) = (lineX k ρ ω.2, graphPath k ((stp k ρ).word k 1 0) ω.2)
    rw [h]
  rw [e1, e2]
  rw [← field_down hk] at hH ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hH (measurable_shiftField (-1)).aemeasurable]
  congr 1
  funext g
  show (lineX k ρ g, lineY k ρ (shiftField (-1) g)) = _
  rw [lineY_down]

theorem far_legal' (hk : flowing k) (hk2 : 2 < k) (hρ : -2 < ρ) : (far k ρ).legal := by
  refine ⟨three_ordered _ _ _, fun s r hr => ?_⟩
  have := hk.2
  rw [far_eq]
  cases s
  · rw [three_cum_left _ _ _ hr]
    split_ifs <;> linarith
  · rw [three_cum_right _ _ _ hr]
    linarith

theorem good_near (hk : flowing k) (hρ : -2 < ρ) :
    ∀ᵐ y ∂chordal k (near k ρ), Good y ∧ realPt (-1) ∉ y.trace := by
  filter_upwards [N5_3Fin.legal_good ⟨hk.1, hk.2.le⟩ (near_legal hk hρ),
    N14_2.ordinary_polar ⟨hk.1, hk.2.le⟩ (near_legal hk hρ) (x := -1) (by norm_num)] with y h1 h2
  exact ⟨h1, h2⟩

theorem back_fst (hk : 0 < k) :
    (paired k ((stp k ρ).word k 1 0)).map Prod.fst = chordal k (near k ρ) :=
  (N15_6.paired_fst hk (N5_2.word_ordered _ k 1 0)).trans (shift_law' hk)

/-- The path visits `(-∞,-1)` at its first visit of the wall. -/
def Hits (v : Curve) : Prop := (v.through wall).finish ∈ realPt '' Iio (-1)

theorem measurableSet_hits : MeasurableSet {v | Hits v} := by
  have h1 : MeasurableSet (realPt '' Iio (-1 : ℝ)) := by
    have h2 : MeasurableSet (pt ⁻¹' (realPt '' Iio (-1 : ℝ))) := by
      have e : pt ⁻¹' (realPt '' Iio (-1 : ℝ)) = {z : ℂ | z.im = 0 ∧ z.re < -1} := by
        ext z
        constructor
        · rintro ⟨x, hx, h⟩
          have : (x : ℂ) = z := OnePoint.coe_injective h
          rw [← this]
          exact ⟨Complex.ofReal_im x, hx⟩
        · rintro ⟨h1, h2⟩
          refine ⟨z.re, h2, ?_⟩
          show pt ((z.re : ℝ) : ℂ) = pt z
          congr 1
          exact Complex.ext rfl (by rw [Complex.ofReal_im, h1])
      rw [e]
      exact (measurableSet_eq_fun Complex.measurable_im measurable_const).inter
        (measurableSet_lt Complex.measurable_re measurable_const)
    have e : realPt '' Iio (-1 : ℝ) = pt '' (pt ⁻¹' (realPt '' Iio (-1 : ℝ))) := by
      rw [image_preimage_eq_inter_range, inter_eq_left.2]
      rintro _ ⟨x, -, rfl⟩
      exact ⟨x, rfl⟩
    rw [e]
    have := CurveMeas.sph_borel
    exact OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.2 h2
  exact (N1_1.measurable_run 1).comp (N2_9.measurable_through closed_wall) h1

theorem Cut.hits {v : Curve} {υ : ℝ} (h : Cut v υ) : Hits v := by
  show (v.through wall).finish ∈ _
  rw [h.through, N31_6.finish_part]
  exact h.hit

theorem Hits.cut {v : Curve} (h : Hits v) (hv : Good v) : Cut v (v.firstTime wall) := by
  have hf : (v.through wall).finish = v.run (v.firstTime wall) := by
    show (v.part 0 (v.firstTime wall)).finish = _
    rw [N31_6.finish_part]
  have h' : v.run (v.firstTime wall) ∈ realPt '' Iio (-1) := hf ▸ h
  have hI := N15_4Fin.ft_mem wall v
  refine ⟨⟨lt_of_le_of_ne hI.1 fun h0 => ?_, lt_of_le_of_ne hI.2 fun h0 => ?_⟩, h', ?_⟩
  · obtain ⟨x, hx, he⟩ := h'
    rw [← h0, show v.run 0 = realPt 0 from hv.2.1] at he
    have := N9_8.realPt_injective he
    linarith [show x < -1 from hx]
  · obtain ⟨x, hx, he⟩ := h'
    rw [h0, show v.run 1 = pole from hv.2.2.1] at he
    exact OnePoint.coe_ne_infty _ he
  · rintro _ ⟨t, ht, rfl⟩
    have hoff : v.run t ∉ wall := fun hm =>
      absurd (N4_1.firstTime_le ⟨ht.1, ht.2.le.trans hI.2⟩ hm) (not_le.2 ht.2)
    rw [mem_wall] at hoff
    push Not at hoff
    rcases closure_cases (hv.2.2.2 ⟨t, ⟨ht.1, ht.2.le.trans hI.2⟩, rfl⟩) with h1 | h1 | ⟨x, h1⟩
    · exact absurd h1 hoff.1
    · exact Or.inl h1
    · refine Or.inr ⟨x, ?_, h1.symm⟩
      by_contra hn
      exact hoff.2 ⟨x, show x ≤ -1 from not_lt.1 hn, h1.symm⟩

theorem back_ae [hprob : IsProbabilityMeasure (paired k ((stp k ρ).word k 1 0))] (hk : flowing k)
    (hk2 : 2 < k) (hρ : -2 < ρ) :
    ∀ᵐ y ∂(paired k ((stp k ρ).word k 1 0)).map Prod.fst, ∃ e : HField → Curve,
      HasLawOn ((paired k ((stp k ρ).word k 1 0)).condKernel y) e (chordal k (far k ρ)) ∧
      ∀ᵐ h ∂(paired k ((stp k ρ).word k 1 0)).condKernel y,
        Hits (e h) ∧ lineX k ρ h = back (y, e h) := by
  have hb := stp_valid k ρ
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  have h0o := N5_2.word_ordered (stp k ρ) k 0 0
  have h1o := N5_2.word_ordered (stp k ρ) k 1 0
  have hr0 := N5_2.ready_of_legal (base_legal hk hρ)
  have hr1 := N5_2.ready_of_legal (shift_legal hk hρ)
  obtain ⟨Φ⟩ := nonempty_fam (local41 hk.1) hr0
  have hfam : ∀ᵐ ω ∂paired k ((stp k ρ).word k 1 0), Φ.good (shiftField (-1) ω.2) := by
    have h1 := Φ.ae_good hk.1 h0o
    rw [← field_down hk.1, ← N4_1.paired_snd' hk.1 h1o] at h1
    exact ae_of_ae_map measurable_snd.aemeasurable
      (ae_of_ae_map (measurable_shiftField (-1)).aemeasurable h1)
  have hy : ∀ᵐ y ∂(paired k ((stp k ρ).word k 1 0)).map Prod.fst, Good y ∧ realPt (-1) ∉ y.trace := by
    rw [back_fst hk.1]; exact good_near hk hρ
  have hgoodX : ∀ᵐ ω ∂paired k ((stp k ρ).word k 1 0), Good (lineX k ρ ω.2) := by
    refine swap_ae hk.1 (S := fun x _ => Good x) ?_
    refine ae_of_ae_map measurable_fst.aemeasurable (p := fun x => Good x) ?_
    rw [first_fst hk.1]
    exact (good_first hk hρ).mono fun _ h => h.1
  have hjoin := swap_ae hk.1 (S := fun x y => NoMeeting x (y.map up) ∨ FirstJoin x (y.map up))
    (joined_ae hk hρ)
  filter_upwards [hy, completed_pocket hko hr1, ae_cond hfam, ae_cond hjoin, ae_cond hgoodX]
    with y ⟨hg, h1⟩ hpock hgood hjoin hgoodX
  have hInn := exists_inn hg h1
  set p := incident y (-1) with hpdef
  have hp := hInn.spec.1
  have hat : p.atReal (p.side.sign * 1) = 0 - 1 := by
    rw [zero_sub]; exact atReal_mark hInn.spec.2.2.1
  obtain ⟨hF, hT⟩ := far_word hk hρ hp hInn.side hat
  have hopp : p.side.opp = .right := by rw [hInn.side]; rfl
  have hG := hpock hg.2.2.1 p hp
  set wh := pword hp ((stp k ρ).word k 1 0) k 1 with hwh
  have hfl := far_legal' hk hk2 hρ
  have hfr := N5_2.ready_of_legal hfl
  obtain ⟨hHm, hlaw⟩ := pocket_law hp hk.1 ((stp k ρ).word k 1 0) 1 hG
  rw [← hwh] at hlaw
  have hHa : AEMeasurable (fun h => shiftField (p.side.sign * 1) (p.inPocket k h))
      ((paired k ((stp k ρ).word k 1 0)).condKernel y) :=
    ((measurable_shiftField _).comp hHm).aemeasurable
  have hgl := N15_6.hasLawOn_graphPath hk.1 hfl.1
  have hTl := turned_law hT
  have hgm : AEMeasurable (fun g => graphPath k (far k ρ) (through 1 1 (chi k) g)) (wh.field k) := by
    refine AEMeasurable.comp_aemeasurable ?_ (measurable_through (c := 1) (d := 1) (chi k)).aemeasurable
    rw [hTl]; exact hgl.1
  have hgl' : (wh.field k).map (fun g => graphPath k (far k ρ) (through 1 1 (chi k) g)) =
      chordal k (far k ρ) := by
    have h2 : AEMeasurable (graphPath k (far k ρ)) ((wh.field k).map (through 1 1 (chi k))) := by
      rw [hTl]; exact hgl.1
    have := AEMeasurable.map_map_of_aemeasurable h2
      (measurable_through (c := 1) (d := 1) (chi k)).aemeasurable
    rw [hTl, hgl.2] at this
    exact this.symm
  have hE : HasLawOn ((paired k ((stp k ρ).word k 1 0)).condKernel y)
      (fun h => graphPath k (far k ρ) (through 1 1 (chi k)
        (shiftField (p.side.sign * 1) (p.inPocket k h)))) (chordal k (far k ρ)) := by
    rw [← hlaw] at hgm hgl'
    exact ⟨hgm.comp_aemeasurable hHa,
      (AEMeasurable.map_map_of_aemeasurable hgm hHa).symm.trans hgl'⟩
  refine ⟨_, hE, ?_⟩
  -- the almost sure facts about the pocket field
  have f1 := target_steps hk.1 (local41 hk.1) hF.ready hfr hT
  have f2 : ∀ᵐ g ∂wh.field k, Esc p.side.opp 1 (graphPath k wh g) :=
    N5_2Fin.ae_graph hk.1 hF.ready.1 (Q := fun ω => Esc p.side.opp 1 ω.1)
      (ae_of_ae_map measurable_fst.aemeasurable (by
        rw [N15_6.paired_fst hk.1 hF.ready.1]; exact ae_esc hk hF))
  have f3 := N7_4Fin.ae_simple_line hko hF.ready hF.opp
  rw [← hlaw] at f1 f2 f3
  have hvg : ∀ᵐ h ∂(paired k ((stp k ρ).word k 1 0)).condKernel y, Good (graphPath k (far k ρ)
      (through 1 1 (chi k) (shiftField (p.side.sign * 1) (p.inPocket k h)))) := by
    refine ae_of_ae_map hE.1 ?_
    rw [hE.2]; exact N5_3Fin.legal_good hko hfl
  have hfol := follow_kernel hp hk.1 (local41 hk.1) hb (u := 1) (v := 0) (θ := 0) one_pos hat hr0
    hF.ready Φ hG (by simpa using hgood)
  filter_upwards [ae_of_ae_map hHa f1, ae_of_ae_map hHa f2, ae_of_ae_map hHa f3, hvg, hfol, hjoin,
    hgoodX] with h a1 a2 a3 a4 a5 a6 a7
  have hXeq : graphPath k ((stp k ρ).word k 0 0) (shiftField (0 - 1) h) = lineX k ρ h := by
    rw [zero_sub]; rfl
  obtain ⟨b1, b2, b3⟩ := a5
  rw [hXeq] at b3
  rw [hopp] at a2
  have hS := second_of hInn a3 b1 b2 a2 a4 a1.2.2 a7 a6 b3
  exact ⟨by obtain ⟨_, _, _, hc, -⟩ := hS; exact hc.hits, hS.eq hInn a4.2.2.2 a7⟩

/-- **The law of the two lines from the second line and a chord in its pocket.** -/
theorem back_law (hk : flowing k) (hk2 : 2 < k) (hρ : -2 < ρ) :
    (paired k ((stp k ρ).word k 1 0)).map (fun z => (z.1, lineX k ρ z.2)) =
      ((chordal k (near k ρ)).prod (chordal k (far k ρ))).map (fun z => (z.1, back z)) := by
  have hprob := isProb_paired hk.1 (stp k ρ) 1 0
  have hO' : IsProbabilityMeasure (chordal k (far k ρ)) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (three_ordered _ _ _)
  have hX : AEMeasurable (lineX k ρ) ((paired k ((stp k ρ).word k 1 0)).map Prod.snd) := by
    rw [N4_1.paired_snd' hk.1 (N5_2.word_ordered (stp k ρ) k 1 0)]
    refine AEMeasurable.comp_aemeasurable ?_ (measurable_shiftField (-1)).aemeasurable
    rw [field_down hk.1]
    exact (N15_6.hasLawOn_graphPath hk.1 (N5_2.word_ordered (stp k ρ) k 0 0)).1
  have h := law_graph hX measurable_back ((back_ae hk hk2 hρ).mono fun y ⟨e, h1, h2⟩ =>
    ⟨e, h1, h2.mono fun _ h => h.2⟩)
  rwa [back_fst hk.1] at h

/-- **The path in the pocket visits `(-∞,-1)`.** -/
theorem hits_ae (hk : flowing k) (hk2 : 2 < k) (hρ : -2 < ρ) :
    ∀ᵐ v ∂chordal k (far k ρ), Hits v := by
  have hprob := isProb_paired hk.1 (stp k ρ) 1 0
  have hp : IsProbabilityMeasure ((paired k ((stp k ρ).word k 1 0)).map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  obtain ⟨y, e, h1, h2⟩ := (back_ae hk hk2 hρ).exists
  rw [← h1.2, ae_map_iff h1.1 measurableSet_hits]
  exact h2.mono fun _ h => h.1

/-- **The two readings of the pair of lines.** -/
theorem two_readings (hk : flowing k) (hk2 : 2 < k) (hρ : -2 < ρ)
    (hO : ∀ᵐ c ∂chordal k (outgoing k), landed c) :
    ((adjLaw k ρ (-k/2)).prod (chordal k (outgoing k))).map (fun z => (z.1, second z)) =
      ((chordal k (near k ρ)).prod (chordal k (far k ρ))).map (fun z => (back z, z.1)) := by
  rw [← first_law hk hρ hO, swap_law hk.1]
  have hX : AEMeasurable (lineX k ρ) (((stp k ρ).word k 1 0).field k) := by
    refine AEMeasurable.comp_aemeasurable ?_ (measurable_shiftField (-1)).aemeasurable
    rw [field_down hk.1]
    exact (N15_6.hasLawOn_graphPath hk.1 (N5_2.word_ordered (stp k ρ) k 0 0)).1
  rw [← N4_1.paired_snd' hk.1 (N5_2.word_ordered (stp k ρ) k 1 0)] at hX
  have hm : AEMeasurable (fun z : Curve × HField => (z.1, lineX k ρ z.2))
      (paired k ((stp k ρ).word k 1 0)) :=
    measurable_fst.aemeasurable.prodMk (hX.comp_aemeasurable measurable_snd.aemeasurable)
  have h := congrArg (Measure.map Prod.swap) (back_law hk hk2 hρ)
  rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable hm,
    Measure.map_map measurable_swap (measurable_fst.prodMk measurable_back)] at h
  exact h

end IGBlueprint.Lib.N15_8Fin
