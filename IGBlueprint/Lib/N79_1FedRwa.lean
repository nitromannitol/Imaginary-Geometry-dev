import IGBlueprint.Lib.N79_1FedRwaTop
import IGBlueprint.Lib.N79_1FedRwfTop
import IGBlueprint.Lib.N5_3PassivePolarity
import IGBlueprint.Lib.N61_2FinHit
import IGBlueprint.Lib.N5_2FirstContactMeasure

/-!
# `ArcPart` of node 79.1

Given the line `c` of angle `θ`, the line of angle 0 is pasted on one side of `c`, and its branch in each pocket is a chordal curve, which misses each fixed real point `≠ 0`.
With `apart_of_miss` there is no common arc. `apart_meas` carries this from the fibres to the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedRwa

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedRwd IGBlueprint.Lib.N79_1FedRwf

attribute [-instance] curveTopology

/-- Rational times are enough. -/
theorem apart_iff (L c : Curve) : Apart L c ↔ ∀ u v : ℚ, (0:ℝ) ≤ u → (u:ℝ) < v → (v:ℝ) ≤ 1 → ∃ t : ℚ, (t:ℝ) ∈ Ioo (u:ℝ) v ∧ L.run t ∉ c.trace := by
  constructor
  · intro H u v hu huv hv
    obtain ⟨t, ht, hn⟩ := H u v hu huv hv
    have ho : IsOpen (Ioo (u:ℝ) v ∩ L.run ⁻¹' c.traceᶜ) := isOpen_Ioo.inter ((N9_8.isClosed_trace c).isOpen_compl.preimage (N17_2Window.continuous_run L))
    obtain ⟨_, hq, r, rfl⟩ := Rat.denseRange_cast.inter_open_nonempty _ ho ⟨t, ht, hn⟩
    exact ⟨r, hq⟩
  · intro H u v hu huv hv
    obtain ⟨a, h1, h2⟩ := exists_rat_btwn huv
    obtain ⟨b, h3, h4⟩ := exists_rat_btwn h2
    obtain ⟨t, ht, hn⟩ := H a b (hu.trans h1.le) h3 (h4.le.trans hv)
    exact ⟨t, ⟨h1.trans ht.1, ht.2.trans h4⟩, hn⟩

theorem apart_meas : MeasurableSet {z : Curve × Curve | Apart z.1 z.2} := by
  have e : {z : Curve × Curve | Apart z.1 z.2} = ⋂ (u : ℚ) (v : ℚ) (_ : (0:ℝ) ≤ u) (_ : (u:ℝ) < v) (_ : (v:ℝ) ≤ 1), ⋃ (t : ℚ) (_ : (t:ℝ) ∈ Ioo (u:ℝ) v), {z | z.1.run t ∉ z.2.trace} := by
    ext z
    simp only [mem_iInter, mem_iUnion, exists_prop]
    exact apart_iff z.1 z.2
  rw [e]
  refine .iInter fun u => .iInter fun v => .iInter fun _ => .iInter fun _ => .iInter fun _ => .iUnion fun t => .iUnion fun _ => ?_
  have hr : Measurable fun z : Curve × Curve => z.1.run (t:ℝ) := N5_2.measurable_run_pair.comp (measurable_fst.prodMk measurable_const)
  exact (N61_2Fin.measurable_mem_trace.preimage (hr.prodMk measurable_snd)).compl

/-- **One fibre.** -/
theorem apart_holder {q : ℝ} (hq : ordinary q) {w : Word} (hw : w.legal) {s : Side} {β : ℝ} (hβ : -2 < β) {c : Curve} (hc : N5_3Fin.Good c) {P : Measure Curve}
    (h : HolderLaw q w s β c P) : ∀ᵐ y ∂P, Apart y c := by
  have := N5_3Fin.countable_disks (σ := s) hc
  have h1 : ∀ᵐ y ∂P, ∀ (i : N5_3Fin.Disks s c) (x : ℚ), (x : ℝ) ≠ 0 → realPt x ∉ ((N5_3Fin.representative i).branch y).trace := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun x => ?_
    by_cases hx : (x : ℝ) = 0
    · exact .of_forall fun _ h => (h hx).elim
    obtain ⟨hp, hs, -⟩ := N5_3Fin.rep_info i
    obtain ⟨v, hv, hm, hl⟩ := h.2.2.1 _ hp hs
    have h2 : ∀ᵐ y ∂chordal q v, realPt x ∉ y.trace := by
      rcases N4_5H.ray_cases .left hx with h3 | h3
      · exact N5_3.ae_ordinary_word_polar hq (word_legal hp hw hβ hv) h3
      · exact N5_3.ae_ordinary_word_polar hq (word_legal hp hw hβ hv) h3
    rw [← hl] at h2
    exact (ae_of_ae_map hm h2).mono fun _ h _ => h
  filter_upwards [h.2.1, h1] with y h2 h3
  exact apart_of_miss hc h2 h3

/-- The translation keeps `Apart`. -/
theorem apart_map {L c : Curve} (hL : L.Simple) (x : ℝ) (H : Apart L c) : Apart (L.map (translate (x : ℂ))) (c.map (translate (x : ℂ))) := by
  intro u v hu huv hv
  obtain ⟨φ, hφ, hr⟩ := N62_7Fin.map_clock hL (tr_cont x).continuousOn
  have hinj : InjOn φ (Icc (0:ℝ) 1) := fun a ha b hb e => hL ha hb (tr_inj x ((hr a ha).symm.trans (e ▸ hr b hb)))
  obtain ⟨a, ha, rfl⟩ := hφ.surj ⟨hu, huv.le.trans hv⟩
  obtain ⟨b, hb, rfl⟩ := hφ.surj ⟨hu.trans huv.le, hv⟩
  obtain ⟨t, ht, hn⟩ := H a b ha.1 (N62_7Fin.clk_lt hφ ha hb huv) hb.2
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ha.1.trans ht.1.le, ht.2.le.trans hb.2⟩
  refine ⟨φ t, ⟨(hφ.mono ha ht' ht.1.le).lt_of_ne fun e => ht.1.ne (hinj ha ht' e), (hφ.mono ht' hb ht.2.le).lt_of_ne fun e => ht.2.ne (hinj ht' hb e)⟩, fun h => hn ?_⟩
  rw [hr t ht', N6_3Fin.map_trace_of (tr_cont x)] at h
  obtain ⟨z, hz, e⟩ := h
  exact tr_inj x e ▸ hz

/-- **`ArcPart`: the two lines have no common arc.** -/
theorem arcPart : ArcPart := by
  intro q hq b hb hc x θ hθ r0 r1
  have hP := HalfDiscLine.prob_steps hb
  have s2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have l0 := legal_of_const hq.1 hb hc r0
  have l1 := legal_of_const hq.1 hb hc r1
  obtain ⟨s, β, hβ, K, hG, hR⟩ := line_given hq hb hc hθ r0 r1
  have mM := ln_meas hq.1 b x θ
  have mL0 := ln_meas hq.1 b x 0
  have mL : Measurable fun h => (ln q b x 0 h, N79Transfer.shift q x 0 h) := mL0.prodMk (N79Transfer.measurable_shift q x 0)
  have hgood : ∀ᵐ c ∂b.law.map (ln q b x θ), N4_5I.Good c := by
    have p1 := N14_1.pathOf_graphPath hq.1 l1.1 (N79Transfer.field_law hq.1 hb x θ r1).1
    have e : b.law.map (ln q b x θ) = chordal q (b.word q x θ) := by
      rw [← N15_6.paired_fst hq.1 l1.1, ← p1.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable p1.1]; rfl
    rw [e]; exact N4_5I.C3a q _ ⟨hq.1, hq.2.le⟩ r1 l1
  have h0 : ∀ᵐ h ∂b.law, Apart (ln q b x 0 h) (ln q b x θ h) := by
    have hpair : Measurable fun h => (ln q b x θ h, id h) := mM.prodMk measurable_id
    have hset : MeasurableSet {z : Curve × HField | Apart (ln q b x 0 z.2) z.1} := apart_meas.preimage ((mL0.comp measurable_snd).prodMk measurable_fst)
    suffices h : ∀ᵐ z ∂b.law.map (fun h => (ln q b x θ h, id h)), Apart (ln q b x 0 z.2) z.1 from ae_of_ae_map hpair.aemeasurable h
    rw [← compProd_map_condDistrib mM.aemeasurable aemeasurable_id]
    refine (Measure.ae_compProd_iff hset).2 ?_
    filter_upwards [hgood, hR, fibre_law mM mL hG] with c k1 k2 k3
    have h1 := apart_holder ⟨hq.1, hq.2.le⟩ l0 hβ ⟨k1.1, k1.2.1, k1.2.2.1, k1.2.2.2.1⟩ k2.1
    have h2 := ae_of_ae_map measurable_fst.aemeasurable h1
    rw [← k3] at h2
    exact ae_of_ae_map mL.aemeasurable h2
  have h1 := ae_of_ae_map (N79Transfer.field_law hq.1 hb x 0 r0).1.1 (((N79Transfer.field_law hq.1 hb x 0 r0).1.2).symm ▸ N79_1PosSta.ae_graph hq r0)
  filter_upwards [h0, h1] with h h2 h3
  replace h3 : (ln q b x 0 h).Simple ∧ _ := h3
  rw [show b.line q x 0 h = (ln q b x 0 h).map (translate (x : ℂ)) from (N79Transfer.field_law hq.1 hb x 0 r0).2 h,
    show b.line q x θ h = (ln q b x θ h).map (translate (x : ℂ)) from (N79Transfer.field_law hq.1 hb x θ r1).2 h]
  exact apart_map h3.1 x h2

end IGBlueprint.Lib.N79_1FedRwa
