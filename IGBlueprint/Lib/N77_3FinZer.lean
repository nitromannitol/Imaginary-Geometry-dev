import IGBlueprint.Lib.N77_3FinLnk

/-!
# Node 77.3: null events of the stopped path by the restart

`Zer`: the event that the path of the stage up to its first visit of `V` is in `M` does not happen, or has conditional
probability zero when the path continues after its first visit of `D`. `zer_iff`: the event is null if and only if this
holds for almost every stage. `link_zer`: the condition is the same for two linked stopped paths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint IGBlueprint.Lib.N6_4Fin
open IGBlueprint.Lib.N10_6Fin (ES Tm Gd ES_spec of_hit cutM_eq)
open IGBlueprint.Lib.N4_6ClosedHit (closedHit closedHit_valid first_hits)
open IGBlueprint.Lib.StrongMarkov (cutM rpathAt)
open IGBlueprint.Lib.N8_2Fin (Pre Cuts)

attribute [local instance] PathMeasurable.sph_borel

local notation "farL" => N6_4Fin.far

variable {F : SphereMap} {a b k j j' : ℝ} {w v : Word} {V V' D : Set Sph} {M M₁ M₂ : Set Curve}

/-- The event `M` of the stopped path does not happen, or it has conditional probability zero after the restart. -/
def Zer (k : ℝ) (w : Word) (V D : Set Sph) (M : Set Curve) (a : Stage) : Prop :=
  (Live V D a → ∀ᵐ z ∂chordal k (a.reword w (Tm (closedHit D) a)),
    ((a.path.through D).join (z.map (a.zipChart (Tm (closedHit D) a)))).through V ∉ M) ∧
  (¬ Live V D a → a.path.through V ∉ M)

/-- The rest after the first visit. -/
theorem Ok.rest {c : Stage} (h : Ok w D c) (hD : IsClosed D) (h0 : pt 0 ∉ D) (hE : c ∈ ES (closedHit D)) :
    ∃ d, Cuts c (Tm (closedHit D) c) d ∧ rpathAt w (Tm (closedHit D)) c = d.path ∧
      c.segment (Tm (closedHit D) c) = c.path.through D ∧ cutM (closedHit D) c = c.path.through D ∧
      EqOn (N10_7Fin.cz (c.path.through D)) (c.zipChart (Tm (closedHit D) c)) (closure half) := by
  obtain ⟨h1, -, h3, -⟩ := ES_spec (closedHit_valid hD) hE
  obtain ⟨h4, -, -⟩ := N10_8Fin.hit_spec hD h0 hE
  have hP := Pre.of_facts h.facts
  obtain ⟨d, hd⟩ := hP.exists_cuts h4 h1
  refine ⟨d, hd, ?_, h3, cutM_eq h.gd, ?_⟩
  · have h5 := StrongMarkov.rpathAt_congr w (T := Tm (closedHit D)) (T' := fun _ => Tm (closedHit D) c) (a := c) rfl
    rw [h5, StrongMarkov.rpathAt_eq_rpath _ _ ⟨h.facts.frozen.1, h.facts.frozen.2.1⟩]
    exact N8_2Fin.rpath_cuts h.facts hd
  · have := N10_7Fin.cz_eq (N10_6Fin.Gd.gst h.gd) h4 h1
    rwa [h3] at this

/-- **Null events of the stopped path by the restart.** -/
theorem zer_iff (hk : ordinary k) (hw : w.ready) (hV : IsClosed V) (hD : IsClosed D) (h0 : pt 0 ∉ D)
    (hM : MeasurableSet M) :
    (∀ᵐ X ∂chordal k w, X.through V ∉ M) ↔ ∀ᵐ a ∂stageLaw k w, Zer k w V D M a := by
  have hS := closedHit_valid hD
  have hMV : MeasurableSet {X : Curve | X.through V ∈ M} := N37_3.measurable_through hV hM
  have hpm := PathMeasurable.aemeasurable_path hk.1 hw.1
  have e0 : (∀ᵐ X ∂chordal k w, X.through V ∉ M) ↔ ∀ᵐ a ∂stageLaw k w, a.path.through V ∉ M :=
    ae_map_iff hpm hMV.compl
  rw [e0]
  set A : Set Stage := Gd ∩ ({a | (Curve.ofRaw (PathMeasurable.raw a)).through V ∈ M} ∩
    {a | (cutM (closedHit D) a).finish ∉ V}) with hA
  have hAm : MeasurableSet A := N10_6Fin.measurableSet_Gd.inter
    ((PathMeasurable.measurable_path' hMV).inter
      ((N1_1.measurable_finish.comp (StrongMarkov.measurable_cutM hS)) hV.measurableSet).compl)
  have hok := ok_ae hk hw hD h0
  have hAi : ∀ {c : Stage}, Ok w D c → (c ∈ A ↔ c.path.through V ∈ M ∧ (c.path.through D).finish ∉ V) := fun {c} hc => by
    have e1 : c.path = Curve.ofRaw (PathMeasurable.raw c) := N10_6Fin.Gd.path hc.gd
    have e2 : cutM (closedHit D) c = c.path.through D := cutM_eq hc.gd
    constructor
    · rintro ⟨-, h1, h2⟩
      refine ⟨by rw [e1]; exact h1, ?_⟩
      rw [← e2]; exact h2
    · rintro ⟨h1, h2⟩
      refine ⟨hc.gd, ?_, ?_⟩
      · show (Curve.ofRaw (PathMeasurable.raw c)).through V ∈ M
        rw [← e1]; exact h1
      · show (cutM (closedHit D) c).finish ∉ V
        rw [e2]; exact h2
  have key := restart_zero hk.1 hw.1 hS (fun a ha => (N10_8Fin.hit_spec hD h0 ha).1) hAm
    (P := fun x z => (x.join (z.map (N10_7Fin.cz x))).through V ∈ M ∧ x.finish ∉ V) (by
      filter_upwards [hok] with c hc hE
      obtain ⟨d, h1, h2, h3, h4, h5⟩ := hc.rest hD h0 hE
      rw [hAi hc, h2, h4, N17_2Chart.map_congr h1.tail.1 h5, ← h3, ← h1.path])
  have e1 : (∀ᵐ a ∂stageLaw k w, a.path.through V ∉ M) ↔
      (∀ᵐ a ∂stageLaw k w, a ∈ ES (closedHit D) → a ∉ A) ∧
        ∀ᵐ a ∂stageLaw k w, ¬ Live V D a → a.path.through V ∉ M := by
    constructor
    · intro h
      refine ⟨?_, h.mono fun a ha _ => ha⟩
      filter_upwards [h, hok] with a h1 h2 _ h3
      exact h1 ((hAi h2).1 h3).1
    · rintro ⟨h1, h2⟩
      filter_upwards [h1, h2, hok] with a h1 h2 h3 h4
      by_cases hl : Live V D a
      · exact h1 hl.1 ((hAi h3).2 ⟨h4, hl.2⟩)
      · exact h2 hl h4
  rw [e1, key]
  have e2 : (∀ᵐ a ∂stageLaw k w, a ∈ ES (closedHit D) → chordal k (a.reword w (Tm (closedHit D) a))
      {z | ((cutM (closedHit D) a).join (z.map (N10_7Fin.cz (cutM (closedHit D) a)))).through V ∈ M ∧
        (cutM (closedHit D) a).finish ∉ V} = 0) ↔
      ∀ᵐ a ∂stageLaw k w, Live V D a → ∀ᵐ z ∂chordal k (a.reword w (Tm (closedHit D) a)),
        ((a.path.through D).join (z.map (a.zipChart (Tm (closedHit D) a)))).through V ∉ M := by
    refine eventually_congr ?_
    filter_upwards [hok] with c hc
    constructor
    · intro h hl
      have h1 := h hl.1
      obtain ⟨d, -, -, -, h4, h5⟩ := hc.rest hD h0 hl.1
      rw [h4] at h1
      have h2 := measure_eq_zero_iff_ae_notMem.1 h1
      filter_upwards [h2, N7_4Fin.ae_line' hk (hc.rdy hl.1)] with z h6 h7 h8
      refine h6 ⟨?_, hl.2⟩
      rwa [N17_2Chart.map_congr h7.sub h5]
    · intro h hE
      obtain ⟨d, -, -, -, h4, h5⟩ := hc.rest hD h0 hE
      rw [h4]
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      by_cases hf : (c.path.through D).finish ∈ V
      · exact Eventually.of_forall fun z hz => hz.2 hf
      · filter_upwards [h ⟨hE, hf⟩, N7_4Fin.ae_line' hk (hc.rdy hE)] with z h6 h7 h8
        refine h6 ?_
        rw [← N17_2Chart.map_congr h7.sub h5]; exact h8.1
  rw [e2, ← eventually_and]
  rfl

/-- The initial part is in the path up to the first visit of `V`, if it does not meet `V`. -/
theorem join_sub {p z : Curve} (hV : IsClosed V) (h : p.finish = z.start) (hd : Disjoint p.trace V) :
    p.trace ⊆ ((p.join z).through V).trace := by
  obtain ⟨t, ht, e⟩ := N10_9Fin.prefix_join h
  have e1 : p.trace = (p.join z).run '' Icc 0 t := by rw [← N15_1.trace_part _ le_rfl ht.1 ht.2, e]
  have hle : t ≤ (p.join z).firstTime V := by
    by_contra h1
    have h1 := not_le.1 h1
    have h2 := N15_3G1Cut.firstTime_mem (p.join z) V
    have h3 : (p.join z).run ((p.join z).firstTime V) ∈ V := first_hits hV fun h4 => by
      have h5 : (p.join z).firstTime V = 1 := N2_9.firstTime_eq_one fun u hu =>
        disjoint_left.1 h4 (N17_2Chart.rep_mem_trace _ u) hu
      exact absurd ht.2 (not_le.2 (h5 ▸ h1))
    exact disjoint_left.1 hd (by rw [e1]; exact ⟨_, ⟨h2.1, h1.le⟩, rfl⟩) h3
  rw [N6_3Fin.trace_through, e1]
  exact image_mono (Icc_subset_Icc_right hle)

/-- If the path leaves `E` before its first visit of `D`, the event does not happen. -/
theorem zer_out {E : Set Sph} (hk : ordinary k) (hV : IsClosed V) (hD : IsClosed D) (h0 : pt 0 ∉ D) (hVD : V ⊆ D)
    (hM : ∀ x ∈ M, x.trace ⊆ E) {c : Stage} (hc : Ok w D c) (h : ¬ (c.path.through D).trace ⊆ E) : Zer k w V D M c := by
  refine ⟨fun hl => ?_, fun _ h1 => h ((through_sub hVD).trans (hM _ h1))⟩
  obtain ⟨d, h1, -, h3, -, -⟩ := hc.rest hD h0 hl.1
  filter_upwards [N7_4Fin.ae_line' hk (hc.rdy hl.1)] with z hz h6
  refine h ((join_sub hV ?_ ?_).trans (hM _ h6))
  · rw [N6_4Fin.start_map_on hz.sub h1.cont, show z.start = pt 0 from hz.zero, ← h1.tip, h3]
  · refine disjoint_left.2 fun p hp hpV => ?_
    rw [N6_3Fin.trace_through] at hp
    obtain ⟨u, hu, rfl⟩ := hp
    have hT := N15_3G1Cut.firstTime_mem c.path D
    rcases hu.2.lt_or_eq with h7 | h7
    · exact not_before ⟨hu.1, hu.2.trans hT.2⟩ h7 (hVD hpV)
    · refine hl.2 ?_
      show (c.path.part 0 _).finish ∈ V
      rw [N1_1J.part_finish, ← h7]; exact hpV

/-- The events correspond. -/
structure Mtc (F : SphereMap) (a b : ℝ) (M₁ M₂ : Set Curve) : Prop where
  m1 : MeasurableSet M₁
  m2 : MeasurableSet M₂
  sub1 : ∀ x ∈ M₁, x.trace ⊆ Off a b
  sub2 : ∀ x ∈ M₂, x.trace ⊆ F '' Off a b
  iff : ∀ x : Curve, x.trace ⊆ Off a b → (x ∈ M₁ ↔ x.map F ∈ M₂)

theorem Mtc.stop (H : Mtc F a b M₁ M₂) (I : Incl F a b) (hV : IsClosed V) (hV' : IsClosed V')
    (hm : ∀ x ∈ Off a b, x ∈ V ↔ F x ∈ V') {x : Curve} (hx : x.trace ⊆ closure half) :
    x.through V ∈ M₁ ↔ (x.map F).through V' ∈ M₂ := by
  constructor
  · intro h
    have h1 := H.sub1 _ h
    rw [through_map I.cont hx hV hV' hm h1]
    exact (H.iff _ h1).1 h
  · intro h
    have h1 := through_back I.cont hx hV' hm (fun z hz => by
      rintro ⟨y, hy, e⟩
      rw [← I.inj hy.1 hz e]; exact hy) (H.sub2 _ h)
    rw [through_map I.cont hx hV hV' hm h1] at h
    exact (H.iff _ h1).2 h

/-- **The condition is the same for two linked stopped paths.** -/
theorem link_zer (hk : ordinary k) (I : Incl F a b) (hj : j ∈ Ioo a b) (hj' : realPt j' ∉ F '' closure half)
    (hw : w.ordered) (hv : v.ordered) (hf : Fit F a b w v) (hV : IsClosed V) (hV' : IsClosed V')
    (hm : ∀ x ∈ Off a b, x ∈ V ↔ F x ∈ V') (h0 : pt 0 ∉ V) (H : Mtc F a b M₁ M₂) {c d : Stage}
    (hc : Ok w (farL j ∪ V) c) (hd : Ok v (farL j' ∪ V') d) (hD0 : pt 0 ∉ farL j ∪ V) (hD0' : pt 0 ∉ farL j' ∪ V')
    (h1 : (c.path.through (farL j ∪ V)).trace ⊆ Off a b)
    (h2 : d.path.through (farL j' ∪ V') = (c.path.through (farL j ∪ V)).map F) :
    Zer k w V (farL j ∪ V) M₁ c ↔ Zer k v V' (farL j' ∪ V') M₂ d := by
  obtain ⟨l1, l2, l3⟩ := link hk.1 I hj hj' hw hv hf hV hV' hm h0 hc hd h1 h2
  have hD : IsClosed (farL j ∪ V) := (N6_4Fin.isClosed_far j).union hV
  have hD' : IsClosed (farL j' ∪ V') := (N6_4Fin.isClosed_far j').union hV'
  set D := farL j ∪ V with hDd
  set D' := farL j' ∪ V' with hDd'
  have hcs : (c.path.through D).trace ⊆ closure half := h1.trans off_sub
  refine and_congr ?_ ?_
  swap
  · rw [l1]
    refine forall_congr' fun hn => not_congr ?_
    obtain ⟨e1, e2⟩ := l3 fun h => hn (l1.1 h)
    rw [e1, e2, h2]
    exact H.iff _ h1
  rw [← l1]
  refine forall_congr' fun hl => ?_
  obtain ⟨r, hr, r1, r2⟩ := l2 hl
  obtain ⟨c', a1, -, a3, -, -⟩ := hc.rest hD hD0 hl.1
  obtain ⟨d', b1, -, b3, -, -⟩ := hd.rest hD' hD0' (l1.1 hl).1
  set T := Tm (closedHit D) c
  set S := Tm (closedHit D') d
  have hrd := hc.rdy hl.1
  have hdil : Measurable fun A : Curve => A.map (dilation r) :=
    N61_1.measurable_cmap (N17_2Rev.continuous_dilation hr)
  have : IsProbabilityMeasure (chordal k (c.reword w T)) := StageLaw.isProbabilityMeasure_chordal hk.1 hrd.1
  have e1 : (∀ᵐ z ∂chordal k (d.reword v S), ((d.path.through D').join (z.map (d.zipChart S))).through V' ∉ M₂) ↔
      ∀ᵐ z ∂chordal k (c.reword w T),
        ((d.path.through D').join ((z.map (dilation r)).map (d.zipChart S))).through V' ∉ M₂ := by
    rw [r2]
    exact ⟨fun h => ae_of_ae_map hdil.aemeasurable h, fun h => AeFactor.ae_map_of_ae hdil h⟩
  rw [e1]
  refine eventually_congr ?_
  filter_upwards [N7_4Fin.ae_line' hk hrd] with z hz
  refine not_congr ?_
  have hz1 : (z.map (c.zipChart T)).trace ⊆ closure half := by
    rw [N6_4Fin.trace_map_on N6_4Fin.cpt_half hz.sub a1.cont]
    rintro _ ⟨p, hp, rfl⟩; exact a1.maps (hz.sub hp)
  have hst : (c.path.through D).finish = (z.map (c.zipChart T)).start := by
    rw [N6_4Fin.start_map_on hz.sub a1.cont, show z.start = pt 0 from hz.zero, ← a1.tip, a3]
  have hdm : MapsTo (dilation r) (closure half) (closure half) := by
    rw [N17_2Chart.dilation_eq]
    exact N17_2Chart.mapsTo_aff hr 0
  have e2 : (z.map (dilation r)).map (d.zipChart S) = (z.map (c.zipChart T)).map F := by
    rw [N17_2Chart.map_map cpt_half cpt_half hz.sub (N17_2Rev.continuous_dilation hr).continuousOn hdm b1.cont,
      N17_2Chart.map_map cpt_half cpt_half hz.sub a1.cont a1.maps I.cont]
    exact N17_2Chart.map_congr hz.sub r1
  rw [e2, h2, ← N8_2Fin.map_join' hst hcs hz1 I.cont]
  refine H.stop I hV hV' hm ?_
  rw [N7_3Fin.trace_join hst]
  exact union_subset hcs hz1

end IGBlueprint.Lib.N77_3Fin.Sup
