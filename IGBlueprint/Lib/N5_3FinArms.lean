import IGBlueprint.Lib.N5_3FinPaste
import IGBlueprint.Lib.N5_3FinWord
import IGBlueprint.Lib.N3_2SampleRead
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N4_1Transfer

/-! The physical law of the path in each pocket, for any legal word, and the measurable glueing map
from the countable family of pocket paths. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint N6_6Region
open N3_2 (ae_trace undo_chart in_disk)

variable {σ : Side} {c y : Curve} {p q : Pocket}

theorem legal_good {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) :
    ∀ᵐ c ∂chordal k w, Good c :=
  (N4_5I.C3a k _ hk (N5_2.ready_of_legal hw) hw).mono fun _ h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem cum_wdil_div {a : ℝ} (ha : 0 < a) (w : Word) (s : Side) (r : ℝ) :
    (N61_1.wdil a w).cum s r = w.cum s (r / a) := by
  have e : (N61_1.wdil a w).atSide s = (w.atSide s).map fun p => (a * p.1, p.2) := by
    cases s <;> rfl
  rw [cum_list, cum_list, e, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => if_congr ?_ rfl rfl
  rw [abs_mul, abs_of_pos ha, le_div_iff₀ ha, mul_comm]

/-- The physical law does not see a positive scaling of the chart. -/
theorem inChart_dilated {k : ℝ} (hk : 0 < k) {v : Word} (hv : v.ordered)
    {a : ℝ} (ha : 0 < a) {f g : SphereMap} (hf : ContinuousOn f (closure half))
    (he : EqOn g (f ∘ dilation a) (closure half)) :
    inChart g (chordal k v) = inChart f (chordal k (N61_1.wdil a v)) := by
  have hd := N17_2Rev.continuous_dilation ha
  rw [N61_1.chordal_wdil' hk hv ha, inChart, inChart,
    AEMeasurable.map_map_of_aemeasurable ?_
      (N17_2Chart.continuous_mapCurve hd).measurable.aemeasurable]
  · refine Measure.map_congr ?_
    filter_upwards [ae_trace hk hv] with c hc
    show c.map g = (c.map (dilation a)).map f
    rw [N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hc
      hd.continuousOn (N15_6P.dil_closure ha) hf]
    exact N17_2Chart.map_congr hc he
  · rw [← N61_1.chordal_wdil' hk hv ha]
    exact N17_2Chart.aemeasurable_map isClosed_closure.isCompact hf
      (ae_trace hk (N61_1.ordered_wdil ha hv))

/-- Two charts of one disk differ by a dilation of the source. -/
theorem same_disk (hc : Good c) (hp : p.ofChord c) (hq : q.ofChord c) (hd : p.dom = q.dom) :
    ∃ a : ℝ, 0 < a ∧ EqOn p.chart (q.chart ∘ dilation a) (closure half) := by
  obtain ⟨hf, hl⟩ := times_of_dom hc hp hq hd
  have h := hq.2.2.2.2.1
  rw [← hd, ← hf, ← hl] at h
  exact N17_2Chart.stripChart_unique (fun h => N17_2Comp.pole_not_mem_half (dom_in hp h).1)
    hp.2.2.2.2.1 h

theorem atReal_dilated {a : ℝ} (ha : 0 < a) (he : EqOn p.chart (q.chart ∘ dilation a) (closure half))
    (x : ℝ) : q.atReal x = p.atReal (x / a) := by
  have e : p.chart (realPt (x / a)) = q.chart (realPt x) := by
    rw [he (N9_8.realPt_mem_closure_half _)]
    show q.chart (dilation a (realPt (x / a))) = _
    rw [N61_1.dilation_realPt]
    congr 2
    field_simp
  show (value (q.chart (realPt x))).re = (value (p.chart (realPt (x / a)))).re
  rw [e]

theorem read_dilated (hs : p.side = q.side) {a : ℝ} (ha : 0 < a)
    (he : EqOn p.chart (q.chart ∘ dilation a) (closure half)) {w v : Word} {b : ℝ}
    (hv : p.readsWord w v b) : q.readsWord w (N61_1.wdil a v) b := by
  refine ⟨N61_1.ordered_wdil ha hv.1, fun r hr => ?_, fun x hx => ?_⟩
  · rw [cum_wdil_div ha, ← hs, hv.2.1 _ (div_nonneg hr ha.le)]
  · have hx' : x / a ∈ p.side.ray := by
      rw [hs]
      show 0 < q.side.sign * (x / a)
      rw [← mul_div_assoc]
      exact div_pos hx ha
    have h := hv.2.2 _ hx'
    rw [abs_div, abs_of_pos ha] at h
    rw [cum_wdil_div ha, ← hs, h, Pocket.read, Pocket.read, atReal_dilated ha he, hs]

/-- **The law in physical coordinates depends on the disk only.** -/
theorem arm_law_eq {k : ℝ} (hk : 0 < k) (hc : Good c) (hp : p.ofChord c) (hq : q.ofChord c)
    (hs : p.side = q.side) (hd : p.dom = q.dom) {w v v' : Word} {b : ℝ}
    (hv : p.readsWord w v b) (hv' : q.readsWord w v' b) :
    inChart p.chart (chordal k v) = inChart q.chart (chordal k v') := by
  obtain ⟨a, ha, he⟩ := same_disk hc hp hq hd
  have h := read_dilated hs ha he hv
  rw [inChart_dilated hk hv.1 ha (chart_cont hq) he,
    N14_1.chordal_eq_of_cum hk h.1 hv'.1 fun s r hr => read_unique h hv' (fun _ _ => rfl) s hr]

/-- The word of the chosen chart of a disk. -/
def armWord (w : Word) (b : ℝ) (i : Disks σ c) : Word :=
  Classical.epsilon fun v => v.legal ∧ (representative i).readsWord w v b

theorem armWord_spec {w : Word} (hw : w.legal) {b : ℝ} (hb : -2 < b) (i : Disks σ c) :
    (armWord w b i).legal ∧ (representative i).readsWord w (armWord w b i) b :=
  Classical.epsilon_spec (pocket_word (rep_info i).1 hw hb)

/-- The law of the path in the disk `i`. -/
def armLaw (k : ℝ) (w : Word) (b : ℝ) (i : Disks σ c) : Measure Curve :=
  inChart (representative i).chart (chordal k (armWord w b i))

variable {k : ℝ} {w v : Word} {b : ℝ}

theorem ae_chart (hk : 0 < k) (hp : p.ofChord c) (hv : v.ordered) :
    AEMeasurable (fun y : Curve => y.map p.chart) (chordal k v) :=
  N17_2Chart.aemeasurable_map isClosed_closure.isCompact (chart_cont hp) (ae_trace hk hv)

theorem prob_arm (hk : 0 < k) (hw : w.legal) (hb : -2 < b) (i : Disks σ c) :
    IsProbabilityMeasure (armLaw k w b i) := by
  have h := armWord_spec hw hb i
  have : IsProbabilityMeasure (chordal k (armWord w b i)) :=
    StageLaw.isProbabilityMeasure_chordal hk h.1.1
  exact (Measure.isProbabilityMeasure_map_iff (ae_chart hk (rep_info i).1 h.1.1)).2 inferInstance

theorem armLaw_eq (hk : 0 < k) (hw : w.legal) (hb : -2 < b) (hc : Good c) (hp : p.ofChord c)
    (hs : p.side = σ) (hv : p.readsWord w v b) :
    armLaw k w b (diskOf hp hs) = inChart p.chart (chordal k v) := by
  obtain ⟨hq, ht, hd⟩ := rep_info (diskOf hp hs)
  exact arm_law_eq hk hc hq hp (ht.trans hs.symm) hd (armWord_spec hw hb _).2 hv

theorem piece_of_good (hc : Good c) (hp : p.ofChord c) (hs : p.side = σ) {z : Curve}
    (hz : Good z) : Piece c (diskOf hp hs) (z.map p.chart) := by
  obtain ⟨h1, h2, h3, h4⟩ := in_disk hp hz.1 hz.2
  obtain ⟨hf, hl⟩ := times_of_dom hc (rep_info (diskOf hp hs)).1 hp (rep_info (diskOf hp hs)).2.2
  exact ⟨h1, h2.trans ((entry_eq hp).trans (congrArg c.run hf.symm)),
    h3.trans ((exit_eq hp).trans (congrArg c.run hl.symm)), h4⟩

theorem ae_piece (hk : ordinary k) (hc : Good c) (hw : w.legal) (hb : -2 < b) (i : Disks σ c) :
    ∀ᵐ z ∂armLaw k w b i, Piece c i z := by
  have h := armWord_spec hw hb i
  obtain ⟨hp, hs, hd⟩ := rep_info i
  have : IsProbabilityMeasure (chordal k (armWord w b i)) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 h.1.1
  have hm := ae_chart hk.1 hp h.1.1
  rw [armLaw, inChart, Measure.map_congr hm.ae_eq_mk]
  apply AeFactor.ae_map_of_ae hm.measurable_mk
  filter_upwards [hm.ae_eq_mk, legal_good hk h.1] with y he hy
  rw [← he]
  have := piece_of_good hc hp hs hy
  rwa [show diskOf hp hs = i from Subtype.ext hd] at this

/-- Reading the path of a disk in one of its charts. -/
def pullArc (p : Pocket) (z : Curve) : Curve := z.map (InverseOn p.chart (closure half))

theorem pullArc_law (hk : ordinary k) (hc : Good c) (hw : w.legal) (hb : -2 < b)
    (hp : p.ofChord c) (hs : p.side = σ) (hl : v.legal) (hv : p.readsWord w v b) :
    HasLawOn (armLaw k w b (diskOf hp hs)) (pullArc p) (chordal k v) := by
  have : IsProbabilityMeasure (chordal k v) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 hl.1
  have hm := ae_chart hk.1 hp hl.1
  have he : ∀ᵐ y ∂chordal k v, id y = pullArc p (hm.mk _ y) := by
    filter_upwards [hm.ae_eq_mk, legal_good hk hl] with y h hy
    rw [← h]
    exact (undo_chart hp hy.2).symm
  have h := AeFactor.aemeasurable_of_factor hm.measurable_mk measurable_id he
  rw [armLaw_eq hk.1 hw hb hc hp hs hv, inChart, Measure.map_congr hm.ae_eq_mk]
  refine ⟨h, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable h hm.measurable_mk.aemeasurable]
  exact (Measure.map_congr (g := id) (Filter.EventuallyEq.symm he)).trans Measure.map_id

/-! ### The measurable glueing map -/

section Glue
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

theorem measurableSet_piece (i : Disks σ c) : MeasurableSet {z : Curve | Piece c i z} := by
  have h1 := N4_5I.measurableSet_simple
  have h2 : MeasurableSet {z : Curve | z.start = c.run (representative i).first} :=
    (N1_1.measurable_run 0) (measurableSet_singleton _)
  have h3 : MeasurableSet {z : Curve | z.finish = c.run (representative i).last} :=
    (N1_1.measurable_run 1) (measurableSet_singleton _)
  have h4 := (N17_2Chart.isClosed_traceIn (K := closure (onSphere i.val)) isClosed_closure).measurableSet
  exact h1.inter (h2.inter (h3.inter h4))

variable (hc : Good c)

theorem measurable_pasteRun (t : ℝ) :
    Measurable (fun Y : Disks σ c → Curve => pasteRun hc Y t) := by
  unfold pasteRun
  by_cases h : t ∈ unitInterval ∧ t ∉ contacts σ c
  · simp only [dite_eq_left h]
    exact (N1_1.measurable_run _).comp (measurable_pi_apply _)
  · simp only [dite_eq_right h]
    exact measurable_const

/-- Glue the pieces, whenever they are pieces. -/
def glue (Y : Disks σ c → Curve) : Curve :=
  if h : ∀ i, Piece c i (Y i) then pastedPath hc h else default

theorem glue_eq {Y : Disks σ c → Curve} (h : ∀ i, Piece c i (Y i)) :
    glue hc Y = pastedPath hc h := dite_eq_left h

theorem measurable_glue : Measurable (glue hc : (Disks σ c → Curve) → Curve) := by
  have := countable_disks (σ := σ) hc
  have hS : MeasurableSet {Y : Disks σ c → Curve | ∀ i, Piece c i (Y i)} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurableSet_piece i).preimage (measurable_pi_apply i)
  let Z := fun Y : Disks σ c → Curve => if h : ∀ i, Piece c i (Y i) then pasteRaw hc h else default
  have hm : Measurable Z := by
    refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
    have he : (fun Y => Z Y t) = fun Y =>
        if (∀ i, Piece c i (Y i)) then pasteRun hc Y t else (default : RawCurve) t := by
      funext Y
      by_cases h : ∀ i, Piece c i (Y i)
      · simp only [Z, dite_eq_left h, ite_eq_left h]; rfl
      · simp only [Z, dite_eq_right h, ite_eq_right h]
    rw [he]
    exact Measurable.ite hS (measurable_pasteRun hc _) measurable_const
  have e : (glue hc : (Disks σ c → Curve) → Curve) = fun Y =>
      if ∀ i, Piece c i (Y i) then Curve.ofRaw (Z Y) else default := by
    funext Y
    by_cases h : ∀ i, Piece c i (Y i)
    · simp only [glue, Z, dite_eq_left h, ite_eq_left h]; rfl
    · simp only [glue, dite_eq_right h, ite_eq_right h]
  rw [e]
  exact Measurable.ite hS (CurveBorel.continuous_ofRaw.measurable.comp hm) measurable_const

end Glue

end IGBlueprint.Lib.N5_3Fin
