import IGBlueprint.Lib.N78_1FinWrdB
import IGBlueprint.Lib.N79_1RulCht
import IGBlueprint.Lib.N57_2FinWrd
import IGBlueprint.Lib.ExtWangWuLevelDil
import IGBlueprint.Lib.N78_2WordAbs
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N56_3FinStrand

/-!
# Node 78.1, the graph of the flow law: another chart of the same chamber

`D.chart` is a choice. Another chart `F` of `D` with the same marks is `D.chart` after a dilation. `Flw` and `Trm` say with `F`, and with the places
`y` of the base points in `F`, what `FlowPart` says with `D.chart` about a complete chamber and about the terminal word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mhg

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.Sec7.Lemma725RefFull (dilField measurable_dilField)
open IGBlueprint.Lib.N61_1 (wdil)

attribute [-instance] IGBlueprint.curveTopology

variable {p : PairParameters} {I : AnnularCut} {A : Curve} {s : Bool} {D : Chamber} {F : SphereMap} {y : Side → ℝ} {a : ℝ} {q : ℝ} {w : Word}
  {ν : Measure Curve}

/-- The word of a chamber with the entrance `en`, with the base points at the places `y`. -/
def wd (p : PairParameters) (s : Bool) (I : AnnularCut) (en : Sph) (y : Side → ℝ) : Word :=
  if s then p.word else if en = I.start false then ⟨[(y .left, p.right)], [(y .right, p.left)]⟩ else p.swap.word

/-- `y` are the places of the base points in the chart `F`, if they are needed. -/
def Pts (I : AnnularCut) (A : Curve) (s : Bool) (en : Sph) (F : SphereMap) (y : Side → ℝ) : Prop :=
  s = false → en = I.start false → ∀ σ, F (realPt (y σ)) = pt ((I.nearestBase A σ : ℂ) * Complex.I)

theorem wd_dil (en : Sph) : wdil a (wd p s I en y) = wd p s I en fun σ => a * y σ := by
  unfold wd
  split_ifs
  · exact ExtWangWuLevel.wdil_adjacent _ _ _
  · simp [N61_1.wdil]
  · exact ExtWangWuLevel.wdil_adjacent _ _ _

theorem dil_cl (ha : 0 < a) {c : Curve} (hc : c.trace ⊆ closure half) : (c.map (dilation a)).trace ⊆ closure half := by
  rw [N61_3Fin.map_trace (N61_1.continuous_dilation ha.ne').continuousOn]
  rintro _ ⟨x, hx, rfl⟩
  exact N6_5.dilation_mapsTo_closure_half ha (hc hx)

/-- **Two charts of a chamber.** -/
theorem exists_dil (hD : D.marked) (hp : pole ∉ closure D.U) (hF : StripChart F D.U D.enter D.leave) :
    ∃ a : ℝ, 0 < a ∧ EqOn F (D.chart ∘ dilation a) (closure half) :=
  N17_2Chart.stripChart_unique (fun h => hp (subset_closure h)) hF (N79_1Rul.chart_strip hD)

theorem word_of (hD : D.marked) (ha : 0 < a) (hF : EqOn F (D.chart ∘ dilation a) (closure half)) (h : Pts I A s D.enter F y) :
    I.word p s A D = wdil a (wd p s I D.enter y) := by
  rw [wd_dil]
  unfold AnnularCut.word wd
  cases s
  · by_cases he : D.enter = I.start false
    · have key : ∀ σ, (value (InverseOn D.chart (closure half) (pt ((I.nearestBase A σ : ℂ) * Complex.I)))).re = a * y σ := fun σ => by
        have h1 : D.chart (realPt (a * y σ)) = pt ((I.nearestBase A σ : ℂ) * Complex.I) := by
          rw [← h rfl he σ, hF (N9_8.realPt_mem_closure_half _)]
          show _ = D.chart (dilation a (realPt (y σ)))
          rw [N6_5.dilation_realPt]
        have h2 : InverseOn D.chart (closure half) (pt ((I.nearestBase A σ : ℂ) * Complex.I)) = realPt (a * y σ) := by
          have h5 := Classical.epsilon_spec (p := fun u => u ∈ closure half ∧ D.chart u = pt ((I.nearestBase A σ : ℂ) * Complex.I))
            ⟨_, N9_8.realPt_mem_closure_half _, h1⟩
          exact N79_1Rul.chart_inj hD h5.1 (N9_8.realPt_mem_closure_half _) (h5.2.trans h1.symm)
        rw [h2]; exact Complex.ofReal_re _
      simp only [he, ite_true, key, Bool.false_eq_true, ite_false]
    · simp only [he]; rfl
  · rfl

/-! ### Complete chambers -/

/-- The clause of a complete chamber, as in `FlowPart`. -/
def Flow (q : ℝ) (ν : Measure Curve) (D : Chamber) (w : Word) (G : Curve → HField) : Prop :=
  w.ordered ∧ HasLawOn ν G (w.field q) ∧ ∀ᵐ B ∂ν, (D.piece B).map (InverseOn D.chart (closure half)) = graphPath q w (G B)

/-- The same clause read in the chart `F`. -/
def Flw (q : ℝ) (ν : Measure Curve) (F : SphereMap) (w : Word) (G : Curve → HField) : Prop :=
  w.ordered ∧ HasLawOn ν G (w.field q) ∧ ∀ᵐ B ∂ν, B.between (F (pt 0)) (F pole) = (jointGraph ((q, w), G B)).map F

theorem joint_ae (hq : 0 < q) (hw : w.ordered) : ∀ᵐ h ∂w.field q, jointGraph ((q, w), h) = graphPath q w h ∧ (graphPath q w h).trace ⊆ closure half := by
  have h1 := N15_6.fieldGraph_graphPath hq hw
  have h2 := N57_2Fin.graph_ae hq hw
  have h3 : ∀ᵐ h ∂w.field q, jointGraph ((q, w), h) = graphPath q w h := by
    rw [← N37_3.paired_snd hq hw]
    have hB : StandardBorelSpace Curve := N56_3Fin.borel_curve
    refine (ae_map_iff measurable_snd.aemeasurable (measurableSet_eq_fun (N47_2FinLaw.meas_joint w) h1.1)).2 ?_
    filter_upwards [h1.2, h2] with x a b
    rw [a, b]
  have h4 : ∀ᵐ h ∂w.field q, (graphPath q w h).trace ⊆ closure half := by
    have := N3_2.ae_trace hq hw
    rw [← N79_1Rul.law_graph hq hw] at this
    exact ae_of_ae_map h1.1.aemeasurable this
  exact h3.and h4

theorem field_dil (hq : 0 < q) (hw : w.ordered) (ha : 0 < a) : (w.field q).map (dilField ha) = (wdil a w).field q := by
  rw [← N37_3.paired_snd hq (N61_1.ordered_wdil ha hw), ← ExtWangWuLevel.paired_dil hq hw ha, ← N37_3.paired_snd hq hw,
    Measure.map_map (measurable_dilField _) measurable_snd, Measure.map_map measurable_snd]
  · rfl
  · exact ((N61_1.measurable_cmap (N61_1.continuous_dilation ha.ne')).comp measurable_fst).prodMk ((measurable_dilField _).comp measurable_snd)

theorem graph_dil (hq : 0 < q) (hw : w.ordered) (ha : 0 < a) :
    ∀ᵐ h ∂w.field q, graphPath q (wdil a w) (dilField ha h) = (graphPath q w h).map (dilation a) := by
  have hB : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have h1 := N15_6.fieldGraph_graphPath hq hw
  have h2 := N15_6.fieldGraph_graphPath hq (N61_1.ordered_wdil ha hw)
  have hm := N61_1.measurable_cmap (N61_1.continuous_dilation ha.ne')
  have h3 := h2.2
  rw [← ExtWangWuLevel.paired_dil hq hw ha] at h3
  have h4 := ae_of_ae_map ((hm.comp measurable_fst).prodMk ((measurable_dilField ha).comp measurable_snd)).aemeasurable h3
  rw [← N37_3.paired_snd hq hw]
  refine (ae_map_iff measurable_snd.aemeasurable (measurableSet_eq_fun (h2.1.comp (measurable_dilField _)) (hm.comp h1.1))).2 ?_
  filter_upwards [h1.2, h4] with x b c
  show _ = (graphPath q w x.2).map (dilation a)
  rw [b]; exact c

theorem marks_of (hF : StripChart F D.U D.enter D.leave) : F (pt 0) = D.enter ∧ F pole = D.leave := hF.1.2

/-- From the coded chart to the chosen chart. -/
theorem flow_of (hq : 0 < q) (hD : D.marked) (hF : StripChart F D.U D.enter D.leave) (ha : 0 < a)
    (he : EqOn F (D.chart ∘ dilation a) (closure half)) {G : Curve → HField} (h : Flw q ν F w G) : Flow q ν D (wdil a w) (dilField ha ∘ G) := by
  obtain ⟨hw, hG, hB⟩ := h
  refine ⟨N61_1.ordered_wdil ha hw, ⟨(measurable_dilField _).comp_aemeasurable hG.1, ?_⟩, ?_⟩
  · rw [← AEMeasurable.map_map_of_aemeasurable (measurable_dilField _).aemeasurable hG.1, hG.2, field_dil hq hw ha]
  · have h1 := joint_ae hq hw
    have h2 := graph_dil hq hw ha
    rw [← hG.2] at h1 h2
    filter_upwards [hB, ae_of_ae_map hG.1 h1, ae_of_ae_map hG.1 h2] with B b1 ⟨b2, b3⟩ b4
    have b5 : (graphPath q w (G B)).map F = ((graphPath q w (G B)).map (dilation a)).map D.chart := by
      rw [N17_2Chart.map_map N79_1Rul.isCompact_half N79_1Rul.isCompact_half b3 (N61_1.continuous_dilation ha.ne').continuousOn
        (N6_5.dilation_mapsTo_closure_half ha) (N79_1Rul.chart_cont hD)]
      exact N17_2Chart.ofFun_congr fun u => he (b3 ⟨u, u.2, rfl⟩)
    show (B.between D.enter D.leave).map _ = graphPath q (wdil a w) (dilField ha (G B))
    rw [b4, ← (marks_of hF).1, ← (marks_of hF).2, b1, b2, b5, N79_1Rul.map_back hD (dil_cl ha b3)]

/-- From the chosen chart to the coded chart. -/
theorem code_of (hq : 0 < q) (hD : D.marked) (he : EqOn F D.chart (closure half)) {G : Curve → HField} (h : Flow q ν D w G)
    (hin : ∀ᵐ B ∂ν, (D.piece B).trace ⊆ closure D.U) : Flw q ν F w G := by
  obtain ⟨hw, hG, hB⟩ := h
  refine ⟨hw, hG, ?_⟩
  have h1 := joint_ae hq hw
  rw [← hG.2] at h1
  have e0 : F (pt 0) = D.enter := by
    rw [he ((congrArg pt Complex.ofReal_zero : realPt 0 = pt 0) ▸ N9_8.realPt_mem_closure_half 0)]; exact N79_1Rul.chart_zero hD
  have e1 : F pole = D.leave := by rw [he N1_1.pole_mem_closure_half]; exact (N79_1Rul.chart_strip hD).1.2.2
  have hcl : closure D.U = D.chart '' closure half := by
    refine Subset.antisymm (closure_minimal ?_ (N79_1Rul.isCompact_half.image_of_continuousOn (N79_1Rul.chart_cont hD)).isClosed) (N79_1Rul.chart_image hD)
    rw [← (N79_1Rul.chart_strip hD).1.1.1.2.2.1.image_eq]; exact image_mono subset_closure
  filter_upwards [hB, hin, ae_of_ae_map hG.1 h1] with B b1 b2 ⟨b3, b4⟩
  rw [e0, e1, b3]
  have hi := N14_1.continuousOn_inverseOn N79_1Rul.isCompact_half (N79_1Rul.chart_cont hD) (N79_1Rul.chart_inj hD)
  have hm : MapsTo (InverseOn D.chart (closure half)) (D.chart '' closure half) (closure half) := fun x hx => (N14_1.inverseOn_spec hx).1
  have b5 : (graphPath q w (G B)).map F = (graphPath q w (G B)).map D.chart := N17_2Chart.ofFun_congr fun u => he (b4 ⟨u, u.2, rfl⟩)
  rw [b5, ← b1, N17_2Chart.map_map (N79_1Rul.isCompact_half.image_of_continuousOn (N79_1Rul.chart_cont hD)) N79_1Rul.isCompact_half (hcl ▸ b2) hi hm
    (N79_1Rul.chart_cont hD)]
  have b6 : (D.piece B).map (D.chart ∘ InverseOn D.chart (closure half)) = (D.piece B).map id :=
    N17_2Chart.ofFun_congr fun u => (N14_1.inverseOn_spec (hcl ▸ b2 ⟨u, u.2, rfl⟩)).2
  rw [b6]; exact (N1_1.map_id _).symm

/-! ### The terminal word -/

/-- The clauses of `terminalWord` read in the chart `F`; `v` is the word of the chamber. -/
def Trm (p : PairParameters) (s : Bool) (I : AnnularCut) (F : SphereMap) (v w : Word) : Prop :=
  w.ready ∧ (∀ σ : Side, ∀ r, 0 ≤ r → F (realPt (σ.sign * r)) ∉ I.oneEdge → w.cum σ r = v.cum σ r) ∧
    ∀ x ∉ w.breaks, ∀ t : ℝ, F (realPt x) = pt ((I.modulus : ℂ) + t * Complex.I) →
      t - fullTurn * (⌊t / fullTurn⌋ : ℤ) ∉ I.rightBank.changes →
        w.heights p.q x = I.rightHeight p t + (if s then p.d else 0) - chi p.q * (if 0 < x then π / 2 else -(3 * π / 2))

theorem term_of (ha : 0 < a) (he : EqOn F (D.chart ∘ dilation a) (closure half)) {v : Word} (hv : I.word p s A D = wdil a v)
    (h : Trm p s I F v w) : I.terminalWord p s A D (wdil a w) := by
  obtain ⟨h1, h2, h3⟩ := h
  have e : ∀ x : ℝ, F (realPt (x / a)) = D.chart (realPt x) := fun x => by
    rw [he (N9_8.realPt_mem_closure_half _)]
    show D.chart (dilation a (realPt (x / a))) = _
    rw [N6_5.dilation_realPt, mul_div_cancel₀ _ ha.ne']
  refine ⟨QAbs.ready_wdil ha h1, fun σ r hr hn => ?_, fun x hx t ht hc => ?_⟩
  · rw [hv, QAbs.cum_wdil_div ha, QAbs.cum_wdil_div ha]
    exact h2 σ _ (div_nonneg hr ha.le) (by rw [← mul_div_assoc, e]; exact hn)
  · rw [QAbs.heights_wdil ha, h3 (x / a) (fun h => hx ?_) t ((e x).trans ht) hc]
    · simp only [div_pos_iff_of_pos_right ha]
    · rw [N7_4.wdil_breaks ha]; exact Finset.mem_image.2 ⟨_, h, by field_simp⟩

theorem trm_of (he : EqOn F D.chart (closure half)) (h : I.terminalWord p s A D w) : Trm p s I F (I.word p s A D) w := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, fun σ r hr hn => h2 σ r hr (by rwa [he (N9_8.realPt_mem_closure_half _)] at hn),
    fun x hx t ht => h3 x hx t (by rwa [he (N9_8.realPt_mem_closure_half _)] at ht)⟩

/-- The law in the two charts. -/
theorem law_dil (hq : 0 < q) (hw : w.ordered) (hD : D.marked) (ha : 0 < a) (he : EqOn F (D.chart ∘ dilation a) (closure half)) :
    inChart D.chart (chordal q (wdil a w)) = inChart F (chordal q w) := by
  have hm := N61_1.measurable_cmap (N61_1.continuous_dilation ha.ne')
  have h1 := N3_2.ae_trace hq hw
  have h2 : ∀ᵐ c ∂(chordal q w).map (fun c => c.map (dilation a)), c.trace ⊆ closure half := by
    rw [← N61_1.chordal_wdil' hq hw ha]; exact N3_2.ae_trace hq (N61_1.ordered_wdil ha hw)
  have h3 : AEMeasurable (fun c : Curve => c.map D.chart) ((chordal q w).map fun c => c.map (dilation a)) :=
    ⟨_, N17_2Layout.measurable_mapK (N79_1Rul.chart_cont hD), h2.mono fun c hc => (N17_2Layout.mapK_of hc).symm⟩
  unfold inChart
  rw [N61_1.chordal_wdil' hq hw ha, AEMeasurable.map_map_of_aemeasurable h3 hm.aemeasurable]
  refine Measure.map_congr (h1.mono fun c hc => ?_)
  show (c.map (dilation a)).map D.chart = c.map F
  rw [N17_2Chart.map_map N79_1Rul.isCompact_half N79_1Rul.isCompact_half hc (N61_1.continuous_dilation ha.ne').continuousOn
    (N6_5.dilation_mapsTo_closure_half ha) (N79_1Rul.chart_cont hD)]
  exact N17_2Chart.ofFun_congr fun u => (he (hc ⟨u, u.2, rfl⟩)).symm

theorem law_same (hq : 0 < q) (hw : w.ordered) (he : EqOn F D.chart (closure half)) :
    inChart D.chart (chordal q w) = inChart F (chordal q w) :=
  Measure.map_congr ((N3_2.ae_trace hq hw).mono fun _ hc => N17_2Chart.ofFun_congr fun u => (he (hc ⟨u, u.2, rfl⟩)).symm)

end IGBlueprint.Lib.N78_Mhg
