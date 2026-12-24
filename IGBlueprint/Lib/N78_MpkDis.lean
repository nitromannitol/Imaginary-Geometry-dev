import IGBlueprint.S04Path
import IGBlueprint.Lib.N5_2FirstContactMeasure
import IGBlueprint.Lib.N5_2FinP
import IGBlueprint.Lib.N9_4FinJnt
import IGBlueprint.Lib.N43_1FinCell

/-!
# Node 78.1, the Markov step: integration over the law of the field given the chord

`disint`: an event of the chord and of two curves stopped at the chord, integrated over the law of the field given the chord.
`given_chord`: the law of the field given the chord, with the fields of the pockets (node 4.5).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N78_Mpk

open IGBlueprint IGBlueprint.Lib

attribute [-instance] curveTopology

/-- Stopping a curve at another one is measurable. -/
theorem measurable_stopAt : Measurable fun x : Curve × Curve => x.1.through x.2.trace :=
  CurveMeas.measurable_part.comp (measurable_fst.prodMk (measurable_const.prodMk N5_2.measurable_pair_firstTime))

/-- An event of the condition and of the field. -/
theorem disint_event {P : Measure HField} [IsProbabilityMeasure P] {F : HField → Curve} (hF : Measurable F) {K : Curve → Measure HField}
    (hK : Given P F id K) {A : Set (Curve × HField)} (hA : MeasurableSet A) :
    P {h | (F h, h) ∈ A} = ∫⁻ c, K c {h | (c, h) ∈ A} ∂P.map F := by
  obtain ⟨κ, hκ, h1, h2⟩ := N1_1.map_pair_eq_compProd hK
  have h3 : P {h | (F h, h) ∈ A} = P.map (fun h => (F h, id h)) A := (Measure.map_apply (hF.prodMk measurable_id) hA).symm
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hF.aemeasurable).2 inferInstance
  rw [h3, h2, Measure.compProd_apply hA]
  exact lintegral_congr_ae (h1.mono fun c e => congrArg (fun m : Measure HField => m {h | (c, h) ∈ A}) e)

/-- The event of the chord and of two curves, stopped at the chord. -/
def Ev (E : Set Curve) (B : Set (Curve × Curve × Curve)) (S₁ S₂ : HField → Curve) : Set (Curve × HField) :=
  {x | x.1 ∈ E ∧ (x.1, (S₁ x.2).through x.1.trace, (S₂ x.2).through x.1.trace) ∈ B}

theorem measurable_ev {E : Set Curve} (hE : MeasurableSet E) {B : Set (Curve × Curve × Curve)} (hB : MeasurableSet B) {S₁ S₂ : HField → Curve}
    (m1 : Measurable S₁) (m2 : Measurable S₂) : MeasurableSet (Ev E B S₁ S₂) := by
  have b1 : Measurable fun x : Curve × HField => (S₁ x.2, x.1) := (m1.comp measurable_snd).prodMk measurable_fst
  have b2 : Measurable fun x : Curve × HField => (S₂ x.2, x.1) := (m2.comp measurable_snd).prodMk measurable_fst
  have a1 := measurable_stopAt.comp b1
  have a2 := measurable_stopAt.comp b2
  have a3 := measurable_fst.prodMk (a1.prodMk a2)
  exact MeasurableSet.inter (measurable_fst hE) (a3 hB)

/-- **Integration over the law given the chord.** -/
theorem disint {P : Measure HField} [IsProbabilityMeasure P] {F : HField → Curve} (hF : Measurable F) {K : Curve → Measure HField} (hK : Given P F id K)
    {R₁ R₂ : HField → Curve} (h1 : AEMeasurable R₁ P) (h2 : AEMeasurable R₂ P) {E : Set Curve} (hE : MeasurableSet E) {B : Set (Curve × Curve × Curve)}
    (hB : MeasurableSet B) :
    P {h | F h ∈ E ∧ (F h, (R₁ h).through (F h).trace, (R₂ h).through (F h).trace) ∈ B} =
      ∫⁻ c in E, K c {h | (c, (R₁ h).through c.trace, (R₂ h).through c.trace) ∈ B} ∂P.map F := by
  obtain ⟨S₁, m1, e1⟩ := h1
  obtain ⟨S₂, m2, e2⟩ := h2
  have a1 : P {h | F h ∈ E ∧ (F h, (R₁ h).through (F h).trace, (R₂ h).through (F h).trace) ∈ B} = P {h | (F h, h) ∈ Ev E B S₁ S₂} := by
    refine measure_congr ?_
    filter_upwards [e1, e2] with h x1 x2
    refine propext ?_
    show (F h ∈ E ∧ (F h, (R₁ h).through (F h).trace, (R₂ h).through (F h).trace) ∈ B) ↔ (F h ∈ E ∧ (F h, (S₁ h).through (F h).trace, (S₂ h).through (F h).trace) ∈ B)
    rw [x1, x2]
  rw [a1, disint_event hF hK (measurable_ev hE hB m1 m2), ← lintegral_indicator hE]
  refine lintegral_congr_ae ?_
  filter_upwards [N43_1Fin.given_all hK (e1.and e2)] with c x2
  by_cases hc : c ∈ E
  · rw [indicator_of_mem hc]
    refine measure_congr ?_
    filter_upwards [x2] with h ⟨y1, y2⟩
    refine propext ?_
    show (c ∈ E ∧ (c, (S₁ h).through c.trace, (S₂ h).through c.trace) ∈ B) ↔ (c, (R₁ h).through c.trace, (R₂ h).through c.trace) ∈ B
    rw [y1, y2]
    exact and_iff_right hc
  · rw [indicator_of_notMem hc]
    have h0 : {h | (c, h) ∈ Ev E B S₁ S₂} = ∅ := eq_empty_of_forall_notMem fun h hh => hc hh.1
    rw [h0, measure_empty]

/-- **The law of the field given the chord.** -/
theorem given_chord {q : ℝ} {w : Word} (hq : ordinary q) (hw : w.ready) :
    Measurable (graphPath q w) ∧ (w.field q).map (graphPath q w) = chordal q w ∧ Conditional (w.field q) (graphPath q w) id (PocketFields q w) := by
  have hGm := (N15_6.fieldGraph_graphPath hq.1 hw.1).1
  have hm : Measurable fun h : HField => (graphPath q w h, h) := hGm.prodMk measurable_id
  have hg := N5_2Fin.graph_pair hq.1 hw.1
  have h1 : (w.field q).map (graphPath q w) = (paired q w).map Prod.fst := by rw [← hg, Measure.map_map measurable_fst hm]; rfl
  refine ⟨hGm, h1.trans (N15_6.paired_fst hq.1 hw.1), ?_⟩
  obtain ⟨K, k1, k2⟩ := (n4_5 q w hq hw).2.1
  rw [← h1] at k2
  rw [← hg] at k1
  exact ⟨K, (N9_4Fin.given_map hm measurable_fst measurable_snd).1 k1, k2⟩

end IGBlueprint.Lib.N78_Mpk
