import IGBlueprint.Lib.N78_MztTxt
import IGBlueprint.Lib.N78_MztArr
import IGBlueprint.Lib.N79_1DltLin

/-!
# Node 78.1, `cx_cond`: one witness, with equality

`law_flow`: two images of one chordal law, one of them read from the other by `T`, have the same part on corresponding events. `wit_law`: on a witness the law of the last chamber
on the receiver is the image of the flow line in the lens on the landing event. It is `N78_Mxy.at_wit` with "=" in place of "≤".
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzt
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy IGBlueprint.Lib.N78_Mzf
open IGBlueprint.Lib.N78_Muf (wOf)

attribute [-instance] IGBlueprint.curveTopology

/-- **Two images of one chordal law.** -/
theorem law_flow {q : ℝ} (hq : flowing q) {v : Word} (hv : v.ready) {F f : SphereMap} (hF : ContinuousOn F (closure half))
    (hf : ContinuousOn f (closure half)) (hfp : ∀ z ∈ closure half, f z ≠ pole) {E B : Set Sph} (hE : IsClosed E) (hB : IsClosed (B ∪ {pole}))
    {A L : Set Curve} (hA : MeasurableSet A) (hL : MeasurableSet L) {T : Curve → Curve} (hT : Measurable T)
    (h : ∀ᵐ c ∂chordal q v, ((c.map f).through B ∈ L ↔ (c.map F).through E ∈ A) ∧ T ((c.map F).through E) = (c.map f).through B) :
    ((inChart f (chordal q v)).map fun c => c.through B).restrict L = ((flowTo q E F v).restrict A).map T := by
  have ht := N11_3Fin.ae_trace_half ⟨hq.1, hq.2.le⟩ hv
  have m1 : ∀ {g : SphereMap}, ContinuousOn g (closure half) → AEMeasurable (fun c : Curve => c.map g) (chordal q v) := fun hg =>
    N17_2Chart.aemeasurable_map half_compact hg ht
  have m2 : ∀ {g : SphereMap} {Z : Set Sph}, ContinuousOn g (closure half) → IsClosed Z →
      (inChart g (chordal q v)).map (fun c => c.through Z) = (chordal q v).map fun c => (c.map g).through Z := fun hg hZ =>
    AEMeasurable.map_map_of_aemeasurable (N37_3.measurable_through hZ).aemeasurable (m1 hg)
  have m3 : ∀ {g : SphereMap} {Z : Set Sph}, ContinuousOn g (closure half) → IsClosed Z →
      AEMeasurable (fun c : Curve => (c.map g).through Z) (chordal q v) := fun hg hZ => (N37_3.measurable_through hZ).comp_aemeasurable (m1 hg)
  rw [flowTo, m2 hF hE, QAbs.stop_law hq hv hf hfp B, m2 hf hB]
  refine Measure.ext fun S hS => ?_
  rw [Measure.restrict_apply hS, Measure.map_apply hT hS, Measure.restrict_apply (hT hS), Measure.map_apply_of_aemeasurable (m3 hf hB) (hS.inter hL),
    Measure.map_apply_of_aemeasurable (m3 hF hE) ((hT hS).inter hA)]
  refine measure_congr ?_
  filter_upwards [h, ht] with c h1 h2
  have hp : (c.map f).through (B ∪ {pole}) = (c.map f).through B := by
    refine QAbs.through_pole ?_ B
    rw [N9_3.trace_mapOn h2 hf]
    rintro ⟨z, hz, e⟩
    exact hfp z (h2 hz) e
  refine propext ?_
  show ((c.map f).through (B ∪ {pole}) ∈ S ∧ (c.map f).through (B ∪ {pole}) ∈ L) ↔ (T ((c.map F).through E) ∈ S ∧ (c.map F).through E ∈ A)
  rw [hp, h1.2, h1.1]

attribute [local irreducible] edgeOf Curve.through Curve.firstTime Arrives

section Pair
variable {p : PairParameters} {u : ℝ} {δ : Decor} {e : Exp} {D : ℝ} {j : Bool} {x : DirectedPair}
  {Cn : HField → Curve} {S : Stop} {g : Three × Curve → ℂ → ℝ} {A : Set Curve} {T : Curve → Curve}

/-- **One witness.** The chart and the word of the last chamber, and the law on the receiver as an image of the flow line in the lens. -/
theorem wit_law (hq : flowing p.q) {h : HField} {x' : DirectedPair} {γ : Ray × Ray} (hE : IsClosed (edgeOf (lensM e j x) (obs e δ x' γ)))
    (hA : MeasurableSet A) (hT : Measurable T) (hAr : ∀ c, c ∈ A ↔ Arrives (obs e δ x' γ) (lensM e j x) (!j) c) (hs : Succeeds e δ u D x' γ)
    (hD : TermDraw p j (wOf e δ u D j x' γ) (cxTerm p j (wOf e δ u D j x' γ)))
    (f₇ : ∀ D₀ ∈ (wOf e δ u D j x' γ).1.disks (wOf e δ u D j x' γ).2 (!j), (closure D₀.U ∩ (wOf e δ u D j x' γ).1.oneEdge).Nonempty →
      ∃ F, ChamberFits (lensM e j x) (wOf e δ u D j x' γ).1 D₀ (recSet (zM e j x) (zH e j x) (recAt p e j x Cn S h))
        (edgeOf (lensM e j x) (obs e δ x' γ)) (recAt p e j x Cn S h).2.finish F)
    (f₈ : ∀ D₀ ∈ (wOf e δ u D j x' γ).1.disks (wOf e δ u D j x' γ).2 (!j), (closure D₀.U ∩ (wOf e δ u D j x' γ).1.oneEdge).Nonempty →
      ∀ v, (wOf e δ u D j x' γ).1.terminalWord p (!j) (wOf e δ u D j x' γ).2 D₀ v →
        ∀ F, ChamberFits (lensM e j x) (wOf e δ u D j x' γ).1 D₀ (recSet (zM e j x) (zH e j x) (recAt p e j x Cn S h))
          (edgeOf (lensM e j x) (obs e δ x' γ)) (recAt p e j x Cn S h).2.finish F →
          N78_Mxw.Opens (movingWord p j) (recAt p e j x Cn S h).2.finish v ∧
            ∃ a : ℂ → ℝ, Lift H (localCoord F) a ∧ ∀ z ∈ H, v.mean p.q z = g (recAt p e j x Cn S h) (localCoord F z) - chi p.q * a z)
    (f₆ : ∀ D₀ ∈ (wOf e δ u D j x' γ).1.disks (wOf e δ u D j x' γ).2 (!j), (closure D₀.U ∩ (wOf e δ u D j x' γ).1.oneEdge).Nonempty →
      ∀ v, (wOf e δ u D j x' γ).1.terminalWord p (!j) (wOf e δ u D j x' γ).2 D₀ v →
        ∀ (T₀ : Set ℂ) (tip : Sph) (F : SphereMap), ChamberFits (lensM e j x) (wOf e δ u D j x' γ).1 D₀ T₀ (edgeOf (lensM e j x) (obs e δ x' γ)) tip F →
          ∀ᵐ c ∂chordal p.q v, Arrives (obs e δ x' γ) (lensM e j x) (!j) ((c.map F).through (edgeOf (lensM e j x) (obs e δ x' γ))) →
            ((c.map D₀.chart).through (wOf e δ u D j x' γ).1.oneEdge).finish ∈ (wOf e δ u D j x' γ).1.receive (!j))
    (f₉ : ∀ D₀ ∈ (wOf e δ u D j x' γ).1.disks (wOf e δ u D j x' γ).2 (!j), (closure D₀.U ∩ (wOf e δ u D j x' γ).1.oneEdge).Nonempty →
      ∀ v, (wOf e δ u D j x' γ).1.terminalWord p (!j) (wOf e δ u D j x' γ).2 D₀ v →
        ∀ (T₀ : Set ℂ) (tip : Sph) (F : SphereMap), ChamberFits (lensM e j x) (wOf e δ u D j x' γ).1 D₀ T₀ (edgeOf (lensM e j x) (obs e δ x' γ)) tip F →
          ∀ᵐ c ∂chordal p.q v,
            (((c.map D₀.chart).through (wOf e δ u D j x' γ).1.oneEdge).finish ∈ (wOf e δ u D j x' γ).1.receive (!j) →
              Arrives (obs e δ x' γ) (lensM e j x) (!j) ((c.map F).through (edgeOf (lensM e j x) (obs e δ x' γ)))) ∧
            T ((c.map F).through (edgeOf (lensM e j x) (obs e δ x' γ))) = (c.map D₀.chart).through (wOf e δ u D j x' γ).1.oneEdge) :
    ∃ (F : SphereMap) (v : Word), TipChart p.q (recSet (zM e j x) (zH e j x) (recAt p e j x Cn S h)) (edgeOf (lensM e j x) (obs e δ x' γ))
        (g (recAt p e j x Cn S h)) (recAt p e j x Cn S h).2.finish F v ∧
      N78_Mxw.Opens (movingWord p j) (recAt p e j x Cn S h).2.finish v ∧
      (cxTerm p j (wOf e δ u D j x' γ)).2.restrict (cxLands j (wOf e δ u D j x' γ)) =
        ((flowTo p.q (edgeOf (lensM e j x) (obs e δ x' γ)) F v).restrict A).map T := by
  obtain ⟨hmark, A', hord⟩ := wOf_held (j := j) hs
  obtain ⟨D₀, hD₀, hedge, -, v, hv, hlaw⟩ := hD
  obtain ⟨F, hF⟩ := f₇ D₀ hD₀ hedge
  obtain ⟨hop, a, ha, hmean⟩ := f₈ D₀ hD₀ hedge v hv F hF
  have b₆ := f₆ D₀ hD₀ hedge v hv _ _ F hF
  have b₉ := f₉ D₀ hD₀ hedge v hv _ _ F hF
  refine ⟨F, v, ⟨hv.1, hF.start, hF.out, hF.ext, a, ha, hmean⟩, hop, ?_⟩
  rw [hlaw]
  obtain ⟨_, _, hext⟩ := hF.ext
  have hchart : StripChart D₀.chart D₀.U D₀.enter D₀.leave := N79_1Rul.chart_strip hD₀.2.1
  have hfar : ∀ z ∈ closure half, D₀.chart z ∈ closure D₀.U := fun z hz =>
    closure_mono (image_subset_iff.2 hchart.1.1.1.2.2.1.mapsTo) (hchart.1.1.2.image_closure (mem_image_of_mem _ hz))
  refine law_flow hq hv.1 hext.2 hchart.1.1.2 (fun z hz e => N78_Mhg.far_pole hmark hord hD₀ (e ▸ hfar z hz)) hE (QWrap.closed_one _) hA
    (N1_1.measurable_finish (N79_1Dlt.meas_receive hmark _)) hT ?_
  filter_upwards [b₆, b₉] with c h1 h2
  exact ⟨⟨fun h3 => (hAr _).2 (h2.1 h3), fun h3 => h1 ((hAr _).1 h3)⟩, h2.2⟩

end Pair

end IGBlueprint.Lib.N78_Mzt
