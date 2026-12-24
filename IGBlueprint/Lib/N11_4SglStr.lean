import IGBlueprint.Lib.N11_4SglUnd
import IGBlueprint.Lib.N11_4Rdm2Msr
import IGBlueprint.Lib.N7_3FinFitM
import IGBlueprint.Lib.N7_3FinLaws
import IGBlueprint.Lib.N14_4FinPrRead
import IGBlueprint.Lib.N14_1FinTrcFwdImg

/-! # Node 11.4, one pass at the gate: tools for the law of one stroke

`map_inj_curve`: a curve is determined by its picture in a chart. `complete_test`: the law of the chords which stay in a tube, tested with functions.
`chord_push`: the law of a chord is the law of the picture of the sampled stage. `gate_test`: the Markov property at the gate, tested with functions of the stage. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sgl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4Rgd
open IGBlueprint.Lib.N11_4Gate (gateData gateBack gate_markov_stage)

attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {k : ℝ} {d : ChordData}

theorem half_cpt : IsCompact (closure half) := isClosed_closure.isCompact

/-- **A curve is determined by its picture.** -/
theorem map_inj_curve {f : SphereMap} (hf : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) {c c' : Curve} (hc : c.trace ⊆ closure half)
    (hc' : c'.trace ⊆ closure half) (h : c.map f = c'.map f) : c = c' := by
  have hg : ContinuousOn (InverseOn f (closure half)) (f '' closure half) := N14_1.continuousOn_inverseOn half_cpt hf hi
  have hL := half_cpt.image_of_continuousOn hf
  have key : ∀ a : Curve, a.trace ⊆ closure half → (a.map f).map (InverseOn f (closure half)) = a := fun a ha => by
    rw [N17_2Chart.map_map half_cpt hL ha hf (mapsTo_image f _) hg, N17_2Chart.map_congr (g := id) ha fun q hq => ?_]
    · exact N1_1.map_id a
    · have h1 := N14_1.inverseOn_spec (f := f) (K := closure half) ⟨q, hq, rfl⟩
      exact hi h1.1 hq h1.2
  rw [← key c hc, h, key c' hc']

theorem cont_good (hd : d.good) : ContinuousOn d.f (closure half) := hd.2.1.2

/-- The law of a chord, read on the sampled stages. -/
def pic (d : ChordData) (a : Stage) : Curve := N14_4.mapOnTrace (closure half) d.f (pth a)

theorem meas_pic (hd : d.good) : Measurable (pic d) :=
  (N14_4.measurable_mapOnTrace half_cpt (cont_good hd)).comp measurable_pth

theorem chordal_push (hk : ordinary k) {w : Word} (hw : w.ready) : chordal k w = (stageLaw k w).map pth := by
  unfold chordal
  exact Measure.map_congr ((N8_1Fin.ae_reg hk hw).mono fun a ha => (pth_eq ha).symm)

theorem chord_push (hk : ordinary k) (hd : d.good) {w : Word} (hw : w.ready) (e : chordal k w = chordal k d.w) : d.law k = (stageLaw k w).map (pic d) := by
  have h1 : d.law k = (chordal k d.w).map (N14_4.mapOnTrace (closure half) d.f) :=
    Measure.map_congr ((N11_3Fin.ae_trace_half hk hd.1).mono fun c hc => (N14_4.mapOnTrace_apply hc).symm)
  rw [h1, ← e, chordal_push hk hw, Measure.map_map (N14_4.measurable_mapOnTrace half_cpt (cont_good hd)) measurable_pth]
  rfl

/-- **The chords which stay in a tube**, tested with functions. -/
theorem complete_test (hk : ordinary k) (hd : d.good) (hg : ∀ q ∈ closure half, d.f q = d.goal → q = pole) {T : Tube} (hT : T.valid) {F : Curve → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, ({y | y.finish = d.goal ∧ T.follows y} : Set Curve).indicator F y ∂d.law k = ∫⁻ y, F y ∂T.complete d k := by
  have hc := cont_good hd
  have mM := N14_4.measurable_mapOnTrace half_cpt hc
  have htr := N11_3Fin.ae_trace_half hk hd.1
  have h1 : d.law k = (chordal k d.w).map (N14_4.mapOnTrace (closure half) d.f) :=
    Measure.map_congr (htr.mono fun c hc => (N14_4.mapOnTrace_apply hc).symm)
  have mS : MeasurableSet {y : Curve | y.finish = d.goal ∧ T.follows y} :=
    (N11_3Fin.meas_finish (A := {d.goal}) isClosed_singleton).inter (N11_3Fin.meas_follows hT)
  have mS' : MeasurableSet {c : Curve | c.finish = pole ∧ T.follows (N14_4.mapOnTrace (closure half) d.f c)} :=
    (N11_3Fin.meas_finish (A := {pole}) isClosed_singleton).inter (mM (N11_3Fin.meas_follows hT))
  have e2 : T.complete d k = ((chordal k d.w).restrict {c | c.finish = pole ∧ T.follows (N14_4.mapOnTrace (closure half) d.f c)}).map
      (N14_4.mapOnTrace (closure half) d.f) := by
    show ((chordal k d.w).restrict {c | c.finish = pole ∧ T.follows (c.map d.f)}).map (fun c => c.map d.f) = _
    have e3 : ({c | c.finish = pole ∧ T.follows (c.map d.f)} : Set Curve) =ᵐ[chordal k d.w]
        {c | c.finish = pole ∧ T.follows (N14_4.mapOnTrace (closure half) d.f c)} :=
      htr.mono fun c hc => propext (by
        show (_ ∧ _) ↔ (_ ∧ _)
        rw [N14_4.mapOnTrace_apply hc])
    rw [Measure.restrict_congr_set e3]
    exact Measure.map_congr (ae_restrict_of_ae (htr.mono fun c hc => (N14_4.mapOnTrace_apply hc).symm))
  rw [h1, e2, lintegral_map (hF.indicator mS) mM, lintegral_map hF mM, ← lintegral_indicator mS']
  refine lintegral_congr_ae (htr.mono fun c hc' => ?_)
  have e4 : (N14_4.mapOnTrace (closure half) d.f c).finish = d.f c.finish := by
    rw [N14_4.mapOnTrace_apply hc']; exact (map_facts hc' hc).2.1
  have e5 : N14_4.mapOnTrace (closure half) d.f c ∈ {y : Curve | y.finish = d.goal ∧ T.follows y} ↔
      c ∈ {c : Curve | c.finish = pole ∧ T.follows (N14_4.mapOnTrace (closure half) d.f c)} := by
    show (_ ∧ _) ↔ (_ ∧ _)
    rw [e4]
    exact and_congr_left fun _ => ⟨hg _ (hc' (finish_mem _)), fun h => by rw [h]; rfl⟩
  show indicator _ F _ = indicator _ (fun c => F (N14_4.mapOnTrace (closure half) d.f c)) c
  by_cases h : c ∈ {c : Curve | c.finish = pole ∧ T.follows (N14_4.mapOnTrace (closure half) d.f c)}
  · rw [indicator_of_mem (e5.2 h), indicator_of_mem h]
  · rw [indicator_of_notMem (mt e5.1 h), indicator_of_notMem h]

/-- The stages whose pictures come to the gate before their end. -/
def cutSet (d : ChordData) (Z : Set Sph) : Set Stage := {a | ((pic d a).through Z).finish ∈ Z ∧ (pic d a).through Z ≠ pic d a}

/-- **The Markov property at the gate**, tested with functions of the stage. -/
theorem gate_test (hk : ordinary k) (hd : d.good) (hi : InjOn d.f (closure half)) {Z : Set Sph} (hZ : IsClosed Z) (hZh : Z ⊆ half) (h0 : d.launch ∉ Z) (h1 : d.goal ∉ Z)
    {w : Word} (hw : w.ready) (e₀ : chordal k w = chordal k d.w) :
    ∃ L : Kernel Curve Curve, IsFiniteKernel L ∧
      (∀ G : Curve × Curve → ℝ≥0∞, Measurable G →
        ∫⁻ a, (cutSet d Z).indicator (fun a => G ((pic d a).through Z, (pic d a).after ((pic d a).through Z))) a ∂stageLaw k w =
          ∫⁻ a, (cutSet d Z).indicator (fun a => ∫⁻ y, G ((pic d a).through Z, y) ∂L ((pic d a).through Z)) a ∂stageLaw k w) ∧
      ∀ᵐ a ∂stageLaw k w, a ∈ cutSet d Z → ∀ b, Back d ((pic d a).through Z) b →
        L ((pic d a).through Z) = (slit d b).law k := by
  obtain ⟨L, hL, h2, h3⟩ := gate_markov_stage k hk d hd hd.1 Z hZ hZh h0 h1
  have hc := cont_good hd
  have : IsProbabilityMeasure (stageLaw k w) := StageLaw.isProbabilityMeasure_stageLaw hk.1 hw.1
  have mY := meas_pic hd
  have mu : Measurable fun c : Curve => c.through Z := N37_3.measurable_through hZ
  have mv : Measurable fun c : Curve => c.after (c.through Z) := N11_3Fin.meas_rest measurable_id hZ
  have mA : MeasurableSet {u : Curve | u.finish ∈ Z} := N11_3Fin.meas_finish hZ
  set B : Set Curve := (fun c => c.through Z) ⁻¹' {u | u.finish ∈ Z} ∩ {c | c.through Z ≠ c} with hB
  have mB : MeasurableSet B := (mu mA).inter (measurableSet_eq_fun mu measurable_id).compl
  have eB : cutSet d Z = pic d ⁻¹' B := rfl
  refine ⟨L, hL, fun G hG => ?_, ?_⟩
  · have e := h2 _ mA fun u hu => hu
    have e1 := congrArg (fun m => ∫⁻ x, G x ∂m) e
    have : IsFiniteMeasure (d.law k) := by rw [chord_push hk hd hw e₀]; infer_instance
    have m2 : Measurable fun u => ∫⁻ y, G (u, y) ∂L u := hG.lintegral_kernel_prod_right'
    change ∫⁻ x, G x ∂(((d.law k).restrict B).map fun c => (c.through Z, c.after (c.through Z))) = ∫⁻ x, G x ∂((((d.law k).restrict B).map fun c => c.through Z) ⊗ₘ L) at e1
    have m3 : Measurable (B.indicator fun c : Curve => G (c.through Z, c.after (c.through Z))) := (hG.comp (mu.prodMk mv)).indicator mB
    have m4 : Measurable (B.indicator fun c : Curve => ∫⁻ y, G (c.through Z, y) ∂L (c.through Z)) := (m2.comp mu).indicator mB
    rw [lintegral_map hG (mu.prodMk mv), Measure.lintegral_compProd hG, lintegral_map m2 mu, ← lintegral_indicator mB, ← lintegral_indicator mB, chord_push hk hd hw e₀,
      lintegral_map m3 mY, lintegral_map m4 mY] at e1
    exact e1
  · have h4 := (ae_restrict_iff' mB).1 (ae_of_ae_map mu.aemeasurable h3)
    rw [chord_push hk hd hw e₀] at h4
    filter_upwards [ae_of_ae_map mY.aemeasurable h4] with a ha hC b hb
    obtain ⟨⟨e1, -⟩, -, e3, e4⟩ := ha hC
    have e5 : gateBack k d Z ((pic d a).through Z) = b := by
      refine map_inj_curve hc hi e4 hb.sub ?_
      rw [← N14_4.mapOnTrace_apply e4, ← N14_4.mapOnTrace_apply hb.sub, e3, hb.img]
    rw [e1]
    show (slit d (gateBack k d Z _)).law k = _
    rw [e5]

theorem seg_maps' {z b : Curve} (hb : Back d z b) {p : Sph} (hp : p ∈ closure half) : StrongMarkov.segChart b p ∈ closure half := by
  obtain ⟨a, v, ha, -, hv, -, e⟩ := hb.stage
  rw [e, StrongMarkov.segChart_spec ha hv hp]
  exact (N11_3Fin.zip_maps ha hv).1 hp

/-- **The chart after a cut sends only `pole` to `pole`.** -/
theorem back_pole {z b : Curve} (hb : Back d z b) {p : Sph} (hp : p ∈ closure half) (h : StrongMarkov.segChart b p = pole) : p = pole := by
  obtain ⟨a, v, ha, -, hv, -, e⟩ := hb.stage
  have hlt : (v : ℝ≥0∞) < a.life := by rw [ha.2.1]; exact ENNReal.coe_lt_top
  rw [e, StrongMarkov.segChart_spec ha hv hp] at h
  have hz := N4_6PostPhys.zipChart_geom ha.1 ha.2.2.1.1 ha.2.2.2 hv hlt
  rcases N7_4.mem_closure_half_cases .right hp with ⟨y, hy, rfl⟩ | rfl | rfl | ⟨y, -, rfl⟩ | ⟨y, -, rfl⟩
  · have h1 : a.zipChart v (pt y) = pole := h
    rw [hz.2.2.1 y hy] at h1
    exact absurd h1 (OnePoint.coe_ne_infty _)
  · rw [hz.2.2.2] at h
    exact absurd h (OnePoint.coe_ne_infty _)
  · rfl
  · rw [N14_1FinTrcFwd.zip_ext ha hv] at h
    exact absurd h (OnePoint.coe_ne_infty _)
  · rw [N14_1FinTrcFwd.zip_ext ha hv] at h
    exact absurd h (OnePoint.coe_ne_infty _)

end IGBlueprint.Lib.N11_4Sgl
