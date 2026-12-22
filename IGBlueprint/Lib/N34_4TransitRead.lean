import IGBlueprint.Lib.N34_4RayWalls
import IGBlueprint.Lib.N29_5Crosses
import IGBlueprint.Lib.N34_4_SampleWalls
import IGBlueprint.Lib.N29_8NameRay
import IGBlueprint.Lib.N29_2TipLogRead
import IGBlueprint.Lib.N34_3_LensShift
import IGBlueprint.Lib.N8_2CodeCont
import IGBlueprint.Lib.N8_2ArcStable
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N4_6CompactInverse
import IGBlueprint.Lib.N42_1RecordOperations
import IGBlueprint.Lib.N30_2Trace

/-!
# Node 34.4: the transit of the second wall is a measurable function of the two walls

The lens of a given name has a chart which is a measurable function of the ground ray. The
second wall passes through that lens, so its transit is the piece of its packed path between
entry and exit seen through the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N29_5 IGBlueprint.Lib.CurveBorel
open IGBlueprint.Lib.N29_8 (Tag)
open IGBlueprint.Lib.N42_1RecordOperations (mapCurve measurable_mapCurve)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

attribute [-instance] IGBlueprint.curveTopology

local instance : CompactSpace N42_1ChartRead.K :=
  isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

/-- A chart can be undone on curves measurably in the chart. -/
theorem exists_measurable_unmap :
    ∃ U : C(N42_1ChartRead.K, Sph) × Curve → Curve, Measurable U ∧
      ∀ f : C(N42_1ChartRead.K, Sph), Function.Injective f → ∀ d : Curve,
        d.trace ⊆ closure half → U (f, mapCurve f d) = d := by
  let S : Set (C(N42_1ChartRead.K, Sph) × Curve) :=
    {q | Function.Injective q.1 ∧ q.2.trace ⊆ closure half}
  have hS : MeasurableSet S :=
    (measurable_fst N4_6CompactInverse.measurableSet_injective).inter
      (measurable_snd (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)
  have := hS.standardBorel
  let Φ : S → C(N42_1ChartRead.K, Sph) × Curve := fun s => (s.1.1, mapCurve s.1.1 s.1.2)
  have hΦ : Measurable Φ := (measurable_fst.comp measurable_subtype_coe).prodMk
    (measurable_mapCurve.comp measurable_subtype_coe)
  have hinj : Function.Injective Φ := by
    rintro ⟨⟨f, d⟩, hf, hd⟩ ⟨⟨f', d'⟩, hf', hd'⟩ e
    have e1 : f = f' := congrArg Prod.fst e
    have e2 : mapCurve f d = mapCurve f' d' := congrArg Prod.snd e
    subst e1
    refine Subtype.ext (Prod.ext rfl ?_)
    change d = d'
    rw [N8_2CodeCont.mapCurve_eq_foldChart f hd, N8_2CodeCont.mapCurve_eq_foldChart f hd'] at e2
    refine N7_4.map_injective_on (K := closure half) isClosed_closure.isCompact hd hd'
      (N8_2CodeCont.continuous_foldChart f).continuousOn (fun a ha b hb h => ?_) e2
    rw [N8_2Arc.foldChart_apply f a ha, N8_2Arc.foldChart_apply f b hb] at h
    exact congrArg Subtype.val (hf h)
  obtain ⟨U, hU, hUe⟩ := (hΦ.measurableEmbedding hinj).exists_measurable_extend
    (g := fun s : S => s.1.2) (measurable_snd.comp measurable_subtype_coe)
    (fun _ => ⟨Curve.const pole⟩)
  exact ⟨U, hU, fun f hf d hd => congrFun hUe ⟨(f, d), hf, hd⟩⟩

/-- The packed path of a wall is a measurable function of its ray, on sample rays. -/
theorem exists_line_reader (p : Seed) (θ : ℝ) :
    ∃ Q : Ray → Curve, Measurable Q ∧ ∀ b, SampleRay b → (sheets p θ b 0).line →
      Q b = (sheets p θ b 0).packedLine := by
  choose M hM hMe using fun q : ℚ => N29_2.exists_measurable_tipLog_at (q : ℝ)
  let Y : Ray → ℚ → ℂ := fun b q => M q (N29_8.rayLimit b)
  have hY : Measurable Y :=
    measurable_pi_iff.2 fun q => (hM q).comp N29_8.measurable_rayLimit
  have hYe : ∀ b, SampleRay b → ∀ q : ℚ, Y b q = Ray.logPath ⊤ b (q : ℝ) := by
    rintro _ ⟨e, rfl, hg, ht, hU, hX, hne⟩ q
    change M q (N29_8.rayLimit e.sequence) = _
    rw [N29_8.rayLimit_sequence ht hU hX, hMe q e hg (hne _)]
    have h := N29_1.logPath_sequence ht 0 (q : ℝ)
    rw [← Lib.PlaneTurn.sequence_addIndex, N25_1.addIndex_zero] at h
    rw [h]
    simp [deck]
  let u : ℚ → unitInterval := fun q =>
    ⟨logistic q, (logistic_mem _).1.le, (logistic_mem _).2.le⟩
  have hu : DenseRange u := by
    have h1 : DenseRange (fun q : ℚ => (⟨logistic q, logistic_mem _⟩ : Ioo (0 : ℝ) 1)) := by
      have hc : Continuous (fun t : ℝ => (⟨logistic t, logistic_mem t⟩ : Ioo (0 : ℝ) 1)) := by
        refine Continuous.subtype_mk ?_ _
        exact Real.continuous_exp.div (continuous_const.add Real.continuous_exp)
          (fun t => (add_pos one_pos (Real.exp_pos t)).ne')
      have hs : Function.Surjective
          (fun t : ℝ => (⟨logistic t, logistic_mem t⟩ : Ioo (0 : ℝ) 1)) := fun x =>
        ⟨logit x.1, Subtype.ext (logistic_logit x.2)⟩
      exact hs.denseRange.comp Rat.denseRange_cast hc
    have h2 : DenseRange (fun x : Ioo (0 : ℝ) 1 =>
        (⟨x.1, x.2.1.le, x.2.2.le⟩ : unitInterval)) := by
      intro y
      rw [closure_subtype]
      have himg : Subtype.val '' range (fun x : Ioo (0 : ℝ) 1 =>
          (⟨x.1, x.2.1.le, x.2.2.le⟩ : unitInterval)) = Ioo (0 : ℝ) 1 := by
        ext z
        constructor
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
          exact x.2
        · exact fun hz => ⟨_, ⟨⟨z, hz⟩, rfl⟩, rfl⟩
      rw [himg, closure_Ioo zero_ne_one]
      exact y.2
    exact h2.comp h1 (Continuous.subtype_mk continuous_subtype_val _)
  let E : RawCurve → ℚ → Sph := fun c q => c (u q)
  have hE : Measurable E :=
    measurable_pi_iff.2 fun q => (continuous_eval_const (u q)).measurable
  have hEi : Function.Injective E := fun c c' h =>
    DFunLike.coe_injective (hu.equalizer c.continuous c'.continuous h)
  obtain ⟨R, hR, hRe⟩ := (hE.measurableEmbedding hEi).exists_measurable_extend
    (g := id) measurable_id (fun _ => ⟨ContinuousMap.const _ pole⟩)
  refine ⟨fun b => Curve.ofRaw (R (fun q => packed (Y b q))),
    CurveBorel.continuous_ofRaw.measurable.comp (hR.comp (measurable_pi_iff.2 fun q =>
      N34_3.continuous_packed.measurable.comp ((measurable_pi_apply q).comp hY))), ?_⟩
  intro b hb hl
  have hL : N34_3.ProperLine (sheets p θ b 0) := ⟨hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2⟩
  have e : (fun q => packed (Y b q)) = E (N34_3.lineRaw _ hL) := by
    funext q
    show packed (Y b q) = N34_3.lineFun (sheets p θ b 0) (logistic q)
    have h01 := logistic_mem (q : ℝ)
    have hlog : N34_3.logit (logistic q) = q := logit_logistic q
    rw [N34_3.lineFun, if_neg (not_le.2 h01.1), if_neg (not_le.2 h01.2), hlog, hYe b hb q]
    simp [sheets, Passage.logLine, deck]
  have h := congrFun hRe (N34_3.lineRaw _ hL)
  simp only [Function.comp_apply, id_eq] at h
  change Curve.ofRaw (R (fun q => packed (Y b q))) = _
  rw [e, h]
  exact (N34_3.packedLine_eq hL).symm

/-- The second ray of an ordinary sample, re-indexed with the first, is a sample ray. -/
private theorem ae_sample_companion {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray} (hp : p.good) (hk : p.q < 4)
    (hg : conicPair p P θ h γ) :
    ∀ᵐ x ∂P, SampleRay ((γ x 0).companion (γ x 1)) := by
  have hQ : ∀ᵐ e ∂p.rayLaw, e.generated ∧ N29_1.TipProps e ∧ Continuous e.U ∧
      Continuous e.X ∧ ∀ t : ℝ, e.η t ≠ 0 := by
    have h1 : ∀ᵐ e ∂p.rayLaw, e.generated :=
      (N21_3.rayLaw_planeLaw _ hp).2.1.mono fun _ h => h.1
    have h2 : ∀ᵐ e ∂p.rayLaw, Continuous e.X :=
      (N21_3.rayLaw_planeLaw _ hp).2.1.mono fun _ h => h.2.1
    filter_upwards [h1, h2, N29_1.ae_logProps hp hk, N23_1.ae_nonzero_rayLaw hp]
      with e he hX hlog hne
    exact ⟨he, hlog.toTipProps, (N20_0.continuous_of_generated he).1, hX, hne⟩
  filter_upwards [N34_3.ae_sample hp (hg.2.2.2.1 1) hQ] with x ⟨e, he, i, hi⟩
  refine sampleRay_addIndex ?_ _
  rw [hi, ← Lib.PlaneTurn.sequence_addIndex]
  exact sampleRay_addIndex ⟨e, rfl, he⟩ i

/-- Undoing a chart which is continuous and injective on the half disc. -/
theorem unmap_chart {U : C(N42_1ChartRead.K, Sph) × Curve → Curve}
    (hUe : ∀ f : C(N42_1ChartRead.K, Sph), Function.Injective f → ∀ d : Curve,
      d.trace ⊆ closure half → U (f, mapCurve f d) = d)
    (f : C(N42_1ChartRead.K, Sph)) (χ : Sph → Sph)
    (hf : ∀ y : N42_1ChartRead.K, f y = χ y)
    (hcont : ContinuousOn χ (closure half)) (hinj : InjOn χ (closure half)) (c : Curve)
    (htr : c.trace ⊆ χ '' closure half) :
    U (f, c) = c.map (InverseOn χ (closure half)) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hKc : IsCompact (χ '' closure half) := hK.image_of_continuousOn hcont
  have hinv : ContinuousOn (InverseOn χ (closure half)) (χ '' closure half) :=
    N14_1.continuousOn_inverseOn hK hcont hinj
  have hmaps : MapsTo (InverseOn χ (closure half)) (χ '' closure half) (closure half) :=
    fun z hz => (N14_1.inverseOn_spec hz).1
  have hrun : MapsTo c.run unitInterval (χ '' closure half) := fun v hv => htr ⟨v, hv, rfl⟩
  have hdt : (c.map (InverseOn χ (closure half))).trace ⊆ closure half := by
    change (Curve.ofFun (InverseOn χ (closure half) ∘ c.run)).trace ⊆ _
    rw [N30_2Trace.trace_ofFun (hinv.comp (N1_2.continuousOn_run c) hrun)]
    rintro _ ⟨v, hv, rfl⟩
    exact hmaps (hrun hv)
  have hback : mapCurve f (c.map (InverseOn χ (closure half))) = c := by
    rw [N8_2CodeCont.mapCurve_eq_foldChart f hdt]
    have e : EqOn (N8_2CodeCont.foldChart f) χ (closure half) := fun z hz => by
      rw [N8_2Arc.foldChart_apply f z hz]
      exact hf ⟨z, hz⟩
    rw [N17_2Chart.map_congr hdt e, N17_2Chart.map_map hKc hK htr hinv hmaps hcont]
    exact N7_4.map_congr_id htr fun z hz => (N14_1.inverseOn_spec hz).2
  have hinjf : Function.Injective f := fun y y' e =>
    Subtype.ext (hinj y.2 y'.2 ((hf y).symm.trans (e.trans (hf y'))))
  have := hUe f hinjf _ hdt
  rwa [hback] at this

/-- The piece of a path between two points of a chart, read through the chart, is measurable
in the data. -/
theorem measurable_chartPiece {X : Type*} [MeasurableSpace X]
    {U : C(N42_1ChartRead.K, Sph) × Curve → Curve} (hU : Measurable U)
    {B : Curve → Sph → Sph → Curve}
    (hB : Measurable fun z : Curve × Sph × Sph => B z.1 z.2.1 z.2.2)
    {C : X → C(N42_1ChartRead.K, Sph)} (hC : Measurable C) {Q : X → Curve} (hQ : Measurable Q)
    (y0 y1 : N42_1ChartRead.K) :
    Measurable fun x => U (C x, B (Q x) (C x y0) (C x y1)) := by
  have h0 : Measurable fun x => C x y0 := ContinuousMap.measurable_iff_eval.1 hC y0
  have h1 : Measurable fun x => C x y1 := ContinuousMap.measurable_iff_eval.1 hC y1
  have h2 : Measurable fun x => (Q x, C x y0, C x y1) := hQ.prodMk (h0.prodMk h1)
  have h3 : Measurable fun x => B (Q x) (C x y0) (C x y1) := hB.comp h2
  exact hU.comp (hC.prodMk h3)

/-- The transit of the second wall through the lens of name `i` is a measurable function of the
two walls. -/
theorem transit_read {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] (p : Seed)
    (P : Measure Ω) (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (hp : p.good)
    (hk : p.q < 4) (hg : conicPair p P θ h γ) (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ))
    (hb : ∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (γ x 0).ground
      ((γ x 0).companion (γ x 1))) (i : ℕ) :
    ∃ T : Ray × Ray → Curve, Measurable T ∧ ∀ᵐ x ∂P, ∀ l, Tag p (θ 0) (γ x 0).ground i l →
      T ((γ x 0).ground, (γ x 0).companion (γ x 1)) =
        l.transit p (θ 1) ((γ x 0).companion (γ x 1)) := by
  have : IsProbabilityMeasure P := hg.2.1
  obtain ⟨G, t, hGm, -, hGc, hGae⟩ := N29_8.names_ray (p := p) (P := P) (θ := θ) (h := h)
    (γ := γ) hp hk hg hd i
  let C : Ray → C(N42_1ChartRead.K, Sph) := fun a => ⟨fun y => G a y, (hGc a).restrict⟩
  have hC : Measurable C := ContinuousMap.measurable_iff_eval.2 fun y => hGm y.1 y.2
  obtain ⟨U, hU, hUe⟩ := exists_measurable_unmap
  obtain ⟨Q, hQ, hQe⟩ := exists_line_reader p (θ 1)
  have h0 : (pt 0 : Sph) ∈ closure half := N34_3.zero_mem_closure_half
  have h1 : (pole : Sph) ∈ closure half := N1_1.pole_mem_closure_half
  refine ⟨fun w => U (C w.1, (Q w.2).between (C w.1 ⟨pt 0, h0⟩) (C w.1 ⟨pole, h1⟩)),
    measurable_chartPiece (B := Curve.between) (C := fun w : Ray × Ray => C w.1)
      (Q := fun w : Ray × Ray => Q w.2) hU N14_1.measurable_between_points
      (hC.comp measurable_fst) (hQ.comp measurable_snd) _ _, ?_⟩
  filter_upwards [hGae, ae_strip_companion hp hk hg hd, ae_sample_companion hp hk hg]
    with x hG hs hS
  intro l hl
  have hlc : EqOn (G (γ x 0).ground) l.chart (closure half) := (hG l hl).1
  have hv : l.valid := hl.1.1.1
  have hcross := cells_cross hs (pinOrder hs) l hl.1.1
  have hq := hQe _ hS hs.2.1
  have e0 : C (γ x 0).ground ⟨pt 0, h0⟩ = l.entry := hlc h0
  have e1 : C (γ x 0).ground ⟨pole, h1⟩ = l.exit := hlc h1
  have htr : ((sheets p (θ 1) ((γ x 0).companion (γ x 1)) 0).packedLine.between
      l.entry l.exit).trace ⊆ l.chart '' closure half := by
    rw [hcross.2.1, hv.2.2.2.1.image_eq]
    exact inter_subset_right
  have h := unmap_chart hUe (C (γ x 0).ground) l.chart (fun y => hlc y.2) hv.2.2.1
    hv.2.2.2.1.injOn _ htr
  show U (C (γ x 0).ground, (Q ((γ x 0).companion (γ x 1))).between
    (C (γ x 0).ground ⟨pt 0, h0⟩) (C (γ x 0).ground ⟨pole, h1⟩)) = _
  rw [e0, e1, hq]
  exact h

end IGBlueprint.Lib.N34_4
