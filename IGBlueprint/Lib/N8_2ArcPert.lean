import IGBlueprint.Lib.N8_2ArcStable
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N74_1Prefix

/-!
# Node 8.2: two coded passes with nearby charts

Two coded passes over the same word and field, whose initial chart codes and initial traced curves
are uniformly close, trace uniformly close curves.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Geometry (CodedCursor stepCode idCode connectX)
open IGBlueprint.Lib.N7_3Base (PassWordOK sepSiteCount)
open IGBlueprint.Lib.N8_2PassPrem (codedArc)
open IGBlueprint.Lib.N42_1ChartRead (K)
open IGBlueprint.Lib.N42_1RecordOperations (mapCurve compCode)

local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

/-- Images of one curve under uniformly close codes are close. -/
theorem dist_mapCurve_le {F1 F2 : C(K,Sph)} {ε : ℝ} (h : ∀ z : K, sdist (F1 z) (F2 z) ≤ ε)
    (c : Curve) : dist (mapCurve F1 c) (mapCurve F2 c) ≤ ε := by
  have hε : 0 ≤ ε :=
    (IGBlueprint.Lib.sdist_nonneg _ _).trans (h ⟨pt 0, pt_zero_mem⟩)
  unfold mapCurve
  rw [CurveBorel.dist_ofRaw]
  refine (CurveBorel.matchCost_le_mc _ _ (OrderIso.refl _)).trans (CurveBorel.mc_le _ _ _ fun u => ?_)
  unfold N4_6RandomMap.rawImage
  split_ifs with hc
  · exact h _
  · show sdist pole pole ≤ ε
    rw [CurveBorel.sdist_self]; exact hε

/-- A curve whose trace stays near a point is near the constant curve at that point. -/
theorem dist_const_le {c : Curve} {z : Sph} {ε : ℝ} (h : ∀ x ∈ c.trace, sdist x z ≤ ε) :
    dist c (Curve.const z) ≤ ε := by
  have e : Curve.const z = Curve.ofRaw (ContinuousMap.const _ z) := by
    have hex : ∃ p : RawCurve, ∀ u : unitInterval, p u = z :=
      ⟨ContinuousMap.const _ z, fun _ => rfl⟩
    unfold Curve.const Curve.ofFun
    exact congrArg Curve.ofRaw (ContinuousMap.ext (Classical.epsilon_spec hex))
  have h2 : dist (Curve.ofRaw c.rep) (Curve.ofRaw (ContinuousMap.const _ z)) ≤ ε := by
    rw [CurveBorel.dist_ofRaw]
    exact (CurveBorel.matchCost_le_mc _ _ (OrderIso.refl _)).trans
      (CurveBorel.mc_le _ _ _ fun u => h _ (N17_2Chart.rep_mem_trace c u))
  rwa [N17_2Chart.ofRaw_rep, ← e] at h2

/-- Real translation moves no point of the closed half-plane far. -/
theorem sdist_translateCode_le (x : ℝ) (z : K) :
    sdist (N42_1RecordOperations.translateCode x z) (z : Sph) ≤ Real.pi * |x| := by
  have h0 : 0 ≤ Real.pi * |x| := mul_nonneg Real.pi_pos.le (abs_nonneg _)
  obtain ⟨z, hz⟩ := z
  change sdist (translate (x : ℂ) z) z ≤ _
  induction z using OnePoint.rec with
  | infty =>
    change sdist pole pole ≤ _
    rw [CurveBorel.sdist_self]; exact h0
  | coe z =>
    change sdist (pt (z + (x : ℂ))) (pt z) ≤ _
    refine (N74_1Prefix.sdist_pt_le _ _).trans (le_of_eq ?_)
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]

/-- The state after an active step keeps the invariant of the traced curve. -/
private theorem inv_next {F : C(K,Sph)} {q : Curve} (hF : ∀ z : K, F z ∈ closure half)
    (hq : q.start = pt 0) (hqt : q.trace ⊆ closure half)
    (hqf : q.finish = N8_2CodeCont.foldChart F (pt 0)) (w' : Word) {a : Stage}
    (hlt : a.life < ⊤) (hgen : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    (hz2 : MapsTo (a.zipChart a.life.toNNReal) (closure half) (closure half))
    (hz1 : ContinuousOn (a.zipChart a.life.toNNReal) (closure half))
    (hz3 : ∀ z ∈ QuantumZipper.H, a.zipChart a.life.toNNReal (pt z) =
      pt (a.unzip a.life.toNNReal z))
    (hz4 : a.zipChart a.life.toNNReal (pt 0) = pt (a.η a.life.toNNReal)) :
    (∀ z : K, N42_1StageChartCode.chartCode a a.life.toNNReal z ∈ closure half) ∧
    Inv (compCode (F, N42_1StageChartCode.chartCode a a.life.toNNReal), w', false,
      q.join (mapCurve F (Curve.ofRaw (PathMeasurable.raw a)))) := by
  set t := a.life.toNNReal with ht
  have hpp := path_piece hgen
  have hj := inv_join hF hq hqt hqf hpp.2.1 hpp.2.2
  have hchart : ∀ z : K, N42_1StageChartCode.chartCode a t z = a.zipChart t z :=
    fun z => N42_1StageChartCode.chartCode_eq hW hW0 t hz1 hz3 z
  have hmaps : ∀ z : K, N42_1StageChartCode.chartCode a t z ∈ closure half :=
    fun z => by rw [hchart]; exact hz2 z.2
  have hcomp : ∀ z : K, compCode (F, N42_1StageChartCode.chartCode a t) z =
      F ⟨_, hmaps z⟩ := fun z => N42_1RecordOperations.compCode_eq hmaps z
  have hfin : a.path.finish = pt (a.η t) := by
    rw [N62_4.finish_eq_endpoint hgen]
    unfold Stage.endPoint
    rw [if_neg hlt.ne]
  refine ⟨hmaps, ?_⟩
  rw [hpp.1]
  refine ⟨hj.1, hj.2.1, fun _ => ⟨fun z => ?_, ?_⟩⟩
  · show compCode (F, N42_1StageChartCode.chartCode a t) z ∈ closure half
    rw [hcomp]; exact hF _
  · show (q.join (mapCurve F a.path)).finish =
      N8_2CodeCont.foldChart (compCode (F, N42_1StageChartCode.chartCode a t)) (pt 0)
    rw [hj.2.2, hfin, foldChart_apply _ _ pt_zero_mem, hcomp]
    have e : N42_1StageChartCode.chartCode a t ⟨pt 0, pt_zero_mem⟩ = pt (a.η t) := by
      rw [hchart]; exact hz4
    have hm : pt (a.η t) ∈ closure half := e ▸ hmaps _
    rw [foldChart_apply F _ hm]
    exact congrArg F (Subtype.ext e.symm)

/-- Appending images of one piece keeps two traced curves close. -/
private theorem dist_join_piece {F1 F2 : C(K,Sph)} {q1 q2 d : Curve} {ε : ℝ}
    (h1 : q1.finish = N8_2CodeCont.foldChart F1 (pt 0))
    (h2 : q2.finish = N8_2CodeCont.foldChart F2 (pt 0))
    (hd : d.start = pt 0) (hdt : d.trace ⊆ closure half)
    (hF : ∀ z : K, sdist (F1 z) (F2 z) ≤ ε) (hq : dist q1 q2 ≤ ε) :
    dist (q1.join (mapCurve F1 d)) (q2.join (mapCurve F2 d)) ≤ ε := by
  have hm : ∀ (F : C(K,Sph)) (q : Curve), q.finish = N8_2CodeCont.foldChart F (pt 0) →
      q.finish = (mapCurve F d).start := by
    intro F q h
    rw [N8_2CodeCont.mapCurve_eq_foldChart F hdt,
      N6_3OpeningSegment.map_start (N8_2CodeCont.continuous_foldChart F), hd, h]
  exact (CurveMeas.dist_join_le (hm F1 q1 h1) (hm F2 q2 h2)).trans
    (max_le hq (dist_mapCurve_le hF d))

/-- Coded passes with close charts and close pasts trace close curves. -/
theorem ae_dist_iterate {k : ℝ} (hk : ordinary k) (s : Side) {ε : ℝ} (n : ℕ) :
    ∀ w : Word, PassWordOK k s w → ∀ (F1 F2 : C(K,Sph)) (q1 q2 : Curve),
      Inv (F1, w, false, q1) → Inv (F2, w, false, q2) →
      (∀ z : K, sdist (F1 z) (F2 z) ≤ ε) → dist q1 q2 ≤ ε →
      ∀ᵐ h ∂w.field k, dist (((stepCode k s)^[n] ((F1, w, false, q1), h)).1.2.2.2)
        (((stepCode k s)^[n] ((F2, w, false, q2), h)).1.2.2.2) ≤ ε := by
  induction n with
  | zero => exact fun w _ F1 F2 q1 q2 _ _ _ hq => Eventually.of_forall fun _ => hq
  | succ n ih =>
    intro w hw F1 F2 q1 q2 hI1 hI2 hF hq
    obtain ⟨h1s, h1t, h1r⟩ := hI1
    obtain ⟨h2s, h2t, h2r⟩ := hI2
    obtain ⟨hF1, hf1⟩ := h1r rfl
    obtain ⟨hF2, hf2⟩ := h2r rfl
    have hjoin : ∀ d : Curve, d.start = pt 0 → d.trace ⊆ closure half →
        dist (q1.join (mapCurve F1 d)) (q2.join (mapCurve F2 d)) ≤ ε :=
      fun d hd hdt => dist_join_piece hf1 hf2 hd hdt hF hq
    have hdone : ∀ (w' : Word) (r1 r2 : Curve), dist r1 r2 ≤ ε → ∀ h : HField,
        dist (((stepCode k s)^[n] ((F1, w', true, r1), h)).1.2.2.2)
          (((stepCode k s)^[n] ((F2, w', true, r2), h)).1.2.2.2) ≤ ε := by
      intro w' r1 r2 h h'
      rw [iterate_done _ _ _ _ rfl, iterate_done _ _ _ _ rfl]
      exact h
    by_cases hr : w.ready
    · set S : Set (((C(K,Sph) × Curve) × (C(K,Sph) × Curve)) × Word × HField) :=
        {p | dist (((stepCode k s)^[n] ((p.1.1.1, p.2.1, false, p.1.1.2), p.2.2)).1.2.2.2)
          (((stepCode k s)^[n] ((p.1.2.1, p.2.1, false, p.1.2.2), p.2.2)).1.2.2.2) ≤ ε} with hS
      have hSm : MeasurableSet S := by
        have hit : ∀ g : ((C(K,Sph) × Curve) × (C(K,Sph) × Curve)) × Word × HField →
            CodedCursor × HField, Measurable g →
            Measurable fun p => (((stepCode k s)^[n] (g p)).1.2.2.2) := by
          intro g hg
          exact (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp
            (((N7_3Geometry.measurable_stepCode k s).iterate n).comp hg)
        have hg : ∀ b : (((C(K,Sph) × Curve) × (C(K,Sph) × Curve)) × Word × HField) →
            C(K,Sph) × Curve, Measurable b →
            Measurable fun p : ((C(K,Sph) × Curve) × (C(K,Sph) × Curve)) × Word × HField =>
              (((b p).1, p.2.1, false, (b p).2), p.2.2) := by
          intro b hb
          exact ((measurable_fst.comp hb).prodMk ((measurable_fst.comp measurable_snd).prodMk
            (measurable_const.prodMk (measurable_snd.comp hb)))).prodMk
              (measurable_snd.comp measurable_snd)
        have m1 := hit _ (hg _ (measurable_fst.comp measurable_fst))
        have m2 := hit _ (hg _ (measurable_snd.comp measurable_fst))
        exact measurableSet_le (m1.dist m2) measurable_const
      set Φ : Stage → (C(K,Sph) × Curve) × (C(K,Sph) × Curve) := fun a =>
        ((compCode (F1, N42_1StageChartCode.chartCode a a.life.toNNReal),
          q1.join (mapCurve F1 (Curve.ofRaw (PathMeasurable.raw a)))),
         (compCode (F2, N42_1StageChartCode.chartCode a a.life.toNNReal),
          q2.join (mapCurve F2 (Curve.ofRaw (PathMeasurable.raw a))))) with hΦ
      have hΦm : Measurable Φ := by
        have ht : Measurable fun a : Stage => a.life.toNNReal :=
          ENNReal.measurable_toNNReal.comp PathMeasurable.measurable_life
        have hc : ∀ (F : C(K,Sph)) (q : Curve), Measurable fun a : Stage =>
            (compCode (F, N42_1StageChartCode.chartCode a a.life.toNNReal),
              q.join (mapCurve F (Curve.ofRaw (PathMeasurable.raw a)))) := by
          intro F q
          refine Measurable.prodMk ?_ ?_
          · exact N42_1RecordOperations.measurable_compCode.comp (measurable_const.prodMk
              (N42_1StageChartCode.measurable_chartCode.comp (measurable_id.prodMk ht)))
          · exact CurveMeas.measurable_join.comp (measurable_const.prodMk
              (N42_1RecordOperations.measurable_mapCurve.comp
                (measurable_const.prodMk PathMeasurable.measurable_path')))
        exact (hc F1 q1).prodMk (hc F2 q2)
      have hA := ae_active_gen hk hw hr (Φ := Φ) hΦm hSm (by
        intro h hlt hgen hW hW0 hok _ _ hz
        set a := sampleStage (k, w, h) with ha
        obtain ⟨hz1, hz2, hz3, hz4⟩ := hz
        have n1 := inv_next hF1 h1s h1t hf1 (a.reword w a.life.toNNReal) hlt hgen hW hW0
          hz2 hz1 hz3 hz4
        have n2 := inv_next hF2 h2s h2t hf2 (a.reword w a.life.toNNReal) hlt hgen hW hW0
          hz2 hz1 hz3 hz4
        have hpp := path_piece hgen
        refine ih _ hok _ _ _ _ n1.2 n2.2 (fun z => ?_) ?_
        · exact le_of_eq_of_le (congrArg₂ sdist (N42_1RecordOperations.compCode_eq n1.1 z)
            (N42_1RecordOperations.compCode_eq n1.1 z)) (hF _)
        · rw [hpp.1]; exact hjoin _ hpp.2.1 hpp.2.2)
      filter_upwards [hA] with h hh
      have hpp := path_piece hh.1
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      by_cases ht : (sampleStage (k, w, h)).life = ⊤
      · rw [N7_3OnePass.stepCode_top hr ht, N7_3OnePass.stepCode_top hr ht]
        refine hdone w _ _ ?_ h
        rw [hpp.1]; exact hjoin _ hpp.2.1 hpp.2.2
      · rw [N7_3OnePass.stepCode_next hr ht, N7_3OnePass.stepCode_next hr ht]
        exact hh.2.2.2 (lt_top_iff_ne_top.2 ht)
    · by_cases hE : w.sites s ∩ s.ray = ∅
      · refine Eventually.of_forall fun h => ?_
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
          N7_3OnePass.stepCode_empty hr hE, N7_3OnePass.stepCode_empty hr hE]
        exact hdone w _ _ (hjoin _ (ray_piece s).1 (ray_piece s).2) h
      · have hne : (w.sites s ∩ s.ray).Nonempty := nonempty_iff_ne_empty.2 hE
        have hc := N7_3Base.connect_ok hk hw hr hne
        set x := connectX s w with hx
        have hl := line_piece x
        have hmaps : ∀ z : K, N42_1RecordOperations.translateCode x z ∈ closure half :=
          N42_1RecordOperations.translateCode_maps x
        have hI : ∀ (F : C(K,Sph)) (q : Curve), (∀ z : K, F z ∈ closure half) → q.start = pt 0 →
            q.trace ⊆ closure half → q.finish = N8_2CodeCont.foldChart F (pt 0) →
            Inv (compCode (F, N42_1RecordOperations.translateCode x), w.atNewRoot k x, false,
              q.join (mapCurve F (Curve.ofRaw (N42_1RecordOperations.rawLine x)))) := by
          intro F q hF hq hqt hqf
          have hj := inv_join hF hq hqt hqf hl.1 hl.2.2
          have hcomp : ∀ z : K, compCode (F, N42_1RecordOperations.translateCode x) z =
              F ⟨_, hmaps z⟩ := fun z => N42_1RecordOperations.compCode_eq hmaps z
          refine ⟨hj.1, hj.2.1, fun _ => ⟨fun z => ?_, ?_⟩⟩
          · show compCode (F, N42_1RecordOperations.translateCode x) z ∈ closure half
            rw [hcomp]; exact hF _
          · show (q.join (mapCurve F (Curve.ofRaw (N42_1RecordOperations.rawLine x)))).finish =
              N8_2CodeCont.foldChart
                (compCode (F, N42_1RecordOperations.translateCode x)) (pt 0)
            rw [hj.2.2, hl.2.1, foldChart_apply _ _ pt_zero_mem, hcomp,
              foldChart_apply F _ (N2_9.realPt_mem_closure_half x)]
            exact congrArg F (Subtype.ext (N6_3LandCore.translate_pt_zero x).symm)
        have h1 := ih (w.atNewRoot k x) hc.1 _ _ _ _ (hI F1 q1 hF1 h1s h1t hf1)
          (hI F2 q2 hF2 h2s h2t hf2) (fun z => by
            rw [N42_1RecordOperations.compCode_eq hmaps, N42_1RecordOperations.compCode_eq hmaps]
            exact hF _) (hjoin _ hl.1 hl.2.2)
        filter_upwards [ae_connector hk x h1] with h hh
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
          N7_3OnePass.stepCode_connect hw.1 hr hE hx, N7_3OnePass.stepCode_connect hw.1 hr hE hx]
        exact hh

end IGBlueprint.Lib.N8_2Arc
