import IGBlueprint.Lib.N8_2ArcFuture
import IGBlueprint.Lib.N8_2ArcCompose
import IGBlueprint.Lib.N8_2ArcCutAlong
import IGBlueprint.Lib.N8_2ArcCutSmall
import IGBlueprint.Lib.N8_2ArcTwist
import IGBlueprint.Lib.N8_2ArcStable
import IGBlueprint.Lib.N8_2ArcCoded
import IGBlueprint.Lib.N8_2CodeCont
import IGBlueprint.Lib.N8_2From73
import IGBlueprint.Lib.N8_2CutMeas
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N6_3OpeningSegment

/-! Card 22 of node 8.2: the pass of a word with near seeds is near the pass restarted at the cut. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Geometry (CodedCursor stepCode idCode remCode CursorGeom)
open IGBlueprint.Lib.N8_2PassPrem (codedArc PassCont)
open IGBlueprint.Lib.N42_1ChartRead (K)
open IGBlueprint.Lib.N42_1RecordOperations (mapCurve compCode)

section CutCards
variable {k : ℝ} {nL nR : ℕ} (hnL : 0 < nL) (hnR : 0 < nR) {ρL xL : Fin nL → ℝ} {ρR xR : Fin nR → ℝ}
  {r : ℝ}

/-- **20c**. The stage sampled after the cut is the future of the stage that was cut. -/
theorem future_stage (hk : ordinary k) {s : Side} (hw : (mkWord ρL ρR xL xR).ready)
    (hok : N7_3Base.PassWordOK k s (mkWord ρL ρR xL xR)) (hr : xR ⟨0, hnR⟩ - xL ⟨0, hnL⟩ < r)
    (hr4 : r ≤ 4) :
    ∀ᵐ h ∂(mkWord ρL ρR xL xR).field k,
      let a := sampleStage (k, mkWord ρL ρR xL xR, h)
      let t := cutTime hnL hnR r a
      let a' := sampleStage (k, stateWord ρL ρR (cutState hnL hnR r a), N62_4.activeCode k a h t)
      let G := N42_1StageChartCode.chartCode a t
      a ∈ cutOK hnL hnR r → a.generated ∧ a'.generated ∧ a'.life = a.life - t ∧
        (∀ z : K, G z ∈ closure half) ∧ (a.segment t).start = pt 0 ∧
        (a.segment t).trace ⊆ closure half ∧ (a.segment t).finish = N8_2CodeCont.foldChart G (pt 0) ∧
        a.path = (a.segment t).join (mapCurve G a'.path) := by
  filter_upwards [ae_cut_shift hk hnL hnR hw hr hr4] with h hh
  intro a t a' G hin
  exact split_at_shift hh.1 (hh.2 hin)

/-- **20d**. The word, chart and field of the future compose with those at the cut. -/
theorem end_compose (hk : ordinary k) {s : Side} (hw : (mkWord ρL ρR xL xR).ready)
    (hok : N7_3Base.PassWordOK k s (mkWord ρL ρR xL xR)) (hr : xR ⟨0, hnR⟩ - xL ⟨0, hnL⟩ < r)
    (hr4 : r ≤ 4) :
    ∀ᵐ h ∂(mkWord ρL ρR xL xR).field k,
      let w := mkWord ρL ρR xL xR
      let a := sampleStage (k, w, h)
      let t := cutTime hnL hnR r a
      let u := stateWord ρL ρR (cutState hnL hnR r a)
      let h' := N62_4.activeCode k a h t
      let a' := sampleStage (k, u, h')
      a ∈ cutOK hnL hnR r → a.life ≠ ⊤ →
        N42_1WordReads.rewordC a' u a'.life.toNNReal = N42_1WordReads.rewordC a w a.life.toNNReal ∧
        N42_1StageChartCode.chartCode a a.life.toNNReal =
          compCode (N42_1StageChartCode.chartCode a t,
            N42_1StageChartCode.chartCode a' a'.life.toNNReal) ∧
        N62_4.activeCode k a' h' a'.life.toNNReal = N62_4.activeCode k a h a.life.toNNReal := by
  filter_upwards [ae_cut_shift hk hnL hnR hw hr hr4] with h hh
  intro w a t u h' a' hin hl
  exact compose_of_shift hh.1 (hh.2 hin) hl k h ρL ρR xL _ xR _

private theorem compCode_idCode {E : C(K, Sph)} (hE : ∀ z : K, E z ∈ closure half) :
    compCode (idCode, E) = E := by
  refine ContinuousMap.ext fun z => ?_
  rw [N42_1RecordOperations.compCode_eq hE]; rfl

private theorem mapCurve_idCode {c : Curve} (hc : c.trace ⊆ closure half) : mapCurve idCode c = c := by
  rw [N42_1RecordOperations.mapCurve_eq (f := id) continuousOn_id (fun _ => rfl) hc]
  exact N7_3Base.curve_map_id c

private theorem step_start (k : ℝ) (s : Side) (w : Word) (h : HField) (hr : w.ready) :
    stepCode k s (startCur w, h) =
      let a := sampleStage (k, w, h)
      let q := (Curve.const (pt 0)).join (mapCurve idCode (Curve.ofRaw (PathMeasurable.raw a)))
      if a.life = ⊤ then ((idCode, w, true, q), h)
      else ((compCode (idCode, N42_1StageChartCode.chartCode a a.life.toNNReal),
        N42_1WordReads.rewordC a w a.life.toNNReal, false, q), N62_4.activeCode k a h a.life.toNNReal) := by
  unfold stepCode startCur
  simp only [Bool.false_eq_true, if_false, if_pos hr]

/-- The pass after the cut is the pass started at the cut state, seen through the chart. -/
theorem codedArc_cut (hk : ordinary k) {s : Side} (hw : (mkWord ρL ρR xL xR).ready)
    (hOK : ∀ yL yR, (mkWord ρL ρR yL yR).ordered → N7_3Base.PassWordOK k s (mkWord ρL ρR yL yR))
    (hr : xR ⟨0, hnR⟩ - xL ⟨0, hnL⟩ < r) (hr4 : r ≤ 4) (N : ℕ) :
    ∀ᵐ h ∂(mkWord ρL ρR xL xR).field k,
      let a := sampleStage (k, mkWord ρL ρR xL xR, h)
      let t := cutTime hnL hnR r a
      a ∈ cutOK hnL hnR r → codedArc k s (mkWord ρL ρR xL xR) (N + 1) h =
        (a.segment t).join (mapCurve (N42_1StageChartCode.chartCode a t)
          (codedArc k s (stateWord ρL ρR (cutState hnL hnR r a)) (N + 1) (N62_4.activeCode k a h t))) := by
  have hok := hOK xL xR hw.1
  filter_upwards [cut_along hnL hnR hk hw hOK hr hr4 (N + 1), future_stage hnL hnR hk hw hok hr hr4,
    end_compose hnL hnR hk hw hok hr hr4] with h h1 h2 h3
  intro a t ha
  obtain ⟨hur, hal⟩ := h1 ha
  obtain ⟨hag, hag', hlife, hG, hs0, hst, hsf, hpath⟩ := h2 ha
  set u := stateWord ρL ρR (cutState hnL hnR r a) with hu
  set h' := N62_4.activeCode k a h t with hh'
  set a' := sampleStage (k, u, h') with ha'
  set G := N42_1StageChartCode.chartCode a t with hGd
  set w := mkWord ρL ρR xL xR with hwd
  obtain ⟨hP, hP0, hPt⟩ := path_piece hag
  obtain ⟨hP', hP0', hPt'⟩ := path_piece hag'
  have hq : (Curve.const (pt 0)).join (mapCurve idCode (Curve.ofRaw (PathMeasurable.raw a))) =
      a.path := by
    rw [hP, mapCurve_idCode hPt, N7_3Geometry.const_join_eq hP0]
  have hq' : (Curve.const (pt 0)).join (mapCurve idCode (Curve.ofRaw (PathMeasurable.raw a'))) =
      a'.path := by
    rw [hP', mapCurve_idCode hPt', N7_3Geometry.const_join_eq hP0']
  have e1 := step_start k s w h hw
  have e2 := step_start k s u h' hur
  simp only [← ha', hq'] at e2
  change stepCode k s (startCur w, h) = (if a.life = ⊤ then ((idCode, w, true,
    (Curve.const (pt 0)).join (mapCurve idCode (Curve.ofRaw (PathMeasurable.raw a)))), h)
    else ((compCode (idCode, N42_1StageChartCode.chartCode a a.life.toNNReal),
      N42_1WordReads.rewordC a w a.life.toNNReal, false,
      (Curve.const (pt 0)).join (mapCurve idCode (Curve.ofRaw (PathMeasurable.raw a)))),
      N62_4.activeCode k a h a.life.toNNReal)) at e1
  simp only [hq] at e1
  show ((stepCode k s)^[N + 1] (startCur w, h)).1.2.2.2 =
    (a.segment t).join (mapCurve G ((stepCode k s)^[N + 1] (startCur u, h')).1.2.2.2)
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e1, e2]
  by_cases htop : a.life = ⊤
  · have htop' : a'.life = ⊤ := by rw [hlife, htop, ENNReal.top_sub_coe]
    rw [if_pos htop, if_pos htop', iterate_done _ _ _ _ rfl, iterate_done _ _ _ _ rfl]
    exact hpath
  · have htop' : a'.life ≠ ⊤ := by rw [hlife]; exact ENNReal.sub_ne_top htop
    rw [if_neg htop, if_neg htop']
    obtain ⟨hword, hchart, hfield⟩ := h3 ha htop
    have hE' : ∀ z : K, N42_1StageChartCode.chartCode a' a'.life.toNNReal z ∈ closure half := by
      have := ((hal 0 (Nat.zero_le _)).2 rfl hur).2
      exact this htop'
    have hE : ∀ z : K, N42_1StageChartCode.chartCode a a.life.toNNReal z ∈ closure half := by
      intro z
      rw [hchart, N42_1RecordOperations.compCode_eq hE']
      exact hG _
    have hc1 : ((compCode (idCode, N42_1StageChartCode.chartCode a a.life.toNNReal),
          N42_1WordReads.rewordC a w a.life.toNNReal, false, a.path),
          N62_4.activeCode k a h a.life.toNNReal) =
        ((twist G (a.segment t) (compCode (idCode, N42_1StageChartCode.chartCode a' a'.life.toNNReal),
          N42_1WordReads.rewordC a' u a'.life.toNNReal, false, a'.path)),
          N62_4.activeCode k a' h' a'.life.toNNReal) := by
      simp only [twist, compCode_idCode hE, compCode_idCode hE']
      exact Prod.ext (Prod.ext hchart (Prod.ext hword.symm (Prod.ext rfl hpath))) hfield.symm
    set c' : CodedCursor := (compCode (idCode, N42_1StageChartCode.chartCode a' a'.life.toNNReal),
      N42_1WordReads.rewordC a' u a'.life.toNNReal, false, a'.path) with hc'
    set f' := N62_4.activeCode k a' h' a'.life.toNNReal with hf'
    have e2' : stepCode k s (startCur u, h') = (c', f') := by rw [e2, if_neg htop']
    have hit (n : ℕ) : (stepCode k s)^[n] (c', f') = (stepCode k s)^[n + 1] (startCur u, h') := by
      rw [Function.iterate_succ_apply, e2']
    rw [hc1, twist_iterate k s G _ hsf c' f' N
      (fun n hn => by rw [hit]; exact (hal _ (by omega)).1)
      (fun n hn => by rw [hit]; exact (hal _ (by omega)).2)]
    rfl

/-- **22**. Near seeds: the law of the coded arc and its mixture over the cut states are near. -/
theorem cut_near (hk : ordinary k) {s : Side} {θ : ℝ} (hθ : 0 < θ) (N : ℕ) : ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (r : ℝ), 0 < r → r < r₀ → r ≤ 4 →
      (mkWord ρL ρR xL xR).ready →
      (∀ yL yR, (mkWord ρL ρR yL yR).ordered → N7_3Base.PassWordOK k s (mkWord ρL ρR yL yR)) →
      xR ⟨0, hnR⟩ - xL ⟨0, hnL⟩ < r →
      ∀ B : Set Curve, MeasurableSet B →
        ((mkWord ρL ρR xL xR).field k).map (codedArc k s (mkWord ρL ρR xL xR) (N + 1)) B ≤
          ∫⁻ x, passKernel k s ρL ρR (N + 1) x (Metric.thickening θ B)
              ∂(cutLaw hnL hnR r k (mkWord ρL ρR xL xR))
            + stageLaw k (mkWord ρL ρR xL xR) (cutOK hnL hnR r)ᶜ ∧
        ∫⁻ x, passKernel k s ρL ρR (N + 1) x B ∂(cutLaw hnL hnR r k (mkWord ρL ρR xL xR)) ≤
          ((mkWord ρL ρR xL xR).field k).map (codedArc k s (mkWord ρL ρR xL xR) (N + 1))
              (Metric.thickening θ B)
            + stageLaw k (mkWord ρL ρR xL xR) (cutOK hnL hnR r)ᶜ := by
  obtain ⟨r₀, hr₀, hsmall⟩ := cut_small hk (show 0 < θ / 3 by positivity)
  refine ⟨r₀, hr₀, fun xL xR r hr0 hrr hr4 hw hOK hr B hB => ?_⟩
  have hk0 : 0 < k := hk.1
  have hwo : (mkWord ρL ρR xL xR).ordered := hw.1
  have hsm := hsmall hnL hnR ρL xL ρR xR r hr0 hrr hw hr
  have hcut := cut_along hnL hnR hk hw hOK hr hr4 (N + 1)
  have hfut := future_stage hnL hnR hk hw (hOK xL xR hwo) hr hr4
  have harc := codedArc_cut hnL hnR hk hw hOK hr hr4 N
  set w := mkWord ρL ρR xL xR with hwd
  set μ := w.field k with hμ
  haveI : IsProbabilityMeasure μ := N7_3Base.isProbabilityMeasure_word_field hk0 _
  set S : HField → Stage := fun h => sampleStage (k, w, h) with hS
  set Y : HField → St nL nR := fun h => cutState hnL hnR r (S h) with hY
  set Z : HField → HField := fun h => N62_4.activeCode k (S h) h (cutTime hnL hnR r (S h)) with hZ
  set X : HField → Curve := codedArc k s w (N + 1) with hX
  set X' : HField → Curve := fun h => codedArc k s (stateWord ρL ρR (Y h)) (N + 1) (Z h) with hX'
  have hXm : Measurable X := N8_2PassPrem.measurable_codedArc k s w (N + 1)
  have hSm : Measurable S := N7_3Base.sampler_sampleStage.1.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  -- the stage law is the law of the sampled stage
  have hlaw : stageLaw k w = μ.map S := by
    have hp : (μ.map fun h : HField => (S h, h)) = coupled k w :=
      N7_3ActiveStep.map_sampleStage_field_eq_coupled hk hw
    have hpm : Measurable fun h : HField => (S h, h) := hSm.prodMk measurable_id
    rw [← N15_6.coupled_fst hk0 hwo, ← hp, Measure.map_map measurable_fst hpm]
    rfl
  set T : Set Stage := N4_6Gen.Gen ∩ cutOK hnL hnR r with hT
  have hTm : MeasurableSet T := measurableSet_gen_cutOK hnL hnR r
  set E : Set HField := S ⁻¹' T with hE
  have hEm : MeasurableSet E := hSm hTm
  have hgen : ∀ᵐ a ∂stageLaw k w, a ∈ N4_6Gen.Gen := ae_gen_stageLaw hk0 hwo
  have hgenμ : ∀ᵐ h ∂μ, S h ∈ N4_6Gen.Gen := by
    rw [hlaw] at hgen
    exact ae_of_ae_map hSm.aemeasurable hgen
  -- the cut state is measurable up to a null set
  have hcsae : AEMeasurable (cutState hnL hnR r) (stageLaw k w) := by
    classical
    have hcs := Measurable.dite (s := N4_6Gen.Gen)
      (f := fun a : N4_6Gen.Gen => cutState hnL hnR r a.1) (g := fun _ => 0)
      (measurable_cutState_gen hnL hnR r) measurable_const N4_6Gen.measurableSet_gen
    refine ⟨_, hcs, hgen.mono fun a ha => ?_⟩
    change _ = dite _ _ _
    rw [dif_pos ha]
  -- the kernel
  set Kx : St nL nR → Measure Curve := passKernel k s ρL ρR (N + 1) with hKx
  have hKap : ∀ (x : St nL nR) (A : Set Curve), MeasurableSet A →
      Kx x A = (stateWord ρL ρR x).field k
        {h' | codedArc k s (stateWord ρL ρR x) (N + 1) h' ∈ A} := fun x A hA =>
    Measure.map_apply (N8_2PassPrem.measurable_codedArc k s _ (N + 1)) hA
  have hK1 : ∀ (x : St nL nR) (A : Set Curve), Kx x A ≤ 1 := fun x A => by
    haveI : IsProbabilityMeasure ((stateWord ρL ρR x).field k) :=
      N7_3Base.isProbabilityMeasure_word_field hk0 _
    haveI : IsProbabilityMeasure (Kx x) := (Measure.isProbabilityMeasure_map_iff
      (N8_2PassPrem.measurable_codedArc k s _ (N + 1)).aemeasurable).2 inferInstance
    exact prob_le_one
  have hjm : Measurable fun p : St nL nR × HField =>
      codedArc k s (stateWord ρL ρR p.1) (N + 1) p.2 :=
    (N8_2From73.measurable_codedArc_joint k s (N + 1)).comp
      (((measurable_stateWord ρL ρR).comp measurable_fst).prodMk measurable_snd)
  let κ : Kernel (St nL nR) HField :=
    ⟨fun x => (stateWord ρL ρR x).field k,
      (N7_3Base.measurable_word_field k hk0).comp (measurable_stateWord ρL ρR)⟩
  haveI : IsMarkovKernel κ := ⟨fun x => N7_3Base.isProbabilityMeasure_word_field hk0 _⟩
  have hKm : ∀ A : Set Curve, MeasurableSet A → Measurable fun x => Kx x A := fun A hA => by
    have h := Kernel.measurable_kernel_prodMk_left (κ := κ) (hjm hA)
    have e : (fun x => Kx x A) = fun x => κ x (Prod.mk x ⁻¹'
        ((fun p : St nL nR × HField => codedArc k s (stateWord ρL ρR p.1) (N + 1) p.2) ⁻¹' A)) :=
      funext fun x => hKap x A hA
    rw [e]
    exact h
  -- integrals against the cut law are integrals over the field
  have hYae : AEMeasurable Y μ := by
    rw [hlaw] at hcsae
    exact hcsae.comp_measurable hSm
  have hcl : ∀ A : Set Curve, MeasurableSet A →
      ∫⁻ x, Kx x A ∂(cutLaw hnL hnR r k w) = ∫⁻ h, Kx (Y h) A ∂μ := fun A hA => by
    show ∫⁻ x, Kx x A ∂((stageLaw k w).map (cutState hnL hnR r)) = _
    rw [lintegral_map' (hKm A hA).aemeasurable hcsae, hlaw]
    rw [hlaw] at hcsae
    exact lintegral_map' ((hKm A hA).comp_aemeasurable hcsae) hSm.aemeasurable
  -- the field restarted at the cut
  have hres : ∀ G : Set (St nL nR × HField), MeasurableSet G →
      μ (E ∩ {h | (Y h, Z h) ∈ G}) =
        ∫⁻ h in E, (stateWord ρL ρR (Y h)).field k {h' | (Y h, h') ∈ G} ∂μ := by
    intro G hG
    have h1 := cut_field hk hnL hnR hw hr hr4 G hG
    rw [← hwd] at h1
    have h2 : μ (E ∩ {h | (Y h, Z h) ∈ G}) =
        μ {h | S h ∈ cutOK hnL hnR r ∧ (Y h, Z h) ∈ G} := by
      refine measure_congr (hgenμ.mono fun h hh => ?_)
      exact propext ⟨fun x => ⟨x.1.2, x.2⟩, fun x => ⟨⟨hh, x.1⟩, x.2⟩⟩
    have h3 : ∀ᵐ a ∂stageLaw k w, (a ∈ cutOK hnL hnR r) = (a ∈ T) :=
      hgen.mono fun a ha => propext ⟨fun x => ⟨ha, x⟩, fun x => x.2⟩
    have hf : Measurable fun x : St nL nR =>
        (stateWord ρL ρR x).field k {h' | (x, h') ∈ G} :=
      Kernel.measurable_kernel_prodMk_left (κ := κ) hG
    refine h2.trans (h1.trans ?_)
    rw [setLIntegral_congr (show cutOK hnL hnR r =ᵐ[stageLaw k w] T from h3), hlaw,
      Measure.restrict_map hSm hTm]
    refine lintegral_map' (hf.comp_aemeasurable ?_) hSm.aemeasurable
    refine hcsae.mono_measure ?_
    rw [hlaw, ← Measure.restrict_map hSm hTm]
    exact Measure.restrict_le_self
  have hmass : ∀ A : Set Curve, MeasurableSet A →
      μ (E ∩ {h | X' h ∈ A}) = ∫⁻ h in E, Kx (Y h) A ∂μ := fun A hA => by
    refine (hres _ (hjm hA)).trans (lintegral_congr fun h => ?_)
    exact (hKap (Y h) A hA).symm
  -- the restarted pass is a curve from zero in the closed half
  haveI : BorelSpace Sph := ⟨rfl⟩
  set C : Set Curve := {c | c.trace ⊆ closure half ∧ c.start = pt 0} with hC
  have hCm : MeasurableSet C :=
    (N17_2Chart.isClosed_traceIn (K := closure half) isClosed_closure).measurableSet.inter
      (N1_1.measurable_start (measurableSet_singleton (pt 0)))
  have hgood : ∀ᵐ h ∂μ, h ∈ E → (stateWord ρL ρR (Y h)).ready → X' h ∈ C := by
    set G : Set (St nL nR × HField) := {p | (stateWord ρL ρR p.1).ready ∧
      codedArc k s (stateWord ρL ρR p.1) (N + 1) p.2 ∉ C} with hG
    have hGm : MeasurableSet G :=
      (((measurable_stateWord ρL ρR).comp measurable_fst) N7_3Base.measurableSet_word_ready).inter
        (hjm hCm).compl
    have h0 : μ (E ∩ {h | (Y h, Z h) ∈ G}) = 0 := by
      rw [hres G hGm]
      refine (lintegral_congr fun h => ?_).trans lintegral_zero
      by_cases hx : (stateWord ρL ρR (Y h)).ready
      swap
      · have e : {h' : HField | (Y h, h') ∈ G} = ∅ :=
          eq_empty_of_forall_notMem fun h' hh => hx hh.1
        rw [e, measure_empty]
      have h1 := ae_codedArc_trace hk (hOK (Y h).2.1 (Y h).2.2 hx.1) (N + 1)
      refine measure_mono_null ?_ (ae_iff.1 h1)
      exact fun h' hh => hh.2
    have h1 : ∀ᵐ h ∂μ, h ∉ E ∩ {h | (Y h, Z h) ∈ G} := measure_eq_zero_iff_ae_notMem.1 h0
    refine h1.mono fun h hh hhE hr' => ?_
    by_contra hc
    exact hh ⟨hhE, hr', hc⟩
  have hsmμ : ∀ᵐ h ∂μ, S h ∈ cutOK hnL hnR r →
      (∀ z ∈ ((S h).segment (cutTime hnL hnR r (S h))).trace, sdist z (pt 0) ≤ θ / 3) ∧
      ∀ z : K, sdist (N42_1StageChartCode.chartCode (S h) (cutTime hnL hnR r (S h)) z)
        (z : Sph) ≤ θ / 3 := by
    rw [hlaw] at hsm
    exact ae_of_ae_map hSm.aemeasurable hsm
  have hnear : ∀ᵐ h ∂μ, h ∈ E → dist (X h) (X' h) < θ := by
    filter_upwards [hcut, hfut, harc, hsmμ, hgood] with h h1 h2 h3 h4 h5 hhE
    have hin : S h ∈ cutOK hnL hnR r := hhE.2
    obtain ⟨hur, -⟩ := h1 hin
    obtain ⟨-, -, -, -, -, -, hsf, -⟩ := h2 hin
    have hX'C : X' h ∈ C := h5 hhE hur
    obtain ⟨hseg, hchart⟩ := h4 hin
    have hXe : X h = ((S h).segment (cutTime hnL hnR r (S h))).join
        (mapCurve (N42_1StageChartCode.chartCode (S h) (cutTime hnL hnR r (S h))) (X' h)) := h3 hin
    have hj : ((S h).segment (cutTime hnL hnR r (S h))).finish =
        (mapCurve (N42_1StageChartCode.chartCode (S h) (cutTime hnL hnR r (S h))) (X' h)).start := by
      rw [N8_2CodeCont.mapCurve_eq_foldChart _ hX'C.1,
        N6_3OpeningSegment.map_start (N8_2CodeCont.continuous_foldChart _), hX'C.2]
      exact hsf
    have hfd := fd_join_map_le hseg hX'C.2 hX'C.1 hchart hj
    rw [CurveBorel.dist_eq_fd, hXe]
    exact lt_of_le_of_lt hfd (by linarith)
  have hcompl : stageLaw k w (cutOK hnL hnR r)ᶜ = μ Eᶜ := by
    have h1 : stageLaw k w (cutOK hnL hnR r)ᶜ = stageLaw k w Tᶜ := by
      refine measure_congr (hgen.mono fun a ha => propext ?_)
      exact ⟨fun x y => x y.2, fun x y => x ⟨ha, y⟩⟩
    rw [h1, hlaw, Measure.map_apply hSm hTm.compl]
    rfl
  have hup : ∀ A : Set Curve, MeasurableSet A →
      ∫⁻ h, Kx (Y h) A ∂μ ≤ μ (E ∩ {h | X' h ∈ A}) + μ Eᶜ := fun A hA => by
    rw [← lintegral_add_compl _ hEm, hmass A hA]
    refine add_le_add le_rfl ?_
    refine (lintegral_mono fun h => hK1 (Y h) A).trans ?_
    rw [setLIntegral_one]
  have hBt : MeasurableSet (Metric.thickening θ B) := isOpen_thickening.measurableSet
  rw [hcompl, hcl _ hBt, hcl B hB, Measure.map_apply hXm hB, Measure.map_apply hXm hBt]
  constructor
  · have h1 : μ (X ⁻¹' B) ≤ μ (E ∩ {h | X' h ∈ Metric.thickening θ B}) + μ Eᶜ := by
      refine (measure_le_inter_add_sdiff μ (X ⁻¹' B) E).trans
        (add_le_add (measure_mono_ae ?_) (measure_mono (sdiff_subset_compl _ _)))
      filter_upwards [hnear] with h hh
      intro hm
      refine ⟨hm.2, Metric.mem_thickening_iff.2 ⟨X h, hm.1, ?_⟩⟩
      rw [dist_comm]
      exact hh hm.2
    refine h1.trans (add_le_add ?_ le_rfl)
    rw [hmass _ hBt]
    exact setLIntegral_le_lintegral _ _
  · refine (hup B hB).trans (add_le_add (measure_mono_ae ?_) le_rfl)
    filter_upwards [hnear] with h hh
    intro hm
    exact Metric.mem_thickening_iff.2 ⟨X' h, hm.2, hh hm.1⟩

end CutCards
end IGBlueprint.Lib.N8_2Arc
