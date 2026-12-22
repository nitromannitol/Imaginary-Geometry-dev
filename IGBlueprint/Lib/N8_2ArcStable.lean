import IGBlueprint.Lib.N8_2ArcDefs
import IGBlueprint.Lib.N8_2CodeCont
import IGBlueprint.Lib.N7_3ActiveStep
import IGBlueprint.Lib.N7_3GeomBase
import IGBlueprint.Lib.N7_3Geometry
import IGBlueprint.Lib.N62_4ProbeEvent
import IGBlueprint.Lib.N62_4RestartRead
import IGBlueprint.Lib.N42_1Connector
import IGBlueprint.Lib.N42_1UpdateExact
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N6_3LandCore
import IGBlueprint.Lib.N6_3LandMerge
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N2_3Phys
import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.N6_3OpeningSegment
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N6_3PieceCoupling

/-!
Card 15 of node 8.2: the coded arc of one pass is almost surely stable once the number of steps
exceeds the number of sites, and lies in the closed upper half plane.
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

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

attribute [local irreducible] sampleStage N62_4.activeCode

private theorem step_done (k : ℝ) (s : Side) (st : CodedCursor × HField) (h : st.1.2.2.1 = true) :
    stepCode k s st = st := by
  unfold stepCode
  simp only [h, ↓reduceIte]

theorem iterate_done (k : ℝ) (s : Side) (n : ℕ) (st : CodedCursor × HField)
    (h : st.1.2.2.1 = true) : (stepCode k s)^[n] st = st := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, step_done k s st h, ih]

/-- The coded state apart from the chart code and the traced curve. -/
private def Same (st st' : CodedCursor × HField) : Prop :=
  st.1.2.1 = st'.1.2.1 ∧ st.1.2.2.1 = st'.1.2.2.1 ∧ st.2 = st'.2

private theorem step_same (k : ℝ) (s : Side) {st st' : CodedCursor × HField} (h : Same st st') :
    Same (stepCode k s st) (stepCode k s st') := by
  obtain ⟨⟨F, w, d, q⟩, y⟩ := st
  obtain ⟨⟨F', w', d', q'⟩, y'⟩ := st'
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only at h1 h2 h3
  subst h1 h2 h3
  unfold stepCode Same
  dsimp only
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

private theorem iterate_same (k : ℝ) (s : Side) (n : ℕ) :
    ∀ {st st' : CodedCursor × HField}, Same st st' →
      Same ((stepCode k s)^[n] st) ((stepCode k s)^[n] st') := by
  induction n with
  | zero => exact fun h => h
  | succ n ih =>
    intro st st' h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (step_same k s h)

/-- **One active step carries a property that holds almost surely under the field of every new
word.** The new chart code and curve may depend on the stage. -/
theorem ae_active_gen {β : Type} [MeasurableSpace β] {k : ℝ} (hk : ordinary k) {s : Side} {w : Word} (hw : PassWordOK k s w)
    (hr : w.ready) {Φ : Stage → β} (hΦ : Measurable Φ)
    {S : Set (β × Word × HField)} (hS : MeasurableSet S)
    (hstep : ∀ h : HField,
      (sampleStage (k, w, h)).life < ⊤ →
      (sampleStage (k, w, h)).generated → Continuous (sampleStage (k, w, h)).W →
      (sampleStage (k, w, h)).W 0 = 0 →
      PassWordOK k s ((sampleStage (k, w, h)).reword w (sampleStage (k, w, h)).life.toNNReal) →
      sepSiteCount s ((sampleStage (k, w, h)).reword w (sampleStage (k, w, h)).life.toNNReal) <
        sepSiteCount s w →
      ¬ ((sampleStage (k, w, h)).reword w (sampleStage (k, w, h)).life.toNNReal).ready →
      (ContinuousOn ((sampleStage (k, w, h)).zipChart (sampleStage (k, w, h)).life.toNNReal)
          (closure half) ∧
        MapsTo ((sampleStage (k, w, h)).zipChart (sampleStage (k, w, h)).life.toNNReal)
          (closure half) (closure half) ∧
        (∀ z ∈ QuantumZipper.H, (sampleStage (k, w, h)).zipChart (sampleStage (k, w, h)).life.toNNReal (pt z) =
          pt ((sampleStage (k, w, h)).unzip (sampleStage (k, w, h)).life.toNNReal z)) ∧
        (sampleStage (k, w, h)).zipChart (sampleStage (k, w, h)).life.toNNReal (pt 0) =
          pt ((sampleStage (k, w, h)).η (sampleStage (k, w, h)).life.toNNReal)) →
      ∀ᵐ y ∂((sampleStage (k, w, h)).reword w (sampleStage (k, w, h)).life.toNNReal).field k,
        (Φ (sampleStage (k, w, h)),
          (sampleStage (k, w, h)).reword w (sampleStage (k, w, h)).life.toNNReal, y) ∈ S) :
    ∀ᵐ h ∂w.field k,
      (sampleStage (k, w, h)).generated ∧ Continuous (sampleStage (k, w, h)).W ∧
      (sampleStage (k, w, h)).W 0 = 0 ∧
      ((sampleStage (k, w, h)).life < ⊤ →
        (Φ (sampleStage (k, w, h)),
          N42_1WordReads.rewordC (sampleStage (k, w, h)) w (sampleStage (k, w, h)).life.toNNReal,
          N62_4.activeCode k (sampleStage (k, w, h)) h (sampleStage (k, w, h)).life.toNNReal) ∈ S) := by
  haveI : IsProbabilityMeasure (w.field k) := N7_3Base.isProbabilityMeasure_word_field hk.1 w
  obtain ⟨Good, -, hGsub, hGae⟩ := N7_3ActiveStep.exists_measurable_regular_set hk s
  have hgood := hGae hw
  set a : HField → Stage := fun h => sampleStage (k, w, h) with ha
  have ham : Measurable a :=
    N7_3Base.sampler_sampleStage.1.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  set G : Stage → Word := fun x => N42_1WordReads.rewordC x w x.life.toNNReal with hG
  have hGm : Measurable G := by
    have h1 : Measurable fun x : Stage => ((x, x.life.toNNReal), w) :=
      (measurable_id.prodMk (ENNReal.measurable_toNNReal.comp PathMeasurable.measurable_life)).prodMk
        measurable_const
    exact N42_1WordReads.measurable_rewordC.comp h1
  set act : HField → HField := fun h => N62_4.activeCode k (a h) h (a h).life.toNNReal with hact
  have hactm : Measurable act := by
    have h1 : Measurable fun h : HField => ((a h, (a h).life.toNNReal), h) :=
      (ham.prodMk (ENNReal.measurable_toNNReal.comp (PathMeasurable.measurable_life.comp ham))).prodMk
        measurable_id
    exact (N62_4.measurable_activeCode k).comp h1
  set E : Set HField := {h | (a h).life < ⊤} with hE
  have hEm : MeasurableSet E :=
    measurableSet_lt (PathMeasurable.measurable_life.comp ham) measurable_const
  set P := (w.field k).restrict E with hP
  let κ : Kernel Stage HField :=
    ⟨fun x => (G x).field k, (N7_3Base.measurable_word_field k hk.1).comp hGm⟩
  haveI : IsMarkovKernel κ := ⟨fun x => N7_3Base.isProbabilityMeasure_word_field hk.1 _⟩
  have hpm : Measurable fun h => (a h, act h) := ham.prodMk hactm
  -- the regular facts at a good sample
  have hreg : ∀ h, (w, h) ∈ Good → _ := fun h hh => hGsub hh hr
  have hcode : ∀ᵐ h ∂w.field k, act h = (a h).active k h (a h).life.toNNReal ∧
      ((a h).life < ⊤ → G (a h) = (a h).reword w (a h).life.toNNReal) := by
    filter_upwards [hgood] with h hh
    have h1 := hreg h hh
    refine ⟨N62_4.activeCode_eq h1.2.1 h1.2.2.1, fun _ => ?_⟩
    exact N42_1WordReads.rewordC_eq h1.2.2.2.2.2.2.2.2 _
  have hlaw : P.map (fun h => (a h, act h)) = (P.map a) ⊗ₘ κ := by
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      replace hA : MeasurableSet A := hA
      replace hB : MeasurableSet B := hB
      rw [Measure.map_apply hpm (hA.prod hB), Measure.compProd_apply_prod hA hB,
        setLIntegral_map hA (κ.measurable_coe hB) ham, hP,
        Measure.restrict_apply ((hpm (hA.prod hB))), Measure.restrict_restrict (ham hA)]
      have hdis := (N7_3ActiveStep.active_step_disintegration (s := s) hk hw hr).1 A B hA hB
      have e1 : (w.field k) ((fun h => (a h, act h)) ⁻¹' A ×ˢ B ∩ E) =
          (w.field k) {h | a h ∈ A ∧ (a h).life < ⊤ ∧
            (a h).active k h (a h).life.toNNReal ∈ B} := by
        refine measure_congr ?_
        filter_upwards [hcode] with h hh
        refine propext ?_
        show (a h, act h) ∈ A ×ˢ B ∧ (a h).life < ⊤ ↔
          a h ∈ A ∧ (a h).life < ⊤ ∧ (a h).active k h (a h).life.toNNReal ∈ B
        rw [mem_prod, hh.1]
        tauto
      rw [e1]
      refine hdis.trans ?_
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hcode,
        ae_restrict_mem (μ := w.field k) ((ham hA).inter hEm)] with h hh hm
      show ((a h).reword w (a h).life.toNNReal).field k B = (G (a h)).field k B
      rw [hh.2 hm.2]
    · rw [Measure.map_apply hpm MeasurableSet.univ, preimage_univ,
        Measure.compProd_apply MeasurableSet.univ]
      simp only [preimage_univ, measure_univ, lintegral_const, one_mul]
      rw [Measure.map_apply ham MeasurableSet.univ, preimage_univ]
  set T : Set (Stage × HField) :=
    {p | (Φ p.1, G p.1, p.2) ∈ S} with hT
  have hTm : MeasurableSet T := by
    have h1 : Measurable fun p : Stage × HField => (Φ p.1, G p.1, p.2) :=
      (hΦ.comp measurable_fst).prodMk ((hGm.comp measurable_fst).prodMk measurable_snd)
    exact h1 hS
  have hzero : ((P.map a) ⊗ₘ κ) Tᶜ = 0 := by
    rw [Measure.compProd_apply hTm.compl]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    have hsec : Measurable fun x => κ x (Prod.mk x ⁻¹' Tᶜ) :=
      Kernel.measurable_kernel_prodMk_left hTm.compl
    refine (ae_map_iff ham.aemeasurable (hsec (measurableSet_singleton 0))).2 ?_
    filter_upwards [ae_restrict_of_ae hgood, ae_restrict_of_ae hcode,
      ae_restrict_mem (μ := w.field k) hEm] with h hh hc hlt
    have h1 := hreg h hh
    have hlt' : (a h).life < ⊤ := hlt
    have ht : (((a h).life.toNNReal : ℝ≥0) : ℝ≥0∞) = (a h).life := ENNReal.coe_toNNReal hlt'.ne
    have h2 := h1.2.2.2.2.2.2.1 _ ht
    have h3 := h1.2.2.2.2.2.2.2.1 hlt'.ne
    have h4 := hstep h hlt' h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1 ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1⟩
    show (G (a h)).field k (Prod.mk (a h) ⁻¹' Tᶜ) = 0
    rw [hc.2 hlt']
    refine measure_mono_null (fun y hy => ?_) (ae_iff.1 h4)
    intro hyS
    apply hy
    show (Φ (a h), G (a h), y) ∈ S
    rw [hc.2 hlt']
    exact hyS
  have hmain : ∀ᵐ h ∂P, (a h, act h) ∈ T := by
    rw [← hlaw, Measure.map_apply hpm hTm.compl] at hzero
    exact ae_iff.2 hzero
  have hmain' := (ae_restrict_iff' hEm).1 hmain
  filter_upwards [hgood, hmain'] with h hh hm
  have h1 := hreg h hh
  exact ⟨h1.1, h1.2.1, h1.2.2.1, fun hlt => hm hlt⟩

theorem ae_active {k : ℝ} (hk : ordinary k) {s : Side} {w : Word} (hw : PassWordOK k s w)
    (hr : w.ready) {Φ : Stage → C(K,Sph) × Curve} (hΦ : Measurable Φ)
    {S : Set (CodedCursor × HField)} (hS : MeasurableSet S)
    (hstep : ∀ h : HField,
      (sampleStage (k, w, h)).life < ⊤ →
      (sampleStage (k, w, h)).generated → Continuous (sampleStage (k, w, h)).W →
      (sampleStage (k, w, h)).W 0 = 0 →
      PassWordOK k s ((sampleStage (k, w, h)).reword w (sampleStage (k, w, h)).life.toNNReal) →
      sepSiteCount s ((sampleStage (k, w, h)).reword w (sampleStage (k, w, h)).life.toNNReal) <
        sepSiteCount s w →
      ¬ ((sampleStage (k, w, h)).reword w (sampleStage (k, w, h)).life.toNNReal).ready →
      (ContinuousOn ((sampleStage (k, w, h)).zipChart (sampleStage (k, w, h)).life.toNNReal)
          (closure half) ∧
        MapsTo ((sampleStage (k, w, h)).zipChart (sampleStage (k, w, h)).life.toNNReal)
          (closure half) (closure half) ∧
        (∀ z ∈ QuantumZipper.H, (sampleStage (k, w, h)).zipChart (sampleStage (k, w, h)).life.toNNReal (pt z) =
          pt ((sampleStage (k, w, h)).unzip (sampleStage (k, w, h)).life.toNNReal z)) ∧
        (sampleStage (k, w, h)).zipChart (sampleStage (k, w, h)).life.toNNReal (pt 0) =
          pt ((sampleStage (k, w, h)).η (sampleStage (k, w, h)).life.toNNReal)) →
      ∀ᵐ y ∂((sampleStage (k, w, h)).reword w (sampleStage (k, w, h)).life.toNNReal).field k,
        (((Φ (sampleStage (k, w, h))).1,
          (sampleStage (k, w, h)).reword w (sampleStage (k, w, h)).life.toNNReal, false,
          (Φ (sampleStage (k, w, h))).2), y) ∈ S) :
    ∀ᵐ h ∂w.field k,
      (sampleStage (k, w, h)).generated ∧ Continuous (sampleStage (k, w, h)).W ∧
      (sampleStage (k, w, h)).W 0 = 0 ∧
      ((sampleStage (k, w, h)).life < ⊤ →
        (((Φ (sampleStage (k, w, h))).1,
          N42_1WordReads.rewordC (sampleStage (k, w, h)) w (sampleStage (k, w, h)).life.toNNReal,
          false, (Φ (sampleStage (k, w, h))).2),
          N62_4.activeCode k (sampleStage (k, w, h)) h (sampleStage (k, w, h)).life.toNNReal) ∈ S) := by
  set S' : Set ((C(K,Sph) × Curve) × Word × HField) :=
    {p | ((p.1.1, p.2.1, false, p.1.2), p.2.2) ∈ S} with hS'
  have hS'm : MeasurableSet S' := by
    have h1 : Measurable fun p : (C(K,Sph) × Curve) × Word × HField =>
        ((p.1.1, p.2.1, false, p.1.2), p.2.2) :=
      (((measurable_fst.comp measurable_fst).prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_const.prodMk (measurable_snd.comp measurable_fst)))).prodMk
          (measurable_snd.comp measurable_snd))
    exact h1 hS
  exact ae_active_gen hk hw hr hΦ hS'm hstep

/-- A connector step keeps a property that holds almost surely under the new word. -/
theorem ae_connector {k : ℝ} (hk : ordinary k) {w : Word} (x : ℝ) {p : HField → Prop}
    (hp : ∀ᵐ y ∂(w.atNewRoot k x).field k, p y) :
    ∀ᵐ h ∂w.field k, p (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => 0) h) := by
  have hm : Measurable fun h : HField => pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => 0) h :=
    N7_3Base.measurable_translate_field.comp (measurable_const.prodMk measurable_id)
  rw [← N42_1Connector.atNewRoot_field hk.1 w x] at hp
  exact ae_of_ae_map hm.aemeasurable hp

/-- A pass is done after more steps than the number of sites. -/
private theorem ae_done {k : ℝ} (hk : ordinary k) (s : Side) (n : ℕ) :
    ∀ w : Word, PassWordOK k s w → sepSiteCount s w < n → ∀ (F : C(K,Sph)) (q : Curve),
      ∀ᵐ h ∂w.field k, ((stepCode k s)^[n] ((F, w, false, q), h)).1.2.2.1 = true := by
  induction n with
  | zero => intro w _ h; omega
  | succ n ih =>
    intro w hw hn F q
    by_cases hr : w.ready
    · set S : Set (CodedCursor × HField) := {st | ((stepCode k s)^[n] st).1.2.2.1 = true} with hS
      have hSm : MeasurableSet S := by
        have h1 : Measurable fun st : CodedCursor × HField => ((stepCode k s)^[n] st).1.2.2.1 :=
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp
            ((N7_3Geometry.measurable_stepCode k s).iterate n)
        exact h1 (measurableSet_singleton true)
      have hA := ae_active hk hw hr (Φ := fun _ => (F, q)) measurable_const hSm
        (fun h _ _ _ _ hok hlt _ _ => ih _ hok (by omega) F q)
      filter_upwards [hA] with h hh
      rw [Function.iterate_succ_apply]
      by_cases ht : (sampleStage (k, w, h)).life = ⊤
      · rw [N7_3OnePass.stepCode_top hr ht, iterate_done _ _ _ _ rfl]
      · rw [N7_3OnePass.stepCode_next hr ht]
        refine ((iterate_same k s n (st' := ((F, N42_1WordReads.rewordC (sampleStage (k, w, h)) w
            (sampleStage (k, w, h)).life.toNNReal, false, q),
            N62_4.activeCode k (sampleStage (k, w, h)) h (sampleStage (k, w, h)).life.toNNReal))
          ?_).2.1).trans (hh.2.2.2 (lt_top_iff_ne_top.2 ht))
        exact ⟨rfl, rfl, rfl⟩
    · by_cases hE : w.sites s ∩ s.ray = ∅
      · refine Eventually.of_forall fun h => ?_
        rw [Function.iterate_succ_apply, N7_3OnePass.stepCode_empty hr hE,
          iterate_done _ _ _ _ rfl]
      · have hne : (w.sites s ∩ s.ray).Nonempty := nonempty_iff_ne_empty.2 hE
        have hc := N7_3Base.connect_ok hk hw hr hne
        have h1 := ih (w.atNewRoot k (connectX s w)) hc.1
          (by have h2 : sepSiteCount s (w.atNewRoot k (connectX s w)) < sepSiteCount s w := hc.2
              omega) F q
        filter_upwards [ae_connector hk (connectX s w) h1] with h hh
        rw [Function.iterate_succ_apply, N7_3OnePass.stepCode_connect hw.1 hr hE rfl]
        refine (iterate_same k s n ?_).2.1.trans hh
        exact ⟨rfl, rfl, rfl⟩

theorem codedArc_stable {k : ℝ} (hk : ordinary k) {s : Side} {w : Word}
    (hw : N7_3Base.PassWordOK k s w) :
    ∀ᵐ h ∂w.field k, ∀ N N', N7_3Base.sepSiteCount s w < N → N7_3Base.sepSiteCount s w < N' →
      codedArc k s w N h = codedArc k s w N' h := by
  have h1 := ae_done hk s (sepSiteCount s w + 1) w hw (Nat.lt_succ_self _) idCode
    (Curve.const (pt 0))
  filter_upwards [h1] with h hh
  have key : ∀ N, sepSiteCount s w < N →
      codedArc k s w N h = codedArc k s w (sepSiteCount s w + 1) h := by
    intro N hN
    obtain ⟨m, rfl⟩ : ∃ m, N = m + (sepSiteCount s w + 1) :=
      ⟨N - (sepSiteCount s w + 1), by omega⟩
    unfold codedArc
    rw [Function.iterate_add_apply, iterate_done k s m _ hh]
  intro N N' hN hN'
  rw [key N hN, key N' hN']

/-! ### The trace -/

/-- The invariant of the traced curve: it starts at the launch, stays in the closed upper half,
and while the pass runs it ends where the current chart places the launch. -/
def Inv (st : CodedCursor) : Prop :=
  st.2.2.2.start = pt 0 ∧ st.2.2.2.trace ⊆ closure half ∧
    (st.2.2.1 = false → (∀ z : K, st.1 z ∈ closure half) ∧
      st.2.2.2.finish = N8_2CodeCont.foldChart st.1 (pt 0))


theorem pt_zero_mem : pt 0 ∈ closure half := by
  have h := N2_9.realPt_mem_closure_half 0
  simpa [realPt] using h

theorem foldChart_apply (F : C(K,Sph)) (z : Sph) (hz : z ∈ closure half) :
    N8_2CodeCont.foldChart F z = F ⟨z, hz⟩ := by
  have h1 : N6_3Inv.foldS z = z := N8_2CodeCont.foldS_eqOn hz
  show N42_1ChartRead.eval F (N6_3Inv.foldS z) = F ⟨z, hz⟩
  rw [h1]
  simp [N42_1ChartRead.eval, hz]

theorem measurableSet_Inv : MeasurableSet {c : CodedCursor | Inv c} := by
  have hpast : Measurable fun c : CodedCursor => c.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hF : Measurable fun c : CodedCursor => c.1 := measurable_fst
  have hdone : Measurable fun c : CodedCursor => c.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have h1 : MeasurableSet {c : CodedCursor | c.2.2.2.start = pt 0} :=
    (N1_1.measurable_start.comp hpast) (measurableSet_singleton _)
  have h2 : MeasurableSet {c : CodedCursor | c.2.2.2.trace ⊆ closure half} := by
    have e : {c : CodedCursor | c.2.2.2.trace ⊆ closure half} =
        (fun c : CodedCursor => c.2.2.2) ⁻¹' {c : Curve | N2_3.InHalf c} := by
      ext c
      show c.2.2.2.trace ⊆ closure half ↔ ∀ u, c.2.2.2.rep u ∈ closure half
      rw [N17_2Ends.trace_eq_range]
      exact range_subset_iff
    rw [e]
    exact hpast N2_3.measurableSet_inHalf
  have h3 : MeasurableSet {c : CodedCursor | ∀ z : K, c.1 z ∈ closure half} := by
    have hc : IsClosed {F : C(K,Sph) | ∀ z : K, F z ∈ closure half} := by
      rw [setOf_forall]
      exact isClosed_iInter fun z => isClosed_closure.preimage (continuous_eval_const z)
    exact hF hc.measurableSet
  have h4 : MeasurableSet {c : CodedCursor |
      c.2.2.2.finish = c.1 ⟨pt 0, pt_zero_mem⟩} := by
    have hm : Measurable fun c : CodedCursor => (c.2.2.2.finish, c.1 ⟨pt 0, pt_zero_mem⟩) :=
      (N1_1.measurable_finish.comp hpast).prodMk
        ((continuous_eval_const (F := C(K,Sph)) (⟨pt 0, pt_zero_mem⟩ : K)).measurable.comp hF)
    exact hm isClosed_diagonal.measurableSet
  have e : {c : CodedCursor | Inv c} = {c | c.2.2.2.start = pt 0} ∩
      ({c | c.2.2.2.trace ⊆ closure half} ∩
        ({c | c.2.2.1 = false}ᶜ ∪ ({c | ∀ z : K, c.1 z ∈ closure half} ∩
          {c | c.2.2.2.finish = c.1 ⟨pt 0, pt_zero_mem⟩}))) := by
    ext c
    simp only [Inv, mem_setOf_eq, mem_inter_iff, mem_union, mem_compl_iff,
      foldChart_apply _ _ pt_zero_mem, ← imp_iff_not_or]
  rw [e]
  exact h1.inter (h2.inter ((hdone (measurableSet_singleton false)).compl.union (h3.inter h4)))

/-- Appending the image of a piece which starts at the launch. -/
theorem inv_join {F : C(K,Sph)} (hF : ∀ z : K, F z ∈ closure half) {q d : Curve}
    (hq : q.start = pt 0) (hqt : q.trace ⊆ closure half)
    (hqf : q.finish = N8_2CodeCont.foldChart F (pt 0)) (hd : d.start = pt 0)
    (hdt : d.trace ⊆ closure half) :
    (q.join (mapCurve F d)).start = pt 0 ∧ (q.join (mapCurve F d)).trace ⊆ closure half ∧
      (q.join (mapCurve F d)).finish = N8_2CodeCont.foldChart F d.finish := by
  have hc := N8_2CodeCont.continuous_foldChart F
  rw [N8_2CodeCont.mapCurve_eq_foldChart F hdt]
  have hm : q.finish = (d.map (N8_2CodeCont.foldChart F)).start := by
    rw [N6_3OpeningSegment.map_start hc, hd, hqf]
  refine ⟨?_, ?_, ?_⟩
  · rw [N31_6.start_join hm, hq]
  · rw [N42_1JoinGeometry.trace_join hm, N30_2Trace.trace_map d hc]
    refine union_subset hqt ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [foldChart_apply F z (hdt hz)]
    exact hF _
  · rw [N31_6.finish_join hm, N6_3PieceCoupling.map_finish d hc]

theorem path_piece {a : Stage} (ha : a.generated) :
    Curve.ofRaw (PathMeasurable.raw a) = a.path ∧ a.path.start = pt 0 ∧
      a.path.trace ⊆ closure half := by
  refine ⟨(PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated ha)).symm, ?_,
    N7_3Geometry.path_in_closure_half ha⟩
  rw [N4_3Start.path_start ha]
  simp [realPt]

theorem ray_piece (s : Side) : (alongRay s).start = pt 0 ∧
    (alongRay s).trace ⊆ closure half := by
  refine ⟨N14_1.alongRay_start s, ?_⟩
  have h : (alongRay s).trace =
      (fun t : ℝ => if t < 1 then realPt (s.sign * t / (1 - t)) else pole) '' unitInterval :=
    N5_2.trace_ofFun (N7_3Base.continuousOn_alongRayFun s)
  rw [h]
  rintro _ ⟨t, -, rfl⟩
  dsimp only
  split_ifs
  · exact N2_9.realPt_mem_closure_half _
  · exact N1_1.pole_mem_closure_half

theorem line_piece (x : ℝ) :
    (Curve.ofRaw (N42_1RecordOperations.rawLine x)).start = pt 0 ∧
    (Curve.ofRaw (N42_1RecordOperations.rawLine x)).finish = realPt x ∧
    (Curve.ofRaw (N42_1RecordOperations.rawLine x)).trace ⊆ closure half := by
  refine ⟨?_, ?_, ?_⟩
  · rw [N4_3Rep.start_ofRaw]
    show realPt (((0 : ℝ)) * x) = pt 0
    simp [realPt]
  · rw [N4_3Rep.finish_ofRaw]
    show realPt (((1 : ℝ)) * x) = realPt x
    rw [one_mul]
  · rw [N15_3G1Cut.trace_ofRaw]
    rintro _ ⟨u, rfl⟩
    exact N2_9.realPt_mem_closure_half _

/-- The invariant is carried through any number of steps, together with any measurable property
of the state which holds almost surely under the field of every active word and on finished
states. -/
theorem ae_iterate_of {k : ℝ} (hk : ordinary k) (s : Side) {Q : Set (CodedCursor × HField)}
    (hQ : MeasurableSet Q)
    (h0 : ∀ w : Word, PassWordOK k s w → ∀ (F : C(K,Sph)) (q : Curve), Inv (F, w, false, q) →
      ∀ᵐ h ∂w.field k, ((F, w, false, q), h) ∈ Q)
    (hd : ∀ (F : C(K,Sph)) (w : Word) (q : Curve) (h : HField), ((F, w, true, q), h) ∈ Q)
    (n : ℕ) :
    ∀ w : Word, PassWordOK k s w → ∀ (F : C(K,Sph)) (q : Curve), Inv (F, w, false, q) →
      ∀ᵐ h ∂w.field k, Inv ((stepCode k s)^[n] ((F, w, false, q), h)).1 ∧
        (stepCode k s)^[n] ((F, w, false, q), h) ∈ Q := by
  induction n with
  | zero =>
    exact fun w hw F q hI => (h0 w hw F q hI).mono fun _ hh => ⟨hI, hh⟩
  | succ n ih =>
    intro w hw F q hI
    obtain ⟨hq, hqt, hrun⟩ := hI
    obtain ⟨hF, hqf⟩ := hrun rfl
    have hdone : ∀ (w' : Word) (r : Curve), r.start = pt 0 → r.trace ⊆ closure half →
        ∀ h : HField, Inv ((stepCode k s)^[n] ((F, w', true, r), h)).1 ∧
          (stepCode k s)^[n] ((F, w', true, r), h) ∈ Q := by
      intro w' r h1 h2 h
      rw [iterate_done _ _ _ _ rfl]
      exact ⟨⟨h1, h2, fun h0 => absurd h0 (by simp)⟩, hd _ _ _ _⟩
    by_cases hr : w.ready
    · set S : Set (CodedCursor × HField) :=
        {st | Inv ((stepCode k s)^[n] st).1 ∧ (stepCode k s)^[n] st ∈ Q} with hS
      have hSm : MeasurableSet S := by
        have h1 : Measurable fun st : CodedCursor × HField => (stepCode k s)^[n] st :=
          (N7_3Geometry.measurable_stepCode k s).iterate n
        exact ((measurable_fst.comp h1) measurableSet_Inv).inter (h1 hQ)
      set Φ : Stage → C(K,Sph) × Curve := fun a =>
        (compCode (F, N42_1StageChartCode.chartCode a a.life.toNNReal),
          q.join (mapCurve F (Curve.ofRaw (PathMeasurable.raw a)))) with hΦ
      have hΦm : Measurable Φ := by
        have ht : Measurable fun a : Stage => a.life.toNNReal :=
          ENNReal.measurable_toNNReal.comp PathMeasurable.measurable_life
        refine Measurable.prodMk ?_ ?_
        · exact N42_1RecordOperations.measurable_compCode.comp (measurable_const.prodMk
            (N42_1StageChartCode.measurable_chartCode.comp (measurable_id.prodMk ht)))
        · exact CurveMeas.measurable_join.comp (measurable_const.prodMk
            (N42_1RecordOperations.measurable_mapCurve.comp
              (measurable_const.prodMk PathMeasurable.measurable_path')))
      have hA := ae_active hk hw hr (Φ := Φ) hΦm hSm (by
        intro h hlt hgen hW hW0 hok _ _ hz
        refine ih _ hok _ _ ?_
        set a := sampleStage (k, w, h) with ha
        set t := a.life.toNNReal with ht
        obtain ⟨hz1, hz2, hz3, hz4⟩ := hz
        have hpp := path_piece hgen
        have hj := inv_join hF hq hqt hqf hpp.2.1 hpp.2.2
        have hchart : ∀ z : K, N42_1StageChartCode.chartCode a t z = a.zipChart t z :=
          fun z => N42_1StageChartCode.chartCode_eq hW hW0 t hz1 hz3 z
        have hmaps : ∀ z : K, N42_1StageChartCode.chartCode a t z ∈ closure half :=
          fun z => by rw [hchart]; exact hz2 z.2
        have hcomp : ∀ z : K, compCode (F, N42_1StageChartCode.chartCode a t) z =
            F ⟨_, hmaps z⟩ := fun z => N42_1RecordOperations.compCode_eq hmaps z
        have htl : (t : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hlt.ne
        have hfin : a.path.finish = pt (a.η t) := by
          rw [N62_4.finish_eq_endpoint hgen]
          unfold Stage.endPoint
          rw [if_neg hlt.ne]
        show Inv (compCode (F, N42_1StageChartCode.chartCode a t), _, false,
          q.join (mapCurve F (Curve.ofRaw (PathMeasurable.raw a))))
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
          exact congrArg F (Subtype.ext e.symm))
      filter_upwards [hA] with h hh
      have hpp := path_piece hh.1
      rw [Function.iterate_succ_apply]
      by_cases ht : (sampleStage (k, w, h)).life = ⊤
      · rw [N7_3OnePass.stepCode_top hr ht]
        have hj := inv_join hF hq hqt hqf hpp.2.1 hpp.2.2
        refine hdone w _ ?_ ?_ h
        · rw [hpp.1]; exact hj.1
        · rw [hpp.1]; exact hj.2.1
      · rw [N7_3OnePass.stepCode_next hr ht]
        exact hh.2.2.2 (lt_top_iff_ne_top.2 ht)
    · by_cases hE : w.sites s ∩ s.ray = ∅
      · refine Eventually.of_forall fun h => ?_
        rw [Function.iterate_succ_apply, N7_3OnePass.stepCode_empty hr hE]
        have hj := inv_join hF hq hqt hqf (ray_piece s).1 (ray_piece s).2
        exact hdone w _ hj.1 hj.2.1 h
      · have hne : (w.sites s ∩ s.ray).Nonempty := nonempty_iff_ne_empty.2 hE
        have hc := N7_3Base.connect_ok hk hw hr hne
        set x := connectX s w with hx
        have hl := line_piece x
        have hj := inv_join hF hq hqt hqf hl.1 hl.2.2
        have hmaps : ∀ z : K, N42_1RecordOperations.translateCode x z ∈ closure half :=
          N42_1RecordOperations.translateCode_maps x
        have hcomp : ∀ z : K, compCode (F, N42_1RecordOperations.translateCode x) z =
            F ⟨_, hmaps z⟩ := fun z => N42_1RecordOperations.compCode_eq hmaps z
        have hI' : Inv (compCode (F, N42_1RecordOperations.translateCode x), w.atNewRoot k x, false,
            q.join (mapCurve F (Curve.ofRaw (N42_1RecordOperations.rawLine x)))) := by
          refine ⟨hj.1, hj.2.1, fun _ => ⟨fun z => ?_, ?_⟩⟩
          · show compCode (F, N42_1RecordOperations.translateCode x) z ∈ closure half
            rw [hcomp]; exact hF _
          · show (q.join (mapCurve F (Curve.ofRaw (N42_1RecordOperations.rawLine x)))).finish =
              N8_2CodeCont.foldChart
                (compCode (F, N42_1RecordOperations.translateCode x)) (pt 0)
            rw [hj.2.2, hl.2.1, foldChart_apply _ _ pt_zero_mem, hcomp,
              foldChart_apply F _ (N2_9.realPt_mem_closure_half x)]
            exact congrArg F (Subtype.ext (N6_3LandCore.translate_pt_zero x).symm)
        have h1 := ih (w.atNewRoot k x) hc.1 _ _ hI'
        filter_upwards [ae_connector hk x h1] with h hh
        rw [Function.iterate_succ_apply, N7_3OnePass.stepCode_connect hw.1 hr hE hx]
        exact hh

/-- The invariant holds at the start of a pass. -/
theorem inv_initial (w : Word) : Inv (idCode, w, false, Curve.const (pt 0)) := by
  have hst : (Curve.const (pt 0)).start = pt 0 := N17_2Big.start_const _
  have htr : (Curve.const (pt 0)).trace = {pt 0} := by
    have h : (Curve.const (pt 0)).trace = (fun _ : ℝ => pt 0) '' unitInterval :=
      N5_2.trace_ofFun continuousOn_const
    rw [h]
    exact Nonempty.image_const ⟨0, unitInterval.zero_mem⟩ _
  have hfin : (Curve.const (pt 0)).finish = pt 0 := by
    have h : (Curve.const (pt 0)).finish ∈ (Curve.const (pt 0)).trace :=
      ⟨1, unitInterval.one_mem, rfl⟩
    rwa [htr] at h
  refine ⟨hst, htr ▸ singleton_subset_iff.2 pt_zero_mem, fun _ => ⟨fun z => z.2, ?_⟩⟩
  show (Curve.const (pt 0)).finish = N8_2CodeCont.foldChart idCode (pt 0)
  rw [hfin, foldChart_apply _ _ pt_zero_mem]
  rfl

theorem ae_codedArc_trace {k : ℝ} (hk : ordinary k) {s : Side} {w : Word}
    (hw : N7_3Base.PassWordOK k s w) (N : ℕ) :
    ∀ᵐ h ∂w.field k, (codedArc k s w N h).trace ⊆ closure half ∧
      (codedArc k s w N h).start = pt 0 := by
  filter_upwards [ae_iterate_of hk s (Q := univ) MeasurableSet.univ
    (fun _ _ _ _ _ => Eventually.of_forall fun _ => mem_univ _) (fun _ _ _ _ => mem_univ _)
    N w hw idCode (Curve.const (pt 0)) (inv_initial w)] with h hh'
  have hh := hh'.1
  exact ⟨hh.2.1, hh.1⟩

end IGBlueprint.Lib.N8_2Arc
