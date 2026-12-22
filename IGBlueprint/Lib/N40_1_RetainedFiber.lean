import IGBlueprint.S40Dictionary
import IGBlueprint.S05
import IGBlueprint.S04Local
import IGBlueprint.Lib.N42_1Angle
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N42_1Sampler
import IGBlueprint.Lib.N4_1ClosedCurveMap
import IGBlueprint.Lib.N4_1StopFacts
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N42_1ClosedChart
import IGBlueprint.Lib.N42_1ZipAccess
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N2_3Phys
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N15_1Markov
import IGBlueprint.Lib.N42_1SampleActive
import IGBlueprint.Lib.N42_1GeomCarrier
import IGBlueprint.Lib.N42_1AdvanceFlow
import IGBlueprint.Lib.N42_1AdvanceMix

/-! For one switch test, the launches retained strictly inside the
strand, at a point of the open half plane, have the stopped stage and its
reword as record, and the reworded field law as conditional law. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N40_1

private theorem given_restrict_event {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {Q : Measure Ω} {Z : Ω → X} {F : Ω → Y} {K : X → Measure Y}
    (h : Given Q Z F K) {S : Set X} (hS : MeasurableSet S) :
    Given (Q.restrict (Z ⁻¹' S)) Z F K := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have hmap : (Q.restrict (Z ⁻¹' S)).map Z = (Q.map Z).restrict S :=
    (Measure.restrict_map_of_aemeasurable h1 hS).symm
  refine ⟨h1.restrict,h2.restrict,hmap ▸ h3.restrict,hmap ▸ ae_restrict_of_ae h4,
    fun A B hA hB => ?_⟩
  have hE := h1.nullMeasurableSet_preimage hS
  have hZA := (h1.restrict (s := Z ⁻¹' S)).nullMeasurableSet_preimage hA
  rw [Measure.restrict_apply₀' hE,Measure.restrict_restrict₀ hZA]
  have e1 : {ω | Z ω∈A ∧ F ω∈B}∩Z ⁻¹' S={ω | Z ω∈ A∩S ∧ F ω∈B} := by
    ext ω
    simp only [mem_inter_iff,mem_setOf_eq,mem_preimage]
    tauto
  rw [e1,h5 _ B (hA.inter hS) hB]
  rfl

private theorem given_coarsen {Ω X A Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableSpace Y] {P : Measure Ω} {Z : Ω → X} {f : X → A} {G : Ω → Y}
    {K : A → Measure Y} (hf : Measurable f) (hK : Measurable K)
    (h : Given P Z G (fun x => K (f x))) : Given P (fun ω => f (Z ω)) G K := by
  obtain ⟨h1,h2,-,h4,h5⟩ := h
  have hm : P.map (fun ω => f (Z ω)) = (P.map Z).map f :=
    (AEMeasurable.map_map_of_aemeasurable hf.aemeasurable h1).symm
  have hp : MeasurableSet {a | IsProbabilityMeasure (K a)} := by
    have he : {a | IsProbabilityMeasure (K a)} = {a | K a univ = 1} := by
      ext a
      exact ⟨fun h => h.measure_univ,fun h => ⟨h⟩⟩
    rw [he]
    exact (Measure.measurable_coe MeasurableSet.univ).comp hK (measurableSet_singleton 1)
  refine ⟨hf.comp_aemeasurable h1,h2,hK.aemeasurable,?_,fun A B hA hB => ?_⟩
  · rw [hm]
    exact (ae_map_iff hf.aemeasurable hp).2 h4
  · exact h5 (f ⁻¹' A) B (hf hA) hB

private theorem measurable_tip_at_life :
    Measurable fun e : N42_1LaunchClosedLaw.Event =>
      (N42_1LaunchClosedLaw.stage e).η (N42_1LaunchClosedLaw.stage e).life.toNNReal := by
  have hu : Measurable (Function.uncurry fun (s : ℝ≥0) (e : N42_1LaunchClosedLaw.Event) =>
      (N42_1LaunchClosedLaw.stage e).η s) := by
    refine (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun (s : ℝ≥0) (e : N42_1LaunchClosedLaw.Event) => (N42_1LaunchClosedLaw.stage e).η s)
      (fun e => (N42_1StageCode.continuous_decode e.1).2.2) (fun s => ?_)).measurable
    exact (Measurable.comp (g := fun a : Stage => a.η s) (PathMeasurable.measurable_eta_at s)
      N42_1LaunchClosedLaw.measurable_stage).stronglyMeasurable
  have ht : Measurable fun e : N42_1LaunchClosedLaw.Event =>
      (N42_1LaunchClosedLaw.stage e).life.toNNReal :=
    ENNReal.measurable_toNNReal.comp
      (PathMeasurable.measurable_life.comp N42_1LaunchClosedLaw.measurable_stage)
  exact hu.comp (ht.prodMk measurable_id)

theorem RetainedFiber (k : ℝ) (hk : flowing k) (w : Word) (hw : w.ready) (i : Switch)
    (hi : OwnTest.valid i.2) (r : SwitchRecord) :
    let a := fun g => sampleStage (k,w,g)
    let T := fun g => i.2 r (a g)
    let t := fun g => (T g).toNNReal
    let B := {g | 0 < T g ∧ T g < (a g).life ∧ (a g).η (t g) ∈ H}
    let Z := fun g => (RootData.stopped (a g) (t g),(a g).reword w (t g))
    NullMeasurableSet B (w.field k) ∧
      Given ((w.field k).restrict B) Z (fun g => (a g).active k g (t g))
        (fun y => y.2.field k) := by
  intro a T t B Z
  have hord : ordinary k := ⟨hk.1,hk.2.le⟩
  have htest : Measurable (i.2 r) := hi.1.comp measurable_prodMk_left
  obtain ⟨hG,hread⟩ := N42_1SampleActive.sampled_active_given hord hw htest (hi.2 r)
  let Z₀ := N42_1SampleClosed.event k w (i.2 r)
  let C : Set HField := {g | N42_1SampleClosed.cap k w (i.2 r) g ≠ ⊤}
  have hZ₀ : Measurable Z₀ := N42_1SampleClosed.measurable_event k w htest
  have hC : MeasurableSet C :=
    ((N42_1SampleClosed.measurable_cap k w htest) (measurableSet_singleton ⊤)).compl
  let S : Set N42_1LaunchClosedLaw.Event := {e | e.2.1 = false ∧
    0 < (N42_1LaunchClosedLaw.stage e).life ∧
    (N42_1LaunchClosedLaw.stage e).η (N42_1LaunchClosedLaw.stage e).life.toNNReal ∈ H}
  have hH : MeasurableSet H := by
    change MeasurableSet {z : ℂ | 0 < z.im}
    exact measurableSet_lt measurable_const Complex.measurable_im
  have hS : MeasurableSet S :=
    (measurable_snd.fst (measurableSet_singleton false)).inter
      ((measurableSet_lt measurable_const
        (PathMeasurable.measurable_life.comp N42_1LaunchClosedLaw.measurable_stage)).inter
        (measurable_tip_at_life hH))
  let B' : Set HField := Z₀ ⁻¹' S ∩ C
  have hB' : MeasurableSet B' := (hZ₀ hS).inter hC
  -- the facts read on one regular sample
  have hpt : ∀ᵐ g ∂w.field k, (g ∈ B ↔ g ∈ B') ∧
      (g ∈ B → N42_1LaunchClosedLaw.stage (Z₀ g) = RootData.stopped (a g) (t g) ∧
        N42_1ActiveClosedLaw.wordRead w (Z₀ g) = (a g).reword w (t g) ∧
        ((a g).reword w (t g)).ready ∧
        N42_1SampleClosed.sample k w g = a g ∧
        N42_1SampleClosed.cap k w (i.2 r) g = T g) := by
    filter_upwards [N42_1GeomCarrier.ae_sample_good hk hw] with g hgood
    obtain ⟨hreg,-,⟨β,hpath⟩,-⟩ := N42_1GeomCarrier.good_spec hgood
    have hW : Continuous (a g).W := hreg.1.1
    have hV : ∀ s j, Continuous ((a g).V s j) := hreg.1.2.1
    have hη : Continuous (a g).η := N4_3Start.eta_continuous hreg.2.1
    have hs : N42_1SampleClosed.sample k w g = a g := by
      unfold N42_1SampleClosed.sample
      exact N42_1StageCode.decode_encode hW hV hη
    have hcap : N42_1SampleClosed.cap k w (i.2 r) g = min (T g) (a g).life := by
      unfold N42_1SampleClosed.cap
      rw [hs]
    have hflag : (Z₀ g).2.1 = false ↔ T g < (a g).life := by
      change decide ((N42_1SampleClosed.sample k w g).life ≤
        i.2 r (N42_1SampleClosed.sample k w g)) = false ↔ _
      rw [hs,decide_eq_false_iff_not,not_le]
    have hin : T g < (a g).life →
        N42_1SampleClosed.cap k w (i.2 r) g = T g ∧ g ∈ C ∧
        N42_1LaunchClosedLaw.stage (Z₀ g) = RootData.stopped (a g) (t g) ∧
        (N42_1LaunchClosedLaw.stage (Z₀ g)).life = T g ∧
        (N42_1LaunchClosedLaw.stage (Z₀ g)).η
          (N42_1LaunchClosedLaw.stage (Z₀ g)).life.toNNReal = (a g).η (t g) := by
      intro hTL
      have hcT : N42_1SampleClosed.cap k w (i.2 r) g = T g := by
        rw [hcap,min_eq_left hTL.le]
      have hne : N42_1SampleClosed.cap k w (i.2 r) g ≠ ⊤ := by
        rw [hcT]
        exact (hTL.trans_le le_top).ne
      have hst : N42_1LaunchClosedLaw.stage (Z₀ g) = RootData.stopped (a g) (t g) := by
        change N42_1LaunchClosedLaw.stage (N42_1SampleClosed.event k w (i.2 r) g) = _
        rw [N42_1AdvanceFlow.sampled_stage_eq]
        unfold N42_1SampleClosed.retained
        rw [if_neg hne,hs,hcT]
      have hlife : (N42_1LaunchClosedLaw.stage (Z₀ g)).life = T g := by
        change (N42_1LaunchClosedLaw.stage (N42_1SampleClosed.event k w (i.2 r) g)).life = _
        rw [N42_1AdvanceFlow.sampled_life_eq,hcT]
      refine ⟨hcT,hne,hst,hlife,?_⟩
      rw [hlife,hst]
      change (a g).η (min (t g) (t g)) = _
      rw [min_self]
    constructor
    · constructor
      · rintro ⟨h0,hTL,htip⟩
        obtain ⟨-,hgC,-,hlife,htip'⟩ := hin hTL
        refine ⟨⟨hflag.2 hTL,?_,?_⟩,hgC⟩
        · rw [hlife]
          exact h0
        · rw [htip']
          exact htip
      · rintro ⟨⟨hfl,h0,htip⟩,-⟩
        have hTL := hflag.1 hfl
        obtain ⟨-,-,-,hlife,htip'⟩ := hin hTL
        refine ⟨?_,hTL,?_⟩
        · rwa [hlife] at h0
        · rwa [htip'] at htip
    · rintro ⟨-,hTL,-⟩
      obtain ⟨hcT,-,hst,hlife,-⟩ := hin hTL
      have hword : N42_1ActiveClosedLaw.wordRead w (Z₀ g) = (a g).reword w (t g) := by
        unfold N42_1ActiveClosedLaw.wordRead
        rw [hlife,hst]
        change N42_1WordReads.rewordC (RootData.stopped (a g) (t g)) w (t g) = _
        obtain ⟨hWs,hVs,-⟩ := N42_1StoppedRecord.continuous_stopped hW hV hη (t g)
        unfold N42_1WordReads.rewordC Stage.reword
        simp_rw [StageLaw.reg_eq hWs,StageLaw.reg_eq (hVs _ _)]
        simp only [RootData.stopped,Drive.stopW,Function.comp_apply,min_self]
        rfl
      have htlife : (t g : ℝ≥0∞) < (a g).life := by
        have h : (t g : ℝ≥0∞) = T g := ENNReal.coe_toNNReal (hTL.trans_le le_top).ne
        rw [h]
        exact hTL
      exact ⟨hst,hword,N15_1M.ready_reword_of_path hpath htlife,hs,hcT⟩
  have hBB' : B =ᵐ[w.field k] B' := by
    filter_upwards [hpt] with g hg
    exact propext hg.1
  refine ⟨hB'.nullMeasurableSet.congr hBB'.symm,?_⟩
  have hres : ((w.field k).restrict C).restrict (Z₀ ⁻¹' S) = (w.field k).restrict B := by
    rw [Measure.restrict_restrict (hZ₀ hS)]
    exact Measure.restrict_congr_set hBB'.symm
  have h1 := given_restrict_event hG hS
  change Given (((w.field k).restrict C).restrict (Z₀ ⁻¹' S)) Z₀
    (fun g => N42_1SampleActive.readActive k (Z₀ g,g))
    (fun e => (N42_1ActiveClosedLaw.wordRead w e).field k) at h1
  rw [hres] at h1
  have hmem : ∀ᵐ g ∂(w.field k).restrict B, g ∈ B := by
    rw [Measure.restrict_congr_set hBB']
    filter_upwards [ae_restrict_mem hB',ae_restrict_of_ae hpt] with g hg hp
    exact hp.1.2 hg
  have hfacts : ∀ᵐ g ∂(w.field k).restrict B,
      N42_1LaunchClosedLaw.stage (Z₀ g) = RootData.stopped (a g) (t g) ∧
        N42_1ActiveClosedLaw.wordRead w (Z₀ g) = (a g).reword w (t g) ∧
        ((a g).reword w (t g)).ready ∧
        N42_1SampleClosed.sample k w g = a g ∧
        N42_1SampleClosed.cap k w (i.2 r) g = T g := by
    filter_upwards [hmem,ae_restrict_of_ae hpt] with g hg hp
    exact hp.2 hg
  have hreadB : ∀ᵐ g ∂(w.field k).restrict B,
      N42_1SampleActive.readActive k (Z₀ g,g) = (a g).active k g (t g) := by
    have h := ae_restrict_of_ae (s := Z₀ ⁻¹' S) hread
    change ∀ᵐ g ∂((w.field k).restrict C).restrict (Z₀ ⁻¹' S), _ at h
    rw [hres] at h
    filter_upwards [h,hfacts] with g hg hf
    change N42_1SampleActive.readActive k (N42_1SampleClosed.event k w (i.2 r) g,g) = _
    rw [hg,hf.2.2.2.1,hf.2.2.2.2]
  obtain ⟨L,hL,hLe⟩ := N5_3.exists_word_field_kernel k hk.1
  let f : N42_1LaunchClosedLaw.Event → Stage × Word :=
    fun e => (N42_1LaunchClosedLaw.stage e,N42_1ActiveClosedLaw.wordRead w e)
  have hf : Measurable f := N42_1LaunchClosedLaw.measurable_stage.prodMk
    (N42_1ActiveClosedLaw.measurable_wordRead w)
  have h2 : Given ((w.field k).restrict B) Z₀
      (fun g => N42_1SampleActive.readActive k (Z₀ g,g)) (fun e => L (f e).2) := by
    apply N20_0.given_kernel_congr h1
    have hOrd : MeasurableSet {e | (N42_1ActiveClosedLaw.wordRead w e).ordered} :=
      (N42_1ActiveClosedLaw.measurable_wordRead w) N42_1AdvanceMix.measurableSet_word_ordered
    have ho : ∀ᵐ e ∂((w.field k).restrict B).map Z₀,
        (N42_1ActiveClosedLaw.wordRead w e).ordered := by
      apply (ae_map_iff hZ₀.aemeasurable hOrd).2
      filter_upwards [hfacts] with g hg
      rw [hg.2.1]
      exact hg.2.2.1.1
    exact ho.mono fun e he => (hLe _ he).symm
  have h3 := given_coarsen (K := fun y : Stage × Word => L y.2) hf (hL.comp measurable_snd) h2
  have h4 : Given ((w.field k).restrict B) (fun g => f (Z₀ g))
      (fun g => N42_1SampleActive.readActive k (Z₀ g,g)) (fun y => y.2.field k) := by
    apply N20_0.given_kernel_congr h3
    have hOrd : MeasurableSet {y : Stage × Word | y.2.ordered} :=
      measurable_snd N42_1AdvanceMix.measurableSet_word_ordered
    have ho : ∀ᵐ y ∂((w.field k).restrict B).map (fun g => f (Z₀ g)), y.2.ordered := by
      apply (ae_map_iff (hf.comp hZ₀).aemeasurable hOrd).2
      filter_upwards [hfacts] with g hg
      change (N42_1ActiveClosedLaw.wordRead w (Z₀ g)).ordered
      rw [hg.2.1]
      exact hg.2.2.1.1
    exact ho.mono fun y hy => hLe _ hy
  apply RMk.given_congr h4
  · filter_upwards [hfacts] with g hg
    exact Prod.ext hg.1 hg.2.1
  · exact hreadB

end IGBlueprint.Lib.N40_1
