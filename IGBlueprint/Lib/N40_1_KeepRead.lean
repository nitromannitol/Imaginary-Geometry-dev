import IGBlueprint.Switches
import IGBlueprint.Lib.N42_1AdvanceTransfer
import IGBlueprint.Lib.N42_1GeomCarrier
import IGBlueprint.Lib.N42_1TurnField
import IGBlueprint.Lib.N62_4RestartRead
import IGBlueprint.Lib.N62_4ReadyCarrier
import IGBlueprint.Lib.N37_3KillM
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N15_1Markov
import IGBlueprint.Lib.N42_1AdvanceFlow
import IGBlueprint.Lib.N42_1FieldUpdate

/-! One switch read as a Borel function of the observation and the shifted field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N40_1

abbrev Obs40 := SwitchRecord × Word × ℝ

def obs40 (d : SwitchState) : Obs40 := (d.record,d.w,d.last)

def input40 (k : ℝ) (d : SwitchState) : Obs40 × HField :=
  (obs40 d,shift d.h (d.last*chi k))

def turn40 (k θ : ℝ) (r : Obs40) : Word :=
  let δ := (θ-r.2.2)*chi k/lam k
  ⟨(0,-δ)::r.2.1.left,(0,δ)::r.2.1.right⟩

def field40 (k θ : ℝ) (p : Obs40 × HField) := shift p.2 ((θ-p.1.2.2)*chi k)

def stage40 (k θ : ℝ) (p : Obs40 × HField) :=
  N42_1SampleClosed.sample k (turn40 k θ p.1) (field40 k θ p)

def test40 (k : ℝ) (i : Switch) (p : Obs40 × HField) :=
  i.2 p.1.1 (stage40 k i.1 p)

def keep40 (k : ℝ) (i : Switch) : Set (Obs40 × HField) :=
  {p | (turn40 k i.1 p.1).ready ∧ 0 < test40 k i p ∧
    test40 k i p < (stage40 k i.1 p).life ∧
    (stage40 k i.1 p).η (test40 k i p).toNNReal ∈ H}

def next40 (k : ℝ) (i : Switch) (p : Obs40 × HField) : Obs40 :=
  let a := stage40 k i.1 p
  let t := (test40 k i p).toNNReal
  (p.1.1 ++ [(i.1,RootData.stopped a t)],N42_1WordReads.rewordC a (turn40 k i.1 p.1) t,i.1)

def active40 (k : ℝ) (i : Switch) (p : Obs40 × HField) :=
  N62_4.activeCode k (stage40 k i.1 p) (field40 k i.1 p) (test40 k i p).toNNReal

/-- An available switch always appends the stopped strand. -/
theorem step_of_available (k : ℝ) (d : SwitchState) (i : Switch) (h : d.available k i) :
    let a := d.strand k i.1
    let t := (i.2 d.record a).toNNReal
    SwitchState.step k d i =
      ⟨⟨d.chart ∘ a.zipChart t,a.reword (d.turn k i.1) t,a.active k d.h t,
        d.past.join ((a.segment t).map d.chart),false⟩,i.1,
        d.record ++ [(i.1,RootData.stopped a t)]⟩ := by
  intro a t
  obtain ⟨hrun,-,hlt,-⟩ := h
  change i.2 d.record a < a.life at hlt
  have e : SwitchState.step k d i = d.advance k i a := by
    unfold SwitchState.step
    rw [if_pos hrun]
  have hmin : min (i.2 d.record a) a.life = i.2 d.record a := min_eq_left hlt.le
  have htop : i.2 d.record a ≠ ⊤ := (hlt.trans_le le_top).ne
  rw [e]
  unfold SwitchState.advance
  simp only [hmin]
  rw [if_neg htop,decide_eq_false (not_le.2 hlt)]

/-- The position of a measurable family of continuous paths at a measurable time. -/
theorem measurable_tip_along {α : Type} [MeasurableSpace α] {G : α → Stage} (hG : Measurable G)
    (hc : ∀ x, Continuous (G x).η) {S : α → ℝ≥0} (hS : Measurable S) :
    Measurable fun x => (G x).η (S x) := by
  have hu : Measurable (Function.uncurry fun (s : ℝ≥0) (x : α) => (G x).η s) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun (s : ℝ≥0) (x : α) => (G x).η s) hc
      (fun s => ((PathMeasurable.measurable_eta_at s).comp hG).stronglyMeasurable)).measurable
  exact hu.comp (hS.prodMk measurable_id)

theorem measurable_turn40 (k θ : ℝ) : Measurable (turn40 k θ) := by
  have hδ : Measurable fun r : Obs40 => (θ-r.2.2)*chi k/lam k :=
    ((measurable_const.sub measurable_snd.snd).mul_const (chi k)).div_const (lam k)
  have hboth : Measurable fun r : Obs40 => ((θ-r.2.2)*chi k/lam k,r.2.1) :=
    hδ.prodMk measurable_snd.fst
  exact (N42_1WordReads.measurable_add_zero_labels.comp hboth :)

theorem measurable_field40 (k θ : ℝ) : Measurable (field40 k θ) := by
  have hc : Measurable fun p : Obs40 × HField => (θ-p.1.2.2)*chi k :=
    (measurable_const.sub measurable_fst.snd.snd).mul_const (chi k)
  have hboth : Measurable fun p : Obs40 × HField => (p.2,(θ-p.1.2.2)*chi k) :=
    measurable_snd.prodMk hc
  exact (N25_2.measurable_shiftMap.comp hboth :)

theorem measurable_stage40 (k θ : ℝ) : Measurable (stage40 k θ) := by
  have hin : Measurable fun p : Obs40 × HField => (k,turn40 k θ p.1,field40 k θ p) :=
    measurable_const.prodMk (((measurable_turn40 k θ).comp measurable_fst).prodMk
      (measurable_field40 k θ))
  have hs : Measurable fun p : Obs40 × HField =>
      sampleStage (k,turn40 k θ p.1,field40 k θ p) :=
    (N42_1Sampler.sampler_sampleStage.1.comp hin :)
  exact (N42_1StageCode.measurable_decode.comp
    (N42_1StageCode.measurable_encode.comp hs) :)

theorem cont_stage40 (k θ : ℝ) (p : Obs40 × HField) : N37_3Kl.AllCont (stage40 k θ p) :=
  N42_1SampleClosed.sample_cont k _ _

theorem measurable_test40 (k : ℝ) (i : Switch) (hi : OwnTest.valid i.2) :
    Measurable (test40 k i) := by
  have hboth : Measurable fun p : Obs40 × HField => (p.1.1,stage40 k i.1 p) :=
    (measurable_fst.fst : Measurable fun p : Obs40 × HField => p.1.1).prodMk
      (measurable_stage40 k i.1)
  exact (hi.1.comp hboth :)

theorem measurable_time40 (k : ℝ) (i : Switch) (hi : OwnTest.valid i.2) :
    Measurable fun p => (test40 k i p).toNNReal :=
  (ENNReal.measurable_toNNReal.comp (measurable_test40 k i hi) :)

theorem measurable_keep40 (k : ℝ) (i : Switch) (hi : OwnTest.valid i.2) :
    MeasurableSet (keep40 k i) := by
  have htest := measurable_test40 k i hi
  have htip : Measurable fun p => (stage40 k i.1 p).η (test40 k i p).toNNReal :=
    measurable_tip_along (measurable_stage40 k i.1) (fun p => (cont_stage40 k i.1 p).2)
      (measurable_time40 k i hi)
  have hH : MeasurableSet H := by
    change MeasurableSet {z : ℂ | 0 < z.im}
    exact measurableSet_lt measurable_const Complex.measurable_im
  have hlife : Measurable fun p => (stage40 k i.1 p).life :=
    (PathMeasurable.measurable_life.comp (measurable_stage40 k i.1) :)
  have hturn : Measurable fun p : Obs40 × HField => turn40 k i.1 p.1 :=
    (measurable_turn40 k i.1).comp measurable_fst
  have h1 : MeasurableSet {p : Obs40 × HField | (turn40 k i.1 p.1).ready} :=
    (hturn N62_4.measurableSet_ready_word :)
  have h2 : MeasurableSet {p | 0 < test40 k i p} := measurableSet_lt measurable_const htest
  have h3 : MeasurableSet {p | test40 k i p < (stage40 k i.1 p).life} :=
    measurableSet_lt htest hlife
  have h4 : MeasurableSet {p | (stage40 k i.1 p).η (test40 k i p).toNNReal ∈ H} :=
    (htip hH :)
  exact (h1.inter (h2.inter (h3.inter h4)) :)

theorem measurable_next40 (k : ℝ) (i : Switch) (hi : OwnTest.valid i.2) :
    Measurable (next40 k i) := by
  have hstage := measurable_stage40 k i.1
  have ht := measurable_time40 k i hi
  have hstop : Measurable fun p => RootData.stopped (stage40 k i.1 p) (test40 k i p).toNNReal :=
    N37_3Kl.measurable_stopped_at hstage (cont_stage40 k i.1) ht
  have hrec : Measurable fun p : Obs40 × HField =>
      p.1.1 ++ [(i.1,RootData.stopped (stage40 k i.1 p) (test40 k i p).toNNReal)] := by
    have hboth : Measurable fun p : Obs40 × HField =>
        (p.1.1,(i.1,RootData.stopped (stage40 k i.1 p) (test40 k i p).toNNReal)) :=
      (measurable_fst.fst : Measurable fun p : Obs40 × HField => p.1.1).prodMk
        (measurable_const.prodMk hstop)
    exact (N42_1RecordOperations.measurable_snoc.comp hboth :)
  have hword : Measurable fun p => N42_1WordReads.rewordC (stage40 k i.1 p)
      (turn40 k i.1 p.1) (test40 k i p).toNNReal := by
    have hboth : Measurable fun p : Obs40 × HField =>
        ((stage40 k i.1 p,(test40 k i p).toNNReal),turn40 k i.1 p.1) :=
      (hstage.prodMk ht).prodMk ((measurable_turn40 k i.1).comp measurable_fst)
    exact (N42_1WordReads.measurable_rewordC.comp hboth :)
  exact (hrec.prodMk (hword.prodMk measurable_const) :)

theorem measurable_active40 (k : ℝ) (i : Switch) (hi : OwnTest.valid i.2) :
    Measurable (active40 k i) := by
  have hboth : Measurable fun p : Obs40 × HField =>
      ((stage40 k i.1 p,(test40 k i p).toNNReal),field40 k i.1 p) :=
    ((measurable_stage40 k i.1).prodMk (measurable_time40 k i hi)).prodMk
      (measurable_field40 k i.1)
  exact ((N62_4.measurable_activeCode k).comp hboth :)

theorem KeepRead (k : ℝ) (i : Switch) (hi : OwnTest.valid i.2) :
    Measurable (turn40 k i.1) ∧ Measurable (field40 k i.1) ∧
    MeasurableSet (keep40 k i) ∧ Measurable (next40 k i) ∧ Measurable (active40 k i) :=
  ⟨measurable_turn40 k i.1,measurable_field40 k i.1,measurable_keep40 k i hi,
    measurable_next40 k i hi,measurable_active40 k i hi⟩

end IGBlueprint.Lib.N40_1
