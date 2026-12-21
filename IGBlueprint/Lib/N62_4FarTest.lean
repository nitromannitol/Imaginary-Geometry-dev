import IGBlueprint.Lib.N62_4ProbeLawBase
import IGBlueprint.Lib.N62_4ProbeCarrier
import IGBlueprint.Lib.N62_4MergeEvent
import IGBlueprint.Lib.N62_4HeldProbe
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N4_1Transfer

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4

/-- All far observations of a probe are Borel in the original holder
word, field and curve, including its actual restarted sample tests. -/
def FarProbeTest (k : ℝ) (E : Set (Word × (Curve × HField))) (j : ℕ)
    (w : Word) (x : ℝ) (c : Curve) (h : HField) : Prop :=
  let d := physicalProbe k w x h
  let v := N42_1RootCode.root k w x
  let a := probeStage k w x h
  let f := probeField x h
  d.Simple ∧ d.finish=pole ∧ Disjoint d.trace (pt '' Metric.closedBall (0:ℂ) j) ∧ mergesAfter 0 c d ∧
    (v,(a,f))∈restartCarrier k E ∧ (v,(Curve.ofRaw (PathMeasurable.raw a),f))∈E ∧
    Curve.ofRaw (PathMeasurable.raw a)=probeGraph k w x h ∧ (v,a)∈forceCarrier

theorem measurableSet_farProbeTest (k : ℝ) {E : Set (Word × (Curve × HField))} (hE : MeasurableSet E) (j : ℕ) :
    MeasurableSet {p : ((Word × ℝ) × HField) × Curve | FarProbeTest k E j p.1.1.1 p.1.1.2 p.2 p.1.2} := by
  let P := ((Word × ℝ) × HField) × Curve
  have hd : Measurable fun p : P=>physicalProbe k p.1.1.1 p.1.1.2 p.1.2 := (measurable_physicalProbe k).comp measurable_fst
  have hv : Measurable fun p : P=>N42_1RootCode.root k p.1.1.1 p.1.1.2 := (N42_1RootCode.measurable_root k).comp measurable_fst.fst
  have ha : Measurable fun p : P=>probeStage k p.1.1.1 p.1.1.2 p.1.2 := (measurable_probeStage k).comp measurable_fst
  have hf : Measurable fun p : P=>probeField p.1.1.2 p.1.2 := measurable_probeField.comp (measurable_fst.fst.snd.prodMk measurable_fst.snd)
  have hc := PathMeasurable.measurable_path'.comp ha
  have hG := (measurable_probeGraph k).comp (measurable_fst : Measurable (Prod.fst : P → _))
  exact (hd N4_5I.measurableSet_simple).inter ((hd N15_3.measurableSet_finish_pole).inter
    ((hd (N4_1.measurableSet_disjoint_trace ((isCompact_closedBall (0:ℂ) (j:ℝ)).image OnePoint.continuous_coe))).inter
    (((measurable_snd.prodMk hd) (measurableSet_mergesAfter 0)).inter
    (((hv.prodMk (ha.prodMk hf)) (measurableSet_restartCarrier k hE)).inter
      (((hv.prodMk (hc.prodMk hf)) hE).inter ((measurableSet_eq_fun hc hG).inter ((hv.prodMk ha) measurableSet_forceCarrier)))))))

/-- The full far-probe requirement over the actual countable list, with one
cutoff for each prescribed radius and bank. -/
def FarProbeFamily (k : ℝ) (E : Set (Word × (Curve × HField))) (w : Word)
    (probes : ℕ → ℝ) (a : Stage) (h : HField) : Prop :=
  ∀ s : Side,∀ j : ℕ,∃ M : ℕ,∀ n : ℕ,
    (a.life=⊤ ∧ w.total s∈Ioo (-2) (avoid k) ∧ -2<w.total s.opp ∧
      probes n∈s.ray ∧ (M:ℝ) < |probes n|) →
    FarProbeTest k E j w (probes n) (Curve.ofRaw (PathMeasurable.raw a)) h

theorem measurableSet_farProbeFamily (k : ℝ) {E : Set (Word × (Curve × HField))} (hE : MeasurableSet E) :
    MeasurableSet {p : (Word × (ℕ→ℝ)) × (Stage × HField) | FarProbeFamily k E p.1.1 p.1.2 p.2.1 p.2.2} := by
  classical
  letI : Countable Side := Function.Injective.countable
    (f := fun s : Side=>match s with | .left=>false | .right=>true)
    (by intro s t h; cases s <;> cases t <;> simp_all)
  let P := (Word × (ℕ→ℝ)) × (Stage × HField)
  let V (s : Side) (M n : ℕ) : Set P := {p | p.2.1.life=⊤ ∧ p.1.1.total s∈Ioo (-2) (avoid k) ∧
    -2<p.1.1.total s.opp ∧ p.1.2 n∈s.ray ∧ (M:ℝ) < |p.1.2 n|}
  let C (j n : ℕ) : Set P := {p | FarProbeTest k E j p.1.1 (p.1.2 n) (Curve.ofRaw (PathMeasurable.raw p.2.1)) p.2.2}
  have hW : Measurable (fun p : P=>p.1.1) := measurable_fst.fst
  have hX (n : ℕ) : Measurable (fun p : P=>p.1.2 n) := (measurable_pi_apply n).comp measurable_fst.snd
  have hV (s : Side) (M n : ℕ) : MeasurableSet (V s M n) := by
    exact ((PathMeasurable.measurable_life.comp measurable_snd.fst) (measurableSet_singleton ⊤)).inter
      (((measurable_total s).comp hW measurableSet_Ioo).inter
        ((measurableSet_lt measurable_const ((measurable_total s.opp).comp hW)).inter
          ((measurableSet_lt measurable_const ((hX n).const_mul s.sign)).inter
            (measurableSet_lt measurable_const (hX n).abs))))
  have hC (j n : ℕ) : MeasurableSet (C j n) :=
    (((hW.prodMk (hX n)).prodMk measurable_snd.snd).prodMk (PathMeasurable.measurable_path'.comp measurable_snd.fst))
      (measurableSet_farProbeTest k hE j)
  have he : {p : P | FarProbeFamily k E p.1.1 p.1.2 p.2.1 p.2.2}=
      ⋂ s : Side,⋂ j : ℕ,⋃ M : ℕ,⋂ n : ℕ,(V s M n)ᶜ∪C j n := by
    ext p
    simp [FarProbeFamily,V,C,imp_iff_not_or]
  rw [he]
  exact MeasurableSet.iInter fun s=>MeasurableSet.iInter fun j=>MeasurableSet.iUnion fun M=>
    MeasurableSet.iInter fun n=>(hV s M n).compl.union (hC j n)

end IGBlueprint.Lib.N62_4
