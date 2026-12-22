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
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N42_1GeomCarrier
import IGBlueprint.Lib.N42_1AdvanceMix
import IGBlueprint.Lib.N42_1TurnField

/-! A live turn launched from a record whose stored field has the word
law after the last angle samples a regular stage: its trace generates,
its driver is continuous and starts at zero, and its life is positive. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N40_1

theorem TurnSample {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsFiniteMeasure Q] (k θ : ℝ)
    (hk : flowing k) (d : Ω → SwitchState)
    (hg : Given Q (fun x => ((d x).record,(d x).w,(d x).last))
      (fun x => shift (d x).h ((d x).last * chi k)) (fun y => y.2.1.field k)) :
    ∀ᵐ x ∂Q, (d x).runs k θ →
      let a := (d x).strand k θ
      a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ 0 < a.life := by
  obtain ⟨κ,hκ,hKe,hpair⟩ := N1_1.map_pair_eq_compProd hg
  letI := hκ
  let δ : SwitchRecord × Word × ℝ → ℝ := fun y => (θ-y.2.2)*chi k/lam k
  let W : SwitchRecord × Word × ℝ → Word := fun y =>
    ⟨(0,-δ y)::y.2.1.left,(0,δ y)::y.2.1.right⟩
  have hδ : Measurable δ :=
    ((measurable_const.sub measurable_snd.snd).mul_const (chi k)).div_const (lam k)
  have hW : Measurable W :=
    N42_1WordReads.measurable_add_zero_labels.comp (hδ.prodMk measurable_snd.fst)
  have hready : MeasurableSet {w : Word | w.ready} := by
    have he : {w : Word | w.ready} = {w : Word | w.ordered} ∩ {w | N42_1EventRead.ready w} := by
      ext w
      exact ⟨fun h => ⟨h.1,(N42_1EventRead.ready_eq h.1).2 h⟩,
        fun h => (N42_1EventRead.ready_eq h.1).1 h.2⟩
    rw [he]
    exact N42_1AdvanceMix.measurableSet_word_ordered.inter N42_1EventRead.measurableSet_ready
  let g' : (SwitchRecord × Word × ℝ) × HField → HField := fun p =>
    shift p.2 ((θ-p.1.2.2)*chi k)
  have hg' : Measurable g' := by
    have h := N25_2.measurable_shiftMap.comp (measurable_snd.prodMk
      (((measurable_const.sub measurable_fst.snd.snd).mul_const (chi k)) :
        Measurable fun p : (SwitchRecord × Word × ℝ) × HField => (θ-p.1.2.2)*chi k))
    exact h
  let V : (SwitchRecord × Word × ℝ) × HField → Word × Stage := fun p =>
    (W p.1,sampleStage (k,W p.1,g' p))
  have hV : Measurable V := by
    have hin : Measurable fun p : (SwitchRecord × Word × ℝ) × HField => (k,W p.1,g' p) :=
      measurable_const.prodMk ((hW.comp measurable_fst).prodMk hg')
    exact (hW.comp measurable_fst).prodMk
      (Measurable.comp (g := sampleStage) N42_1Sampler.sampler_sampleStage.1 hin)
  let E : Set ((SwitchRecord × Word × ℝ) × HField) :=
    {p | (W p.1).ready → N42_1GeomCarrier.Good k (V p)}
  have hE : MeasurableSet E := by
    have he : E = ((fun p => W p.1) ⁻¹' {w : Word | w.ready})ᶜ ∪
        V ⁻¹' {q | N42_1GeomCarrier.Good k q} := by
      ext p
      simp only [E,mem_setOf_eq,mem_union,mem_compl_iff,mem_preimage]
      exact imp_iff_not_or
    rw [he]
    exact ((hW.comp measurable_fst) hready).compl.union
      (hV (N42_1GeomCarrier.measurableSet_good k))
  have hae : ∀ᵐ p ∂(Q.map (fun x => ((d x).record,(d x).w,(d x).last))) ⊗ₘ κ, p ∈ E := by
    apply (Measure.ae_compProd_iff hE).2
    filter_upwards [hKe] with y hy
    rw [hy]
    by_cases hr : (W y).ready
    · have hf : (W y).field k = (y.2.1.field k).map (fun h => shift h ((θ-y.2.2)*chi k)) :=
        N42_1TurnField.field_turn hk.1 y.2.1 y.2.2 θ
      have hs := N42_1GeomCarrier.ae_sample_good hk hr
      rw [hf] at hs
      exact (ae_of_ae_map (N25_2.measurable_add_fld _).aemeasurable hs).mono
        fun g hg _ => hg
    · exact ae_of_all _ fun g h => absurd h hr
  rw [←hpair] at hae
  filter_upwards [ae_of_ae_map (hg.1.prodMk hg.2.1) hae] with x hx hrun
  have hg'x : g' (((d x).record,(d x).w,(d x).last),shift (d x).h ((d x).last*chi k)) =
      shift (d x).h (θ*chi k) := by
    change shift (shift (d x).h ((d x).last*chi k)) ((θ-(d x).last)*chi k) = _
    rw [N21_2.shift_shift_window]
    congr 1
    ring
  have hgood := hx hrun.2
  have hVx : V (((d x).record,(d x).w,(d x).last),shift (d x).h ((d x).last*chi k)) =
      ((d x).turn k θ,(d x).strand k θ) := by
    unfold V
    rw [hg'x]
    rfl
  rw [hVx] at hgood
  obtain ⟨hreg,hlife,-⟩ := N42_1GeomCarrier.good_spec hgood
  exact ⟨hreg.2.1,hreg.1.1,hreg.2.2.1,hlife⟩

end IGBlueprint.Lib.N40_1
