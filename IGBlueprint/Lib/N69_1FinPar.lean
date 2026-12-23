import IGBlueprint.Lib.N69_1FinEmb
import IGBlueprint.Lib.N69_1FinDns
import IGBlueprint.Lib.N69_3FinRdL
import IGBlueprint.Lib.N43_3FinChoHit

/-!
# Node 69.1: the programs in a random chart

`ways`: for a measurable family of charts and an independent critical field all programs are good, and their paths are measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_3Fin (planOf after)
open IGBlueprint.Lib.N42_3Fin (hK_dual chord)
open IGBlueprint.Lib.N69_3Fin (RdmL Charts planR planR_valid after_planR enc measurable_enc Able)

attribute [-instance] curveTopology

variable {K : ℝ} {D : HitBook} {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {F : Y → SphereMap} {ν : Measure Y}
  {P : Measure HField} {s : HField → Y × HField} {κ : Y → Measure HField} {q : HitProgram}

abbrev Jw (K : ℝ) : Measure HField := (criticalPair K).field K

theorem able_of (hq : q ∈ Pool) : Able q := Or.inl ⟨hq.1.1, fun θ h => (hq.1.2 θ h).1⟩


omit [Nonempty Y] in
theorem rnd (hK : 4 < K) [IsFiniteMeasure ν] (h : Sample ν (Jw K) P s κ) :
    RdmL P (dual K) (fun g => (s g).1) κ (fun _ => tb K) (fun g => centeredOut (dual K) (s g).2) (fun g => [enc (s g).1]) := by
  have hm : Measurable (centeredOut (dual K)) := N56_9Fin.meas_out _
  refine ⟨⟨h.given, Eventually.of_forall fun _ => N47_2Fin.tipSteps_valid _ _, aemeasurable_const, (hm.comp (measurable_snd.comp h.meas)).aemeasurable,
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl, Eventually.of_forall fun g => ⟨?_, ?_⟩⟩, ?_, Eventually.of_forall fun g => ?_⟩
  · exact (hm.comp (measurable_snd.comp h.meas)).aemeasurable
  · have h1 := (h.fib (s g).1).1.2
    show Measure.map (fun g => centeredOut (dual K) (s g).2) _ = _
    have h2 : Measure.map (centeredOut (dual K)) (Measure.map (fun g => (s g).2) (κ (s g).1)) = Measure.map (fun g => centeredOut (dual K) (s g).2) (κ (s g).1) :=
      Measure.map_map hm (show Measurable fun g => (s g).2 from measurable_snd.comp h.meas)
    rw [← h2, h1, tb_law hK]
    exact (N47_2Fin.Pie.out_law K (criticalPair K)).2
  · exact ((N42_1Fin.measurable_cons (measurable_enc (Y := Y)) N42_1Fin.measurable_nil).comp (measurable_fst.comp h.meas)).aemeasurable
  · filter_upwards [(h.fib (s g).1).2] with g' h1
    rw [h1]

theorem ways_at (hK : 4 < K) [IsFiniteMeasure ν] (h : Sample ν (Jw K) P s κ) (hF : Charts F) (hC : ∀ᵐ y ∂ν, Chart (F y)) :
    (∀ᵐ g ∂P, ∀ q ∈ Pool, Prg K (planOf q D (F (s g).1)) (centeredOut (dual K) (s g).2)) ∧
      ∀ q ∈ Pool, AEMeasurable (fun g => wayG D K (F (s g).1) q (s g).2) P := by
  have := h.fin
  have hR := rnd hK h
  have hk := hK_dual hK
  have hper : ∀ q ∈ Pool, ∀ᵐ g ∂P, (tb K).permits (dual K) (planR q D F) := fun q hq => Eventually.of_forall fun g =>
    two_permits hK (tb_two hK) fun i hi => by
      obtain ⟨j, hj, rfl⟩ := N69_3Fin.mem_planR hi
      refine rat_abs (hq.1.2 _ ?_)
      rw [List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
  have h1 : ∀ᵐ g ∂P, ∀ q ∈ Pool, Prg K (planOf q D (F (s g).1)) (centeredOut (dual K) (s g).2) := by
    refine (ae_ball_iff countable_pool).2 fun q hq => ?_
    filter_upwards [hR.path hk (planR_valid (D := D) hF (able_of hq)) (hper q hq)] with g a1
    rw [after_planR] at a1
    exact ⟨plan_abs hq, a1⟩
  have := N7_1F.isProb_word K (criticalPair K)
  have hC' : ∀ᵐ g ∂P, Chart (F (s g).1) := by
    have h2 : ∀ᵐ p ∂ν.prod (Jw K), Chart (F p.1) := Measure.quasiMeasurePreserving_fst.ae hC
    rw [← h.law] at h2
    exact ae_of_ae_map h.meas.aemeasurable h2
  refine ⟨h1, fun q hq => (hR.walk hk (planR_valid (D := D) hF (able_of hq)) (hper q hq)).congr ?_⟩
  filter_upwards [h1, hC'] with g a1 a2
  have a3 := a1 q hq
  obtain ⟨N, b1, b2, -⟩ := run_at hK a2 a3
  rw [after_planR, result_eq hk (ang_pi a3.ang) a3.path]
  unfold wayG
  rw [b1]
  rcases le_total N (bound (tb K) (planOf q D (F (s g).1))) with h3 | h3
  · rw [show sg K (planOf q D (F (s g).1)) (centeredOut (dual K) (s g).2) N = _ from (atStage_ended h3 b2).symm]
  · rw [show sg K (planOf q D (F (s g).1)) (centeredOut (dual K) (s g).2) N = _ from
      atStage_ended h3 (ended_bound hk (ang_pi a3.ang) a3.path)]

/-- **The programs in a random chart.** -/
theorem ways (hK : 4 < K) (ν : Measure Y) [IsFiniteMeasure ν] (hF : Charts F) (hC : ∀ᵐ y ∂ν, Chart (F y)) :
    (∀ᵐ p ∂ν.prod (Jw K), ∀ q ∈ Pool, Prg K (planOf q D (F p.1)) (centeredOut (dual K) p.2)) ∧
      ∀ q ∈ Pool, AEMeasurable (fun p : Y × HField => wayG D K (F p.1) q p.2) (ν.prod (Jw K)) := by
  have := N7_1F.isProb_word K (criticalPair K)
  obtain ⟨P, s, κ, h⟩ := exists_sample ν (Jw K)
  obtain ⟨e, he, hse⟩ := h.up
  obtain ⟨h1, h2⟩ := ways_at (D := D) hK h hF hC
  refine ⟨(he.quasiMeasurePreserving.ae h1).mono fun p a q hq => ?_, fun q hq => ?_⟩
  · have := a q hq
    rwa [hse] at this
  · have := (h2 q hq).comp_quasiMeasurePreserving he.quasiMeasurePreserving
    simpa only [Function.comp_def, hse] using this

end IGBlueprint.Lib.N69_1Fin
