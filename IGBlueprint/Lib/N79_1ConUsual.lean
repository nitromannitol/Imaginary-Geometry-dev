import IGBlueprint.Lib.N79_1Edges
import IGBlueprint.Lib.N62_4RestartTest
import IGBlueprint.Lib.N62_4ForceCarrier
import IGBlueprint.Lib.N7_2FinLife
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N37_3Stage
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N4_6Gen

/-!
# Usual samples behind a half-plane field (node 79.1)

For a legal word almost every field of the word carries a stage with all the properties used by the
launch and extension lemmas, whose path is the line of the field.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open QuantumZipper InteractingSLE

namespace IGBlueprint.Lib.N79_1

/-- A stage all of whose side conditions hold, together with its field. -/
structure Usual (k : ℝ) (w : Word) (C : Set (Word × (Curve × HField))) (a : Stage) (g : HField) : Prop where
  gen : a.generated
  cont : Continuous a.W
  zero : a.W 0 = 0
  top : a.life = ⊤
  stage : N2_8.SimpleStage a
  simple : a.path.Simple
  restart : (w,(a,g)) ∈ N62_4.restartCarrier k C
  force : (w,a) ∈ N62_4.forceCarrier
  line : graphPath k w g = a.path

theorem ae_usual {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) (hl : w.legal)
    {C : Set (Word × (Curve × HField))} (hC : MeasurableSet C)
    (hfull : ∀ u : Word, u.ready → ∀ᵐ z ∂paired k u, (u,z) ∈ C) :
    ∀ᵐ g ∂w.field k, ∃ a : Stage, Usual k w C a g := by
  have ho : ordinary k := ⟨hk.1, hk.2.le⟩
  have h1 : ∀ᵐ p ∂coupled k w, p.1.generated ∧ N2_8.SimpleStage p.1 ∧ p.1.W 0 = 0 ∧ p.1.life = ⊤ := by
    have h := N7_2Fin.ae_facts ho hw
    rw [← N15_6.coupled_fst hk.1 hw.1] at h
    exact (ae_of_ae_map measurable_fst.aemeasurable h).mono fun p hp =>
      ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2 hl⟩
  have h2 : ∀ᵐ p ∂coupled k w, Continuous p.1.W :=
    (N4_6Gen.ae_gen_of_coupled (N37_3.coupled_spec hk.1 hw.1)).mono fun p hp => hp.1.1.1
  have h3 : ∀ᵐ p ∂coupled k w, graphPath k w p.2 = p.1.path :=
    ae_of_ae_map (N37_3.aemeasurable_pathPair hk.1 hw.1) (N15_6.fieldGraph_graphPath hk.1 hw.1).2
  have h4 := N62_4.ae_restartCarrier hk.1 hw.1 hC hfull
  have h5 := N62_4.ae_forceCarrier hk.1 hw.1
  have h : ∀ᵐ p ∂coupled k w, Usual k w C p.1 p.2 := by
    filter_upwards [h1, h2, h3, h4, h5] with p h1 h2 h3 h4 h5
    exact ⟨h1.1, h2, h1.2.2.1, h1.2.2.2, h1.2.1, (N4_5I.path_good h1.1 h1.2.1 h1.2.2.2).1, h4, h5, h3⟩
  obtain ⟨-, f, hf, he⟩ := N37_3Stage.recovers_stage hk.1 hw.1
  have hm : Measurable fun g : HField => (f g, g) := hf.prodMk measurable_id
  have h6 : (w.field k).map (fun g => (f g, g)) = coupled k w := by
    rw [← N37_3.coupled_snd hk.1 hw.1, Measure.map_map hm measurable_snd]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [he] with p hp
    exact Prod.ext hp rfl
  rw [← h6] at h
  exact (ae_of_ae_map hm.aemeasurable h).mono fun g hg => ⟨f g, hg⟩

/-- The same for the field of steps read at the root `x`. -/
theorem ae_usual_steps {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) (x θ : ℝ)
    (hw : (b.word k x θ).ready) (hl : (b.word k x θ).legal)
    {C : Set (Word × (Curve × HField))} (hC : MeasurableSet C)
    (hfull : ∀ u : Word, u.ready → ∀ᵐ z ∂paired k u, (u,z) ∈ C) :
    ∀ᵐ h ∂b.law, ∃ a : Stage,
      Usual k (b.word k x θ) C a (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h) ∧
      b.line k x θ h = a.path.map (translate x) := by
  have hm := N42_1WordField.steps_mean_spec hb
  have hB : IsGFFWithBoundaryData b.law id b.value b.changes :=
    N42_1WordField.gffLaw_boundary b.changes.finite_toSet hm
  have hmi : LocallyIntegrableOn b.mean (points hWin) :=
    ContinuousOn.locallyIntegrableOn
      (fun z hz => (hm.1 z hz).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  have : IsProbabilityMeasure b.law :=
    N25_2.isProbabilityMeasure_gffLaw
      (LQGMetric.zbAdmissible_of_subset_H (U := hWin) subset_rfl) hmi
  obtain ⟨η, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := x) (θ := θ) hB
  obtain ⟨h', hT, -, hP⟩ := N5_2Fin.flow_path hk.1 hF
    (A := fun ω => completedTrace (η ω) (ζ ω)) (Eventually.of_forall fun _ => rfl)
  have hh' : h' = fun g => pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) g :=
    funext fun g => N5_2.translate_eq_pullAdd (hT g)
  have hA : AEMeasurable h' b.law := measurable_snd.aemeasurable.comp_aemeasurable hP.1
  have hlaw : b.law.map h' = (b.word k x θ).field k := by
    rw [← N37_3.paired_snd hk.1 (N5_2.word_ordered b k x θ), ← hP.2,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hP.1]
    rfl
  have h1 := ae_usual hk hw hl hC hfull
  rw [← hlaw] at h1
  filter_upwards [ae_of_ae_map hA h1] with g hg
  obtain ⟨a, ha⟩ := hg
  rw [hh'] at ha
  refine ⟨a, ha, ?_⟩
  change (graphPath k (b.word k x θ) _).map (translate x) = _
  rw [ha.line]


end IGBlueprint.Lib.N79_1
