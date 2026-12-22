import IGBlueprint.Lib.N27_3ShoreIdentity
import IGBlueprint.Lib.N27_4GateReady
import IGBlueprint.Lib.N42_1GeomCarrier
import IGBlueprint.Lib.N6_2Parts
import IGBlueprint.Lib.N27_4_PocketLaw

/-! The receiver ray of node 27.3 on one full event: generated, injective through its
life, and with the graph path of the translated field as its path. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N27_3

open InteractingSLE InteractingSLE.Exist.Staged N2_3KK N42_1CanonRun N42_1GeomCarrier N42_1ForceCode N42_1RegularWord

/-- Every stage of the stage law carries the measurable geometry certificate. -/
theorem ae_stageLaw_good {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) :
    ∀ᵐ a ∂stageLaw k w, a ∈ {a : Stage | Good k (w, a)} := by
  refine N6_2Parts.ae_stageLaw_of (N6_2Parts.stageLaw_exists (show ordinary k from ⟨hk.1, hk.2.le⟩) hw)
    ((measurableSet_good k).preimage (measurable_const.prodMk measurable_id)) ?_
  intro e X hR
  have hI := N2_8.ae_inj_of_runs hk.1 hk.2 hw.1 hR
  obtain ⟨-, ⟨F, B, hP, hE⟩, hfg⟩ := hR
  obtain ⟨B', -, hBc, -, hBe⟩ := Sec2.Restart.exists_continuous_version hE.1
  filter_upwards [hI, hfg, hE.2.2.2.2, hBe] with ω hi hf hp hb
  have hr : N2_3.Regular w (X ω) :=
    ⟨hf.1, hf.2, hp.isForcePath.w_zero, hp.isForcePath.vL_zero, hp.isForcePath.vR_zero⟩
  have hp' : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR (X ω).W
      (fun i => (X ω).toDrive.left w i) (fun j => (X ω).toDrive.right w j)
      (fun t => B' t ω) (X ω).life := by
    rw [show (fun t => B' t ω) = (fun t => B t ω) from funext hb]
    exact hp
  exact ⟨code_of_regular hr, validCode_of_path hk.1 hr (hBc ω) hp',
    N2_8Transfer.mem_G8 hf.1 hf.2 hp.1 hi,
    pos_iff_ne_zero.2 fun h => hw.2 (hp.isForcePath.threshold_of_eq_zero h)⟩

/-- The certificate holds for the receiver stage of almost every field. -/
theorem ae_recStage_good {k : ℝ} (hk : flowing k) (g : GatePair) (hg : g.valid k) :
    ∀ᵐ h ∂g.steps.law, Good k (recWord k g, recStage k g h) ∧
      (recStage k g h).path = graphPath k (recWord k g) (startField k g.x g.α h) := by
  have hready : (recWord k g).ready := N27_4.freeAt_word_ready hk.1 hg.1 hg.2.2.1
  have hw : (recWord k g).ordered := hready.1
  have hgood : ∀ᵐ p ∂coupled k (recWord k g), Good k (recWord k g, p.1) := by
    have h1 := ae_stageLaw_good hk hready
    rw [← N15_6.coupled_fst hk.1 hw] at h1
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  have h1 : ∀ᵐ p ∂coupled k (recWord k g),
      Good k (recWord k g, N62_4.uniformStageGraph ((k, recWord k g), p.2)) := by
    filter_upwards [hgood, N62_4.uniformStageGraph_spec hk.1 hw] with p hp he
    rwa [he]
  have hm : Measurable fun f : HField => N62_4.uniformStageGraph ((k, recWord k g), f) :=
    N62_4.measurable_uniformStageGraph.comp (measurable_const.prodMk measurable_id)
  have h2 : ∀ᵐ f ∂(recWord k g).field k,
      Good k (recWord k g, N62_4.uniformStageGraph ((k, recWord k g), f)) := by
    have hS : MeasurableSet {f : HField |
        Good k (recWord k g, N62_4.uniformStageGraph ((k, recWord k g), f))} :=
      (measurableSet_good k).preimage (measurable_const.prodMk hm)
    rw [← N4_1.coupled_snd' hk.1 hw]
    exact (ae_map_iff measurable_snd.aemeasurable hS).2 h1
  have h2' : ∀ᵐ f ∂(recWord k g).field k,
      Good k (recWord k g, N62_4.uniformStageGraph ((k, recWord k g), f)) ∧
        (N62_4.uniformStageGraph ((k, recWord k g), f)).path = graphPath k (recWord k g) f :=
    h2.and (N27_4.ae_uniformStageGraph_path hk.1 hw)
  have hT : Measurable (InteractingSLE.Exist.flowField g.x (g.α * chi k)) :=
    InteractingSLE.Exist.measurable_flowField g.x _
  have h3 := N42_1WordField.word_flow_field_law hg.1 hk.1 g.x g.α
  change g.steps.law.map (InteractingSLE.Exist.flowField g.x (g.α * chi k)) =
    (recWord k g).field k at h3
  rw [← h3] at h2'
  filter_upwards [ae_of_ae_map hT.aemeasurable h2'] with h hh
  have e : startField k g.x g.α h = InteractingSLE.Exist.flowField g.x (g.α * chi k) h :=
    N42_1Translation.pullAdd_translate g.x (g.α * chi k) h
  unfold recStage
  rw [e]
  exact hh

end IGBlueprint.Lib.N27_3
