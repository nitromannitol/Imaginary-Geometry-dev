import IGBlueprint.Lib.N62_8FinSt
import IGBlueprint.Lib.N42_1FinSampler
import IGBlueprint.Lib.N51_3FinMea

/-!
# Node 66.1, `ReadStep`: samples whose curve is the path of a good stage

`exists_stage_carrier`: for a Borel set `E` of stages of full measure there is a carrier of samples `(w, c, g)` in which `c` is the path of a stage `X` with
`(w, X, g) ∈ E`. The stage is read from the field (`sampleStage`, node 42.1), so no theorem on images of Borel sets is needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample Carrier CoreSet measurableSet_coreSet ae_coreSet core_facts)

theorem exists_stage_carrier {k : ℝ} (hk : flowing k) {E : Set (Word × (Stage × HField))} (hE : MeasurableSet E)
    (hf : ∀ w : Word, w.ready → ∀ᵐ p ∂coupled k w, (w, p) ∈ E) {S : Set Sample} (hS : Carrier k S) :
    ∃ C : Set Sample, C ⊆ S ∧ Carrier k C ∧ ∀ p ∈ C, ∃ X : Stage, X.path = p.2.1 ∧ (p.1, (X, p.2.2)) ∈ E := by
  let T : Sample → Stage := fun p => sampleStage (k, p.1, p.2.2)
  have hT : Measurable T := N42_1Fin.sampler.1.comp (measurable_const.prodMk (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hm1 : Measurable fun p : Sample => (p.1, T p) := measurable_fst.prodMk hT
  have hm2 : Measurable fun p : Sample => (p.1, (T p, p.2.2)) := measurable_fst.prodMk (hT.prodMk (measurable_snd.comp measurable_snd))
  have hm3 : Measurable fun p : Sample => Curve.ofRaw (PathMeasurable.raw (T p)) := PathMeasurable.measurable_path'.comp hT
  have hc : MeasurableSet {p : Sample | (p.1, T p) ∈ CoreSet ∧ (p.1, (T p, p.2.2)) ∈ E ∧ Curve.ofRaw (PathMeasurable.raw (T p)) = p.2.1} :=
    (hm1 measurableSet_coreSet).inter ((hm2 hE).inter (measurableSet_eq_fun hm3 (measurable_fst.comp measurable_snd)))
  have key : ∀ X : Stage, ∀ v : Word, (v, X) ∈ CoreSet → Curve.ofRaw (PathMeasurable.raw X) = X.path := fun X v h =>
    (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated (core_facts h).2.1.gen)).symm
  refine ⟨S ∩ {p | (p.1, T p) ∈ CoreSet ∧ (p.1, (T p, p.2.2)) ∈ E ∧ Curve.ofRaw (PathMeasurable.raw (T p)) = p.2.1}, inter_subset_left,
    ⟨hS.1.inter hc, fun p hp => hS.2.1 p hp.1, fun w hw => (hS.2.2 w hw).and ?_⟩, ?_⟩
  · have hc' : MeasurableSet {x : Curve × HField | ((w, x) : Sample) ∈ {p : Sample | (p.1, T p) ∈ CoreSet ∧ (p.1, (T p, p.2.2)) ∈ E ∧
        Curve.ofRaw (PathMeasurable.raw (T p)) = p.2.1}} := hc.preimage measurable_prodMk_left
    unfold paired
    refine (ae_map_iff (N4_1.aemeasurable_pathPair hk.1 hw.1) hc').2 ?_
    have h1 : ∀ᵐ p ∂coupled k w, (w, p.1) ∈ CoreSet := by
      refine ae_of_ae_map (f := Prod.fst) (p := fun a => (w, a) ∈ CoreSet) measurable_fst.aemeasurable ?_
      rw [N15_6.coupled_fst hk.1 hw.1]
      exact ae_coreSet hk hw
    filter_upwards [h1, hf w hw, N42_1Fin.sampler.2 k ⟨hk.1, by have := hk.2; linarith⟩ w hw] with p h1 h2 h3
    show (w, sampleStage (k, w, p.2)) ∈ CoreSet ∧ (w, (sampleStage (k, w, p.2), p.2)) ∈ E ∧
      Curve.ofRaw (PathMeasurable.raw (sampleStage (k, w, p.2))) = p.1.path
    rw [h3]
    exact ⟨h1, h2, key _ _ h1⟩
  · rintro p ⟨-, h1, h2, h3⟩
    exact ⟨T p, (key _ _ h1).symm.trans h3, h2⟩

end IGBlueprint.Lib.N66_1Fin
