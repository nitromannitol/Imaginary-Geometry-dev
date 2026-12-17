import IGBlueprint.Lib.N4_5StageFacts
import IGBlueprint.Lib.N4_5MeanObserveCorrect
import IGBlueprint.Lib.N4_5ZX

/-! The common mean of the eligible pockets is a Borel observation of the directed chord.
For legal words, the support event provided by C3 then proves the conditional pocket field law. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_5ObservableMean

open IGBlueprint IGBlueprint.Lib.N4_5ZR IGBlueprint.Lib.N4_5J
open IGBlueprint.Lib.N4_5K IGBlueprint.Lib.N4_5MeanObserve

/-- The full analytic stage facts and the equality of its path with the observed chord hold
almost surely for a Borel reader of the stage. -/
theorem exists_stage_reader {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready) :
    ∃ G : Curve → Stage, Measurable G ∧ (chordal k w).map G = stageLaw k w ∧
      ∀ᵐ c ∂chordal k w, (G c).path = c ∧ (G c).toDrive.frozen w ∧ (G c).generated ∧
        N2_8.SimpleStage (G c) ∧ (G c).W 0 = 0 ∧ (G c).toDrive.transports w ∧
        (w.legal → (G c).life = ⊤) := by
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hSC⟩, hfg⟩, -, hlaw⟩ : IsCoupledLaw k w (coupled k w) :=
    Classical.epsilon_spec (n2_3.1 k hk.1 w hw.1).1.exists
  obtain ⟨G, hGm, hG⟩ := N4_5EndChord.exists_stage_of_chord hk hw hSC hXm hfg
  have hXlaw := N4_5ZN.map_stageLaw hk.1 hw.1 hSC hXm hfg
  have hpm : AEMeasurable Stage.path (e.law.map X) := by
    rw [hXlaw]
    exact PathMeasurable.aemeasurable_path hk.1 hw.1
  have hchord : (chordal k w) = e.law.map (Stage.path ∘ X) := by
    unfold chordal
    rw [← hXlaw, AEMeasurable.map_map_of_aemeasurable hpm hXm.aemeasurable]
  have hz := hpm.comp_aemeasurable hXm.aemeasurable
  have hmap : (chordal k w).map G = stageLaw k w := by
    rw [hchord, AEMeasurable.map_map_of_aemeasurable hGm.aemeasurable hz, ← hXlaw]
    exact Measure.map_congr (show X =ᵐ[e.law] G ∘ Stage.path ∘ X from hG).symm
  have hF := N4_5StageFacts.ae_stageFacts hk hw hSC hXm hfg
  have hFc := ae_of_ae_map hGm.aemeasurable (hmap.symm ▸ hF)
  have hpath : ∀ᵐ c ∂chordal k w, Curve.ofRaw (PathMeasurable.raw (G c)) = c := by
    rw [hchord]
    refine (ae_map_iff hz (measurableSet_eq_fun (PathMeasurable.measurable_path'.comp hGm)
      measurable_id)).2 ?_
    filter_upwards [hG, hfg] with ω he hf
    change Curve.ofRaw (PathMeasurable.raw (G (X ω).path)) = (X ω).path
    rw [← he, PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hf.2)]
  refine ⟨G, hGm, hmap, ?_⟩
  filter_upwards [hFc, hpath] with c hc hp
  exact ⟨(PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hc.2.1)).trans hp, hc⟩

/-- There is a jointly measurable common mean giving the point mean on every eligible pocket
almost surely for every ready word, and every fixed test pairing is measurable. -/
theorem exists_observable_mean {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready) :
    ∃ M : Curve → ℂ → ℝ, Measurable (fun p : ℂ × Curve => M p.2 p.1) ∧
      (∀ᵐ c ∂(paired k w).map Prod.fst, LocallyIntegrableOn (M c) (Vs w c) ∧
        ∀ p : Pocket, p.eligible w c → PointMean k w p (M c)) ∧
      ∀ Φ : HTest, Measurable fun c => ∫ z, M c z * Φ z := by
  obtain ⟨G, hGm, hmap, hG⟩ := exists_stage_reader hk hw
  let M := fun c z => meanObs k w (z, G c)
  have hm : Measurable (fun p : ℂ × Curve => M p.2 p.1) :=
    (measurable_meanObs k w).comp (measurable_fst.prodMk (hGm.comp measurable_snd))
  refine ⟨M, hm, ?_, fun Φ => InteractingSLE.Coupling.measurable_integral_param (hm.mul
    (Φ.continuous.measurable.comp measurable_fst))⟩
  rw [N4_5ZT.paired_fst hk.1 hw.1]
  filter_upwards [hG] with c hc
  obtain ⟨hpath, hf, hg, hs, hW0, htr, hl⟩ := hc
  have hF (p : Pocket) (hp : p.eligible w (G c).path) :=
    N4_5ZL.frozen_eligible k w hg hf hs hW0 htr hl hp
  have hs := N4_5MeanObserveCorrect.meanObs_spec hg hf hs htr hl hF
  rw [hpath] at hs
  exact hs

/-- The conditional field clause of Section 4.5 for a legal word. -/
theorem C2_legal {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready) (hl : w.legal) :
    Conditional (paired k w) Prod.fst Prod.snd (PocketFields k w) := by
  obtain ⟨M, -, hM, hm⟩ := exists_observable_mean hk hw
  exact N4_5ZX.C2_legal_of_observable_mean hk hw hl M hM (fun s j => hm (ψt s j))

end IGBlueprint.Lib.N4_5ObservableMean
