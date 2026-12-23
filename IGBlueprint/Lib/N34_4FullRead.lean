import IGBlueprint.Lib.N34_4FullField
import IGBlueprint.Lib.N34_4PocketNoise
import IGBlueprint.Lib.N34_4FullLaw

/-!
# Node 34.4: `full_measurable` up to the transit of the chord

The measurable version of the reading in the full lens, once the transit of the second ray has
a measurable version: the first clause is `full_lens_law` and the field is `full_field_law`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N34_3

variable {Ω : Type} [MeasurableSpace Ω]

theorem full_measurable_of_transit (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField)
    (L R : Ω → Ray) (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Sample k P z h L R H γ)
    (h29_7 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ →
      θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      let X := fun x => γ x 0
      let A := fun x => (X x).ground
      Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
      (∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (A x) ((X x).companion (γ x 1))) ∧
      Conditional P A (fun x => (X x).groundField p (h x)) (LensFields p (θ 0) (θ 1)))
    (h29_8 : ∀ {Ω : Type} [MeasurableSpace Ω] (k α β : ℝ) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (γ : Ω → Fin 2 → Ray),
      flowing k → -chi k < α → 0 ≤ θ 0 → θ 0 < θ 1 →
      θ 1 < (Seed.flow k α β).r/chi k →
      ∀ h, conicPair (Seed.flow k α β) P θ h γ →
        Conditional P (fun x => (γ x 0).ground)
          (fun x => ((γ x 0).companion (γ x 1), (γ x 0).groundField (Seed.flow k α β) (h x)))
          (LensGraphs (Seed.flow k α β) (θ 0) (θ 1)))
    (T : Ray × Ray → Curve) (hT : Measurable T)
    (hTe : ∀ᵐ t ∂P.map (triple k γ H),
      T (t.1, t.2.1) = (fullLens k t.1).transit (fp k) (3*π/2) t.2.1) :
    (∀ᵐ a ∂P.map (rayA γ), (fullLens k a).based (fp k) (π/2) a ∧ (fullLens k a).scaled) ∧
      ∃ Φ, Read P k (fullLens k) γ H Φ := by
  have h1 := full_lens_law k P z h L R H γ S h29_7
  obtain ⟨G, Ψ, -, hΨm, hae⟩ := full_field_law k P z h L R H γ S h29_7 h1
  refine ⟨h1.mono fun a ha => ha.2, fun t => (T (t.1, t.2.1), Ψ (t.1, t.2.2)), ?_, ?_⟩
  · exact (hT.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (hΨm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hm : AEMeasurable (triple k γ H) P :=
    triple_aemeasurable k P H γ (Parameters k S.hk S.hu).1 S.hc h29_8
  have hfirst : ∀ᵐ t ∂P.map (triple k γ H),
      ∀ s : PlaneField, Ψ (t.1, s) = (fullLens k t.1).field (fp k) (3*π/2) s := by
    have e : (P.map (triple k γ H)).map Prod.fst = P.map (rayA γ) :=
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hm
    refine ae_of_ae_map (p := fun a => ∀ s : PlaneField,
      Ψ (a, s) = (fullLens k a).field (fp k) (3*π/2) s) measurable_fst.aemeasurable ?_
    rw [e]
    exact hae.mono fun a ha => ha.2
  filter_upwards [hTe, hfirst] with t ht hf
  exact Prod.ext ht (hf t.2.2)

end IGBlueprint.Lib.N34_4

end
