import IGBlueprint.Lib.N34_4FullTransit
import IGBlueprint.Lib.N34_4TransitRead
import IGBlueprint.Lib.N34_4ConicStandard
import IGBlueprint.Lib.N34_4ConicContinuous
import IGBlueprint.Lib.N34_4_MarkLaw

/-!
# Node 34.4: `full_measurable`

The full lens of the first ray is based and scaled for the law of that ray, and the chord and
the second ray's field are read measurably in it.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N34_3

variable {Ω : Type} [MeasurableSpace Ω]

theorem full_measurable (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Sample k P z h L R H γ)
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
          (LensGraphs (Seed.flow k α β) (θ 0) (θ 1))) :
    (∀ᵐ a ∂P.map (rayA γ), (fullLens k a).based (fp k) (π/2) a ∧ (fullLens k a).scaled) ∧
      ∃ Φ, Read P k (fullLens k) γ H Φ :=
  full_measurable_of_pieces k P z h L R H γ S h29_7 h29_8
    (fun p P θ h γ hp hk hg hd hb i => transit_read p P θ h γ hp hk hg hd hb i)
    (fun p P θ h γ hp hk hg => conic_standard p P θ h γ hp hk hg)
    goodRays goodRays_measurable goodRays_standard
    (fun p P θ h γ hp hk hg => conic_continuous p P θ h γ hp hk hg)
    (fun μ _ g hg ι hι hr Q hQ => ae_map_standard μ g hg ι hι hr Q hQ)

end IGBlueprint.Lib.N34_4

end
