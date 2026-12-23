import IGBlueprint.Lib.N4_1PartsDefs
import IGBlueprint.Lib.N2_2Cond
import InteractingSLE.Spec.Coupling.Assembly11BProvider
import InteractingSLE.Spec.Coupling.ResampleProjBridge

/-! # Node 4.1, the stop kernel: a field on the space of a given evolution

IG I, Theorem 1.1, on a given probability space: for stages `X` with a good evolution on `(Ω, F, P)`
there is a law on `Ω × HField` whose first marginal is `P` and for which the second coordinate is
coupled with `X` as in IG I (`exists_coupling`). This is the proof of
`Coupling.exists_isOptionalHullCoupling_of_finiteFamilyProj` with the space and the filtration
kept. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N4_1Kernel

open IGBlueprint IGBlueprint.Lib.N4_1Parts
open InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito LQGMetric LQGMetric.MarkovZB
  InteractingSLE.LocalSets
open SupercriticalConformalCovariance.GM24 (smoothDist)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Stage} {β : ℝ≥0 → Ω → ℝ} {q : ℝ} {w : Word}

/-- **The IG I coupling on the space of a given evolution.** -/
theorem exists_coupling (hq : 0 < q) (hG : Good q w P F X β) :
    ∃ μ : Measure (Ω × HField), IsProbabilityMeasure μ ∧ μ.map Prod.fst = P ∧
      SignedCoupling q w μ (filtrationFst F HField) (fun p => X p.1) (fun t p => β t p.1)
        (fun p => p.2) := by
  have hP : IsProbabilityMeasure P := hG.evol.1
  have hE₀ := hG.evol.2
  have hc := measurable_coordVal hE₀
  have hE₁ := isIntegratedSLEEvolution_coordFiltration hE₀
  have hgen := IsAeGen.usualAugmentation (IsAeGen.usualAugmentation (P₀ := P)
    (isAeGen_coordFiltration (P₀ := P) hc))
  obtain ⟨α, μ, hαp, hμp, hμ1, hμ2, hαG, hfamS, hfamL⟩ :=
    exists_locCoupling_of_evolution hq hE₁ (measurable_coordMap hc) hgen
      (finiteFamilyProjStatement hq w.xL w.xR w.ρL w.ρR)
  set u₀ : ℂ → ℝ := Impl.forceExt q (weightWord w.ρL w.ρR) w.xL w.xR with hu₀def
  have hu₀ : IsBoundedHarmonicExtension (forceBoundaryData q w.ρL w.ρR w.xL w.xR)
      (forceJumpSet w.xL w.xR) u₀ :=
    Impl.isBoundedHarmonicExtension_forceExt q (weightWord w.ρL w.ρR) w.xL w.xR
  have hu₀c : ContinuousOn u₀ QuantumZipper.H := fun z hz =>
    (hu₀.1 z hz).1.continuousAt.continuousWithinAt
  have hEμ := IsIntegratedSLEEvolution.fst (X := HField) hμ1 hE₁
  have hZμ : IsZeroBoundaryGFF upperHalfPlaneOpens
      (fun p : Ω × HField => p.2 - smoothDist upperHalfPlaneOpens u₀) μ :=
    isZeroBoundaryGFF_sub_smoothDist measurable_snd hu₀c (isZBGFFProcess_comp_snd hμ2 (hαG u₀ hu₀))
  have hharm : IsHarmonicDistOn (smoothDist upperHalfPlaneOpens u₀) QuantumZipper.H :=
    isHarmonicDistOn_smoothDist_of hu₀
  have hC := isOptionalHullCoupling_of_isFamilySampled hEμ hq measurable_snd
      (fun u₀' hu₀' => isZBGFFProcess_comp_snd hμ2 (hαG u₀' hu₀')) hfamS (fun hX τ hτ hτζ => by
        have hl := isLocalSet_hull_of_isFamilyLocal hEμ hX hZμ (hfamL u₀ hu₀) hτ hτζ
        have hl' := IsLocalSet.add_dist hl hharm
        have e : (fun p : Ω × HField =>
            p.2 - smoothDist upperHalfPlaneOpens u₀ + smoothDist upperHalfPlaneOpens u₀) =
              fun p => p.2 := funext fun p => sub_add_cancel _ _
        rw [e] at hl'
        exact hl')
  refine ⟨μ, hμp, hμ1, hμp, ⟨IsIntegratedSLEEvolution.fst (X := HField) hμ1 hE₀, hC.2⟩, ?_⟩
  have h := hG.reg
  rw [← hμ1] at h
  exact (ae_of_ae_map measurable_fst.aemeasurable h).mono fun p hp => hp.2.1

end IGBlueprint.Lib.N4_1Kernel
