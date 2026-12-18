import IGBlueprint.Lib.N30_2EventLocalizedMean
import IGBlueprint.Lib.N30_2EnergyTestFamily
import IGBlueprint.Lib.N30_2CountableCutoffs
import IGBlueprint.Fields

/-! Two germ conditional means of fields with the proper centered
Gaussian law have a completed supported energy-valued difference on
each fixed cutoff event where their smooth interior noise is centered. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
open IGBlueprint InteractingSLE.Sobolev

namespace IGBlueprint.Lib.N30_2LocalizedDifference

open N30_2EventLocalizedMean N30_2EnergyTestFamily N30_2EnergyTesting N30_2MultiplierRiesz
open N30_2ExteriorCutoff N30_2CountableCutoffs N30_2BoundaryUniqueness N30_2CompletedMultiplier

/-- The difference of the two actual conditional means has completed
energy after exterior cutoff, on the event where the trace lies inside
the excluded compact set and smooth interior Dirichlet noise has zero
conditional expectation for each germ. -/
theorem ae_localized_difference {Ω : Type} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Window} (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) {h₁ h₂ M N : Ω → Fld U}
    (hh₁ : IsZeroBoundaryGFF U h₁ μ) (hh₂ : IsZeroBoundaryGFF U h₂ μ)
    {G J : MeasurableSpace Ω} (hG : G ≤ mΩ) (hJ : J ≤ mΩ)
    (hM : ∀ φ : Test U, (fun ω => M ω φ) =ᵐ[μ] condExp G μ (fun ω => h₁ ω φ))
    (hN : ∀ φ : Test U, (fun ω => N ω φ) =ᵐ[μ] condExp J μ (fun ω => h₂ ω φ))
    {K : Ω → Set ℂ} {q : Ω → ℂ → ℝ} (i : CutoffIdx) {s : Set Ω}
    (hinc : ∀ᵐ ω ∂μ.restrict s, K ω ⊆ interior (fixedCutoff i).F)
    (hrep : ∀ᵐ ω ∂μ.restrict s, Harmonic ((U : Set ℂ) \ K ω) (q ω) ∧
      Represents (M ω-N ω) ((U : Set ℂ) \ K ω) (q ω))
    (hz₁ : ∀ f : zsSub U, tsupport f.1 ⊆ (fixedCutoff i).Fᶜ →
      condExp G μ (fun ω => h₁ ω (cmTestOn f)) =ᵐ[μ.restrict s] 0)
    (hz₂ : ∀ f : zsSub U, tsupport f.1 ⊆ (fixedCutoff i).Fᶜ →
      condExp J μ (fun ω => h₂ ω (cmTestOn f)) =ᵐ[μ.restrict s] 0) :
    ∀ᵐ ω ∂μ.restrict s, ∃ v : supportedEnergy U (fixedCutoff i).Fᶜ,
      EnergyRep v.1 (fun z => (fixedCutoff i).ψ z*q ω z) := by
  letI := mΩ
  let c := fixedCutoff i
  let B : Window := ⟨c.Fᶜ,c.compact.isClosed.isOpen_compl⟩
  have hb (z : ℂ) : |c.ψ z| ≤ 1 := by rw [abs_of_nonneg (c.bounds z).1]; exact (c.bounds z).2
  obtain ⟨V₁,hV₁⟩ := exists_cutoff_condMean_on hh₁ hUne hU (B := B) c.smooth c.supported c.gradCompact zero_le_one hb hG hz₁
  obtain ⟨V₂,hV₂⟩ := exists_cutoff_condMean_on hh₂ hUne hU (B := B) c.smooth c.supported c.gradCompact zero_le_one hb hJ hz₂
  have ht₁ (j : ℕ × ℕ) : (fun ω => ⟪testVector (distGen U j),(V₁ ω).1⟫) =ᵐ[μ.restrict s]
      fun ω => M ω (cutoffTest c.ψ c.smooth (distGen U j)) :=
    (hV₁ _).trans (ae_restrict_of_ae (hM _).symm)
  have ht₂ (j : ℕ × ℕ) : (fun ω => ⟪testVector (distGen U j),(V₂ ω).1⟫) =ᵐ[μ.restrict s]
      fun ω => N ω (cutoffTest c.ψ c.smooth (distGen U j)) :=
    (hV₂ _).trans (ae_restrict_of_ae (hN _).symm)
  have hts₁ := ae_all_iff.2 ht₁
  have hts₂ := ae_all_iff.2 ht₂
  filter_upwards [hinc,hrep,hts₁,hts₂] with ω hi ⟨hh,hr⟩ h₁ h₂
  let c' := retargetCutoff c hi (subset_rfl : (ratUnion i.1.2 : Set ℂ) ⊆ ratUnion i.1.2)
  let v : supportedEnergy U c.Fᶜ := V₁ ω - V₂ ω
  refine ⟨v,energyRep_of_distGen hUne hU (continuousOn_exterior_mul hh c') (fun j => ?_)⟩
  have hsupp : tsupport (cutoffTest c.ψ c.smooth (distGen U j) : ℂ → ℝ) ⊆ (U : Set ℂ) \ K ω := by
    intro z hz
    refine ⟨(cutoffTest c.ψ c.smooth (distGen U j)).tsupport_subset hz,fun hzK => ?_⟩
    have hzψ : z ∈ tsupport c.ψ := tsupport_mul_subset_left hz
    exact (c.supported hzψ) (interior_subset (hi hzK))
  have he := hr (cutoffTest c.ψ c.smooth (distGen U j)) hsupp
  change ⟪testVector (distGen U j),(V₁ ω).1-(V₂ ω).1⟫ = _
  rw [inner_sub_right,h₁ j,h₂ j]
  change (M ω-N ω) (cutoffTest c.ψ c.smooth (distGen U j)) = _
  rw [he]
  congr 1
  funext z
  change q ω z*(c.ψ z*distGen U j z) = c.ψ z*q ω z*distGen U j z
  ring

end IGBlueprint.Lib.N30_2LocalizedDifference
