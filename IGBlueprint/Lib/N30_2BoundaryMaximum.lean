import IGBlueprint.Lib.N30_2EnergyHarmonic
import IGBlueprint.Lib.N30_2TruncRepresentation
import IGBlueprint.Lib.N30_2PositiveCut
import IGBlueprint.Lib.N30_2BoundaryGaussian

/-! The positive-part energy argument at the original boundary. A
localized harmonic representative cannot have a positive excursion
whose smooth positive part lies in the neighborhood where the original
energy vector is harmonic. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.Lib.N30_2BoundaryMaximum

open N30_2EnergyTesting N30_2EnergyHarmonic N30_2TruncRepresentation N30_2CompletedMultiplier
open N30_2PositiveCut N30_2BoundaryGaussian

/-- A positive excursion above a prescribed strictly positive level
vanishes when it is supported in the harmonic neighborhood. The
argument tests actual completed Dirichlet energy and uses no regularity
assumption on the original domain boundary. -/
theorem le_level_of_harmonic_cutoff {U B : TopologicalSpace.Opens ℂ} (hUne : (U : Set ℂ).Nonempty)
    (hU : ZBAdmissible U) {F : Set ℂ} (v : supportedEnergy U F) {q : ℂ → ℝ} (hq : ContinuousOn q U)
    (hr : EnergyRep v.1 q) (hh : InnerProductSpace.HarmonicOnNhd q ((U : Set ℂ) ∩ B))
    {θ : ℂ → ℝ} (hθ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ) (hθB : tsupport θ ⊆ B)
    (hθgrad : HasCompactSupport (fderiv ℝ θ)) {P : ℝ} (hP : 0 ≤ P) (hvalθ : ∀ z, |θ z| ≤ P)
    {a : ℝ} (ha : 0 < a) (hone : ∀ z ∈ U, a < q z → θ z = 1) : ∀ z ∈ U, q z ≤ a := by
  obtain ⟨η,hη,hη0,hL,hd,hzero⟩ := exists_positive_cut a ha
  obtain ⟨w,hb,hw⟩ := exists_trunc_rep hUne hU v hq hr hη hη0 hL hd
  have hθw : EnergyRep (mulGrad U θ hθ w.1) (η ∘ q) := by
    apply N30_2EnergyHarmonic.EnergyRep.congr (energyRep_mulGrad hUne hU hθ hθgrad hP hvalθ hw)
    intro z hz
    by_cases hlt : a < q z
    · change θ z*η (q z) = η (q z)
      rw [hone z hz hlt,one_mul]
    · change θ z*η (q z) = η (q z)
      rw [(hzero (q z)).2 (le_of_not_gt hlt),mul_zero]
  have he : mulGrad U θ hθ w.1 = w.1 := energy_eq_of_tests hU (fun φ => (hθw φ).trans (hw φ).symm)
  have hwS : w.1 ∈ supportedEnergy U (B : Set ℂ) := he ▸ cutoff_range_supported hUne hU hθ hθB hθgrad hP hvalθ w.1
  have hvH := harmonic_energy_orthogonal hU hr hh
  have horth : ⟪w.1,v.1⟫ = 0 := ((supportedEnergy U (B : Set ℂ)).mem_orthogonal v.1).1 hvH _ hwS
  have hb' : ‖w.1‖^2 ≤ ⟪v.1,w.1⟫ := hb
  rw [show ⟪v.1,w.1⟫ = ⟪w.1,v.1⟫ from (real_inner_comm v.1 w.1).symm,horth] at hb'
  have hw0 : w.1 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖w.1‖])
  rw [hw0] at hw
  have hq0 : EqOn (η ∘ q) 0 U := eqOn_zero_of_energyRep (hη.continuous.comp_continuousOn hq) hw
  exact fun z hz => (hzero (q z)).1 (hq0 hz)

end IGBlueprint.Lib.N30_2BoundaryMaximum
