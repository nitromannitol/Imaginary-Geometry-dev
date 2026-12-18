import IGBlueprint.Lib.N30_2EnergyTesting
import LQGMetric.Field.HarmLocA

/-! Compact-testing characterizes harmonicity as orthogonality to the
supported energy subspace. Smooth cutoff multiplication has exactly the
corresponding pointwise effect on continuous representatives. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm

namespace IGBlueprint.Lib.N30_2EnergyHarmonic

open N30_2EnergyTesting N30_2MultiplierRiesz N30_2CompletedMultiplier

/-- Multiplication of an actual completed energy vector multiplies its
compact-test representative by the smooth cutoff. -/
theorem energyRep_mulGrad {U : TopologicalSpace.Opens ℂ} (hUne : (U : Set ℂ).Nonempty)
    (hU : ZBAdmissible U) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψgradK : HasCompactSupport (fderiv ℝ ψ))
    {P : ℝ} (hP : 0 ≤ P) (hvalψ : ∀ z, |ψ z| ≤ P)
    {v : gradClosure U (zeroSpace U)} {q : ℂ → ℝ} (hr : EnergyRep v q) :
    EnergyRep (mulGrad U ψ hψ v) (fun z => ψ z*q z) := by
  intro φ
  rw [inner_mulGrad_test hUne hU hψ hψgradK hP hvalψ,hr]
  congr 1
  funext z
  change q z*(ψ z*φ z) = ψ z*q z*φ z
  ring

/-- Representatives that agree on the domain have identical compact
pairings there. -/
theorem EnergyRep.congr {U : TopologicalSpace.Opens ℂ} {v : gradClosure U (zeroSpace U)}
    {p q : ℂ → ℝ} (hr : EnergyRep v p) (he : EqOn p q U) : EnergyRep v q := by
  intro φ
  rw [hr φ]
  congr 1
  funext z
  by_cases hz : z ∈ U
  · rw [he hz]
  · rw [show φ z = 0 from image_eq_zero_of_notMem_tsupport (fun hs => hz (φ.tsupport_subset hs)),mul_zero,mul_zero]

/-- A continuous energy representative harmonic on the supported open
intersection belongs to the harmonic orthogonal complement. -/
theorem harmonic_energy_orthogonal {U B : TopologicalSpace.Opens ℂ} (hU : ZBAdmissible U)
    {v : gradClosure U (zeroSpace U)} {q : ℂ → ℝ} (hr : EnergyRep v q)
    (hh : InnerProductSpace.HarmonicOnNhd q ((U : Set ℂ) ∩ B)) : v ∈ (supportedEnergy U (B : Set ℂ))ᗮ := by
  obtain ⟨Ω, _, P, h, hP, hG⟩ := GFFExist.exists_wholePlaneGFF
  refine ((supportedEnergy U (B : Set ℂ)).mem_orthogonal v).2 (fun w hw => ?_)
  unfold supportedEnergy at hw
  rw [← SetLike.mem_coe,Submodule.topologicalClosure_coe] at hw
  refine closure_minimal ?_ (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hw
  rintro _ ⟨f,hf,rfl⟩
  have he : testVector (cmTestOn f) = gradLin U f := Subtype.ext (zbRiesz_cmTestOn hG hU f)
  change ⟪gradLin U f,v⟫ = 0
  rw [← he,hr]
  exact HarmLoc.integral_mul_cmTest_of_harmonic (U.isOpen.inter B.isOpen) hh (zsTest f.2)
    (show f.1 ∈ zeroSpace ((U : Set ℂ) ∩ B) from hf).2.2

end IGBlueprint.Lib.N30_2EnergyHarmonic
