import IGBlueprint.Lib.N30_2CompletedTruncation
import IGBlueprint.Lib.N30_2EnergyLocalRep

/-! The completed monotone truncation represents the actual truncated
continuous scalar function on compact tests, retaining its energy
pairing estimate. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal NNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.Lib.N30_2TruncRepresentation

open N30_2CompletedTruncation N30_2EnergyLocalRep N30_2EnergyTesting N30_2BoundaryHilbertSchmidt
open N30_2LocalEnergySpace N30_2PlanarSquare N30_2CompletedMultiplier

/-- Smooth monotone scalar truncation of an energy vector with a
continuous representative has the corresponding ordinary compact-test
representative and retains the squared energy bound. -/
theorem exists_trunc_rep {U : TopologicalSpace.Opens ℂ} (hUne : (U : Set ℂ).Nonempty)
    (hU : ZBAdmissible U) {B : Set ℂ} (v : supportedEnergy U B) {q : ℂ → ℝ}
    (hq : ContinuousOn q U) (hr : EnergyRep v.1 q) {η : ℝ → ℝ} {L : ℝ≥0}
    (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) (hη0 : η 0 = 0) (hL : LipschitzWith L η)
    (hd : ∀ t, 0 ≤ deriv η t ∧ deriv η t ≤ 1) :
    ∃ w : supportedEnergy U B, ‖w‖^2 ≤ ⟪v,w⟫ ∧ EnergyRep w.1 (η ∘ q) := by
  obtain ⟨w,hb,hw⟩ := exists_completed_truncation hU v hη hη0 hL hd
  refine ⟨w,hb,fun φ => ?_⟩
  obtain ⟨χ,hχone⟩ := exists_unit_anchor hUne
  obtain ⟨a,c,l,hl,hbig⟩ := exists_interior_square (χ.hasCompactSupport.isCompact.union φ.hasCompactSupport.isCompact)
  have hχK : tsupport (χ : ℂ → ℝ) ⊆ meshSquare a c l := fun z hz => openSquare_subset_mesh _ _ _ (hbig (Or.inl hz))
  have hφO : tsupport (φ : ℂ → ℝ) ⊆ (U : Set ℂ) ∩ openSquare a c l := fun z hz =>
    ⟨φ.tsupport_subset hz,hbig (Or.inr hz)⟩
  have hφK : tsupport (φ : ℂ → ℝ) ⊆ meshSquare a c l := fun z hz => openSquare_subset_mesh _ _ _ (hφO hz).2
  have hloc := localSquare_ae_of_rep hUne hU hl χ hχK hχone hq hr
  have hwloc := hw hl χ hχK hχone
  rw [inner_testVector_integral_square hUne hU hl χ hχK hχone φ hφK]
  change (∫ z in meshSquare a c l, localSquareL2 U a c l w.1 z*φ z) = ∫ z, η (q z)*φ z
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := meshSquare a c l) (f := fun z => η (q z)*φ z)
    (fun z hz => by rw [show φ z = 0 from image_eq_zero_of_notMem_tsupport (fun hs => hz (hφK hs)),mul_zero])]
  apply integral_congr_ae
  have hcomp := hL.coeFn_compLp hη0 (localSquareL2 U a c l v.1)
  rw [← hwloc] at hcomp
  filter_upwards [ae_restrict_of_ae hloc,hcomp] with z hz hcz
  by_cases hzero : φ z = 0
  · simp [hzero]
  · have hs : z ∈ tsupport (φ : ℂ → ℝ) := subset_tsupport _ hzero
    rw [hcz]
    change η (localSquareL2 U a c l v.1 z)*φ z = η (q z)*φ z
    rw [hz (hφO hs)]

/-- A continuous function represented by the zero energy vector
vanishes pointwise on the original domain. -/
theorem eqOn_zero_of_energyRep {U : TopologicalSpace.Opens ℂ} {q : ℂ → ℝ}
    (hq : ContinuousOn q U) (hr : EnergyRep (0 : gradClosure U (zeroSpace U)) q) : EqOn q 0 U := by
  have hae := U.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hq.locallyIntegrableOn U.isOpen.measurableSet)
    (fun g hg hgK hgU => by
      let φ : TestOn U := ⟨g,hg,hgK,hgU⟩
      have he := hr φ
      rw [inner_zero_right] at he
      change 0 = ∫ z, q z*g z at he
      simpa only [smul_eq_mul,mul_comm] using he.symm)
  have h' : q =ᵐ[volume.restrict U] (fun _ => 0) := (ae_restrict_iff' U.isOpen.measurableSet).2 hae
  exact Measure.eqOn_open_of_ae_eq h' U.isOpen hq continuousOn_const

end IGBlueprint.Lib.N30_2TruncRepresentation
