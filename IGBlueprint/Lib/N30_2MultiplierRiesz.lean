import IGBlueprint.Lib.N30_2BoundaryHilbertSchmidt
import LQGMetric.Field.MarkovHarm
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Multiplication on the completed Dirichlet space is dual to smooth
multiplication on actual ambient distribution tests. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.Lib.N30_2MultiplierRiesz

open N30_2BoundaryHilbertSchmidt N30_2CompletedMultiplier N30_2GridSelection N30_2PlanarSquare

/-- An arbitrary smooth cutoff times a genuine test is a genuine test. -/
def cutoffTest {U : TopologicalSpace.Opens ℂ} (ψ : ℂ → ℝ)
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (φ : TestOn U) : TestOn U where
  toFun z := ψ z * φ z
  contDiff' := hψ.mul φ.contDiff
  hasCompactSupport' := φ.hasCompactSupport.mul_left
  tsupport_subset' := tsupport_mul_subset_right.trans φ.tsupport_subset

/-- The completed actual multiplier agrees with multiplication on all
smooth tests under the boundary localization assumptions. -/
theorem actual_mulGrad_test {U : TopologicalSpace.Opens ℂ}
    (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψgradK : HasCompactSupport (fderiv ℝ ψ))
    {P : ℝ} (hP : 0 ≤ P) (hvalψ : ∀ z, |ψ z| ≤ P) (f : zsSub U) :
    mulGrad U ψ hψ (gradLin U f) = gradLin U (testMul U ψ hψ f) := by
  obtain ⟨φ,hφone⟩ := exists_unit_anchor hUne
  obtain ⟨a,c,l,hl,hbig⟩ := exists_containing_square (hψgradK.isCompact.union φ.hasCompactSupport.isCompact)
  have hφK : tsupport (φ : ℂ → ℝ) ⊆ meshSquare a c l := fun z hz => hbig (Or.inr hz)
  have hgradK : ∀ z ∉ meshSquare a c l, fderiv ℝ ψ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport (fun h => hz (hbig (Or.inl h)))
  obtain ⟨L,hL,hgrad⟩ := exists_gradient_bound (hψ.of_le (by simp)) hψgradK
  exact mulGrad_gradLin hU hl φ hφK hφone hψ hP hL hvalψ hgrad hgradK f

/-- A test's Riesz vector in the original completed energy space. -/
def testVector {U : TopologicalSpace.Opens ℂ} (φ : TestOn U) : gradClosure U (zeroSpace U) :=
  ⟨zbRiesz U φ,zbRiesz_mem φ⟩

/-- The exact action of the completed multiplier in compact testing. -/
theorem inner_mulGrad_test {U : TopologicalSpace.Opens ℂ}
    (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψgradK : HasCompactSupport (fderiv ℝ ψ))
    {P : ℝ} (hP : 0 ≤ P) (hvalψ : ∀ z, |ψ z| ≤ P) (φ : TestOn U)
    (v : gradClosure U (zeroSpace U)) :
    ⟪testVector φ,mulGrad U ψ hψ v⟫ = ⟪testVector (cutoffTest ψ hψ φ),v⟫ := by
  refine (denseRange_gradLin U).induction_on v ?_ (fun f => ?_)
  · exact isClosed_eq (continuous_const.inner (mulGrad U ψ hψ).continuous) (continuous_const.inner continuous_id)
  · rw [actual_mulGrad_test hUne hU hψ hψgradK hP hvalψ]
    change ⟪zbRiesz U φ,gradFeat U (testMul U ψ hψ f)⟫ = ⟪zbRiesz U (cutoffTest ψ hψ φ),gradFeat U f⟫
    by_cases hpos : ∃ g ∈ zeroSpace U, 0 < dirichletEnergyOn U g
    · rw [inner_zbRiesz_gradFeat hU hpos φ (testMul U ψ hψ f).2,inner_zbRiesz_gradFeat hU hpos _ f.2]
      congr 1
      funext z
      change ψ z*f.1 z*φ z = f.1 z*(ψ z*φ z)
      ring
    · rw [zbRiesz_eq_zero_of_nopos hpos φ,zbRiesz_eq_zero_of_nopos hpos (cutoffTest ψ hψ φ),inner_zero_left,inner_zero_left]

/-- The adjoint of cutoff multiplication sends the actual test vector
to the Riesz vector of the multiplied compact test. -/
theorem adjoint_mulGrad_test {U : TopologicalSpace.Opens ℂ}
    (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψgradK : HasCompactSupport (fderiv ℝ ψ))
    {P : ℝ} (hP : 0 ≤ P) (hvalψ : ∀ z, |ψ z| ≤ P) (φ : TestOn U) :
    (mulGrad U ψ hψ).adjoint (testVector φ) = testVector (cutoffTest ψ hψ φ) := by
  refine ext_inner_right ℝ (fun v => ?_)
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact inner_mulGrad_test hUne hU hψ hψgradK hP hvalψ φ v

end IGBlueprint.Lib.N30_2MultiplierRiesz
