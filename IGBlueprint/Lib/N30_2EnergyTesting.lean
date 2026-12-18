import IGBlueprint.Lib.N30_2MultiplierRiesz
import IGBlueprint.Lib.N30_2ZeroBoundaryIso
import QuantumZipper.Proofs.GFF.K3.MixedM7D2

/-! The completed Dirichlet space embeds faithfully in ambient
compact-test distributions. Its test pairings agree with the actual
local square L² representatives. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm

namespace IGBlueprint.Lib.N30_2EnergyTesting

open N30_2LocalEnergySpace N30_2PlanarSquare N30_2MultiplierRiesz

/-- A genuine compact test is also an actual smooth zero-boundary
energy test. -/
def asEnergyTest {U : TopologicalSpace.Opens ℂ} (φ : TestOn U) : zsSub U :=
  ⟨φ,⟨φ.contDiff,φ.hasCompactSupport,φ.tsupport_subset⟩⟩

/-- The Riesz pairing against a compact test is its actual ordinary
local L² integral in every anchored square containing that test. -/
theorem inner_testVector_square {U : TopologicalSpace.Opens ℂ} (hUne : (U : Set ℂ).Nonempty)
    (hU : ZBAdmissible U) {a c l : ℝ} (hl : 0 < l) (χ : TestOn U)
    (hχK : tsupport (χ : ℂ → ℝ) ⊆ meshSquare a c l) (hχone : ∫ z, χ z = 1)
    (φ : TestOn U) (hφK : tsupport (φ : ℂ → ℝ) ⊆ meshSquare a c l)
    (v : gradClosure U (zeroSpace U)) :
    ⟪testVector φ,v⟫ = ⟪testSquareLin U a c l (asEnergyTest φ),localSquareL2 U a c l v⟫ := by
  refine (denseRange_gradLin U).induction_on v ?_ (fun f => ?_)
  · exact isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner (localSquareL2 U a c l).continuous)
  · rw [localSquareL2_gradLin hU hl χ hχK hχone]
    change ⟪zbRiesz U φ,gradFeat U f⟫ = _
    rw [inner_zbRiesz_gradFeat hU (exists_pos_energy_zeroSpace_m7d U.isOpen hUne) φ f.2,L2.inner_def]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := meshSquare a c l) (f := fun z => f.1 z*φ z)
      (fun z hz => by rw [show φ z = 0 from image_eq_zero_of_notMem_tsupport (fun hs => hz (hφK hs)),mul_zero])]
    apply integral_congr_ae
    filter_upwards [(test_memLp_square (asEnergyTest φ) a c l).coeFn_toLp,(test_memLp_square f a c l).coeFn_toLp] with z hφ hf
    change f.1 z*φ z = ⟪testSquareLin U a c l (asEnergyTest φ) z,testSquareLin U a c l f z⟫
    rw [show testSquareLin U a c l (asEnergyTest φ) z = φ z from hφ,
      show testSquareLin U a c l f z = f.1 z from hf]
    simp only [RCLike.inner_apply,conj_trivial]

/-- Equality of compact test pairings is equality of completed energy
vectors, because the negatives of the Laplacians of smooth tests have
exactly their dense gradient vectors as Riesz representatives. -/
theorem energy_eq_of_tests {U : TopologicalSpace.Opens ℂ} (hU : ZBAdmissible U)
    {v w : gradClosure U (zeroSpace U)} (h : ∀ φ : TestOn U, ⟪testVector φ,v⟫ = ⟪testVector φ,w⟫) : v = w := by
  obtain ⟨Ω, _, P, h₀, hP, hh⟩ := GFFExist.exists_wholePlaneGFF
  apply ext_inner_left ℝ
  intro q
  refine (denseRange_gradLin U).induction_on q ?_ (fun f => ?_)
  · exact isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  have he : testVector (cmTestOn f) = gradLin U f := Subtype.ext (zbRiesz_cmTestOn hh hU f)
  simpa only [he] using h (cmTestOn f)

/-- The relation between a completed energy vector and a locally
integrable scalar function on the original domain, in compact tests. -/
def EnergyRep {U : TopologicalSpace.Opens ℂ} (v : gradClosure U (zeroSpace U)) (q : ℂ → ℝ) : Prop :=
  ∀ φ : TestOn U, ⟪testVector φ,v⟫ = ∫ z, q z*φ z

end IGBlueprint.Lib.N30_2EnergyTesting
