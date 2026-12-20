import IGBlueprint.Lib.N4_1PairFieldCutRead
import IGBlueprint.Lib.N4_1NoiseActiveCutoff

/-! Linear common cut readings of arbitrary ambient test combinations. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
namespace IGBlueprint.Lib.N4_1

/-- The same cutoff acts linearly on every initial ambient test. -/
def activeCut {U D : Window} (χ : Test D) : Test U →ₗ[ℝ] Test U where
  toFun φ := ⟨fun z => χ z * φ z,χ.contDiff.mul φ.contDiff,φ.hasCompactSupport.mul_left,
    tsupport_mul_subset_right.trans φ.tsupport_subset⟩
  map_add' φ ψ := by ext z; change χ z * (φ z+ψ z) = χ z*φ z+χ z*ψ z; ring
  map_smul' a φ := by ext z; change χ z*(a*φ z) = a*(χ z*φ z); ring

theorem activeCut_support {U D : Window} (χ : Test D) (φ : Test U) :
    tsupport (activeCut χ φ : ℂ → ℝ) ⊆ points D :=
  tsupport_mul_subset_left.trans χ.tsupport_subset

/-- View the product as a test in the active component. -/
def activeCutTo {U D : Window} (χ : Test D) : Test U →ₗ[ℝ] Test D where
  toFun φ := ⟨activeCut χ φ,(activeCut χ φ).contDiff,(activeCut χ φ).hasCompactSupport,activeCut_support χ φ⟩
  map_add' φ ψ := by ext z; change χ z*(φ z+ψ z)=χ z*φ z+χ z*ψ z; ring
  map_smul' a φ := by ext z; change χ z*(a*φ z)=a*(χ z*φ z); ring

/-- Common linear readings in the unzipped observation. -/
def activeCutRead {U D S Ob : Window} {g : ℂ → ℂ} (hG : IsConformalBijection g D S)
    (hS : S ≤ Ob) (χ : Test D) : Test U →ₗ[ℝ] Test Ob :=
  (N2_3R.incl S Ob).toLinearMap.comp ((confPushTest hG).toLinearMap.comp (activeCutTo χ))

theorem activeCutRead_eq {U D S Ob : Window} {g : ℂ → ℂ} (hG : IsConformalBijection g D S)
    (hS : S ≤ Ob) (χ : Test D) (φ : Test U) :
    activeCutRead hG hS χ φ = common_active_test hG hS (activeCut χ φ) (activeCut_support χ φ) := by
  unfold activeCutRead common_active_test
  rw [N2_3R.asTest_eq hS]
  rfl

end IGBlueprint.Lib.N4_1
