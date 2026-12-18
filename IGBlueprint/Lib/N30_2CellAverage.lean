import IGBlueprint.Lib.N30_2SubsquareL2
import Mathlib.MeasureTheory.Function.L2Space

/-! Each actual mesh-square average is a continuous linear energy test
on the completed Dirichlet space. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.Lib.N30_2CellAverage

open N30_2LocalEnergySpace N30_2SubsquareL2 N30_2PlanarSquare

/-- The constant unit function in the square's finite L² space. -/
def oneSquare (a c l : ℝ) : Lp ℝ 2 (volume.restrict (meshSquare a c l)) :=
  indicatorConstLp 2 MeasurableSet.univ (by rw [Measure.restrict_apply_univ]; exact meshSquare_measure_ne_top a c l) 1

theorem oneSquare_ae (a c l : ℝ) : oneSquare a c l =ᵐ[volume.restrict (meshSquare a c l)] fun _ => 1 := by
  unfold oneSquare
  simpa only [indicator_univ] using (indicatorConstLp_coeFn (p := 2) (μ := volume.restrict (meshSquare a c l))
    (s := univ) (hs := MeasurableSet.univ) (hμs := by rw [Measure.restrict_apply_univ]; exact meshSquare_measure_ne_top a c l)
    (c := (1 : ℝ)))

/-- The unnormalized square average as a continuous linear energy
functional. Its kernel is precisely the zero-average constraint. -/
def cellIntegral (U : TopologicalSpace.Opens ℂ) (a c l : ℝ) :
    gradClosure U (zeroSpace U) →L[ℝ] ℝ :=
  (innerSL ℝ (oneSquare a c l)).comp (localSquareL2 U a c l)

/-- The completed integral agrees exactly with the ordinary integral
of each smooth test on an actual subsquare. -/
theorem cellIntegral_gradLin {U : TopologicalSpace.Opens ℂ} (hU : ZBAdmissible U)
    {a c l a' c' l' : ℝ} (hl : 0 < l) (φ : TestOn U)
    (hφK : tsupport (φ : ℂ → ℝ) ⊆ meshSquare a c l) (hφone : ∫ z, φ z = 1)
    (hsub : meshSquare a' c' l' ⊆ meshSquare a c l) (f : zsSub U) :
    cellIntegral U a' c' l' (gradLin U f) = ∫ z in meshSquare a' c' l', f.1 z := by
  unfold cellIntegral
  rw [ContinuousLinearMap.comp_apply,innerSL_apply_apply,
    localSquareL2_gradLin_of_subset hU hl φ hφK hφone hsub,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [oneSquare_ae a' c' l',(test_memLp_square f a' c' l').coeFn_toLp] with z h1 h2
  change ⟪oneSquare a' c' l' z,(test_memLp_square f a' c' l').toLp _ z⟫ = _
  rw [h1,h2,RCLike.inner_apply,conj_trivial,mul_one]

/-- Subtract the continuous scalar average times the constant unit
function, obtaining the mean-free completed local restriction. -/
def meanFreeSquare (U : TopologicalSpace.Opens ℂ) (a c l : ℝ) :
    gradClosure U (zeroSpace U) →L[ℝ] Lp ℝ 2 (volume.restrict (meshSquare a c l)) :=
  localSquareL2 U a c l - (((l^2)⁻¹ • cellIntegral U a c l).smulRight (oneSquare a c l))

/-- The norm of the mean-free restriction is the exact smooth mean
deviation on every original smooth test. -/
theorem norm_meanFreeSquare_gradLin_sq {U : TopologicalSpace.Opens ℂ} (hU : ZBAdmissible U)
    {a c l a' c' l' : ℝ} (hl : 0 < l) (φ : TestOn U)
    (hφK : tsupport (φ : ℂ → ℝ) ⊆ meshSquare a c l) (hφone : ∫ z, φ z = 1)
    (hsub : meshSquare a' c' l' ⊆ meshSquare a c l) (f : zsSub U) :
    ‖meanFreeSquare U a' c' l' (gradLin U f)‖^2 =
      ∫ z in meshSquare a' c' l', (f.1 z-(∫ w in meshSquare a' c' l', f.1 w)/l'^2)^2 := by
  unfold meanFreeSquare
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,localSquareL2_gradLin_of_subset hU hl φ hφK hφone hsub,
    cellIntegral_gradLin hU hl φ hφK hφone hsub]
  let m := (l'^2)⁻¹*(∫ w in meshSquare a' c' l', f.1 w)
  have he : (testSquareLin U a' c' l' f - m • oneSquare a' c' l') =ᵐ[volume.restrict (meshSquare a' c' l')]
      fun z => f.1 z-m := by
    filter_upwards [Lp.coeFn_sub (testSquareLin U a' c' l' f) (m • oneSquare a' c' l'),
      Lp.coeFn_smul m (oneSquare a' c' l'),oneSquare_ae a' c' l',
      (test_memLp_square f a' c' l').coeFn_toLp] with z h1 h2 h3 h4
    rw [h1,Pi.sub_apply,h2,Pi.smul_apply,h3,smul_eq_mul,mul_one]
    change (test_memLp_square f a' c' l').toLp _ z - m = _
    rw [h4]
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he] with z hz
  rw [hz,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  dsimp [m]
  rw [div_eq_mul_inv,mul_comm ((l'^2)⁻¹)]

end IGBlueprint.Lib.N30_2CellAverage
