import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N21_3Ext
import IGBlueprint.Lib.N21_3Clopen
import InteractingSLE.GFF.LocalSets.MarkovNesting
import InteractingSLE.GFF.LocalSets.PointVariance

/-! A general conditional domain is reduced to its open component in a conformally
normalized simply connected enlargement. On a compactly supported test the clopen
restriction has exactly the original Dirichlet covariance, and the variance of the
harmonic projection is bounded by that of the corresponding half-plane projection. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Complex MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N4_1BVCov

open IGBlueprint IGBlueprint.Lib.N4_1
open QuantumZipper (zeroGFFTestCov dualCov dualNormSq zeroSpace testMeasPos testMeasNeg)
open LQGMetric InteractingSLE.GFF
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.ZBConformal

/-- The covariance difference of the physical harmonic part is bounded by the difference
for the normalized half-plane and its observed subdomain. -/
theorem covariance_comparison {V C W C' W' : Window} (hCV : C ≤ V)
    (hVC : IsOpen (points V \ points C)) (hWC : W ≤ C) (hW'C' : W' ≤ C') (hC'H : C' ≤ hWin)
    {F : ℂ → ℂ} (hFC : IsConformalBijection F C' C) (hFW : IsConformalBijection F W' W)
    (ρ : Test W') :
    zeroGFFTestCov (V : Set ℂ) (confPushTest hFW ρ) (confPushTest hFW ρ) -
      zeroGFFTestCov (W : Set ℂ) (confPushTest hFW ρ) (confPushTest hFW ρ) ≤
    zeroGFFTestCov H ρ ρ - zeroGFFTestCov (W' : Set ℂ) ρ ρ := by
  let σ := confPushTest hFW ρ
  let σC := testIncl W C σ
  let ρC := testIncl W' C' ρ
  let ρH := testIncl W' hWin ρ
  have hσC : ⇑σC = ⇑σ := coe_testIncl hWC σ
  have hρC : ⇑ρC = ⇑ρ := coe_testIncl hW'C' ρ
  have hρH : ⇑ρH = ⇑ρ := coe_testIncl (hW'C'.trans hC'H) ρ
  have hσ : ⇑σ = ⇑(confPushTest hFC ρC) :=
    IGBlueprint.Lib.N21_3.coe_confPushTest_restrict hFC hFW hW'C' ρC ρ hρC
  have hcovV := IGBlueprint.Lib.N21_3.zeroGFFTestCov_eq_of_isClopen_general C.isOpen hCV hVC
    (φ := σC) (fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (σC.tsupport_subset h))
  have hcovV' : zeroGFFTestCov (V : Set ℂ) σ σ = zeroGFFTestCov (C : Set ℂ) σ σ := by
    simpa only [hσC] using hcovV
  have hcovC : zeroGFFTestCov (C : Set ℂ) σ σ = zeroGFFTestCov (C' : Set ℂ) ρ ρ := by
    rw [hσ,zeroGFFTestCov_conformal hFC ρC ρC,hρC]
  have hcovW := zeroGFFTestCov_conformal hFW ρ ρ
  have hmono := InteractingSLE.LocalSets.zeroGFFTestCov_mono C'.isOpen hWin.isOpen hC'H subset_rfl ρH
  rw [hρH] at hmono
  change zeroGFFTestCov (V : Set ℂ) σ σ - zeroGFFTestCov (W : Set ℂ) σ σ ≤ _
  rw [hcovV',hcovC,hcovW]
  exact sub_le_sub_right hmono _

/-- The conformal pullback of the physical harmonic projector is harmonic and has an
exponential moment bounded by that of the corresponding half-plane harmonic projector. -/
theorem pulled_residual_mgf {V C W C' W' : Window} (hCV : C ≤ V)
    (hVC : IsOpen (points V \ points C)) (hWC : W ≤ C) (hW'C' : W' ≤ C') (hC'H : C' ≤ hWin)
    {F : ℂ → ℂ} (hFC : IsConformalBijection F C' C) (hFW : IsConformalBijection F W' W)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h hW : Ω → Fld V} (hh : IsZeroBoundaryGFF V h P) (hd : IsMarkovDecomposition W V h hW P)
    (ρ : Test W') (lam : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * (distPullback hFW (restrictDist W (h ω-hW ω))) ρ)) ∂P ≤
      ENNReal.ofReal (Real.exp (lam^2 * (zeroGFFTestCov H ρ ρ - zeroGFFTestCov (W' : Set ℂ) ρ ρ)/2)) := by
  let σ := confPushTest hFW ρ
  let σV := testIncl W V σ
  have hσV : ⇑σV = ⇑σ := coe_testIncl (hWC.trans hCV) σ
  have hsupp : tsupport σV ⊆ points W := by rw [hσV]; exact σ.tsupport_subset
  have hm := lintegral_exp_sub_markov hh hd σV hsupp lam
  have hvar := covariance_comparison hCV hVC hWC hW'C' hC'H hFC hFW ρ
  have he (ω : Ω) : (distPullback hFW (restrictDist W (h ω-hW ω))) ρ = h ω σV-hW ω σV := by
    rw [distPullback_apply,restrictDist_apply,sub_apply]
  simp_rw [he]
  rw [hm]
  simp only [hσV]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hvar (sq_nonneg lam)) (by norm_num)))

end IGBlueprint.Lib.N4_1BVCov
