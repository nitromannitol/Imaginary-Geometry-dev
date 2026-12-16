import IGBlueprint.Lib.N2_2Act
import IGBlueprint.Lib.N2_2Adapt
import InteractingSLE.Spec.Coupling.Lemma311
import InteractingSLE.Spec.Coupling.SafeStop

/-!
# Node 2.2, item 4: the Poisson factor along a protected path

Along a good path at a protected stop `σ` (Leo's `IsGoodTest`), the Poisson factor of the forward flow at a point of
the support of the test is the coefficient `kCoef = Im(2/f_u)` for `u < σ` (`pk_eq_kCoef`), bounded by `2/δ`
(`abs_kCoef_le`). Hence the tested factor is `∫ φ kCoef` (`testPk_eq`), and the energy identity of the Loewner
energy reads `E_0(φ) − E_σ(φ) = ∫_0^σ (∫ φ kCoef)²` (`energy_sub_eq`) with `E_0(φ) = G_ℍ(φ, φ)` (`energy_zero_eq`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N2_2Act

open InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito QuantumZipper

variable {Ω : Type*} {nL nR : ℕ} {κ : ℝ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
  {ρR : Fin nR → ℝ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {φ : ℂ → ℝ} {σ : Ω → ℝ≥0} {δ R N : ℝ} {ω : Ω}

theorem abs_im_two_div_le {w : ℂ} (hw : 0 < w.im) : |(2 / w).im| ≤ 2 / w.im := by
  have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hw; exact lt_irrefl 0 hw
  have hn : 0 < Complex.normSq w := Complex.normSq_pos.2 hw0
  have e : (2 / w).im = -(2 * w.im) / Complex.normSq w := by
    rw [Complex.div_im]; simp; ring
  rw [e, abs_div, abs_neg, abs_of_pos hn, abs_of_pos (by positivity), div_le_div_iff₀ hn hw]
  have : w.im * w.im ≤ Complex.normSq w := by
    rw [Complex.normSq_apply]; nlinarith [mul_self_nonneg w.re]
  nlinarith

variable (hφH : tsupport φ ⊆ H)
include hφH

theorem pk_eq_kCoef (hg : IsGoodTest κ xL xR ρL ρR W VL VR B ζ φ σ δ R N ω) {z : ℂ}
    (hz : z ∈ tsupport φ) {u : ℝ} (hu0 : 0 ≤ u) (hu : u < σ ω) :
    N2_2Green.pk (rpath (W · ω)) u z = kCoef (rpath (W · ω)) u z := by
  have hprot := (hg.isProtected hφH) z hz
  have hlt : ENNReal.ofReal u < swallowTime (rpath (W · ω)) z := by
    by_contra hle
    rw [not_lt] at hle
    have heq : EqOn (rpath (W · ω)) (clampPath W σ ω) (Icc 0 (σ ω : ℝ)) := fun r hr =>
      (clampDrv_eqOn hr).symm
    have h1 := N2_2Green.swallowTime_le_congr hu0 hu heq z hle
    exact hprot.1.2 ⟨hprot.1.1, h1.trans (ENNReal.ofReal_le_ofReal hu.le)⟩
  rw [N2_2Green.pk_eq_of_lt hlt]
  rfl

theorem le_im_fwdMap (hg : IsGoodTest κ xL xR ρL ρR W VL VR B ζ φ σ δ R N ω) {z : ℂ}
    (hz : z ∈ tsupport φ) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ σ ω) :
    δ ≤ (fwdMap (rpath (W · ω)) u z).im := by
  have hanti := antitoneOn_im_fwdMap_of_continuousOn (σ ω).coe_nonneg hg.continuousOn_rpath
    (hφH hz) (hg.2.2.2.2.2 z hz).1
  exact (hg.2.2.2.2.2 z hz).2.trans (hanti ⟨hu0, hu⟩ ⟨(σ ω).coe_nonneg, le_rfl⟩ hu)

theorem abs_kCoef_le (hg : IsGoodTest κ xL xR ρL ρR W VL VR B ζ φ σ δ R N ω) (hδ : 0 < δ)
    {z : ℂ} (hz : z ∈ tsupport φ) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ σ ω) :
    |kCoef (rpath (W · ω)) u z| ≤ 2 / δ := by
  have h := le_im_fwdMap hφH hg hz hu0 hu
  exact (abs_im_two_div_le (hδ.trans_le h)).trans (div_le_div_of_nonneg_left (by norm_num) hδ h)

/-- **The tested factor along a protected path.** -/
theorem testPk_eq (hg : IsGoodTest κ xL xR ρL ρR W VL VR B ζ φ σ δ R N ω) {G : Set Ω} (hω : ω ∈ G)
    {u : ℝ} (hu0 : 0 ≤ u) (hu : u < σ ω) :
    N2_2Adapt.testPk W ζ G φ ω u = ∫ z, φ z * kCoef (rpath (W · ω)) u z := by
  unfold N2_2Adapt.testPk
  congr 1; funext z
  by_cases hz : z ∈ tsupport φ
  · have hζ : ENNReal.ofReal u < ζ ω := lt_of_le_of_lt (by
      rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hu.le) hg.2.2.1
    have hzH : z ∈ H := hφH hz
    simp only [N2_2Adapt.pkW, hω, hζ, hzH, and_self, if_true, max_eq_left hu0]
    rw [pk_eq_kCoef hφH hg hz hu0 hu]
  · simp [image_eq_zero_of_notMem_tsupport hz]

/-- **The energy identity along a protected path.** -/
theorem energy_sub_eq (hg : IsGoodTest κ xL xR ρL ρR W VL VR B ζ φ σ δ R N ω)
    (hφc : Continuous φ) (hφs : HasCompactSupport φ) (hδ : 0 < δ) :
    loewnerGreenEnergy (rpath (W · ω)) 0 φ - loewnerGreenEnergy (rpath (W · ω)) (σ ω) φ =
      ∫ u in Ioc 0 (σ ω : ℝ), (∫ z, φ z * kCoef (rpath (W · ω)) u z) ^ 2 := by
  have h := loewnerGreenEnergy_sub_eq_integral hφc hφs (hg.isProtected hφH) hg.continuous_clampPath
    (σ ω).coe_nonneg hδ le_rfl (σ ω).coe_nonneg le_rfl
  rw [loewnerGreenEnergy_clampPath (W := W) (σ := σ) (σ ω).coe_nonneg,
    loewnerGreenEnergy_clampPath (W := W) (σ := σ) le_rfl,
    intervalIntegral.integral_of_le (σ ω).coe_nonneg] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  have e : kCoef (clampPath W σ ω) s = kCoef (rpath (W · ω)) s := by
    funext z; simp only [kCoef, fwdMap_clampPath (W := W) (σ := σ) hs.2]
  simp only [e]

omit hφH in
theorem energy_zero_eq (hg : IsGoodTest κ xL xR ρL ρR W VL VR B ζ φ σ δ R N ω)
    (ψ : LQGMetric.TestOn upperHalfPlaneOpens) (hψ : (ψ : ℂ → ℝ) = φ) :
    loewnerGreenEnergy (rpath (W · ω)) 0 ψ = zeroGFFTestCov upperHalfPlaneOpens ψ ψ := by
  subst hψ
  rw [← greenEnergy0_eq_zeroGFFTestCov ψ]
  exact hg.loewnerGreenEnergy_zero ψ.tsupport_subset

end IGBlueprint.Lib.N2_2Act
