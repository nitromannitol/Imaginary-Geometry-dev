import IGBlueprint.Lib.N37_3Kernel
import LQGMetric.Field.GreenFn
import QuantumZipper.Proofs.RS.GenerationBasic
import QuantumZipper.Proofs.RS.KoebeLoewnerTime
import QuantumZipper.Proofs.Analysis.Pushforward
import InteractingSLE.GFF.LocalSets.GreenBound
import InteractingSLE.Frozen.Spec.loewnerGreenEnergy

/-!
# Node 37.3, Core part 2, item 1: the Green energy under unzip

IG I's Markov property gives the conditional variance of `⟨h, ψ⟩` as the Loewner Green energy
`loewnerGreenEnergy W t ψ = ∫∫ ψ(y) G_H(g_t y, g_t z) ψ(z)` of the physical test `ψ`. The active
field pairs the target test `φ` on `H` with the transported test `ψ`, where
`ψ (f z) |f'(z)|² = φ z` on `H` and `f = g_t⁻¹` is `unzip` (the `PullAdd` relation). Then:

* `integral_unzip`: `∫ ψ(y) F(g_t y) dy = ∫ φ(z) F(z) dz` (change of variables through `f`, with
  `|det Df| = |f'|²`);
* `loewnerGreenEnergy_unzip`: the Loewner Green energy of `ψ` is the Green energy
  `∫∫ φ(y) φ(z) G_H(y, z)` of `φ` on `H`;
* `zeroGFFTestCov_hWin`: that is the variance of the zero-boundary GFF on `H` at `φ` (Leo's
  `zeroGFFTestCov_eq_green` with `m = id`, and Fubini through `integrable_testGreen`);
* **`loewnerGreenEnergy_eq_cov`**: together, `loewnerGreenEnergy W t ψ = zeroGFFTestCov hWin φ φ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter
open QuantumZipper

namespace IGBlueprint.Lib.N37_3

variable {W : ℝ → ℝ} {t : ℝ}

/-- **Change of variables through unzip.** -/
theorem integral_unzip (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) {φ ψ : ℂ → ℝ}
    (hφ0 : ∀ z ∉ QuantumZipper.H, φ z = 0) (hψ0 : ∀ y ∉ fwdMapInv W t '' QuantumZipper.H, ψ y = 0)
    (hψ : ∀ z ∈ QuantumZipper.H, ψ (fwdMapInv W t z) * ‖deriv (fwdMapInv W t) z‖ ^ 2 = φ z) (F : ℂ → ℝ) :
    ∫ y, ψ y * F (fwdMap W t y) = ∫ z, φ z * F z := by
  have hd : ∀ z ∈ QuantumZipper.H, DifferentiableAt ℂ (fwdMapInv W t) z := fun z hz =>
    (RS.differentiableOn_fwdMapInv hW hW0 ht).differentiableAt (isOpen_H.mem_nhds hz)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := fwdMapInv W t '' QuantumZipper.H)
      (fun y hy => by rw [hψ0 y hy, zero_mul]),
    integral_image_eq_integral_abs_det_fderiv_smul volume isOpen_H.measurableSet
      (fun z hz => (hd z hz).real_of_complex.hasFDerivAt.hasFDerivWithinAt)
      (RS.injOn_fwdMapInv_H hW hW0 ht),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := QuantumZipper.H)
      (f := fun z => φ z * F z) (fun z hz => by rw [hφ0 z hz, zero_mul])]
  refine setIntegral_congr_fun isOpen_H.measurableSet fun z hz => ?_
  simp only [smul_eq_mul]
  rw [abs_det_fderiv_eq_normSq (hd z hz), RS.fwdMap_fwdMapInv hW hW0 ht hz, ← hψ z hz]
  ring

/-- **The Loewner Green energy of the transported test is the Green energy on `H`.** -/
theorem loewnerGreenEnergy_unzip (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t)
    {φ ψ : ℂ → ℝ} (hφ0 : ∀ z ∉ QuantumZipper.H, φ z = 0) (hψ0 : ∀ y ∉ fwdMapInv W t '' QuantumZipper.H, ψ y = 0)
    (hψ : ∀ z ∈ QuantumZipper.H, ψ (fwdMapInv W t z) * ‖deriv (fwdMapInv W t) z‖ ^ 2 = φ z) :
    InteractingSLE.loewnerGreenEnergy W t ψ = ∫ y, ∫ z, φ y * φ z * greenH y z := by
  unfold InteractingSLE.loewnerGreenEnergy
  have hin : ∀ y, ∫ z, ψ y * greenH (fwdMap W t y) (fwdMap W t z) * ψ z =
      ψ y * ∫ z, φ z * greenH (fwdMap W t y) z := fun y => by
    calc ∫ z, ψ y * greenH (fwdMap W t y) (fwdMap W t z) * ψ z
        = ∫ z, ψ y * (ψ z * greenH (fwdMap W t y) (fwdMap W t z)) :=
          integral_congr_ae (Eventually.of_forall fun z => by ring)
      _ = ψ y * ∫ z, ψ z * greenH (fwdMap W t y) (fwdMap W t z) := integral_const_mul _ _
      _ = ψ y * ∫ z, φ z * greenH (fwdMap W t y) z := by
          rw [integral_unzip hW hW0 ht hφ0 hψ0 hψ (fun w => greenH (fwdMap W t y) w)]
  simp_rw [hin]
  calc ∫ y, ψ y * ∫ z, φ z * greenH (fwdMap W t y) z
      = ∫ y, φ y * ∫ z, φ z * greenH y z :=
        integral_unzip hW hW0 ht hφ0 hψ0 hψ (fun w => ∫ z, φ z * greenH w z)
    _ = ∫ y, ∫ z, φ y * φ z * greenH y z := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun z => by ring)

/-- The Green integrand of a test on `H` is integrable on `ℂ × ℂ`. -/
theorem integrable_testGreen (φ : HTest) :
    Integrable (fun p : ℂ × ℂ => φ p.1 * φ p.2 * greenH p.1 p.2)
      ((volume : Measure ℂ).prod volume) := by
  have hm : K3.IsConformalOnto id (hWin : Set ℂ) QuantumZipper.H :=
    InteractingSLE.GFF.isConformalOnto_id_H
  have hUH : (hWin : Set ℂ) ⊆ QuantumZipper.H := fun _ h => h
  have hφ0 : ∀ x ∉ (hWin : Set ℂ), φ x = 0 := fun x hx => φ.zero_on_compl hx
  have hφn : ∀ x ∉ (hWin : Set ℂ), -φ x = 0 := fun x hx => by rw [hφ0 x hx, neg_zero]
  obtain ⟨M1, R1, b1⟩ := LQGMetric.bddDens_test φ.continuous φ.hasCompactSupport
  obtain ⟨M2, R2, b2⟩ := LQGMetric.bddDens_test (φ := fun z => -φ z) φ.continuous.neg
    φ.hasCompactSupport.neg
  have i1 := LQGMetric.integrable_greenDensProd hm φ.continuous φ.continuous hφ0 hφ0
    (LQGMetric.kerInt_ne_top hm hUH b1 b1)
  have i2 := LQGMetric.integrable_greenDensProd (f := fun z => φ z) (g := fun z => -φ z) hm
    φ.continuous φ.continuous.neg hφ0 hφn (LQGMetric.kerInt_ne_top hm hUH b1 b2)
  have i3 := LQGMetric.integrable_greenDensProd (f := fun z => -φ z) (g := fun z => φ z) hm
    φ.continuous.neg φ.continuous hφn hφ0 (LQGMetric.kerInt_ne_top hm hUH b2 b1)
  have i4 := LQGMetric.integrable_greenDensProd (f := fun z => -φ z) (g := fun z => -φ z) hm
    φ.continuous.neg φ.continuous.neg hφn hφn (LQGMetric.kerInt_ne_top hm hUH b2 b2)
  refine (((i1.sub i2).sub i3).add i4).congr (Eventually.of_forall fun p => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, LQGMetric.greenDensProd]
  by_cases h1 : p.1 ∈ (hWin : Set ℂ)
  · by_cases h2 : p.2 ∈ (hWin : Set ℂ)
    · rw [K3.confMod_eqOn h1, K3.confMod_eqOn h2]
      have e : ∀ a b c d G : ℝ, a * b * G - a * d * G - c * b * G + c * d * G =
          (a - c) * (b - d) * G := fun _ _ _ _ _ => by ring
      rw [e, K3.max_sub_max_neg_K3, K3.max_sub_max_neg_K3]
      rfl
    · simp [hφ0 _ h2]
  · simp [hφ0 _ h1]

/-- **The variance of the zero-boundary GFF on `H` is the Green energy.** -/
theorem zeroGFFTestCov_hWin (φ : HTest) :
    zeroGFFTestCov (hWin : Set ℂ) φ φ = ∫ y, ∫ z, φ y * φ z * greenH y z := by
  rw [LQGMetric.zeroGFFTestCov_eq_green (m := id) (V := hWin) (fun _ h => h)
    InteractingSLE.GFF.isConformalOnto_id_H φ φ]
  exact integral_prod _ (integrable_testGreen φ)

/-- **Item 1: the conditional variance of the transported test is the variance of the
zero-boundary GFF on `H` at the target test.** -/
theorem loewnerGreenEnergy_eq_cov (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t)
    (φ : HTest) {ψ : ℂ → ℝ} (hψ0 : ∀ y ∉ fwdMapInv W t '' QuantumZipper.H, ψ y = 0)
    (hψ : ∀ z ∈ QuantumZipper.H, ψ (fwdMapInv W t z) * ‖deriv (fwdMapInv W t) z‖ ^ 2 = φ z) :
    InteractingSLE.loewnerGreenEnergy W t ψ = zeroGFFTestCov (hWin : Set ℂ) φ φ := by
  rw [zeroGFFTestCov_hWin, loewnerGreenEnergy_unzip hW hW0 ht
    (fun z hz => φ.zero_on_compl hz) hψ0 hψ]

end IGBlueprint.Lib.N37_3
