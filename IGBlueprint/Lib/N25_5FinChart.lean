import IGBlueprint.S25Bank
import IGBlueprint.Lib.N25_5BankCovariance
import SupercriticalConformalCovariance.Reversal.Inverse

/-! Ambient tests supported in the image of a compact piece of a bank rectangle, read through the
chart: their pullback, the pairing with a function, and a sup-norm bound of the Green variance
on every surviving subdomain (Lib for node 25.5). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Function
open scoped ENNReal
open IGBlueprint QuantumZipper QuantumZipper.K3 LQGMetric
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

namespace IGBlueprint.Lib.N25_5Fin

open N25_5BankRectangle N25_5BankPairing N25_5BankCovariance

theorem isOpen_hd (r : ℝ) : IsOpen (halfDisk r) := isOpen_H.inter isOpen_ball

theorem coe_hCap (r : ℝ) : ((hCap r : Window) : Set ℂ) = halfDisk r := (isOpen_hd r).interior_eq

/-- The density of a test in the chart. -/
def pull (f : ℂ → ℂ) (φ : ℂ → ℝ) (w : ℂ) : ℝ := ‖deriv f w‖ ^ 2 * φ (f w)

variable {U : Window} {D : Set ℂ} {r : ℝ} {f : ℂ → ℂ}

/-- A test supported in the image of a compact subset `K` of the half disk is the push of a test
of the half disk, given by its density and supported in `K`. -/
theorem exists_pull (hf : bankChart D r f) (φ : Test U) {K : Set ℂ} (hK : IsCompact K)
    (hKr : K ⊆ halfDisk r) (hφ : tsupport φ ⊆ f '' K) :
    ∃ ψ : Test (hCap r), ((confPushTest (bankBijection hf) ψ : Test (bankImage hf)) : ℂ → ℝ) = φ ∧
      tsupport ψ ⊆ K ∧ (∀ w ∈ halfDisk r, ψ w = pull f φ w) ∧ ∀ w ∉ K, ψ w = 0 := by
  let φ' : Test (bankImage hf) := ⟨φ, φ.contDiff, φ.hasCompactSupport,
    hφ.trans (image_mono hKr)⟩
  let ψ := confPushTest (Reversal.inverse_conformal (bankBijection hf)) φ'
  have hψ : (ψ : ℂ → ℝ) = SmallGammaGeodesics.CC.confPullFun f (hCap r) φ' :=
    Reversal.confPushTest_inverse_eq_confPullFun (bankBijection hf) φ'
  have hin : ∀ w ∈ halfDisk r, ψ w = pull f φ w := fun w hw => by
    rw [hψ, SmallGammaGeodesics.CC.confPullFun_of_mem (by rwa [coe_hCap])]
    rfl
  have hout : ∀ w ∉ K, ψ w = 0 := fun w hw => by
    by_cases hr : w ∈ halfDisk r
    · rw [hin w hr]
      have : φ (f w) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
        obtain ⟨v, hv, hvw⟩ := hφ h
        exact hw (hf.2.2.1 (hKr hv) hr hvw ▸ hv)
      rw [pull, this, mul_zero]
    · rw [hψ, SmallGammaGeodesics.CC.confPullFun_of_notMem (by rwa [coe_hCap])]
  refine ⟨ψ, ?_, closure_minimal (fun w hw => by_contra fun h => hw (hout w h)) hK.isClosed, hin, hout⟩
  have h := Reversal.confPushTest_inverse_right (bankBijection hf) φ'
  rw [show confPushTest (bankBijection hf) ψ = φ' from h]
  rfl

/-- **Pairing through the chart.** -/
theorem integral_through (hf : bankChart D r f) (φ : Test U) {K : Set ℂ} (hK : IsCompact K)
    (hKr : K ⊆ halfDisk r) (hφ : tsupport φ ⊆ f '' K) (u : ℂ → ℝ) :
    ∫ z, u z * φ z = ∫ w in K, u (f w) * pull f φ w := by
  obtain ⟨ψ, h1, -, h3, h4⟩ := exists_pull hf φ hK hKr hφ
  rw [← h1, integral_mul_confPushTest (bankBijection hf) ψ u,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun w hw => by rw [h4 w hw, mul_zero]]
  exact setIntegral_congr_fun hK.isClosed.measurableSet fun w hw => by rw [h3 w (hKr hw), h1]

theorem volume_bankRect (a b e : ℝ) :
    volume (bankRect a b e) = ENNReal.ofReal (b - a) * ENNReal.ofReal e := by
  rw [bankRect, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ioc.prod measurableSet_Ioc).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc, sub_zero]

theorem integral_sq_le {ψ : ℂ → ℝ} (hc : Continuous ψ) (hcs : HasCompactSupport ψ) {K : Set ℂ}
    {a b e T : ℝ} (hab : a ≤ b) (he : 0 ≤ e) (hKR : K ⊆ bankRect a b e) (hT : ∀ w ∈ K, |ψ w| ≤ T)
    (h0 : ∀ w ∉ K, ψ w = 0) : ∫ w, ψ w ^ 2 ≤ T ^ 2 * ((b - a) * e) := by
  have hvol : volume.real (bankRect a b e) = (b - a) * e := by
    rw [Measure.real, volume_bankRect, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal he]
  have hcs2 : HasCompactSupport (fun w => ψ w ^ 2) := by
    refine HasCompactSupport.intro hcs.isCompact fun w hw => ?_
    rw [image_eq_zero_of_notMem_tsupport hw, zero_pow two_ne_zero]
  have hi : Integrable (fun w => ψ w ^ 2) := (hc.pow 2).integrable_of_hasCompactSupport hcs2
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := bankRect a b e)
    (f := fun w => ψ w ^ 2) fun w hw => by rw [h0 w fun h => hw (hKR h), zero_pow two_ne_zero]]
  have hci : IntegrableOn (fun _ : ℂ => T ^ 2) (bankRect a b e) := integrableOn_const (by
    rw [volume_bankRect]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  refine (setIntegral_mono_on hi.integrableOn hci (measurableSet_bankRect a b e)
    fun w _ => ?_).trans_eq ?_
  · by_cases hw : w ∈ K
    · rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hT w hw) 2
    · rw [h0 w hw, zero_pow two_ne_zero]
      exact sq_nonneg T
  · rw [setIntegral_const, hvol, smul_eq_mul, mul_comm]

/-- **Variance bound.** The Green variance of a test supported in the image of `K`, with density at
most `T` on `K`, is at most `2π e² T² (b-a) e` on every subdomain. -/
theorem greenCov_le {A B : Window} (hf : bankChart (points A) r f) (hBA : B ≤ A) (φ : Test U)
    {K : Set ℂ} (hK : IsCompact K) {a b e s T : ℝ} (hab : a ≤ b) (he : 0 ≤ e) (hs : s < r)
    (hKR : K ⊆ bankRect a b e) (hR : bankRect a b e ⊆ ball 0 s) (hφ : tsupport φ ⊆ f '' K)
    (hT : ∀ w ∈ K, |pull f φ w| ≤ T) (t : ℝ) :
    greenCov (points B) (t • φ : Test U) (t • φ : Test U) ≤
      t ^ 2 * (2 * Real.pi * e ^ 2 * (T ^ 2 * ((b - a) * e))) := by
  have hRr : bankRect a b e ⊆ halfDisk r := fun w hw => ⟨hw.2.1, ball_subset_ball hs.le (hR hw)⟩
  obtain ⟨ψ, h1, h2, h3, h4⟩ := exists_pull hf φ hK (hKR.trans hRr) hφ
  have hts : tsupport (t • ψ : Test (hCap r)) ⊆ bankRect a b e := by
    refine (closure_minimal (fun w hw => ?_) hK.isClosed).trans hKR
    by_contra h
    exact hw (by show t • ψ w = 0; rw [h4 w h, smul_zero])
  have h := (bankPush_cov_le hf hBA (t • ψ) hab he hs hR hts).2
  have e1 : ((confPushTest (bankBijection hf) (t • ψ) : Test (bankImage hf)) : ℂ → ℝ) =
      (t • φ : Test U) := by
    rw [map_smul]
    funext z
    show t • (confPushTest (bankBijection hf) ψ : Test (bankImage hf)) z = t • φ z
    rw [h1]
  rw [e1] at h
  refine h.trans ?_
  have hint : ∫ z, ((t • ψ : Test (hCap r)) z) ^ 2 ≤ t ^ 2 * (T ^ 2 * ((b - a) * e)) := by
    have e2 : ∀ z, ((t • ψ : Test (hCap r)) z) ^ 2 = t ^ 2 * ψ z ^ 2 := fun z => by
      show (t • ψ z) ^ 2 = _
      rw [smul_eq_mul, mul_pow]
    simp_rw [e2]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_sq_le ψ.continuous ψ.hasCompactSupport hab he hKR
      (fun w hw => by rw [h3 w (hRr (hKR hw))]; exact hT w hw) h4) (sq_nonneg t)
  calc 2 * Real.pi * e ^ 2 * ∫ z, ((t • ψ : Test (hCap r)) z) ^ 2
      ≤ 2 * Real.pi * e ^ 2 * (t ^ 2 * (T ^ 2 * ((b - a) * e))) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = _ := by ring

end IGBlueprint.Lib.N25_5Fin
