import IGBlueprint.Lib.N25_5BankDenseMoment
import IGBlueprint.Lib.N25_5BankL2
import SupercriticalConformalCovariance.Reversal.Inverse

/-! From the fixed countable physical characters to the pathwise bound
for all tests in a genuine bank chart. Compact supports are chosen from
one countable deterministic family before any observation is made. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric TopologicalSpace
open scoped ENNReal Distributions
open IGBlueprint LQGMetric QuantumZipper
open SupercriticalConformalCovariance SupercriticalConformalCovariance.Reversal
open SmallGammaGeodesics.CC

open scoped N25Bank

namespace IGBlueprint.Lib.N25_5BankKernelBound

open N25_5BankRectangle N25_5BankPairing N25_5BankCovariance N25_5BankDenseMoment

/-- The support of the actual conformally pushed test lies in the image
of its original compact support. -/
theorem tsupport_push_subset {V W : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f V W) (ψ : Test V) :
    tsupport (confPushTest hf ψ) ⊆ f '' tsupport ψ := by
  let g := Function.invFunOn f (points V)
  have hg : IsConformalBijection g W V := inverse_conformal hf
  have hleft : ∀ z ∈ points W, f (g z) = z := by
    intro z hz
    have hz' : z ∈ f '' (V : Set ℂ) := by rw [hf.2.image_eq]; exact hz
    exact Function.invFunOn_eq hz'
  change tsupport (confPullFun g (points W) ψ) ⊆ _
  exact tsupport_confPullFun_subset W.isOpen hg.1 hg.2.injOn hleft ψ.hasCompactSupport
    (hg.2.image_eq.symm ▸ ψ.tsupport_subset)

/-- Simultaneous rational characters on the physical compact family. -/
def BankChars {U : Window} (μ : Measure (Fld U)) (B : Window) : Prop :=
  ∀ (s : SupportIdx U) (n : ℕ) (q : ℚ),
    (∫ T, cis (T ((q : ℝ) • supportTest s n)) ∂μ) =
      charGaussian 0 (greenCov (points B) ((q : ℝ) • supportTest s n : Test U) ((q : ℝ) • supportTest s n : Test U))

/-- The kernel bound holds for every test compactly supported in an open
subrectangle of the collar. No chart-dependent exceptional set is taken. -/
theorem bankKernel_sq_le {U A B : Window} {r : ℝ} {f : ℂ → ℂ}
    (hf : BankChartHyp[points A, r, f]) (hAU : A ≤ U) (hBA : B ≤ A)
    (μ : Measure (Fld U)) [IsProbabilityMeasure μ] (hc : BankChars μ B)
    {a b e s : ℝ} (hab : a ≤ b) (he : 0 ≤ e) (hs : s < r) (hRect : bankRect a b e ⊆ ball 0 s)
    {O : Set ℂ} (hO : IsOpen O) (hOV : O ⊆ points (hCap r)) (hOR : O ⊆ bankRect a b e)
    (ψ : Test (hCap r)) (hψ : tsupport ψ ⊆ O) :
    (∫⁻ T, ENNReal.ofReal ((T ((TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := bankImage hf) (Ω₂ := U)) (confPushTest (bankBijection hf) ψ)))^2) ∂μ) ≤
      ENNReal.ofReal (2*Real.pi*e^2*(∫ z, (ψ z)^2)) := by
  let V := hCap r
  let W := bankImage hf
  let F := bankBijection hf
  have hW : W ≤ A := image_subset_iff.2 hf.2.2.2.1
  let ρ := confPushTest F ψ
  have hWO : IsOpen (f '' O) := QuantumZipper.CA.isOpen_image_of_injOn V.isOpen F.1 F.2.injOn hO hOV
  have hfW : f '' points V = points W := F.2.image_eq
  have hOU : f '' O ⊆ points U := (image_mono hOV).trans (by rw [hfW]; exact hW.trans hAU)
  obtain ⟨j,hj,hjO⟩ := exists_supportIdx ρ.hasCompactSupport.isCompact hWO
    ((tsupport_push_subset F ψ).trans (image_mono hψ)) hOU
  have hjW : (supportK j : Set ℂ) ⊆ points W := hjO.trans (by rw [← hfW]; exact image_mono hOV)
  let L := (confPushTest (inverse_conformal F)).comp (TestFunction.ofSupportedInCLM ℝ hjW)
  have hLS (p : 𝓓^{⊤}_{supportK j}(ℂ,ℝ)) : tsupport (L p) ⊆ O := by
    let χ : Test W := TestFunction.ofSupportedIn hjW p
    change tsupport (confPushTest (inverse_conformal F) χ) ⊆ O
    refine (tsupport_push_subset (inverse_conformal F) χ).trans ?_
    rintro _ ⟨z,hz,rfl⟩
    have hzj : z ∈ (supportK j : Set ℂ) := p.tsupport_subset hz
    obtain ⟨w,hw,rfl⟩ := hjO hzj
    rw [F.2.injOn.leftInvOn_invFunOn (hOV hw)]
    exact hw
  have hInv (p : 𝓓^{⊤}_{supportK j}(ℂ,ℝ)) :
      confPushTest F (L p) = TestFunction.ofSupportedIn hjW p := confPushTest_inverse_right F _
  let C (p : 𝓓^{⊤}_{supportK j}(ℂ,ℝ)) := 2*Real.pi*e^2*(∫ z, (L p z)^2)
  have hC : Continuous C := by
    have hK : volume (bankRect a b e) ≠ ⊤ := ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hRect)
    exact (N25_5BankL2.continuous_sqIntegral L.continuous hK (fun p => (hLS p).trans hOR)).const_mul _
  have hb (n : ℕ) : (∫⁻ T, ENNReal.ofReal ((T (supportTest j n))^2) ∂μ) ≤ ENNReal.ofReal (C (supportSeq j n)) := by
    let p := supportSeq j n
    let χ := L p
    let φ := supportTest j n
    have hfφ : (confPushTest F χ : ℂ → ℝ) = φ := by
      change (confPushTest F (L p) : ℂ → ℝ) = _
      rw [hInv]
      rfl
    have hχ := bankPush_cov_le hf hBA χ hab he hs hRect ((hLS p).trans hOR)
    change 0 ≤ greenCov (points B) (confPushTest F χ) (confPushTest F χ) ∧ _ at hχ
    rw [hfφ] at hχ
    have ha (q : ℚ) : (∫ T, cis ((q : ℝ) * T φ) ∂μ) =
        charGaussian 0 ((q : ℝ)^2 * greenCov (points B) φ φ) := by
      have hfun : (fun T : Fld U => cis ((q : ℝ) * T φ)) = fun T => cis (T ((q : ℝ) • φ)) := by
        funext T
        rw [map_smul,smul_eq_mul]
      rw [hfun,hc j n q]
      have heq := bankPush_cov_smul_self hf hBA χ hab he hs hRect ((hLS p).trans hOR) (q : ℝ)
      change greenCov (points B) ((q : ℝ) • (confPushTest F χ : ℂ → ℝ)) ((q : ℝ) • (confPushTest F χ : ℂ → ℝ)) = _ at heq
      rw [hfφ] at heq
      change charGaussian 0 (greenCov (points B) ((q : ℝ) • (φ : ℂ → ℝ)) ((q : ℝ) • (φ : ℂ → ℝ))) = _
      rw [heq]
    obtain ⟨hint,hval⟩ := N25_5BankKernelMoment.sqMoment_of_rat_char (measurable_distOn_apply φ) hχ.1 ha
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun T => sq_nonneg (T φ)),hval]
    exact ENNReal.ofReal_le_ofReal hχ.2
  let p : 𝓓^{⊤}_{supportK j}(ℂ,ℝ) :=
    ⟨ρ,ρ.contDiff,fun z hz => image_eq_zero_of_notMem_tsupport (fun hzρ => hz (hj hzρ))⟩
  have hpW : TestFunction.ofSupportedIn hjW p = ρ := by ext z; rfl
  have hpU : TestFunction.ofSupportedIn j.2 p = (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := W) (Ω₂ := U)) ρ := by
    ext z
    change ρ z = (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := W) (Ω₂ := U)) ρ z
    simp [TestFunction.monoCLM_apply, hW.trans hAU]
  have hp : L p = ψ := by
    change confPushTest (inverse_conformal F) (TestFunction.ofSupportedIn hjW p) = ψ
    rw [hpW,confPushTest_inverse_left]
  have hfinal := lintegral_sq_le_of_dense j μ hC hb p
  rw [hpU] at hfinal
  simpa only [C,hp] using hfinal

end IGBlueprint.Lib.N25_5BankKernelBound
