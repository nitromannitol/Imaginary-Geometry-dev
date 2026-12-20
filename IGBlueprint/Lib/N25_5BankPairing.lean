import IGBlueprint.Lib.N25_5BankChartEnergy
import SupercriticalConformalCovariance.ZBConformal.PositivePart

/-! Dirichlet pairing against compact smooth chart tests and their
positive or negative densities at an exposed bank. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal
open IGBlueprint QuantumZipper QuantumZipper.K3 LQGMetric
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

open scoped N25Bank

namespace IGBlueprint.Lib.N25_5BankPairing

open N25_5BankRectangle N25_5BankPull N25_5BankChartEnergy N30_2AnnulusPairing

private theorem integrable_sq_of_compact {g : ℂ → ℝ} (hg : Continuous g) (hgK : HasCompactSupport g) :
    Integrable (fun w => g w^2) := by
  have hK : HasCompactSupport (fun w => g w^2) :=
    hgK.comp_left (g := fun t : ℝ => t^2) (by norm_num)
  exact (hg.pow 2).integrable_of_hasCompactSupport hK

/-- Squared Cauchy–Schwarz on the rectangle for continuous compact
functions. -/
theorem bank_pair_sq {v g : ℂ → ℝ} (hv : Continuous v) (hg : Continuous g)
    (hvK : HasCompactSupport v) (hgK : HasCompactSupport g)
    {a b e : ℝ} (hgs : tsupport g ⊆ bankRect a b e) :
    (∫ w, v w*g w)^2 ≤ (∫ w in bankRect a b e, v w^2)*(∫ w, g w^2) := by
  let D := bankRect a b e
  let ν : Measure ℂ := volume.restrict D
  have hD := measurableSet_bankRect a b e
  have hvgi : Integrable (fun w => v w*g w) :=
    (hv.mul hg).integrable_of_hasCompactSupport hgK.mul_left
  have hvi : Integrable (fun w => v w^2) :=
    integrable_sq_of_compact hv hvK
  have hgi : Integrable (fun w => g w^2) :=
    integrable_sq_of_compact hg hgK
  have h₁ := ofReal_pair_sq_le hvgi hD hgs
  let p (w : ℂ) := ENNReal.ofReal |v w|
  let q (w : ℂ) := ENNReal.ofReal |g w|
  have hp : Measurable p := ENNReal.measurable_ofReal.comp hv.abs.measurable
  have hq : Measurable q := ENNReal.measurable_ofReal.comp hg.abs.measurable
  have hpq (w : ℂ) : p w*q w = ENNReal.ofReal |v w*g w| := by
    rw [abs_mul,ENNReal.ofReal_mul (abs_nonneg _)]
  have hp2 (w : ℂ) : p w^2 = ENNReal.ofReal (v w^2) := by
    change (ENNReal.ofReal |v w|)^2 = _
    rw [← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
  have hq2 (w : ℂ) : q w^2 = ENNReal.ofReal (g w^2) := by
    change (ENNReal.ofReal |g w|)^2 = _
    rw [← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
  have h₂ := lintegral_mul_sq_le (μ := ν) hp.aemeasurable hq.aemeasurable
  simp only [hpq,hp2,hq2,ν,D] at h₂
  have hm : (∫⁻ w in D, ENNReal.ofReal (g w^2)) ≤ ∫⁻ w, ENNReal.ofReal (g w^2) :=
    (lintegral_mono_set (subset_univ D)).trans_eq (by rw [Measure.restrict_univ])
  have h := h₁.trans (h₂.trans (mul_le_mul_of_nonneg_left hm zero_le))
  rw [← ofReal_integral_eq_lintegral_ofReal hvi.restrict (ae_of_all _ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun _ => sq_nonneg _),
    ← ENNReal.ofReal_mul (integral_nonneg fun _ => sq_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _))).1 h

/-- Actual pulled-back energy pairing against a continuous compact
collar density, with the squared-width energy estimate. -/
theorem bankChart_pair_sq {A : Set ℂ} {r : ℝ} {f : ℂ → ℂ} (hf : BankChartHyp[A, r, f])
    {u g : ℂ → ℝ} (hu : u ∈ zeroSpace A) (hg : Continuous g) (hgK : HasCompactSupport g)
    {a b e s : ℝ} (hab : a ≤ b) (he : 0 ≤ e) (hs : s < r)
    (hRect : bankRect a b e ⊆ ball 0 s) (hgS : tsupport g ⊆ bankRect a b e) :
    (∫ w, u (f w)*g w)^2 ≤ e^2*(∫ w, ‖fderiv ℝ u w‖^2)*(∫ w, g w^2) := by
  let W : Window := ⟨ball 0 r,isOpen_ball⟩
  obtain ⟨ζ,_,hζone⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D := W)
    (isCompact_closedBall 0 s) (closedBall_subset_ball hs)
  let v := bankPullCut r f ζ u
  have hv : smooth v := smooth_bankPullCut hf ζ.contDiff ζ.tsupport_subset hu
  have hvK : HasCompactSupport v := hasCompactSupport_bankPullCut ζ.hasCompactSupport
  have hvEq (w : ℂ) (hw : w ∈ bankRect a b e) : v w = u (f w) := by
    have hw' : w.re ∈ Ioc a b ∧ w.im ∈ Ioc 0 e := hw
    have hwD : w ∈ halfDisk r := ⟨hw'.2.1,ball_subset_ball hs.le (hRect hw)⟩
    change bankPullCut r f ζ u w = _
    rw [bankPullCut,indicator_of_mem hwD,hζone (ball_subset_closedBall (hRect hw))]
    change (1 : ℝ)*u (f w) = _
    exact one_mul _
  have hEq : (∫ w, u (f w)*g w) = ∫ w, v w*g w := by
    apply integral_congr_ae
    filter_upwards with w
    by_cases hw : w ∈ bankRect a b e
    · rw [hvEq w hw]
    · rw [show g w = 0 from image_eq_zero_of_notMem_tsupport (fun h => hw (hgS h)),mul_zero,mul_zero]
  have hSq : (∫ w in bankRect a b e, v w^2) = ∫ w in bankRect a b e, (u (f w))^2 :=
    setIntegral_congr_fun (measurableSet_bankRect _ _ _) (fun w hw => by rw [hvEq w hw])
  rw [hEq]
  refine (bank_pair_sq hv.continuous hg hvK hgK hgS).trans ?_
  rw [hSq]
  exact mul_le_mul_of_nonneg_right (bankChart_collar_sq_le hf hu hab he hs hRect)
    (integral_nonneg fun _ => sq_nonneg _)

/-- The actual image window of a bank chart. -/
def bankImage {A : Set ℂ} {r : ℝ} {f : ℂ → ℂ} (hf : BankChartHyp[A, r, f]) : Window :=
  ⟨f '' halfDisk r,QuantumZipper.CA.isOpen_image_of_injOn
    (isOpen_H.inter isOpen_ball) hf.2.1 hf.2.2.1 (isOpen_H.inter isOpen_ball) subset_rfl⟩

/-- A frozen bank chart is a conformal bijection onto this image. -/
theorem bankBijection {A : Set ℂ} {r : ℝ} {f : ℂ → ℂ} (hf : BankChartHyp[A, r, f]) :
    IsConformalBijection f (hCap r) (bankImage hf) := by
  change IsConformalBijection f (interior (halfDisk r)) (f '' halfDisk r)
  have hD : IsOpen (halfDisk r) := isOpen_H.inter isOpen_ball
  rw [hD.interior_eq]
  exact ⟨hf.2.1, mapsTo_image _ _, hf.2.2.1, fun _ h => h⟩

end IGBlueprint.Lib.N25_5BankPairing
