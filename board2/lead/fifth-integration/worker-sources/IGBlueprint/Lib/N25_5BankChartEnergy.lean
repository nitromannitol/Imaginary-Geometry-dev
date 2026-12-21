import IGBlueprint.Lib.N25_5BankPull
import IGBlueprint.Lib.N25_5BankRectangle
import InteractingSLE.Spec.Sobolev.GFFRegularity
import IGBlueprint.Lib.N30_2AnnulusPairing

/-! The zero-trace rectangular Poincaré bound through an actual
prime-end conformal chart. Dirichlet energy contracts under the chart
restriction, including arbitrarily irregular original banks. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal
open IGBlueprint QuantumZipper QuantumZipper.K3 LQGMetric

open scoped N25Bank

namespace IGBlueprint.Lib.N25_5BankChartEnergy

open N25_5BankRectangle N25_5BankPull

/-- The actual frozen bank chart is conformal onto its open image. -/
theorem bankChart_conformal {A : Set ℂ} {r : ℝ} {f : ℂ → ℂ} (hf : BankChartHyp[A, r, f]) :
    IsConformalOnto f (halfDisk r) (f '' halfDisk r) := by
  have hD : IsOpen (halfDisk r) := isOpen_H.inter isOpen_ball
  exact ⟨hD,hf.2.1,hf.2.2.1,rfl,fun w hw => QuantumZipper.CA.deriv_ne_zero_of_injOn hD hf.2.1 hf.2.2.1 hw⟩

/-- The gradient integral in a bank rectangle contracts under conformal
substitution whenever the localized pullback agrees there to first order. -/
theorem bankChart_collar_energy_le {A : Set ℂ} {r : ℝ} {f : ℂ → ℂ}
    (hf : BankChartHyp[A, r, f]) {u v : ℂ → ℝ} (hu : smooth u) (hv : smooth v)
    (huK : HasCompactSupport u) (hvK : HasCompactSupport v) {a b e : ℝ}
    (hRectD : bankRect a b e ⊆ halfDisk r)
    (hvfd : ∀ w ∈ bankRect a b e, fderiv ℝ v w = fderiv ℝ (u ∘ f) w) :
    (∫ w in bankRect a b e, ‖fderiv ℝ v w‖^2) ≤ ∫ w, ‖fderiv ℝ u w‖^2 := by
  have hDint : Integrable (fun w => ‖fderiv ℝ u w‖^2) :=
    N30_2AnnulusPairing.integrable_deriv_sq (hu.of_le (by simp)) huK
  have hvInt : Integrable (fun w => ‖fderiv ℝ v w‖^2) :=
    N30_2AnnulusPairing.integrable_deriv_sq (hv.of_le (by simp)) hvK
  have hlin : (∫⁻ w in bankRect a b e, ENNReal.ofReal (‖fderiv ℝ v w‖^2)) ≤ ∫⁻ w, ENNReal.ofReal (‖fderiv ℝ u w‖^2) := by
    calc
      _ = ∫⁻ w in bankRect a b e, ENNReal.ofReal (‖fderiv ℝ (u ∘ f) w‖^2) :=
        setLIntegral_congr_fun (measurableSet_bankRect _ _ _) (fun w hw => by rw [hvfd w hw])
      _ ≤ ∫⁻ w in halfDisk r, ENNReal.ofReal (‖fderiv ℝ (u ∘ f) w‖^2) := lintegral_mono_set hRectD
      _ = ∫⁻ w in f '' halfDisk r, ENNReal.ofReal (‖fderiv ℝ u w‖^2) := lintegral_norm_fderiv_sq_comp (bankChart_conformal hf) hu
      _ ≤ _ := (lintegral_mono_set (subset_univ _)).trans_eq (by rw [Measure.restrict_univ])
  rw [← ofReal_integral_eq_lintegral_ofReal hvInt.restrict (ae_of_all _ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hDint (ae_of_all _ fun _ => sq_nonneg _)] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)).1 hlin

/-- A bank-chart pullback has the squared-width local collar estimate
for all compact smooth original energy tests, through arbitrary
conformal charts of genuine prime-end banks. -/
theorem bankChart_collar_sq_le {A : Set ℂ} {r : ℝ} {f : ℂ → ℂ} (hf : BankChartHyp[A, r, f])
    {u : ℂ → ℝ} (hu : u ∈ zeroSpace A) {a b e s : ℝ} (hab : a ≤ b) (he : 0 ≤ e)
    (hs : s < r) (hRect : bankRect a b e ⊆ ball 0 s) :
    ∫ w in bankRect a b e, (u (f w))^2 ≤ e^2*(∫ w, ‖fderiv ℝ u w‖^2) := by
  let W : TopologicalSpace.Opens ℂ := ⟨ball 0 r,isOpen_ball⟩
  obtain ⟨ζ,_,hζone⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D := W) (isCompact_closedBall 0 s) (closedBall_subset_ball hs)
  let v := bankPullCut r f ζ u
  have hv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v := smooth_bankPullCut hf ζ.contDiff ζ.tsupport_subset hu
  have hvK : HasCompactSupport v := hasCompactSupport_bankPullCut ζ.hasCompactSupport
  have hv0 : ∀ x ∈ Icc a b, v (x:ℂ) = 0 := fun x _ => bankPullCut_real r f ζ u x
  have hRectD : bankRect a b e ⊆ halfDisk r := by
    intro w hw
    have hw' : w.re ∈ Ioc a b ∧ w.im ∈ Ioc 0 e := hw
    exact ⟨hw'.2.1,ball_subset_ball hs.le (hRect hw)⟩
  have hvEq (w : ℂ) (hw : w ∈ bankRect a b e) : v w = u (f w) := by
    change bankPullCut r f ζ u w = _
    rw [bankPullCut,indicator_of_mem (hRectD hw),hζone (ball_subset_closedBall (hRect hw))]
    change (1 : ℝ) * u (f w) = _
    exact one_mul _
  have hvfd (w : ℂ) (hw : w ∈ bankRect a b e) : fderiv ℝ v w = fderiv ℝ (u ∘ f) w := by
    apply Filter.EventuallyEq.fderiv_eq
    have hD : IsOpen (halfDisk r) := isOpen_H.inter isOpen_ball
    filter_upwards [hD.mem_nhds (hRectD hw),isOpen_ball.mem_nhds (hRect hw)] with y hyD hyS
    change bankPullCut r f ζ u y = u (f y)
    rw [bankPullCut,indicator_of_mem hyD,hζone (ball_subset_closedBall hyS)]
    change (1 : ℝ) * u (f y) = _
    exact one_mul _
  have hreal := bankChart_collar_energy_le hf hu.1 hv hu.2.1 hvK hRectD hvfd
  have hEq : (∫ w in bankRect a b e, (u (f w))^2) = ∫ w in bankRect a b e, v w^2 :=
    setIntegral_congr_fun (measurableSet_bankRect _ _ _) (fun w hw => by rw [hvEq w hw])
  rw [hEq]
  exact (bank_rectangle_poincare (hv.of_le (by simp)) hab he hv0).trans (mul_le_mul_of_nonneg_left hreal (sq_nonneg _))

end IGBlueprint.Lib.N25_5BankChartEnergy
