import IGBlueprint.Lib.WeakReflect
import IGBlueprint.Lib.N7_3FinTrav
import LQGMetric.Field.MarkovGermVer3A
import QuantumZipper.Proofs.GFF.K3.Conformal
import IGBlueprint.Bands

/-!
# Node 9.3: the logarithmic cutoff in a conformal chart

`cut_energy`: a smooth compactly supported function read in a conformal chart of the open strip has
weak partial derivatives there, and its energy is at most the energy of the function.
`exists_cut`: a cutoff equal to `1` near a point and `0` away from it, with small energy.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal Real

namespace IGBlueprint.Lib.N9_3Fin

open IGBlueprint

theorem isOpen_Sopen : IsOpen Sopen :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

theorem points_SWin : points SWin = Sopen := isOpen_Sopen.interior_eq

/-- A function that is smooth on the window has its derivatives as weak partials. -/
theorem weak_of_contDiffOn {U : Window} {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f (points U)) (v : ℂ)
    (hi : IntegrableOn (fun z => (fderiv ℝ f z v) ^ 2) (points U)) :
    WeakPartial U f (fun z => fderiv ℝ f z v) v := by
  refine ⟨hi, fun φ => ?_⟩
  have hU : IsOpen (points U) := U.isOpen
  have hφ : ContDiff ℝ 1 φ := φ.contDiff.of_le (by exact_mod_cast le_top)
  have hsub : tsupport φ ⊆ points U := φ.tsupport_subset
  have hfa : ∀ z ∈ tsupport φ, ContDiffAt ℝ 1 f z := fun z hz =>
    (hf z (hsub hz)).contDiffAt (hU.mem_nhds (hsub hz))
  have hfd : ∀ z ∈ tsupport φ, ContinuousAt (fun z => fderiv ℝ f z v) z := fun z hz =>
    ((hfa z hz).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hφd : Continuous fun z => fderiv ℝ φ z v :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have mk : ∀ {a b : ℂ → ℝ}, (∀ z ∈ tsupport φ, ContinuousAt a z) → Continuous b →
      tsupport b ⊆ tsupport φ → Integrable fun z => a z * b z := by
    intro a b ha hb hs
    have hbc : HasCompactSupport b :=
      HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport (subset_closure.trans hs)
    refine Continuous.integrable_of_hasCompactSupport ?_ hbc.mul_left
    refine continuous_of_tsupport fun z hz => ?_
    exact (ha z (hs (tsupport_mul_subset_right hz))).mul hb.continuousAt
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (mk hfd hφ.continuous subset_rfl)
    (mk (fun z hz => (hfa z hz).continuousAt) hφd (tsupport_fderiv_apply_subset ℝ v))
    (mk (fun z hz => (hfa z hz).continuousAt) hφ.continuous subset_rfl)
    (fun z hz => (hfa z hz).differentiableAt one_ne_zero)
    (fun z _ => hφ.differentiable one_ne_zero z)

/-- **The energy of a cutoff in a conformal chart.** -/
theorem cut_energy {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G Sopen) (hi : InjOn G Sopen) {u : ℂ → ℝ}
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (hc : HasCompactSupport u) {f : ℂ → ℝ}
    (hf : ∀ z ∈ Sopen, f z = u (G z)) {E : ℝ} (hE : ∫ z, ‖fderiv ℝ u z‖ ^ 2 ≤ E) :
    CutoffEnergy SWin f E := by
  have hconf : QuantumZipper.K3.IsConformalOnto G Sopen (G '' Sopen) :=
    ⟨isOpen_Sopen, hG, hi, rfl, fun z hz =>
      QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_Sopen hG hi hz⟩
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by exact_mod_cast le_top)
  have hue : ∀ z ∈ Sopen, f =ᶠ[𝓝 z] u ∘ G := fun z hz =>
    Filter.eventually_of_mem (isOpen_Sopen.mem_nhds hz) hf
  have hfs : ContDiffOn ℝ 1 f Sopen := by
    refine ContDiffOn.congr (f := u ∘ G) ?_ hf
    exact (hu.comp_contDiffOn hconf.contDiffOn).of_le (by exact_mod_cast le_top)
  have huc : Continuous fun z => ‖fderiv ℝ u z‖ ^ 2 :=
    (hu1.continuous_fderiv one_ne_zero).norm.pow 2
  have hui : Integrable fun z => ‖fderiv ℝ u z‖ ^ 2 :=
    huc.integrable_of_hasCompactSupport (PlaneCover.hasCompactSupport_of_le (hc.fderiv (𝕜 := ℝ))
      fun z hz => by simp [hz])
  have h1 : ∫⁻ z in Sopen, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) ≤ ENNReal.ofReal E := by
    calc _ = ∫⁻ z in Sopen, ENNReal.ofReal (‖fderiv ℝ (u ∘ G) z‖ ^ 2) :=
          setLIntegral_congr_fun isOpen_Sopen.measurableSet fun z hz => by
            rw [(hue z hz).fderiv_eq]
      _ = ∫⁻ w in G '' Sopen, ENNReal.ofReal (‖fderiv ℝ u w‖ ^ 2) :=
          QuantumZipper.K3.lintegral_norm_fderiv_sq_comp hconf hu
      _ ≤ ∫⁻ w, ENNReal.ofReal (‖fderiv ℝ u w‖ ^ 2) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (∫ w, ‖fderiv ℝ u w‖ ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal hui (.of_forall fun _ => sq_nonneg _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hE
  have hm : Measurable fun z => ‖fderiv ℝ f z‖ ^ 2 := (measurable_fderiv ℝ f).norm.pow_const 2
  have hfi : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) Sopen := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)]
    exact h1.trans_lt ENNReal.ofReal_lt_top
  have hE0 : 0 ≤ E := (integral_nonneg fun _ => sq_nonneg _).trans hE
  have hsq : ∀ z, ‖fderiv ℝ f z‖ ^ 2 = (fderiv ℝ f z 1) ^ 2 + (fderiv ℝ f z Complex.I) ^ 2 :=
    fun z => QuantumZipper.K3.norm_sq_clm_complex _
  have hpi : ∀ v : ℂ, (∀ z, (fderiv ℝ f z v) ^ 2 ≤ ‖fderiv ℝ f z‖ ^ 2) →
      IntegrableOn (fun z => (fderiv ℝ f z v) ^ 2) Sopen := fun v hv => by
    refine hfi.mono' ((measurable_fderiv_apply_const ℝ f v).pow_const 2).aestronglyMeasurable
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hv z
  have hp := points_SWin
  refine ⟨fun z => fderiv ℝ f z 1, fun z => fderiv ℝ f z Complex.I,
    weak_of_contDiffOn (by rw [hp]; exact hfs) 1 (by
      rw [hp]; exact hpi 1 fun z => by rw [hsq]; nlinarith [sq_nonneg (fderiv ℝ f z Complex.I)]),
    weak_of_contDiffOn (by rw [hp]; exact hfs) Complex.I (by
      rw [hp]; exact hpi Complex.I fun z => by rw [hsq]; nlinarith [sq_nonneg (fderiv ℝ f z 1)]), ?_⟩
  rw [hp]
  simp only [← hsq]
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _) hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hE0 h1

/-- **The logarithmic cutoff**: `1` on `B̄(x, v)`, `0` off `B(x, R)`. -/
theorem exists_cut {E : ℝ} (hE : 0 < E) : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ (x : ℂ) (R : ℝ), 0 < R →
    ∃ u : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u ∧ HasCompactSupport u ∧
      (∀ z ∈ Metric.closedBall x (η * R), u z = 1) ∧ (∀ z ∉ Metric.ball x R, u z = 0) ∧
      ∫ z, ‖fderiv ℝ u z‖ ^ 2 ≤ E := by
  set A := 2 * Real.pi * QuantumZipper.K3.logCutoffConst ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  set L := A / E + 1 with hL
  have hL0 : 0 < L := by positivity
  refine ⟨Real.exp (-L), Real.exp_pos _, by rw [Real.exp_lt_one_iff]; linarith, fun x R hR => ?_⟩
  set r := Real.exp (-L) * R / 2 with hr
  have hr0 : 0 < r := by positivity
  have h2r : 2 * r = Real.exp (-L) * R := by rw [hr]; ring
  have hrR : 2 * r < R := by
    rw [h2r]
    have : Real.exp (-L) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    nlinarith
  have hc := LQGMetric.MarkovGermVer.contDiff_logInf hr0 hrR
  set T : ℂ ≃ₜ ℂ := Homeomorph.addRight (-x) with hT
  refine ⟨fun z => LQGMetric.MarkovGermVer.logInf r R (z + -x), hc.comp (contDiff_id.add
    contDiff_const), (LQGMetric.MarkovGermVer.hasCompactSupport_logInf hr0 hrR).comp_homeomorph T,
    fun z hz => ?_, fun z hz => ?_, ?_⟩
  · refine LQGMetric.MarkovGermVer.logInf_eq_one hr0 hrR ?_
    rw [h2r, ← sub_eq_add_neg, ← dist_eq_norm]
    exact hz
  · refine LQGMetric.MarkovGermVer.logInf_eq_zero hr0 hrR ?_
    rw [← sub_eq_add_neg, ← dist_eq_norm]
    exact not_lt.1 hz
  · simp only [fderiv_comp_add_right]
    rw [integral_add_right_eq_self (fun z => ‖fderiv ℝ (LQGMetric.MarkovGermVer.logInf r R) z‖ ^ 2)]
    refine (LQGMetric.MarkovGermVer.integral_norm_fderiv_logInf_sq_le hr0 hrR).trans ?_
    have h1 : R / (2 * r) = Real.exp L := by
      rw [h2r, Real.exp_neg]
      field_simp
    rw [h1, Real.log_exp, div_le_iff₀ hL0]
    have : E * L = A + E := by rw [hL]; field_simp
    linarith

end IGBlueprint.Lib.N9_3Fin
