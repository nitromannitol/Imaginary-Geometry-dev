import IGBlueprint.Lib.N31_1FinN2Sp
import IGBlueprint.Lib.N31_1FinN2Stm

/-!
# Node 31.1, piece N2: the charts of the windows

The charts `ex ρ η` are injective on the half discs of radius `Λ`, `Λ η ≤ 1`, and separated windows have disjoint images.
`pull_mean`: the reading of a field with a mean. `Qe_le`: a function bounded by the height has a finite energy.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Classical Filter
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib LQGMetric
open InteractingSLE.GFF (testIncl coe_testIncl)

theorem ex_diff (ρ η : ℝ) (S : Set ℂ) : DifferentiableOn ℂ (ex ρ η) S := by
  unfold ex; fun_prop

theorem ex_eq {ρ σ η θ : ℝ} {v w : ℂ} (h : ex ρ η v = ex σ θ w) :
    ∃ n : ℤ, (ρ : ℂ) + η * v = σ + θ * w + 2 * π * n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, mul_left_cancel₀ Complex.I_ne_zero ?_⟩
  rw [hn]; ring

theorem ex_inj {Λ ρ η : ℝ} (hη : 0 < η) (hs : Λ * η ≤ 1) : InjOn (ex ρ η) (points (hCap Λ)) := by
  intro v hv w hw h
  obtain ⟨n, hn⟩ := ex_eq h
  have hv' := (mem_hd.1 (mem_hcap.1 hv)).2
  have hw' := (mem_hd.1 (mem_hcap.1 hw)).2
  have h1 : (η : ℂ) * (v - w) = ((2 * π * n : ℝ) : ℂ) := by push_cast; linear_combination hn
  have h2 : |2 * π * (n : ℝ)| < 2 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
    calc η * ‖v - w‖ < η * (Λ + Λ) := by
          refine mul_lt_mul_of_pos_left ((norm_sub_le _ _).trans_lt (by linarith)) hη
      _ ≤ 2 := by linarith
  have h3 : n = 0 := by
    by_contra h0
    have h4 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at h2
    nlinarith [Real.pi_gt_three]
  rw [h3] at h1
  have h5 : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη.ne'
  have h6 : v - w = 0 := by simpa [h5] using h1
  exact sub_eq_zero.1 h6

theorem ex_disj {Λ ρ σ η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ)
    (h : ∀ n : ℤ, Λ * (η + θ) < |ρ - σ - 2 * π * n|) :
    Disjoint (ex ρ η '' points (hCap Λ)) (ex σ θ '' points (hCap Λ)) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, e⟩
  obtain ⟨n, hn⟩ := ex_eq e.symm
  have hv' := (mem_hd.1 (mem_hcap.1 hv)).2
  have hw' := (mem_hd.1 (mem_hcap.1 hw)).2
  have h1 : ((ρ - σ - 2 * π * n : ℝ) : ℂ) = θ * w - η * v := by push_cast; linear_combination hn
  have h2 := h n
  rw [← Real.norm_eq_abs, ← Complex.norm_real, h1] at h2
  have h3 : ‖(θ : ℂ) * w - η * v‖ ≤ θ * ‖w‖ + η * ‖v‖ := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hη.le, Real.norm_of_nonneg hθ.le]
  nlinarith [mul_lt_mul_of_pos_left hv' hη, mul_lt_mul_of_pos_left hw' hθ]

theorem dwin_coe : ((dWin : Window) : Set ℂ) = ball (0 : ℂ) 1 := isOpen_ball.interior_eq

theorem ex_maps {Λ ρ η : ℝ} (hη : 0 < η) : MapsTo (ex ρ η) (points (hCap Λ)) (points dWin) := fun v hv => by
  show ex ρ η v ∈ ((dWin : Window) : Set ℂ)
  rw [dwin_coe, mem_ball_zero_iff]
  exact ex_norm_lt hη (mem_hd.1 (mem_hcap.1 hv)).1

theorem dwin_adm : ZBAdmissible dWin := zbAdmissible_of_isBounded (by
  show Bornology.IsBounded ((dWin : Window) : Set ℂ)
  rw [dwin_coe]; exact isBounded_ball)

/-- The reading of a field with a mean. -/
theorem pull_mean {U V A : Window} {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (points U)) (hA : A ≤ V) {L M : ℂ → ℝ} (hL : ContinuousOn L (points A))
    (hM : ContinuousOn M (points U)) (T : Fld U) {S : Fld V} (hS : ∀ φ, S φ = T (psh U hd hi φ)) :
    pullAdd A f L (T + regular U M) = restrictField A S + regular A fun v => M (f v) + L v := by
  have hMf : ContinuousOn (fun v => M (f v)) (points A) :=
    (hM.comp hd.continuousOn hm).mono hA
  have hle : img f hd hi ≤ U := image_subset_iff.2 hm
  rw [reg_add hMf hL]
  refine N25_2.fld_ext fun φ => ?_
  rw [pull_psh hd hi hm hA hL, _root_.add_apply, _root_.add_apply, _root_.add_apply, restr_apply hA, hS,
    N25_2.regular_apply (hM.locallyIntegrableOn U.isOpen.measurableSet),
    N25_2.regular_apply (hMf.locallyIntegrableOn A.isOpen.measurableSet),
    N25_2.regular_apply (hL.locallyIntegrableOn A.isOpen.measurableSet), add_assoc]
  congr 2
  unfold psh
  rw [coe_testIncl hle, SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest (img_bij hd hi) _ M, coe_testIncl hA]

theorem Qe_le {g : ℂ → ℝ} (hg : ∀ v ∈ halfDisk 4, |g v| ≤ v.im) : Qe g ≤ ENNReal.ofReal ar := by
  rw [← ar_spec.2]
  calc Qe g ≤ ∫⁻ _z in halfDisk 4, 1 := by
        refine setLIntegral_mono' (isOpen_hd 4).measurableSet fun z hz => ?_
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal (div_le_one_of_le₀ ?_ (sq_nonneg _))
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg z hz) 2
    _ = volume (halfDisk 4) := by simp

end IGBlueprint.Lib.N31_1Fin
