import IGBlueprint.Lib.N43_3FinRstMap
import IGBlueprint.Lib.N27_6FinFlt

/-!
# Node 27.6: distortion near the diameter of a half disk

`koe`: for a univalent map `F` of a half disk, a continuous argument of `F'` grows at most logarithmically at the diameter, and the
image contains a ball around `F z` whose radius is a power of the height of `z`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint
open QuantumZipper.CA.Koebe (koebeDistExp koebeDistExp_pos mul_norm_deriv2_le koebeCovConst koebeCovConst_mul_le_infDist)

section
variable {O : Set ℂ} (hO : IsOpen O) {F ℓ : ℂ → ℂ} (hd : DifferentiableOn ℂ F O) (hi : InjOn F O) (hl : ContinuousOn ℓ O)
  (he : ∀ y ∈ O, cexp (ℓ y) = deriv F y)
include hO hd hi hl he

omit hi in
theorem klog_diff : DifferentiableOn ℂ ℓ O := by
  intro y hy
  have h1 : DifferentiableAt ℂ (deriv F) y := (hd.deriv hO).differentiableAt (hO.mem_nhds hy)
  have h3 : HasStrictDerivAt cexp (cexp (ℓ y)) (ℓ y) := Complex.hasStrictDerivAt_exp _
  have h4 := h3.to_localInverse (Complex.exp_ne_zero _)
  have h5 : (h3.localInverse _ _ _ (Complex.exp_ne_zero _)) ∘ deriv F =ᶠ[𝓝 y] ℓ := by
    have h6 := h3.eventually_left_inverse (Complex.exp_ne_zero _)
    have h7 := (hl.continuousAt (hO.mem_nhds hy)).eventually h6
    filter_upwards [h7, hO.mem_nhds hy] with v hv hvH
    show h3.localInverse _ _ _ _ (deriv F v) = _
    rw [← he v hvH]; exact hv
  refine (DifferentiableAt.congr_of_eventuallyEq ?_ h5.symm).differentiableWithinAt
  refine DifferentiableAt.comp y ?_ h1
  rw [← he y hy]
  exact h4.hasDerivAt.differentiableAt

theorem klog_deriv {y : ℂ} {r : ℝ} (hr : 0 < r) (hsub : ball y r ⊆ O) : ‖deriv ℓ y‖ ≤ koebeDistExp / r := by
  have hy : y ∈ O := hsub (mem_ball_self hr)
  have h1 := mul_norm_deriv2_le (hd.mono hsub) (hi.mono hsub) hr
  have h2 : deriv (deriv F) y = deriv ℓ y * deriv F y := by
    have h3 : deriv F =ᶠ[𝓝 y] fun v => cexp (ℓ v) := by
      filter_upwards [hO.mem_nhds hy] with v hv using (he v hv).symm
    rw [h3.deriv_eq]
    have h4 : HasDerivAt ℓ (deriv ℓ y) y := ((klog_diff hO hd hl he).differentiableAt (hO.mem_nhds hy)).hasDerivAt
    rw [h4.cexp.deriv, ← he y hy]; ring
  have h5 : deriv F y ≠ 0 := by rw [← he y hy]; exact Complex.exp_ne_zero _
  rw [h2, norm_mul] at h1
  rw [le_div_iff₀ hr]
  have h6 := norm_pos_iff.2 h5
  have : r * ‖deriv ℓ y‖ * ‖deriv F y‖ ≤ koebeDistExp * ‖deriv F y‖ := by linarith
  linarith [le_of_mul_le_mul_right this h6]

theorem klog_up {y : ℂ} {T : ℝ} (hT : 0 ≤ T) (him : 0 < y.im) (hin : ∀ t ∈ Icc (0 : ℝ) T, ball (y + t * I) (y.im + t) ⊆ O) :
    ‖ℓ (y + T * I) - ℓ y‖ ≤ koebeDistExp * (Real.log (y.im + T) - Real.log y.im) := by
  have hdd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t : ℝ => ℓ (y + t * I) - ℓ y) (deriv ℓ (y + t * I) * I) t := fun t ht => by
    have h0 : y + t * I ∈ O := hin t ht (mem_ball_self (by linarith [ht.1]))
    have h1 : HasDerivAt ℓ (deriv ℓ (y + t * I)) (y + t * I) :=
      ((klog_diff hO hd hl he).differentiableAt (hO.mem_nhds h0)).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => y + t * I) I t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add y
    exact (h1.comp t h2).sub_const _
  have hB : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun t => koebeDistExp * (Real.log (y.im + t) - Real.log y.im))
      (koebeDistExp / (y.im + t)) t := fun t ht => by
    have h1 : HasDerivAt (fun t : ℝ => Real.log (y.im + t)) (1 / (y.im + t)) t :=
      ((hasDerivAt_id t).const_add y.im).log (by simp only [id]; linarith)
    have h2 := (h1.sub_const (Real.log y.im)).const_mul koebeDistExp
    rwa [mul_one_div] at h2
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := T)
    (f' := fun t => deriv ℓ (y + t * I) * I) (B' := fun t => koebeDistExp / (y.im + t))
    (fun t ht => (hdd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hdd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp)
    (fun t ht => (hB t ht.1).continuousAt.continuousWithinAt) (fun t ht => (hB t ht.1).hasDerivWithinAt)
    (fun t ht => ?_) ⟨hT, le_rfl⟩
  rw [norm_mul, Complex.norm_I, mul_one]
  exact klog_deriv hO hd hi hl he (by linarith [ht.1]) (hin t (Ico_subset_Icc_self ht))
end

theorem ball_half {R : ℝ} {y : ℂ} {t : ℝ} (hy : y ∈ halfDisk (R / 4)) (ht : t ∈ Icc (0 : ℝ) (R / 4)) :
    ball (y + t * I) (y.im + t) ⊆ halfDisk R := by
  have h1 : 0 < y.im := hy.1
  have h2 := mem_ball_zero_iff.1 hy.2
  have h3 : y.im ≤ ‖y‖ := (le_abs_self _).trans (Complex.abs_im_le_norm y)
  intro v hv
  have h4 := mem_ball_iff_norm.1 hv
  have h5 := (Complex.abs_im_le_norm (v - (y + t * I))).trans_lt h4
  have h6 : (v - (y + t * I)).im = v.im - (y.im + t) := by simp
  rw [h6, abs_lt] at h5
  refine ⟨show 0 < v.im by linarith [h5.1], mem_ball_zero_iff.2 ?_⟩
  have h7 : ‖v‖ ≤ ‖v - (y + t * I)‖ + (‖y‖ + ‖(t * I : ℂ)‖) := by
    calc ‖v‖ = ‖(v - (y + t * I)) + (y + t * I)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
  have h8 : ‖(t * I : ℂ)‖ = t := by simp [abs_of_nonneg ht.1]
  linarith [ht.2]

/-- **Distortion at the diameter.** -/
theorem koe {R : ℝ} (hR : 0 < R) {F : ℂ → ℂ} {α : ℂ → ℝ} (hd : DifferentiableOn ℂ F (halfDisk R)) (hi : InjOn F (halfDisk R))
    (hα : Lift (halfDisk R) F α) : ∃ C : ℝ, 0 < C ∧ ∀ z ∈ halfDisk (R / 4), |α z| ≤ C * (1 + |Real.log z.im|) ∧
      ball (F z) (Real.exp (-(C * (1 + |Real.log z.im|)))) ⊆ F '' halfDisk R := by
  have hO : IsOpen (halfDisk R) := (halfDisk_simply hR).1
  have hne : ∀ y ∈ halfDisk R, deriv F y ≠ 0 := fun y hy => (hα.2 y hy).1
  have hc : ContinuousOn (deriv F) (halfDisk R) := (hd.deriv hO).continuousOn
  let ℓ : ℂ → ℂ := fun y => (Real.log ‖deriv F y‖ : ℂ) + α y * I
  have he : ∀ y ∈ halfDisk R, cexp (ℓ y) = deriv F y := fun y hy => by
    show cexp ((Real.log ‖deriv F y‖ : ℂ) + α y * I) = _
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 (hne y hy))]
    exact (hα.2 y hy).2.symm
  have hl : ContinuousOn ℓ (halfDisk R) :=
    (Complex.continuous_ofReal.comp_continuousOn (hc.norm.log fun y hy => (norm_pos_iff.2 (hne y hy)).ne')).add
      ((Complex.continuous_ofReal.comp_continuousOn hα.1).mul continuousOn_const)
  have hK : IsCompact (closedBall (0 : ℂ) (R / 2) ∩ {y | R / 4 ≤ y.im}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := ℓ) (hl.mono fun y hy =>
    ⟨lt_of_lt_of_le (by linarith : 0 < R / 4) (show R / 4 ≤ y.im from hy.2),
      mem_ball_zero_iff.2 (by linarith [mem_closedBall_zero_iff.1 hy.1])⟩)
  have hC := koebeDistExp_pos
  set D := koebeDistExp with hD
  set A := max B 0 + D * (|Real.log (R / 2)| + 1) with hA
  have hA0 : 0 < A := by positivity
  have hlog : ∀ y ∈ halfDisk (R / 4), ‖ℓ y‖ ≤ A * (1 + |Real.log y.im|) := by
    intro y hy
    have him : 0 < y.im := hy.1
    have hn := mem_ball_zero_iff.1 hy.2
    have h0 : y.im ≤ ‖y‖ := (le_abs_self _).trans (Complex.abs_im_le_norm y)
    have h1 := klog_up hO hd hi hl he (T := R / 4) (by linarith) him fun t ht => ball_half hy ht
    have h2 := hB (y + ((R / 4 : ℝ) : ℂ) * I) ⟨by
      rw [mem_closedBall_zero_iff]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith,
      by show R / 4 ≤ (y + ((R / 4 : ℝ) : ℂ) * I).im; simp; exact him.le⟩
    have h3 : Real.log (y.im + R / 4) ≤ |Real.log (R / 2)| :=
      (Real.log_le_log (by linarith) (by linarith)).trans (le_abs_self _)
    have h4 := neg_abs_le (Real.log y.im)
    have h5 : ‖ℓ y‖ ≤ B + D * (|Real.log (R / 2)| + |Real.log y.im|) := by
      calc ‖ℓ y‖ = ‖ℓ (y + ((R / 4 : ℝ) : ℂ) * I) - (ℓ (y + ((R / 4 : ℝ) : ℂ) * I) - ℓ y)‖ := by congr 1; ring
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h2 (h1.trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)))
    have h6 : B ≤ max B 0 := le_max_left _ _
    have h7 : 0 ≤ max B 0 := le_max_right _ _
    have h8 := abs_nonneg (Real.log (R / 2))
    have h9 := abs_nonneg (Real.log y.im)
    rw [hA]
    nlinarith [mul_nonneg h7 h9, mul_nonneg (mul_nonneg hC.le h8) h9]
  have hcov : 0 < koebeCovConst := by unfold koebeCovConst; positivity
  refine ⟨A + |Real.log koebeCovConst| + 1, by positivity, fun z hz => ?_⟩
  have hzR : ball z z.im ⊆ halfDisk R := by
    have := ball_half (t := 0) hz ⟨le_rfl, by linarith⟩
    simpa using this
  have him : 0 < z.im := hz.1
  have h1 := hlog z hz
  have h9 := abs_nonneg (Real.log z.im)
  have h10 := abs_nonneg (Real.log koebeCovConst)
  refine ⟨?_, ?_⟩
  · have h2 : |α z| ≤ ‖ℓ z‖ := by
      have := Complex.abs_im_le_norm (ℓ z)
      simpa [ℓ] using this
    refine h2.trans (h1.trans ?_)
    nlinarith [mul_nonneg h10 h9]
  · have h2 := koebeCovConst_mul_le_infDist him (hd.mono hzR) (hi.mono hzR)
    have h3 : Real.exp (-((A + |Real.log koebeCovConst| + 1) * (1 + |Real.log z.im|))) ≤
        koebeCovConst * z.im * ‖deriv F z‖ := by
      have h4 : koebeCovConst * z.im * ‖deriv F z‖ =
          Real.exp (Real.log koebeCovConst + Real.log z.im + (ℓ z).re) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hcov, Real.exp_log him, ← Complex.norm_exp, he z (hzR (mem_ball_self him))]
      rw [h4, Real.exp_le_exp]
      have h5 := neg_abs_le (Real.log koebeCovConst)
      have h6 := neg_abs_le (Real.log z.im)
      have h7 := (neg_le_abs (ℓ z).re).trans (Complex.abs_re_le_norm (ℓ z))
      nlinarith [mul_nonneg h10 h9]
    intro w hw
    have h5 := (mem_ball.1 hw).trans_le (h3.trans h2)
    by_contra hn
    have h6 : w ∈ (F '' ball z z.im)ᶜ := fun h => hn (image_mono hzR h)
    have h7 := infDist_le_dist_of_mem (x := F z) h6
    rw [dist_comm] at h7
    linarith

end IGBlueprint.Lib.N27_6Fin
