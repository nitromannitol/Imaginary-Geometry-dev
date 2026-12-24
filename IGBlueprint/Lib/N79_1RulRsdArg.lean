import IGBlueprint.Lib.N43_3FinRstMap
import IGBlueprint.Lib.N26_2E

/-!
# Node 79.1, `SidesStep`: the turn of a univalent map of a half disk grows at most like a logarithm

`arg_half` is `N43_3Fin.Rst.arg_log` for a half disk in place of the half-plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N79_1Rul.Rsd

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N26_2 (chartBound isOpen_halfDisk)
open QuantumZipper.CA.Koebe (koebeDistExp koebeDistExp_pos mul_norm_deriv2_le)

variable {F : ℂ → ℂ} {ℓ : ℂ → ℂ} {r : ℝ}

theorem log_diff (hd : DifferentiableOn ℂ F (halfDisk r)) (hl : ContinuousOn ℓ (halfDisk r))
    (he : ∀ y ∈ halfDisk r, cexp (ℓ y) = deriv F y) : DifferentiableOn ℂ ℓ (halfDisk r) := by
  intro y hy
  have ho := isOpen_halfDisk r
  have h1 : DifferentiableAt ℂ (deriv F) y := (hd.deriv ho).differentiableAt (ho.mem_nhds hy)
  have h3 : HasStrictDerivAt cexp (cexp (ℓ y)) (ℓ y) := Complex.hasStrictDerivAt_exp _
  have h4 := h3.to_localInverse (Complex.exp_ne_zero _)
  have h5 : (h3.localInverse _ _ _ (Complex.exp_ne_zero _)) ∘ deriv F =ᶠ[𝓝 y] ℓ := by
    have h6 := h3.eventually_left_inverse (Complex.exp_ne_zero _)
    have h7 := (hl.continuousAt (ho.mem_nhds hy)).eventually h6
    filter_upwards [h7, ho.mem_nhds hy] with v hv hvH
    show h3.localInverse _ _ _ _ (deriv F v) = _
    rw [← he v hvH]; exact hv
  refine (DifferentiableAt.congr_of_eventuallyEq ?_ h5.symm).differentiableWithinAt
  refine DifferentiableAt.comp y ?_ h1
  rw [← he y hy]
  exact h4.hasDerivAt.differentiableAt

theorem log_deriv (hd : DifferentiableOn ℂ F (halfDisk r)) (hi : InjOn F (halfDisk r)) (hl : ContinuousOn ℓ (halfDisk r))
    (he : ∀ y ∈ halfDisk r, cexp (ℓ y) = deriv F y) {y : ℂ} (hy : y ∈ halfDisk r) (h0 : ‖y‖ + y.im ≤ r) :
    ‖deriv ℓ y‖ ≤ koebeDistExp / y.im := by
  have ho := isOpen_halfDisk r
  have him : 0 < y.im := hy.1
  have hsub : ball y y.im ⊆ halfDisk r := fun v hv => by
    have h2 : ‖v - y‖ < y.im := by rw [← dist_eq_norm]; exact mem_ball.1 hv
    have h1 := (Complex.abs_im_le_norm (v - y)).trans_lt h2
    rw [Complex.sub_im, abs_lt] at h1
    refine ⟨show 0 < v.im by linarith [h1.1], mem_ball_zero_iff.2 ?_⟩
    linarith [norm_le_norm_add_norm_sub' v y]
  have h1 := mul_norm_deriv2_le (hd.mono hsub) (hi.mono hsub) him
  have h2 : deriv (deriv F) y = deriv ℓ y * deriv F y := by
    have h3 : deriv F =ᶠ[𝓝 y] fun v => cexp (ℓ v) := by
      filter_upwards [ho.mem_nhds hy] with v hv using (he v hv).symm
    rw [h3.deriv_eq]
    have h4 : HasDerivAt ℓ (deriv ℓ y) y := ((log_diff hd hl he).differentiableAt (ho.mem_nhds hy)).hasDerivAt
    rw [h4.cexp.deriv, ← he y hy]; ring
  have h5 : deriv F y ≠ 0 := by rw [← he y hy]; exact Complex.exp_ne_zero _
  rw [h2, norm_mul] at h1
  rw [le_div_iff₀ him]
  have h6 := norm_pos_iff.2 h5
  have : y.im * ‖deriv ℓ y‖ * ‖deriv F y‖ ≤ koebeDistExp * ‖deriv F y‖ := by linarith
  linarith [le_of_mul_le_mul_right this h6]

/-- Along a vertical segment the logarithm of the derivative grows at most like the logarithm of the height. -/
theorem log_up (hd : DifferentiableOn ℂ F (halfDisk r)) (hi : InjOn F (halfDisk r)) (hl : ContinuousOn ℓ (halfDisk r))
    (he : ∀ y ∈ halfDisk r, cexp (ℓ y) = deriv F y) {y : ℂ} {T : ℝ} (hT : 0 ≤ T) (h0 : 0 < y.im) (hr : ‖y‖ + y.im + 2 * T < r) :
    ‖ℓ (y + T * I) - ℓ y‖ ≤ koebeDistExp * (Real.log (y.im + T) - Real.log y.im) := by
  have ho := isOpen_halfDisk r
  have hn : ∀ t : ℝ, 0 ≤ t → ‖y + t * I‖ ≤ ‖y‖ + t := fun t ht => (norm_add_le _ _).trans (by simp [abs_of_nonneg ht])
  have hin : ∀ t ∈ Icc 0 T, (y + t * I) ∈ halfDisk r ∧ ‖y + t * I‖ + (y + t * I).im ≤ r := fun t ht => by
    have h1 := hn t ht.1
    have h2 : (y + t * I).im = y.im + t := by simp
    refine ⟨⟨show 0 < (y + t * I).im by rw [h2]; linarith [ht.1], mem_ball_zero_iff.2 ?_⟩, ?_⟩
    · linarith [ht.1, ht.2]
    · rw [h2]; linarith [ht.1, ht.2]
  have hdd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t : ℝ => ℓ (y + t * I) - ℓ y) (deriv ℓ (y + t * I) * I) t := fun t ht => by
    have h1 : HasDerivAt ℓ (deriv ℓ (y + t * I)) (y + t * I) :=
      ((log_diff hd hl he).differentiableAt (ho.mem_nhds (hin t ht).1)).hasDerivAt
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
  have h3 := hin t (Ico_subset_Icc_self ht)
  have := log_deriv hd hi hl he h3.1 h3.2
  simpa using this

/-- A lifted argument of the derivative is the imaginary part of a holomorphic logarithm. -/
theorem lift_log {τ : ℂ → ℝ} (hd : DifferentiableOn ℂ F (halfDisk r)) (hτ : Lift (halfDisk r) F τ) :
    ∃ ℓ : ℂ → ℂ, DifferentiableOn ℂ ℓ (halfDisk r) ∧ (∀ y ∈ halfDisk r, cexp (ℓ y) = deriv F y) ∧ ∀ y ∈ halfDisk r, (ℓ y).im = τ y := by
  have hne : ∀ y ∈ halfDisk r, deriv F y ≠ 0 := fun y hy => (hτ.2 y hy).1
  have hc : ContinuousOn (deriv F) (halfDisk r) := (hd.deriv (isOpen_halfDisk r)).continuousOn
  let ℓ : ℂ → ℂ := fun y => (Real.log ‖deriv F y‖ : ℂ) + τ y * I
  have he : ∀ y ∈ halfDisk r, cexp (ℓ y) = deriv F y := fun y hy => by
    show cexp ((Real.log ‖deriv F y‖ : ℂ) + τ y * I) = _
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 (hne y hy))]
    exact (hτ.2 y hy).2.symm
  have hl : ContinuousOn ℓ (halfDisk r) :=
    (Complex.continuous_ofReal.comp_continuousOn (hc.norm.log fun y hy => (norm_pos_iff.2 (hne y hy)).ne')).add
      ((Complex.continuous_ofReal.comp_continuousOn hτ.1).mul continuousOn_const)
  exact ⟨ℓ, log_diff hd hl he, he, fun y _ => by simp [ℓ]⟩

/-- The lifted argument is harmonic. -/
theorem lift_harm {τ : ℂ → ℝ} (hd : DifferentiableOn ℂ F (halfDisk r)) (hτ : Lift (halfDisk r) F τ) : Harmonic (halfDisk r) τ := by
  obtain ⟨ℓ, h1, h2, h3⟩ := lift_log hd hτ
  intro y hy
  have h4 : AnalyticAt ℂ ℓ y := h1.analyticAt ((isOpen_halfDisk r).mem_nhds hy)
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h4.harmonicAt_im
  filter_upwards [(isOpen_halfDisk r).mem_nhds hy] with v hv using h3 v hv

/-- **Logarithmic growth of the turn in a half disk.** -/
theorem arg_half {τ : ℂ → ℝ} (hd : DifferentiableOn ℂ F (halfDisk r)) (hi : InjOn F (halfDisk r)) (hτ : Lift (halfDisk r) F τ) :
    chartBound τ r := by
  intro u hu
  obtain ⟨ℓ, h1, h2, h3⟩ := lift_log hd hτ
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min 1 ((r - u) / 4) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min one_pos (by linarith [hu.2])
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_left _ _
  have hδ2 : 4 * δ ≤ r - u := by rw [hδ]; linarith [min_le_right 1 ((r - u) / 4)]
  have hK : IsCompact (closedBall (0 : ℂ) (u + δ) ∩ {y | δ ≤ y.im}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := ℓ) (h1.continuousOn.mono fun y hy =>
    ⟨show 0 < y.im from hδ0.trans_le hy.2, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hy.1).trans_lt (by linarith))⟩)
  have hC := koebeDistExp_pos
  refine ⟨max B 0 + koebeDistExp * (Real.log 2 + 1), by have := Real.log_nonneg one_le_two; positivity, fun y hy => ?_⟩
  rw [← h3 y ⟨hy.1, ball_subset_ball hu.2.le hy.2⟩]
  refine (Complex.abs_im_le_norm _).trans ?_
  have him : 0 < y.im := hy.1
  have hyn : ‖y‖ < u := mem_ball_zero_iff.1 hy.2
  set m := max 0 (-Real.log y.im) with hm
  have hm0 : 0 ≤ m := le_max_left _ _
  have h6 : B ≤ max B 0 := le_max_left _ _
  have h7 : 0 ≤ max B 0 := le_max_right _ _
  have h8 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  suffices h5 : ‖ℓ y‖ ≤ B + koebeDistExp * (Real.log 2 + m) by
    nlinarith [mul_nonneg h7 hm0, mul_nonneg hC.le hm0, mul_nonneg (mul_nonneg hC.le h8) hm0]
  rcases le_total δ y.im with h | h
  · have h9 := hB y ⟨mem_closedBall_zero_iff.2 (by linarith), h⟩
    have : 0 ≤ koebeDistExp * (Real.log 2 + m) := by positivity
    linarith
  · have h9 := log_up hd hi h1.continuousOn h2 (y := y) hδ0.le him (by linarith)
    have h10 := hB (y + (δ : ℝ) * I) ⟨by
      rw [mem_closedBall_zero_iff]
      refine (norm_add_le _ _).trans ?_
      simp [abs_of_pos hδ0]; linarith, by show δ ≤ (y + (δ : ℝ) * I).im; simp; exact him.le⟩
    have h11 : Real.log (y.im + δ) - Real.log y.im ≤ Real.log 2 + m := by
      have : Real.log (y.im + δ) ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
      linarith [le_max_right 0 (-Real.log y.im)]
    calc ‖ℓ y‖ = ‖ℓ (y + (δ : ℝ) * I) - (ℓ (y + (δ : ℝ) * I) - ℓ y)‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h10 (h9.trans (mul_le_mul_of_nonneg_left h11 hC.le)))

end IGBlueprint.Lib.N79_1Rul.Rsd
