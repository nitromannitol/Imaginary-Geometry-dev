import IGBlueprint.Lib.N10_7FinMod

/-!
# The forward comparison: length and area in a box

`bx a b` is the box `a < re < b`, `0 < im < π`. `slice`: a function with small energy has a line `re = t` with small
gradient. `osc`: on it the function does not vary much. `steep`: if the function goes from `1` to `0` along every line, the
conformal map through which it is read has a derivative which is not small, at a point off the ends of a line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint
open IGBlueprint.Lib.N10_7Fin (sq_diff_le meas_grad grad_le)

/-- The box. -/
def bx (a b : ℝ) : Set ℂ := {z | z.re ∈ Ioo a b ∧ z.im ∈ Ioo 0 π}

theorem bx_open (a b : ℝ) : IsOpen (bx a b) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

variable {f : ℂ → ℝ} {a b E t : ℝ}

/-- **A line with small gradient.** -/
theorem slice (hab : a < b) (hE : ∫⁻ z in bx a b, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) ≤ ENNReal.ofReal E) :
    ∃ t ∈ Ioo a b, ∫⁻ y in Ioo 0 π, ENNReal.ofReal (‖fderiv ℝ f ⟨t, y⟩‖ ^ 2) ≤ ENNReal.ofReal (E / (b - a)) := by
  set J : ℝ → ℝ≥0∞ := fun t => ∫⁻ y in Ioo 0 π, ENNReal.ofReal (‖fderiv ℝ f ⟨t, y⟩‖ ^ 2) with hJ
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (‖fderiv ℝ f ⟨p.1, p.2⟩‖ ^ 2) :=
    (meas_grad f).comp Complex.measurableEquivRealProd.symm.measurable
  have hJm : Measurable J := hm.lintegral_prod_right'
  have e1 : ∫⁻ z in bx a b, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) = ∫⁻ t in Ioo a b, J t := by
    have h := Complex.volume_preserving_equiv_real_prod.symm
    have e : bx a b = Complex.measurableEquivRealProd ⁻¹' (Ioo a b ×ˢ Ioo 0 π) := by
      ext z; simp only [mem_preimage, Complex.measurableEquivRealProd_apply, mem_prod]; rfl
    have h1 := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding
      (fun p : ℝ × ℝ => ENNReal.ofReal (‖fderiv ℝ f ⟨p.1, p.2⟩‖ ^ 2)) (Ioo a b ×ˢ Ioo 0 π)
    rw [e]
    refine Eq.trans ?_ (h1.trans ?_)
    · rfl
    · rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm.aemeasurable]
  have hv : volume (Ioo a b) = ENNReal.ofReal (b - a) := Real.volume_Ioo
  have h0 : 0 < b - a := by linarith
  obtain ⟨t, ht, h2⟩ := exists_le_setLAverage (μ := volume) (s := Ioo a b) (f := J)
    (by rw [hv]; exact (ENNReal.ofReal_pos.2 h0).ne') (by rw [hv]; exact ENNReal.ofReal_ne_top) hJm.aemeasurable
  refine ⟨t, ht, h2.trans ?_⟩
  rw [setLAverage_eq, hv, ENNReal.ofReal_div_of_pos h0, ← e1]
  exact ENNReal.div_le_div_right hE _

theorem line_v (hs : ContDiffOn ℝ 1 f (bx a b)) (ht : t ∈ Ioo a b) {y : ℝ} (hy : y ∈ Ioo 0 π) :
    HasDerivAt (fun y : ℝ => f ⟨t, y⟩) (fderiv ℝ f ⟨t, y⟩ Complex.I) y := by
  have h1 : DifferentiableAt ℝ f ⟨t, y⟩ :=
    (hs.contDiffAt ((bx_open a b).mem_nhds ⟨ht, hy⟩)).differentiableAt one_ne_zero
  have h2 : HasDerivAt (fun y : ℝ => (⟨t, y⟩ : ℂ)) Complex.I y := by
    have h3 : HasDerivAt (fun y : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) (1 * Complex.I) y :=
      ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add _
    rw [one_mul] at h3
    refine h3.congr_of_eventuallyEq (.of_forall fun w => ?_)
    exact Complex.mk_eq_add_mul_I t w
  exact h1.hasFDerivAt.comp_hasDerivAt y h2

theorem line_cont (hs : ContDiffOn ℝ 1 f (bx a b)) (ht : t ∈ Ioo a b) :
    ContinuousOn (fun y : ℝ => fderiv ℝ f ⟨t, y⟩ Complex.I) (Ioo 0 π) := by
  have h1 : ContinuousOn (fun z => fderiv ℝ f z Complex.I) (bx a b) :=
    (hs.continuousOn_fderiv_of_isOpen (bx_open a b) le_rfl).clm_apply continuousOn_const
  refine h1.comp ?_ fun y hy => ⟨ht, hy⟩
  have : Continuous fun y : ℝ => (⟨t, y⟩ : ℂ) := by simp only [Complex.mk_eq_add_mul_I]; fun_prop
  exact this.continuousOn

/-- **Small variation on a line with small gradient.** -/
theorem osc (hs : ContDiffOn ℝ 1 f (bx a b)) (ht : t ∈ Ioo a b) (hE0 : 0 ≤ E)
    (hE : ∫⁻ y in Ioo 0 π, ENNReal.ofReal (‖fderiv ℝ f ⟨t, y⟩‖ ^ 2) ≤ ENNReal.ofReal E) {y₁ y₂ : ℝ} (h₁ : 0 < y₁) (h12 : y₁ ≤ y₂)
    (h₂ : y₂ < π) : (f ⟨t, y₂⟩ - f ⟨t, y₁⟩) ^ 2 ≤ (y₂ - y₁) * E := by
  have hsub : Icc y₁ y₂ ⊆ Ioo 0 π := fun y hy => ⟨h₁.trans_le hy.1, hy.2.trans_lt h₂⟩
  have h3 := sq_diff_le (g := fun y => f ⟨t, y⟩) (g' := fun y => fderiv ℝ f ⟨t, y⟩ Complex.I) h12
    (fun y hy => line_v hs ht (hsub hy)) ((line_cont hs ht).mono hsub)
  have h0 : 0 ≤ y₂ - y₁ := by linarith
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg h0 hE0)).1 (h3.trans ?_)
  rw [ENNReal.ofReal_mul h0]
  refine mul_le_mul' le_rfl (le_trans ?_ hE)
  refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal
    (grad_le (f := f) ⟨t, y⟩ Complex.I Complex.norm_I)).trans ?_
  exact lintegral_mono_set hsub

/-- **The energy in a box**, read through a conformal map. -/
theorem energy_bx {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (bx a b)) (hi : InjOn G (bx a b)) {u : ℂ → ℝ}
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (hc : HasCompactSupport u) (hE : ∫ z, ‖fderiv ℝ u z‖ ^ 2 ≤ E) :
    ContDiffOn ℝ 1 (u ∘ G) (bx a b) ∧ ∫⁻ z in bx a b, ENNReal.ofReal (‖fderiv ℝ (u ∘ G) z‖ ^ 2) ≤ ENNReal.ofReal E := by
  have hconf : QuantumZipper.K3.IsConformalOnto G (bx a b) (G '' bx a b) :=
    ⟨bx_open a b, hG, hi, rfl, fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn (bx_open a b) hG hi hz⟩
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by exact_mod_cast le_top)
  have huc : Continuous fun z => ‖fderiv ℝ u z‖ ^ 2 := (hu1.continuous_fderiv one_ne_zero).norm.pow 2
  have hui : Integrable fun z => ‖fderiv ℝ u z‖ ^ 2 :=
    huc.integrable_of_hasCompactSupport (PlaneCover.hasCompactSupport_of_le (hc.fderiv (𝕜 := ℝ)) fun z hz => by simp [hz])
  refine ⟨(hu.comp_contDiffOn hconf.contDiffOn).of_le (by exact_mod_cast le_top), ?_⟩
  calc _ = ∫⁻ w in G '' bx a b, ENNReal.ofReal (‖fderiv ℝ u w‖ ^ 2) := QuantumZipper.K3.lintegral_norm_fderiv_sq_comp hconf hu
    _ ≤ ∫⁻ w, ENNReal.ofReal (‖fderiv ℝ u w‖ ^ 2) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ w, ‖fderiv ℝ u w‖ ^ 2) :=
        (ofReal_integral_eq_lintegral_ofReal hui (.of_forall fun _ => sq_nonneg _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hE

/-- **A line on which the function varies little.** -/
theorem quiet {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (bx a b)) (hi : InjOn G (bx a b)) {u : ℂ → ℝ}
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (hc : HasCompactSupport u) (hE : ∫ z, ‖fderiv ℝ u z‖ ^ 2 ≤ E) (hab : a < b) :
    ∃ t ∈ Ioo a b, ∀ y₁ ∈ Ioo 0 π, ∀ y₂ ∈ Ioo 0 π, (u (G ⟨t, y₁⟩) - u (G ⟨t, y₂⟩)) ^ 2 ≤ π * (E / (b - a)) := by
  obtain ⟨hs, h1⟩ := energy_bx hG hi hu hc hE
  have hE0 : 0 ≤ E := (integral_nonneg fun _ => sq_nonneg _).trans hE
  obtain ⟨t, ht, h2⟩ := slice hab h1
  have h0 : 0 ≤ E / (b - a) := div_nonneg hE0 (by linarith)
  have key : ∀ y₁ ∈ Ioo 0 π, ∀ y₂ ∈ Ioo 0 π, y₁ ≤ y₂ → (u (G ⟨t, y₂⟩) - u (G ⟨t, y₁⟩)) ^ 2 ≤ π * (E / (b - a)) :=
    fun y₁ h₁ y₂ h₂ h12 => (osc hs ht h0 h2 h₁.1 h12 h₂.2).trans (mul_le_mul_of_nonneg_right (by linarith [h₁.1, h₂.2]) h0)
  refine ⟨t, ht, fun y₁ h₁ y₂ h₂ => ?_⟩
  rcases le_total y₁ y₂ with h | h
  · rw [← neg_sq, neg_sub]; exact key y₁ h₁ y₂ h₂ h
  · exact key y₂ h₂ y₁ h₁ h

/-- **A steep point.** The function goes from `0` to `1` along every line. -/
theorem steep {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (bx a b)) (hi : InjOn G (bx a b)) {u : ℂ → ℝ}
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (hc : HasCompactSupport u) (hE : ∫ z, ‖fderiv ℝ u z‖ ^ 2 ≤ E) (hab : a < b)
    {B η : ℝ} (hB : ∀ z, ‖fderiv ℝ u z‖ ≤ B) (hB0 : 0 < B) (hη : 0 < η) (hη1 : η < 1) (hηE : η * (E / (b - a)) ≤ 1 / 16)
    (h0 : ∀ t ∈ Ioo a b, Tendsto (fun y : ℝ => u (G ⟨t, y⟩)) (𝓝[>] 0) (𝓝 0))
    (h1 : ∀ t ∈ Ioo a b, Tendsto (fun y : ℝ => u (G ⟨t, y⟩)) (𝓝[<] π) (𝓝 1)) :
    ∃ t ∈ Ioo a b, ∃ y ∈ Ioo η (π - η), 1 / (2 * π * B) ≤ ‖deriv G ⟨t, y⟩‖ ∧ G ⟨t, y⟩ ∈ tsupport u := by
  obtain ⟨hs, h2⟩ := energy_bx hG hi hu hc hE
  have hE0 : 0 ≤ E := (integral_nonneg fun _ => sq_nonneg _).trans hE
  obtain ⟨t, ht, h3⟩ := slice hab h2
  have hE1 : 0 ≤ E / (b - a) := div_nonneg hE0 (by linarith)
  have hπ := Real.pi_gt_three
  -- the two ends of the line
  have q0 : (u (G ⟨t, η⟩)) ^ 2 ≤ 1 / 16 := by
    have h4 : Tendsto (fun y : ℝ => (u (G ⟨t, η⟩) - u (G ⟨t, y⟩)) ^ 2) (𝓝[>] 0) (𝓝 ((u (G ⟨t, η⟩) - 0) ^ 2)) :=
      (tendsto_const_nhds.sub (h0 t ht)).pow 2
    rw [sub_zero] at h4
    refine le_of_tendsto h4 ?_
    filter_upwards [Ioo_mem_nhdsGT hη] with y hy
    refine (osc hs ht hE1 h3 hy.1 hy.2.le (by linarith)).trans (le_trans ?_ hηE)
    exact mul_le_mul_of_nonneg_right (by linarith [hy.1]) hE1
  have q1 : (1 - u (G ⟨t, π - η⟩)) ^ 2 ≤ 1 / 16 := by
    have h4 : Tendsto (fun y : ℝ => (u (G ⟨t, y⟩) - u (G ⟨t, π - η⟩)) ^ 2) (𝓝[<] π) (𝓝 ((1 - u (G ⟨t, π - η⟩)) ^ 2)) :=
      ((h1 t ht).sub tendsto_const_nhds).pow 2
    refine le_of_tendsto h4 ?_
    filter_upwards [Ioo_mem_nhdsLT (show π - η < π by linarith)] with y hy
    refine (osc hs ht hE1 h3 (by linarith) hy.1.le hy.2).trans (le_trans ?_ hηE)
    exact mul_le_mul_of_nonneg_right (by linarith [hy.2]) hE1
  have r0 : u (G ⟨t, η⟩) ≤ 1 / 4 := (abs_le_of_sq_le_sq' (by norm_num at q0 ⊢; linarith) (by norm_num)).2
  have r1 : 3 / 4 ≤ u (G ⟨t, π - η⟩) := by
    have := (abs_le_of_sq_le_sq' (a := 1 - u (G ⟨t, π - η⟩)) (b := 1 / 4) (by norm_num at q1 ⊢; linarith) (by norm_num)).2
    linarith
  have hlt : η < π - η := by linarith
  have hsub : Icc η (π - η) ⊆ Ioo 0 π := fun y hy => ⟨hη.trans_le hy.1, by linarith [hy.2]⟩
  obtain ⟨y, hy, hd⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => (u ∘ G) ⟨t, y⟩) (fun y => fderiv ℝ (u ∘ G) ⟨t, y⟩ Complex.I) hlt
    (fun y hy => (line_v hs ht (hsub hy)).continuousAt.continuousWithinAt) fun y hy => line_v hs ht (hsub (Ioo_subset_Icc_self hy))
  have hz : (⟨t, y⟩ : ℂ) ∈ bx a b := ⟨ht, hsub (Ioo_subset_Icc_self hy)⟩
  have hGd : HasDerivAt G (deriv G ⟨t, y⟩) ⟨t, y⟩ := (hG.differentiableAt ((bx_open a b).mem_nhds hz)).hasDerivAt
  have hud : HasFDerivAt u (fderiv ℝ u (G ⟨t, y⟩)) (G ⟨t, y⟩) := (hu.differentiable (by simp)).differentiableAt.hasFDerivAt
  have e1 : fderiv ℝ (u ∘ G) ⟨t, y⟩ Complex.I = fderiv ℝ u (G ⟨t, y⟩) (deriv G ⟨t, y⟩ * Complex.I) := by
    have h5 := hud.comp (⟨t, y⟩ : ℂ) (hGd.hasFDerivAt.restrictScalars ℝ)
    rw [h5.fderiv]
    simp [mul_comm]
  have s1 : 1 / (2 * π) ≤ fderiv ℝ (u ∘ G) ⟨t, y⟩ Complex.I := by
    rw [hd, div_le_div_iff₀ (by positivity) (by linarith)]
    simp only [Function.comp_apply]
    nlinarith
  have s2 : fderiv ℝ (u ∘ G) ⟨t, y⟩ Complex.I ≤ B * ‖deriv G ⟨t, y⟩‖ := by
    rw [e1]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  refine ⟨t, ht, y, hy, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have h6 : 1 / (2 * π) ≤ B * ‖deriv G ⟨t, y⟩‖ := s1.trans s2
    rw [div_le_iff₀ (by positivity)] at h6
    linarith
  · by_contra h7
    have h8 : fderiv ℝ u (G ⟨t, y⟩) = 0 := by
      by_contra h9; exact h7 (support_fderiv_subset ℝ h9)
    rw [e1, h8] at s1
    have h9 : 0 < 1 / (2 * π) := by positivity
    rw [zero_apply] at s1
    linarith

end IGBlueprint.Lib.N14_1FinTrcFwd
