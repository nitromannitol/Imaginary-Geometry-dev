import IGBlueprint.Lib.N27_6FinUni

/-!
# Node 27.6: the points where an injective analytic function is infinite

`blow_null`: for an injective analytic function `exp ∘ ℓ` on the half-plane, the real points at which it tends to infinity
along some path form a Lebesgue null set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N74_1Area IGBlueprint.Lib.N74_1Sph

/-- From the disc to the half-plane. -/
def cay (w : ℂ) : ℂ := Complex.I * (1 - w) / (1 + w)

theorem one_add_ne {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 1 + w ≠ 0 := fun h => by
  have h1 : w = -1 := by linear_combination h
  rw [h1] at hw; simp at hw

theorem cay_mem {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : cay w ∈ H := by
  have h0 := one_add_ne hw
  have h1 : 0 < Complex.normSq (1 + w) := Complex.normSq_pos.2 h0
  have h2 : w.re * w.re + w.im * w.im < 1 := by
    have h3 := mem_ball_zero_iff.1 hw
    have h4 := Complex.normSq_eq_norm_sq w
    rw [Complex.normSq_apply] at h4
    rw [h4]; nlinarith [norm_nonneg w]
  show 0 < (cay w).im
  have e : (cay w).im = (1 - (w.re * w.re + w.im * w.im)) / Complex.normSq (1 + w) := by
    unfold cay
    rw [Complex.div_im]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.add_re, Complex.add_im]
    field_simp
    ring
  rw [e]
  exact div_pos (by linarith) h1

theorem cay_inj : InjOn cay (ball 0 1) := fun w hw v hv h => by
  have h1 := one_add_ne hw
  have h2 := one_add_ne hv
  unfold cay at h
  rw [div_eq_div_iff h1 h2] at h
  have h3 : Complex.I * (2 * (v - w)) = 0 := by linear_combination h
  have h4 := (mul_eq_zero.1 h3).resolve_left Complex.I_ne_zero
  have h5 := (mul_eq_zero.1 h4).resolve_left two_ne_zero
  exact (sub_eq_zero.1 h5).symm

theorem cay_one {θ : ℝ} (hθ : θ ∈ Ioo (-π) π) : cay (cir 1 θ) = (Real.tan (θ / 2) : ℝ) := by
  have hC : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have h1 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; congr 1; ring
  have h2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by rw [← Real.sin_two_mul]; congr 1; ring
  have h3 := Real.sin_sq_add_cos_sq (θ / 2)
  have hC' : ((Real.cos (θ / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  have e : cir 1 θ = (2 * (Real.cos (θ / 2) : ℂ) ^ 2 - 1) + (2 * Real.sin (θ / 2) * Real.cos (θ / 2) : ℂ) * Complex.I := by
    unfold cir pz
    rw [h1, h2]; push_cast; ring
  have h4 : (1 : ℂ) + cir 1 θ ≠ 0 := fun h => by
    have := congrArg Complex.re h
    rw [e] at this
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_pow] at this
    exact hC.ne' this
  have h5 : ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2 + ((Real.cos (θ / 2) : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast h3
  have key : ∀ S C : ℂ, C ≠ 0 → S ^ 2 + C ^ 2 = 1 →
      Complex.I * (1 - ((2 * C ^ 2 - 1) + (2 * S * C) * Complex.I)) = S / C * (1 + ((2 * C ^ 2 - 1) + (2 * S * C) * Complex.I)) := by
    intro S C h h'
    rw [div_mul_eq_mul_div, eq_div_iff h]
    linear_combination (-2 * Complex.I * C) * h' - 2 * S * C ^ 2 * Complex.I_sq
  unfold cay
  rw [div_eq_iff h4, Real.tan_eq_sin_div_cos, e, Complex.ofReal_div]
  exact key _ _ hC' h5

theorem tan_half {θ : ℝ} (hc : Real.cos (θ / 2) ≠ 0) : DifferentiableAt ℝ (fun θ : ℝ => Real.tan (θ / 2)) θ :=
  (HasDerivAt.comp (h₂ := Real.tan) (h := fun θ : ℝ => θ / 2) θ (Real.hasDerivAt_tan hc)
    ((hasDerivAt_id θ).div_const 2)).differentiableAt

theorem cay_diff : DifferentiableOn ℂ cay (ball 0 1) := fun w hw => by
  unfold cay
  exact (((differentiableAt_const _).mul ((differentiableAt_const _).sub differentiableAt_id)).div
    ((differentiableAt_const _).add differentiableAt_id) (one_add_ne hw)).differentiableWithinAt

/-- A bounded injective analytic function without zeros on the half-plane is small near almost no real point. -/
theorem small_null {b : ℂ → ℂ} (hb : DifferentiableOn ℂ b H) (hi : InjOn b H) (h0 : ∀ z ∈ H, b z ≠ 0) {C : ℝ}
    (hC : ∀ z ∈ H, ‖b z‖ ≤ C) :
    volume {x : ℝ | ∀ ε > 0, ∃ r > 0, ∀ ρ ∈ Ioo 0 r, ∃ z ∈ H, ‖z - x‖ = ρ ∧ ‖b z‖ < ε} = 0 := by
  set b' : ℂ → ℂ := b ∘ cay with hb'
  have hm : MapsTo cay (ball 0 1) H := fun w hw => cay_mem hw
  have hd' : DifferentiableOn ℂ b' (ball 0 1) := hb.comp cay_diff hm
  have hi' : InjOn b' (ball 0 1) := hi.comp cay_inj hm
  have h1 := liminf_ae hd' (fun z hz => h0 _ (hm hz)) (fun z hz => hC _ (hm hz))
  have h2 := tail_ae hd' hi' (fun z hz => hC _ (hm hz))
  have h1 := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioc_self) h1
  set N : Set ℝ := {θ | θ ∈ Ioo (-π) π ∧ ¬ (¬ Tendsto (fun r => b' (cir r θ)) (𝓝[<] 1) (𝓝 0) ∧
    ∫⁻ r in Ioo (1 / 2 : ℝ) 1, ‖deriv b' (cir r θ)‖ₑ ≠ ⊤)} with hN
  have hN0 : volume N = 0 := by
    have h3 := (ae_restrict_iff' measurableSet_Ioo).1 (h1.and h2)
    refine measure_mono_null (fun θ hθ => ?_) (ae_iff.1 h3)
    exact fun h => hθ.2 (h hθ.1)
  have himg : volume ((fun θ => Real.tan (θ / 2)) '' N) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (fun θ hθ => ?_) hN0
    have hc : Real.cos (θ / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1.1], by linarith [hθ.1.2]⟩).ne'
    exact (tan_half hc).differentiableWithinAt
  refine measure_mono_null (fun x hx => ?_) himg
  have ha1 := Real.neg_pi_div_two_lt_arctan x
  have ha2 := Real.arctan_lt_pi_div_two x
  have hθ : 2 * Real.arctan x ∈ Ioo (-π) π := ⟨by linarith, by linarith⟩
  have htan : Real.tan (2 * Real.arctan x / 2) = x := by
    rw [mul_div_cancel_left₀ _ (two_ne_zero)]; exact Real.tan_arctan x
  refine ⟨2 * Real.arctan x, ⟨hθ, ?_⟩, htan⟩
  rintro ⟨h3, h4⟩
  refine h3 (radial_of_seq hd' h4 fun ε hε r₀ hr₀ => ?_)
  set θ := 2 * Real.arctan x
  set r₁ := max r₀ 0 with hr₁
  have hr11 : r₁ < 1 := max_lt hr₀ one_pos
  have hr10 : 0 ≤ r₁ := le_max_right _ _
  have hin : ∀ r ∈ Ico r₁ 1, cir r θ ∈ ball (0 : ℂ) 1 := fun r hr => by
    rw [mem_ball_zero_iff, norm_cir (hr10.trans hr.1)]; exact hr.2
  have hcay1 : cay (cir 1 θ) = (x : ℂ) := by rw [cay_one hθ, htan]
  have hne1 : (1 : ℂ) + cir 1 θ ≠ 0 := fun h => by
    have h5 := congrArg Complex.re h
    have h6 : (cir 1 θ).re = Real.cos θ := by
      unfold cir pz
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.mul_im, Complex.add_im, Complex.zero_re]
      ring
    rw [Complex.add_re, h6] at h5
    have h7 : Real.cos (θ / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩).ne'
    have h8 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; congr 1; ring
    rw [h8] at h5
    simp at h5; exact h7 h5
  have hcirc : Continuous fun r : ℝ => cir r θ := (continuous_pz 0).comp (continuous_id.prodMk continuous_const)
  have hPc : ContinuousOn (fun r : ℝ => ‖cay (cir r θ) - x‖) (Icc r₁ 1) := by
    refine ((ContinuousOn.div (continuousOn_const.mul (continuousOn_const.sub hcirc.continuousOn))
      (continuousOn_const.add hcirc.continuousOn) fun r hr => ?_).sub continuousOn_const).norm
    rcases eq_or_lt_of_le hr.2 with h | h
    · rw [h]; exact hne1
    · exact one_add_ne (hin r ⟨hr.1, h⟩)
  have hP0 : 0 < ‖cay (cir r₁ θ) - x‖ := norm_pos_iff.2 fun h => by
    have h5 : 0 < (cay (cir r₁ θ)).im := cay_mem (hin r₁ ⟨le_rfl, hr11⟩)
    rw [sub_eq_zero.1 h] at h5; simp at h5
  obtain ⟨ρ, hρ, h5⟩ := semicircle hb hi hC hx hε hP0
  have h6 := intermediate_value_Icc' hr11.le hPc
  obtain ⟨r, hr, hrρ⟩ := h6 ⟨by simp only [hcay1, sub_self, norm_zero]; exact hρ.1.le, hρ.2.le⟩
  have hrρ : ‖cay (cir r θ) - x‖ = ρ := hrρ
  have hr1 : r < 1 := lt_of_le_of_ne hr.2 fun h => by
    rw [h, hcay1, sub_self, norm_zero] at hrρ; exact hρ.1.ne hrρ
  have hr2 : r₁ < r := lt_of_le_of_ne hr.1 fun h => by
    rw [← h] at hrρ; exact hρ.2.ne' hrρ
  exact ⟨r, ⟨(le_max_left _ _).trans_lt hr2, hr1⟩, h5 _ (hm (hin r ⟨hr.1, hr1⟩)) hrρ⟩

/-- **The points at which an injective analytic function without zeros tends to infinity form a null set.** -/
theorem blow_null {ℓ : ℂ → ℂ} (hd : DifferentiableOn ℂ ℓ H) (hi : InjOn (fun z => Complex.exp (ℓ z)) H) :
    volume {x : ℝ | ∀ M : ℝ, ∃ r > 0, ∀ ρ ∈ Ioo 0 r, ∃ z ∈ H, ‖z - x‖ = ρ ∧ M < (ℓ z).re} = 0 := by
  let s : ℂ → ℂ := fun z => Complex.exp (ℓ z / 2)
  have hs2 : ∀ z, s z * s z = Complex.exp (ℓ z) := fun z => by
    show Complex.exp _ * Complex.exp _ = _
    rw [← Complex.exp_add]; congr 1; ring
  have hsd : DifferentiableOn ℂ s H := (hd.div_const 2).cexp
  have hsi : InjOn s H := fun z hz w hw h => hi hz hw (by
    show Complex.exp (ℓ z) = Complex.exp (ℓ w); rw [← hs2, ← hs2, h])
  have hI : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  have hop : IsOpen (s '' H) := SmallGammaGeodesics.CC.isOpen_image_conf N27_1Fin.isOpen_H hsd hsi
  obtain ⟨η, hη, h1⟩ := Metric.isOpen_iff.1 hop (s Complex.I) (mem_image_of_mem _ hI)
  have h2 : ∀ z ∈ H, η ≤ ‖s z + s Complex.I‖ := fun z hz => by
    by_contra h3
    have h3 := not_le.1 h3
    obtain ⟨w, hw, hw'⟩ := h1 (show -s z ∈ ball (s Complex.I) η by
      rw [mem_ball, dist_eq_norm, show -s z - s Complex.I = -(s z + s Complex.I) by ring, norm_neg]; exact h3)
    have h4 : w = z := hi hw hz (by
      show Complex.exp (ℓ w) = Complex.exp (ℓ z); rw [← hs2, ← hs2, hw']; ring)
    rw [h4] at hw'
    have h5 : s z = 0 := by linear_combination hw' / 2
    exact Complex.exp_ne_zero _ h5
  have h2' : ∀ z ∈ H, s z + s Complex.I ≠ 0 := fun z hz => norm_pos_iff.1 (hη.trans_le (h2 z hz))
  refine measure_mono_null (fun x hx => ?_) (small_null (b := fun z => (s z + s Complex.I)⁻¹)
    ((hsd.add_const _).inv h2') (fun z hz w hw h => hsi hz hw (add_right_cancel (inv_injective h)))
    (fun z hz => inv_ne_zero (h2' z hz)) (C := η⁻¹) fun z hz => by
      rw [norm_inv]; exact inv_anti₀ hη (h2 z hz))
  intro ε hε
  set T := ε⁻¹ + ‖s Complex.I‖ with hT
  have hT0 : 0 < T := by positivity
  obtain ⟨r, hr, h3⟩ := hx (2 * Real.log T)
  refine ⟨r, hr, fun ρ hρ => ?_⟩
  obtain ⟨z, hz, h4, h5⟩ := h3 ρ hρ
  refine ⟨z, hz, h4, ?_⟩
  have h6 : T < ‖s z‖ := by
    show T < ‖Complex.exp (ℓ z / 2)‖
    rw [Complex.norm_exp, ← Real.log_lt_iff_lt_exp hT0]
    have : (ℓ z / 2).re = (ℓ z).re / 2 := by simp
    rw [this]; linarith
  have h7 : ε⁻¹ < ‖s z + s Complex.I‖ := by
    have := norm_sub_le (s z + s Complex.I) (s Complex.I)
    rw [add_sub_cancel_right] at this
    linarith
  show ‖(s z + s Complex.I)⁻¹‖ < ε
  rw [norm_inv]
  exact inv_lt_of_inv_lt₀ hε h7

end IGBlueprint.Lib.N27_6Fin
