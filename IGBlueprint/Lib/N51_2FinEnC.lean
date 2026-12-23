import IGBlueprint.Lib.N51_2FinEnB

/-!
# Node 51.2, the length–area estimate: the integral over the cone
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.Lib.N51_2Fin

/-- The segment of the fan with slope `s`. -/
def ray (a₀ τ₀ s τ : ℝ) : ℂ := pnt (a₀ - s * (τ - τ₀)) τ

theorem hasDerivAt_ray (a₀ τ₀ s τ : ℝ) : HasDerivAt (ray a₀ τ₀ s) (-(s : ℂ) + Complex.I) τ := by
  have h1 : HasDerivAt (fun τ : ℝ => ((a₀ : ℂ) - s * ((τ : ℂ) - τ₀)) + τ * Complex.I)
      (-(s : ℂ) + Complex.I) τ := by
    have h2 := (hasDerivAt_id' τ).ofReal_comp
    have h3 := ((h2.sub_const (τ₀ : ℂ)).const_mul (s : ℂ)).const_sub (a₀ : ℂ)
    refine (h3.add (h2.mul_const Complex.I)).congr_deriv ?_
    push_cast
    ring
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only [ray, pnt_eq]
  push_cast
  ring

theorem norm_ray_deriv {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : ‖-(s : ℂ) + Complex.I‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, Complex.norm_real, Complex.norm_I, Real.norm_of_nonneg h0]
  linarith

/-- The arithmetic–geometric mean. -/
theorem amgm {x w : ℝ} (hw : 0 < w) : 2 * x ≤ w * x ^ 2 + 1 / w := by
  have h : 0 ≤ (w * x - 1) ^ 2 / w := by positivity
  have e : (w * x - 1) ^ 2 / w = w * x ^ 2 + 1 / w - 2 * x := by
    field_simp
    ring
  linarith

/-- **One segment of the fan.** -/
theorem one_ray {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ Strip) (hm : MapsTo Φ Strip Strip) {c α β a₀ τ₀ m s p : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hτ₀ : 0 < τ₀) (hτ₁ : τ₀ < π) (hmm : m = min τ₀ (π - τ₀)) (hαβ : α < β)
    (hstart : β + 2 * Real.exp π ≤ (Φ (pnt a₀ τ₀)).re) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (htop : ∀ a : ℝ, a ≠ p → ∀ᶠ ξ in 𝓝[Strip] (pnt a π), (Φ ξ).re < α) (hp : a₀ - s * (π - τ₀) ≠ p) :
    ENNReal.ofReal ((β - α) ^ 2 * c / (36 * π)) ≤
      ∫⁻ τ in Ioo (τ₀ + m / 4) π, ENNReal.ofReal ((τ - τ₀) * τ ^ (-c)) * dens Φ α β (ray a₀ τ₀ s τ) := by
  have hm0 : 0 < m := by rw [hmm]; exact lt_min hτ₀ (by linarith)
  have hm1 : m ≤ τ₀ := by rw [hmm]; exact min_le_left _ _
  have hm2 : m ≤ π - τ₀ := by rw [hmm]; exact min_le_right _ _
  set τ₁ := τ₀ + m / 4 with hτ₁def
  have hray : ∀ τ ∈ Ico τ₁ π, ray a₀ τ₀ s τ ∈ Strip := fun τ hτ =>
    ⟨show 0 < τ by linarith [hτ.1], hτ.2⟩
  have hcr : Continuous (ray a₀ τ₀ s) := continuous_iff_continuousAt.2 fun τ => (hasDerivAt_ray a₀ τ₀ s τ).continuousAt
  -- the end
  have hend : ∀ᶠ τ in 𝓝[<] π, (Φ (ray a₀ τ₀ s τ)).re < α := by
    have h1 : Tendsto (ray a₀ τ₀ s) (𝓝[<] π) (𝓝[Strip] (pnt (a₀ - s * (π - τ₀)) π)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(hcr.tendsto π).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ico_mem_nhdsLT (show τ₁ < π by linarith)] with τ hτ
      exact hray τ hτ
    exact h1.eventually (htop _ hp)
  obtain ⟨τ₂, hτ₂, hτ₂'⟩ := (hend.and (Ioo_mem_nhdsLT (show τ₁ < π by linarith))).exists
  -- the start
  have hbeg : β ≤ (Φ (ray a₀ τ₀ s τ₁)).re := by
    have h1 := start_bound hd hm (ξ := pnt a₀ τ₀) (ζ := ray a₀ τ₀ s τ₁) hm0 hm1 hm2 (by
      have e : ray a₀ τ₀ s τ₁ - pnt a₀ τ₀ = (m / 4 : ℝ) * (-(s : ℂ) + Complex.I) := by
        simp only [ray, pnt_eq, hτ₁def]
        push_cast
        ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      calc m / 4 * ‖-(s : ℂ) + Complex.I‖ ≤ m / 4 * 2 :=
            mul_le_mul_of_nonneg_left (norm_ray_deriv hs0 hs1) (by linarith)
        _ = m / 2 := by ring)
    linarith
  have hmem : ∀ τ ∈ Icc τ₁ τ₂, ray a₀ τ₀ s τ ∈ Strip := fun τ hτ => hray τ ⟨hτ.1, hτ.2.trans_lt hτ₂'.2⟩
  have hder : ∀ τ ∈ Icc τ₁ τ₂, HasDerivAt (fun τ => (Φ (ray a₀ τ₀ s τ)).re)
      (deriv Φ (ray a₀ τ₀ s τ) * (-(s : ℂ) + Complex.I)).re τ := by
    intro τ hτ
    have h1 := (hd.differentiableAt (isOpen_Strip.mem_nhds (hmem τ hτ))).hasDerivAt
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ (h1.comp τ (hasDerivAt_ray a₀ τ₀ s τ))
  have hdc : ContinuousOn (fun τ => deriv Φ (ray a₀ τ₀ s τ)) (Icc τ₁ τ₂) :=
    ((hd.deriv isOpen_Strip).continuousOn).comp hcr.continuousOn hmem
  have h1 := clip (h := fun τ => (Φ (ray a₀ τ₀ s τ)).re)
    (h' := fun τ => (deriv Φ (ray a₀ τ₀ s τ) * (-(s : ℂ) + Complex.I)).re)
    (k := fun τ => 2 * ‖deriv Φ (ray a₀ τ₀ s τ)‖) hτ₂'.1.le (fun τ hτ => (hder τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ => hder τ (Ioo_subset_Icc_self hτ))
    (Complex.continuous_re.comp_continuousOn (hdc.mul continuousOn_const)) (fun τ _ => by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_ray_deriv hs0 hs1) (norm_nonneg _)) hbeg hτ₂.le hαβ
  -- the two parts
  have hπ := Real.pi_pos
  set C := 9 * π / c with hC
  have hC0 : 0 < C := by positivity
  set l := 2 * C / (β - α) with hl
  have hab : 0 < β - α := by linarith
  have hl0 : 0 < l := by positivity
  have h2 : ENNReal.ofReal (β - α) ≤
      ENNReal.ofReal l * (∫⁻ τ in Ioo τ₁ π, ENNReal.ofReal ((τ - τ₀) * τ ^ (-c)) * dens Φ α β (ray a₀ τ₀ s τ)) +
        ENNReal.ofReal ((β - α) / 2) := by
    refine h1.trans ?_
    calc _ ≤ ∫⁻ τ in Ioo τ₁ π, (ENNReal.ofReal l * (ENNReal.ofReal ((τ - τ₀) * τ ^ (-c)) * dens Φ α β (ray a₀ τ₀ s τ)) +
          ENNReal.ofReal l⁻¹ * ENNReal.ofReal (τ ^ c / (τ - τ₀))) := by
          refine (setLIntegral_mono' measurableSet_Ioo fun τ hτ => ?_).trans
            (lintegral_mono_set (Ioo_subset_Ioo_right hτ₂'.2.le))
          have ht0 : 0 < τ := by linarith [hτ.1]
          have ht1 : 0 < τ - τ₀ := by linarith [hτ.1]
          by_cases hb : α < (Φ (ray a₀ τ₀ s τ)).re ∧ (Φ (ray a₀ τ₀ s τ)).re < β
          · rw [indicator_of_mem (show τ ∈ {t | α < (Φ (ray a₀ τ₀ s t)).re ∧ (Φ (ray a₀ τ₀ s t)).re < β} from hb),
              dens, indicator_of_mem (show ray a₀ τ₀ s τ ∈ band Φ α β from ⟨hmem τ (Ioo_subset_Icc_self hτ), hb⟩)]
            have hc := Real.rpow_pos_of_pos ht0 c
            have hw : 0 < l * ((τ - τ₀) * τ ^ (-c)) := by
              have := Real.rpow_pos_of_pos ht0 (-c)
              positivity
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hl0.le, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ((amgm hw).trans (le_of_eq ?_))
            rw [Real.rpow_neg ht0.le]
            field_simp
          · rw [indicator_of_notMem (show τ ∉ {t | α < (Φ (ray a₀ τ₀ s t)).re ∧ (Φ (ray a₀ τ₀ s t)).re < β} from hb)]
            exact bot_le
      _ = _ + ENNReal.ofReal l⁻¹ * ∫⁻ τ in Ioo τ₁ π, ENNReal.ofReal (τ ^ c / (τ - τ₀)) := by
          rw [lintegral_add_right _ (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          calc _ ≤ ENNReal.ofReal l⁻¹ * ENNReal.ofReal C :=
                mul_le_mul_right (weight_tail hc0 hc1 hτ₀ hτ₁ hmm) _
            _ = _ := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1
                rw [hl]
                field_simp
  set J := ∫⁻ τ in Ioo τ₁ π, ENNReal.ofReal ((τ - τ₀) * τ ^ (-c)) * dens Φ α β (ray a₀ τ₀ s τ) with hJ
  by_cases hJt : J = ⊤
  · rw [hJt]; exact le_top
  rw [← ENNReal.ofReal_toReal hJt, ← ENNReal.ofReal_mul hl0.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  rw [← ENNReal.ofReal_toReal hJt]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (β - α) / 2 ≤ l * J.toReal := by linarith
  have h4 : (β - α) / 2 / l ≤ J.toReal := by rwa [div_le_iff₀ hl0, mul_comm]
  refine le_trans (le_of_eq ?_) h4
  rw [hl, hC]
  field_simp
  ring

/-- The change of variables in one row. -/
theorem row {F : ℝ → ℝ≥0∞} (hF : Measurable F) {a h : ℝ} (hh : 0 < h) :
    ENNReal.ofReal h * ∫⁻ s in Ioo (0 : ℝ) 1, F (a - s * h) = ∫⁻ x in Ioo (a - h) a, F x := by
  have h1 : ∫⁻ x in Ioo (a - h) a, F x = ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal |-h| * F (a - s * h) := by
    have e : (fun s : ℝ => a - s * h) '' Ioo 0 1 = Ioo (a - h) a := by
      ext x
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩
      · intro hx
        refine ⟨(a - x) / h, ⟨div_pos (by linarith [hx.2]) hh, (div_lt_one hh).2 (by linarith [hx.1])⟩, ?_⟩
        simp only
        rw [div_mul_cancel₀ _ hh.ne']
        ring
    rw [← e]
    refine lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo (f' := fun _ => -h) (fun s _ => ?_) ?_ F
    · have := ((hasDerivAt_id' s).mul_const h).const_sub a
      rw [one_mul] at this
      exact this.hasDerivWithinAt
    · intro s _ t _ hst
      have : s * h = t * h := by simp only at hst; linarith
      exact mul_right_cancel₀ hh.ne' this
  rw [h1, abs_neg, abs_of_pos hh, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- **The fan.** -/
theorem fan {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ Strip) (hm : MapsTo Φ Strip Strip) {c α β a₀ τ₀ p : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hτ₀ : 0 < τ₀) (hτ₁ : τ₀ < π) (hαβ : α < β)
    (hstart : β + 2 * Real.exp π ≤ (Φ (pnt a₀ τ₀)).re)
    (htop : ∀ a : ℝ, a ≠ p → ∀ᶠ ξ in 𝓝[Strip] (pnt a π), (Φ ξ).re < α) :
    ENNReal.ofReal ((β - α) ^ 2 * c / (36 * π)) ≤
      ∫⁻ τ in Ioo τ₀ π, ∫⁻ a in Ioo (a₀ - (τ - τ₀)) a₀, ENNReal.ofReal (τ ^ (-c)) * dens Φ α β (pnt a τ) := by
  set m := min τ₀ (π - τ₀) with hmm
  have hm0 : 0 < m := lt_min hτ₀ (by linarith)
  have hmd := measurable_dens hd α β
  set F : ℝ → ℝ → ℝ≥0∞ := fun s τ => ENNReal.ofReal ((τ - τ₀) * τ ^ (-c)) * dens Φ α β (ray a₀ τ₀ s τ) with hF
  have hFm : Measurable (Function.uncurry F) := by
    have h1 : Measurable fun q : ℝ × ℝ => ray a₀ τ₀ q.1 q.2 := by
      have h2 : Measurable fun q : ℝ × ℝ => (a₀ - q.1 * (q.2 - τ₀), q.2) := by fun_prop
      exact continuous_pnt.measurable.comp h2
    have h3 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal ((q.2 - τ₀) * q.2 ^ (-c)) := by fun_prop
    exact h3.mul (hmd.comp h1)
  have h1 : ENNReal.ofReal ((β - α) ^ 2 * c / (36 * π)) ≤ ∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ τ in Ioo (τ₀ + m / 4) π, F s τ := by
    have h2 : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), ENNReal.ofReal ((β - α) ^ 2 * c / (36 * π)) ≤
        ∫⁻ τ in Ioo (τ₀ + m / 4) π, F s τ := by
      have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ (a₀ - p) / (π - τ₀) := by
        rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hne] with s hs hs'
      refine one_ray hd hm hc0 hc1 hτ₀ hτ₁ hmm hαβ hstart hs.1.le hs.2.le htop fun h => hs' ?_
      rw [eq_div_iff (by linarith : π - τ₀ ≠ 0)]
      linarith
    calc _ = ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal ((β - α) ^ 2 * c / (36 * π)) := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]; simp
      _ ≤ _ := lintegral_mono_ae h2
  refine h1.trans ?_
  rw [lintegral_lintegral_swap hFm.aemeasurable]
  refine (setLIntegral_mono' measurableSet_Ioo fun τ hτ => ?_).trans
    (lintegral_mono_set (Ioo_subset_Ioo_left (by linarith)))
  have ht1 : 0 < τ - τ₀ := by linarith [hτ.1]
  have hr := row (F := fun a => ENNReal.ofReal (τ ^ (-c)) * dens Φ α β (pnt a τ)) (a := a₀)
    (measurable_const.mul (hmd.comp (continuous_pnt.measurable.comp (measurable_id.prodMk measurable_const)))) ht1
  rw [← hr, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_of_eq (lintegral_congr fun s => ?_)
  simp only [hF, ray]
  rw [ENNReal.ofReal_mul ht1.le, mul_assoc]

end IGBlueprint.Lib.N51_2Fin
