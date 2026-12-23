import IGBlueprint.Lib.KoebeArea

/-!
# Node 51.2, the length–area estimate: gradient, area and clipping

`Strip` is the horizontal strip of height `π`. For a holomorphic injective map `Φ` of the strip into itself:

* `norm_deriv_strip`: `‖Φ' ξ‖ ≤ exp π / ρ` when the ball of radius `ρ` about `ξ` lies in the strip;
* `area_strip`: the integral of `‖Φ'‖²` over `{α < Re Φ < β}` is at most `π (β - α)`;
* `clip`: a function which passes from above `β` to below `α` has variation at least `β - α` over the times with values in `(α, β)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.Lib.N51_2Fin

/-- The strip. -/
def Strip : Set ℂ := {ξ | 0 < ξ.im ∧ ξ.im < π}

theorem isOpen_Strip : IsOpen Strip :=
  (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)

theorem norm_deriv_strip {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ Strip) (hm : MapsTo Φ Strip Strip)
    {ξ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hb : Metric.closedBall ξ ρ ⊆ Strip) :
    ‖deriv Φ ξ‖ ≤ Real.exp π / ρ := by
  let g : ℂ → ℂ := fun z => Complex.exp (Complex.I * Φ z)
  have hξ : ξ ∈ Strip := hb (Metric.mem_closedBall_self hρ.le)
  have hng : ∀ z, ‖g z‖ = Real.exp (-(Φ z).im) := fun z => by
    simp only [g, Complex.norm_exp]
    congr 1
    simp
  have hdg : DifferentiableOn ℂ g Strip := fun z hz =>
    ((hd z hz).const_mul Complex.I).cexp
  have h1 : ‖deriv g ξ‖ ≤ 1 / ρ := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ ?_ fun z hz => ?_
    · refine DifferentiableOn.diffContOnCl ?_
      exact hdg.mono (Metric.closure_ball_subset_closedBall.trans hb)
    · rw [hng]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (hm (hb (Metric.sphere_subset_closedBall hz))).1.le)
  have h2 : deriv g ξ = g ξ * (Complex.I * deriv Φ ξ) := by
    have h := (((hd.differentiableAt (isOpen_Strip.mem_nhds hξ)).hasDerivAt).const_mul Complex.I).cexp
    exact h.deriv
  rw [h2, norm_mul, norm_mul, Complex.norm_I, one_mul, hng] at h1
  have h3 : Real.exp (-π) ≤ Real.exp (-(Φ ξ).im) := Real.exp_le_exp.2 (neg_le_neg (hm hξ).2.le)
  have h4 : Real.exp (-π) * ‖deriv Φ ξ‖ ≤ 1 / ρ :=
    (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans h1
  have h5 : Real.exp π * Real.exp (-π) = 1 := by rw [← Real.exp_add]; simp
  calc ‖deriv Φ ξ‖ = Real.exp π * (Real.exp (-π) * ‖deriv Φ ξ‖) := by rw [← mul_assoc, h5, one_mul]
    _ ≤ Real.exp π * (1 / ρ) := mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    _ = _ := by ring

/-- The part of the strip where the real part lies in `(α, β)`. -/
def band (Φ : ℂ → ℂ) (α β : ℝ) : Set ℂ := Strip ∩ {ξ | α < (Φ ξ).re ∧ (Φ ξ).re < β}

theorem isOpen_band {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ Strip) (α β : ℝ) : IsOpen (band Φ α β) := by
  have h : ContinuousOn (fun ξ => (Φ ξ).re) Strip := Complex.continuous_re.comp_continuousOn hd.continuousOn
  exact h.isOpen_inter_preimage isOpen_Strip isOpen_Ioo

theorem volume_box (α β : ℝ) :
    volume {w : ℂ | α < w.re ∧ w.re < β ∧ 0 < w.im ∧ w.im < π} = ENNReal.ofReal (π * (β - α)) := by
  have e : {w : ℂ | α < w.re ∧ w.re < β ∧ 0 < w.im ∧ w.im < π} =
      Complex.measurableEquivRealProd ⁻¹' (Ioo α β ×ˢ Ioo 0 π) := by
    ext w
    simp [Complex.measurableEquivRealProd_apply, and_assoc]
  rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, sub_zero, mul_comm,
    ← ENNReal.ofReal_mul Real.pi_pos.le]

theorem area_strip {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ Strip) (hi : InjOn Φ Strip)
    (hm : MapsTo Φ Strip Strip) (α β : ℝ) :
    ∫⁻ ξ in band Φ α β, ENNReal.ofReal (‖deriv Φ ξ‖ ^ 2) ≤ ENNReal.ofReal (π * (β - α)) := by
  rw [← KoebeArea.volume_image_eq_lintegral isOpen_Strip hd (isOpen_band hd α β).measurableSet
    inter_subset_left (hi.mono inter_subset_left), ← volume_box α β]
  refine measure_mono ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  exact ⟨hξ.2.1, hξ.2.2, hm hξ.1⟩

/-- **Clipping.** -/
theorem clip {h h' : ℝ → ℝ} {k : ℝ → ℝ} {a b α β : ℝ} (hab : a ≤ b) (hc : ContinuousOn h (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt h (h' t) t) (hc' : ContinuousOn h' (Icc a b))
    (hk : ∀ t ∈ Ioo a b, |h' t| ≤ k t) (ha : β ≤ h a) (hb : h b ≤ α) (hαβ : α < β) :
    ENNReal.ofReal (β - α) ≤
      ∫⁻ t in Ioo a b, {t | α < h t ∧ h t < β}.indicator (fun t => ENNReal.ofReal (k t)) t := by
  let A : Set ℝ := Icc a b ∩ h ⁻¹' Ici β
  have hAc : IsCompact A := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  have hAne : A.Nonempty := ⟨a, ⟨le_rfl, hab⟩, ha⟩
  obtain ⟨s, hs, hsmax⟩ := hAc.exists_isGreatest hAne
  have hsb : s < b := by
    rcases hs.1.2.lt_or_eq with h1 | h1
    · exact h1
    · have : β ≤ h s := hs.2
      rw [h1] at this
      linarith
  let B : Set ℝ := Icc s b ∩ h ⁻¹' Iic α
  have hcs : ContinuousOn h (Icc s b) := hc.mono (Icc_subset_Icc_left hs.1.1)
  have hBc : IsCompact B := isCompact_Icc.of_isClosed_subset
    (hcs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  have hBne : B.Nonempty := ⟨b, ⟨hsb.le, le_rfl⟩, hb⟩
  obtain ⟨u, hu, humin⟩ := hBc.exists_isLeast hBne
  have hsu : s < u := by
    rcases hu.1.1.lt_or_eq with h1 | h1
    · exact h1
    · have h2 : h u ≤ α := hu.2
      have h3 : β ≤ h s := hs.2
      rw [← h1] at h2
      linarith
  have hin : ∀ t ∈ Ioo s u, α < h t ∧ h t < β := by
    intro t ht
    constructor
    · by_contra hn
      exact absurd (humin ⟨⟨ht.1.le, ht.2.le.trans hu.1.2⟩, not_lt.1 hn⟩) (not_le.2 ht.2)
    · by_contra hn
      exact absurd (hsmax ⟨⟨hs.1.1.trans ht.1.le, ht.2.le.trans hu.1.2⟩, not_lt.1 hn⟩) (not_le.2 ht.1)
  have hsub : Ioo s u ⊆ Ioo a b := Ioo_subset_Ioo hs.1.1 hu.1.2
  have hsubc : Icc s u ⊆ Icc a b := Icc_subset_Icc hs.1.1 hu.1.2
  have hint : IntervalIntegrable h' volume s u := (hc'.mono (by rwa [uIcc_of_le hsu.le])).intervalIntegrable
  have hftc : ∫ t in s..u, h' t = h u - h s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsu.le (hc.mono hsubc) (fun t ht => hd t (hsub ht)) hint
  have h1 : β - α ≤ ∫ t in s..u, |h' t| := by
    have h2 := intervalIntegral.abs_integral_le_integral_abs (f := h') (μ := volume) hsu.le
    rw [hftc] at h2
    have h3 : β ≤ h s := hs.2
    have h4 : h u ≤ α := hu.2
    have h5 := neg_abs_le (h u - h s)
    linarith
  calc ENNReal.ofReal (β - α) ≤ ENNReal.ofReal (∫ t in s..u, |h' t|) := ENNReal.ofReal_le_ofReal h1
    _ = ∫⁻ t in Ioo s u, ENNReal.ofReal |h' t| := by
        rw [intervalIntegral.integral_of_le hsu.le, integral_Ioc_eq_integral_Ioo,
          ofReal_integral_eq_lintegral_ofReal]
        · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hsu.le).1 hint).abs
        · exact Eventually.of_forall fun t => abs_nonneg _
    _ ≤ ∫⁻ t in Ioo s u, {t | α < h t ∧ h t < β}.indicator (fun t => ENNReal.ofReal (k t)) t := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
        rw [indicator_of_mem (show t ∈ {t | α < h t ∧ h t < β} from hin t ht)]
        exact ENNReal.ofReal_le_ofReal (hk t (hsub ht))
    _ ≤ _ := lintegral_mono_set hsub

end IGBlueprint.Lib.N51_2Fin
