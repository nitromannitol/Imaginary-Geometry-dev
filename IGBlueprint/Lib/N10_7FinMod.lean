import IGBlueprint.Lib.N10_7FinLow
import IGBlueprint.Lib.N9_3FinWalks
import IGBlueprint.Lib.N6_3Iso

/-!
# Node 10.7: length and area in a chart

`slice_high`: when the bank is high on a unit range of the logarithmic coordinate, some whole
semicircle in that range is high. `ratio_up`, `ratio_down`: heights that differ by `3L` at two ranges
of the bank are at positions whose ratio is at least `exp (cL - 2)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin

/-- Cauchy–Schwarz along a segment. -/
theorem sq_diff_le {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hd : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hc : ContinuousOn g' (Icc a b)) :
    ENNReal.ofReal ((g b - g a) ^ 2) ≤
      ENNReal.ofReal (b - a) * ∫⁻ x in Icc a b, ENNReal.ofReal (g' x ^ 2) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hc2 : ContinuousOn (fun x => g' x ^ 2) (Icc a b) := hc.pow 2
  have hu : uIcc a b = Icc a b := uIcc_of_le hab
  have hii : IntervalIntegrable g' volume a b := (by rwa [hu] : ContinuousOn g' (uIcc a b)).intervalIntegrable
  have hi2 : IntervalIntegrable (fun x => g' x ^ 2) volume a b :=
    (by rwa [hu] : ContinuousOn (fun x => g' x ^ 2) (uIcc a b)).intervalIntegrable
  have h1 : ∫ x in a..b, g' x = g b - g a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hd x (by rwa [hu] at hx)) hii
  set m := (g b - g a) / (b - a) with hm
  have hba : 0 < b - a := by linarith
  have h2 : 0 ≤ ∫ x in a..b, (g' x - m) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _
  have h3 : ∫ x in a..b, (g' x - m) ^ 2 =
      (∫ x in a..b, g' x ^ 2) - 2 * m * (g b - g a) + m ^ 2 * (b - a) := by
    have e : ∀ x, (g' x - m) ^ 2 = g' x ^ 2 - 2 * m * g' x + m ^ 2 := fun x => by ring
    simp only [e]
    rw [intervalIntegral.integral_add (hi2.sub (hii.const_mul _)) (by simp),
      intervalIntegral.integral_sub hi2 (hii.const_mul _), intervalIntegral.integral_const_mul, h1]
    simp
    ring
  have h4 : (g b - g a) ^ 2 ≤ (b - a) * ∫ x in a..b, g' x ^ 2 := by
    rw [h3] at h2
    have e1 : m * (b - a) = g b - g a := by rw [hm]; field_simp
    have e2 : m ^ 2 * (b - a) = m * (g b - g a) := by rw [← e1]; ring
    have e3 : (g b - g a) ^ 2 = (b - a) * (m * (g b - g a)) := by rw [← e1]; ring
    rw [e3]
    exact mul_le_mul_of_nonneg_left (by linarith) hba.le
  have h5 : ENNReal.ofReal (∫ x in a..b, g' x ^ 2) = ∫⁻ x in Icc a b, ENNReal.ofReal (g' x ^ 2) := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    exact ofReal_integral_eq_lintegral_ofReal (hc2.integrableOn_compact isCompact_Icc)
      (.of_forall fun _ => sq_nonneg _)
  rw [← h5, ← ENNReal.ofReal_mul hba.le]
  exact ENNReal.ofReal_le_ofReal h4

/-- Integration over the strip in slices. -/
theorem lint_strip {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z in Sopen, F z = ∫⁻ t : ℝ, ∫⁻ y in Ioo 0 π, F ⟨t, y⟩ := by
  have h := Complex.volume_preserving_equiv_real_prod.symm
  have e : Sopen = Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ Ioo 0 π) := by
    ext z
    simp only [mem_preimage, Complex.measurableEquivRealProd_apply, mem_prod, mem_univ, true_and]
    rfl
  have h1 := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding (fun p : ℝ × ℝ => F ⟨p.1, p.2⟩)
    (univ ×ˢ Ioo 0 π)
  rw [← e] at h1
  have h2 : ∫⁻ z in Sopen, F z = ∫⁻ p in univ ×ˢ Ioo 0 π, F ⟨p.1, p.2⟩ ∂(volume : Measure (ℝ × ℝ)) := by
    rw [← h1]
    rfl
  have hm : Measurable fun p : ℝ × ℝ => F ⟨p.1, p.2⟩ :=
    hF.comp Complex.measurableEquivRealProd.symm.measurable
  rw [h2, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ hm.aemeasurable]

theorem lint_strip' {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z in Sopen, F z = ∫⁻ y in Ioo 0 π, ∫⁻ t : ℝ, F ⟨t, y⟩ := by
  rw [lint_strip hF]
  have hm : Measurable fun p : ℝ × ℝ => F ⟨p.1, p.2⟩ :=
    hF.comp Complex.measurableEquivRealProd.symm.measurable
  exact lintegral_lintegral_swap hm.aemeasurable

section strip

variable {f : ℂ → ℝ} {E : ℝ}

theorem meas_grad (f : ℂ → ℝ) : Measurable fun z => ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) :=
  ((measurable_fderiv ℝ f).norm.pow_const 2).ennreal_ofReal

theorem line_v (hs : ContDiffOn ℝ 1 f Sopen) {t y : ℝ} (hy : y ∈ Ioo 0 π) :
    HasDerivAt (fun y : ℝ => f ⟨t, y⟩) (fderiv ℝ f ⟨t, y⟩ Complex.I) y := by
  have h1 : DifferentiableAt ℝ f ⟨t, y⟩ :=
    (hs.contDiffAt (isOpen_Sopen.mem_nhds hy)).differentiableAt one_ne_zero
  have h2 : HasDerivAt (fun y : ℝ => (⟨t, y⟩ : ℂ)) Complex.I y := by
    have h3 : HasDerivAt (fun y : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) (1 * Complex.I) y :=
      ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add _
    rw [one_mul] at h3
    refine h3.congr_of_eventuallyEq (.of_forall fun w => ?_)
    exact (Complex.mk_eq_add_mul_I t w)
  exact h1.hasFDerivAt.comp_hasDerivAt y h2

theorem line_h (hs : ContDiffOn ℝ 1 f Sopen) {t y : ℝ} (hy : y ∈ Ioo 0 π) :
    HasDerivAt (fun t : ℝ => f ⟨t, y⟩) (fderiv ℝ f ⟨t, y⟩ 1) t := by
  have h1 : DifferentiableAt ℝ f ⟨t, y⟩ :=
    (hs.contDiffAt (isOpen_Sopen.mem_nhds hy)).differentiableAt one_ne_zero
  have h2 : HasDerivAt (fun t : ℝ => (⟨t, y⟩ : ℂ)) 1 t := by
    have h3 : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) 1 t :=
      (Complex.ofRealCLM.hasDerivAt (x := t)).add_const _
    refine h3.congr_of_eventuallyEq (.of_forall fun w => ?_)
    exact (Complex.mk_eq_add_mul_I w y)
  exact h1.hasFDerivAt.comp_hasDerivAt t h2

theorem cont_grad (hs : ContDiffOn ℝ 1 f Sopen) (v : ℂ) :
    ContinuousOn (fun z => fderiv ℝ f z v) Sopen :=
  (hs.continuousOn_fderiv_of_isOpen isOpen_Sopen le_rfl).clm_apply continuousOn_const

theorem grad_le (z v : ℂ) (hv : ‖v‖ = 1) : (fderiv ℝ f z v) ^ 2 ≤ ‖fderiv ℝ f z‖ ^ 2 := by
  have h := (fderiv ℝ f z).le_opNorm v
  rw [hv, mul_one] at h
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- **A flat slice.** -/
theorem flat_slice (hs : ContDiffOn ℝ 1 f Sopen) (hc : ContinuousOn f Sclosed) (hE0 : 0 ≤ E)
    (hE : ∫⁻ z in Sopen, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) ≤ ENNReal.ofReal E) (a : ℝ) :
    ∃ t ∈ Ioo a (a + 1), ∀ z ∈ Sclosed, ∀ w ∈ Sclosed, z.re = t → w.re = t →
      (f z - f w) ^ 2 ≤ π * E := by
  set J : ℝ → ℝ≥0∞ := fun t => ∫⁻ y in Ioo 0 π, ENNReal.ofReal (‖fderiv ℝ f ⟨t, y⟩‖ ^ 2) with hJ
  have hJm : Measurable J := by
    have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (‖fderiv ℝ f ⟨p.1, p.2⟩‖ ^ 2) :=
      (meas_grad f).comp Complex.measurableEquivRealProd.symm.measurable
    exact hm.lintegral_prod_right'
  rw [lint_strip (meas_grad f)] at hE
  obtain ⟨t, ht, h1⟩ : ∃ t ∈ Ioo a (a + 1), J t ≤ ENNReal.ofReal E := by
    have hv : volume (Ioo a (a + 1)) = 1 := by simp
    obtain ⟨t, ht, h2⟩ := exists_le_setLAverage (μ := volume) (s := Ioo a (a + 1)) (f := J)
      (by rw [hv]; exact one_ne_zero) (by rw [hv]; exact ENNReal.one_ne_top) hJm.aemeasurable
    refine ⟨t, ht, h2.trans ?_⟩
    rw [setLAverage_eq, hv, div_one]
    exact (setLIntegral_le_lintegral _ _).trans hE
  refine ⟨t, ht, ?_⟩
  have key : ∀ y₁ ∈ Ioo 0 π, ∀ y₂ ∈ Ioo 0 π, y₁ ≤ y₂ → (f ⟨t, y₂⟩ - f ⟨t, y₁⟩) ^ 2 ≤ π * E := by
    intro y₁ h₁ y₂ h₂ h12
    have hsub : Icc y₁ y₂ ⊆ Ioo 0 π := fun y hy => ⟨h₁.1.trans_le hy.1, hy.2.trans_lt h₂.2⟩
    have h3 := sq_diff_le (g := fun y => f ⟨t, y⟩) (g' := fun y => fderiv ℝ f ⟨t, y⟩ Complex.I) h12
      (fun y hy => line_v hs (hsub hy)) ((cont_grad hs Complex.I).comp (by
        have : Continuous fun y : ℝ => (⟨t, y⟩ : ℂ) := by
          simp only [Complex.mk_eq_add_mul_I]; fun_prop
        exact this.continuousOn) fun y hy => hsub hy)
    have h4 : ENNReal.ofReal ((f ⟨t, y₂⟩ - f ⟨t, y₁⟩) ^ 2) ≤ ENNReal.ofReal (π * E) := by
      refine h3.trans ?_
      rw [ENNReal.ofReal_mul Real.pi_pos.le]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith [h₁.1, h₂.2])) (le_trans ?_ h1)
      refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal
        (grad_le (f := f) ⟨t, y⟩ Complex.I Complex.norm_I)).trans ?_
      exact lintegral_mono_set hsub
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4
  have key' : ∀ y₁ ∈ Ioo 0 π, ∀ y₂ ∈ Ioo 0 π, (f ⟨t, y₁⟩ - f ⟨t, y₂⟩) ^ 2 ≤ π * E := by
    intro y₁ h₁ y₂ h₂
    rcases le_total y₁ y₂ with h | h
    · rw [← neg_sq, neg_sub]; exact key y₁ h₁ y₂ h₂ h
    · exact key y₂ h₂ y₁ h₁ h
  have hline : ContinuousOn (fun y : ℝ => f ⟨t, y⟩) (Icc 0 π) := by
    refine hc.comp ?_ fun y hy => hy
    have : Continuous fun y : ℝ => (⟨t, y⟩ : ℂ) := by
      simp only [Complex.mk_eq_add_mul_I]; fun_prop
    exact this.continuousOn
  have key2 : ∀ p ∈ Icc (0 : ℝ) π ×ˢ Icc (0 : ℝ) π, (f ⟨t, p.1⟩ - f ⟨t, p.2⟩) ^ 2 ≤ π * E := by
    have h5 : ContinuousOn (fun p : ℝ × ℝ => (f ⟨t, p.1⟩ - f ⟨t, p.2⟩) ^ 2)
        (Icc (0 : ℝ) π ×ˢ Icc (0 : ℝ) π) :=
      ((hline.comp continuousOn_fst fun p hp => hp.1).sub
        (hline.comp continuousOn_snd fun p hp => hp.2)).pow 2
    have h6 : closure (Ioo (0 : ℝ) π ×ˢ Ioo (0 : ℝ) π) = Icc (0 : ℝ) π ×ˢ Icc (0 : ℝ) π := by
      rw [closure_prod_eq, closure_Ioo Real.pi_pos.ne]
    intro p hp
    exact ContinuousWithinAt.closure_le (f := fun p : ℝ × ℝ => (f ⟨t, p.1⟩ - f ⟨t, p.2⟩) ^ 2)
      (g := fun _ => π * E) (h6 ▸ hp) ((h5 p hp).mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
      continuousWithinAt_const fun q hq => key' _ hq.1 _ hq.2
  intro z hz w hw e1 e2
  have h7 := key2 (z.im, w.im) ⟨hz, hw⟩
  simp only at h7
  rwa [← e1, show (⟨z.re, w.im⟩ : ℂ) = w from Complex.ext (by rw [e1, e2]) rfl] at h7

/-- **Two levels need room.** -/
theorem cross_room (hs : ContDiffOn ℝ 1 f Sopen) (hE0 : 0 ≤ E)
    (hE : ∫⁻ z in Sopen, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) ≤ ENNReal.ofReal E) {t₁ t₂ : ℝ}
    (h12 : t₁ ≤ t₂) (h : ∀ y ∈ Ioo 0 π, (f ⟨t₂, y⟩ - f ⟨t₁, y⟩) ^ 2 = 1) :
    π ≤ (t₂ - t₁) * E := by
  rw [lint_strip' (meas_grad f)] at hE
  have h1 : ∀ y ∈ Ioo 0 π, ENNReal.ofReal 1 ≤ ENNReal.ofReal (t₂ - t₁) *
      ∫⁻ t : ℝ, ENNReal.ofReal (‖fderiv ℝ f ⟨t, y⟩‖ ^ 2) := by
    intro y hy
    have h3 := sq_diff_le (g := fun t => f ⟨t, y⟩) (g' := fun t => fderiv ℝ f ⟨t, y⟩ 1) h12
      (fun t _ => line_h hs hy) ((cont_grad hs 1).comp (by
        have : Continuous fun t : ℝ => (⟨t, y⟩ : ℂ) := by
          simp only [Complex.mk_eq_add_mul_I]; fun_prop
        exact this.continuousOn) fun t _ => hy)
    rw [← h y hy]
    refine h3.trans (mul_le_mul' le_rfl ?_)
    refine (lintegral_mono fun t => ENNReal.ofReal_le_ofReal
      (grad_le (f := f) ⟨t, y⟩ 1 norm_one)).trans ?_
    exact setLIntegral_le_lintegral _ _
  have hm : Measurable fun y : ℝ => ∫⁻ t : ℝ, ENNReal.ofReal (‖fderiv ℝ f ⟨t, y⟩‖ ^ 2) := by
    have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (‖fderiv ℝ f ⟨p.1, p.2⟩‖ ^ 2) :=
      (meas_grad f).comp Complex.measurableEquivRealProd.symm.measurable
    exact hm.lintegral_prod_left'
  have h2 : ENNReal.ofReal π ≤ ENNReal.ofReal ((t₂ - t₁) * E) := by
    calc ENNReal.ofReal π = ∫⁻ y in Ioo (0 : ℝ) π, ENNReal.ofReal 1 := by simp
      _ ≤ ∫⁻ y in Ioo (0 : ℝ) π, ENNReal.ofReal (t₂ - t₁) *
          ∫⁻ t : ℝ, ENNReal.ofReal (‖fderiv ℝ f ⟨t, y⟩‖ ^ 2) :=
        setLIntegral_mono' measurableSet_Ioo h1
      _ = ENNReal.ofReal (t₂ - t₁) * ∫⁻ y in Ioo (0 : ℝ) π,
          ∫⁻ t : ℝ, ENNReal.ofReal (‖fderiv ℝ f ⟨t, y⟩‖ ^ 2) := lintegral_const_mul _ hm
      _ ≤ ENNReal.ofReal (t₂ - t₁) * ENNReal.ofReal E := mul_le_mul' le_rfl hE
      _ = _ := (ENNReal.ofReal_mul (by linarith)).symm
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) hE0)).1 h2

end strip

/-! ### Heights in the plane of the chart -/

theorem lg_re (p : Sph) : (lg p).re = level p := by
  unfold lg level
  exact Complex.log_re _

theorem level_logPoint (z : ℂ) : level (logPoint z) = z.re := by
  show Real.log ‖Complex.exp z‖ = _
  rw [Complex.norm_exp, Real.log_exp]

theorem level_realPt (x : ℝ) : level (realPt x) = Real.log |x| := by
  show Real.log ‖((x : ℝ) : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_eq_abs]

theorem exchange_notMem {q : Sph} {ρ ρ' : ℝ} (hρ : 0 ≤ ρ') (h : ρ * ρ' < 1) (hq : q ∈ lowC ρ) :
    exchange q ∉ lowC ρ' := by
  obtain ⟨z, hz, rfl⟩ := hq
  rw [mem_closedBall_zero_iff] at hz
  by_cases h0 : z = 0
  · rw [h0, N6_3.exchange_zero]
    exact pole_lowC _
  · rw [N6_3.exchange_pt h0, mem_lowC, norm_neg, norm_inv, not_le]
    have h1 : 0 < ‖z‖ := norm_pos_iff.2 h0
    rw [← one_div, lt_div_iff₀ h1, mul_comm]
    exact (mul_le_mul_of_nonneg_right hz hρ).trans_lt h

theorem mem_of_exchange {q : Sph} {ρ : ℝ} (hρ : 0 < ρ) (h : exchange q ∉ lowC ρ) : q ∈ lowC ρ⁻¹ := by
  induction q using OnePoint.rec with
  | infty => exact absurd (by rw [show OnePoint.infty = pole from rfl, N6_3.exchange_pole, mem_lowC]; simpa using hρ.le) h
  | coe z =>
    show pt z ∈ _
    rw [mem_lowC]
    by_cases h0 : z = 0
    · rw [h0, norm_zero]; positivity
    · rw [show (OnePoint.some z : Sph) = pt z from rfl, N6_3.exchange_pt h0, mem_lowC, norm_neg, norm_inv, not_le] at h
      exact ((lt_inv_comm₀ hρ (norm_pos_iff.2 h0)).1 h).le

/-- A cutoff read in a chart. -/
theorem read_cut {Φ : SphereMap} (hΦ : Cht Φ) {L r : ℝ} (hL : 0 < L) (hr : 0 < r) :
    ∃ f : ℂ → ℝ, ContDiffOn ℝ 1 f Sopen ∧ ContinuousOn f Sclosed ∧
      (∫⁻ z in Sopen, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) ≤ ENNReal.ofReal (eA / L)) ∧
      (∀ z, Φ (logPoint z) ∈ lowC (Real.exp (-L) * r) → f z = 1) ∧
      ∀ z, Φ (logPoint z) ∉ lowC r → f z = 0 := by
  obtain ⟨u, us, uc, -, u1, u0, uE⟩ := exists_cutL hL hr
  obtain ⟨hs, hE⟩ := lint_energy hΦ.zp us uc uE
  have he : EqOn (fun z => ext u (Φ (logPoint z))) (u ∘ (localCoord Φ ∘ Complex.exp)) Sopen := by
    intro w hw
    show ext u (Φ (pt (Complex.exp w))) = u (localCoord Φ (Complex.exp w))
    rw [hΦ.pt_eq (logPoint_half hw)]
    rfl
  refine ⟨fun z => ext u (Φ (logPoint z)), hs.congr he,
    (continuous_ext us.continuous uc).comp_continuousOn (continuousOn_read hΦ), ?_, ?_, ?_⟩
  · refine le_trans (le_of_eq (setLIntegral_congr_fun isOpen_Sopen.measurableSet fun z hz => ?_)) hE
    have h2 : (fun z => ext u (Φ (logPoint z))) =ᶠ[𝓝 z] u ∘ (localCoord Φ ∘ Complex.exp) :=
      Filter.eventually_of_mem (isOpen_Sopen.mem_nhds hz) he
    rw [h2.fderiv_eq]
  · rintro z ⟨ζ, hζ, e⟩
    show ext u (Φ (logPoint z)) = 1
    rw [← e]
    exact u1 ζ (by simpa using hζ)
  · intro z hz
    show ext u (Φ (logPoint z)) = 0
    generalize Φ (logPoint z) = p at hz
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z => exact u0 z (le_of_not_ge fun h => hz (mem_lowC.2 h))

/-- The points of the closed half-plane at one level. -/
def arcAt (t : ℝ) : Set Sph := {p ∈ closure half | p ≠ pt 0 ∧ p ≠ pole ∧ level p = t}

theorem logPoint_arc {z : ℂ} (hz : z ∈ Sclosed) : logPoint z ∈ arcAt z.re :=
  ⟨logPoint_mem hz, fun e => Complex.exp_ne_zero z (OnePoint.coe_injective e),
    OnePoint.coe_ne_infty _, level_logPoint z⟩

/-- **A high semicircle.** -/
theorem slice_high {Φ : SphereMap} (hΦ : Cht Φ) {s : Side} {r L a : ℝ} (hr : 0 < r) (hL : π * eA < L)
    (hb : ∀ x ∈ Ioo a (a + 1), Φ (realPt (s.sign * Real.exp x)) ∉ lowC r) :
    ∃ t ∈ Ioo a (a + 1), ∀ p ∈ arcAt t, Φ p ∉ lowC (Real.exp (-L) * r) := by
  have hL0 : 0 < L := (mul_pos Real.pi_pos eA_pos).trans hL
  obtain ⟨f, hs, hc, hE, h1, h0⟩ := read_cut hΦ hL0 hr
  obtain ⟨t, ht, hf⟩ := flat_slice hs hc (div_pos eA_pos hL0).le hE a
  refine ⟨t, ht, fun p ⟨hp, hp0, hp1, hpt⟩ hlow => ?_⟩
  obtain ⟨h2, h3⟩ := lg_spec hp hp0 hp1
  set w : ℂ := ⟨t, bankCoord s⟩ with hw
  have hwS : w ∈ Sclosed := by
    cases s <;> simp [hw, Sclosed, bankCoord, Side.select, Real.pi_pos.le]
  have hwb : logPoint w = realPt (s.sign * Real.exp t) := by
    show pt (Complex.exp w) = _
    rw [exp_bank (s := s) rfl]
    rfl
  have h4 := hf (lg p) h2 w hwS (by rw [lg_re, hpt]) rfl
  rw [h1 _ (by rwa [h3]), h0 w (by rw [hwb]; exact hb t ht)] at h4
  have h5 : π * (eA / L) < 1 := by
    rw [← mul_div_assoc, div_lt_one hL0]
    exact hL
  norm_num at h4
  linarith

/-- **Two whole semicircles at different heights are far apart.** -/
theorem room {Φ : SphereMap} (hΦ : Cht Φ) {r L t₁ t₂ : ℝ} (hr : 0 < r) (hL : 0 < L) (h12 : t₁ ≤ t₂)
    (h : ((∀ p ∈ arcAt t₁, Φ p ∉ lowC r) ∧ ∀ p ∈ arcAt t₂, Φ p ∈ lowC (Real.exp (-L) * r)) ∨
      ((∀ p ∈ arcAt t₂, Φ p ∉ lowC r) ∧ ∀ p ∈ arcAt t₁, Φ p ∈ lowC (Real.exp (-L) * r))) :
    π * L ≤ (t₂ - t₁) * eA := by
  obtain ⟨f, hs, hc, hE, h1, h0⟩ := read_cut hΦ hL hr
  have h2 := cross_room hs (div_pos eA_pos hL).le hE h12 fun y hy => by
    have m1 := logPoint_arc (z := ⟨t₁, y⟩) ⟨hy.1.le, hy.2.le⟩
    have m2 := logPoint_arc (z := ⟨t₂, y⟩) ⟨hy.1.le, hy.2.le⟩
    rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h1 _ (h4 _ m2), h0 _ (h3 _ m1)]; norm_num
    · rw [h1 _ (h4 _ m1), h0 _ (h3 _ m2)]; norm_num
  rw [← mul_div_assoc, le_div_iff₀ hL] at h2
  exact h2

/-- A semicircle that is low, from a low piece of the bank. -/
theorem slice_low {Φ : SphereMap} (hΦ : Cht Φ) {s : Side} {r L a : ℝ} (hr : 0 < r) (hL : π * eA < L)
    (hb : ∀ x ∈ Ioo a (a + 1), Φ (realPt (s.sign * Real.exp x)) ∈ lowC (Real.exp (-(2 * L)) * r)) :
    ∃ t ∈ Ioo a (a + 1), ∀ p ∈ arcAt t, Φ p ∈ lowC r := by
  have hL0 : 0 < L := (mul_pos Real.pi_pos eA_pos).trans hL
  obtain ⟨t, ht, h⟩ := slice_high (cht_exchange.comp hΦ) (s := s) (r := Real.exp L * r⁻¹) (a := a)
    (by positivity) hL fun x hx => by
      refine exchange_notMem (by positivity) ?_ (hb x hx)
      have : Real.exp (-(2 * L)) * r * (Real.exp L * r⁻¹) = Real.exp (-L) := by
        rw [show Real.exp (-(2 * L)) * r * (Real.exp L * r⁻¹) =
          Real.exp (-(2 * L)) * Real.exp L * (r * r⁻¹) by ring, ← Real.exp_add, mul_inv_cancel₀ hr.ne']
        ring_nf
      rw [this, Real.exp_lt_one_iff]
      linarith
  refine ⟨t, ht, fun p hp => ?_⟩
  have h1 := mem_of_exchange (by positivity) (h p hp)
  have : (Real.exp (-L) * (Real.exp L * r⁻¹))⁻¹ = r := by
    rw [← mul_assoc, ← Real.exp_add]
    simp
  rwa [this] at h1

/-- **Falling heights need a large ratio of positions.** -/
theorem ratio_up {Φ : SphereMap} (hΦ : Cht Φ) {s : Side} {r L a b : ℝ} (hr : 0 < r) (hL : π * eA < L)
    (hab : a + 1 ≤ b) (h1 : ∀ x ∈ Ioo a (a + 1), Φ (realPt (s.sign * Real.exp x)) ∉ lowC r)
    (h2 : ∀ x ∈ Ioo b (b + 1), Φ (realPt (s.sign * Real.exp x)) ∈ lowC (Real.exp (-(4 * L)) * r)) :
    π * L ≤ (b - a + 1) * eA := by
  have hL0 : 0 < L := (mul_pos Real.pi_pos eA_pos).trans hL
  obtain ⟨t₁, ht₁, h3⟩ := slice_high hΦ hr hL h1
  obtain ⟨t₂, ht₂, h4⟩ := slice_low hΦ (r := Real.exp (-(2 * L)) * r) (by positivity) hL (a := b)
    (s := s) fun x hx => by
      have := h2 x hx
      rwa [show -(4 * L) = -(2 * L) + -(2 * L) by ring, Real.exp_add, mul_assoc] at this
  have h5 := room hΦ (r := Real.exp (-L) * r) (L := L) (by positivity) hL0
    (ht₁.2.le.trans (hab.trans ht₂.1.le)) (Or.inl ⟨h3, fun p hp => by
      have := h4 p hp
      rwa [show -(2 * L) = -L + -L by ring, Real.exp_add, mul_assoc] at this⟩)
  refine h5.trans (mul_le_mul_of_nonneg_right (by linarith [ht₁.1, ht₂.2]) eA_pos.le)

/-- **Rising heights need a large ratio of positions.** -/
theorem ratio_down {Φ : SphereMap} (hΦ : Cht Φ) {s : Side} {r L a b : ℝ} (hr : 0 < r)
    (hL : π * eA < L) (hab : a + 1 ≤ b)
    (h1 : ∀ x ∈ Ioo b (b + 1), Φ (realPt (s.sign * Real.exp x)) ∉ lowC r)
    (h2 : ∀ x ∈ Ioo a (a + 1), Φ (realPt (s.sign * Real.exp x)) ∈ lowC (Real.exp (-(4 * L)) * r)) :
    π * L ≤ (b - a + 1) * eA := by
  have hL0 : 0 < L := (mul_pos Real.pi_pos eA_pos).trans hL
  obtain ⟨t₂, ht₂, h3⟩ := slice_high hΦ hr hL h1
  obtain ⟨t₁, ht₁, h4⟩ := slice_low hΦ (r := Real.exp (-(2 * L)) * r) (by positivity) hL (a := a)
    (s := s) fun x hx => by
      have := h2 x hx
      rwa [show -(4 * L) = -(2 * L) + -(2 * L) by ring, Real.exp_add, mul_assoc] at this
  have h5 := room hΦ (r := Real.exp (-L) * r) (L := L) (by positivity) hL0
    (ht₁.2.le.trans (hab.trans ht₂.1.le)) (Or.inr ⟨h3, fun p hp => by
      have := h4 p hp
      rwa [show -(2 * L) = -L + -L by ring, Real.exp_add, mul_assoc] at this⟩)
  refine h5.trans (mul_le_mul_of_nonneg_right (by linarith [ht₁.1, ht₂.2]) eA_pos.le)

end IGBlueprint.Lib.N10_7Fin
