import IGBlueprint.Lib.N79_1CmnTst
import IGBlueprint.Lib.N79_1PosFrmBox
import LQGMetric.Field.ZeroBoundaryVar

/-!
# Node 79.1, `FieldEdge`: the energy estimate at the circle of a chart

A test which is carried by the ring `exp (-t) < ‖z‖ < 1` and bounded by `M` pairs with a function of `C_c^∞(W)`, read in the chart, at most like
`M t^{3/2}` times the root of the energy. In the coordinate `log z` this is the box estimate `Frm.box_bound`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.QMarkov
open scoped Real Classical ENNReal

namespace IGBlueprint.Lib.N79_1Cmn

open LQGMetric QuantumZipper QuantumZipper.K3
open IGBlueprint.Lib.N79_1Pos.Frm (at_ at_re at_im box_bound)

/-- the box of the coordinate `log z` -/
def lbox (t : ℝ) : Set ℂ := Ioo (-t) 0 ×ℂ Ioo (-π) π

theorem isOpen_lbox (t : ℝ) : IsOpen (lbox t) := isOpen_Ioo.reProdIm isOpen_Ioo

theorem exp_inj_lbox (t : ℝ) : InjOn Complex.exp (lbox t) := fun a ha b hb h => by
  rw [← Complex.log_exp ha.2.1 ha.2.2.le, ← Complex.log_exp hb.2.1 hb.2.2.le, h]

/-- the ring which carries the test -/
def rim (t : ℝ) : Set ℂ := {z | Real.exp (-t) < ‖z‖ ∧ ‖z‖ < 1}

theorem isOpen_rim (t : ℝ) : IsOpen (rim t) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem exp_mem_rim {t : ℝ} {w : ℂ} (hw : w ∈ lbox t) : Complex.exp w ∈ rim t := by
  have h1 : -t < w.re := hw.1.1
  have h2 : w.re < 0 := hw.1.2
  exact ⟨by rw [Complex.norm_exp]; exact Real.exp_lt_exp.2 h1, by rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.2 h2⟩

theorem exp_image_lbox (t : ℝ) : rim t ∩ Complex.slitPlane ⊆ Complex.exp '' lbox t := by
  rintro z ⟨⟨h1, h2⟩, h3⟩
  have h0 : z ≠ 0 := Complex.slitPlane_ne_zero h3
  have hp : 0 < ‖z‖ := norm_pos_iff.2 h0
  refine ⟨Complex.log z, ⟨⟨?_, ?_⟩, Complex.neg_pi_lt_arg z |>.trans_eq (Complex.log_im z).symm, ?_⟩, Complex.exp_log h0⟩
  · rw [Complex.log_re, Real.lt_log_iff_exp_lt hp]; exact h1
  · rw [Complex.log_re]; exact Real.log_neg hp h2
  · show (Complex.log z).im < π
    rw [Complex.log_im]
    exact lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.mem_slitPlane_iff_arg.1 h3).1

theorem ae_slit : ∀ᵐ z : ℂ, z ∈ Complex.slitPlane := by
  have h : ∀ᵐ p : ℝ × ℝ, p ∈ polarCoord.source := by
    filter_upwards [polarCoord_source_ae_eq_univ] with p hp
    exact (Eq.mpr hp trivial : polarCoord.source p)
  have h1 := Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae h
  filter_upwards [h1] with z hz
  exact hz

variable {W : Window} {d : ℂ → ℂ}

/-- the inverse of the chart in the coordinate `log z` -/
def lback (W : Window) (d : ℂ → ℂ) : ℂ → ℂ := back W d ∘ Complex.exp

theorem lback_conf (hd : DifferentiableOn ℂ d (points W)) (hi : InjOn d (points W)) {t : ℝ} (hr : rim t ⊆ d '' points W) :
    IsConformalOnto (lback W d) (lbox t) (lback W d '' lbox t) := by
  have hm : MapsTo Complex.exp (lbox t) (d '' points W) := fun w hw => hr (exp_mem_rim hw)
  have h1 : DifferentiableOn ℂ (lback W d) (lbox t) := (back_diff hd hi).comp Complex.differentiable_exp.differentiableOn hm
  have h2 : InjOn (lback W d) (lbox t) := fun a ha b hb h => by
    refine exp_inj_lbox t ha hb ?_
    have h3 := congrArg d h
    simp only [lback, Function.comp_apply] at h3
    rwa [chart_back (hm ha), chart_back (hm hb)] at h3
  exact ⟨isOpen_lbox t, h1, h2, rfl, fun z hz => CA.deriv_ne_zero_of_injOn (isOpen_lbox t) h1 h2 hz⟩

/-- In the coordinate `log z` the energy does not grow. -/
theorem energy_lback (hd : DifferentiableOn ℂ d (points W)) (hi : InjOn d (points W)) {t : ℝ} (hr : rim t ⊆ d '' points W)
    {f : ℂ → ℝ} (hf : f ∈ zeroSpace (W : Set ℂ)) :
    ∫⁻ w in lbox t, ‖fderiv ℝ (f ∘ lback W d) w‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * π * dirichletEnergyOn (W : Set ℂ) f) := by
  have h1 := lintegral_norm_fderiv_sq_comp (lback_conf hd hi hr) hf.1
  have e : ∀ (g : ℂ → ℝ) (S : Set ℂ), ∫⁻ w in S, ‖fderiv ℝ g w‖ₑ ^ 2 = ∫⁻ w in S, ENNReal.ofReal (‖fderiv ℝ g w‖ ^ 2) := fun g S => by
    refine lintegral_congr fun w => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [e, h1]
  have hi2 : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) (W : Set ℂ) := (isDNSpace_zeroSpace (W : Set ℂ)).energy f hf
  have h2 : 2 * π * dirichletEnergyOn (W : Set ℂ) f = ∫ z in (W : Set ℂ), ‖fderiv ℝ f z‖ ^ 2 := by
    unfold dirichletEnergyOn; field_simp
  rw [h2, ofReal_integral_eq_lintegral_ofReal hi2 (Eventually.of_forall fun _ => sq_nonneg _)]
  refine lintegral_mono_set ?_
  rintro _ ⟨w, hw, rfl⟩
  exact back_mem (hr (exp_mem_rim hw))

/-- A function with compact support in the window is 0 near the circle. -/
theorem zero_near (hc : Chart W d) {t : ℝ} (hr : rim t ⊆ d '' points W) {f : ℂ → ℝ} (hf : f ∈ zeroSpace (W : Set ℂ)) :
    ∃ c : ℝ, c < 0 ∧ ∀ w ∈ lbox t, c ≤ w.re → (f ∘ lback W d) w = 0 := by
  have hfW : tsupport f ⊆ points W := hf.2.2
  have hK : IsCompact (d '' tsupport f) := hf.2.1.isCompact.image_of_continuousOn (hc.diff.continuousOn.mono hfW)
  obtain ⟨ρ, hρ, h1⟩ : ∃ ρ : ℝ, ρ < 1 ∧ ∀ x ∈ d '' tsupport f, ‖x‖ ≤ ρ := by
    rcases (d '' tsupport f).eq_empty_or_nonempty with h | h
    · exact ⟨0, one_pos, fun x hx => by rw [h] at hx; exact hx.elim⟩
    · obtain ⟨x, hx, hm⟩ := hK.exists_isMaxOn h continuous_norm.continuousOn
      obtain ⟨z, hz, rfl⟩ := hx
      exact ⟨‖d z‖, mem_ball_zero_iff.1 (hc.maps (hfW hz)), fun y hy => hm hy⟩
  obtain ⟨c, hc0, hc1⟩ : ∃ c : ℝ, c < 0 ∧ ρ < Real.exp c := by
    have h2 : Tendsto Real.exp (𝓝[<] 0) (𝓝 1) := by
      rw [← Real.exp_zero]; exact Real.continuous_exp.continuousAt.continuousWithinAt
    obtain ⟨c, h3, h4⟩ := ((h2.eventually (lt_mem_nhds hρ)).and self_mem_nhdsWithin).exists
    exact ⟨c, h4, h3⟩
  refine ⟨c, hc0, fun w hw hcw => ?_⟩
  by_contra h
  have h3 : back W d (Complex.exp w) ∈ tsupport f := subset_tsupport f h
  have h4 := h1 _ (mem_image_of_mem d h3)
  rw [chart_back (hr (exp_mem_rim hw)), Complex.norm_exp] at h4
  exact absurd (hc1.trans_le (Real.exp_le_exp.2 hcw)) (not_lt.2 h4)

/-- The pairing in the coordinate `log z`. -/
theorem pair_lback (hc : Chart W d) {t : ℝ} (hr : rim t ⊆ d '' points W) {M : ℝ} {ψ : ℂ → ℝ}
    (h0 : ∀ z ∉ rim t, ψ z = 0) (hb : ∀ z, |ψ z| ≤ M) (f : ℂ → ℝ) :
    ‖∫ z, f z * pull W d ψ z‖ₑ ≤ ENNReal.ofReal M * ∫⁻ w in lbox t, ‖(f ∘ lback W d) w‖ₑ := by
  rw [integral_pull hc.diff hc.inj f ψ fun z hz => h0 z fun h => hz (hr h)]
  have hE : ∫⁻ x in Complex.exp '' lbox t, ‖f (back W d x)‖ₑ ≤ ∫⁻ w in lbox t, ‖(f ∘ lback W d) w‖ₑ := by
    rw [lintegral_comp_holo (isOpen_lbox t) Complex.differentiable_exp.differentiableOn (exp_inj_lbox t)
      (fun z _ => by rw [Complex.deriv_exp]; exact Complex.exp_ne_zero z) (isOpen_lbox t).measurableSet subset_rfl]
    refine setLIntegral_mono' (isOpen_lbox t).measurableSet fun w hw => ?_
    rw [Complex.deriv_exp]
    have h1 := (exp_mem_rim hw).2
    have h2 : ENNReal.ofReal (‖Complex.exp w‖ ^ 2) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (norm_nonneg _) h1.le)
    calc _ ≤ 1 * ‖f (back W d (Complex.exp w))‖ₑ := by gcongr
      _ = _ := one_mul _
  refine (enorm_integral_le_lintegral_enorm _).trans (le_trans ?_ (mul_le_mul_right hE _))
  have hms : MeasurableSet (Complex.exp '' lbox t) :=
    (CA.isOpen_image_of_injOn' (isOpen_lbox t) Complex.differentiable_exp.differentiableOn (exp_inj_lbox t)).measurableSet
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hms]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_slit] with x hx
  by_cases h : x ∈ rim t
  · rw [indicator_of_mem (exp_image_lbox t ⟨h, hx⟩), enorm_mul, mul_comm]
    refine mul_le_mul_left ?_ _
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hb x)
  · rw [h0 x h, mul_zero, enorm_zero]
    exact zero_le

/-- **The energy estimate.** -/
theorem pair_rim (hc : Chart W d) {t : ℝ} (ht : 0 < t) (hr : rim t ⊆ d '' points W) {M : ℝ} (hM : 0 ≤ M) {ψ : ℂ → ℝ}
    (h0 : ∀ z ∉ rim t, ψ z = 0) (hb : ∀ z, |ψ z| ≤ M) {f : ℂ → ℝ} (hf : f ∈ zeroSpace (W : Set ℂ)) :
    (∫ z, f z * pull W d ψ z) ^ 2 ≤ M ^ 2 * (t ^ 2 * (t * (2 * π)) * (2 * π)) * dirichletEnergyOn (W : Set ℂ) f := by
  set Dn := dirichletEnergyOn (W : Set ℂ) f with hDn
  have hD0 : 0 ≤ Dn := by rw [hDn]; unfold dirichletEnergyOn; positivity
  have hcf := lback_conf hc.diff hc.inj hr
  have hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f ∘ lback W d) (lbox t) :=
    hf.1.comp_contDiffOn ((hcf.diffOn.contDiffOn (isOpen_lbox t)).restrict_scalars ℝ)
  obtain ⟨c, hc0, hz⟩ := zero_near hc hr hf
  have hbox := box_bound (g := f ∘ lback W d) (X := Ioo (-t) 0) (T := Ioo (-t) 0) (J := Ioo (-π) π) isOpen_Ioo isOpen_Ioo subset_rfl
    measurableSet_Ioo (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) hg (fun y hy x hx => by
      have hx' : max x c ∈ Ioo (-t) 0 := ⟨hx.1.trans_le (le_max_left _ _), max_lt hx.2 hc0⟩
      refine ⟨max x c, hz _ ⟨?_, ?_⟩ ?_, ordConnected_Ioo.uIcc_subset hx' hx⟩
      · rw [mem_preimage, at_re]; exact hx'
      · rw [mem_preimage, at_im]; exact hy
      · rw [at_re]; exact le_max_right _ _)
  have hen := energy_lback hc.diff hc.inj hr hf
  have v1 : volume (Ioo (-t) 0) = ENNReal.ofReal t := by rw [Real.volume_Ioo]; congr 1; ring
  have v2 : volume (Ioo (-π) π) = ENNReal.ofReal (2 * π) := by rw [Real.volume_Ioo]; congr 1; ring
  have hfin : ‖∫ z, f z * pull W d ψ z‖ₑ ^ 2 ≤ ENNReal.ofReal (M ^ 2 * (t ^ 2 * (t * (2 * π)) * (2 * π)) * Dn) := by
    calc _ ≤ (ENNReal.ofReal M * ∫⁻ w in lbox t, ‖(f ∘ lback W d) w‖ₑ) ^ 2 := pow_le_pow_left' (pair_lback hc hr h0 hb f) 2
      _ ≤ ENNReal.ofReal M ^ 2 * (ENNReal.ofReal t ^ 2 * (ENNReal.ofReal t * ENNReal.ofReal (2 * π)) * ENNReal.ofReal (2 * π * Dn)) := by
        rw [mul_pow]
        gcongr
        refine hbox.trans ?_
        rw [v1, v2]
        gcongr
        exact hen
      _ = _ := by
        rw [← ENNReal.ofReal_pow hM, ← ENNReal.ofReal_pow ht.le, ← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs] at hfin
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfin

/-- The variance of a test which is carried by a ring at the circle. -/
theorem cov_rim (hc : Chart W d) {t : ℝ} (ht : 0 < t) (hr : rim t ⊆ d '' points W) {M : ℝ} (hM : 0 ≤ M) {ψ : ℂ → ℝ}
    (h0 : ∀ z ∉ rim t, ψ z = 0) (hb : ∀ z, |ψ z| ≤ M) {χ : Test W} (hχ : ⇑χ = pull W d ψ) :
    zeroGFFTestCov W χ χ ≤ M ^ 2 * (t ^ 2 * (t * (2 * π)) * (2 * π)) := by
  have hb0 : 0 ≤ M ^ 2 * (t ^ 2 * (t * (2 * π)) * (2 * π)) := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hb0, ofReal_zeroGFFTestCov_self hc.adm]
  refine iSup₂_le fun f hf => ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hf.2, hχ]
  exact pair_rim hc ht hr hM h0 hb hf.1

end IGBlueprint.Lib.N79_1Cmn
