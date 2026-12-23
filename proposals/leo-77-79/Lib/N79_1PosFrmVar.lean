import IGBlueprint.Lib.N79_1PosFrmBox
import IGBlueprint.Lib.N79_1PosFldPts
import InteractingSLE.GFF.LocalSets.PointVariance
import LQGMetric.Field.ZeroBoundaryVar

/-!
# `RemainderStep` of 79.1: the variance of a bump near an edge

`E` maps the strip of width `s` onto the domain, with period `2 π i`. A bump of radius `δ` at `z`, `δ ≤ edge s z / 2`, `δ ≤ 3`, carried by `E`,
has variance at most `var0 * δ ^ 3 * edge s z`: the field is 0 at the edge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Pos.Frm

open IGBlueprint LQGMetric QuantumZipper QuantumZipper.K3 InteractingSLE.GFF
open IGBlueprint.Lib.N79_2 (Cover strip isOpen_strip)
open IGBlueprint.Lib.N79_1Pos.Fld (edge)

variable {s : ℝ} {E σ : ℂ → ℂ} {U : Window}

/-- The constant of the variance bound. -/
def var0 : ℝ := expNegInvGlue 1 ^ 2 * (16 * (2 * π))

theorem var0_nonneg : 0 ≤ var0 := by unfold var0; positivity

theorem energy_box (hE : Cover s E σ) (hU : (U : Set ℂ) = E '' strip s) {T J : Set ℝ} {y δ : ℝ} (hT : IsOpen T) (hTs : T ⊆ Ioo 0 s)
    (hJ : J = Ioo (y - δ) (y + δ)) (hδ : δ ≤ 3) {f : ℂ → ℝ} (hf : f ∈ zeroSpace (U : Set ℂ)) :
    ∫⁻ w in T ×ℂ J, ‖fderiv ℝ (f ∘ E) w‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * π * dirichletEnergyOn (U : Set ℂ) f) := by
  subst hJ
  set Q := T ×ℂ Ioo (y - δ) (y + δ)
  have hQ : IsOpen Q := hT.reProdIm isOpen_Ioo
  have hQs : Q ⊆ strip s := fun w hw => hTs hw.1
  have hi : InjOn E Q := fun a ha b hb h => by
    obtain ⟨j, hj⟩ := hE.inj a (hQs ha) b (hQs hb) h
    have h1 := congrArg Complex.im hj
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one] at h1
    have ha' : a.im ∈ Ioo (y - δ) (y + δ) := ha.2
    have hb' : b.im ∈ Ioo (y - δ) (y + δ) := hb.2
    have hj0 : j = 0 := by
      by_contra h0
      have h2 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      have h3 := mul_le_mul_of_nonneg_right h2 Real.two_pi_pos.le
      rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos] at h3
      have h4 : |(j : ℝ) * (2 * π)| < 6 := abs_lt.2 ⟨by linarith [ha'.1, ha'.2, hb'.1, hb'.2], by linarith [ha'.1, ha'.2, hb'.1, hb'.2]⟩
      linarith [Real.pi_gt_three]
    rw [hj, hj0]; simp
  have hc : IsConformalOnto E Q (E '' Q) := ⟨hQ, hE.diff.mono hQs, hi, rfl, fun z hz => hE.deriv_ne_zero (hQs hz)⟩
  have h1 := lintegral_norm_fderiv_sq_comp hc hf.1
  have e : ∀ (g : ℂ → ℝ) (S : Set ℂ), ∫⁻ w in S, ‖fderiv ℝ g w‖ₑ ^ 2 = ∫⁻ w in S, ENNReal.ofReal (‖fderiv ℝ g w‖ ^ 2) := fun g S => by
    refine lintegral_congr fun w => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [e, h1]
  have hi2 : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) (U : Set ℂ) := (isDNSpace_zeroSpace (U : Set ℂ)).energy f hf
  have h2 : 2 * π * dirichletEnergyOn (U : Set ℂ) f = ∫ z in (U : Set ℂ), ‖fderiv ℝ f z‖ ^ 2 := by
    unfold dirichletEnergyOn; field_simp
  rw [h2, ofReal_integral_eq_lintegral_ofReal hi2 (Eventually.of_forall fun _ => sq_nonneg _)]
  exact lintegral_mono_set (by rw [hU]; exact image_mono hQs)

/-- The pairing with a bump. -/
theorem pair_bump (hE : Cover s E σ) (hU : (U : Set ℂ) = E '' strip s) {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hδ3 : δ ≤ 3)
    (hδe : δ ≤ edge s z / 2) {f : ℂ → ℝ} (hf : f ∈ zeroSpace (U : Set ℂ)) :
    (∫ w, f (E w) * bumpFun z δ w) ^ 2 ≤ var0 * δ ^ 3 * edge s z * dirichletEnergyOn (U : Set ℂ) f := by
  set e := edge s z with he
  have he0 : 0 < e := by linarith
  have h1 : e ≤ z.re := min_le_left _ _
  have h2 : e ≤ s - z.re := min_le_right _ _
  obtain ⟨ε, hε, hK⟩ := compact_edge hE hf.2.1.isCompact (hf.2.2.trans hU.le)
  set J := Ioo (z.im - δ) (z.im + δ) with hJ
  set X := Ioo (z.re - δ) (z.re + δ) with hX
  have hzero : ∀ x y : ℝ, x ∈ Ioo 0 s → (x ≤ ε ∨ s - ε ≤ x) → (f ∘ E) (at_ x y) = 0 := fun x y hx h => by
    refine image_eq_zero_of_notMem_tsupport (f := f) (x := E (at_ x y)) fun hm => ?_
    have h3 := hK (at_ x y) (by show (at_ x y).re ∈ Ioo 0 s; rwa [at_re]) hm
    rw [at_re] at h3
    rcases h with h | h <;> linarith [h3.1, h3.2]
  -- the side
  obtain ⟨T, hTo, hTs, hTv, hXT, hT⟩ : ∃ T : Set ℝ, IsOpen T ∧ T ⊆ Ioo 0 s ∧ volume T ≤ ENNReal.ofReal (2 * e) ∧ X ⊆ T ∧
      ∀ y ∈ J, ∀ x ∈ X, ∃ x', (f ∘ E) (at_ x' y) = 0 ∧ uIcc x' x ⊆ T := by
    rcases min_choice z.re (s - z.re) with h | h
    · have h' : e = z.re := h
      refine ⟨Ioo 0 (z.re + δ), isOpen_Ioo, Ioo_subset_Ioo le_rfl (by linarith), ?_, Ioo_subset_Ioo (by linarith) le_rfl, fun y _ x hx => ?_⟩
      · rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal (by linarith)
      · have hx' : 0 < x := by linarith [hx.1]
        have hm : 0 < min ε x := lt_min hε hx'
        refine ⟨min ε x / 2, hzero _ _ ⟨by positivity, by linarith [min_le_right ε x, hx.2]⟩ (Or.inl (by linarith [min_le_left ε x])), ?_⟩
        rw [uIcc_of_le (by linarith [min_le_right ε x])]
        exact fun t ht => ⟨by linarith [ht.1], ht.2.trans_lt hx.2⟩
    · have h' : e = s - z.re := h
      refine ⟨Ioo (z.re - δ) s, isOpen_Ioo, Ioo_subset_Ioo (by linarith) le_rfl, ?_, Ioo_subset_Ioo le_rfl (by linarith), fun y _ x hx => ?_⟩
      · rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal (by linarith)
      · have hx' : 0 < s - x := by linarith [hx.2]
        have hm : 0 < min ε (s - x) := lt_min hε hx'
        refine ⟨s - min ε (s - x) / 2, hzero _ _ ⟨by linarith [min_le_right ε (s - x), hx.1], by linarith⟩
          (Or.inr (by linarith [min_le_left ε (s - x)])), ?_⟩
        rw [uIcc_of_ge (by linarith [min_le_right ε (s - x)])]
        exact fun t ht => ⟨hx.1.trans_le ht.1, by linarith [ht.2]⟩
  have hTJ : T ×ℂ J ⊆ strip s := fun w hw => hTs hw.1
  have hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f ∘ E) (T ×ℂ J) :=
    hf.1.comp_contDiffOn (((hE.diff.contDiffOn (isOpen_strip s)).restrict_scalars ℝ).mono hTJ)
  have hbox := box_bound hTo isOpen_Ioo hXT measurableSet_Ioo (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) hg hT
  have hen := energy_box hE hU hTo hTs hJ hδ3 hf
  set D := dirichletEnergyOn (U : Set ℂ) f with hD
  have hD0 : 0 ≤ D := by rw [hD]; unfold dirichletEnergyOn; positivity
  have hv : ∀ a : ℝ, volume (Ioo (a - δ) (a + δ)) = ENNReal.ofReal (2 * δ) := fun a => by rw [Real.volume_Ioo]; congr 1; ring
  -- the pairing
  have hp : ‖∫ w, f (E w) * bumpFun z δ w‖ₑ ≤ ENNReal.ofReal (expNegInvGlue 1) * ∫⁻ w in X ×ℂ J, ‖(f ∘ E) w‖ₑ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator (isOpen_Ioo.reProdIm isOpen_Ioo).measurableSet]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun w => ?_)
    by_cases hw : dist w z < δ
    · have hw' : w ∈ X ×ℂ J := by
        have h3 := (Complex.abs_re_le_norm (w - z)).trans_lt (by rwa [← dist_eq_norm])
        have h4 := (Complex.abs_im_le_norm (w - z)).trans_lt (by rwa [← dist_eq_norm])
        rw [Complex.sub_re, abs_lt] at h3
        rw [Complex.sub_im, abs_lt] at h4
        exact ⟨⟨by linarith [h3.1], by linarith [h3.2]⟩, ⟨by linarith [h4.1], by linarith [h4.2]⟩⟩
      rw [indicator_of_mem hw', enorm_mul, mul_comm]
      refine mul_le_mul_left ?_ _
      rw [Real.enorm_eq_ofReal (bumpFun_nonneg _ _ _)]
      exact ENNReal.ofReal_le_ofReal (bumpFun_le _ _ _)
    · rw [bumpFun_eq_zero hδ (not_lt.1 hw), mul_zero, enorm_zero]; exact zero_le
  have hfin : ‖∫ w, f (E w) * bumpFun z δ w‖ₑ ^ 2 ≤ ENNReal.ofReal (var0 * δ ^ 3 * e * D) := by
    calc _ ≤ (ENNReal.ofReal (expNegInvGlue 1) * ∫⁻ w in X ×ℂ J, ‖(f ∘ E) w‖ₑ) ^ 2 := pow_le_pow_left' hp 2
      _ ≤ ENNReal.ofReal (expNegInvGlue 1) ^ 2 * (ENNReal.ofReal (2 * δ) ^ 2 * (ENNReal.ofReal (2 * e) * ENNReal.ofReal (2 * δ)) *
          ENNReal.ofReal (2 * π * D)) := by
        rw [mul_pow]
        gcongr
        refine hbox.trans ?_
        rw [hX, hv, hv]
        gcongr
      _ = _ := by
        have h0 : 0 ≤ expNegInvGlue 1 := expNegInvGlue.nonneg _
        rw [← ENNReal.ofReal_pow h0, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; unfold var0; ring
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs] at hfin
  have hv0 := var0_nonneg
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfin

/-- **Variance of a bump near an edge.** `χ` is the test on `U` which reads a function through `E` against the bump. -/
theorem cov_bump (hadm : ZBAdmissible U) (hE : Cover s E σ) (hU : (U : Set ℂ) = E '' strip s) {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hδ3 : δ ≤ 3)
    (hδe : δ ≤ edge s z / 2) {χ : Test U} (hχ : ∀ f : ℂ → ℝ, ∫ x, f x * χ x = ∫ w, f (E w) * bumpFun z δ w) :
    zeroGFFTestCov U χ χ ≤ var0 * δ ^ 3 * edge s z := by
  have hv0 := var0_nonneg
  have he0 : 0 < edge s z := by linarith
  have hb : 0 ≤ var0 * δ ^ 3 * edge s z := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hb, ofReal_zeroGFFTestCov_self hadm]
  refine iSup₂_le fun f hf => ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hf.2, hχ]
  exact pair_bump hE hU hδ hδ3 hδe hf.1

end IGBlueprint.Lib.N79_1Pos.Frm
