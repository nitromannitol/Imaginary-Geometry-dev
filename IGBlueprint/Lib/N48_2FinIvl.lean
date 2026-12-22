import IGBlueprint.Lib.N43_5FinWnd
import IGBlueprint.Lib.N43_5FinLim

/-!
# Node 48.2: a conformal map of the half-plane into itself along a boundary interval

`exists_ivl`: let `b` be conformal from the half-plane into the half-plane and leave every compact set at the interval `I`, with finite values.
Then `b` has real boundary values `p` on `I`, `p` is strictly increasing, and one argument of the derivative tends to zero at `I`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped Real
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_5Fin (Two Bank continuousAt_cayInv cayInv_im_eq trn isOpen_bank)
open IGBlueprint.Lib.N30_2Fin (cay cayInv cay_cayInv cayInv_cay)

theorem isOpen_H : IsOpen H := QuantumZipper.isOpen_H

theorem conf_id : IsConformalBijection id H H := ⟨differentiableOn_id, bijOn_id _⟩

theorem inv_id {w : ℂ} (hw : w ∈ H) : invFunOn id H w = w := (injOn_id H).leftInvOn_invFunOn hw

theorem trn_id (b : ℂ → ℂ) {w : ℂ} (hw : b w ∈ H) : trn id b w = cay (b w) := by
  unfold trn; rw [inv_id hw]

/-- The map `b` along the interval `I`. -/
structure Along (b : ℂ → ℂ) (I : Set ℝ) : Prop where
  diff : DifferentiableOn ℂ b H
  inj : InjOn b H
  maps : MapsTo b H H
  bank : ∀ x ∈ I, Bank H b x
  fin : ∀ x ∈ I, ¬ Tendsto (fun w => ‖b w‖) (𝓝[H] (x : ℂ)) atTop

theorem Along.two {b : ℂ → ℂ} {I : Set ℝ} (h : Along b I) : Two H id b := ⟨conf_id, h.diff, h.inj, h.maps⟩

/-- An increasing function: near a point at which the argument of the derivative is close to zero, the real part increases. -/
theorem near_mono {b : ℂ → ℂ} (hd : DifferentiableOn ℂ b H) {a : ℂ → ℝ} (ha : Lift H b a) {x : ℝ} (h0 : Tendsto a (𝓝[H] (x : ℂ)) (𝓝 0)) :
    ∃ δ > 0, ∀ y ∈ Ioo (x - δ) (x + δ), ∀ y' ∈ Ioo (x - δ) (x + δ), y ≤ y' → ∀ v w : ℝ, Tendsto b (𝓝[H] (y : ℂ)) (𝓝 (v : ℂ)) →
      Tendsto b (𝓝[H] (y' : ℂ)) (𝓝 (w : ℂ)) → v ≤ w := by
  have h1 : ∀ᶠ z in 𝓝[H] (x : ℂ), |a z| < 1 := by
    have := h0.abs
    rw [abs_zero] at this
    exact this.eventually (gt_mem_nhds one_pos)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 h1
  refine ⟨r / 2, half_pos hr, fun y hy y' hy' hyy v w hv hw => ?_⟩
  -- the real part increases on the horizontal segments
  have hseg : ∀ ε ∈ Ioo 0 (r / 2), (b ((y : ℂ) + ε * Complex.I)).re ≤ (b ((y' : ℂ) + ε * Complex.I)).re := by
    intro ε hε
    have hin : ∀ t ∈ Icc y y', (t : ℂ) + ε * Complex.I ∈ ball (x : ℂ) r ∩ H := fun t ht => by
      refine ⟨?_, by show 0 < ((t : ℂ) + ε * Complex.I).im; simpa using hε.1⟩
      rw [mem_ball_iff_norm]
      have e : (t : ℂ) + ε * Complex.I - x = ((t - x : ℝ) : ℂ) + (ε : ℂ) * Complex.I := by push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε.1]
      have : |t - x| < r / 2 := abs_lt.2 ⟨by linarith [ht.1, hy.1], by linarith [ht.2, hy'.2]⟩
      linarith [hε.2]
    have hder : ∀ t ∈ Icc y y', HasDerivAt (fun s : ℝ => (b ((s : ℂ) + ε * Complex.I)).re) (deriv b ((t : ℂ) + ε * Complex.I)).re t := fun t ht => by
      have h2 := (hd.differentiableAt (isOpen_H.mem_nhds (hin t ht).2)).hasDerivAt
      have h3 : HasDerivAt (fun s : ℂ => s + ε * Complex.I) 1 (t : ℂ) := (hasDerivAt_id _).add_const _
      have h4 := (h2.comp (t : ℂ) h3)
      rw [mul_one] at h4
      exact h4.real_of_complex
    have hmono : MonotoneOn (fun s : ℝ => (b ((s : ℂ) + ε * Complex.I)).re) (Icc y y') := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [(hder t (interior_subset ht)).deriv]
      have h5 := (ha.2 _ (hin t (interior_subset ht)).2).2
      have h6 := hball (hin t (interior_subset ht))
      have h7 : |a ((t : ℂ) + ε * Complex.I)| < 1 := h6
      rw [h5, Complex.re_ofReal_mul]
      refine mul_nonneg (norm_nonneg _) ?_
      unfold cis
      rw [Complex.exp_ofReal_mul_I_re]
      refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩ <;> linarith [abs_lt.1 h7, Real.pi_gt_three]
    exact hmono (left_mem_Icc.2 hyy) (right_mem_Icc.2 hyy) hyy
  have hpath : ∀ t : ℝ, Tendsto (fun ε : ℝ => (t : ℂ) + ε * Complex.I) (𝓝[>] 0) (𝓝[H] (t : ℂ)) := fun t => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun ε : ℝ => (t : ℂ) + ε * Complex.I := by fun_prop
      have h2 := this.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      show 0 < ((t : ℂ) + ε * Complex.I).im
      simpa using hε
  have l1 := (Complex.continuous_re.tendsto _).comp (hv.comp (hpath y))
  have l2 := (Complex.continuous_re.tendsto _).comp (hw.comp (hpath y'))
  refine le_of_tendsto_of_tendsto l1 l2 ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with ε hε using hseg ε hε

/-- **The boundary values along an interval.** -/
theorem exists_ivl {b : ℂ → ℂ} {L R : ℝ} (h : Along b (Ioo L R)) : ∃ (p : ℝ → ℝ) (a : ℂ → ℝ), Lift H b a ∧
    ContinuousOn p (Ioo L R) ∧ StrictMonoOn p (Ioo L R) ∧
      ∀ x ∈ Ioo L R, Tendsto b (𝓝[H] (x : ℂ)) (𝓝[H] (p x : ℂ)) ∧ Tendsto a (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have t := h.two
  set I := Ioo L R with hI
  have hreal : ContinuousOn (fun y : ℝ => t.full y) I :=
    (t.cont_full.comp Complex.continuous_ofReal.continuousOn fun y hy => .inr ⟨y, hy, rfl⟩).mono h.bank
  have hgood : ∀ {y : ℝ}, y ∈ I → 1 + t.full y ≠ 0 := fun {y} hy h0 => by
    refine h.fin y hy ?_
    have h1 := (t.val_spec (h.bank y hy)).2.1
    have h2 : t.val y = -1 := by rw [← t.full_bank (h.bank y hy)]; linear_combination h0
    rw [h2] at h1
    have h3 : Tendsto (fun w => 1 + trn id b w) (𝓝[H] (y : ℂ)) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := h1.const_add 1
        rwa [show (1 : ℂ) + -1 = 0 by ring] at this
      · filter_upwards [self_mem_nhdsWithin] with w hw h4
        have h5 := N30_2Fin.norm_cay_lt (h.maps hw)
        rw [trn_id b (h.maps hw)] at h4
        have h6 : 1 + cay (b w) = 0 := h4
        rw [show cay (b w) = -1 by linear_combination h6, norm_neg, norm_one] at h5
        exact lt_irrefl _ h5
    have h4 : Tendsto (fun w => ‖(1 + trn id b w)⁻¹‖) (𝓝[H] (y : ℂ)) atTop :=
      (tendsto_norm_cobounded_atTop.comp tendsto_inv₀_nhdsNE_zero).comp h3
    have h5 : Tendsto (fun w => 2 * ‖(1 + trn id b w)⁻¹‖ - 1) (𝓝[H] (y : ℂ)) atTop :=
      tendsto_atTop_add_const_right _ _ (h4.const_mul_atTop two_pos)
    refine tendsto_atTop_mono' _ ?_ h5
    filter_upwards [self_mem_nhdsWithin] with w hw
    have h6 : 1 + cay (b w) ≠ 0 := N30_2Fin.cay_ne (le_of_lt (h.maps hw))
    have h7 : b w = 2 * Complex.I * (1 + trn id b w)⁻¹ - Complex.I := by
      rw [trn_id b (h.maps hw)]
      nth_rw 1 [← cayInv_cay (le_of_lt (h.maps hw))]
      unfold cayInv
      field_simp
      ring
    rw [h7]
    refine le_trans (le_of_eq ?_) (norm_sub_norm_le _ _)
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  have hin : ∀ {w : ℂ}, w ∈ H → ‖t.full w‖ < 1 := fun {w} hw => by
    rw [t.full_in hw]; exact mem_ball_zero_iff.1 (t.mtrn hw)
  have hin1 : ∀ {w : ℂ}, w ∈ H → 1 + t.full w ≠ 0 := fun {w} hw h => by
    have h1 := hin hw
    rw [show t.full w = -1 by linear_combination h, norm_neg, norm_one] at h1
    exact lt_irrefl _ h1
  set p : ℝ → ℝ := fun y => (cayInv (t.full y)).re with hp
  have hpv : ∀ {y : ℝ}, y ∈ I → cayInv (t.full y) = p y := fun {y} hy => by
    apply Complex.ext
    · simp [hp]
    · rw [Complex.ofReal_im, t.full_bank (h.bank y hy)]
      exact cayInv_im_eq (t.val_spec (h.bank y hy)).1
  have hpc : ContinuousOn p I := fun y hy => by
    refine Complex.continuous_re.continuousAt.comp_continuousWithinAt ?_
    exact ContinuousAt.comp_continuousWithinAt (f := fun y : ℝ => t.full y) (continuousAt_cayInv (hgood hy)) (hreal y hy)
  set Ψ : ℂ → ℂ := fun w => cayInv (t.full w) with hΨ
  have hΨH : EqOn Ψ b H := fun w hw => by
    show cayInv (t.full w) = _
    rw [t.full_in hw, trn_id b (h.maps hw), cayInv_cay (le_of_lt (h.maps hw))]
  have hsub : H ∪ (fun r : ℝ => (r : ℂ)) '' I ⊆ H ∪ (fun r : ℝ => (r : ℂ)) '' {x | Bank H b x} :=
    union_subset_union_right _ (image_mono fun y hy => h.bank y hy)
  have hΨc : ContinuousOn Ψ (H ∪ (fun r : ℝ => (r : ℂ)) '' I) := by
    intro w hw
    refine ContinuousAt.comp_continuousWithinAt (g := cayInv) (f := t.full) ?_ ((t.cont_full.mono hsub) w hw)
    rcases hw with h' | ⟨y, hy, rfl⟩
    · exact continuousAt_cayInv (hin1 h')
    · exact continuousAt_cayInv (hgood hy)
  have hfi : InjOn t.full (H ∪ (fun r : ℝ => (r : ℂ)) '' I) := by
    rintro w (hw | ⟨y, hy, rfl⟩) v (hv | ⟨y', hy', rfl⟩) h'
    · rw [t.full_in hw, t.full_in hv] at h'
      exact t.itrn hw hv h'
    · have h1 := hin hw
      rw [h', t.full_bank (h.bank y' hy'), (t.val_spec (h.bank y' hy')).1] at h1
      exact absurd h1 (lt_irrefl _)
    · have h1 := hin hv
      rw [← h', t.full_bank (h.bank y hy), (t.val_spec (h.bank y hy)).1] at h1
      exact absurd h1 (lt_irrefl _)
    · have h' : t.full (y : ℂ) = t.full (y' : ℂ) := h'
      rw [t.full_bank (h.bank y hy), t.full_bank (h.bank y' hy')] at h'
      show (y : ℂ) = y'
      rw [t.val_inj (h.bank y hy) (h.bank y' hy') h']
  have hne : ∀ w ∈ H ∪ (fun r : ℝ => (r : ℂ)) '' I, 1 + t.full w ≠ 0 := by
    rintro w (hw | ⟨y, hy, rfl⟩)
    · exact hin1 hw
    · exact hgood hy
  have hΨi : InjOn Ψ (H ∪ (fun r : ℝ => (r : ℂ)) '' I) := fun w hw v hv h => hfi hw hv (by
    rw [← cay_cayInv (hne w hw), ← cay_cayInv (hne v hv)]
    exact congrArg cay h)
  have hΨd : DifferentiableOn ℂ Ψ H := h.diff.congr hΨH
  have hΨm : MapsTo Ψ H H := fun w hw => by rw [hΨH hw]; exact h.maps hw
  have hΨr : ∀ y ∈ I, (Ψ y).im = 0 := fun y hy => by
    show (cayInv (t.full y)).im = 0
    rw [hpv hy, Complex.ofReal_im]
  obtain ⟨a, ha, ha0⟩ := N4_5.exists_lift_calibrated hΨd hΨm isOpen_Ioo isPreconnected_Ioo hΨc hΨi hΨr
  have ha' : Lift H b a := N6_4Fin.lift_congr ha fun w hw => (hΨH hw).symm
  have hlim : ∀ x ∈ I, Tendsto b (𝓝[H] (x : ℂ)) (𝓝[H] (p x : ℂ)) := fun x hx => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 := (hΨc (x : ℂ) (.inr ⟨x, hx, rfl⟩)).mono_left (nhdsWithin_mono _ subset_union_left)
      rw [show Ψ (x : ℂ) = (p x : ℂ) from hpv hx] at h1
      exact h1.congr' (by filter_upwards [self_mem_nhdsWithin] with w hw using hΨH hw)
    · filter_upwards [self_mem_nhdsWithin] with w hw using h.maps hw
  have hpi : InjOn p I := fun x hx y hy hxy => by
    have h1 : Ψ (x : ℂ) = Ψ (y : ℂ) := by rw [show Ψ (x : ℂ) = (p x : ℂ) from hpv hx, show Ψ (y : ℂ) = (p y : ℂ) from hpv hy, hxy]
    exact Complex.ofReal_injective (hΨi (.inr ⟨x, hx, rfl⟩) (.inr ⟨y, hy, rfl⟩) h1)
  refine ⟨p, a, ha', hpc, ?_, fun x hx => ⟨hlim x hx, ha0 x hx⟩⟩
  -- the direction
  rcases I.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · rw [h0]; exact fun x hx => absurd hx (Set.notMem_empty x)
  rcases ContinuousOn.strictMonoOn_of_injOn_Ioo (hx.1.trans hx.2) hpc hpi with h1 | h1
  · exact h1
  exfalso
  obtain ⟨δ, hδ, hm⟩ := near_mono h.diff ha' (ha0 x hx)
  obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min hx.2 (show x < x + δ by linarith))
  have hyI : y ∈ I := ⟨hx.1.trans hy1, hy2.trans_le (min_le_left _ _)⟩
  have h2 := hm x ⟨by linarith, by linarith⟩ y ⟨by linarith, hy2.trans_le (min_le_right _ _)⟩ hy1.le (p x) (p y)
    ((hlim x hx).mono_right nhdsWithin_le_nhds) ((hlim y hyI).mono_right nhdsWithin_le_nhds)
  exact absurd (h1 hx hyI hy1) (not_lt.2 h2)

end IGBlueprint.Lib.N48_2Fin
