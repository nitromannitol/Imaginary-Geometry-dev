import IGBlueprint.Lib.N72_7FinCcgHdc
import IGBlueprint.Lib.N72_7FinAbtWay

/-!
# Node 72.7, `CcpPic`: the chart from the boundary values

`Loc F A c ρ₁ ε`: a map of the half-plane which is real just below the point `A`, one to one and not real just above it, and close to `c = F A` near `A`. Then the chart
`z ↦ -1/F (A + ρ hdc z)` has the clauses of `Corner` on injectivity, range and argument (`cch`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_7Fin.Ccg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin.Lap (dn dn_inj dn_cont dn_half cone_dn cl_im half_im)
open IGBlueprint.Lib.N72_7Fin.Abt (dn_pt)
open QuantumZipper (Hbar)

variable {F : ℂ → ℂ} {A c ρ₁ ε ρ : ℝ}

/-- The boundary values near the corner. -/
structure Loc (F : ℂ → ℂ) (A c ρ₁ ε : ℝ) : Prop where
  cont : ContinuousOn F Hbar
  hol : DifferentiableOn ℂ F H
  inj : InjOn F H
  up : MapsTo F H H
  at_A : F (A : ℂ) = (c : ℂ)
  low : ∀ s ∈ Ioo (A - ρ₁) A, (F (s : ℂ)).im = 0
  high : ∀ s ∈ Ioo A (A + ρ₁), 0 < (F (s : ℂ)).im
  hinj : InjOn (fun s : ℝ => F (s : ℂ)) (Ioo A (A + ρ₁))
  small : ε ≤ c ∧ ε ≤ 1
  near : ∀ z : ℂ, 0 ≤ z.im → ‖z - A‖ < ρ₁ → ‖F z - c‖ < ε

theorem rb (s : ℝ) : (s : ℂ) ∈ Hbar := (Complex.ofReal_im s).ge

/-- The chart. -/
def cch (F : ℂ → ℂ) (A ρ : ℝ) : SphereMap := fun z => dn (F ((A : ℂ) + ρ * hdc z))

/-- The point of the half-plane. -/
def gg (A ρ : ℝ) (z : Sph) : ℂ := (A : ℂ) + ρ * hdc z

theorem gg_im (z : Sph) : (gg A ρ z).im = ρ * (hdc z).im := by
  unfold gg; rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]

theorem gg_real {z : Sph} {m : ℝ} (h : hdc z = m) : gg A ρ z = ((A + ρ * m : ℝ) : ℂ) := by unfold gg; rw [h]; push_cast; rfl

variable (h : Loc F A c ρ₁ ε) (hρ : 0 < ρ) (hρ1 : ρ < ρ₁)

section Basic
include hρ

theorem gg_up {z : Sph} (hz : z ∈ closure half) : 0 ≤ (gg A ρ z).im := by rw [gg_im]; exact mul_nonneg hρ.le (hdc_mem hz).1

theorem gg_H {z : ℂ} (hz : 0 < z.im) : 0 < (gg A ρ (pt z)).im := by rw [gg_im]; exact mul_pos hρ (hdc_up hz)

theorem gg_inj : InjOn (gg A ρ) (closure half) := fun a ha b hb e =>
  hdc_inj ha hb (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ.ne') (add_left_cancel e))

theorem gg_near {z : Sph} (hz : z ∈ closure half) : ‖gg A ρ z - A‖ ≤ ρ := by
  unfold gg
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  exact mul_le_of_le_one_right hρ.le (hdc_mem hz).2

theorem gg_cont : ContinuousOn (gg A ρ) (closure half) := continuousOn_const.add (continuousOn_const.mul hdc_cont)

end Basic

section Values
include h

/-- An inner value is no boundary value. -/
theorem in_out {z : ℂ} (hz : 0 < z.im) (s : ℝ) : F z ≠ F (s : ℂ) := fun e => by
  have hzH : z ∈ H := hz
  have hO : IsOpen H := N59_2Fin.isOpen_uh
  set B : Set ℂ := Metric.ball z (z.im / 2) with hB
  have hBH : B ⊆ H := fun w hw => by
    have h1 := (Complex.abs_im_le_norm (w - z)).trans_lt (mem_ball_iff_norm.1 hw)
    rw [Complex.sub_im] at h1
    show 0 < w.im
    linarith [(abs_lt.1 h1).1]
  have h1 : IsOpen (F '' B) := QuantumZipper.CA.isOpen_image_of_injOn' Metric.isOpen_ball (h.hol.mono hBH) (h.inj.mono hBH)
  have h2 : F '' B ∈ 𝓝 (F (s : ℂ)) := h1.mem_nhds ⟨z, Metric.mem_ball_self (half_pos hz), e⟩
  have h3 : ContinuousWithinAt F Hbar (s : ℂ) := h.cont _ (rb s)
  have h4 : ∀ᶠ w in 𝓝[H] (s : ℂ), F w ∈ F '' B := (h3.mono fun w hw => le_of_lt (show 0 < w.im from hw)).eventually_mem h2
  have h5 : ∀ᶠ w in 𝓝[H] (s : ℂ), w.im < z.im / 2 := mem_nhdsWithin_of_mem_nhds
    (Complex.continuous_im.continuousAt.eventually (Iio_mem_nhds (by rw [Complex.ofReal_im]; exact half_pos hz)))
  have := N59_1Fin.neBot_real s
  obtain ⟨w, ⟨⟨u, hu, e1⟩, h6⟩, h7⟩ := ((h4.and h5).and self_mem_nhdsWithin).exists
  rw [← h.inj (hBH hu) h7 e1] at h6
  have h8 := (Complex.abs_im_le_norm (u - z)).trans_lt (mem_ball_iff_norm.1 hu)
  rw [Complex.sub_im] at h8
  linarith [(abs_lt.1 h8).1]

/-- The real values below the corner: they increase and stay below `c`. -/
theorem low_mono : ∃ g : ℝ → ℝ, StrictMonoOn g (Ioc (A - ρ₁) A) ∧ ∀ s ∈ Ioc (A - ρ₁) A, F (s : ℂ) = ((g s : ℝ) : ℂ) := by
  have E : N37_4Fin.Edge F (Ioo (A - ρ₁) A) := ⟨isOpen_Ioo, ordConnected_Ioo, h.hol, h.inj, h.up, fun s hs => by
    have h1 : ContinuousWithinAt F H (s : ℂ) := (h.cont _ (rb _)).mono fun w hw => le_of_lt (show 0 < w.im from hw)
    have h2 := (Complex.continuous_im.tendsto _).comp h1.tendsto
    rwa [h.low s hs] at h2⟩
  obtain ⟨g₀, h1, -, h2⟩ := E.exists_val
  have hv : ∀ s ∈ Ioo (A - ρ₁) A, F (s : ℂ) = ((g₀ s : ℝ) : ℂ) := fun s hs => by
    have := N59_1Fin.neBot_real s
    have h3 : ContinuousWithinAt F H (s : ℂ) := (h.cont _ (rb _)).mono fun w hw => le_of_lt (show 0 < w.im from hw)
    exact tendsto_nhds_unique h3.tendsto ((h2 s hs).1.mono_right nhdsWithin_le_nhds)
  set g : ℝ → ℝ := fun s => (F (s : ℂ)).re with hg
  have hv' : ∀ s ∈ Ioo (A - ρ₁) A, g s = g₀ s := fun s hs => by show (F (s : ℂ)).re = _; rw [hv s hs, Complex.ofReal_re]
  have hgc : ContinuousOn g univ := Complex.continuous_re.comp_continuousOn (h.cont.comp Complex.continuous_ofReal.continuousOn fun s _ => rb s)
  refine ⟨g, fun s hs t ht hst => ?_, fun s hs => ?_⟩
  · have hs' : s ∈ Ioo (A - ρ₁) A := ⟨hs.1, hst.trans_le ht.2⟩
    rcases ht.2.lt_or_eq with h3 | h3
    · rw [hv' s hs', hv' t ⟨ht.1, h3⟩]; exact h1 hs' ⟨ht.1, h3⟩ hst
    · subst h3
      obtain ⟨q, q1, q2⟩ := exists_between hst
      have hq : q ∈ Ioo (t - ρ₁) t := ⟨hs.1.trans q1, q2⟩
      refine lt_of_lt_of_le (show g s < g q by rw [hv' s hs', hv' q hq]; exact h1 hs' hq q1) ?_
      have h4 : Tendsto g (𝓝[<] t) (𝓝 (g t)) := ((hgc t (mem_univ _)).mono (subset_univ _)).tendsto
      refine ge_of_tendsto h4 ?_
      filter_upwards [Ioo_mem_nhdsLT q2] with u hu
      have hu' : u ∈ Ioo (t - ρ₁) t := ⟨hq.1.trans hu.1, hu.2⟩
      rw [hv' q hq, hv' u hu']; exact (h1 hq hu' hu.1).le
  · rcases hs.2.lt_or_eq with h3 | h3
    · exact Complex.ext rfl (by rw [h.low s ⟨hs.1, h3⟩, Complex.ofReal_im])
    · subst h3; exact Complex.ext rfl (by rw [h.at_A, Complex.ofReal_im, Complex.ofReal_im])

theorem eps_pos (hr : 0 < ρ₁) : 0 < ε := (norm_nonneg _).trans_lt (h.near (A : ℂ) (rb A) (by simpa using hr))

/-- The values on the real interval are different. -/
theorem real_inj (hr : 0 < ρ₁) : InjOn (fun s : ℝ => F (s : ℂ)) (Ioo (A - ρ₁) (A + ρ₁)) := by
  obtain ⟨g, g1, g2⟩ := low_mono h
  have key : ∀ s ∈ Ioo (A - ρ₁) (A + ρ₁), ∀ t ∈ Ioo (A - ρ₁) (A + ρ₁), s ≤ A → F (s : ℂ) = F (t : ℂ) → s = t := fun s hs t ht hsA e => by
    rcases le_or_gt t A with h1 | h1
    · have a1 : s ∈ Ioc (A - ρ₁) A := ⟨hs.1, hsA⟩
      have a2 : t ∈ Ioc (A - ρ₁) A := ⟨ht.1, h1⟩
      rw [g2 s a1, g2 t a2] at e
      exact g1.injOn a1 a2 (by exact_mod_cast e)
    · have h2 := h.high t ⟨h1, ht.2⟩
      rw [← e, g2 s ⟨hs.1, hsA⟩, Complex.ofReal_im] at h2
      exact absurd h2 (lt_irrefl _)
  intro s hs t ht e
  rcases le_or_gt s A with h1 | h1
  · exact key s hs t ht h1 e
  rcases le_or_gt t A with h2 | h2
  · exact (key t ht s hs h2 e.symm).symm
  · exact h.hinj ⟨h1, hs.2⟩ ⟨h2, ht.2⟩ e

end Values

section Chart
include h hρ hρ1

theorem cch_near {z : Sph} (hz : z ∈ closure half) : ‖F (gg A ρ z) - c‖ < ε := h.near _ (gg_up hρ hz) ((gg_near hρ hz).trans_lt hρ1)

theorem cch_ne {z : Sph} (hz : z ∈ closure half) : F (gg A ρ z) ≠ 0 := fun e => by
  have h1 := cch_near h hρ hρ1 hz
  have h2 := eps_pos h (hρ.trans hρ1)
  rw [e, zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg (h2.le.trans h.small.1)] at h1
  linarith [h.small.1]

theorem cch_pt {z : Sph} (hz : z ∈ closure half) : cch F A ρ z = pt (-(F (gg A ρ z))⁻¹) := dn_pt (cch_ne h hρ hρ1 hz)

theorem cch_fin : ∀ z ∈ closure half, cch F A ρ z ≠ pole := fun z hz => by rw [cch_pt h hρ hρ1 hz]; exact OnePoint.coe_ne_infty _

/-- A boundary point is a point of the open half-plane or a real point. -/
theorem gg_cases {z : Sph} (hz : z ∈ closure half) : 0 < (gg A ρ z).im ∨ ∃ s ∈ Ioo (A - ρ₁) (A + ρ₁), gg A ρ z = ((s : ℝ) : ℂ) := by
  rcases (gg_up (A := A) hρ hz).lt_or_eq with h1 | h1
  · exact Or.inl h1
  refine Or.inr ⟨(gg A ρ z).re, ?_, Complex.ext rfl (h1.symm.trans (Complex.ofReal_im _).symm)⟩
  have h2 := (Complex.abs_re_le_norm _).trans_lt ((gg_near (A := A) hρ hz).trans_lt hρ1)
  rw [Complex.sub_re, Complex.ofReal_re] at h2
  constructor <;> linarith [(abs_lt.1 h2).1, (abs_lt.1 h2).2]

theorem cch_inj : InjOn (cch F A ρ) (closure half) := fun z hz w hw e => by
  have e1 : F (gg A ρ z) = F (gg A ρ w) := dn_inj e
  refine gg_inj (A := A) hρ hz hw ?_
  rcases gg_cases h hρ hρ1 hz with h1 | ⟨s, hs, h1⟩ <;> rcases gg_cases h hρ hρ1 hw with h2 | ⟨t, ht, h2⟩
  · exact h.inj h1 h2 e1
  · exact absurd (e1.trans (congrArg F h2)) (in_out h h1 t)
  · exact absurd (e1.symm.trans (congrArg F h1)) (in_out h h2 s)
  · rw [h1, h2, real_inj h (hρ.trans hρ1) hs ht (((congrArg F h1).symm.trans e1).trans (congrArg F h2))]

theorem cch_sub : cch F A ρ '' half ⊆ half := by
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  exact dn_half (h.up (show gg A ρ (pt z) ∈ H from gg_H hρ hz))

theorem cch_cone : InjOn coneProjection (cch F A ρ '' half) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
  have hz' := subset_closure hz
  have hw' := subset_closure hw
  have e1 : coneProjection (dn (F (gg A ρ z))) = coneProjection (dn (F (gg A ρ w))) := e
  rw [cone_dn, cone_dn] at e1
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective e1)
  have e2 : F (gg A ρ z) - F (gg A ρ w) = ((n * (2 * π) : ℝ) : ℂ) := by
    refine mul_left_cancel₀ Complex.I_ne_zero ?_
    push_cast; linear_combination hn
  have h1 : ‖F (gg A ρ z) - F (gg A ρ w)‖ < 2 := by
    have a1 := cch_near h hρ hρ1 hz'
    have a2 := cch_near h hρ hρ1 hw'
    have := norm_sub_le (F (gg A ρ z) - c) (F (gg A ρ w) - c)
    rw [sub_sub_sub_cancel_right] at this
    linarith [h.small.2]
  rw [e2, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos] at h1
  have h3 : |(n : ℝ)| < 1 := by by_contra! h4; nlinarith [Real.pi_gt_three]
  have h5 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  rw [h5, Int.cast_zero, zero_mul, Complex.ofReal_zero] at e2
  exact congrArg dn (sub_eq_zero.1 e2)

theorem cch_cont : ContinuousOn (cch F A ρ) (closure half) :=
  dn_cont.comp_continuousOn (h.cont.comp (gg_cont hρ) fun z hz => gg_up hρ hz)

theorem cch_coord {z : ℂ} (hz : 0 ≤ z.im) : localCoord (cch F A ρ) z = -(F (gg A ρ (pt z)))⁻¹ :=
  congrArg value (cch_pt h hρ hρ1 (N4_5.pt_mem_closure_half hz))

theorem cch_diff {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ (localCoord (cch F A ρ)) z := by
  have h1 : DifferentiableAt ℂ (fun z : ℂ => gg A ρ (pt z)) z := ((hdc_diff hz).const_mul (ρ : ℂ)).const_add (A : ℂ)
  have h2 : DifferentiableAt ℂ F (gg A ρ (pt z)) := h.hol.differentiableAt (N59_2Fin.isOpen_uh.mem_nhds (show gg A ρ (pt z) ∈ H from gg_H hρ hz))
  have h4 : DifferentiableAt ℂ (fun z : ℂ => F (gg A ρ (pt z))) z := DifferentiableAt.comp (g := F) z h2 h1
  have h3 := (h4.inv (cch_ne h hρ hρ1 (N4_5.pt_mem_closure_half hz.le))).neg
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [N59_2Fin.isOpen_uh.mem_nhds (show z ∈ H from hz)] with u hu
  exact cch_coord h hρ hρ1 (le_of_lt hu)

theorem cch_ext : Extended (cch F A ρ) half (cch F A ρ '' half) := by
  have hc := cch_cont h hρ hρ1
  have hi := (cch_inj h hρ hρ1).mono subset_closure
  have ho : IsOpen (cch F A ρ '' half) := N47_2Fin.open_image N1_1.isOpen_half N17_2Comp.pole_not_mem_half hi
    fun z hz => ⟨cch_fin h hρ hρ1 _ (subset_closure hz), cch_diff h hρ hρ1 (N59_2Fin.mem_half.1 hz)⟩
  exact ⟨⟨N1_2.isRegion_half, ⟨ho, N1_2.isRegion_half.2.image _ (hc.mono subset_closure)⟩, hi.bijOn_image, hc.mono subset_closure,
    fun z hz _ => cch_diff h hρ hρ1 (N59_2Fin.mem_half.1 hz)⟩, hc⟩

/-- **The argument.** -/
theorem cch_arg : ∃ a, FlatArg (cch F A ρ) a := by
  have hv : ∀ y : ℝ, y < 0 → (localCoord (cch F A ρ) y).im = 0 := fun y hy => by
    obtain ⟨m, hm, e⟩ := hdc_low hy
    rw [cch_coord h hρ hρ1 (by simp), show pt (y : ℂ) = realPt y from rfl, gg_real e]
    have h1 := h.low (A + ρ * m) ⟨by nlinarith [hm.1, hm.2], by nlinarith [hm.2]⟩
    rw [Complex.neg_im, Complex.inv_im, h1]; simp
  have hc : ContinuousOn (localCoord (cch F A ρ)) Hbar := fun z hz => by
    have h1 : ContinuousWithinAt (fun z : ℂ => gg A ρ (pt z)) Hbar z :=
      ((gg_cont hρ).comp OnePoint.continuous_coe.continuousOn fun w hw => N4_5.pt_mem_closure_half hw) z hz
    have h2 : ContinuousWithinAt (fun z : ℂ => F (gg A ρ (pt z))) Hbar z :=
      ContinuousWithinAt.comp (g := F) (t := Hbar) (h.cont _ (gg_up hρ (N4_5.pt_mem_closure_half hz))) h1 fun w hw => gg_up hρ (N4_5.pt_mem_closure_half hw)
    exact (h2.inv₀ (cch_ne h hρ hρ1 (N4_5.pt_mem_closure_half hz))).neg.congr (fun w hw => cch_coord h hρ hρ1 hw) (cch_coord h hρ hρ1 hz)
  have E : N37_4Fin.Edge (localCoord (cch F A ρ)) (Iio 0) := by
    refine ⟨isOpen_Iio, ordConnected_Iio, fun z hz => (cch_diff h hρ hρ1 hz).differentiableWithinAt, fun z hz w hw e => ?_, fun z hz => ?_, fun y hy => ?_⟩
    · have hz' : 0 ≤ z.im := le_of_lt hz
      have hw' : 0 ≤ w.im := le_of_lt hw
      have e1 : cch F A ρ (pt z) = cch F A ρ (pt w) := by
        rw [cch_pt h hρ hρ1 (N4_5.pt_mem_closure_half hz'), cch_pt h hρ hρ1 (N4_5.pt_mem_closure_half hw'), ← cch_coord h hρ hρ1 hz', ← cch_coord h hρ hρ1 hw', e]
      exact OnePoint.coe_injective (cch_inj h hρ hρ1 (N4_5.pt_mem_closure_half hz') (N4_5.pt_mem_closure_half hw') e1)
    · obtain ⟨w, hw, e⟩ := cch_sub h hρ hρ1 ⟨pt z, ⟨z, hz, rfl⟩, rfl⟩
      show value (cch F A ρ (pt z)) ∈ H
      rw [← e]; exact hw
    · have h1 : ContinuousWithinAt (localCoord (cch F A ρ)) H (y : ℂ) := (hc _ (rb _)).mono fun w hw => le_of_lt (show 0 < w.im from hw)
      have h2 := (Complex.continuous_im.tendsto _).comp h1.tendsto
      rwa [hv y hy] at h2
  obtain ⟨ω, w1, w2, w3⟩ := E.exists_turn ⟨-1, mem_Iio.2 neg_one_lt_zero⟩
  have hoff : ∀ z ∈ H, (if z.im = 0 then 0 else ω z) = ω z := fun z hz => ite_eq_right (ne_of_gt (show 0 < z.im from hz))
  refine ⟨fun z => if z.im = 0 then 0 else ω z, ⟨w1.congr hoff, fun z hz => by dsimp only; rw [hoff z hz]; exact w2 z hz⟩, fun y hy => ⟨ite_eq_left (Complex.ofReal_im y), ?_⟩⟩
  exact (w3 y hy).congr' (by filter_upwards [self_mem_nhdsWithin] with z hz using (hoff z hz).symm)

/-- **The points of the negative line** go to angles below `c`. -/
theorem cch_low {y : ℝ} (hy : y < 0) : ∃ θ ∈ Ioo (c - ε) c, cch F A ρ (realPt y) = dn ((θ : ℝ) : ℂ) := by
  obtain ⟨m, hm, e⟩ := hdc_low hy
  obtain ⟨g, g1, g2⟩ := low_mono h
  have hr := hρ.trans hρ1
  have hs : A + ρ * m ∈ Ioc (A - ρ₁) A := ⟨by nlinarith [hm.1, hm.2], by nlinarith [hm.2]⟩
  have hA : A ∈ Ioc (A - ρ₁) A := ⟨by linarith, le_rfl⟩
  have e1 := g2 A hA
  rw [h.at_A] at e1
  have h1 := g1 hs hA (by nlinarith [hm.2])
  have h2 := cch_near h hρ hρ1 (N72_3Fin.real_cl y)
  rw [gg_real e, g2 _ hs, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h2
  have h3 : c = g A := by exact_mod_cast e1
  refine ⟨g (A + ρ * m), ⟨by linarith [(abs_lt.1 h2).1], by rw [h3]; exact h1⟩, ?_⟩
  show dn (F (gg A ρ (realPt y))) = _
  rw [gg_real e, g2 _ hs]

/-- **The points of the positive line** are not on the circle. -/
theorem cch_high {y : ℝ} (hy : 0 < y) : cch F A ρ (realPt y) ∉ range realPt := by
  have hcl := N72_3Fin.real_cl y
  have h1 : 0 < (F (gg A ρ (realPt y))).im := by
    rcases hdc_high hy with h1 | ⟨m, hm, e⟩
    · exact h.up (show 0 < (gg A ρ (realPt y)).im by rw [gg_im]; exact mul_pos hρ h1)
    · rw [gg_real e]
      exact h.high _ ⟨by nlinarith [mul_pos hρ hm.1], by nlinarith [hm.2]⟩
  rintro ⟨t, e⟩
  have h2 : cch F A ρ (realPt y) ∈ half := dn_half h1
  rw [← e] at h2
  have := half_im.1 (show (pt (t : ℂ) : Sph) ∈ half from h2)
  rw [Complex.ofReal_im] at this; exact lt_irrefl _ this

end Chart

end IGBlueprint.Lib.N72_7Fin.Ccg
