import IGBlueprint.Lib.N11_4AwgSid
import IGBlueprint.Lib.N11_4TfaDefs

/-! # Node 11.4, the third gate, room for a gate: the gate of a disc chart

`Dsc.mono`: a disc chart keeps the order of the line. `arch_of`: its reversed gate is an `Arch`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4Tfh

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4FrG
open IGBlueprint.Lib.N11_4Rga (lsph lgate)
open IGBlueprint.Lib.N11_4Avg (Dsc rgate inr)
open IGBlueprint.Lib.N11_4Tfa (Arch full)

variable {L : ℂ → ℂ} {ρ a t : ℝ}

theorem real_ball {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs]; exact abs_lt.2 hx

theorem line_eq (h : Dsc L) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : L x = ((L x).re : ℂ) :=
  Complex.ext rfl (by rw [ofReal_im]; exact h.lin (real_ball hx) (ofReal_im _))

theorem line_cont (h : Dsc L) : ContinuousOn (fun x : ℝ => (L x).re) (Ioo (-1) 1) :=
  continuous_re.comp_continuousOn (h.diff.continuousOn.comp continuous_ofReal.continuousOn fun _ hx => real_ball hx)

/-- **A disc chart keeps the order of the line.** -/
theorem line_mono (h : Dsc L) : StrictMonoOn (fun x : ℝ => (L x).re) (Ioo (-1) 1) := by
  have hi : InjOn (fun x : ℝ => (L x).re) (Ioo (-1) 1) := fun x hx y hy e => by
    have e : (L x).re = (L y).re := e
    have h1 : L x = L y := by rw [line_eq h hx, line_eq h hy, e]
    exact ofReal_injective (h.inj (real_ball hx) (real_ball hy) h1)
  refine (ContinuousOn.strictMonoOn_of_injOn_Ioo (by norm_num) (line_cont h) hi).resolve_right fun hanti => ?_
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd : HasDerivAt L (deriv L 0) 0 := (h.diff.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hne := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball h.diff h.inj h0
  set c := deriv L 0 with hc
  have z0 : (L 0).im = 0 := h.lin h0 zero_im
  have hlt : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have d1 : HasDerivAt (fun x : ℝ => L x) c 0 := by
    have := hd.comp_ofReal (z := 0); simpa using this
  have d2 : HasDerivAt (fun x : ℝ => L (x * I)) (c * I) 0 := by
    have h2 : HasDerivAt (fun x : ℝ => (x : ℂ) * I) I 0 := by simpa using (HasDerivAt.ofReal_comp (hasDerivAt_id (0 : ℝ))).mul_const I
    have h3 : HasDerivAt L c (((0 : ℝ) : ℂ) * I) := by simpa using hd
    exact h3.comp (0 : ℝ) h2
  have s1 := (hasDerivAt_iff_tendsto_slope.1 d1).mono_left (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun x hx => ne_of_gt hx))
  have s2 := (hasDerivAt_iff_tendsto_slope.1 d2).mono_left (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun x hx => ne_of_gt hx))
  have r1 : c.re ≤ 0 := by
    refine le_of_tendsto ((continuous_re.tendsto c).comp s1) ?_
    filter_upwards [hlt] with x hx
    have h3 : (L x).re < (L (0 : ℝ)).re := hanti ⟨by norm_num, by norm_num⟩ ⟨by linarith [hx.1], hx.2⟩ hx.1
    show (slope (fun x : ℝ => L x) 0 x).re ≤ 0
    rw [slope_def_module, sub_zero, real_smul, re_ofReal_mul, sub_re]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hx.1.le) (by linarith)
  have r2 : 0 ≤ (c * I).im := by
    refine ge_of_tendsto ((continuous_im.tendsto (c * I)).comp s2) ?_
    filter_upwards [hlt] with x hx
    have h3 : 0 < (L (x * I)).im := (h.up _ (by
      rw [mem_ball_zero_iff, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hx.1.le]; exact hx.2)).2 (by simpa using hx.1)
    show 0 ≤ (slope (fun x : ℝ => L (x * I)) 0 x).im
    rw [slope_def_module, sub_zero, real_smul, im_ofReal_mul, sub_im]
    refine mul_nonneg (inv_nonneg.2 hx.1.le) ?_
    rw [ofReal_zero, zero_mul, z0, sub_zero]; exact h3.le
  have r3 : c.im = 0 := by
    refine tendsto_nhds_unique ((continuous_im.tendsto c).comp s1) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hlt] with x hx
    show 0 = (slope (fun x : ℝ => L x) 0 x).im
    rw [slope_def_module, sub_zero, real_smul, im_ofReal_mul, sub_im, h.lin (real_ball ⟨by linarith [hx.1], hx.2⟩) (ofReal_im _),
      ofReal_zero, z0, sub_zero, mul_zero]
  have r4 : (c * I).im = c.re := by simp
  rw [r4] at r2
  exact hne (Complex.ext (le_antisymm r1 r2) r3)

/-! ### The rails -/

/-- The radius of the gate at `t`. -/
def rr (ρ a t : ℝ) : ℝ := ρ * Real.exp (-(Real.pi * (a * t)))

def lf (L : ℂ → ℂ) (ρ a t : ℝ) : ℝ := (L ((-rr ρ a t : ℝ) : ℂ)).re
def rt (L : ℂ → ℂ) (ρ a t : ℝ) : ℝ := (L ((rr ρ a t : ℝ) : ℂ)).re

theorem rr_anti (hρ : 0 < ρ) (ha : 0 < a) : StrictAnti (rr ρ a) := fun s t hst => by
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) hρ
  have := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hst ha) Real.pi_pos
  linarith

theorem rr_mem (hρ : 0 < ρ) (ha : 0 < a) (hout : ρ * Real.exp (4 * Real.pi * a) < 1) (ht : t ∈ Icc (-4 : ℝ) 4) :
    0 < rr ρ a t ∧ rr ρ a t < 1 ∧ inr ρ a ≤ rr ρ a t := by
  refine ⟨mul_pos hρ (Real.exp_pos _), ((rr_anti hρ ha).antitone ht.1).trans_lt ?_, ?_⟩
  · unfold rr; rwa [show -(Real.pi * (a * -4)) = 4 * Real.pi * a by ring]
  · refine le_trans (le_of_eq ?_) ((rr_anti hρ ha).antitone ht.2)
    unfold rr inr; rw [show Real.pi * (a * 4) = 4 * Real.pi * a by ring]

theorem pt_lo (t : ℝ) : semiPt 0 ρ 1 a (I - ⟨t, 0⟩) = ((-rr ρ a t : ℝ) : ℂ) := by
  have e : ((1 * Real.pi : ℝ) : ℂ) * (((a * (I - (⟨t, 0⟩ : ℂ)).re : ℝ) : ℂ) + ((I - (⟨t, 0⟩ : ℂ)).im : ℂ) * I) =
      ((-(Real.pi * (a * t)) : ℝ) : ℂ) + (Real.pi : ℂ) * I := by
    rw [N11_4Avg.flip_re, N11_4Avg.flip_im]; push_cast; ring
  unfold semiPt rr
  rw [e, Complex.exp_add, exp_pi_mul_I, ← ofReal_exp]
  push_cast; ring

theorem pt_hi (t : ℝ) : semiPt 0 ρ 1 a (I - ⟨t, 1⟩) = ((rr ρ a t : ℝ) : ℂ) := by
  have e : ((1 * Real.pi : ℝ) : ℂ) * (((a * (I - (⟨t, 1⟩ : ℂ)).re : ℝ) : ℂ) + ((I - (⟨t, 1⟩ : ℂ)).im : ℂ) * I) = ((-(Real.pi * (a * t)) : ℝ) : ℂ) := by
    rw [N11_4Avg.flip_re, N11_4Avg.flip_im]; push_cast; ring
  unfold semiPt rr
  rw [e, ← ofReal_exp]
  push_cast; ring

theorem full_flip {z : ℂ} (hz : z ∈ full) : I - z ∈ full := by
  refine ⟨by rw [N11_4Avg.flip_re, abs_neg]; exact hz.1, ?_⟩
  rw [N11_4Avg.flip_im]; exact ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩

theorem full_mem (hρ : 0 < ρ) (ha : 0 < a) (hout : ρ * Real.exp (4 * Real.pi * a) < 1) {z : ℂ} (hz : z ∈ full) :
    ‖semiPt 0 ρ 1 a z‖ < 1 ∧ 0 ≤ (semiPt 0 ρ 1 a z).im := by
  have hpi := Real.pi_pos
  constructor
  · rw [norm_gpt hρ]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hρ.le) hout
    have h1 := (abs_le.1 hz.1).2
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 ha.le) hpi.le
    linarith
  · rw [im_gpt]
    exact mul_nonneg (mul_pos hρ (Real.exp_pos _)).le (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpi.le hz.2.1)
      (by nlinarith [hz.2.2]))

/-- Every point of the gate lies in the disc. -/
theorem gate_mem (hρ : 0 < ρ) (ha : 0 < a) (hout : ρ * Real.exp (4 * Real.pi * a) < 1) {z : ℂ} (hz : z ∈ full) :
    ∃ w : ℂ, rgate L ρ a z = lsph L w ∧ 0 ≤ w.im ∧ ‖w‖ < 1 :=
  ⟨_, rfl, (full_mem hρ ha hout (full_flip hz)).2, (full_mem hρ ha hout (full_flip hz)).1⟩

theorem semi_inj (hρ : 0 < ρ) (ha : 0 < a) : InjOn (semiPt 0 ρ 1 a) full := fun z hz w hw e => by
  have key : ∀ z : ℂ, semiPt 0 ρ 1 a z = semiPt 0 ρ 1 (2 * a) ⟨z.re / 2, z.im⟩ := fun z => by
    unfold semiPt
    rw [show 2 * a * (⟨z.re / 2, z.im⟩ : ℂ).re = a * z.re by show 2 * a * (z.re / 2) = _; ring]
  have hm : ∀ z ∈ full, (⟨z.re / 2, z.im⟩ : ℂ) ∈ withRails := fun z hz => by
    refine ⟨?_, hz.2⟩
    show |z.re / 2| < 4
    rw [abs_div, abs_two]
    linarith [hz.1]
  rw [key z, key w] at e
  have h1 := injOn_semiGate (p := 0) (Or.inl rfl) hρ (show 0 < 2 * a by linarith) (hm z hz) (hm w hw) (congrArg pt e)
  have h2 : z.re / 2 = w.re / 2 := (Complex.ext_iff.1 h1).1
  have h3 : z.im = w.im := (Complex.ext_iff.1 h1).2
  exact Complex.ext (by linarith) h3

/-- **The reversed gate of a disc chart is an arch.** -/
theorem arch_of (h : Dsc L) (hρ : 0 < ρ) (ha : 0 < a) (hout : ρ * Real.exp (4 * Real.pi * a) < 1) :
    Arch (rgate L ρ a) (lf L ρ a) (rt L ρ a) := by
  have hcs : Continuous (semiPt 0 ρ 1 a) := by unfold semiPt; fun_prop
  have hI : Continuous fun z : ℂ => I - z := by fun_prop
  have hin := fun t ht => rr_mem (t := t) hρ ha hout ht
  have m1 : ∀ t ∈ Icc (-4 : ℝ) 4, -rr ρ a t ∈ Ioo (-1 : ℝ) 1 := fun t ht => ⟨by linarith [(hin t ht).2.1], by linarith [(hin t ht).1]⟩
  have m2 : ∀ t ∈ Icc (-4 : ℝ) 4, rr ρ a t ∈ Ioo (-1 : ℝ) 1 := fun t ht => ⟨by linarith [(hin t ht).1], (hin t ht).2.1⟩
  refine ⟨?_, fun z hz w hw e => ?_, fun z hz hz1 => ?_, fun t ht => ?_, fun t ht => ?_, fun s hs t ht hst => ?_, fun s hs t ht hst => ?_, ?_⟩
  · exact h.scont.comp (hcs.comp hI).continuousOn fun z hz => mem_ball_zero_iff.2 (full_mem hρ ha hout (full_flip hz)).1
  · have h1 := h.sinj (full_mem hρ ha hout (full_flip hz)).1 (full_mem hρ ha hout (full_flip hw)).1 e
    have h2 := semi_inj hρ ha (full_flip hz) (full_flip hw) h1
    exact sub_right_injective h2
  · refine (h.shalf (full_mem hρ ha hout (full_flip hz)).1).2 ?_
    rw [im_gpt, N11_4Avg.flip_im]
    exact mul_pos (mul_pos hρ (Real.exp_pos _)) (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith [hz1.2]))
      (by nlinarith [Real.pi_pos, hz1.1]))
  · show pt (L (semiPt 0 ρ 1 a (I - ⟨t, 0⟩))) = _
    rw [pt_lo, line_eq h (m1 t ht)]; rfl
  · show pt (L (semiPt 0 ρ 1 a (I - ⟨t, 1⟩))) = _
    rw [pt_hi, line_eq h (m2 t ht)]; rfl
  · exact line_mono h (m1 s hs) (m1 t ht) (neg_lt_neg (rr_anti hρ ha hst))
  · exact line_mono h (m2 t ht) (m2 s hs) (rr_anti hρ ha hst)
  · have h4 : (4 : ℝ) ∈ Icc (-4 : ℝ) 4 := ⟨by norm_num, le_rfl⟩
    exact line_mono h (m1 4 h4) (m2 4 h4) (by linarith [(hin 4 h4).1])

end IGBlueprint.Lib.N11_4Tfh
