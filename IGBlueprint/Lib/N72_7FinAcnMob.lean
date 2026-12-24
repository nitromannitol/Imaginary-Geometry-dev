import IGBlueprint.Lib.N72_7FinAcnPts
import IGBlueprint.Lib.N33_1FinBd

/-!
# Node 72.7, `CutFam`: the two coordinates

`circ_eq`: the coordinate of the chord to `y` is the coordinate of the chord to the far point after the change of the target. `sw_meas`: the change of the field is measurable
in the numbers and the field together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (opb)
open IGBlueprint.Lib.N72_2Fin.Fo (chS ze)

variable {p : ConeProfile} {y ρ e w : ℝ} {b : CircleWord}

/-! ### The numbers -/

theorem Far.sins (h0 : 0 < ρ) (h : Far p y ρ e b) :
    0 < Real.sin ((y - b.w) / 2) ∧ 0 < Real.sin ((b.w + e - y) / 2) ∧ 0 < Real.sin (e / 2) := by
  have h1 := h.wd.gap
  have h2 := h.lo
  have h3 := h.hi
  exact ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith), Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩

theorem Far.px_pos (h0 : 0 < ρ) (h : Far p y ρ e b) : 0 < px y e b.w := div_pos (h.sins h0).1 (h.sins h0).2.1

theorem Far.pc_pos (h0 : 0 < ρ) (h : Far p y ρ e b) : 0 < pc y e b.w := div_pos (pow_pos (h.sins h0).1 2) (h.sins h0).2.2

theorem cis_cs (t : ℝ) : cis t = Real.cos t + Real.sin t * Complex.I := by
  unfold cis; rw [Complex.exp_mul_I]; push_cast; rfl

theorem cis_neg' (t : ℝ) : cis (-t) = Real.cos t - Real.sin t * Complex.I := by
  rw [cis_cs, Real.cos_neg, Real.sin_neg]; push_cast; ring

theorem cis_mul (s t : ℝ) : cis s * cis t = cis (s + t) := by
  unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem star_cis (t : ℝ) : star (cis t) = cis (-t) := by
  rw [cis_neg', cis_cs, Complex.star_def]; simp [Complex.conj_ofReal, -Complex.ofReal_cos, -Complex.ofReal_sin, sub_eq_add_neg]

theorem cis_ne (t : ℝ) : cis t ≠ 0 := Complex.exp_ne_zero _

/-- The image of infinity. -/
theorem pole_opb (b : CircleWord) (e : ℝ) : (opb b e).poleImage = cis (b.w + e) := by
  show cis b.w * star (-cis (-(e / 2))) / (-cis (-(e / 2))) = _
  rw [star_neg, star_cis, neg_neg, mul_neg, neg_div_neg_eq, div_eq_iff (cis_ne _), cis_mul, cis_mul]
  congr 1; ring

/-- `px - z`. -/
theorem px_sub (h2 : Real.sin ((w + e - y) / 2) ≠ 0) :
    ((px y e w : ℝ) : ℂ) - ze e = cis (-((w + e - y) / 2)) * (Real.sin (e / 2) / Real.sin ((w + e - y) / 2) : ℝ) := by
  have he : e / 2 = (y - w) / 2 + (w + e - y) / 2 := by ring
  unfold px ze
  rw [cis_neg', cis_neg', he, Real.sin_add, Real.cos_add]
  generalize hA : (y - w) / 2 = A
  generalize hB : (w + e - y) / 2 = B at h2 ⊢
  have h3 : (Real.sin B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2
  have p1 : (Real.sin B : ℂ) ^ 2 + (Real.cos B : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq B
  push_cast at h3 p1 ⊢
  field_simp
  linear_combination (-Complex.sin A) * p1

theorem px_star (h2 : Real.sin ((w + e - y) / 2) ≠ 0) :
    ((px y e w : ℝ) : ℂ) - star (ze e) = cis ((w + e - y) / 2) * (Real.sin (e / 2) / Real.sin ((w + e - y) / 2) : ℝ) := by
  have h := congrArg star (px_sub (y := y) (w := w) h2)
  rw [star_sub, star_mul', star_cis, neg_neg, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal] at h
  exact h

/-- The scale and the parameter. -/
theorem key_z (h1 : Real.sin ((y - w) / 2) ≠ 0) (h2 : Real.sin ((w + e - y) / 2) ≠ 0) (h3 : Real.sin (e / 2) ≠ 0) :
    ze e * px y e w = (px y e w - ze e) * pc y e w * (tp y w + Complex.I) := by
  rw [px_sub h2]
  have e1 : ((tp y w : ℝ) : ℂ) + Complex.I = -cis (-((y - w) / 2)) / Real.sin ((y - w) / 2) := by
    unfold tp
    rw [show (w - y) / 2 = -((y - w) / 2) by ring, Real.cos_neg, Real.sin_neg, cis_neg', Complex.ofReal_div, Complex.ofReal_neg]
    have h1' : (Real.sin ((y - w) / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1
    generalize (Real.sin ((y - w) / 2) : ℂ) = S at *
    field_simp; ring
  rw [e1]
  unfold ze px pc
  have h1' : (Real.sin ((y - w) / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1
  have h2' : (Real.sin ((w + e - y) / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2
  have h3' : (Real.sin (e / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h3
  have e2 : cis (-(e / 2)) = cis (-((w + e - y) / 2)) * cis (-((y - w) / 2)) := by rw [cis_mul]; congr 1; ring
  rw [e2]
  simp only [Complex.ofReal_div, Complex.ofReal_pow]
  generalize (Real.sin ((y - w) / 2) : ℂ) = S1 at *
  generalize (Real.sin ((w + e - y) / 2) : ℂ) = S2 at *
  generalize (Real.sin (e / 2) : ℂ) = S3 at *
  field_simp

theorem key_s (h1 : Real.sin ((y - w) / 2) ≠ 0) (h2 : Real.sin ((w + e - y) / 2) ≠ 0) (h3 : Real.sin (e / 2) ≠ 0) :
    star (ze e) * px y e w = (px y e w - star (ze e)) * pc y e w * (tp y w - Complex.I) := by
  have h := congrArg star (key_z h1 h2 h3)
  simp only [star_mul', star_add, star_sub, Complex.star_def, Complex.conj_ofReal, Complex.conj_I] at h ⊢
  rw [h]; ring

theorem circ_pt (y τ : ℝ) (u : ℂ) : circ y τ (pt u) = pt (cis y * ((1 + τ * u + Complex.I * u) / (1 + τ * u - Complex.I * u))) :=
  ite_eq_right (OnePoint.coe_ne_infty u)

/-- **The coordinates.** -/
theorem circ_eq (h1 : 0 < Real.sin ((y - b.w) / 2)) (h2 : 0 < Real.sin ((b.w + e - y) / 2)) (h3 : 0 < Real.sin (e / 2)) {q : Sph} (hq : q ∈ closure half) :
    circ y (tp y b.w) (exchange q) = chS (opb b e) (targetMap (px y e b.w) (dilation (pc y e b.w) q)) := by
  have hP := pole_opb b e
  have hx : (0:ℝ) < px y e b.w := div_pos h1 h2
  have hc : (0:ℝ) < pc y e b.w := div_pos (pow_pos h1 2) h3
  have kz := key_z h1.ne' h2.ne' h3.ne'
  have ks := key_s h1.ne' h2.ne' h3.ne'
  have ps := px_sub (y := y) (e := e) (w := b.w) h2.ne'
  have pt' := px_star (y := y) (e := e) (w := b.w) h2.ne'
  have hr : (((Real.sin (e / 2) / Real.sin ((b.w + e - y) / 2) : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (div_pos h3 h2).ne'
  set x := px y e b.w with hxd
  set c := pc y e b.w with hcd
  set τ := tp y b.w with hτd
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have n1 : (x : ℂ) - ze e ≠ 0 := by rw [ps]; exact mul_ne_zero (cis_ne _) hr
  have n2 : (x : ℂ) - star (ze e) ≠ 0 := by rw [pt']; exact mul_ne_zero (cis_ne _) hr
  have hf : ∀ u : ℂ, (opb b e).f u = cis (b.w + e) * (u - ze e) / (u - star (ze e)) := fun u => by
    show (opb b e).poleImage * _ / _ = _
    rw [hP]; rfl
  have k1 : cis (b.w + e) * ((x : ℂ) - ze e) = cis y * ((x : ℂ) - star (ze e)) := by
    rw [ps, pt', ← mul_assoc, ← mul_assoc, cis_mul, cis_mul]
    congr 2; ring
  rcases N5_3Fin.closed_half_cases hq with rfl | ⟨ζ, hζ, rfl⟩
  · have e1 : exchange pole = pt 0 := N33_1Fin.exchange_pole
    rw [e1]
    show circ y τ (pt 0) = pt ((opb b e).f x)
    rw [circ_pt]
    refine congrArg pt ?_
    rw [hf, k1, mul_div_assoc, div_self n2]
    simp
  · have ha : targetMap x (dilation c (pt ζ)) = if (c : ℂ) * ζ = -x then pole else pt (x * (c * ζ) / (x + c * ζ)) := rfl
    -- the value on the left
    have hl : circ y τ (exchange (pt ζ)) = pt (cis y * ((ζ - τ - Complex.I) / (ζ - τ + Complex.I))) := by
      by_cases h0 : ζ = 0
      · subst h0
        rw [show exchange (pt 0) = pole from N33_1Fin.exchange_zero]
        unfold circ
        rw [ite_eq_left rfl]
        rw [show (0:ℂ) - τ - Complex.I = -(τ + Complex.I) by ring, show (0:ℂ) - τ + Complex.I = -(τ - Complex.I) by ring, neg_div_neg_eq]
      · rw [N33_1Fin.exchange_pt h0]
        rw [circ_pt]
        refine congrArg (fun t => pt (cis y * t)) ?_
        rw [← mul_div_mul_right _ _ h0]
        congr 1 <;> · field_simp; try ring
    rw [hl, ha]
    have n3 : ζ - τ + Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp at this; linarith
    split_ifs with h4
    · show _ = pt (opb b e).poleImage
      rw [hP]
      refine congrArg pt ?_
      -- `c ζ = -x`
      have a1 : ((x : ℂ) - ze e) * (c * (ζ - τ - Complex.I)) = -x ^ 2 := by linear_combination ((x : ℂ) - ze e) * h4 + kz
      have a2 : ((x : ℂ) - star (ze e)) * (c * (ζ - τ + Complex.I)) = -x ^ 2 := by linear_combination ((x : ℂ) - star (ze e)) * h4 + ks
      rw [← mul_div_assoc, div_eq_iff n3]
      refine mul_left_cancel₀ (mul_ne_zero n1 (mul_ne_zero n2 hc')) ?_
      linear_combination (((x : ℂ) - star (ze e)) * cis y) * a1 - (((x : ℂ) - ze e) * cis (b.w + e)) * a2 + ((x : ℂ) ^ 2) * k1
    · show _ = pt ((opb b e).f _)
      rw [hf]
      refine congrArg pt ?_
      have n4 : (x : ℂ) + c * ζ ≠ 0 := fun h => h4 (by linear_combination h)
      have b1 : (x : ℂ) * (c * ζ) / (x + c * ζ) - ze e = ((x : ℂ) - ze e) * (c * (ζ - τ - Complex.I)) / (x + c * ζ) := by
        rw [eq_div_iff n4, sub_mul, div_mul_cancel₀ _ n4]; linear_combination -kz
      have b2 : (x : ℂ) * (c * ζ) / (x + c * ζ) - star (ze e) = ((x : ℂ) - star (ze e)) * (c * (ζ - τ + Complex.I)) / (x + c * ζ) := by
        rw [eq_div_iff n4, sub_mul, div_mul_cancel₀ _ n4]; linear_combination -ks
      rw [b1, b2, ← mul_div_assoc, ← mul_div_assoc, div_div_div_cancel_right₀ n4, div_eq_div_iff n3 (mul_ne_zero n2 (mul_ne_zero hc' n3))]
      linear_combination -(c * (ζ - τ - Complex.I) * (ζ - τ + Complex.I)) * k1

/-! ### The field -/

theorem sm_im {x c : ℝ} (hc : 0 < c) {ζ : ℂ} (hζ : ζ ∈ H) : 0 < ((x : ℂ) + c * ζ).im := by
  rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]; exact mul_pos hc hζ

theorem sm_ne {x c : ℝ} (hc : 0 < c) {ζ : ℂ} (hζ : ζ ∈ H) : (x : ℂ) + c * ζ ≠ 0 := fun h => by
  have := sm_im (x := x) hc hζ
  rw [h] at this; simp at this

theorem sm_alt {x c : ℝ} (hc : 0 < c) {ζ : ℂ} (hζ : ζ ∈ H) : sm x c ζ = x - ((x ^ 2 : ℝ) : ℂ) * (x + c * ζ)⁻¹ := by
  have := sm_ne (x := x) hc hζ
  unfold sm; push_cast; field_simp; ring

theorem sm_maps {x c : ℝ} (hx : 0 < x) (hc : 0 < c) : MapsTo (sm x c) H H := fun ζ hζ => by
  show 0 < (sm x c ζ).im
  rw [sm_alt hc hζ, Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.inv_im]
  have h1 := sm_im (x := x) hc hζ
  have h2 := div_pos h1 (Complex.normSq_pos.2 (sm_ne (x := x) hc hζ))
  rw [neg_div]
  nlinarith [mul_pos (pow_pos hx 2) h2]

theorem sm_inj {x c : ℝ} (hx : 0 < x) (hc : 0 < c) : InjOn (sm x c) H := fun a ha a' ha' h => by
  rw [sm_alt hc ha, sm_alt hc ha'] at h
  have h1 : ((x ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (pow_pos hx 2).ne'
  have h2 := inv_injective (mul_left_cancel₀ h1 (sub_right_injective h))
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hc.ne') (add_left_cancel h2)

theorem sm_diff {x c : ℝ} (hc : 0 < c) : DifferentiableOn ℂ (sm x c) H := by
  have h1 : DifferentiableOn ℂ (fun ζ : ℂ => (x : ℂ) * (c * ζ)) H := by fun_prop
  have h2 : DifferentiableOn ℂ (fun ζ : ℂ => (x : ℂ) + c * ζ) H := by fun_prop
  exact h1.div h2 fun ζ hζ => sm_ne hc hζ

theorem sa_cont {x c : ℝ} (hc : 0 < c) : ContinuousOn (sa x c) H := fun ζ hζ =>
  (continuousAt_const.mul (ContinuousAt.comp (g := Complex.arg) (f := fun ζ : ℂ => (x : ℂ) + c * ζ) (Complex.continuousAt_arg (Or.inr (sm_im hc hζ).ne'))
    (by fun_prop))).continuousWithinAt

/-- A number, made positive. -/
def gp (t : ℝ) : ℝ := if 0 < t then t else 1

theorem gp_pos (t : ℝ) : 0 < gp t := by unfold gp; split_ifs with h; exacts [h, one_pos]

theorem gp_eq {t : ℝ} (h : 0 < t) : gp t = t := ite_eq_left h

theorem gp_meas : Measurable gp := Measurable.ite measurableSet_Ioi measurable_id measurable_const

theorem sw_meas (K : ℝ) : Measurable fun q : HField × (ℝ × ℝ) => sw K (gp q.2.1) (gp q.2.2) q.1 := by
  have m1 : Measurable fun a : ℝ × ℝ => ((gp a.1 : ℝ) : ℂ) := Complex.measurable_ofReal.comp (gp_meas.comp measurable_fst)
  have m2 : Measurable fun a : ℝ × ℝ => ((gp a.2 : ℝ) : ℂ) := Complex.measurable_ofReal.comp (gp_meas.comp measurable_snd)
  refine N21_2Fin.measurable_pullAdd_chartFamily (U := hWin) (V := hWin) (fun a : ℝ × ℝ => sm (gp a.1) (gp a.2)) (fun a z => -chi K * sa (gp a.1) (gp a.2) z)
    (fun a => sm_diff (gp_pos _)) (fun a => sm_inj (gp_pos _) (gp_pos _)) (fun a => sm_maps (gp_pos _) (gp_pos _)) (fun z _ => ?_)
    (fun a => continuousOn_const.mul (sa_cont (gp_pos _))) fun z _ => ?_
  · exact (m1.mul (m2.mul_const z)).div (m1.add (m2.mul_const z))
  · exact measurable_const.mul (measurable_const.mul (Complex.measurable_arg.comp (m1.add (m2.mul_const z))))

end IGBlueprint.Lib.N72_7Fin.Acn
