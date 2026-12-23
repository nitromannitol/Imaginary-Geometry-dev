import IGBlueprint.Lib.N61_2FinBas
import IGBlueprint.Lib.N34_5FinDskMob
import IGBlueprint.Lib.N4_5E
import IGBlueprint.Lib.N74_1Refl

/-!
# Node 61.2: angles on the circle and points of the line

`ang u x` is the angle of the real point `x` in the round chart with target `u`; `pos u` is its inverse on `(0, 2π)`.
`rotH`: a turn of the sphere.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N61_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N33_1Fin (hd)

/-- The angle of a real point. -/
def ang (u : ℂ) (x : ℝ) : ℝ := 2 * (u - x).arg
/-- The real point at an angle. -/
def pos (u : ℂ) (θ : ℝ) : ℝ := u.re - u.im * Real.cot (θ / 2)

variable {u : ℂ}

theorem polar (z : ℂ) : z.re = ‖z‖ * Real.cos z.arg ∧ z.im = ‖z‖ * Real.sin z.arg := by
  have h := Complex.norm_mul_cos_add_sin_mul_I z
  constructor
  · conv_lhs => rw [← h]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  · conv_lhs => rw [← h]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem arg_mem {z : ℂ} (hz : 0 < z.im) : z.arg ∈ Ioo 0 π := by
  have h1 := polar z
  have hn : 0 < ‖z‖ := norm_pos_iff.2 fun h => by rw [h] at hz; simp at hz
  have hs : 0 < Real.sin z.arg := by
    by_contra hs
    have := mul_nonpos_of_nonneg_of_nonpos hn.le (not_lt.1 hs)
    rw [← h1.2] at this; linarith
  refine ⟨?_, lt_of_le_of_ne (Complex.arg_le_pi z) fun h => by rw [h, Real.sin_pi] at hs; exact lt_irrefl _ hs⟩
  by_contra h
  have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 h) (Complex.neg_pi_lt_arg z).le
  linarith

theorem im_sub (hu : u ∈ H) (x : ℝ) : 0 < (u - x).im := by
  have : 0 < u.im := hu
  simpa using this

theorem ang_mem (hu : u ∈ H) (x : ℝ) : ang u x ∈ Ioo 0 (2 * π) := by
  have := arg_mem (im_sub hu x)
  exact ⟨by unfold ang; linarith [this.1], by unfold ang; linarith [this.2]⟩

theorem pos_ang (hu : u ∈ H) (x : ℝ) : pos u (ang u x) = x := by
  obtain ⟨h1, h2⟩ := polar (u - x)
  have h3 := arg_mem (im_sub hu x)
  have hs : 0 < Real.sin (u - x).arg := Real.sin_pos_of_pos_of_lt_pi h3.1 h3.2
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at h1 h2
  unfold pos ang
  rw [mul_div_cancel_left₀ _ two_ne_zero, Real.cot_eq_cos_div_sin, h2]
  field_simp
  linarith

theorem ang_pos (hu : u ∈ H) {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * π)) : ang u (pos u θ) = θ := by
  have hu' : 0 < u.im := hu
  have hs : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  have h1 : u - (pos u θ : ℝ) = ((u.im / Real.sin (θ / 2) : ℝ) : ℂ) * (Complex.cos ((θ / 2 : ℝ) : ℂ) + Complex.sin ((θ / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.mul_im, pos, Real.cot_eq_cos_div_sin]
      field_simp; ring
    · simp only [Complex.sub_im, Complex.ofReal_re, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.mul_im]
      field_simp; ring
  unfold ang
  rw [h1, Complex.arg_mul_cos_add_sin_mul_I (by positivity) ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩]
  ring

theorem pos_mono (hu : u ∈ H) : StrictMonoOn (pos u) (Ioo 0 (2 * π)) := fun a ha b hb hab => by
  have hu' : 0 < u.im := hu
  refine lt_of_le_of_ne ?_ fun h => hab.ne (by rw [← ang_pos hu ha, h, ang_pos hu hb])
  have := N34_5Fin.cot_anti (a := a / 2) (b := b / 2) (by linarith [ha.1]) (by linarith) (by linarith [hb.2])
  unfold pos
  nlinarith

theorem ang_mono (hu : u ∈ H) : StrictMono (ang u) := fun x y hxy => by
  by_contra h
  have := (pos_mono hu).monotoneOn (ang_mem hu y) (ang_mem hu x) (not_lt.1 h)
  rw [pos_ang hu, pos_ang hu] at this
  linarith

theorem ang_zero : ang u 0 = 2 * u.arg := by unfold ang; simp

/-- The round chart on the line. -/
theorem hd_real (hu : u ∈ H) (x : ℝ) : hd u x = cis (ang u x) := by
  have hz : u - x ≠ 0 := fun h => by have := im_sub hu x; rw [h] at this; simp at this
  have h2 : (‖u - x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
  have h3 : (‖u - x‖ : ℂ) * Complex.exp ((u - x).arg * Complex.I) = u - x := Complex.norm_mul_exp_arg_mul_I _
  have h4 : star (u - x) = ‖u - x‖ * Complex.exp (-((u - x).arg * Complex.I)) := by
    have h5 := congrArg star h3
    rw [Complex.star_def, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, map_mul, Complex.conj_ofReal, Complex.conj_I] at h5
    rw [Complex.star_def, ← h5, mul_neg]
  have h1 : hd u x = (u - x) / star (u - x) := by
    unfold hd
    rw [star_sub, show star (x : ℂ) = x from Complex.conj_ofReal x, ← neg_sub u, ← neg_sub (star u), neg_div_neg_eq]
  rw [h1, h4]
  nth_rw 1 [← h3]
  rw [mul_div_mul_left _ _ h2, ← Complex.exp_sub]
  unfold cis ang
  congr 1; push_cast; ring

theorem roundIn_real (hu : u ∈ H) (x : ℝ) : roundIn u (realPt x) = cpt (ang u x) := by
  show roundIn u (pt (x : ℂ)) = _
  rw [N47_2Fin.roundIn_pt hu (by simp), hd_real hu]; rfl

/-- **Null sets of the circle and of the line.** -/
theorem null_line (hu : u ∈ H) {N : Region} (hN : circleNull N) : volume {x : ℝ | roundIn u (realPt x) ∈ N} = 0 := by
  have h1 : {x : ℝ | roundIn u (realPt x) ∈ N} ⊆ pos u '' ({t | cpt t ∈ N} ∩ Ioo 0 (2 * π)) := fun x hx =>
    ⟨ang u x, ⟨by rw [mem_ofPred_eq, roundIn_real hu] at hx; exact hx, ang_mem hu x⟩, pos_ang hu x⟩
  refine measure_mono_null h1 (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ (fun t ht => ?_)
    (measure_mono_null inter_subset_left hN))
  have hs : Real.sin (t / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.2.1]) (by linarith [ht.2.2])).ne'
  have h2 : DifferentiableAt ℝ (fun t : ℝ => u.re - u.im * (Real.cos (t / 2) / Real.sin (t / 2))) t := by
    fun_prop (disch := exact hs)
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).differentiableWithinAt
  show pos u t = _
  unfold pos; rw [Real.cot_eq_cos_div_sin]

/-! ### Turns -/

theorem cis_ne (c : ℝ) : cis c ≠ 0 := Complex.exp_ne_zero _

/-- A turn of the sphere. -/
def rotH (c : ℝ) : Sph ≃ₜ Sph := (Homeomorph.mulLeft₀ (cis c) (cis_ne c)).onePointCongr

theorem rotH_pt (c : ℝ) (z : ℂ) : rotH c (pt z) = pt (cis c * z) := rfl

theorem rotH_cpt (c x : ℝ) : rotH c (cpt x) = cpt (c + x) := by
  show rotH c (pt (cis x)) = pt (cis (c + x)); rw [rotH_pt, cis_add]

theorem rotH_pole (c : ℝ) : rotH c pole = pole := rfl

theorem norm_cis (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem rotH_disc (c : ℝ) : rotH c '' disc = disc := by
  have h : ∀ c, rotH c '' disc ⊆ disc := by
    rintro c _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨cis c * z, mem_ball_zero_iff.2 ?_, rfl⟩
    rw [norm_mul, norm_cis, one_mul]; exact mem_ball_zero_iff.1 hz
  refine (h c).antisymm fun x hx => ⟨rotH (-c) x, h _ ⟨x, hx, rfl⟩, ?_⟩
  obtain ⟨z, -, rfl⟩ := hx
  rw [rotH_pt, rotH_pt, ← mul_assoc, ← cis_add, add_neg_cancel]
  simp [cis]

/-- The standard chart with given marked points. -/
def std (w₀ : ℝ) (u : ℂ) : SphereMap := rotH (w₀ - 2 * u.arg) ∘ roundIn u

theorem pole_disc : pole ∉ disc := fun ⟨_, _, h⟩ => OnePoint.coe_ne_infty _ h

theorem strip_std (hu : u ∈ H) (w₀ : ℝ) : StripChart (std w₀ u) disc (cpt w₀) (cpt (w₀ - 2 * u.arg)) := by
  have h := N4_5E.stripChart_comp (rotH (w₀ - 2 * u.arg)) (fun w _ => by
    have : value ∘ rotH (w₀ - 2 * u.arg) ∘ pt = fun w => cis (w₀ - 2 * u.arg) * w := rfl
    rw [this]; fun_prop) (N47_2Fin.strip_roundIn hu) pole_disc
  rw [rotH_disc, N47_2Fin.roundIn_zero hu, N47_2Fin.roundIn_pole hu] at h
  have e1 : rotH (w₀ - 2 * u.arg) (pt (cis (2 * u.arg))) = cpt w₀ := by
    rw [show pt (cis (2 * u.arg)) = cpt (2 * u.arg) from rfl, rotH_cpt, sub_add_cancel]
  have e2 : rotH (w₀ - 2 * u.arg) (pt 1) = cpt (w₀ - 2 * u.arg) := by rw [rotH_pt, mul_one]; rfl
  rw [e1, e2] at h
  exact h

theorem std_real (hu : u ∈ H) (w₀ x : ℝ) : std w₀ u (realPt x) = cpt (w₀ + (ang u x - 2 * u.arg)) := by
  show rotH _ (roundIn u (realPt x)) = _
  rw [roundIn_real hu, rotH_cpt]; congr 1; ring

end IGBlueprint.Lib.N61_2Fin
