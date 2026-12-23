import IGBlueprint.Lib.N35_3FinStpDefs

/-!
# Node 35.3: automorphisms of the disk and their action on lifted angles

`mobi35 θ c` is the inverse of `mob35 θ c`. On the circle it is read by `lift35 θ c`, which is increasing and
commutes with the full turn.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint.Lib

namespace Reb

theorem cadd (x y : ℝ) : cis (x + y) = cis x * cis y := by
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem cneg (x : ℝ) : cis (-x) = (cis x)⁻¹ := by
  unfold cis
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem cne (x : ℝ) : cis x ≠ 0 := Complex.exp_ne_zero _

theorem czero : cis 0 = 1 := by simp [cis]

theorem ccont : Continuous cis := by
  unfold cis
  fun_prop

theorem cstar (x : ℝ) : star (cis x) = (cis x)⁻¹ := by
  rw [← cneg]
  unfold cis
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem cturn (x : ℝ) : cis (x + 2*π) = cis x := by
  rw [cadd]
  have : cis (2*π) = 1 := by
    unfold cis
    push_cast
    exact Complex.exp_two_pi_mul_I
  rw [this, mul_one]

theorem polar (z : ℂ) : z = (‖z‖ : ℂ) * cis z.arg := (Complex.norm_mul_exp_arg_mul_I z).symm

theorem ctwo_arg {z : ℂ} (hz : z ≠ 0) : cis (2*z.arg) = z/star z := by
  have h1 := polar z
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  have h2 : star z = (‖z‖ : ℂ) * (cis z.arg)⁻¹ := by
    conv_lhs => rw [h1]
    rw [star_mul', cstar, Complex.star_def, Complex.conj_ofReal]
  rw [h2, two_mul, cadd]
  nth_rewrite 3 [h1]
  have := cne z.arg
  field_simp

/-- The inverse of `mob35 θ c`. -/
def mobi35 (θ : ℝ) (c : ℂ) : ℂ → ℂ := fun y =>
  (cis (-θ) * y - c)/(1 - star c * (cis (-θ) * y))

theorem mem_D {z : ℂ} : z ∈ D ↔ ‖z‖ < 1 := mem_ball_zero_iff

theorem mem_clD {z : ℂ} : z ∈ closure D ↔ ‖z‖ ≤ 1 := by
  rw [show closure D = closedBall (0:ℂ) 1 from closure_ball 0 one_ne_zero, mem_closedBall_zero_iff]

theorem sub_pos {c d : ℂ} (hc : c ∈ D) (hd : ‖d‖ ≤ 1) : 1 - star c * d ≠ 0 := by
  intro h
  have h1 : ‖star c * d‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
  rw [norm_mul, norm_star] at h1
  have h2 := mem_D.1 hc
  nlinarith [norm_nonneg c, norm_nonneg d]

theorem add_ne {c d : ℂ} (hc : c ∈ D) (hd : ‖d‖ ≤ 1) : 1 + star c * d ≠ 0 := by
  have h := sub_pos (d := -d) hc (by rwa [norm_neg])
  rwa [mul_neg, sub_neg_eq_add] at h

theorem ncis (x : ℝ) {z : ℂ} : ‖cis x * z‖ = ‖z‖ := by
  rw [norm_mul, IGBlueprint.Lib.norm_cis, one_mul]

theorem one_sub_star_ne {c : ℂ} (hc : c ∈ D) : 1 - star c * c ≠ 0 := sub_pos hc (mem_D.1 hc).le

theorem star_mul_self (c : ℂ) : star c * c = ((‖c‖^2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The two basic norm identities. -/
theorem norm_frac {c d : ℂ} : ‖1 + star c * d‖^2 - ‖d + c‖^2 = (1 - ‖c‖^2)*(1 - ‖d‖^2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.star_def, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im]
  ring

theorem norm_mob {θ : ℝ} {c d : ℂ} : ‖mob35 θ c d‖ = ‖d + c‖/‖1 + star c * d‖ := by
  unfold mob35
  rw [ncis, norm_div]

theorem mob_lt {θ : ℝ} {c d : ℂ} (hc : c ∈ D) (hd : d ∈ D) : mob35 θ c d ∈ D := by
  have hd' := mem_D.1 hd
  have hc' := mem_D.1 hc
  rw [mem_D, norm_mob, div_lt_one (norm_pos_iff.2 (add_ne hc hd'.le))]
  have h := norm_frac (c := c) (d := d)
  have h1 : 0 < (1 - ‖c‖^2)*(1 - ‖d‖^2) := by
    apply mul_pos <;> nlinarith [norm_nonneg c, norm_nonneg d]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

theorem mob_le {θ : ℝ} {c d : ℂ} (hc : c ∈ D) (hd : ‖d‖ ≤ 1) : ‖mob35 θ c d‖ ≤ 1 := by
  have hc' := mem_D.1 hc
  rw [norm_mob, div_le_one (norm_pos_iff.2 (add_ne hc hd))]
  have h := norm_frac (c := c) (d := d)
  have h1 : 0 ≤ (1 - ‖c‖^2)*(1 - ‖d‖^2) := by
    apply mul_nonneg <;> nlinarith [norm_nonneg c, norm_nonneg d]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)

theorem mobi_eq (θ : ℝ) (c y : ℂ) : mobi35 θ c y = mob35 0 (-c) (cis (-θ) * y) := by
  unfold mobi35 mob35
  rw [czero, one_mul, star_neg, neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg]

theorem neg_mem {c : ℂ} (hc : c ∈ D) : -c ∈ D := by rw [mem_D, norm_neg]; exact mem_D.1 hc

theorem mobi_lt {θ : ℝ} {c y : ℂ} (hc : c ∈ D) (hy : y ∈ D) : mobi35 θ c y ∈ D := by
  rw [mobi_eq]
  exact mob_lt (neg_mem hc) (by rw [mem_D, ncis]; exact mem_D.1 hy)

theorem mobi_le {θ : ℝ} {c y : ℂ} (hc : c ∈ D) (hy : ‖y‖ ≤ 1) : ‖mobi35 θ c y‖ ≤ 1 := by
  rw [mobi_eq]
  exact mob_le (neg_mem hc) (by rw [ncis]; exact hy)

theorem frac_inv {s c x : ℂ} (h : 1 - s*x ≠ 0) (h4 : 1 - s*c ≠ 0) :
    ((x-c)/(1-s*x) + c)/(1 + s*((x-c)/(1-s*x))) = x := by
  have e1 : (x-c)/(1-s*x) + c = (1-s*c)*x/(1-s*x) := by
    rw [div_add' _ _ _ h]
    congr 1
    ring
  have e2 : 1 + s*((x-c)/(1-s*x)) = (1-s*c)/(1-s*x) := by
    rw [mul_div_assoc', eq_div_iff h, add_mul, div_mul_cancel₀ _ h]
    ring
  rw [e1, e2, div_div_div_cancel_right₀ h, mul_div_cancel_left₀ _ h4]

theorem mob_mobi {θ : ℝ} {c y : ℂ} (hc : c ∈ D) (hy : ‖y‖ ≤ 1) : mob35 θ c (mobi35 θ c y) = y := by
  have h2 : 1 - star c * (cis (-θ) * y) ≠ 0 := sub_pos hc (by rw [ncis]; exact hy)
  unfold mob35 mobi35
  rw [frac_inv h2 (one_sub_star_ne hc), cneg, mul_inv_cancel_left₀ (cne θ)]

theorem mobi_mob {θ : ℝ} {c d : ℂ} (hc : c ∈ D) (hd : ‖d‖ ≤ 1) : mobi35 θ c (mob35 θ c d) = d := by
  have h1 : 1 - (-star c) * d ≠ 0 := by
    rw [neg_mul, sub_neg_eq_add]
    exact add_ne hc hd
  have h2 := frac_inv (c := -c) h1 (by rw [neg_mul_neg]; exact one_sub_star_ne hc)
  unfold mobi35 mob35
  rw [cneg, inv_mul_cancel_left₀ (cne θ)]
  simpa only [neg_mul, sub_neg_eq_add, ← sub_eq_add_neg] using h2

theorem mob_zero (θ : ℝ) (c : ℂ) : mob35 θ c 0 = cis θ * c := by simp [mob35]

theorem mobi_zero (θ : ℝ) (c : ℂ) : mobi35 θ c 0 = -c := by simp [mobi35]

theorem hasDerivAt_mob {θ : ℝ} {c d : ℂ} (hc : c ∈ D) (hd : ‖d‖ ≤ 1) :
    HasDerivAt (mob35 θ c) (cis θ * ((1 - star c * c)/(1 + star c * d)^2)) d := by
  have h1 := add_ne hc hd
  have h2 : HasDerivAt (fun x : ℂ => x + c) 1 d := (hasDerivAt_id d).add_const c
  have h3 : HasDerivAt (fun x : ℂ => 1 + star c * x) (star c) d := by
    simpa using ((hasDerivAt_id d).const_mul (star c)).const_add 1
  refine ((h2.div h3 h1).const_mul (cis θ)).congr_deriv ?_
  congr 2
  ring

theorem hasDerivAt_mobi {θ : ℝ} {c y : ℂ} (hc : c ∈ D) (hy : ‖y‖ ≤ 1) :
    HasDerivAt (mobi35 θ c) (cis (-θ) * ((1 - star c * c)/(1 - star c * (cis (-θ) * y))^2)) y := by
  have h1 : HasDerivAt (fun x : ℂ => cis (-θ) * x) (cis (-θ)) y := by
    simpa using (hasDerivAt_id y).const_mul (cis (-θ))
  have h2 := (hasDerivAt_mob (θ := 0) (neg_mem hc) (d := cis (-θ) * y) (by rw [ncis]; exact hy)).comp y h1
  have e : mobi35 θ c = mob35 0 (-c) ∘ fun x => cis (-θ) * x := funext fun y => mobi_eq θ c y
  rw [e]
  refine h2.congr_deriv ?_
  rw [czero, star_neg, neg_mul_neg, neg_mul, ← sub_eq_add_neg]
  ring

/-- On the circle the inverse automorphism is read by the lift. -/
theorem cis_lift {θ : ℝ} {c : ℂ} (hc : c ∈ D) (x : ℝ) :
    cis (lift35 θ c x) = mobi35 θ c (cis x) := by
  have hn : ‖cis (x-θ)‖ ≤ 1 := (IGBlueprint.Lib.norm_cis _).le
  have h1 := sub_pos hc hn
  have h2 := cne x
  have h3 := cne θ
  have e : cis (x-θ) = cis (-θ) * cis x := by rw [← cadd]; congr 1; ring
  unfold lift35
  rw [sub_eq_add_neg (x-θ), cadd, cneg, ctwo_arg h1, star_sub, star_one, star_mul, star_star, cstar]
  have h4 : 1 - (cis (x-θ))⁻¹ * c ≠ 0 := by
    have h5 := star_ne_zero.2 h1
    rwa [star_sub, star_one, star_mul, star_star, cstar] at h5
  unfold mobi35
  rw [← e]
  have h6 := cne (x-θ)
  field_simp

theorem mob_cis_lift {θ : ℝ} {c : ℂ} (hc : c ∈ D) (x : ℝ) :
    mob35 θ c (cis (lift35 θ c x)) = cis x := by
  rw [cis_lift hc, mob_mobi hc (IGBlueprint.Lib.norm_cis _).le]

theorem lift_turn (θ : ℝ) (c : ℂ) (x : ℝ) : lift35 θ c (x + 2*π) = lift35 θ c x + 2*π := by
  unfold lift35
  rw [show x + 2*π - θ = x - θ + 2*π by ring, cturn]
  ring

/-- The argument along a curve in the right half-plane. -/
theorem hasDerivAt_arg {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x)
    (h0 : f x ∈ Complex.slitPlane) : HasDerivAt (fun u => (f u).arg) (f'/f x).im x := by
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hf.clog_real h0)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  exact (Complex.log_im _).symm

theorem sub_slit {c d : ℂ} (hc : c ∈ D) (hd : ‖d‖ ≤ 1) : 1 - star c * d ∈ Complex.slitPlane := by
  refine Or.inl ?_
  have h1 : ‖star c * d‖ < 1 := by
    rw [norm_mul, norm_star]
    have h2 := mem_D.1 hc
    nlinarith [norm_nonneg c, norm_nonneg d]
  have h3 := (Complex.abs_re_le_norm (star c * d)).trans_lt h1
  rw [abs_lt] at h3
  simp only [Complex.sub_re, Complex.one_re]
  linarith

theorem hasDerivAt_cis {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun u => cis (f u)) (Complex.I * f' * cis (f x)) x := by
  have h := (hf.ofReal_comp.mul_const Complex.I).cexp
  refine h.congr_deriv ?_
  unfold cis
  ring

theorem im_eq (z : ℂ) : ((z.im : ℝ) : ℂ) = (z - star z)/(2*Complex.I) := by
  have h := Complex.sub_conj z
  rw [Complex.star_def, h]
  have := Complex.I_ne_zero
  push_cast
  field_simp

theorem hasDerivAt_lift {θ : ℝ} {c : ℂ} (hc : c ∈ D) (x : ℝ) :
    ∃ m > 0, HasDerivAt (lift35 θ c) m x := by
  have hn : ‖cis (x-θ)‖ ≤ 1 := (IGBlueprint.Lib.norm_cis _).le
  have h1 : HasDerivAt (fun u : ℝ => u - θ) 1 x := (hasDerivAt_id x).sub_const θ
  have h2 := hasDerivAt_arg (((hasDerivAt_cis h1).const_mul (star c)).const_sub 1) (sub_slit hc hn)
  have h3 := h1.sub (h2.const_mul 2)
  refine ⟨_, ?_, h3⟩
  set z := star c * cis (x-θ) with hz
  have hz1 : ‖z‖ < 1 := by
    rw [hz, norm_mul, norm_star, IGBlueprint.Lib.norm_cis, mul_one]
    exact mem_D.1 hc
  have hz2 : 1 - z ≠ 0 := sub_pos hc hn
  have e : (-(star c * (Complex.I * (1:ℝ) * cis (x-θ)))/(1 - z)).im = -(z/(1-z)).re := by
    rw [show -(star c * (Complex.I * (1:ℝ) * cis (x-θ)))/(1 - z) = -(Complex.I * (z/(1-z))) by
      rw [hz]; push_cast; ring]
    simp
  rw [e]
  have h4 : (z/(1-z)).re = (z.re - ‖z‖^2)/Complex.normSq (1-z) := by
    rw [Complex.div_re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply z]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  have h5 : 0 < Complex.normSq (1-z) := Complex.normSq_pos.2 hz2
  have h6 : Complex.normSq (1-z) = 1 - 2*z.re + ‖z‖^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  rw [h4, show 1 - 2 * -((z.re - ‖z‖^2)/Complex.normSq (1-z)) =
    (Complex.normSq (1-z) + 2*(z.re - ‖z‖^2))/Complex.normSq (1-z) by field_simp; ring]
  refine div_pos ?_ h5
  rw [h6]
  nlinarith [norm_nonneg z]

theorem lift_strictMono {θ : ℝ} {c : ℂ} (hc : c ∈ D) : StrictMono (lift35 θ c) := by
  refine strictMono_of_deriv_pos fun x => ?_
  obtain ⟨m, hm, h⟩ := hasDerivAt_lift (θ := θ) hc x
  rw [h.deriv]
  exact hm

theorem lift_gap {θ : ℝ} {c : ℂ} (hc : c ∈ D) {x y : ℝ} (h : y - x ∈ Ioo 0 (2*π)) :
    lift35 θ c y - lift35 θ c x ∈ Ioo 0 (2*π) := by
  have h1 := lift_strictMono (θ := θ) hc (show x < y by linarith [h.1])
  have h2 := lift_strictMono (θ := θ) hc (show y < x + 2*π by linarith [h.2])
  rw [lift_turn] at h2
  exact ⟨by linarith, by linarith⟩

theorem lift_gap' {θ : ℝ} {c : ℂ} (hc : c ∈ D) {x y : ℝ} (h : y - x ∈ Icc 0 (2*π)) :
    lift35 θ c y - lift35 θ c x ∈ Icc 0 (2*π) := by
  have h1 := (lift_strictMono (θ := θ) hc).monotone (show x ≤ y by linarith [h.1])
  have h2 := (lift_strictMono (θ := θ) hc).monotone (show y ≤ x + 2*π by linarith [h.2])
  rw [lift_turn] at h2
  exact ⟨by linarith, by linarith⟩

end Reb

end IGBlueprint.Lib.N35_3
