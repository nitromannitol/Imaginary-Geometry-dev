import IGBlueprint.Lib.KoebeAreaBound

/-! The sharp quarter theorem on any planar disk, with the extremal omitted value. -/

set_option autoImplicit false
noncomputable section

open Set Metric Topology

namespace IGBlueprint.Lib.KoebeScaling

/-- Translation and dilation give the quarter theorem with the original disk radius. -/
theorem ball_subset_image_quarter_disk {f : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (ball a r)) (hi : InjOn f (ball a r)) :
    ball (f a) (r * ‖deriv f a‖ / 4) ⊆ f '' ball a r := by
  let e : ℂ → ℂ := fun z => a + (r : ℂ) * z
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have he : e '' ball (0 : ℂ) 1 = ball a r := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      change dist (a + (r : ℂ) * x) a < r
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx) hr
    · intro hz
      refine ⟨(z - a) / (r : ℂ), ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]
        exact (dist_eq_norm z a) ▸ mem_ball.mp hz
      · dsimp [e]
        field_simp [hr']
        ring
  have hei : Function.Injective e := fun _ _ h => mul_left_cancel₀ hr' (add_left_cancel h)
  have hmap : MapsTo e (ball (0 : ℂ) 1) (ball a r) := he ▸ mapsTo_image e _
  have hed : ∀ z, HasDerivAt e (r : ℂ) z := fun z => by
    have hz : HasDerivAt (fun w : ℂ => w) 1 z := hasDerivAt_id z
    simpa only [e, mul_one] using (hz.const_mul (r : ℂ)).const_add a
  have hcover := KoebeAreaBound.ball_subset_image_quarter (hd.comp
    (fun z _ => (hed z).differentiableAt.differentiableWithinAt) hmap) (hi.comp hei.injOn hmap)
  have hzero : e 0 = a := by simp [e]
  have hder : deriv (f ∘ e) 0 = deriv f a * (r : ℂ) := by
    have hf : DifferentiableAt ℂ f (e 0) := by
      rw [hzero]
      exact hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))
    simpa only [hzero] using (hf.hasDerivAt.comp 0 (hed 0)).deriv
  have himage : (f ∘ e) '' ball (0 : ℂ) 1 = f '' ball a r :=
    (image_image f e _).symm.trans (congrArg (f '' ·) he)
  rwa [Function.comp_apply, hzero, hder, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
    mul_comm ‖deriv f a‖ r, himage] at hcover

/-- The Koebe function shows that no larger universal covering radius is possible. -/
theorem exists_omitted_value_at_quarter :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ InjOn f (ball 0 1) ∧
      f 0 = 0 ∧ deriv f 0 = 1 ∧ (-1 / 4 : ℂ) ∉ f '' ball 0 1 := by
  let f : ℂ → ℂ := fun z => z / (1 - z) ^ 2
  have hne : ∀ z ∈ ball (0 : ℂ) 1, 1 - z ≠ 0 := by
    intro z hz h
    have hz1 : z = 1 := (sub_eq_zero.mp h).symm
    have hlt := mem_ball_zero_iff.mp hz
    simp [hz1] at hlt
  have hpow (z : ℂ) : HasDerivAt (fun w : ℂ => (1 - w) ^ 2) (2 * (1 - z) * (-1)) z := by
    have hz : HasDerivAt (fun w : ℂ => w) 1 z := hasDerivAt_id z
    have hsub : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := hz.const_sub 1
    change HasDerivAt ((fun w : ℂ => 1 - w) ^ (2 : ℕ)) _ z
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hsub.pow 2
  refine ⟨f, ?_, ?_, by simp [f], ?_, ?_⟩
  · intro z hz
    exact ((hasDerivAt_id z).div (hpow z) (pow_ne_zero _ (hne z hz))).differentiableAt.differentiableWithinAt
  · intro z hz w hw h
    change z / (1 - z) ^ 2 = w / (1 - w) ^ 2 at h
    rw [div_eq_div_iff (pow_ne_zero _ (hne z hz)) (pow_ne_zero _ (hne w hw))] at h
    have hfactor : (z - w) * (1 - z * w) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hfactor with h | h
    · exact sub_eq_zero.mp h
    · exfalso
      have hzw : ‖z * w‖ < 1 := by
        rw [norm_mul]
        nlinarith [mem_ball_zero_iff.mp hz, mem_ball_zero_iff.mp hw, norm_nonneg z, norm_nonneg w]
      rw [← sub_eq_zero.mp h, norm_one] at hzw
      exact lt_irrefl _ hzw
  · have h := ((hasDerivAt_id (0 : ℂ)).div (hpow 0) (by norm_num)).deriv
    norm_num [f] at h ⊢
    exact h
  · rintro ⟨z, hz, he⟩
    change z / (1 - z) ^ 2 = (-1 / 4 : ℂ) at he
    apply (div_eq_iff (pow_ne_zero _ (hne z hz))).mp at he
    have hsq : (z + 1) ^ 2 = 0 := by linear_combination 4 * he
    have hz1 : z = -1 := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hsq)
    have hlt := mem_ball_zero_iff.mp hz
    simp [hz1] at hlt

end IGBlueprint.Lib.KoebeScaling
