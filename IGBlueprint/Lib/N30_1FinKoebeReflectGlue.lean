import IGBlueprint.Lib.N30_1FinKoebeInner

/-!
# Gluing two holomorphic functions across the unit circle

`refl_glue`: `g` holomorphic on `1 < |ζ| < q` and `h` on `1/q < |ζ| < 1`; if `g` is bounded near the
circle and `h (1 / conj ζ) - g ζ → 0` uniformly as `|ζ| → 1`, then `g` and `h` are the restrictions
of one holomorphic function on `1/q < |ζ| < q`. No boundary values are assumed: the two Cauchy
integrals near the unit circle have the same limit (`refl_diff_le`), so the Cauchy integral over the
two outer circles continues both.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N30_1FinKoebe

theorem refl_indep {a s t : ℝ} {k : ℂ → ℂ} (ha : 0 ≤ a) (h1 : a < s) (h2 : s ≤ t)
    (hk : DifferentiableOn ℂ k (closedBall 0 t \ ball 0 s)) :
    (∮ ζ in C(0, t), k ζ) = ∮ ζ in C(0, s), k ζ := by
  refine circleIntegral_eq_of_differentiable_on_annulus_off_countable (by linarith) h2
    countable_empty hk.continuousOn fun z hz => ?_
  have hz' : z ∈ ball (0 : ℂ) t \ closedBall 0 s := hz.1
  exact hk.differentiableAt (mem_of_superset ((isOpen_ball.sdiff isClosed_closedBall).mem_nhds hz')
    fun y hy => ⟨ball_subset_closedBall hy.1, fun h => hy.2 (ball_subset_closedBall h)⟩)

theorem refl_sub {a b s t : ℝ} (h1 : a < s) (h3 : t < b) :
    closedBall (0 : ℂ) t \ ball 0 s ⊆ Ann a b := by
  rintro ζ ⟨ha, hb⟩
  rw [mem_closedBall_zero_iff] at ha
  rw [mem_ball_zero_iff, not_lt] at hb
  exact ⟨h1.trans_le hb, ha.trans_lt h3⟩

/-- Cauchy's formula in an annulus, at a point outside the closed annulus. -/
theorem refl_cauchy_out {a b s t : ℝ} {k : ℂ → ℂ} (ha : 0 ≤ a) (hk : DifferentiableOn ℂ k (Ann a b))
    (h1 : a < s) (h2 : s ≤ t) (h3 : t < b) {ξ : ℂ} (hξ : ‖ξ‖ < s ∨ t < ‖ξ‖) :
    CT id k t ξ = CT id k s ξ := by
  refine refl_indep ha h1 h2 ?_
  refine (hk.mono (refl_sub h1 h3)).div (differentiableOn_id.sub_const ξ) ?_
  rintro ζ ⟨hζ, hζ'⟩ h0
  rw [mem_closedBall_zero_iff] at hζ
  rw [mem_ball_zero_iff, not_lt] at hζ'
  rw [id, sub_eq_zero] at h0
  subst h0
  rcases hξ with h | h <;> linarith

/-- Cauchy's formula in an annulus. -/
theorem refl_cauchy_in {a b s t : ℝ} {k : ℂ → ℂ} (ha : 0 ≤ a) (hk : DifferentiableOn ℂ k (Ann a b))
    (h1 : a < s) (h3 : t < b) {ξ : ℂ} (hξ : s < ‖ξ‖) (hξ' : ‖ξ‖ < t) :
    CT id k t ξ - CT id k s ξ = 2 * π * I * k ξ := by
  have hU := isOpen_ann a b
  have hm : ξ ∈ Ann a b := ⟨h1.trans hξ, hξ'.trans h3⟩
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hst : s ≤ t := by linarith
  have hkd' : DifferentiableOn ℂ (dslope k ξ) (Ann a b) :=
    (Complex.differentiableOn_dslope (hU.mem_nhds hm)).2 hk
  have hsplit : ∀ r, a < r → r < b → r ≠ ‖ξ‖ → CT id k r ξ =
      (∮ ζ in C(0, r), dslope k ξ ζ) + k ξ * ∮ ζ in C(0, r), (ζ - ξ)⁻¹ := by
    intro r hr hr' hne
    have hr0 : 0 ≤ r := by linarith
    have hsub : sphere (0 : ℂ) r ⊆ Ann a b := fun ζ hζ => by
      rw [mem_sphere_zero_iff_norm] at hζ
      exact ⟨by rwa [hζ], by rwa [hζ]⟩
    have hn : ∀ ζ ∈ sphere (0 : ℂ) r, ζ ≠ ξ := by
      rintro ζ hζ rfl
      exact hne (mem_sphere_zero_iff_norm.1 hζ).symm
    have hci : ContinuousOn (fun ζ => (ζ - ξ)⁻¹) (sphere (0 : ℂ) r) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ => sub_ne_zero.2 (hn ζ hζ)
    have hci' : CircleIntegrable (fun ζ => k ξ * (ζ - ξ)⁻¹) 0 r :=
      (continuousOn_const.mul hci).circleIntegrable hr0
    unfold CT
    rw [← circleIntegral.integral_const_mul, ← circleIntegral.integral_add
      ((hkd'.continuousOn.mono hsub).circleIntegrable hr0) hci']
    refine circleIntegral.integral_congr hr0 fun ζ hζ => ?_
    have h0 : ζ - ξ ≠ 0 := sub_ne_zero.2 (hn ζ hζ)
    simp only [dslope_of_ne _ (hn ζ hζ), slope_def_field, id]
    field_simp
    ring
  rw [hsplit t (by linarith) h3 hξ'.ne', hsplit s h1 (by linarith) hξ.ne,
    refl_indep ha h1 hst (hkd'.mono (refl_sub h1 h3)),
    circleIntegral.integral_sub_inv_of_mem_ball (by rwa [mem_ball_zero_iff])]
  have h0 : (∮ ζ in C(0, s), (ζ - ξ)⁻¹) = 0 := by
    refine circleIntegral_eq_zero_of_differentiable_on_off_countable hs0.le countable_empty
      ((continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ => ?_) fun ζ hζ => ?_
    · refine sub_ne_zero.2 ?_
      rintro rfl
      exact absurd (mem_closedBall_zero_iff.1 hζ) (not_le.2 hξ)
    · refine (differentiableAt_id.sub_const ξ).inv (sub_ne_zero.2 ?_)
      rintro rfl
      exact absurd (mem_ball_zero_iff.1 hζ.1) (not_lt.2 hξ.le)
  rw [h0]
  ring

theorem refl_circle_inv {s : ℝ} (θ : ℝ) :
    (starRingEnd ℂ (circleMap 0 s θ))⁻¹ = circleMap 0 s⁻¹ θ := by
  simp only [circleMap_zero, map_mul, conj_ofReal, mul_inv, ofReal_inv]
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  simp

/-- The two Cauchy integrals near the unit circle differ by little. -/
theorem refl_diff_le {s d M η : ℝ} {g h : ℂ → ℂ} {ξ : ℂ} (h1 : 1 < s) (hd : 0 < d)
    (hg : ContinuousOn g (sphere 0 s)) (hh : ContinuousOn h (sphere 0 s⁻¹))
    (hM : ∀ ζ ∈ sphere (0 : ℂ) s, ‖g ζ‖ ≤ M)
    (hη : ∀ ζ ∈ sphere (0 : ℂ) s, ‖h (starRingEnd ℂ ζ)⁻¹ - g ζ‖ ≤ η)
    (hd1 : ∀ ζ ∈ sphere (0 : ℂ) s, d ≤ ‖ζ - ξ‖) (hd2 : ∀ ζ ∈ sphere (0 : ℂ) s⁻¹, d ≤ ‖ζ - ξ‖) :
    ‖CT id h s⁻¹ ξ - CT id g s ξ‖ ≤ (η / d + M * (‖ξ‖ * (s - s⁻¹) / d ^ 2)) * (2 * π) := by
  have hs0 : 0 < s := by linarith
  have hsi : 0 < s⁻¹ := inv_pos.2 hs0
  have hsi1 : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  have hm : ∀ θ, circleMap 0 s θ ∈ sphere (0 : ℂ) s := fun θ => circleMap_mem_sphere _ hs0.le θ
  have hm' : ∀ θ, circleMap 0 s⁻¹ θ ∈ sphere (0 : ℂ) s⁻¹ := fun θ =>
    circleMap_mem_sphere _ hsi.le θ
  have hne : ∀ θ, circleMap 0 s θ - ξ ≠ 0 := fun θ h0 => by
    have := hd1 _ (hm θ); rw [h0, norm_zero] at this; linarith
  have hne' : ∀ θ, circleMap 0 s⁻¹ θ - ξ ≠ 0 := fun θ h0 => by
    have := hd2 _ (hm' θ); rw [h0, norm_zero] at this; linarith
  have hci : ∀ (r : ℝ) (k : ℂ → ℂ), ContinuousOn k (sphere 0 r) → 0 < r →
      (∀ θ, circleMap 0 r θ - ξ ≠ 0) → IntervalIntegrable (fun θ => deriv (circleMap 0 r) θ •
        (k (circleMap 0 r θ) / (id (circleMap 0 r θ) - ξ))) MeasureTheory.volume 0 (2 * π) := by
    intro r k hk hr hn
    have ck : Continuous fun θ => k (circleMap 0 r θ) :=
      hk.comp_continuous (continuous_circleMap _ _) fun θ => circleMap_mem_sphere _ hr.le θ
    have cd : Continuous fun θ => deriv (circleMap 0 r) θ := by
      simp only [deriv_circleMap]
      exact (continuous_circleMap _ _).mul continuous_const
    exact (cd.smul (ck.div ((continuous_circleMap _ _).sub continuous_const) hn)).intervalIntegrable
      _ _
  unfold CT circleIntegral
  rw [← intervalIntegral.integral_sub (hci _ h hh hsi hne') (hci _ g hg hs0 hne)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := η / d +
    M * (‖ξ‖ * (s - s⁻¹) / d ^ 2)) fun θ _ => ?_).trans (by
      rw [sub_zero, abs_of_pos Real.two_pi_pos])
  have e1 := hη _ (hm θ)
  rw [refl_circle_inv] at e1
  have e2 := hM _ (hm θ)
  have e3 := hd1 _ (hm θ)
  have e4 := hd2 _ (hm' θ)
  have hn1 := hne θ
  have hn2 := hne' θ
  have hz : ‖circleMap 0 s θ - circleMap 0 s⁻¹ θ‖ = s - s⁻¹ := by
    simp only [circleMap_zero]
    rw [← sub_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, ← ofReal_sub, norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hz' : ‖circleMap 0 s⁻¹ θ‖ ≤ 1 := by
    rw [norm_circleMap_zero, abs_of_pos hsi]; exact hsi1.le
  simp only [deriv_circleMap, id, smul_eq_mul]
  generalize circleMap 0 s θ = x at *
  generalize circleMap 0 s⁻¹ θ = y at *
  have hM0 : 0 ≤ M := (norm_nonneg _).trans e2
  have hη0 : 0 ≤ η := (norm_nonneg _).trans e1
  have key : y * I * (h y / (y - ξ)) - x * I * (g x / (x - ξ)) =
      I * (y * (h y - g x) / (y - ξ) + g x * (ξ * (x - y) / ((y - ξ) * (x - ξ)))) := by
    field_simp
    ring
  rw [key, norm_mul, norm_I, one_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, norm_mul]
    refine div_le_div₀ hη0 ?_ hd e4
    calc ‖y‖ * ‖h y - g x‖ ≤ 1 * η := mul_le_mul hz' e1 (norm_nonneg _) zero_le_one
      _ = η := one_mul _
  · rw [norm_mul, norm_div, norm_mul, norm_mul, hz]
    refine mul_le_mul e2 ?_ (div_nonneg (mul_nonneg (norm_nonneg _) (by linarith))
      (by positivity)) hM0
    refine div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (by linarith)) (by positivity) ?_
    rw [sq]
    exact mul_le_mul e4 e3 hd.le (norm_nonneg _)

/-- **The Cauchy integral over the two outer circles continues both functions.** -/
theorem refl_cauchy_glue {q T : ℝ} {g h : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Ann 1 q))
    (hh : DifferentiableOn ℂ h (Ann q⁻¹ 1)) (hM : ∃ s > 1, ∃ M, ∀ ζ ∈ Ann 1 s, ‖g ζ‖ ≤ M)
    (hl : ∀ ε > 0, ∃ s > 1, ∀ ζ ∈ Ann 1 s, ‖h (starRingEnd ℂ ζ)⁻¹ - g ζ‖ ≤ ε)
    (h1 : 1 < T) (h2 : T < q) {ξ : ℂ} (h3 : T⁻¹ < ‖ξ‖) (h4 : ‖ξ‖ < T) (h5 : ‖ξ‖ ≠ 1) :
    CT id g T ξ - CT id h T⁻¹ ξ = 2 * π * I * (if 1 < ‖ξ‖ then g ξ else h ξ) := by
  obtain ⟨s₁, hs₁, M, hM⟩ := hM
  have hT0 : 0 < T := by linarith
  have hq0 : 0 < q := by linarith
  have hqT : q⁻¹ < T⁻¹ := inv_strictAnti₀ hT0 h2
  have hT1 : T⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  set d := |‖ξ‖ - 1| / 2 with hd
  have hd0 : 0 < d := half_pos (abs_pos.2 (sub_ne_zero.2 h5))
  set D := CT id g T ξ - CT id h T⁻¹ ξ - 2 * π * I * (if 1 < ‖ξ‖ then g ξ else h ξ) with hD
  -- the difference is the difference of the two integrals near the unit circle
  have key : ∀ s, 1 < s → s < T → s < 1 + d → D = -(CT id h s⁻¹ ξ - CT id g s ξ) := by
    intro s hs hsT hsd
    have hs0 : 0 < s := by linarith
    have hi1 : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs
    have hi2 : 1 - d < s⁻¹ := by
      have : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0.ne'
      nlinarith
    have hi3 : T⁻¹ < s⁻¹ := inv_strictAnti₀ hs0 hsT
    rcases lt_or_gt_of_ne h5 with h | h
    · have hdv : d = (1 - ‖ξ‖) / 2 := by rw [hd, abs_of_neg (by linarith)]; ring
      have a1 := refl_cauchy_out zero_le_one hg hs hsT.le h2 (ξ := ξ) (Or.inl (by linarith))
      have a2 := refl_cauchy_in (inv_pos.2 hq0).le hh hqT hi1 h3 (by linarith)
      rw [hD, ite_eq_right (not_lt.2 h.le), a1]
      linear_combination a2
    · have hdv : d = (‖ξ‖ - 1) / 2 := by rw [hd, abs_of_pos (by linarith)]
      have a1 := refl_cauchy_in zero_le_one hg hs h2 (ξ := ξ) (by linarith) h4
      have a2 := refl_cauchy_out (inv_pos.2 hq0).le hh hqT hi3.le hi1 (ξ := ξ)
        (Or.inr (by linarith))
      rw [hD, ite_eq_left h, a2]
      linear_combination a1
  have hη : ∀ η > 0, ‖D‖ ≤ η / d * (2 * π) := by
    intro η hη
    obtain ⟨s₂, hs₂, hl⟩ := hl η hη
    have hlim : Tendsto (fun s : ℝ => (η / d + M * (‖ξ‖ * (s - s⁻¹) / d ^ 2)) * (2 * π)) (𝓝[>] 1)
        (𝓝 (η / d * (2 * π))) := by
      have : ContinuousAt (fun s : ℝ => (η / d + M * (‖ξ‖ * (s - s⁻¹) / d ^ 2)) * (2 * π)) 1 := by
        have : ContinuousAt (fun s : ℝ => s⁻¹) 1 := continuousAt_inv₀ one_ne_zero
        fun_prop
      have := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 1))
      simpa using this
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hs₁, Ioo_mem_nhdsGT hs₂, Ioo_mem_nhdsGT h1,
      Ioo_mem_nhdsGT (show (1 : ℝ) < 1 + d by linarith)] with s b1 b2 b3 b4
    have hs := b1.1
    have hs0 : 0 < s := by linarith
    have hi1 : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs
    have hi2 : 1 - d < s⁻¹ := by
      have : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0.ne'
      nlinarith [b4.2]
    have hi3 : T⁻¹ < s⁻¹ := inv_strictAnti₀ hs0 b3.2
    have hdist : ∀ (r : ℝ), |r - 1| ≤ d → ∀ ζ ∈ sphere (0 : ℂ) r, d ≤ ‖ζ - ξ‖ := by
      intro r hr ζ hζ
      rw [mem_sphere_zero_iff_norm] at hζ
      have c1 := abs_norm_sub_norm_le ζ ξ
      rw [hζ] at c1
      have c2 : |‖ξ‖ - 1| ≤ |r - ‖ξ‖| + |r - 1| := by
        have := abs_sub_le ‖ξ‖ r 1
        rwa [abs_sub_comm ‖ξ‖ r] at this
      have c3 : |‖ξ‖ - 1| = 2 * d := by rw [hd]; ring
      linarith
    rw [key s hs b3.2 b4.2, norm_neg]
    refine refl_diff_le hs hd0 (hg.continuousOn.mono (sphere_sub_ann hs (b3.2.trans h2)))
      (hh.continuousOn.mono fun ζ hζ => ?_) (fun ζ hζ => hM ζ ?_) (fun ζ hζ => hl ζ ?_)
      (hdist s ?_) (hdist s⁻¹ ?_)
    · rw [mem_sphere_zero_iff_norm] at hζ
      exact ⟨by rw [hζ]; exact hqT.trans hi3, by rwa [hζ]⟩
    · exact sphere_sub_ann hs b1.2 hζ
    · exact sphere_sub_ann hs b2.2 hζ
    · rw [abs_of_pos (by linarith)]; linarith [b4.2]
    · rw [abs_of_neg (by linarith)]; linarith
  have h0 : ‖D‖ ≤ 0 := by
    have hlim : Tendsto (fun η : ℝ => η / d * (2 * π)) (𝓝[>] 0) (𝓝 0) := by
      have : ContinuousAt (fun η : ℝ => η / d * (2 * π)) 0 := by fun_prop
      have := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    exact ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with η h using hη η h)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-- **Gluing across the unit circle.** -/
theorem refl_glue {q : ℝ} {g h : ℂ → ℂ} (hq : 1 < q) (hg : DifferentiableOn ℂ g (Ann 1 q))
    (hh : DifferentiableOn ℂ h (Ann q⁻¹ 1)) (hM : ∃ s > 1, ∃ M, ∀ ζ ∈ Ann 1 s, ‖g ζ‖ ≤ M)
    (hl : ∀ ε > 0, ∃ s > 1, ∀ ζ ∈ Ann 1 s, ‖h (starRingEnd ℂ ζ)⁻¹ - g ζ‖ ≤ ε) :
    ∃ v : ℂ → ℂ, DifferentiableOn ℂ v (Ann q⁻¹ q) ∧ EqOn v g (Ann 1 q) ∧ EqOn v h (Ann q⁻¹ 1) := by
  classical
  have hq0 : 0 < q := by linarith
  obtain ⟨T, h1, h2⟩ := exists_between hq
  have hT0 : 0 < T := by linarith
  have hT1 : T⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  have hqT : q⁻¹ < T⁻¹ := inv_strictAnti₀ hT0 h2
  let G : ℂ → ℂ := fun ξ => (2 * π * I)⁻¹ * (CT id g T ξ - CT id h T⁻¹ ξ)
  have hGd : ∀ ξ ∈ Ann T⁻¹ T, DifferentiableAt ℂ G ξ := by
    intro ξ hξ
    refine ((ct_diff hT0 continuousOn_id (hg.continuousOn.mono (sphere_sub_ann h1 h2)) ?_).sub
      (ct_diff (inv_pos.2 hT0) continuousOn_id (hh.continuousOn.mono fun ζ hζ => ?_) ?_)).const_mul _
    · rw [image_id, mem_sphere_zero_iff_norm]; exact hξ.2.ne
    · rw [mem_sphere_zero_iff_norm] at hζ
      exact ⟨by rwa [hζ], by rwa [hζ]⟩
    · rw [image_id, mem_sphere_zero_iff_norm]; exact hξ.1.ne'
  let v : ℂ → ℂ := fun ξ => if 1 < ‖ξ‖ then g ξ else if ‖ξ‖ < 1 then h ξ else G ξ
  have hvg : ∀ ξ, 1 < ‖ξ‖ → v ξ = g ξ := fun ξ h => ite_eq_left h
  have hvh : ∀ ξ, ‖ξ‖ < 1 → v ξ = h ξ := fun ξ h => by
    simp only [v]
    rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h]
  have hvG : ∀ ξ ∈ Ann T⁻¹ T, v ξ = G ξ := by
    intro ξ hξ
    by_cases h5 : ‖ξ‖ = 1
    · simp only [v]
      rw [ite_eq_right (by rw [h5]; exact lt_irrefl _), ite_eq_right (by rw [h5]; exact lt_irrefl _)]
    · have := refl_cauchy_glue hg hh hM hl h1 h2 hξ.1 hξ.2 h5
      simp only [G]
      rw [this, inv_mul_cancel_left₀ two_pi_I_ne_zero]
      rcases lt_or_gt_of_ne h5 with h | h
      · rw [hvh ξ h, ite_eq_right (not_lt.2 h.le)]
      · rw [hvg ξ h, ite_eq_left h]
  refine ⟨v, fun ξ hξ => DifferentiableAt.differentiableWithinAt ?_, fun ξ hξ => hvg ξ hξ.1,
    fun ξ hξ => hvh ξ hξ.2⟩
  rcases lt_trichotomy ‖ξ‖ 1 with h | h | h
  · have hU := (isOpen_ann q⁻¹ 1).mem_nhds (show ξ ∈ Ann q⁻¹ 1 from ⟨hξ.1, h⟩)
    refine (hh.differentiableAt hU).congr_of_eventuallyEq ?_
    filter_upwards [hU] with y hy using hvh y hy.2
  · have hm : ξ ∈ Ann T⁻¹ T := ⟨by rwa [h], by rwa [h]⟩
    refine (hGd ξ hm).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ann T⁻¹ T).mem_nhds hm] with y hy using hvG y hy
  · have hU := (isOpen_ann 1 q).mem_nhds (show ξ ∈ Ann 1 q from ⟨h, hξ.2⟩)
    refine (hg.differentiableAt hU).congr_of_eventuallyEq ?_
    filter_upwards [hU] with y hy using hvg y hy.1

end IGBlueprint.Lib.N30_1FinKoebe
