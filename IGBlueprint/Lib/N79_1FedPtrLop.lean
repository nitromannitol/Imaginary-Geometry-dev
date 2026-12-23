import IGBlueprint.Lib.N79_1FedPtrWnd
import IGBlueprint.Lib.N18_1FinSid
import InteractingSLE.Spec.Supplement.SBLemmaS2Wind

/-!
# A path across the disc, closed outside the disc

`Crs α`: a simple path in the closed unit disc from `-1` to `1` which may touch the circle. `rim α` is the path followed by an arc from `1` back to `-1` outside the
disc and above the real line. It is a simple loop. Near a point of the path on the lower half circle its winding number is not negative (`rim_nonneg`), it is positive
at points as near as one likes (`rim_pos`), and it is 0 outside the disc (`rim_out`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedPtr

open InteractingSLE.Orientation
open InteractingSLE.WangWu (crossRange semiArc)

/-- A simple path in the closed disc from `-1` to `1`. -/
structure Crs (α : ℝ → ℂ) : Prop where
  cont : ContinuousOn α (Icc 0 1)
  zero : α 0 = -1
  one : α 1 = 1
  inj : InjOn α (Icc 0 1)
  disc : crossRange α ⊆ closedBall 0 1
  up : ∃ u : ℂ, ‖u‖ = 1 ∧ 0 < u.im ∧ u ∉ crossRange α
  down : ∃ u : ℂ, ‖u‖ = 1 ∧ u.im < 0 ∧ u ∉ crossRange α
  side : ∀ w ∈ ball (0:ℂ) 1, w ∉ crossRange α → ∃ K : Set ℂ, IsPreconnected K ∧ w ∈ K ∧ K ⊆ ball 0 1 ∧ Disjoint K (crossRange α) ∧
    ∃ u ∈ closure K, ‖u‖ = 1 ∧ u ∉ crossRange α

/-- The arc outside the disc. -/
def far (t : ℝ) : ℂ := ((1 + Real.sin (π * t) : ℝ) : ℂ) * Complex.exp (((π * t : ℝ) : ℂ) * Complex.I)

theorem far_cont : Continuous far := by unfold far; fun_prop

theorem far_zero : far 0 = 1 := by simp [far]

theorem far_one : far 1 = -1 := by simp [far, Complex.exp_pi_mul_I]

theorem sin_nn {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ Real.sin (π * t) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1) (by nlinarith [Real.pi_pos, ht.2])

theorem sin_ps {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < Real.sin (π * t) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1) (by nlinarith [Real.pi_pos, ht.2])

theorem far_norm {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖far t‖ = 1 + Real.sin (π * t) := by
  rw [far, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [sin_nn ht])]

theorem far_im {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ (far t).im := by
  rw [far, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  exact mul_nonneg (by linarith [sin_nn ht]) (sin_nn ht)

theorem far_inj : InjOn far (Icc 0 1) := fun s hs t ht e => by
  have h1 : ‖far s‖ = ‖far t‖ := congrArg _ e
  rw [far_norm hs, far_norm ht] at h1
  have h2 : (1 + Real.sin (π * t)) ≠ 0 := by linarith [sin_nn ht]
  rw [far, far, h1] at e
  have h3 := congrArg Complex.re (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h2) e)
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at h3
  have hm : ∀ u ∈ Icc (0:ℝ) 1, π * u ∈ Icc 0 π := fun u hu => ⟨mul_nonneg Real.pi_pos.le hu.1, by nlinarith [Real.pi_pos, hu.2]⟩
  exact mul_left_cancel₀ Real.pi_pos.ne' (Real.injOn_cos (hm s hs) (hm t ht) h3)

/-- The path followed by the arc outside the disc. -/
def rim (α : ℝ → ℂ) (t : ℝ) : ℂ := if t ≤ 1 / 2 then α (2 * t) else far (2 * t - 1)

variable {α : ℝ → ℂ}

theorem rim_low {t : ℝ} (ht : t ≤ 1 / 2) : rim α t = α (2 * t) := by simp only [rim, ht, ↓reduceIte]

theorem rim_high {t : ℝ} (ht : 1 / 2 < t) : rim α t = far (2 * t - 1) := by simp only [rim, not_le.2 ht, ↓reduceIte]

theorem rim_ge (h : Crs α) {t : ℝ} (ht : 1 / 2 ≤ t) : rim α t = far (2 * t - 1) := by
  rcases ht.eq_or_lt with h1 | h1
  · rw [← h1, rim_low le_rfl]; norm_num [h.one, far_zero]
  · exact rim_high h1

theorem rim_cont (h : Crs α) : ContinuousOn (rim α) (Icc 0 1) := by
  have h1 : ContinuousOn (rim α) (Icc 0 (1 / 2)) := by
    refine ContinuousOn.congr (f := fun t => α (2 * t)) ?_ fun t ht => rim_low ht.2
    exact h.cont.comp (continuous_const.mul continuous_id).continuousOn fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2 : ContinuousOn (rim α) (Icc (1 / 2) 1) :=
    ContinuousOn.congr (f := fun t => far (2 * t - 1)) (far_cont.comp (by fun_prop)).continuousOn fun t ht => rim_ge h ht.1
  have := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at this

theorem rim_loop (h : Crs α) : rim α 0 = rim α 1 := by
  rw [rim_low (by norm_num), rim_high (by norm_num), mul_zero, h.zero, show (2:ℝ) * 1 - 1 = 1 by norm_num, far_one]

theorem mem_rng {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : α t ∈ crossRange α := ⟨t, ht, rfl⟩

theorem Crs.le (h : Crs α) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖α t‖ ≤ 1 := mem_closedBall_zero_iff.1 (h.disc (mem_rng ht))

theorem rim_inj (h : Crs α) : InjOn (rim α) (Ico 0 1) := by
  have key : ∀ s ∈ Ico (0:ℝ) 1, ∀ t ∈ Ico (0:ℝ) 1, s ≤ 1 / 2 → 1 / 2 < t → rim α s ≠ rim α t := fun s hs t ht h1 h2 e => by
    rw [rim_low h1, rim_high h2] at e
    have h3 := h.le (t := 2 * s) ⟨by linarith [hs.1], by linarith⟩
    rw [e, far_norm ⟨by linarith, by linarith [ht.2]⟩] at h3
    linarith [sin_ps (t := 2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩]
  intro s hs t ht e
  rcases le_or_gt s (1 / 2) with h1 | h1 <;> rcases le_or_gt t (1 / 2) with h2 | h2
  · rw [rim_low h1, rim_low h2] at e
    have := h.inj (x₁ := 2 * s) (x₂ := 2 * t) ⟨by linarith [hs.1], by linarith⟩ ⟨by linarith [ht.1], by linarith⟩ e
    linarith
  · exact absurd e (key s hs t ht h1 h2)
  · exact absurd e.symm (key t ht s hs h2 h1)
  · rw [rim_high h1, rim_high h2] at e
    have := far_inj (x₁ := 2 * s - 1) (x₂ := 2 * t - 1) ⟨by linarith, by linarith [hs.2]⟩ ⟨by linarith, by linarith [ht.2]⟩ e
    linarith

/-- In the disc the loop turns as the reference loop. -/
theorem rim_disc (h : Crs α) {w : ℂ} (hw : ‖w‖ < 1) (hn : w ∉ crossRange α) : windNum (rim α) w = windNum (crossLoop α) w := by
  have n1 : ∀ t ∈ Icc (0:ℝ) 1, rim α t ≠ w := fun t ht e => by
    rcases le_or_gt t (1 / 2) with h1 | h1
    · rw [rim_low h1] at e; exact hn (e ▸ mem_rng ⟨by linarith [ht.1], by linarith⟩)
    · rw [rim_high h1] at e
      have h2 : 2 * t - 1 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
      rw [← e, far_norm h2] at hw; linarith [sin_nn h2]
  have n2 : ∀ t ∈ Icc (0:ℝ) 1, crossLoop α t ≠ w := fun t ht e => by
    rcases image_crossLoop_subset h.one ⟨t, ht, rfl⟩ with h1 | h1
    · exact hn (e ▸ h1)
    · rw [e] at h1; exact hw.ne h1.1
  refine wind_ratio (rim_cont h) (continuousOn_crossLoop h.cont h.one) (rim_loop h) (crossLoop_loop h.zero h.one) n1 n2 fun t ht => ?_
  rcases le_or_gt t (1 / 2) with h1 | h1
  · rw [rim_low h1, crossLoop_of_le h1, div_self (sub_ne_zero.2 (by rw [← rim_low (α := α) h1]; exact n1 t ht))]; norm_num
  · have h2 : 2 * t - 1 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
    have h3 := n2 t ht
    rw [rim_high h1, crossLoop_of_ge h.one h1.le] at *
    set e := Complex.exp (((π * (2 * t - 1) : ℝ) : ℂ) * Complex.I) with he
    have hen : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have he0 : e ≠ 0 := fun h => by rw [h, norm_zero] at hen; exact zero_ne_one hen
    have h4 : e - w ≠ 0 := sub_ne_zero.2 h3
    have e1 : (far (2 * t - 1) - w) / (e - w) = 1 + ((Real.sin (π * (2 * t - 1)) : ℝ) : ℂ) * (e / (e - w)) := by
      rw [far, ← he]; field_simp; push_cast; ring
    have h5 : 0 ≤ (e / (e - w)).re := by
      rw [Complex.div_re, ← add_div]
      refine div_nonneg ?_ (Complex.normSq_nonneg _)
      have h6 : e.re * e.re + e.im * e.im = 1 := by rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hen]; norm_num
      have h7 : w.re * w.re + w.im * w.im ≤ 1 := by rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
      simp only [Complex.sub_re, Complex.sub_im]
      nlinarith [sq_nonneg (e.re - w.re), sq_nonneg (e.im - w.im)]
    rw [e1, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul]
    linarith [mul_nonneg (sin_nn h2) h5]

/-- The loop does not turn about points below the real line outside the disc. -/
theorem rim_out (h : Crs α) {w : ℂ} (hw : 1 ≤ ‖w‖) (hi : w.im < 0) : windNum (rim α) w = 0 := by
  by_cases hn : w ∈ rim α '' Icc 0 1
  · exact InteractingSLE.Theorem14.SB.windNum_eq_zero_of_mem_image hn
  have hw0 : 0 < ‖w‖ := by linarith
  refine windNum_eq_zero_of_isPreconnected (rim_cont h) (rim_loop h) (S := (fun ρ : ℝ => (ρ : ℂ) * w) '' Ici 1)
    (isPreconnected_Ici.image _ (by fun_prop)) (fun hb => ?_) (Set.disjoint_left.2 ?_) ⟨1, self_mem_Ici, by simp⟩
  · obtain ⟨M, hM⟩ := hb.exists_norm_le
    have := hM _ ⟨|M| + 1, by rw [mem_Ici]; linarith [abs_nonneg M], rfl⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at this
    nlinarith [le_abs_self M, abs_nonneg M]
  · rintro _ ⟨ρ, hρ, rfl⟩ ⟨t, ht, e⟩
    have hρ : (1:ℝ) ≤ ρ := hρ
    have e : rim α t = (ρ : ℂ) * w := e
    rcases le_or_gt t (1 / 2) with h1 | h1
    · have h2 := h.le (t := 2 * t) ⟨by linarith [ht.1], by linarith⟩
      rw [← rim_low (α := α) h1, e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at h2
      have h3 : ρ = 1 := by nlinarith
      rw [h3, Complex.ofReal_one, one_mul] at e
      exact hn ⟨t, ht, e⟩
    · have h2 := far_im (t := 2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
      rw [← rim_high (α := α) h1, e, Complex.im_ofReal_mul] at h2
      nlinarith

/-- The loop turns about no point below the real line outside the disc, and 0 or 1 times about the others off the path. -/
theorem rim_nonneg (h : Crs α) {w : ℂ} (hi : w.im < 0) : 0 ≤ windNum (rim α) w := by
  rcases le_or_gt 1 ‖w‖ with h1 | h1
  · exact (rim_out h h1 hi).ge
  by_cases hn : w ∈ crossRange α
  · obtain ⟨t, ht, e⟩ := hn
    refine (InteractingSLE.Theorem14.SB.windNum_eq_zero_of_mem_image ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩).ge
    rw [rim_low (by linarith [ht.2]), mul_div_cancel₀ _ (two_ne_zero), e]
  rw [rim_disc h h1 hn]
  obtain ⟨K, k1, k2, k3, k4, u, u1, u2, u3⟩ := h.side w (mem_ball_zero_iff.2 h1) hn
  rcases lt_trichotomy u.im 0 with h2 | h2 | h2
  · exact (N18_1Fin.wind_right h.cont h.zero h.one h.disc k1 k3 k4 u1 u2 h2 u3 k2).ge
  · exfalso
    have h3 : u = (u.re : ℂ) := Complex.ext rfl (by simp [h2])
    rw [h3, Complex.norm_real, Real.norm_eq_abs] at u2
    rcases eq_or_eq_neg_of_abs_eq u2 with h4 | h4
    · refine u3 ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩; rw [h.one, h3, h4, Complex.ofReal_one]
    · refine u3 ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩; rw [h.zero, h3, h4]; simp
  · rw [windNum_crossLoop_eq_one_of_mem_closure h.cont h.zero h.one h.disc k1 k3 k4 u1 u2 h2 u3 k2]; exact zero_le_one

/-- **Near each inner point of the path there are points about which the loop turns.** -/
theorem rim_pos (h : Crs α) {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) {r : ℝ} (hr : 0 < r) : ∃ w ∈ ball (α σ) r, windNum (rim α) w ≠ 0 := by
  obtain ⟨u, u1, u2, u3⟩ := h.up
  obtain ⟨d, hd, hdK⟩ := exists_ball_disjoint (isCompact_Icc.image_of_continuousOn h.cont).isClosed (w := u) u3
  have hu0 : u ≠ 0 := fun h => by rw [h, norm_zero] at u1; exact zero_ne_one u1
  have hcl : u ∈ closure (ball (0:ℂ) 1 ∩ ball u d) := by
    rw [inter_comm]
    refine isOpen_ball.inter_closure ⟨mem_ball_self hd, ?_⟩
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]; exact u1.le
  obtain ⟨w₀, hw₀⟩ := closure_nonempty_iff.1 ⟨u, hcl⟩
  have hdj : Disjoint (ball (0:ℂ) 1 ∩ ball u d) (crossRange α) := Set.disjoint_left.2 fun z hz h1 => by
    have := hdK z h1; have h2 := mem_ball_iff_norm.1 hz.2; linarith
  have h1 : windNum (rim α) w₀ = 1 := by
    rw [rim_disc h (mem_ball_zero_iff.1 hw₀.1) (Set.disjoint_left.1 hdj hw₀)]
    exact windNum_crossLoop_eq_one_of_mem_closure h.cont h.zero h.one h.disc (((convex_ball _ _).inter (convex_ball _ _)).isPreconnected) inter_subset_left hdj hcl
      u1 u2 u3 hw₀
  have h2 := InteractingSLE.Theorem14.SB.mem_closure_windNum_ne_zero (rim_cont h) (rim_loop h) (rim_inj h) (w₀ := w₀) (by rw [h1]; exact one_ne_zero) (t₀ := σ / 2)
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  rw [rim_low (by linarith [hσ.2]), mul_div_cancel₀ _ two_ne_zero] at h2
  obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.1 h2 r hr
  exact ⟨w, by rwa [mem_ball, dist_comm], hw⟩

end IGBlueprint.Lib.N79_1FedPtr
