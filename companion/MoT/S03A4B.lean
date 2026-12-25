import MoT.S03A3Def

/-!
# A4, part B: transported tests are bumps

`Nice Ψ z₀ ρ C`: `Ψ` is a holomorphic chart near `z₀` with all constants bounded by `C`. `push_bump`: a bump in the chart is carried
to a bump. `diff_bump`: "the transported test differs from the test at `f(z)` of radius `|f'(z)| ε` by `O(ε)` in this rescaled norm by
Taylor's formula": the difference is a bump of size `C² ε` and height `K/ε` (the tests themselves have height `ε⁻²`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace MoT.S03A4

open MoT.S03A3

structure Nice (Ψ : ℂ → ℂ) (z₀ : ℂ) (ρ C : ℝ) : Prop where
  pos : 0 < ρ
  one : 1 ≤ C
  diff : DifferentiableOn ℂ Ψ (ball z₀ ρ)
  lo : ∀ z ∈ ball z₀ ρ, ∀ w ∈ ball z₀ ρ, ‖z - w‖ ≤ C * ‖Ψ z - Ψ w‖
  up : ∀ z ∈ ball z₀ ρ, ∀ w ∈ ball z₀ ρ, ‖Ψ z - Ψ w‖ ≤ C * ‖z - w‖
  dlo : ∀ z ∈ ball z₀ ρ, 1 ≤ C * ‖deriv Ψ z‖
  dup : ∀ z ∈ ball z₀ ρ, ‖deriv Ψ z‖ ≤ C
  dlip : ∀ z ∈ ball z₀ ρ, ∀ w ∈ ball z₀ ρ, ‖deriv Ψ z - deriv Ψ w‖ ≤ C * ‖z - w‖

theorem Nice.mono {Ψ : ℂ → ℂ} {z₀ : ℂ} {ρ C ρ' : ℝ} (h : Nice Ψ z₀ ρ C) (h0 : 0 < ρ') (hle : ρ' ≤ ρ) : Nice Ψ z₀ ρ' C := by
  have hb : ball z₀ ρ' ⊆ ball z₀ ρ := ball_subset_ball hle
  exact ⟨h0, h.one, h.diff.mono hb, fun z hz w hw => h.lo z (hb hz) w (hb hw), fun z hz w hw => h.up z (hb hz) w (hb hw),
    fun z hz => h.dlo z (hb hz), fun z hz => h.dup z (hb hz), fun z hz w hw => h.dlip z (hb hz) w (hb hw)⟩

theorem exists_nice {Ψ : ℂ → ℂ} {z₀ : ℂ} (h : AnalyticAt ℂ Ψ z₀) (hd : deriv Ψ z₀ ≠ 0) : ∃ ρ C, Nice Ψ z₀ ρ C := by
  set a := deriv Ψ z₀ with ha
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 hd
  obtain ⟨s, hs, happ⟩ := h.hasStrictDerivAt.hasStrictFDerivAt.approximates_deriv_on_nhds
    (c := (‖a‖ / 2).toNNReal) (Or.inr (Real.toNNReal_pos.2 (half_pos ha0)))
  have hcc : ((‖a‖ / 2).toNNReal : ℝ) = ‖a‖ / 2 := Real.coe_toNNReal _ (half_pos ha0).le
  obtain ⟨K, t, ht, hK⟩ := (h.deriv.contDiffAt (n := 1)).exists_lipschitzOnWith
  have hc : ∀ᶠ z in 𝓝 z₀, ‖a‖ / 2 < ‖deriv Ψ z‖ ∧ ‖deriv Ψ z‖ < 2 * ‖a‖ :=
    h.deriv.continuousAt.norm.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hda : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ Ψ z := h.eventually_analyticAt.mono fun z hz => hz.differentiableAt
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_mem_set.2 hs).and
    ((eventually_mem_set.2 ht).and (hc.and hda)))
  have hap : ∀ z ∈ ball z₀ ρ, ∀ w ∈ ball z₀ ρ, ‖Ψ z - Ψ w - (z - w) * a‖ ≤ ‖a‖ / 2 * ‖z - w‖ := fun z hz w hw => by
    have := happ z (hb z hz).1 w (hb w hw).1
    rw [hcc] at this
    exact this
  set C : ℝ := 1 + 2 / ‖a‖ + 2 * ‖a‖ + K with hC
  have h2 : 0 < 2 / ‖a‖ := by positivity
  have hK0 : (0 : ℝ) ≤ K := K.2
  refine ⟨ρ, C, hρ, by linarith, fun z hz => (hb z hz).2.2.2.differentiableWithinAt, fun z hz w hw => ?_, fun z hz w hw => ?_,
    fun z hz => ?_, fun z hz => by linarith [(hb z hz).2.2.1.2], fun z hz w hw => ?_⟩
  · have h1 := hap z hz w hw
    have h3 : ‖(z - w) * a‖ - ‖Ψ z - Ψ w‖ ≤ ‖Ψ z - Ψ w - (z - w) * a‖ := by
      rw [norm_sub_rev (Ψ z - Ψ w)]; exact norm_sub_norm_le _ _
    rw [norm_mul] at h3
    have h4 : ‖a‖ / 2 * ‖z - w‖ ≤ ‖Ψ z - Ψ w‖ := by linarith
    calc ‖z - w‖ = 2 / ‖a‖ * (‖a‖ / 2 * ‖z - w‖) := by field_simp
      _ ≤ 2 / ‖a‖ * ‖Ψ z - Ψ w‖ := by gcongr
      _ ≤ _ := by gcongr; linarith
  · have h1 := hap z hz w hw
    have h3 : ‖Ψ z - Ψ w‖ ≤ ‖Ψ z - Ψ w - (z - w) * a‖ + ‖(z - w) * a‖ := by
      simpa using norm_add_le (Ψ z - Ψ w - (z - w) * a) ((z - w) * a)
    rw [norm_mul] at h3
    have : ‖Ψ z - Ψ w‖ ≤ 2 * ‖a‖ * ‖z - w‖ := by nlinarith [norm_nonneg (z - w)]
    exact this.trans (by gcongr; linarith)
  · have h1 := (hb z hz).2.2.1.1
    calc (1 : ℝ) = 2 / ‖a‖ * (‖a‖ / 2) := by field_simp
      _ ≤ C * ‖deriv Ψ z‖ := by gcongr; linarith
  · have := hK.dist_le_mul z (hb z hz).2.1 w (hb w hw).2.1
    rw [dist_eq_norm, dist_eq_norm] at this
    exact this.trans (by gcongr; linarith)

/-- It is enough to check the Lipschitz bound on the ball of twice the radius. -/
theorem bump_of_ball {d : ℂ → ℝ} {z : ℂ} {r A : ℝ} (hr : 0 < r) (hs : ∀ w, r < ‖w - z‖ → d w = 0) (hA : ∀ w, |d w| ≤ A)
    (hl : ∀ w ∈ ball z (2 * r), ∀ w' ∈ ball z (2 * r), |d w - d w'| ≤ A / r * ‖w - w'‖) : IsBump z r A d := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA z)
  have key : ∀ w w', w ∈ ball z (2 * r) → w' ∉ ball z (2 * r) → |d w - d w'| ≤ A / r * ‖w - w'‖ := fun w w' _ hw' => by
    rw [mem_ball_iff_norm, not_lt] at hw'
    rw [hs w' (by linarith), sub_zero]
    rcases lt_or_ge r ‖w - z‖ with h | h
    · rw [hs w h, abs_zero]; positivity
    · have h1 : r ≤ ‖w - w'‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub w' w z
        rw [norm_sub_rev w' w] at this; linarith
      calc |d w| ≤ A := hA w
        _ = A / r * r := by field_simp
        _ ≤ _ := by gcongr
  refine ⟨hs, hA, fun w w' => ?_⟩
  by_cases hw : w ∈ ball z (2 * r) <;> by_cases hw' : w' ∈ ball z (2 * r)
  · exact hl w hw w' hw'
  · exact key w w' hw hw'
  · rw [abs_sub_comm, norm_sub_rev]; exact key w' w hw' hw
  · rw [mem_ball_iff_norm, not_lt] at hw hw'
    rw [hs w (by linarith), hs w' (by linarith), sub_zero, abs_zero]; positivity

variable {Ψ : ℂ → ℂ} {z₀ : ℂ} {ρ C : ℝ}

theorem Nice.sq_diff (h : Nice Ψ z₀ ρ C) {z w : ℂ} (hz : z ∈ ball z₀ ρ) (hw : w ∈ ball z₀ ρ) :
    |‖deriv Ψ z‖ ^ 2 - ‖deriv Ψ w‖ ^ 2| ≤ 2 * C ^ 2 * ‖z - w‖ := by
  have hC := h.one
  have h1 : |‖deriv Ψ z‖ - ‖deriv Ψ w‖| ≤ C * ‖z - w‖ := (abs_norm_sub_norm_le _ _).trans (h.dlip z hz w hw)
  rw [show ‖deriv Ψ z‖ ^ 2 - ‖deriv Ψ w‖ ^ 2 = (‖deriv Ψ z‖ - ‖deriv Ψ w‖) * (‖deriv Ψ z‖ + ‖deriv Ψ w‖) by ring, abs_mul]
  have h2 : |‖deriv Ψ z‖ + ‖deriv Ψ w‖| ≤ 2 * C := by
    rw [abs_of_nonneg (by positivity)]; linarith [h.dup z hz, h.dup w hw]
  calc _ ≤ C * ‖z - w‖ * (2 * C) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem Nice.inv_sq (h : Nice Ψ z₀ ρ C) {z : ℂ} (hz : z ∈ ball z₀ ρ) : 0 < ‖deriv Ψ z‖ ∧ (‖deriv Ψ z‖ ^ 2)⁻¹ ≤ C ^ 2 := by
  have h1 := h.dlo z hz
  have hC := h.one
  have h0 : 0 < ‖deriv Ψ z‖ := by
    rcases (norm_nonneg (deriv Ψ z)).eq_or_lt with h2 | h2
    · rw [← h2, mul_zero] at h1; linarith
    · exact h2
  refine ⟨h0, inv_le_of_inv_le₀ (by positivity) ?_⟩
  rw [← inv_pow]
  exact pow_le_pow_left₀ (by positivity) ((inv_le_iff_one_le_mul₀' (by linarith)).2 h1) 2

/-- The image contains a ball. -/
theorem Nice.image (h : Nice Ψ z₀ ρ C) {w : ℂ} {r : ℝ} (hr : 0 < r) (hsub : closedBall w r ⊆ ball z₀ ρ) :
    ball (Ψ w) (r / C / 2) ⊆ Ψ '' ball z₀ ρ := by
  have hC0 : 0 < C := by linarith [h.one]
  have hw : w ∈ ball z₀ ρ := hsub (mem_closedBall_self hr.le)
  refine Subset.trans (DiffContOnCl.ball_subset_image_closedBall ((h.diff.mono hsub).diffContOnCl_ball subset_rfl) hr (fun x hx => ?_) ?_)
    (image_mono hsub)
  · rw [div_le_iff₀' hC0]
    have := h.lo x (hsub (sphere_subset_closedBall hx)) w hw
    rwa [mem_sphere_iff_norm.1 hx] at this
  · intro hev
    have h3 : ∀ᶠ x in 𝓝 w, x = w := by
      filter_upwards [hev, isOpen_ball.mem_nhds hw] with x hx hxB
      have := h.lo x hxB w hw
      rw [not_not.1 hx, sub_self, norm_zero, mul_zero] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    have h4 : ∀ᶠ x in 𝓝[≠] w, False := by
      filter_upwards [h3.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x h5 h6 using h6 h5
    exact h4.exists.elim fun _ h => h

/-- A bump `d` in the chart is carried to a bump `D`. -/
theorem push_bump (h : Nice Ψ z₀ ρ C) {z : ℂ} {r A : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hz : closedBall z (2 * r) ⊆ ball z₀ ρ)
    {d D : ℂ → ℝ} (hd : IsBump z r A d) (hD : ∀ w ∈ ball z₀ ρ, D (Ψ w) * ‖deriv Ψ w‖ ^ 2 = d w) (hD0 : ∀ w, w ∉ Ψ '' ball z₀ ρ → D w = 0) :
    IsBump (Ψ z) (C * r) (3 * C ^ 8 * A) D := by
  have hC := h.one
  have hC0 : 0 < C := by linarith
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hd.bdd z)
  have hzB : z ∈ ball z₀ ρ := hz (mem_closedBall_self (by positivity))
  have hDe : ∀ w ∈ ball z₀ ρ, D (Ψ w) = d w * (‖deriv Ψ w‖ ^ 2)⁻¹ := fun w hw => by
    have := (h.inv_sq hw).1
    rw [← hD w hw]; field_simp
  have hDb : ∀ w ∈ ball z₀ ρ, |D (Ψ w)| ≤ C ^ 2 * A := fun w hw => by
    rw [hDe w hw, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (‖deriv Ψ w‖ ^ 2)⁻¹), mul_comm]
    exact mul_le_mul (h.inv_sq hw).2 (hd.bdd w) (abs_nonneg _) (by positivity)
  have e1 : 3 * C ^ 8 * A / (C * r) = 3 * C ^ 7 * (A / r) := by field_simp
  have hp : ∀ n : ℕ, 1 ≤ C ^ n := fun n => one_le_pow₀ hC
  have hAr : 0 ≤ A / r := by positivity
  -- one point in the image, the other one not
  have key : ∀ w ∈ ball z₀ ρ, ∀ v, v ∉ Ψ '' ball z₀ ρ → |D (Ψ w)| ≤ 3 * C ^ 7 * (A / r) * ‖Ψ w - v‖ := fun w hw v hv => by
    rcases lt_or_ge r ‖w - z‖ with h1 | h1
    · rw [hDe w hw, hd.supp w h1, zero_mul, abs_zero]; positivity
    have hsub : closedBall w r ⊆ ball z₀ ρ := (closedBall_subset_closedBall' (by rw [dist_eq_norm]; linarith)).trans hz
    have h3 : r / C / 2 ≤ ‖Ψ w - v‖ := by
      by_contra hlt
      push Not at hlt
      exact hv (h.image hr hsub (by rw [mem_ball_iff_norm, norm_sub_rev]; exact hlt))
    calc |D (Ψ w)| ≤ C ^ 2 * A := hDb w hw
      _ = 2 * C ^ 3 * (A / r) * (r / C / 2) := by field_simp
      _ ≤ 3 * C ^ 7 * (A / r) * ‖Ψ w - v‖ := by
          have : C ^ 3 ≤ C ^ 7 := pow_le_pow_right₀ hC (by norm_num)
          gcongr
          norm_num
  refine ⟨fun w hw => ?_, fun w => ?_, fun v v' => ?_⟩
  · by_cases hwi : w ∈ Ψ '' ball z₀ ρ
    · obtain ⟨x, hx, rfl⟩ := hwi
      have h1 : r < ‖x - z‖ := by
        have := h.up x hx z hzB
        by_contra hle; push Not at hle
        exact absurd hw (not_lt.2 (this.trans (by gcongr)))
      rw [hDe x hx, hd.supp x h1, zero_mul]
    · exact hD0 w hwi
  · by_cases hwi : w ∈ Ψ '' ball z₀ ρ
    · obtain ⟨x, hx, rfl⟩ := hwi
      refine (hDb x hx).trans ?_
      have : C ^ 2 ≤ C ^ 8 := pow_le_pow_right₀ hC (by norm_num)
      nlinarith [hp 8]
    · rw [hD0 w hwi, abs_zero]; positivity
  · rw [e1]
    by_cases hv : v ∈ Ψ '' ball z₀ ρ <;> by_cases hv' : v' ∈ Ψ '' ball z₀ ρ
    · obtain ⟨x, hx, rfl⟩ := hv
      obtain ⟨y, hy, rfl⟩ := hv'
      obtain ⟨px, ix⟩ := h.inv_sq hx
      obtain ⟨py, iy⟩ := h.inv_sq hy
      have h1 : |(‖deriv Ψ x‖ ^ 2)⁻¹ - (‖deriv Ψ y‖ ^ 2)⁻¹| ≤ 2 * C ^ 6 * ‖x - y‖ := by
        rw [show (‖deriv Ψ x‖ ^ 2)⁻¹ - (‖deriv Ψ y‖ ^ 2)⁻¹ =
          (‖deriv Ψ y‖ ^ 2 - ‖deriv Ψ x‖ ^ 2) * ((‖deriv Ψ x‖ ^ 2)⁻¹ * (‖deriv Ψ y‖ ^ 2)⁻¹) by field_simp, abs_mul, abs_sub_comm,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (‖deriv Ψ x‖ ^ 2)⁻¹ * (‖deriv Ψ y‖ ^ 2)⁻¹)]
        calc _ ≤ 2 * C ^ 2 * ‖x - y‖ * (C ^ 2 * C ^ 2) :=
              mul_le_mul (h.sq_diff hx hy) (mul_le_mul ix iy (by positivity) (by positivity)) (by positivity) (by positivity)
          _ = _ := by ring
      rw [hDe x hx, hDe y hy, show d x * (‖deriv Ψ x‖ ^ 2)⁻¹ - d y * (‖deriv Ψ y‖ ^ 2)⁻¹ =
        (d x - d y) * (‖deriv Ψ x‖ ^ 2)⁻¹ + d y * ((‖deriv Ψ x‖ ^ 2)⁻¹ - (‖deriv Ψ y‖ ^ 2)⁻¹) by ring]
      have hAA : A ≤ A / r := by rw [le_div_iff₀ hr]; nlinarith
      calc _ ≤ |d x - d y| * (‖deriv Ψ x‖ ^ 2)⁻¹ + |d y| * |(‖deriv Ψ x‖ ^ 2)⁻¹ - (‖deriv Ψ y‖ ^ 2)⁻¹| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (‖deriv Ψ x‖ ^ 2)⁻¹)]
        _ ≤ A / r * ‖x - y‖ * C ^ 2 + A / r * (2 * C ^ 6 * ‖x - y‖) :=
            add_le_add (mul_le_mul (hd.lip x y) ix (by positivity) (by positivity))
              (mul_le_mul ((hd.bdd y).trans hAA) h1 (abs_nonneg _) hAr)
        _ ≤ 3 * C ^ 6 * (A / r) * ‖x - y‖ := by
            have : C ^ 2 ≤ C ^ 6 := pow_le_pow_right₀ hC (by norm_num)
            have h3 : 0 ≤ A / r * ‖x - y‖ := by positivity
            nlinarith
        _ ≤ 3 * C ^ 6 * (A / r) * (C * ‖Ψ x - Ψ y‖) := by gcongr; exact h.lo x hx y hy
        _ = _ := by ring
    · obtain ⟨x, hx, rfl⟩ := hv
      rw [hD0 v' hv', sub_zero]; exact key x hx v' hv'
    · obtain ⟨x, hx, rfl⟩ := hv'
      rw [hD0 v hv, zero_sub, abs_neg, norm_sub_rev]; exact key x hx v hv
    · rw [hD0 v hv, hD0 v' hv', sub_zero, abs_zero]; positivity

/-! ## The difference of the two tests -/

/-- Bounds for a smooth function with support in the unit disk. -/
structure Prof (φ : ℂ → ℝ) (P : ℝ) : Prop where
  one : 1 ≤ P
  supp : ∀ z, 1 ≤ ‖z‖ → φ z = 0
  bdd : ∀ z, |φ z| ≤ P
  lip : ∀ z w, |φ z - φ w| ≤ P * ‖z - w‖
  sec : ∀ z w η : ℂ, |(φ (z + η) - φ z) - (φ (w + η) - φ w)| ≤ P * ‖η‖ * ‖z - w‖

theorem exists_prof {φ : ℂ → ℝ} (h : ContDiff ℝ 2 φ) (hs : ∀ z, 1 ≤ ‖z‖ → φ z = 0) : ∃ P, Prof φ P := by
  have hc : HasCompactSupport φ := HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun z hz =>
    hs z (by rw [mem_closedBall_zero_iff, not_le] at hz; exact hz.le)
  have h1 : ContDiff ℝ 1 (fderiv ℝ φ) := h.fderiv_right (by norm_num)
  obtain ⟨P₀, h0⟩ := hc.exists_bound_of_continuous h.continuous
  obtain ⟨P₁, hP₁⟩ := h.lipschitzWith_of_hasCompactSupport hc (by norm_num)
  obtain ⟨P₂, hP₂⟩ := h1.lipschitzWith_of_hasCompactSupport (hc.fderiv ℝ) (by norm_num)
  have hP0 : 0 ≤ P₀ := (norm_nonneg _).trans (h0 0)
  have hP1 : (0 : ℝ) ≤ P₁ := P₁.2
  have hP2 : (0 : ℝ) ≤ P₂ := P₂.2
  have hd : Differentiable ℝ φ := h.differentiable (by norm_num)
  refine ⟨1 + P₀ + P₁ + P₂, by linarith, hs, fun z => (h0 z).trans (by linarith), fun z w => ?_, fun z w η => ?_⟩
  · have h2 := hP₁.dist_le_mul z w
    rw [Real.dist_eq, dist_eq_norm] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · have hg : ∀ x ∈ (univ : Set ℂ), HasFDerivWithinAt (fun x => φ (x + η) - φ x) (fderiv ℝ φ (x + η) - fderiv ℝ φ x) univ x := fun x _ =>
      (((hasFDerivAt_comp_add_right η).2 (hd (x + η)).hasFDerivAt).sub (hd x).hasFDerivAt).hasFDerivWithinAt
    have hb : ∀ x ∈ (univ : Set ℂ), ‖fderiv ℝ φ (x + η) - fderiv ℝ φ x‖ ≤ P₂ * ‖η‖ := fun x _ => by
      have h2 := hP₂.dist_le_mul (x + η) x
      rwa [dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at h2
    have h3 := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le hg hb (mem_univ w) (mem_univ z)
    rw [Real.norm_eq_abs] at h3
    refine h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _))
    linarith

/-- The size of the difference, from the size of its parts: height. -/
theorem core_bdd {φ : ℂ → ℝ} {P : ℝ} (hφ : Prof φ P) (hC : 1 ≤ C) {ε : ℝ} (hε : 0 < ε) {x y : ℂ} {k : ℝ}
    (hy : ‖y‖ ≤ 4 * C ^ 6 * ε) (hk : |1 - k| ≤ 4 * C ^ 6 * ε) :
    |(ε ^ 2)⁻¹ * ((φ (x + y) - φ x) + φ x * (1 - k))| ≤ 12 * P * C ^ 10 / ε := by
  have hP := hφ.one
  have h1 : |φ (x + y) - φ x| ≤ P * (4 * C ^ 6 * ε) := by
    refine (hφ.lip _ _).trans ?_
    rw [add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left hy (by linarith)
  have h2 : |φ x * (1 - k)| ≤ P * (4 * C ^ 6 * ε) := by
    rw [abs_mul]; exact mul_le_mul (hφ.bdd _) hk (abs_nonneg _) (by linarith)
  have h3 : 0 ≤ (ε ^ 2)⁻¹ := by positivity
  rw [abs_mul, abs_of_nonneg h3]
  calc _ ≤ (ε ^ 2)⁻¹ * (P * (4 * C ^ 6 * ε) + P * (4 * C ^ 6 * ε)) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2)) h3
    _ = 8 * P * C ^ 6 / ε := by field_simp; ring
    _ ≤ _ := by
        have h4 : C ^ 6 ≤ C ^ 10 := pow_le_pow_right₀ hC (by norm_num)
        have h5 : 0 ≤ C ^ 10 := by positivity
        refine div_le_div_of_nonneg_right ?_ hε.le
        calc 8 * P * C ^ 6 ≤ 8 * P * C ^ 10 := mul_le_mul_of_nonneg_left h4 (by linarith)
          _ ≤ 12 * P * C ^ 10 := by nlinarith

theorem pow_help (hC : 1 ≤ C) {ε P l : ℝ} (hε : 0 < ε) (hP : 1 ≤ P) (hl : 0 ≤ l) :
    P * (4 * C ^ 6 * ε) * (C ^ 2 / ε * l) + P * (2 * C ^ 4 * l) ≤ 6 * P * C ^ 8 * l := by
  have h4 : C ^ 4 ≤ C ^ 8 := pow_le_pow_right₀ hC (by norm_num)
  have h5 : 0 ≤ P * l := mul_nonneg (by linarith) hl
  have e : P * (4 * C ^ 6 * ε) * (C ^ 2 / ε * l) + P * (2 * C ^ 4 * l) = (4 * C ^ 8 + 2 * C ^ 4) * (P * l) := by field_simp
  rw [e]
  calc _ ≤ (6 * C ^ 8) * (P * l) := mul_le_mul_of_nonneg_right (by linarith) h5
    _ = _ := by ring

/-- Lipschitz bound of the first part. -/
theorem core_lip1 {φ : ℂ → ℝ} {P : ℝ} (hφ : Prof φ P) (hC : 1 ≤ C) {ε : ℝ} (hε : 0 < ε) {x x' y y' : ℂ} {l : ℝ} (hl : 0 ≤ l)
    (hx : ‖x - x'‖ ≤ C ^ 2 / ε * l) (hy : ‖y‖ ≤ 4 * C ^ 6 * ε) (hyy : ‖y - y'‖ ≤ 2 * C ^ 4 * l) :
    |(φ (x + y) - φ x) - (φ (x' + y') - φ x')| ≤ 6 * P * C ^ 8 * l := by
  have hP := hφ.one
  have e : (φ (x + y) - φ x) - (φ (x' + y') - φ x') = ((φ (x + y) - φ x) - (φ (x' + y) - φ x')) + (φ (x' + y) - φ (x' + y')) := by
    ring
  have h2 : |(φ (x + y) - φ x) - (φ (x' + y) - φ x')| ≤ P * (4 * C ^ 6 * ε) * (C ^ 2 / ε * l) :=
    (hφ.sec x x' y).trans (mul_le_mul (mul_le_mul_of_nonneg_left hy (by linarith)) hx (norm_nonneg _) (by positivity))
  have h3 : |φ (x' + y) - φ (x' + y')| ≤ P * (2 * C ^ 4 * l) := by
    refine (hφ.lip _ _).trans ?_
    rw [add_sub_add_left_eq_sub]
    exact mul_le_mul_of_nonneg_left hyy (by linarith)
  rw [e]
  exact ((abs_add_le _ _).trans (add_le_add h2 h3)).trans (pow_help hC hε hP hl)

/-- Lipschitz bound of the second part. -/
theorem core_lip2 {φ : ℂ → ℝ} {P : ℝ} (hφ : Prof φ P) (hC : 1 ≤ C) {ε : ℝ} (hε : 0 < ε) {x x' : ℂ} {k k' l : ℝ} (hl : 0 ≤ l)
    (hx : ‖x - x'‖ ≤ C ^ 2 / ε * l) (hk : |1 - k| ≤ 4 * C ^ 6 * ε) (hkk : |k - k'| ≤ 2 * C ^ 4 * l) :
    |φ x * (1 - k) - φ x' * (1 - k')| ≤ 6 * P * C ^ 8 * l := by
  have hP := hφ.one
  have e : φ x * (1 - k) - φ x' * (1 - k') = (φ x - φ x') * (1 - k) + φ x' * (k' - k) := by ring
  have h2 : |φ x - φ x'| ≤ P * (C ^ 2 / ε * l) := (hφ.lip _ _).trans (mul_le_mul_of_nonneg_left hx (by linarith))
  have h3 : |(φ x - φ x') * (1 - k)| ≤ P * (4 * C ^ 6 * ε) * (C ^ 2 / ε * l) := by
    rw [abs_mul]
    exact (mul_le_mul h2 hk (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h4 : |φ x' * (k' - k)| ≤ P * (2 * C ^ 4 * l) := by
    rw [abs_mul, abs_sub_comm k']
    exact mul_le_mul (hφ.bdd _) hkk (abs_nonneg _) (by linarith)
  rw [e]
  exact ((abs_add_le _ _).trans (add_le_add h3 h4)).trans (pow_help hC hε hP hl)

/-- The size of the difference, from the size of its parts. -/
theorem taylor_core {φ : ℂ → ℝ} {P : ℝ} (hφ : Prof φ P) (hC : 1 ≤ C) {ε : ℝ} (hε : 0 < ε) {N : Set ℂ} {p η : ℂ → ℂ} {k d : ℂ → ℝ}
    (hda : ∀ w ∈ N, d w = (ε ^ 2)⁻¹ * ((φ (p w + η w) - φ (p w)) + φ (p w) * (1 - k w)))
    (hpl : ∀ w ∈ N, ∀ w' ∈ N, ‖p w - p w'‖ ≤ C ^ 2 / ε * ‖w - w'‖)
    (hηl : ∀ w ∈ N, ∀ w' ∈ N, ‖η w - η w'‖ ≤ 2 * C ^ 4 * ‖w - w'‖) (hηb : ∀ w ∈ N, ‖η w‖ ≤ 4 * C ^ 6 * ε)
    (hkl : ∀ w ∈ N, ∀ w' ∈ N, |k w - k w'| ≤ 2 * C ^ 4 * ‖w - w'‖) (hkb : ∀ w ∈ N, |1 - k w| ≤ 4 * C ^ 6 * ε) :
    (∀ w ∈ N, |d w| ≤ 12 * P * C ^ 10 / ε) ∧
      ∀ w ∈ N, ∀ w' ∈ N, |d w - d w'| ≤ 12 * P * C ^ 10 / ε / (C ^ 2 * ε) * ‖w - w'‖ := by
  refine ⟨fun w hw => by rw [hda w hw]; exact core_bdd hφ hC hε (hηb w hw) (hkb w hw), fun w hw w' hw' => ?_⟩
  have h1 := core_lip1 hφ hC hε (norm_nonneg _) (hpl w hw w' hw') (hηb w hw) (hηl w hw w' hw')
  have h4 := core_lip2 hφ hC hε (norm_nonneg _) (hpl w hw w' hw') (hkb w hw) (hkl w hw w' hw')
  have h3 : 0 ≤ (ε ^ 2)⁻¹ := by positivity
  rw [hda w hw, hda w' hw', ← mul_sub, abs_mul, abs_of_nonneg h3, add_sub_add_comm]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h4)) h3).trans_eq ?_
  field_simp
  ring

/-- **Taylor's formula for the tests.** -/
theorem diff_bump (h : Nice Ψ z₀ ρ C) {φ : ℂ → ℝ} {P : ℝ} (hφ : Prof φ P) {z : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hz : ball z (2 * (C ^ 2 * ε)) ⊆ ball z₀ ρ) (hrot : ∀ u, φ (deriv Ψ z / ‖deriv Ψ z‖ * u) = φ u) {d : ℂ → ℝ}
    (hd : ∀ w ∈ ball z₀ ρ, d w = (ε ^ 2)⁻¹ * (φ ((w - z) / ε) - φ ((Ψ w - Ψ z) / (ε * ‖deriv Ψ z‖)) * (‖deriv Ψ w‖ ^ 2 / ‖deriv Ψ z‖ ^ 2)))
    (hd0 : ∀ w, w ∉ ball z₀ ρ → d w = 0) : IsBump z (C ^ 2 * ε) (12 * P * C ^ 10 / ε) d := by
  have hC := h.one
  have hP := hφ.one
  have hr : 0 < C ^ 2 * ε := by positivity
  have hzB : z ∈ ball z₀ ρ := hz (mem_ball_self (by positivity))
  set a := deriv Ψ z with ha
  obtain ⟨ha0, hai⟩ := h.inv_sq hzB
  rw [← ha] at ha0 hai
  have haC : ‖a‖⁻¹ ≤ C := (inv_le_iff_one_le_mul₀ ha0).2 (h.dlo z hzB)
  have hεa : (0 : ℝ) < ε * ‖a‖ := by positivity
  have hnn : ‖((ε * ‖a‖ : ℝ) : ℂ)‖ = ε * ‖a‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hεa.le]
  have hinv : (ε * ‖a‖)⁻¹ ≤ C / ε := by
    rw [mul_inv, div_eq_inv_mul]; gcongr
  -- the two arguments
  set p : ℂ → ℂ := fun w => (Ψ w - Ψ z) / ((ε * ‖a‖ : ℝ) : ℂ) with hp
  set η : ℂ → ℂ := fun w => (a * (w - z) - (Ψ w - Ψ z)) / ((ε * ‖a‖ : ℝ) : ℂ) with hη
  set k : ℂ → ℝ := fun w => ‖deriv Ψ w‖ ^ 2 / ‖a‖ ^ 2 with hk
  have hda : ∀ w ∈ ball z₀ ρ, d w = (ε ^ 2)⁻¹ * ((φ (p w + η w) - φ (p w)) + φ (p w) * (1 - k w)) := fun w hw => by
    rw [hd w hw]
    have e1 : φ ((w - z) / ε) = φ (p w + η w) := by
      rw [← hrot ((w - z) / ε)]
      congr 1
      simp only [hp, hη]
      have h1 : ((ε : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
      have h2 : ((‖a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
      push_cast
      field_simp
      ring
    rw [e1]
    simp only [hp, hk]
    push_cast
    ring
  have hpl : ∀ w ∈ ball z₀ ρ, ∀ w' ∈ ball z₀ ρ, ‖p w - p w'‖ ≤ C ^ 2 / ε * ‖w - w'‖ := fun w hw w' hw' => by
    simp only [hp]
    rw [← sub_div, sub_sub_sub_cancel_right, norm_div, hnn, div_eq_inv_mul]
    calc _ ≤ C / ε * (C * ‖w - w'‖) := mul_le_mul hinv (h.up w hw w' hw') (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hoff : ∀ w ∈ ball z₀ ρ, C ^ 2 * ε < ‖w - z‖ → d w = 0 := fun w hw hlt => by
    have h1 : 1 ≤ ‖(w - z) / ε‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le, le_div_iff₀ hε, one_mul]
      nlinarith [one_le_pow₀ hC (n := 2)]
    have h2 : 1 ≤ ‖(Ψ w - Ψ z) / (ε * ‖a‖)‖ := by
      rw [← Complex.ofReal_mul, norm_div, hnn, le_div_iff₀ hεa, one_mul]
      have h3 := h.lo w hw z hzB
      have h4 : C * (C * ε) < C * ‖Ψ w - Ψ z‖ := by nlinarith
      have h5 := lt_of_mul_lt_mul_left h4 (by linarith)
      nlinarith [h.dup z hzB]
    rw [hd w hw, hφ.supp _ h1, hφ.supp _ h2]; ring
  -- bounds on the double ball
  have hηl : ∀ w ∈ ball z (2 * (C ^ 2 * ε)), ∀ w' ∈ ball z (2 * (C ^ 2 * ε)), ‖η w - η w'‖ ≤ 2 * C ^ 4 * ‖w - w'‖ := fun w hw w' hw' => by
    have h1 : ‖(Ψ w - a * w) - (Ψ w' - a * w')‖ ≤ C * (2 * (C ^ 2 * ε)) * ‖w - w'‖ := by
      refine (convex_ball z (2 * (C ^ 2 * ε))).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => Ψ x - a * x)
        (f' := fun x => deriv Ψ x - a * 1) (fun x hx => ?_) (fun x hx => ?_) hw' hw
      · have h2 := (h.diff.differentiableAt (isOpen_ball.mem_nhds (hz hx))).hasDerivAt
        exact (h2.sub ((hasDerivAt_id x).const_mul a)).hasDerivWithinAt
      · rw [mul_one]
        refine (h.dlip x (hz hx) z hzB).trans ?_
        have := mem_ball_iff_norm.1 hx
        gcongr
    simp only [hη]
    rw [← sub_div, norm_div, hnn, div_eq_inv_mul, show
      a * (w - z) - (Ψ w - Ψ z) - (a * (w' - z) - (Ψ w' - Ψ z)) = -((Ψ w - a * w) - (Ψ w' - a * w')) by ring, norm_neg]
    calc _ ≤ C / ε * (C * (2 * (C ^ 2 * ε)) * ‖w - w'‖) := mul_le_mul hinv h1 (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hηz : η z = 0 := by simp [hη]
  have hηb : ∀ w ∈ ball z (2 * (C ^ 2 * ε)), ‖η w‖ ≤ 4 * C ^ 6 * ε := fun w hw => by
    have h1 := hηl w hw z (mem_ball_self (by positivity))
    rw [hηz, sub_zero] at h1
    have h2 := (mem_ball_iff_norm.1 hw).le
    calc _ ≤ 2 * C ^ 4 * (2 * (C ^ 2 * ε)) := h1.trans (by gcongr)
      _ = _ := by ring
  have hkl : ∀ w ∈ ball z₀ ρ, ∀ w' ∈ ball z₀ ρ, |k w - k w'| ≤ 2 * C ^ 4 * ‖w - w'‖ := fun w hw w' hw' => by
    simp only [hk]
    rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < ‖a‖ ^ 2), div_eq_inv_mul]
    calc _ ≤ C ^ 2 * (2 * C ^ 2 * ‖w - w'‖) := mul_le_mul hai (h.sq_diff hw hw') (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hkz : k z = 1 := div_self (by positivity)
  have hkb : ∀ w ∈ ball z (2 * (C ^ 2 * ε)), |1 - k w| ≤ 4 * C ^ 6 * ε := fun w hw => by
    have h1 := hkl w (hz hw) z hzB
    rw [hkz, abs_sub_comm] at h1
    have h2 := (mem_ball_iff_norm.1 hw).le
    calc _ ≤ 2 * C ^ 4 * (2 * (C ^ 2 * ε)) := h1.trans (by gcongr)
      _ = _ := by ring
  obtain ⟨hbd, hlp⟩ := taylor_core hφ hC hε (fun w hw => hda w (hz hw)) (fun w hw w' hw' => hpl w (hz hw) w' (hz hw')) hηl hηb
    (fun w hw w' hw' => hkl w (hz hw) w' (hz hw')) hkb
  refine bump_of_ball hr (fun w hw => ?_) (fun w => ?_) fun w hw w' hw' => ?_
  · by_cases hwB : w ∈ ball z₀ ρ
    · exact hoff w hwB hw
    · exact hd0 w hwB
  · by_cases hw : w ∈ ball z (2 * (C ^ 2 * ε))
    · exact hbd w hw
    · rw [mem_ball_iff_norm, not_lt] at hw
      have h1 : d w = 0 := by
        by_cases hwB : w ∈ ball z₀ ρ
        · exact hoff w hwB (by linarith)
        · exact hd0 w hwB
      rw [h1, abs_zero]; positivity
  · exact hlp w hw w' hw'

end MoT.S03A4
