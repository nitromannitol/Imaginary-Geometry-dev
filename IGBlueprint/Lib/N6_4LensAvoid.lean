import IGBlueprint.Lib.N6_4LensArg

/-! Node 6.4, the auxiliary chart avoids a compact set. A compact subset of the
closed half-plane missing the closed positive ray has arguments bounded below.
The outer Möbius map moves bounded points by at most a multiple of `ρ`, so for
small `ρ` and `γ` the chart image, inside the image of the sector of angle `πγ`,
misses the compact set. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric QuantumZipper.CA
open scoped Real

namespace IGBlueprint.Lib.N6_4

open IGBlueprint IGBlueprint.Lib

/-- The argument is continuous on the closed half-plane without `0`. -/
theorem continuousOn_arg_Hbar : ContinuousOn arg {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := by
  intro z hz
  by_cases h : z ∈ slitPlane
  · exact (continuousAt_arg h).continuousWithinAt
  · rw [mem_slitPlane_iff] at h
    push Not at h
    have hre : z.re < 0 := by
      refine lt_of_le_of_ne h.1 fun e => hz.2 ?_
      exact Complex.ext (by simpa using e) (by simpa using h.2)
    exact (continuousWithinAt_arg_of_re_neg_of_im_zero hre h.2).mono fun w hw => hw.1

/-- The inverse of the outer Möbius map. -/
def M2i (ρ : ℝ) (w : ℂ) : ℂ := (w + ρ) / (1 + ρ * w)

theorem M2i_M2 {ρ : ℝ} (hρ : ρ ^ 2 < 1) {u : ℂ} (hu : ((-ρ : ℝ) : ℂ) * u + ((1 : ℝ) : ℂ) ≠ 0) :
    M2i ρ (M2 ρ u) = u := by
  have hu' : 1 - (ρ : ℂ) * u ≠ 0 := by
    intro h
    apply hu
    push_cast
    linear_combination h
  have hρc : (1 : ℂ) - (ρ : ℂ) ^ 2 ≠ 0 := by
    have e : (1 : ℂ) - (ρ : ℂ) ^ 2 = ((1 - ρ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    exact Complex.ofReal_ne_zero.2 (sub_pos.2 hρ).ne'
  have hM : M2 ρ u = (u - ρ) / (1 - ρ * u) := by
    unfold M2 realMobius
    congr 1
    · push_cast; ring
    · push_cast; ring
  rw [hM]
  unfold M2i
  have hX : (u - ρ) / (1 - ρ * u) * (1 - ρ * u) = u - ρ := div_mul_cancel₀ _ hu'
  have h1 : (u - ρ) / (1 - ρ * u) + ρ = u * (1 - ρ ^ 2) / (1 - ρ * u) := by
    rw [eq_div_iff hu']
    linear_combination hX
  have h2 : 1 + ρ * ((u - ρ) / (1 - ρ * u)) = (1 - ρ ^ 2) / (1 - ρ * u) := by
    field_simp
    ring
  rw [h1, h2, div_div_div_cancel_right₀ hu', mul_div_assoc, div_self hρc, mul_one]

theorem norm_M2i_sub_le {ρ R : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ * R ≤ 1 / 2) {w : ℂ} (hw : ‖w‖ ≤ R) :
    ‖M2i ρ w - w‖ ≤ 2 * ρ * (1 + R ^ 2) := by
  have hR : 0 ≤ R := (norm_nonneg w).trans hw
  have hden : 1 / 2 ≤ ‖1 + (ρ : ℂ) * w‖ := by
    have h1 : ‖(ρ : ℂ) * w‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]
      calc ρ * ‖w‖ ≤ ρ * R := mul_le_mul_of_nonneg_left hw hρ
        _ ≤ 1 / 2 := hρR
    have h2 := norm_sub_norm_le (1 : ℂ) (-((ρ : ℂ) * w))
    rw [norm_one, norm_neg, sub_neg_eq_add] at h2
    linarith
  have hd0 : 1 + (ρ : ℂ) * w ≠ 0 := fun h => by rw [h, norm_zero] at hden; linarith
  have e : M2i ρ w - w = ρ * (1 - w ^ 2) / (1 + ρ * w) := by
    unfold M2i
    rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]
    ring
  rw [e, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ,
    div_le_iff₀ (by linarith)]
  have h3 : ‖(1 : ℂ) - w ^ 2‖ ≤ 1 + R ^ 2 := by
    calc ‖(1 : ℂ) - w ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖w ^ 2‖ := norm_sub_le _ _
      _ = 1 + ‖w‖ ^ 2 := by rw [norm_one, norm_pow]
      _ ≤ 1 + R ^ 2 := by gcongr
  calc ρ * ‖(1 : ℂ) - w ^ 2‖ ≤ ρ * (1 + R ^ 2) := mul_le_mul_of_nonneg_left h3 hρ
    _ = 2 * ρ * (1 + R ^ 2) * (1 / 2) := by ring
    _ ≤ 2 * ρ * (1 + R ^ 2) * ‖1 + (ρ : ℂ) * w‖ :=
        mul_le_mul_of_nonneg_left hden (by positivity)

theorem im_M2i_nonneg {ρ : ℝ} (hρ : ρ ^ 2 < 1) {w : ℂ} (hw : 0 ≤ w.im) : 0 ≤ (M2i ρ w).im := by
  have e : M2i ρ w = realMobius 1 ρ ρ 1 w := by
    unfold M2i realMobius
    congr 1
    · push_cast; ring
    · push_cast; ring
  rw [e, realMobius_im]
  exact div_nonneg (mul_nonneg (by nlinarith) hw) (Complex.normSq_nonneg _)

/-- The argument of the sector value of the chart. -/
theorem arg_pwG_le {ρ γ : ℝ} (hL : LensOK ρ γ) {t : ℂ}
    (ht : t ∈ QuantumZipper.H ∪ Complex.ofReal '' lensI ρ γ) :
    pw γ (Gm ρ γ t) ≠ 0 ∧ arg (pw γ (Gm ρ γ t)) ≤ π * γ := by
  rcases ht with ht | ⟨x, hx, rfl⟩
  · have hG := Gm_mem_H hL ht
    refine ⟨ne_zero_of_mem_H (pwG_mem_H hL ht), ?_⟩
    rw [arg_pw (ne_zero_of_mem_H hG) hL.γpos hL.γlt.le (arg_pos_of_mem_H hG).le]
    nlinarith [Complex.arg_le_pi (Gm ρ γ t), hL.γpos]
  · rw [Gm_ofReal, pw_ofReal (Gr_pos hL hx).le]
    have hp : 0 < Gr ρ γ x ^ γ := Real.rpow_pos_of_pos (Gr_pos hL hx) _
    refine ⟨by exact_mod_cast hp.ne', ?_⟩
    rw [Complex.arg_ofReal_of_nonneg hp.le]
    exact mul_nonneg Real.pi_pos.le hL.γpos.le

theorem M2_den_of_dom {ρ γ : ℝ} (hL : LensOK ρ γ) {t : ℂ}
    (ht : t ∈ QuantumZipper.H ∪ Complex.ofReal '' lensI ρ γ) :
    ((-ρ : ℝ) : ℂ) * pw γ (Gm ρ γ t) + ((1 : ℝ) : ℂ) ≠ 0 := by
  rcases ht with ht | ⟨x, hx, rfl⟩
  · exact realMobius_denom_ne_zero (detM hL) (pwG_mem_H hL ht)
  · exact M2_den_ne_zero hL hx

/-- **The auxiliary chart avoids a compact set** of the closed half-plane
missing the closed positive ray, for suitable small parameters. -/
theorem exists_lens_avoid {K : Set ℂ} (hK : IsCompact K) (hKH : ∀ w ∈ K, 0 ≤ w.im)
    (hK0 : ∀ x : ℝ, 0 ≤ x → (x : ℂ) ∉ K) {ρ0 : ℝ} (hρ0 : 0 < ρ0) :
    ∃ ρ γ : ℝ, LensOK ρ γ ∧ ρ < ρ0 ∧
      ∀ t ∈ QuantumZipper.H ∪ Complex.ofReal '' lensI ρ γ, lensF ρ γ t ∉ K := by
  rcases K.eq_empty_or_nonempty with hE | hne
  · refine ⟨min (ρ0 / 2) (1 / 2), 1 / 2, ⟨by positivity, by
      linarith [min_le_right (ρ0 / 2) (1 / 2)], by norm_num, by norm_num⟩,
      by linarith [min_le_left (ρ0 / 2) (1 / 2)], fun t _ h => ?_⟩
    rw [hE] at h
    exact h
  have hK0' : ∀ w ∈ K, w ≠ 0 := fun w hw h => hK0 0 le_rfl (by rw [h] at hw; exact_mod_cast hw)
  have hKs : K ⊆ {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := fun w hw => ⟨hKH w hw, hK0' w hw⟩
  -- the least argument
  obtain ⟨w₀, hw₀, hmin⟩ := hK.exists_isMinOn hne (continuousOn_arg_Hbar.mono hKs)
  have hα : 0 < arg w₀ := by
    refine lt_of_le_of_ne (arg_nonneg_of_Hbar (hKH w₀ hw₀)) fun h => ?_
    obtain ⟨hre, him⟩ := Complex.arg_eq_zero_iff.1 h.symm
    apply hK0 w₀.re hre
    have : (w₀.re : ℂ) = w₀ := Complex.ext (by simp) (by simp [him])
    rw [this]
    exact hw₀
  set α := arg w₀ with hαdef
  -- the least and largest norms
  obtain ⟨w₁, hw₁, hmin1⟩ := hK.exists_isMinOn hne continuous_norm.continuousOn
  obtain ⟨w₂, hw₂, hmax2⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  set r0 := ‖w₁‖
  set R := ‖w₂‖
  have hr0 : 0 < r0 := norm_pos_iff.2 (hK0' w₁ hw₁)
  have hr0R : r0 ≤ R := hmin1 hw₂
  -- uniform continuity of the argument on a closed annulus of the closed half-plane
  set K' : Set ℂ := {z : ℂ | 0 ≤ z.im} ∩ (closedBall 0 (2 * R) ∩ {z | r0 / 2 ≤ ‖z‖})
  have hK'c : IsCompact K' := by
    have h1 : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
    have h2 : IsClosed {z : ℂ | r0 / 2 ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
    exact ((isCompact_closedBall (0 : ℂ) (2 * R)).inter_right h2).inter_left h1
  have hK's : K' ⊆ {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := fun z hz =>
    ⟨hz.1, fun h => by
      have := hz.2.2
      rw [mem_setOf_eq, h, norm_zero] at this
      linarith⟩
  have huc := hK'c.uniformContinuousOn_of_continuous (continuousOn_arg_Hbar.mono hK's)
  obtain ⟨ε, hε, hεu⟩ := Metric.uniformContinuousOn_iff.1 huc (α / 2) (by linarith)
  -- the parameters
  set ρ : ℝ := min (min (ρ0 / 2) (1 / 2)) (min (1 / (2 * (R + 1))) (min (ε / 2) (r0 / 2)) / (2 * (1 + R ^ 2)))
    with hρdef
  have hR0 : 0 < R := hr0.trans_le hr0R
  have hpos1 : 0 < min (1 / (2 * (R + 1))) (min (ε / 2) (r0 / 2)) :=
    lt_min (by positivity) (lt_min (half_pos hε) (by positivity))
  have hρpos : 0 < ρ := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  have hρ1 : ρ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ0' : ρ < ρ0 := by
    have : ρ ≤ ρ0 / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hρc : ρ * (2 * (1 + R ^ 2)) ≤ min (1 / (2 * (R + 1))) (min (ε / 2) (r0 / 2)) := by
    have h := min_le_right (min (ρ0 / 2) (1 / 2))
      (min (1 / (2 * (R + 1))) (min (ε / 2) (r0 / 2)) / (2 * (1 + R ^ 2)))
    rw [← hρdef] at h
    rwa [le_div_iff₀ (by positivity)] at h
  have hρR : ρ * R ≤ 1 / 2 := by
    have h1 : ρ * (2 * (1 + R ^ 2)) ≤ 1 / (2 * (R + 1)) := hρc.trans (min_le_left _ _)
    have h2 : ρ ≤ ρ * (2 * (1 + R ^ 2)) := by nlinarith [mul_nonneg hρpos.le (sq_nonneg R)]
    have h3 : ρ * (2 * (R + 1)) ≤ 1 :=
      (le_div_iff₀ (show (0 : ℝ) < 2 * (R + 1) by positivity)).1 (h2.trans h1)
    nlinarith [hρpos]
  have hclose : 2 * ρ * (1 + R ^ 2) < ε := by
    have := hρc.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hclose' : 2 * ρ * (1 + R ^ 2) ≤ r0 / 2 := by
    have := hρc.trans ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith
  set γ : ℝ := α / (4 * π) with hγdef
  have hγpos : 0 < γ := div_pos hα (by positivity)
  have hγ1 : γ < 1 := by
    rw [hγdef, div_lt_one (by positivity)]
    linarith [Complex.arg_le_pi w₀, Real.pi_pos]
  have hL : LensOK ρ γ := ⟨hρpos, by linarith, hγpos, hγ1⟩
  refine ⟨ρ, γ, hL, hρ0', fun t ht hKt => ?_⟩
  obtain ⟨hu0, hua⟩ := arg_pwG_le hL ht
  set u := pw γ (Gm ρ γ t)
  set w := lensF ρ γ t with hwdef
  have hwu : M2i ρ w = u := M2i_M2 (by nlinarith) (M2_den_of_dom hL ht)
  have hwR : ‖w‖ ≤ R := hmax2 hKt
  have hwr : r0 ≤ ‖w‖ := hmin1 hKt
  have hd := norm_M2i_sub_le hρpos.le hρR hwR
  rw [hwu] at hd
  have hwK' : w ∈ K' := ⟨hKH w hKt, by
    rw [mem_closedBall, dist_zero_right]; linarith, by
    show r0 / 2 ≤ ‖w‖; linarith⟩
  have huK' : u ∈ K' := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← hwu]
      exact im_M2i_nonneg (by nlinarith) (hKH w hKt)
    · rw [mem_closedBall, dist_zero_right]
      have := norm_le_norm_add_norm_sub' u w
      linarith
    · show r0 / 2 ≤ ‖u‖
      have := norm_sub_norm_le w u
      have := norm_sub_rev u w
      linarith
  have hdist : dist u w < ε := by
    rw [dist_eq_norm]
    linarith
  have harg := hεu u huK' w hwK' hdist
  rw [Real.dist_eq] at harg
  have hwa : α ≤ arg w := hmin hKt
  have h1 := (abs_lt.1 harg).1
  have h2 : arg u ≤ π * γ := hua
  have h3 : π * γ = α / 4 := by
    rw [hγdef]
    field_simp
  linarith

end IGBlueprint.Lib.N6_4
