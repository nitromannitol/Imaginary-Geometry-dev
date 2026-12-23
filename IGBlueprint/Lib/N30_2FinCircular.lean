import IGBlueprint.Lib.N30_2FinCharts
import IGBlueprint.S30AccessData

/-! Half-disc coordinates at every boundary point of a circular domain (Lib for node 30.2). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N30_2Fin

/-- A conformal coordinate straightening an open set at the boundary point `x`. -/
structure Straight (O : Set ℂ) (x : ℂ) where
  G : ℂ → ℂ
  E : ℂ → ℂ
  r : ℝ
  pos : 0 < r
  diff : DifferentiableOn ℂ G (ball 0 r)
  inj : InjOn G (ball 0 r)
  zero : G 0 = x
  side : ∀ w ∈ ball (0:ℂ) r, (G w ∈ O ↔ 0 < w.im)
  contE : ContinuousAt E x
  zeroE : E x = 0
  back : ∀ᶠ y in 𝓝 x, G (E y) = y

theorem cay_neg {w : ℂ} (h : ‖w‖ < 1) : cay (-w) = (cay w)⁻¹ := by
  have h1 : 1 - Complex.I * w ≠ 0 := fun he => by
    have : Complex.I * w = 1 := by linear_combination -he
    have := congrArg norm this
    rw [norm_mul, Complex.norm_I, one_mul, norm_one] at this
    linarith
  unfold cay
  rw [inv_div]
  congr 1 <;> ring

theorem cay_den_ball {w : ℂ} (h : ‖w‖ < 1) : 1 - Complex.I * w ≠ 0 := fun he => by
  have : Complex.I * w = 1 := by linear_combination -he
  have := congrArg norm this
  rw [norm_mul, Complex.norm_I, one_mul, norm_one] at this
  linarith

theorem cay_ne_zero {w : ℂ} (h : ‖w‖ < 1) : cay w ≠ 0 := by
  have h2 : 1 + Complex.I * w ≠ 0 := by
    have := cay_den_ball (w := -w) (by rwa [norm_neg])
    simpa using this
  exact div_ne_zero h2 (cay_den_ball h)

theorem cay_ne_ball {w : ℂ} (h : ‖w‖ < 1) : 1 + cay w ≠ 0 := by
  have h1 := cay_den_ball h
  have : 1 + cay w = 2 / (1 - Complex.I * w) := by unfold cay; field_simp; ring
  rw [this]
  exact div_ne_zero two_ne_zero h1

theorem cayInv_cay_ball {w : ℂ} (hw : ‖w‖ < 1) : cayInv (cay w) = w := by
  have h := cay_den_ball hw
  have h1 : 1 + cay w = 2 / (1 - Complex.I * w) := by unfold cay; field_simp; ring
  have h2 : 1 - cay w = -2 * Complex.I * w / (1 - Complex.I * w) := by unfold cay; field_simp; ring
  rw [cayInv, h1, h2]
  field_simp
  rw [Complex.I_sq]; ring

theorem norm_cay_lt_iff {w : ℂ} (h : ‖w‖ < 1) : ‖cay w‖ < 1 ↔ 0 < w.im := by
  refine ⟨fun hc => ?_, norm_cay_lt⟩
  by_contra hcon
  rcases (not_lt.1 hcon).lt_or_eq with him | him
  · have h1 := norm_cay_lt (w := -w) (by simpa using him)
    rw [cay_neg h, norm_inv] at h1
    exact lt_asymm hc ((inv_lt_one₀ (norm_pos_iff.2 (cay_ne_zero h))).1 h1)
  · have : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [him])
    rw [this, norm_cay_real] at hc
    exact lt_irrefl _ hc

theorem differentiableAt_cay_ball {w : ℂ} (h : ‖w‖ < 1) : DifferentiableAt ℂ cay w := by
  unfold cay
  exact ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)).div
    ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)) (cay_den_ball h)

theorem continuousAt_cayInv_one : ContinuousAt cayInv 1 := by
  unfold cayInv
  exact (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
    (continuousAt_const.add continuousAt_id) (by norm_num)

/-- The inside of a circle, locally. -/
theorem straight_inside {O : Set ℂ} {x : ℂ} (hx : ‖x‖ = 1) (hO : ∀ᶠ y in 𝓝 x, (y ∈ O ↔ ‖y‖ < 1)) :
    Nonempty (Straight O x) := by
  have hx0 : x ≠ 0 := fun h => by rw [h, norm_zero] at hx; exact zero_ne_one hx
  have hc : ContinuousAt (fun w => x * cay w) 0 :=
    ((differentiableAt_const x).mul (differentiableAt_cay_ball (by simp))).continuousAt
  have hc0 : x * cay 0 = x := by rw [cay_zero, mul_one]
  have hev : ∀ᶠ w in 𝓝 (0:ℂ), (x * cay w ∈ O ↔ ‖x * cay w‖ < 1) := by
    have := hc.tendsto
    rw [hc0] at this
    exact this.eventually hO
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have h1 : ∀ w ∈ ball (0:ℂ) (min r 1), ‖w‖ < 1 := fun w hw => by
    rw [mem_ball, dist_zero_right] at hw; exact hw.trans_le (min_le_right _ _)
  refine ⟨⟨fun w => x * cay w, fun y => cayInv (y/x), min r 1, lt_min hr one_pos, ?_, ?_, hc0, ?_, ?_, ?_, ?_⟩⟩
  · exact fun w hw => ((differentiableAt_const x).mul (differentiableAt_cay_ball (h1 w hw))).differentiableWithinAt
  · intro w hw v hv he
    rw [← cayInv_cay_ball (h1 w hw), mul_left_cancel₀ hx0 he, cayInv_cay_ball (h1 v hv)]
  · intro w hw
    rw [hb w (ball_subset_ball (min_le_left _ _) hw), norm_mul, hx, one_mul, norm_cay_lt_iff (h1 w hw)]
  · have h4 : ContinuousAt (fun y : ℂ => y / x) x := by fun_prop
    have h5 : ContinuousAt cayInv (x / x) := by rw [div_self hx0]; exact continuousAt_cayInv_one
    exact ContinuousAt.comp (f := fun y : ℂ => y / x) h5 h4
  · rw [div_self hx0]; simp [cayInv]
  · have h2 : ∀ᶠ y in 𝓝 x, 1 + y/x ≠ 0 := by
      have : ContinuousAt (fun y => 1 + y/x) x := by fun_prop
      refine this.eventually_ne ?_
      rw [div_self hx0]; norm_num
    filter_upwards [h2] with y hy
    rw [cay_cayInv hy, mul_div_cancel₀ _ hx0]

/-- The outside of a circle, locally. -/
theorem straight_outside {O : Set ℂ} {x a : ℂ} {s : ℝ} (hs : 0 < s) (hx : ‖x - a‖ = s)
    (hO : ∀ᶠ y in 𝓝 x, (y ∈ O ↔ s < ‖y - a‖)) : Nonempty (Straight O x) := by
  have hx0 : x - a ≠ 0 := fun h => by rw [h, norm_zero] at hx; exact hs.ne hx
  have hc : ContinuousAt (fun w => a + (x-a) * (cay w)⁻¹) 0 := by
    have h := (differentiableAt_cay_ball (w := 0) (by simp)).continuousAt.inv₀ (cay_ne_zero (by simp))
    exact continuousAt_const.add (continuousAt_const.mul h)
  have hc0 : a + (x-a) * (cay 0)⁻¹ = x := by rw [cay_zero]; ring
  have hev : ∀ᶠ w in 𝓝 (0:ℂ), (a + (x-a) * (cay w)⁻¹ ∈ O ↔ s < ‖a + (x-a) * (cay w)⁻¹ - a‖) := by
    have := hc.tendsto
    rw [hc0] at this
    exact this.eventually hO
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have h1 : ∀ w ∈ ball (0:ℂ) (min r 1), ‖w‖ < 1 := fun w hw => by
    rw [mem_ball, dist_zero_right] at hw; exact hw.trans_le (min_le_right _ _)
  refine ⟨⟨fun w => a + (x-a) * (cay w)⁻¹, fun y => cayInv ((x-a)/(y-a)), min r 1, lt_min hr one_pos,
    ?_, ?_, hc0, ?_, ?_, ?_, ?_⟩⟩
  · exact fun w hw => ((differentiableAt_const a).add ((differentiableAt_const (x-a)).mul
      ((differentiableAt_cay_ball (h1 w hw)).inv (cay_ne_zero (h1 w hw))))).differentiableWithinAt
  · intro w hw v hv he
    have := inv_injective (mul_left_cancel₀ hx0 (add_left_cancel he))
    rw [← cayInv_cay_ball (h1 w hw), this, cayInv_cay_ball (h1 v hv)]
  · intro w hw
    have hpos : 0 < ‖cay w‖ := norm_pos_iff.2 (cay_ne_zero (h1 w hw))
    rw [hb w (ball_subset_ball (min_le_left _ _) hw), add_sub_cancel_left, norm_mul, hx, norm_inv,
      ← norm_cay_lt_iff (h1 w hw), lt_mul_iff_one_lt_right hs, one_lt_inv₀ hpos]
  · have h4 : ContinuousAt (fun y : ℂ => (x-a)/(y-a)) x := continuousAt_const.div (by fun_prop) hx0
    have h5 : ContinuousAt cayInv ((x-a)/(x-a)) := by rw [div_self hx0]; exact continuousAt_cayInv_one
    exact ContinuousAt.comp (f := fun y : ℂ => (x-a)/(y-a)) h5 h4
  · rw [div_self hx0]; simp [cayInv]
  · have h2 : ∀ᶠ y in 𝓝 x, 1 + (x-a)/(y-a) ≠ 0 := by
      have : ContinuousAt (fun y => 1 + (x-a)/(y-a)) x :=
        continuousAt_const.add (continuousAt_const.div (by fun_prop) hx0)
      refine this.eventually_ne ?_
      rw [div_self hx0]; norm_num
    have h3 : ∀ᶠ y in 𝓝 x, y - a ≠ 0 := by
      have : ContinuousAt (fun y => y - a) x := by fun_prop
      exact this.eventually_ne hx0
    filter_upwards [h2, h3] with y hy hy2
    rw [cay_cayInv hy, inv_div]
    field_simp
    ring

/-- Every boundary point of a circular domain has a straightening coordinate. -/
theorem exists_straight {O : Set ℂ} (hO : circularDomain O) {x : ℂ} (hx : x ∈ frontier O) :
    Nonempty (Straight O x) := by
  obtain ⟨l, a, s, h1, h2, rfl⟩ := hO
  have hUc : IsClosed (⋃ i, closedBall (a i) (s i)) := isClosed_iUnion_of_finite fun _ => isClosed_closedBall
  have hOo : IsOpen (D \ ⋃ i, closedBall (a i) (s i)) := isOpen_ball.sdiff hUc
  rw [frontier, hOo.interior_eq] at hx
  by_cases hxK : ∃ i, x ∈ closedBall (a i) (s i)
  · obtain ⟨i, hi⟩ := hxK
    have hxs : ‖x - a i‖ = s i := by
      rw [mem_closedBall, dist_eq_norm] at hi
      refine le_antisymm hi (not_lt.1 fun hlt => ?_)
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1 hx.1 _ (isOpen_ball.mem_nhds (by
        rw [mem_ball, dist_eq_norm]; exact hlt : x ∈ ball (a i) (s i)))
      exact hy2.2 (mem_iUnion.2 ⟨i, ball_subset_closedBall hy1⟩)
    refine straight_outside (h1 i).1 hxs ?_
    have e1 : ∀ᶠ y in 𝓝 x, y ∈ D := isOpen_ball.mem_nhds ((h1 i).2 hi)
    have e2 : ∀ᶠ y in 𝓝 x, ∀ j, j ≠ i → y ∉ closedBall (a j) (s j) := by
      refine eventually_all.2 fun j => ?_
      by_cases hj : j = i
      · exact Eventually.of_forall fun _ h => absurd hj h
      · filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds (Set.disjoint_right.1 (h2 j i hj) hi)] with y hy _ using hy
    filter_upwards [e1, e2] with y hy1 hy2
    constructor
    · rintro ⟨-, h⟩
      by_contra hcon
      exact h (mem_iUnion.2 ⟨i, by rw [mem_closedBall, dist_eq_norm]; exact not_lt.1 hcon⟩)
    · intro h
      refine ⟨hy1, fun hy => ?_⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      by_cases hji : j = i
      · subst hji; rw [mem_closedBall, dist_eq_norm] at hj; linarith
      · exact hy2 j hji hj
  · have hxU : x ∉ ⋃ i, closedBall (a i) (s i) := fun h => hxK (mem_iUnion.1 h)
    have hxn : ‖x‖ = 1 := by
      have h3 : x ∈ closedBall (0:ℂ) 1 := by
        have := closure_mono (sdiff_subset : D \ ⋃ i, closedBall (a i) (s i) ⊆ D) hx.1
        rwa [D, closure_ball _ one_ne_zero] at this
      rw [mem_closedBall, dist_zero_right] at h3
      exact le_antisymm h3 (not_lt.1 fun hlt => hx.2 ⟨by rw [D, mem_ball, dist_zero_right]; exact hlt, hxU⟩)
    refine straight_inside hxn ?_
    filter_upwards [hUc.isOpen_compl.mem_nhds hxU] with y hy
    rw [Set.mem_sdiff, D, mem_ball, dist_zero_right]
    exact ⟨fun h => h.1, fun h => ⟨h, hy⟩⟩

end IGBlueprint.Lib.N30_2Fin
