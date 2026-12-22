import IGBlueprint.Lib.N30_1FinKoebeDecayReflect

/-!
# Node 30.1, Koebe's circle domain theorem: the ring integrals

`JJ a b z s = ∮ (b - a) a' / (a - z)` over `|ζ| = s`. It does not depend on `s` (`JJ_radius`), is
conjugated under reflection in the unit circle (`JJ_reflect`), and is bounded by the areas of the
images of the ring (`JJ_area`, from `GoalLength`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N30_1FinKoebe

open IGBlueprint

/-- The ring integral. -/
def JJ (a b : ℂ → ℂ) (z : ℂ) (s : ℝ) : ℂ :=
  ∮ ζ in C(0, s), (b ζ - a ζ) * deriv a ζ / (a ζ - z)

theorem mem_ann_of_sphere {p q s : ℝ} (h1 : p < s) (h2 : s < q) {ζ : ℂ} (h : ζ ∈ sphere (0 : ℂ) s) :
    ζ ∈ Ann p q := by
  have : ‖ζ‖ = s := by simpa using h
  exact ⟨by rw [this]; exact h1, by rw [this]; exact h2⟩

theorem JJ_diff {a b : ℂ → ℂ} {z : ℂ} {p q : ℝ} (ha : DifferentiableOn ℂ a (Ann p q))
    (hb : DifferentiableOn ℂ b (Ann p q)) (hz : ∀ ζ ∈ Ann p q, a ζ ≠ z) :
    DifferentiableOn ℂ (fun ζ => (b ζ - a ζ) * deriv a ζ / (a ζ - z)) (Ann p q) :=
  ((hb.sub ha).mul (ha.deriv (ann_isOpen _ _))).div (ha.sub_const z)
    fun ζ hζ => sub_ne_zero.2 (hz ζ hζ)

theorem JJ_radius {a b : ℂ → ℂ} {z : ℂ} {p q : ℝ} (hp : 0 ≤ p) (ha : DifferentiableOn ℂ a (Ann p q))
    (hb : DifferentiableOn ℂ b (Ann p q)) (hz : ∀ ζ ∈ Ann p q, a ζ ≠ z) {s t : ℝ}
    (hs : s ∈ Ioo p q) (ht : t ∈ Ioo p q) : JJ a b z s = JJ a b z t := by
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs (le_of_not_ge hst)).symm
  have hd := JJ_diff ha hb hz
  have hsub : closedBall (0 : ℂ) t \ ball 0 s ⊆ Ann p q := by
    rintro ζ ⟨h1, h2⟩
    rw [mem_closedBall_zero_iff] at h1
    rw [mem_ball_zero_iff, not_lt] at h2
    exact ⟨hs.1.trans_le h2, h1.trans_lt ht.2⟩
  refine (circleIntegral_eq_of_differentiable_on_annulus_off_countable (hp.trans_lt hs.1) hst
    countable_empty (hd.continuousOn.mono hsub) ?_).symm
  rintro ζ ⟨⟨h1, h2⟩, -⟩
  exact hd.differentiableAt ((ann_isOpen _ _).mem_nhds
    (hsub ⟨ball_subset_closedBall h1, fun h => h2 (ball_subset_closedBall h)⟩))

/-- Reflection in the unit circle conjugates the ring integral. -/
theorem JJ_reflect {a b a' b' : ℂ → ℂ} {z : ℂ} {s : ℝ} (hs : 0 < s) {U : Set ℂ} (hU : IsOpen U)
    (hsU : sphere 0 s ⊆ U) (ha : ∀ ζ ∈ U, a' ζ = starRingEnd ℂ (a (starRingEnd ℂ ζ)⁻¹))
    (hb : ∀ ζ ∈ U, b' ζ = starRingEnd ℂ (b (starRingEnd ℂ ζ)⁻¹))
    (hd : ∀ ζ ∈ U, DifferentiableAt ℂ a (starRingEnd ℂ ζ)⁻¹) :
    JJ a' b' (starRingEnd ℂ z) s = starRingEnd ℂ (JJ a b z s⁻¹) := by
  have key : ∀ θ : ℝ, deriv (circleMap 0 s) θ • ((b' (circleMap 0 s θ) - a' (circleMap 0 s θ)) *
      deriv a' (circleMap 0 s θ) / (a' (circleMap 0 s θ) - starRingEnd ℂ z)) =
      starRingEnd ℂ (deriv (circleMap 0 s⁻¹) θ • ((b (circleMap 0 s⁻¹ θ) - a (circleMap 0 s⁻¹ θ)) *
      deriv a (circleMap 0 s⁻¹ θ) / (a (circleMap 0 s⁻¹ θ) - z))) := by
    intro θ
    set ζ := circleMap 0 s θ with hζ
    have hη : circleMap 0 s⁻¹ θ = (starRingEnd ℂ ζ)⁻¹ := by
      rw [hζ, circleMap_zero, circleMap_zero, map_mul, ← Complex.exp_conj, map_mul, conj_I,
        conj_ofReal, conj_ofReal, mul_inv, ← Complex.exp_neg]
      push_cast; ring_nf
    have hζU : ζ ∈ U := hsU (circleMap_mem_sphere _ hs.le θ)
    have hζ0 : ζ ≠ 0 := by
      rw [hζ]; exact circleMap_ne_center hs.ne'
    have hc0 : starRingEnd ℂ ζ ≠ 0 := (map_ne_zero _).2 hζ0
    have hda : deriv a' ζ = starRingEnd ℂ (deriv a (starRingEnd ℂ ζ)⁻¹ * (-((starRingEnd ℂ ζ) ^ 2)⁻¹)) := by
      have h1 : HasDerivAt (a ∘ fun x => x⁻¹)
          (deriv a (starRingEnd ℂ ζ)⁻¹ * (-((starRingEnd ℂ ζ) ^ 2)⁻¹)) (starRingEnd ℂ ζ) :=
        (hd ζ hζU).hasDerivAt.comp _ (hasDerivAt_inv hc0)
      have h2 := h1.conj_conj
      rw [Complex.conj_conj] at h2
      refine (h2.congr_of_eventuallyEq ?_).deriv
      filter_upwards [hU.mem_nhds hζU] with x hx
      exact ha x hx
    rw [deriv_circleMap, deriv_circleMap, hη, hda, ha ζ hζU, hb ζ hζU]
    simp only [smul_eq_mul, map_mul, map_div₀, map_sub, map_neg, map_inv₀, map_pow,
      Complex.conj_conj, conj_I]
    rw [← hζ]
    field_simp
  unfold JJ circleIntegral
  rw [intervalIntegral.integral_congr (fun θ _ => key θ),
    intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_conj]

/-- The length of the image of the circle of radius `s`. -/
def len (a : ℂ → ℂ) (s : ℝ) : ℝ := ∫ θ in (0 : ℝ)..2 * π, s * ‖deriv a (circleMap 0 s θ)‖

theorem len_cont {a : ℂ → ℂ} {q s : ℝ} (ha : DifferentiableOn ℂ a (Ann 1 q)) (h1 : 1 < s)
    (h2 : s < q) : Continuous fun θ : ℝ => s * ‖deriv a (circleMap 0 s θ)‖ := by
  have h3 : ContinuousOn (deriv a) (Ann 1 q) := (ha.deriv (ann_isOpen _ _)).continuousOn
  exact continuous_const.mul (h3.comp_continuous (continuous_circleMap 0 s) fun θ =>
    mem_ann_of_sphere h1 h2 (circleMap_mem_sphere _ (by linarith) θ)).norm

theorem osc_le_len {a : ℂ → ℂ} {q s : ℝ} (ha : DifferentiableOn ℂ a (Ann 1 q)) (h1 : 1 < s)
    (h2 : s < q) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) :
    ‖a (circleMap 0 s θ) - a (circleMap 0 s 0)‖ ≤ len a s := by
  have hmem : ∀ θ : ℝ, circleMap 0 s θ ∈ Ann 1 q := fun θ =>
    mem_ann_of_sphere h1 h2 (circleMap_mem_sphere _ (by linarith) θ)
  have h3 : ContinuousOn (deriv a) (Ann 1 q) := (ha.deriv (ann_isOpen _ _)).continuousOn
  have h4 : Continuous fun θ : ℝ => deriv a (circleMap 0 s θ) * (circleMap 0 s θ * I) :=
    (h3.comp_continuous (continuous_circleMap 0 s) hmem).mul
      ((continuous_circleMap 0 s).mul continuous_const)
  have h5 : ∀ t : ℝ, HasDerivAt (fun θ : ℝ => a (circleMap 0 s θ))
      (deriv a (circleMap 0 s t) * (circleMap 0 s t * I)) t := fun t =>
    (ha.differentiableAt ((ann_isOpen _ _).mem_nhds (hmem t))).hasDerivAt.comp t
      (hasDerivAt_circleMap 0 s t)
  have h6 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := θ) (fun t _ => h5 t)
    (h4.intervalIntegrable _ _)
  have h7 : ∀ t : ℝ, ‖deriv a (circleMap 0 s t) * (circleMap 0 s t * I)‖
      = s * ‖deriv a (circleMap 0 s t)‖ := fun t => by
    rw [norm_mul, norm_mul, norm_I, norm_circleMap_zero, abs_of_pos (by linarith)]; ring
  rw [← h6]
  refine (intervalIntegral.norm_integral_le_integral_norm hθ.1).trans ?_
  simp only [h7]
  refine intervalIntegral.integral_mono_interval le_rfl hθ.1 hθ.2 ?_
    ((len_cont ha h1 h2).intervalIntegrable _ _)
  exact Eventually.of_forall fun t => mul_nonneg (by linarith) (norm_nonneg _)

/-- `∮ a' / (a - z) = 0` if `a` stays in a disc and `z` lies outside of it. -/
theorem log_int_zero {a : ℂ → ℂ} {z : ℂ} {R q s : ℝ} (ha : DifferentiableOn ℂ a (Ann 1 q))
    (haR : ∀ ζ ∈ Ann 1 q, ‖a ζ‖ < R) (hz : R + 1 ≤ ‖z‖) (h1 : 1 < s) (h2 : s < q) :
    (∮ ζ in C(0, s), deriv a ζ / (a ζ - z)) = 0 := by
  refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt
    (f := fun ζ => Complex.log (1 - a ζ / z)) (by linarith) fun ζ hζ => ?_
  have hm : ζ ∈ Ann 1 q := mem_ann_of_sphere h1 h2 hζ
  have h3 := haR ζ hm
  have hz0 : 0 < ‖z‖ := by linarith [norm_nonneg (a ζ)]
  have hz1 : z ≠ 0 := norm_pos_iff.1 hz0
  have hs : 1 - a ζ / z ∈ slitPlane := by
    have h9 : ‖-(a ζ / z)‖ < 1 := by
      rw [norm_neg, norm_div, div_lt_one hz0]; linarith
    simpa [sub_eq_add_neg] using mem_slitPlane_of_norm_lt_one h9
  have h4 : HasDerivAt (fun ζ => 1 - a ζ / z) (-(deriv a ζ / z)) ζ :=
    ((ha.differentiableAt ((ann_isOpen _ _).mem_nhds hm)).hasDerivAt.div_const z).const_sub 1
  have h5 := (h4.clog hs).hasDerivWithinAt (s := sphere 0 s)
  convert h5 using 1
  have h6 : a ζ - z ≠ 0 := by
    intro h
    rw [sub_eq_zero.1 h] at h3; linarith
  have h7 : z - a ζ ≠ 0 := fun h => h6 (by linear_combination -h)
  have h8 : 1 - a ζ / z = (z - a ζ) / z := by field_simp
  rw [h8]
  field_simp
  ring

theorem JJ_len {a b : ℂ → ℂ} {z : ℂ} {R q s : ℝ} (ha : DifferentiableOn ℂ a (Ann 1 q))
    (hb : DifferentiableOn ℂ b (Ann 1 q)) (haR : ∀ ζ ∈ Ann 1 q, ‖a ζ‖ < R) (hz : R + 1 ≤ ‖z‖)
    (h1 : 1 < s) (h2 : s < q) : ‖JJ a b z s‖ ≤ (len a s + len b s) * len a s := by
  have hs0 : 0 ≤ s := by linarith
  have hsub : sphere (0 : ℂ) s ⊆ Ann 1 q := fun ζ h => mem_ann_of_sphere h1 h2 h
  have hne : ∀ ζ ∈ Ann 1 q, a ζ ≠ z := fun ζ hζ h => by
    have := haR ζ hζ
    rw [h] at this; linarith
  set d : ℂ := b (circleMap 0 s 0) - a (circleMap 0 s 0) with hd
  have hc1 : ContinuousOn (fun ζ => (b ζ - a ζ) * deriv a ζ / (a ζ - z)) (sphere 0 s) :=
    (JJ_diff ha hb hne).continuousOn.mono hsub
  have hc2 : ContinuousOn (fun ζ => deriv a ζ / (a ζ - z)) (Ann 1 q) :=
    ((ha.deriv (ann_isOpen _ _)).div (ha.sub_const z)
      fun ζ hζ => sub_ne_zero.2 (hne ζ hζ)).continuousOn
  have e1 : JJ a b z s = ∮ ζ in C(0, s), ((b ζ - a ζ - d) * (deriv a ζ / (a ζ - z))) := by
    have h3 := circleIntegral.integral_sub (hc1.circleIntegrable hs0)
      (((continuousOn_const (c := d)).mul (hc2.mono hsub)).circleIntegrable hs0)
    have h4 : (∮ ζ in C(0, s), ((fun _ : ℂ => d) * fun ζ : ℂ => deriv a ζ / (a ζ - z)) ζ) = 0 := by
      simp only [Pi.mul_apply]
      rw [circleIntegral.integral_const_mul, log_int_zero ha haR hz h1 h2, mul_zero]
    rw [h4, sub_zero] at h3
    rw [JJ, ← h3]
    congr 1
    funext ζ; simp only [Pi.mul_apply]; ring
  rw [e1, circleIntegral]
  refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans ?_
  have hmem : ∀ θ : ℝ, circleMap 0 s θ ∈ Ann 1 q := fun θ =>
    hsub (circleMap_mem_sphere _ hs0 θ)
  have hlen : (len a s + len b s) * len a s
      = ∫ θ in (0 : ℝ)..2 * π, (len a s + len b s) * (s * ‖deriv a (circleMap 0 s θ)‖) := by
    rw [intervalIntegral.integral_const_mul]; rfl
  rw [hlen]
  refine intervalIntegral.integral_mono_on Real.two_pi_pos.le ?_ ?_ ?_
  · refine Continuous.intervalIntegrable ?_ _ _
    have h4 : ContinuousOn (fun ζ => (b ζ - a ζ - d) * (deriv a ζ / (a ζ - z))) (Ann 1 q) :=
      ((hb.continuousOn.sub ha.continuousOn).sub continuousOn_const).mul hc2
    simp only [deriv_circleMap]
    exact (((continuous_circleMap 0 s).mul continuous_const).smul
      (h4.comp_continuous (continuous_circleMap 0 s) hmem)).norm
  · exact (continuous_const.mul (len_cont ha h1 h2)).intervalIntegrable _ _
  · intro θ hθ
    have h5 := osc_le_len ha h1 h2 hθ
    have h6 := osc_le_len hb h1 h2 hθ
    have h7 : ‖b (circleMap 0 s θ) - a (circleMap 0 s θ) - d‖ ≤ len a s + len b s := by
      have : b (circleMap 0 s θ) - a (circleMap 0 s θ) - d
          = (b (circleMap 0 s θ) - b (circleMap 0 s 0)) - (a (circleMap 0 s θ) - a (circleMap 0 s 0)) := by
        rw [hd]; ring
      rw [this]
      exact (norm_sub_le _ _).trans (by linarith)
    have h8 : 1 ≤ ‖a (circleMap 0 s θ) - z‖ := by
      have := haR _ (hmem θ)
      have h9 := norm_sub_norm_le z (a (circleMap 0 s θ))
      rw [norm_sub_rev] at h9
      linarith
    have h10 : ‖deriv a (circleMap 0 s θ) / (a (circleMap 0 s θ) - z)‖ ≤ ‖deriv a (circleMap 0 s θ)‖ := by
      rw [norm_div]; exact div_le_self (norm_nonneg _) h8
    rw [deriv_circleMap, norm_smul, norm_mul, norm_I, norm_circleMap_zero, abs_of_nonneg hs0, mul_one,
      norm_mul]
    calc s * (‖b (circleMap 0 s θ) - a (circleMap 0 s θ) - d‖ *
          ‖deriv a (circleMap 0 s θ) / (a (circleMap 0 s θ) - z)‖)
        ≤ s * ((len a s + len b s) * ‖deriv a (circleMap 0 s θ)‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h7 h10 (norm_nonneg _) ((norm_nonneg _).trans h7)) hs0
      _ = _ := by ring

/-- **Length and area for the ring integral.** -/
theorem JJ_area (hL : GoalLength) {a b : ℂ → ℂ} {z : ℂ} {R q s : ℝ}
    (ha : DifferentiableOn ℂ a (Ann 1 q)) (hb : DifferentiableOn ℂ b (Ann 1 q))
    (ia : InjOn a (Ann 1 q)) (ib : InjOn b (Ann 1 q))
    (haR : ∀ ζ ∈ Ann 1 q, ‖a ζ‖ < R) (hbR : ∀ ζ ∈ Ann 1 q, ‖b ζ‖ < R) (hz : R + 1 ≤ ‖z‖)
    (h1 : 1 < s) (h2 : s < q) :
    ‖JJ a b z s‖ ≤ 4 * π / Real.log q * (MeasureTheory.volume.real (a '' Ann 1 q) +
        MeasureTheory.volume.real (b '' Ann 1 q)) := by
  have bdd : ∀ f : ℂ → ℂ, (∀ ζ ∈ Ann 1 q, ‖f ζ‖ < R) → Bornology.IsBounded (f '' Ann 1 q) :=
    fun f hf => isBounded_ball.subset (image_subset_iff.2 fun ζ hζ => mem_ball_zero_iff.2 (hf ζ hζ))
  obtain ⟨t, ht1, ht2, ht⟩ := hL q a b (h1.trans h2) ha ia hb ib (bdd a haR) (bdd b hbR)
  have hne : ∀ ζ ∈ Ann 1 q, a ζ ≠ z := fun ζ hζ h => by
    have := haR ζ hζ
    rw [h] at this; linarith
  rw [JJ_radius zero_le_one ha hb hne ⟨h1, h2⟩ ⟨ht1, ht2⟩]
  have h3 := JJ_len ha hb haR hz ht1 ht2
  change len a t ^ 2 + len b t ^ 2 ≤ _ at ht
  have h4 : 4 * π / Real.log q * (MeasureTheory.volume.real (a '' Ann 1 q) +
        MeasureTheory.volume.real (b '' Ann 1 q)) = 2 * (2 * π / Real.log q *
        (MeasureTheory.volume.real (a '' Ann 1 q) + MeasureTheory.volume.real (b '' Ann 1 q))) := by
    ring
  rw [h4]
  nlinarith [sq_nonneg (len a t - len b t), sq_nonneg (len b t)]

end IGBlueprint.Lib.N30_1FinKoebe
