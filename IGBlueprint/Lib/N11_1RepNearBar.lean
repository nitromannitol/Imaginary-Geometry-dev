import IGBlueprint.Lib.N11_1FinGeo
import IGBlueprint.Lib.N29_5FinLog

/-! # Node 11.1, `Near`: harmonic functions near the boundary of a simply connected domain

`dec`: a harmonic function bounded by `A` near a boundary point `p` of a conformal image of the half-plane, with
limits zero at the boundary, is small at points which are close to `p` (square root trick). -/

set_option autoImplicit false
noncomputable section

open Filter Topology Set Function Metric InnerProductSpace
open IGBlueprint.Lib.N11_1FinMax (harm_max)
open QuantumZipper (H isOpen_H)
open QuantumZipper.CA.Koebe (koebeCovConst ball_subset_image_koebe)

namespace IGBlueprint.Lib.N11_1RepNear

variable {Φ : ℂ → ℂ} {p : ℂ}

/-- The square root of the distance to an omitted point. -/
theorem exists_root (hd : DifferentiableOn ℂ Φ H) (hi : InjOn Φ H) (hp : p ∉ Φ '' H) :
    ∃ s : ℂ → ℂ, (∀ w ∈ Φ '' H, s w ^ 2 = w - p) ∧ (∀ w ∈ Φ '' H, s w ≠ 0) ∧
      ∀ w ∈ Φ '' H, HasDerivAt s (2 * s w)⁻¹ w := by
  have hHc : Convex ℝ H := (convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm
  obtain ⟨l, hl, he⟩ := IGBlueprint.Lib.N29_5Fin.exists_log_convex hHc isOpen_H
    ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩ (q := fun z => Φ z - p)
    (hd.continuousOn.sub continuousOn_const) fun z hz h0 => hp ⟨z, hz, sub_eq_zero.1 h0⟩
  have hop : IsOpen (Φ '' H) := QuantumZipper.CA.Koebe.isOpen_image_of_injOn isOpen_H hd hi subset_rfl isOpen_H
  have hinv := (N11_1FinGeo.inv_diff isOpen_H hd hi).continuousOn
  set s : ℂ → ℂ := fun w => Complex.exp (l (invFunOn Φ H w) / 2) with hs
  have h1 : ∀ w ∈ Φ '' H, s w ^ 2 = w - p := fun w hw => by
    rw [hs]
    show Complex.exp _ ^ 2 = _
    rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (l (invFunOn Φ H w) / 2) = l (invFunOn Φ H w) by
      push_cast; ring, he _ (invFunOn_mem hw)]
    show Φ _ - p = _
    rw [invFunOn_eq hw]
  have h2 : ∀ w ∈ Φ '' H, s w ≠ 0 := fun w _ => Complex.exp_ne_zero _
  have h3 : ContinuousOn s (Φ '' H) := Complex.continuous_exp.comp_continuousOn
    ((hl.comp hinv fun w hw => invFunOn_mem hw).div_const 2)
  refine ⟨s, h1, h2, fun w hw => ?_⟩
  have h4 : HasDerivAt (fun y : ℂ => y ^ 2 + p) (2 * s w) (s w) := by
    simpa using ((hasDerivAt_pow 2 (s w)).add_const p)
  exact HasDerivAt.of_local_left_inverse (h3.continuousAt (hop.mem_nhds hw)) h4
    (mul_ne_zero two_ne_zero (h2 w hw)) (by
      filter_upwards [hop.mem_nhds hw] with y hy
      rw [h1 y hy]; ring)

/-- **The barrier at an omitted point.** -/
theorem exists_bar (hd : DifferentiableOn ℂ Φ H) (hi : InjOn Φ H) (hp : p ∉ Φ '' H) {z : ℂ} {d : ℝ}
    (hd0 : 0 < d) (hz : ball z d ⊆ Φ '' H) (hzp : ‖z - p‖ = d) :
    ∃ u : ℂ → ℝ, HarmonicOnNhd u (Φ '' H) ∧ (∀ w ∈ Φ '' H, 0 ≤ u w) ∧ u z ≤ Real.log 192 ∧
      ∀ w ∈ Φ '' H, 4 * d ≤ ‖w - p‖ → Real.log (‖w - p‖ / d) / 2 ≤ u w := by
  obtain ⟨s, h1, h2, h3⟩ := exists_root hd hi hp
  have hop : IsOpen (Φ '' H) := QuantumZipper.CA.Koebe.isOpen_image_of_injOn isOpen_H hd hi subset_rfl isOpen_H
  have hzm : z ∈ Φ '' H := hz (mem_ball_self hd0)
  have hn : ∀ w ∈ Φ '' H, ‖s w‖ = √‖w - p‖ := fun w hw => by
    rw [← h1 w hw, norm_pow, Real.sqrt_sq (norm_nonneg _)]
  have hq : 0 < √d := Real.sqrt_pos.2 hd0
  have hsd : √d * √d = d := Real.mul_self_sqrt hd0.le
  have hnz : ‖s z‖ = √d := by rw [hn z hzm, hzp]
  have hsi : InjOn s (Φ '' H) := fun a ha b hb e => by
    have h := h1 a ha
    rw [e, h1 b hb] at h
    exact (sub_left_injective h).symm
  have hk := ball_subset_image_koebe (f := s) (c := z) (r := d)
    (fun w hw => (h3 w (hz hw)).differentiableAt.differentiableWithinAt) (hsi.mono hz)
  have hr : koebeCovConst * d * ‖deriv s z‖ = √d / 96 := by
    rw [(h3 z hzm).deriv, norm_inv, norm_mul, hnz, koebeCovConst]
    simp only [Complex.norm_ofNat]
    nth_rewrite 1 [← hsd]
    field_simp
    norm_num
  rw [hr] at hk
  have hlow : ∀ w ∈ Φ '' H, √d / 96 ≤ ‖s w + s z‖ := fun w hw => by
    by_contra hcon
    push Not at hcon
    obtain ⟨w', hw', e⟩ := hk (show -s w ∈ ball (s z) (√d / 96) by
      rw [mem_ball, dist_eq_norm, ← norm_neg]
      rwa [show -(-s w - s z) = s w + s z by ring])
    have e1 : w' - p = w - p := by rw [← h1 w' (hz hw'), ← h1 w hw, e]; ring
    have e2 : w' = w := sub_left_injective e1
    rw [e2] at e
    exact h2 w hw (by linear_combination e / 2)
  have hne : ∀ w ∈ Φ '' H, s w + s z ≠ 0 := fun w hw =>
    norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hlow w hw))
  refine ⟨fun w => Real.log ‖s w + s z‖ - Real.log (√d / 96), fun w hw => ?_, fun w hw => ?_, ?_,
    fun w hw hwd => ?_⟩
  · have ha : AnalyticAt ℂ (fun w => s w + s z) w :=
      (DifferentiableOn.analyticAt (s := Φ '' H) (fun v hv =>
        (h3 v hv).differentiableAt.differentiableWithinAt) (hop.mem_nhds hw)).add analyticAt_const
    exact (ha.harmonicAt_log_norm (hne w hw)).sub (harmonicAt_const _)
  · exact sub_nonneg.2 (Real.log_le_log (by positivity) (hlow w hw))
  · show Real.log ‖s z + s z‖ - Real.log (√d / 96) ≤ Real.log 192
    rw [← two_mul, norm_mul, hnz, ← Real.log_div (by simp [hq.ne']) (by positivity)]
    refine le_of_eq (congrArg Real.log ?_)
    simp only [Complex.norm_ofNat]
    field_simp
    norm_num
  · set t := √‖w - p‖ with ht
    have hwp : 0 < ‖w - p‖ := lt_of_lt_of_le (by positivity) hwd
    have ht2 : 2 * √d ≤ t := by
      rw [ht, show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt hwd
    have ht0 : 0 < t := by linarith
    have e1 : t / 2 ≤ ‖s w + s z‖ := by
      have := norm_sub_le (s w + s z) (s z)
      rw [add_sub_cancel_right, hn w hw, hnz] at this
      linarith
    have e2 : Real.log (‖w - p‖ / d) / 2 = Real.log (t / √d) := by
      rw [ht, ← Real.sqrt_div (norm_nonneg _), Real.log_sqrt (by positivity)]
    show _ ≤ Real.log ‖s w + s z‖ - Real.log (√d / 96)
    rw [e2, ← Real.log_div (by linarith) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ hq (by positivity)]
    nlinarith

/-- **Decay at a boundary point.** -/
theorem dec (hd : DifferentiableOn ℂ Φ H) (hi : InjOn Φ H) (hp : p ∉ Φ '' H) {z : ℂ} {d r A : ℝ}
    (hd0 : 0 < d) (hz : ball z d ⊆ Φ '' H) (hzp : ‖z - p‖ = d) (hr : 4 * d < r) (hA : 0 ≤ A) {v : ℂ → ℝ}
    (hv : HarmonicOnNhd v (Φ '' H ∩ ball p r)) (hvA : ∀ w ∈ Φ '' H ∩ ball p r, |v w| ≤ A)
    (h0 : ∀ q ∈ ball p r, q ∉ Φ '' H → Tendsto v (𝓝[Φ '' H ∩ ball p r] q) (𝓝 0)) :
    |v z| ≤ 2 * A * Real.log 192 / Real.log (r / d) := by
  obtain ⟨u, h1, h2, h3, h4⟩ := exists_bar hd hi hp hd0 hz hzp
  have hop : IsOpen (Φ '' H) := QuantumZipper.CA.Koebe.isOpen_image_of_injOn isOpen_H hd hi subset_rfl isOpen_H
  have hO : IsOpen (Φ '' H ∩ ball p r) := hop.inter isOpen_ball
  have hrd : 1 < r / d := by rw [lt_div_iff₀ hd0]; linarith
  set L := Real.log (r / d) with hL
  have hL0 : 0 < L := Real.log_pos hrd
  have hzO : z ∈ Φ '' H ∩ ball p r := ⟨hz (mem_ball_self hd0), by
    rw [mem_ball, dist_eq_norm, hzp]; linarith⟩
  -- one-sided bound
  have key : ∀ f : ℂ → ℝ, HarmonicOnNhd f (Φ '' H ∩ ball p r) →
      (∀ w ∈ Φ '' H ∩ ball p r, f w ≤ A) →
      (∀ q ∈ ball p r, q ∉ Φ '' H → Tendsto f (𝓝[Φ '' H ∩ ball p r] q) (𝓝 0)) →
      f z ≤ 2 * A * Real.log 192 / L := by
    intro f hf hfA hf0
    have hm := harm_max hO (isBounded_ball.subset inter_subset_right)
      (w := fun w => f w - (2 * A / L) * u w)
      (fun w hw => (hf w hw).sub ((h1 w hw.1).const_smul (c := 2 * A / L))) (fun q hq η hη => ?_) z hzO
    · have h5 : 2 * A / L * u z ≤ 2 * A / L * Real.log 192 :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have h6 : 2 * A / L * Real.log 192 = 2 * A * Real.log 192 / L := by ring
      have h7 : f z - 2 * A / L * u z ≤ 0 := hm
      linarith
    · have hqO : q ∉ Φ '' H ∩ ball p r := by
        have := hq.2
        rwa [hO.interior_eq] at this
      by_cases hqb : q ∈ ball p r
      · have h5 := hf0 q hqb fun h => hqO ⟨h, hqb⟩
        filter_upwards [h5.eventually (gt_mem_nhds hη), self_mem_nhdsWithin] with w hw hwO
        have h6 : 0 ≤ 2 * A / L * u w := mul_nonneg (by positivity) (h2 w hwO.1)
        linarith
      · -- the circle
        have hqr : r ≤ ‖q - p‖ := by rwa [mem_ball, dist_eq_norm, not_lt] at hqb
        have hcont : Tendsto (fun w => A - 2 * A / L * (Real.log (‖w - p‖ / d) / 2)) (𝓝 q)
            (𝓝 (A - 2 * A / L * (Real.log (‖q - p‖ / d) / 2))) := by
          have e : ‖q - p‖ / d ≠ 0 := (div_pos (by linarith) hd0).ne'
          refine tendsto_const_nhds.sub (Tendsto.const_mul _ (Tendsto.div_const ?_ 2))
          exact (Real.continuousAt_log e).tendsto.comp
            (((continuous_id.sub continuous_const).norm.div_const d).tendsto q)
        have hle : A - 2 * A / L * (Real.log (‖q - p‖ / d) / 2) < η := by
          have e1 : L ≤ Real.log (‖q - p‖ / d) := Real.log_le_log (by positivity) (by gcongr)
          have e2 : 2 * A / L * (L / 2) = A := by field_simp
          have e3 : 2 * A / L * (L / 2) ≤ 2 * A / L * (Real.log (‖q - p‖ / d) / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
        have h4d : ∀ᶠ w in 𝓝 q, 4 * d < ‖w - p‖ :=
          ((continuous_id.sub continuous_const).norm.tendsto q).eventually (lt_mem_nhds (hr.trans_le hqr))
        filter_upwards [nhdsWithin_le_nhds (hcont.eventually (gt_mem_nhds hle)),
          nhdsWithin_le_nhds h4d, self_mem_nhdsWithin] with w hw hw4 hwO
        have h5 : 2 * A / L * (Real.log (‖w - p‖ / d) / 2) ≤ 2 * A / L * u w :=
          mul_le_mul_of_nonneg_left (h4 w hwO.1 hw4.le) (by positivity)
        have h6 := hfA w hwO
        linarith
  rw [abs_le]
  constructor
  · have := key (fun w => -v w) (fun w hw => (hv w hw).neg) (fun w hw => (neg_le_abs _).trans (hvA w hw))
      fun q hq hq' => by simpa using (h0 q hq hq').neg
    linarith
  · exact key v hv (fun w hw => (le_abs_self _).trans (hvA w hw)) h0

end IGBlueprint.Lib.N11_1RepNear
