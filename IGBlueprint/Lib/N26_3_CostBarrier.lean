import IGBlueprint.Lib.N26_3_RingCapacity
import IGBlueprint.Lib.N26_3_SphereCross

/-! 26.3: near a boundary point of a thick domain, sets joined to a fixed point have large capacity. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem cost_barrier {U : Window} (hb : thickBoundary U) {x : ℂ} (hx : x ∈ points U)
    (M : ℝ) {p : Sph} (hp : p ∉ onSphere U) :
    ∃ V : Set Sph, IsOpen V ∧ p ∈ V ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ points U → IsPreconnected K → x ∈ K →
        ((pt '' K) ∩ V).Nonempty → M ≤ capacity U K := by
  have hcont : Continuous pt := OnePoint.continuous_coe
  have hinj : Function.Injective pt := OnePoint.coe_injective
  set A := connectedComponentIn (onSphere U)ᶜ p with hA
  have hpC : p ∈ (onSphere U)ᶜ := hp
  have hpA : p ∈ A := mem_connectedComponentIn hpC
  have hAc : IsPreconnected A := isPreconnected_connectedComponentIn
  have hAsub : A ⊆ (onSphere U)ᶜ := connectedComponentIn_subset _ _
  obtain ⟨q, hqA, hqp⟩ := (hb A ⟨p, hpC, rfl⟩).exists_ne p
  have hE1 : 1 < Real.exp (max M 0 * (2 * Real.pi)^2 + 1) :=
    Real.one_lt_exp_iff.2 (by positivity)
  set E := Real.exp (max M 0 * (2 * Real.pi)^2 + 1) with hE
  have hE0 : 0 < E := zero_lt_one.trans hE1
  have hlog : M ≤ Real.log E / (2 * Real.pi)^2 := by
    rw [hE, Real.log_exp, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (le_max_left M 0) (sq_nonneg (2 * Real.pi))
    linarith
  have hbdry : ∀ w : ℂ, pt w ∈ A → w ∉ points U := fun w hw h =>
    hAsub hw ⟨w, h, rfl⟩
  have hmeet : ∀ (K : Set ℂ) (V : Set Sph), ((pt '' K) ∩ V).Nonempty →
      ∃ s ∈ pt '' K, s ∈ V := fun K V ⟨s, h1, h2⟩ => ⟨s, h1, h2⟩
  rcases eq_or_ne p pole with hpp | hpp
  · obtain ⟨y, hy⟩ : ∃ y, pt y = q := OnePoint.ne_infty_iff_exists.1
      (show q ≠ (OnePoint.infty : Sph) from fun h => hqp (h.trans hpp.symm))
    set a := max ‖x‖ ‖y‖ + 1 with ha
    have ha0 : 0 < a := by
      have := (norm_nonneg x).trans (le_max_left ‖x‖ ‖y‖)
      linarith
    have hab : a < a * E := lt_mul_of_one_lt_right ha0 hE1
    have hxa : ‖x‖ < a := by linarith [le_max_left ‖x‖ ‖y‖]
    have hya : ‖y‖ < a := by linarith [le_max_right ‖x‖ ‖y‖]
    have hpole : ∀ r : ℝ, pole ∉ pt '' Metric.closedBall (0 : ℂ) r := fun r ⟨w, _, hw⟩ =>
      OnePoint.coe_ne_infty w hw
    refine ⟨(pt '' Metric.closedBall 0 (a * E))ᶜ,
      ((isCompact_closedBall (0 : ℂ) (a * E)).image hcont).isClosed.isOpen_compl,
      by rw [hpp]; exact hpole _, fun K hKc hKU hKp hxK hm => ?_⟩
    obtain ⟨s, hsK, hsV⟩ := hmeet K _ hm
    have h0 : ∀ r ∈ Ioo a (a * E), ∃ w ∈ Metric.sphere (0 : ℂ) r, w ∉ points U := by
      intro r hr
      obtain ⟨w, hw, hwA⟩ := sphere_cross hAc (z := 0) (r := r)
        ⟨q, hqA, y, mem_ball_zero_iff.2 (hya.trans hr.1), hy⟩ ⟨p, hpA, by rw [hpp]; exact hpole r⟩
      exact ⟨w, hw, hbdry w hwA⟩
    have h1 : ∀ r ∈ Ioo a (a * E), ∃ w ∈ Metric.sphere (0 : ℂ) r, w ∈ K := by
      intro r hr
      obtain ⟨w, hw, v, hv, hvw⟩ := sphere_cross (hKp.image pt hcont.continuousOn) (z := 0) (r := r)
        ⟨pt x, ⟨x, hxK, rfl⟩, x, mem_ball_zero_iff.2 (hxa.trans hr.1), rfl⟩
        ⟨s, hsK, fun h => hsV (image_mono (Metric.closedBall_subset_closedBall hr.2.le) h)⟩
      exact ⟨w, hw, hinj hvw ▸ hv⟩
    refine hlog.trans ?_
    have h := ring_capacity hKc hKU ha0 hab h0 h1
    rwa [mul_div_cancel_left₀ E ha0.ne'] at h
  · obtain ⟨z, hz⟩ : ∃ z, pt z = p := OnePoint.ne_infty_iff_exists.1 hpp
    have hxz : x ≠ z := fun h => hp ⟨x, hx, by rw [h, hz]⟩
    have hd : 0 < dist x z := dist_pos.2 hxz
    obtain ⟨b, hb0, hbx, hbq⟩ : ∃ b : ℝ, 0 < b ∧ b < dist x z ∧
        ∀ y, pt y = q → b < dist y z := by
      by_cases hq : ∃ y, pt y = q
      · obtain ⟨y, hy⟩ := hq
        have hyz : y ≠ z := fun h => hqp (by rw [← hy, h, hz])
        have hd' : 0 < dist y z := dist_pos.2 hyz
        have hm : 0 < min (dist x z) (dist y z) := lt_min hd hd'
        refine ⟨min (dist x z) (dist y z) / 2, half_pos hm,
          (half_lt_self hm).trans_le (min_le_left _ _), fun y' hy' => ?_⟩
        have : y' = y := hinj (hy'.trans hy.symm)
        rw [this]
        exact (half_lt_self hm).trans_le (min_le_right _ _)
      · exact ⟨dist x z / 2, half_pos hd, half_lt_self hd, fun y hy => absurd ⟨y, hy⟩ hq⟩
    have ha0 : 0 < b / E := div_pos hb0 hE0
    have hab : b / E < b := div_lt_self hb0 hE1
    have hout : ∀ (w : ℂ) (r : ℝ), r < b → b < dist w z → pt w ∉ pt '' Metric.closedBall z r := by
      rintro w r hr hw ⟨v, hv, hvw⟩
      rw [hinj hvw, Metric.mem_closedBall] at hv
      linarith
    refine ⟨pt '' Metric.ball z (b / E),
      OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball,
      ⟨z, Metric.mem_ball_self ha0, hz⟩, fun K hKc hKU hKp hxK hm => ?_⟩
    obtain ⟨s, ⟨y, hyK, hys⟩, v, hv, hvs⟩ := hmeet K _ hm
    have hya : y ∈ Metric.ball z (b / E) := hinj (hvs.trans hys.symm) ▸ hv
    have h0 : ∀ r ∈ Ioo (b / E) b, ∃ w ∈ Metric.sphere z r, w ∉ points U := by
      intro r hr
      have hqr : q ∉ pt '' Metric.closedBall z r := by
        by_cases hq : ∃ y, pt y = q
        · obtain ⟨y', hy'⟩ := hq
          rw [← hy']
          exact hout y' r hr.2 (hbq y' hy')
        · rintro ⟨w, _, hw⟩
          exact hq ⟨w, hw⟩
      obtain ⟨w, hw, hwA⟩ := sphere_cross hAc (z := z) (r := r)
        ⟨p, hpA, z, Metric.mem_ball_self (ha0.trans hr.1), hz⟩ ⟨q, hqA, hqr⟩
      exact ⟨w, hw, hbdry w hwA⟩
    have h1 : ∀ r ∈ Ioo (b / E) b, ∃ w ∈ Metric.sphere z r, w ∈ K := by
      intro r hr
      obtain ⟨w, hw, v', hv', hvw⟩ := sphere_cross (hKp.image pt hcont.continuousOn) (z := z) (r := r)
        ⟨pt y, ⟨y, hyK, rfl⟩, y, Metric.ball_subset_ball hr.1.le hya, rfl⟩
        ⟨pt x, ⟨x, hxK, rfl⟩, hout x r hr.2 hbx⟩
      exact ⟨w, hw, hinj hvw ▸ hv'⟩
    refine hlog.trans ?_
    have h := ring_capacity hKc hKU ha0 hab h0 h1
    have e : b / (b / E) = E := by
      field_simp
    rwa [e] at h

end IGBlueprint.Lib.N26_3
