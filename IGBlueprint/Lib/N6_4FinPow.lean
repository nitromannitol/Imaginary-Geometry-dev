import IGBlueprint.Lib.N6_4FinMob

/-!
# Node 6.4: powers on the closed half-plane

`pw s` is `z ↦ z ^ s` on the sphere. For `0 < s ≤ 1` it is an embedding of the closed half-plane onto
the closed sector of opening `s π`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.Lib.N6_4Fin

open IGBlueprint

/-- The power map of the sphere. -/
def pw (s : ℝ) : SphereMap := fun x => x.elim pole (fun z : ℂ => pt (z ^ (s : ℂ)))

theorem pw_pt (s : ℝ) (z : ℂ) : pw s (pt z) = pt (z ^ (s : ℂ)) := rfl
theorem pw_pole (s : ℝ) : pw s pole = pole := rfl

variable {s : ℝ}

theorem log_cpow (hs : 0 < s) (hs1 : s ≤ 1) {z : ℂ} (hz : z ≠ 0) (hi : 0 ≤ z.im) :
    Complex.log (z ^ (s : ℂ)) = s * Complex.log z := by
  have h0 := Complex.arg_nonneg_iff.2 hi
  have h1 := Complex.arg_le_pi z
  have him : (Complex.log z * s).im = z.arg * s := by simp [Complex.log_im]
  rw [Complex.cpow_def_of_ne_zero hz, Complex.log_exp, mul_comm]
  · rw [him]
    nlinarith [Real.pi_pos]
  · rw [him]
    nlinarith [Real.pi_pos]

theorem cpow_ne {z : ℂ} (hz : z ≠ 0) : z ^ (s : ℂ) ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero hz]
  exact Complex.exp_ne_zero _

theorem arg_cpow (hs : 0 < s) (hs1 : s ≤ 1) {z : ℂ} (hz : z ≠ 0) (hi : 0 ≤ z.im) :
    (z ^ (s : ℂ)).arg = s * z.arg := by
  have h := congrArg Complex.im (log_cpow hs hs1 hz hi)
  simpa [Complex.log_im] using h

theorem cpow_injOn (hs : 0 < s) (hs1 : s ≤ 1) {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im)
    (h : z ^ (s : ℂ) = w ^ (s : ℂ)) : z = w := by
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  by_cases hz0 : z = 0
  · by_contra hne
    have hw0 : w ≠ 0 := fun h' => hne (hz0.trans h'.symm)
    rw [hz0, Complex.zero_cpow hsC] at h
    exact cpow_ne hw0 h.symm
  · by_cases hw0 : w = 0
    · rw [hw0, Complex.zero_cpow hsC] at h
      exact absurd h (cpow_ne hz0)
    · have h1 := log_cpow hs hs1 hz0 hz
      rw [h, log_cpow hs hs1 hw0 hw] at h1
      have h2 := mul_left_cancel₀ hsC h1
      rw [← Complex.exp_log hz0, ← h2, Complex.exp_log hw0]

theorem cpow_im_pos (hs : 0 < s) (hs1 : s ≤ 1) {z : ℂ} (hz : 0 < z.im) :
    0 < (z ^ (s : ℂ)).im := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have h1 : 0 < z.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz.le) fun h =>
    hz.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
  have h2 : z.arg < π := lt_of_le_of_ne (Complex.arg_le_pi z) fun h =>
    hz.ne' (Complex.arg_eq_pi_iff.1 h).2
  have h3 := arg_cpow hs hs1 hz0 hz.le
  have h4 : 0 < Real.sin (z ^ (s : ℂ)).arg := by
    rw [h3]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  rw [Complex.sin_arg] at h4
  exact (div_pos_iff_of_pos_right (norm_pos_iff.2 (cpow_ne hz0))).1 h4

theorem cpow_im_nonneg (hs : 0 < s) (hs1 : s ≤ 1) {z : ℂ} (hz : 0 ≤ z.im) :
    0 ≤ (z ^ (s : ℂ)).im := by
  by_cases hz0 : z = 0
  · rw [hz0, Complex.zero_cpow (by exact_mod_cast hs.ne')]
    simp
  · rw [← Complex.arg_nonneg_iff, arg_cpow hs hs1 hz0 hz]
    exact mul_nonneg hs.le (Complex.arg_nonneg_iff.2 hz)

theorem im_of_closure {z : ℂ} (h : pt z ∈ closure half) : 0 ≤ z.im := N1_1.mem_closure_half h

theorem pw_injOn (hs : 0 < s) (hs1 : s ≤ 1) : InjOn (pw s) (closure half) := by
  intro x hx y hy h
  rcases N5_2Fin.closure_half_cases hx with rfl | ⟨z, hz, rfl⟩ <;>
    rcases N5_2Fin.closure_half_cases hy with rfl | ⟨w, hw, rfl⟩
  · rfl
  · exact absurd h.symm (OnePoint.coe_ne_infty _)
  · exact absurd h (OnePoint.coe_ne_infty _)
  · exact congrArg pt (cpow_injOn hs hs1 hz hw (OnePoint.coe_injective h))

theorem pw_half (hs : 0 < s) (hs1 : s ≤ 1) : MapsTo (pw s) half half := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨_, cpow_im_pos hs hs1 hz, rfl⟩

theorem pw_closure (hs : 0 < s) (hs1 : s ≤ 1) : MapsTo (pw s) (closure half) (closure half) := by
  intro x hx
  rcases N5_2Fin.closure_half_cases hx with rfl | ⟨z, hz, rfl⟩
  · exact hx
  · exact N4_5.pt_mem_closure_half (cpow_im_nonneg hs hs1 hz)

theorem continuousWithinAt_arg {z : ℂ} (hz : z ≠ 0) :
    ContinuousWithinAt Complex.arg {w : ℂ | 0 ≤ w.im} z := by
  by_cases h : z.arg = π
  · obtain ⟨h1, h2⟩ := Complex.arg_eq_pi_iff.1 h
    exact Complex.continuousWithinAt_arg_of_re_neg_of_im_zero h1 h2
  · refine (Complex.continuousAt_arg ?_).continuousWithinAt
    rw [Complex.mem_slitPlane_iff_arg]
    exact ⟨h, hz⟩

theorem continuousWithinAt_cpow (hs : 0 < s) (z : ℂ) :
    ContinuousWithinAt (fun w : ℂ => w ^ (s : ℂ)) {w : ℂ | 0 ≤ w.im} z := by
  by_cases hz : z = 0
  · rw [hz]
    refine ContinuousAt.continuousWithinAt ?_
    have := Complex.continuousAt_cpow_zero_of_re_pos (z := (s : ℂ)) (by simpa using hs)
    exact this.comp (f := fun w : ℂ => (w, (s : ℂ))) (x := 0) (by fun_prop)
  · have h1 : ContinuousWithinAt Complex.log {w : ℂ | 0 ≤ w.im} z := by
      unfold Complex.log
      refine ContinuousWithinAt.add ?_ ?_
      · exact (Complex.continuous_ofReal.continuousAt.comp
          ((Real.continuousAt_log (norm_ne_zero_iff.2 hz)).comp
            continuous_norm.continuousAt)).continuousWithinAt
      · exact (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
          (continuousWithinAt_arg hz)).mul continuousWithinAt_const
    have h2 := (Complex.continuous_exp.continuousAt.comp_continuousWithinAt
      (h1.mul (continuousWithinAt_const (b := (s : ℂ)))))
    refine h2.congr_of_eventuallyEq ?_ (Complex.cpow_def_of_ne_zero hz _)
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz)] with w hw
    exact Complex.cpow_def_of_ne_zero hw _

theorem norm_cpow (hs : 0 < s) (z : ℂ) : ‖z ^ (s : ℂ)‖ = ‖z‖ ^ s := by
  by_cases hz : z = 0
  · rw [hz, Complex.zero_cpow (by exact_mod_cast hs.ne'), norm_zero, Real.zero_rpow hs.ne']
  · rw [Complex.norm_cpow_of_ne_zero hz]
    simp

theorem within_pt (z : ℂ) : 𝓝[closure half] (pt z) ≤ map pt (𝓝[{w : ℂ | 0 ≤ w.im}] z) := by
  have e : 𝓝 (pt z) = map pt (𝓝 z) := OnePoint.nhds_coe_eq z
  rw [nhdsWithin, nhdsWithin, e]
  intro A hA
  rw [mem_map, mem_inf_principal] at hA
  rw [mem_inf_principal, mem_map]
  filter_upwards [hA] with w hw hw'
  exact hw (im_of_closure hw')

theorem continuousOn_pw (hs : 0 < s) : ContinuousOn (pw s) (closure half) := by
  intro x hx
  rcases N5_2Fin.closure_half_cases hx with rfl | ⟨z, hz, rfl⟩
  · refine ContinuousAt.continuousWithinAt ?_
    rw [show ContinuousAt (pw s) pole ↔ Tendsto (pw s) (𝓝 (OnePoint.infty : Sph)) (𝓝 (pw s pole))
      from Iff.rfl, OnePoint.tendsto_nhds_infty]
    intro t ht
    have h1 : (OnePoint.some ⁻¹' t : Set ℂ)ᶜ ⊆ (OnePoint.some ⁻¹' t : Set ℂ)ᶜ := Subset.rfl
    obtain ⟨u, hu, huo, hus⟩ := mem_nhds_iff.1 ht
    have hK : IsCompact (OnePoint.some ⁻¹' u : Set ℂ)ᶜ := (OnePoint.isOpen_iff_of_mem hus).1 huo |>.2
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    refine ⟨(mem_of_mem_nhds ht : pw s pole ∈ t), Metric.closedBall 0 ((max R 0 + 1) ^ (1 / s)),
      Metric.isClosed_closedBall, isCompact_closedBall _ _, ?_⟩
    intro w hw
    have hw' : (max R 0 + 1) ^ (1 / s) < ‖w‖ := by simpa using hw
    have h3 : max R 0 + 1 < ‖w ^ (s : ℂ)‖ := by
      rw [norm_cpow hs]
      have h0 : 0 ≤ max R 0 + 1 := by positivity
      have := Real.rpow_lt_rpow (Real.rpow_nonneg h0 _) hw' hs
      rwa [← Real.rpow_mul h0, one_div, inv_mul_cancel₀ hs.ne', Real.rpow_one] at this
    show pt (w ^ (s : ℂ)) ∈ t
    refine hu ?_
    by_contra hn
    have := hR _ hn
    linarith [le_max_left R 0]
  · have h1 := (OnePoint.continuous_coe (X := ℂ)).continuousAt.comp_continuousWithinAt
      (continuousWithinAt_cpow hs z)
    have h2 : Tendsto (fun w : ℂ => pw s (pt w)) (𝓝[{w : ℂ | 0 ≤ w.im}] z) (𝓝 (pw s (pt z))) := h1
    exact Tendsto.mono_left (tendsto_map'_iff.2 h2) (within_pt z)

/-- The points of the closed sector are values of the power. -/
theorem exists_cpow (hs : 0 < s) {w : ℂ} (hw : w ≠ 0) (hi : 0 ≤ w.im)
    (ha : w.arg ≤ s * π) : ∃ z : ℂ, z ≠ 0 ∧ 0 ≤ z.im ∧ z.arg = w.arg / s ∧ z ^ (s : ℂ) = w := by
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  set z := Complex.exp (Complex.log w / s) with hz
  have him : (Complex.log w / s).im = w.arg / s := by
    rw [show (Complex.log w / s) = Complex.log w * ((s⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    rw [Complex.im_mul_ofReal, Complex.log_im, div_eq_mul_inv]
  have h0 := Complex.arg_nonneg_iff.2 hi
  have h1 : 0 ≤ w.arg / s := by positivity
  have h2 : w.arg / s ≤ π := by rw [div_le_iff₀ hs]; linarith
  have hl : Complex.log z = Complex.log w / s :=
    Complex.log_exp (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; exact h2)
  have harg : z.arg = w.arg / s := by
    rw [← Complex.log_im, hl, him]
  refine ⟨z, Complex.exp_ne_zero _, ?_, harg, ?_⟩
  · rw [← Complex.arg_nonneg_iff, harg]
    exact h1
  · rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), hl, div_mul_cancel₀ _ hsC,
      Complex.exp_log hw]

theorem diff_cpow : DifferentiableOn ℂ (fun z : ℂ => z ^ (s : ℂ)) H := by
  intro z hz
  have hz' : 0 < z.im := hz
  exact (DifferentiableAt.cpow_const differentiableAt_id
    (Or.inr hz'.ne')).differentiableWithinAt

theorem cpow_real {x : ℝ} (hx : 0 ≤ x) : ((x : ℂ)) ^ (s : ℂ) = ((x ^ s : ℝ) : ℂ) :=
  (Complex.ofReal_cpow hx s).symm

end IGBlueprint.Lib.N6_4Fin
