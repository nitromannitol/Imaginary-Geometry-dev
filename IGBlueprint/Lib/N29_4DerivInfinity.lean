import IGBlueprint.Lib.N29_4HydroRead

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped NNReal

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.ConformalImage

/-- The second order derivative at the upper end records twice the actual
half-capacity. This is the derivative of the analytic chart at reciprocal zero. -/
theorem actual_deriv_second {a : HalfPath} (ha : a.valid) (t : ℝ≥0) :
    Tendsto (fun r : ℝ => (r : ℂ)^2*(deriv (a.g t) (r*I)-1)) atTop (𝓝 (2*(a.cap t : ℂ))) := by
  have hK := prefix_hull ha t
  have hg := actual_mapOut ha t
  obtain ⟨B,hB⟩ := hK.2.1.subset_closedBall (0 : ℂ)
  let R := max B 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsub : fillH (a.track t) ⊆ closedBall ((0 : ℝ) : ℂ) R := by
    simpa using hB.trans (closedBall_subset_closedBall (le_max_left B 1))
  let k := kfun (a.g t) 0
  have hk : DifferentiableOn ℂ k (ball 0 R⁻¹) := differentiableOn_kfun hK hg hR hsub
  have hk0 : HasDerivAt k (2*(a.cap t : ℂ)) 0 := by
    have hd := hasDerivAt_kfun_zero hK hg hR hsub
    have hcap : HPHull.hcap ⟨fillH (a.track t),hK⟩ = 2*(a.cap t : ℝ) :=
      (N29_3.two_mul_eq_hcap ha.1 ((n29_3 a ha).1 t) hK).symm
    rw [hcap] at hd
    push_cast at hd
    exact hd
  have hinv : Tendsto (fun r : ℝ => ((r : ℂ)*I)⁻¹) atTop (𝓝 0) := by
    have h := (continuous_ofReal.tendsto (0 : ℝ)).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    simpa [Function.comp_def,mul_inv,inv_I,mul_comm] using h.mul_const (-I)
  have hd := ((hk.deriv isOpen_ball).continuousOn.continuousAt (ball_mem_nhds 0 (inv_pos.2 hR))).tendsto.comp hinv
  rw [hk0.deriv] at hd
  refine hd.congr' ?_
  filter_upwards [eventually_gt_atTop R] with r hr
  have hr0 := hR.trans hr
  let z := (r : ℂ)*I
  have hzH : 0 < z.im := by dsimp [z]; simpa [mul_im] using hr0
  have hzN : ‖z‖ = r := by simp [z,norm_mul,abs_of_pos hr0]
  have hzne : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hzN]; exact hr0.ne')
  have hzInv : z⁻¹ ∈ ball (0 : ℂ) R⁻¹ := by
    rw [mem_ball_zero_iff,norm_inv,hzN]
    exact inv_strictAnti₀ hR hr
  have hkd := (hk.differentiableAt (isOpen_ball.mem_nhds hzInv)).hasDerivAt.comp z (hasDerivAt_inv hzne)
  have hEq : (fun u => k u⁻¹) =ᶠ[𝓝 z] fun u => a.g t u-u := by
    filter_upwards [(continuous_im.tendsto z).eventually (lt_mem_nhds hzH)] with u hu
    have hune : u ≠ 0 := by intro he; rw [he,zero_im] at hu; exact (lt_irrefl _) hu
    change kfun (a.g t) 0 u⁻¹ = _
    rw [kfun_of_ne _ _ (inv_ne_zero hune),inv_inv,ofReal_zero,zero_add,reflectMapOut_of_pos _ hu]
  have hderiv := (hkd.congr_of_eventuallyEq hEq.symm).deriv
  have hzE : z ∈ a.exterior t := by
    rw [exterior_eq_fill ha]
    exact ⟨hzH,notMem_of_lt_norm_sub hsub (by rw [ofReal_zero,sub_zero,hzN]; exact hr)⟩
  have hdiff : DifferentiableAt ℂ (a.g t) z := hg.1.1.differentiableAt (by
    apply hK.isOpen.mem_nhds
    rw [exterior_eq_fill ha] at hzE
    exact hzE)
  have hdec : deriv (fun u => a.g t u-u) z = deriv (a.g t) z-1 :=
    (hdiff.hasDerivAt.sub (hasDerivAt_id z)).deriv
  rw [hdec] at hderiv
  change deriv k z⁻¹ = (r : ℂ)^2*(deriv (a.g t) z-1)
  rw [hderiv]
  dsimp [z]
  have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  field_simp [hrne, I_ne_zero]
  ring
  rw [I_sq,neg_one_mul]

end IGBlueprint.Lib.N29_4
