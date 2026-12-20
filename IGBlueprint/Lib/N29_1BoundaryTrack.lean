import IGBlueprint.Lib.N29_1JacobianBranch

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint IGBlueprint.Lib

/-- The inverse ratio logarithm at a surviving circle trajectory converges with its
full real normalization. The inverse derivative has the same limiting imaginary part. -/
theorem boundary_log_limits {W : Angle} {T : ℝ≥0}
    (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
    {θ : ℝ → ℝ} (hθ : ∀ u ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt θ (-Real.cot ((W u.toNNReal-θ u)/2)) (Icc 0 T) u)
    (hθn : ∀ u ∈ Icc (0 : ℝ) T, Real.sin ((θ u-W u.toNNReal)/2) ≠ 0) :
    Tendsto (logRatio D (radialInv W T) (-(T : ℝ))) (𝓝[D] (cis (θ T)))
      (𝓝 (((θ 0-θ T : ℝ) : ℂ)*Complex.I)) ∧
    Tendsto (fun z => (jacobianIntegral W T z).im) (𝓝[D] (cis (θ T)))
      (𝓝 (θ 0-θ T)) ∧
    Tendsto (radialInv W T) (𝓝[D] (cis (θ T))) (𝓝 (cis (θ 0))) := by
  let b := fun u => cis (θ u)
  have hb (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) :
      HasDerivWithinAt b (radField W u (b u)) (Icc 0 T) u :=
    cis_flow_hasDerivWithinAt (hθ u hu) (hθn u hu)
  have hb1 (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) : b u*cis (-W u.toNNReal) ≠ 1 := by
    intro he
    dsimp [b] at he
    rw [cis_mul_cis,← sub_eq_add_neg] at he
    exact one_sub_cis_ne (hθn u hu) (by rw [he,sub_self])
  have hθc : ContinuousOn θ (Icc 0 (T : ℝ)) := fun u hu => (hθ u hu).continuousWithinAt
  have hFTC : ∫ u in (0 : ℝ)..T, radQ (b u * cis (-W u.toNNReal)) =
      (θ T : ℂ)*Complex.I-(θ 0 : ℂ)*Complex.I := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
      (f := fun u : ℝ => (θ u : ℂ)*Complex.I) T.coe_nonneg ?_ ?_ ?_
    · exact (Complex.continuous_ofReal.comp_continuousOn hθc).mul continuousOn_const
    · intro u hu
      have hu' := Ioo_subset_Icc_self hu
      have hd := (((hθ u hu').hasDerivAt (Icc_mem_nhds hu.1 hu.2)).ofReal_comp).mul_const Complex.I
      rw [← radQ_flow (hθn u hu')] at hd
      exact hd.hasDerivWithinAt
    · exact (radQ_comp_continuousOn (fun u hu => (hb u hu).continuousWithinAt)
        (cis_continuousOn hW) hb1).intervalIntegrable_of_Icc T.coe_nonneg
  have hQ := tracking hW hb hb1
  rw [hFTC,neg_sub,← sub_mul,← Complex.ofReal_sub] at hQ
  have hQim := (Complex.continuous_im.tendsto _).comp hQ
  have hi : (((θ 0-θ T : ℝ) : ℂ)*Complex.I).im = θ 0-θ T := by simp
  rw [hi] at hQim
  have hdiff := logDeriv_logRatio_im_agree hW hθ hθn
  have hJ := hdiff.add hQim
  rw [zero_add] at hJ
  have hJ' : Tendsto (fun z => (jacobianIntegral W T z).im) (𝓝[D] (cis (θ T))) (𝓝 (θ 0-θ T)) := by
    refine hJ.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    change (logDeriv D (radialInv W T) (-(T : ℝ)) z).im -
      (logRatio D (radialInv W T) (-(T : ℝ)) z).im +
      (logRatio D (radialInv W T) (-(T : ℝ)) z).im = _
    rw [sub_add_cancel,logDeriv_eq_jacobianIntegral hW hz]
  have hG' := ((Complex.continuous_exp.tendsto _).comp hQ).mul
    ((continuous_id.tendsto (cis (θ T))).mono_left nhdsWithin_le_nhds)
  change Tendsto (fun z => Complex.exp (logRatio D (radialInv W T) (-(T : ℝ)) z)*z) _
      (𝓝 (cis (θ 0-θ T)*cis (θ T))) at hG'
  rw [cis_mul_cis,sub_add_cancel] at hG'
  have hG'' : Tendsto (radialInv W T) (𝓝[D] (cis (θ T))) (𝓝 (cis (θ 0))) := by
    refine hG'.congr' ?_
    have hne : ∀ᶠ z in 𝓝[D] (cis (θ T)), z ≠ 0 :=
      mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds (show cis (θ T) ≠ 0 from by unfold cis; exact Complex.exp_ne_zero _))
    filter_upwards [self_mem_nhdsWithin,hne] with z hz hn
    rw [(logRatio_radialInv hW).2.2 z hz,if_neg hn,div_mul_cancel₀ _ hn]
  exact ⟨hQ,hJ',hG''⟩

end IGBlueprint.Lib.N29_1
