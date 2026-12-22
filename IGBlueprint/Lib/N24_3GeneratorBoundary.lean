import IGBlueprint.Lib.N24_3FreeArcCoverage

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- The real part of a normalized logarithmic generator depends
only on the modulus of its inverse map. In particular no choice
of a logarithm through the free arc is needed for boundary decay. -/
theorem generator_real_boundary {h : ℝ} (hh : 0< h) {F Q : ℂ→ℂ}
    (hF : ∀ z∈D,F z=z*Complex.exp (-(h:ℂ)*Q z))
    {q : ℂ} (hq : ‖q‖=1)
    (hmod : Tendsto (fun z=>‖F z‖) (𝓝[D] q) (𝓝 1)) :
    Tendsto (fun z=>(Q z).re) (𝓝[D] q) (𝓝 0) := by
  have hq0 : q≠0 := by intro he;rw [he,norm_zero] at hq;norm_num at hq
  have hnorm : Tendsto (fun z : ℂ=>‖z‖) (𝓝[D] q) (𝓝 1) := by
    rw [←hq]
    exact continuous_norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hdiv := hmod.div hnorm one_ne_zero
  rw [div_one] at hdiv
  have hlo : Tendsto (fun z=>Real.log (‖F z‖/‖z‖)) (𝓝[D] q) (𝓝 0) := by
    simpa only [Real.log_one,Function.comp_def,Pi.div_apply] using (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
  have h := hlo.div_const (-h)
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (isOpen_compl_singleton.mem_nhds hq0)] with z hz hz0
  have hn : ‖z‖≠0 := norm_ne_zero_iff.mpr hz0
  rw [hF z hz,norm_mul,Complex.norm_exp,mul_div_cancel_left₀ _ hn,Real.log_exp]
  simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.neg_im,
    Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
  field_simp

/-- Pointwise free-arc boundary limits give the radial decay
condition uniformly on compact portions of the circle.
The threshold depends on the individual generator. -/
theorem generator_decay_from_boundary {Q : ℂ→ℂ} {p : ℂ} {δ : ℝ}
    (hboundary : ∀ q : ℂ,‖q‖=1→δ/2≤‖q-p‖→
      Tendsto (fun z=>(Q z).re) (𝓝[D] q) (𝓝 0))
    (hδ : 0<δ) :
    ∀ ε>0,∃ r₀<1,∀ z∈D,r₀<‖z‖→δ≤‖z-p‖→(Q z).re<ε := by
  intro ε hε
  by_contra! hn
  have hchoice (n : ℕ) : ∃ z∈D,1-1/((n:ℝ)+2)<‖z‖ ∧ δ≤‖z-p‖ ∧ ε≤(Q z).re := by
    apply hn (1-1/((n:ℝ)+2))
    have h : 0<1/((n:ℝ)+2) := by positivity
    linarith
  choose z hzD hzn hzd hzε using hchoice
  obtain ⟨q,hq,φ,hφ,hlim⟩ := (isCompact_closedBall (0:ℂ) 1).tendsto_subseq
    (fun n=>ball_subset_closedBall (hzD n))
  have hnorm : ‖q‖=1 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 hq) ?_
    have hnlim : Tendsto (fun n=>1-1/((φ n:ℝ)+2)) atTop (𝓝 1) := by
      have h := (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop :
        Tendsto (fun n=>(φ n:ℝ)) atTop atTop)
      have hinv : Tendsto (fun n=>((φ n:ℝ)+2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 h)
      simpa only [one_div,sub_zero] using tendsto_const_nhds.sub hinv
    exact le_of_tendsto_of_tendsto' hnlim (continuous_norm.continuousAt.tendsto.comp hlim)
      (fun n=>(hzn (φ n)).le)
  have hsep : δ≤‖q-p‖ :=
    ge_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hlim.sub tendsto_const_nhds))
      (Eventually.of_forall fun n=>hzd (φ n))
  have hlim' : Tendsto (z∘φ) atTop (𝓝[D] q) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim,Eventually.of_forall fun n=>hzD (φ n)⟩
  have hQlim := (hboundary q hnorm (by linarith)).comp hlim'
  have he := ge_of_tendsto hQlim (Eventually.of_forall fun n=>hzε (φ n))
  linarith

end IGBlueprint.Lib.N24_3
