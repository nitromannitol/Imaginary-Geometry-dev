import IGBlueprint.Lib.PrintedP16CutoffStatements

/-!
# Components cut off by the path: the small harmonic measure (`K4`)

The set of angles at which `F (cis u)` is the tip is null, and the set of angles at which `psi`
is not known to extend has measure which tends to `0`. The second part uses `K2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.Cutoff

theorem cis_mem_circle (u : ℝ) : cis u ∈ circle := by
  show cis u ∈ sphere (0 : ℂ) 1
  rw [mem_sphere_zero_iff_norm]
  exact Complex.norm_exp_ofReal_mul_I u

theorem continuous_cis : Continuous cis := by
  unfold cis
  fun_prop

theorem closure_D_eq : closure D = closedBall (0 : ℂ) 1 := by
  show closure (ball (0 : ℂ) 1) = closedBall 0 1
  exact closure_ball _ one_ne_zero

theorem continuous_comp_cis {F : ℂ → ℂ} (hF : ContinuousOn F (closure D)) :
    Continuous fun u : ℝ => F (cis u) := by
  refine hF.comp_continuous continuous_cis fun u => ?_
  rw [closure_D_eq]
  exact sphere_subset_closedBall (cis_mem_circle u)

/-- A function of the disk algebra without zeros in the disk vanishes at almost no boundary
point. -/
theorem volume_boundary_eq_zero {F : ℂ → ℂ} {w : ℂ} (hc : ContinuousOn F (closure D))
    (hd : DifferentiableOn ℂ F D) (hw : ∀ x ∈ D, F x ≠ w) :
    volume {u ∈ Ico (0 : ℝ) (2 * π) | F (cis u) = w} = 0 := by
  set Z := {u ∈ Ico (0 : ℝ) (2 * π) | F (cis u) = w} with hZdef
  have hZm : MeasurableSet Z :=
    measurableSet_Ico.inter (isClosed_eq (continuous_comp_cis hc) continuous_const).measurableSet
  have hZsub : Z ⊆ Ico (0 : ℝ) (2 * π) := fun u hu => hu.1
  have hZfin : volume Z ≠ ∞ := measure_ne_top_of_subset hZsub measure_Ico_lt_top.ne
  by_contra hZ
  have hv : 0 < volume.real Z := ENNReal.toReal_pos hZ hZfin
  have hD : IsOpen D := isOpen_ball
  set g : ℂ → ℂ := fun z => F z - w with hgdef
  have hg0 : ∀ x ∈ D, g x ≠ 0 := fun x hx => sub_ne_zero.2 (hw x hx)
  have hga : AnalyticOnNhd ℂ g D := (hd.sub_const w).analyticOnNhd hD
  have hgc : ContinuousOn g (closedBall (0 : ℂ) 1) := closure_D_eq ▸ hc.sub continuousOn_const
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hgc
  have h0D : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hM0 : ‖g 0‖ ≤ M := hM 0 (mem_closedBall_self zero_le_one)
  have hMnn : 0 ≤ M := (norm_nonneg _).trans hM0
  set C := Real.log (M + 1) with hC
  have hCnn : 0 ≤ C := Real.log_nonneg (by linarith)
  have hCg : Real.log ‖g 0‖ ≤ C :=
    Real.log_le_log (norm_pos_iff.2 (hg0 0 h0D)) (by linarith)
  set K := (2 * π * (C - Real.log ‖g 0‖) + 1) / volume.real Z with hK
  have hKpos : 0 < K := by
    have : 0 ≤ 2 * π * (C - Real.log ‖g 0‖) :=
      mul_nonneg Real.two_pi_pos.le (sub_nonneg.2 hCg)
    exact div_pos (by linarith) hv
  set δ := Real.exp (-K) with hδ
  have hδpos : 0 < δ := Real.exp_pos _
  have hδ1 : δ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hlogδ : Real.log δ = -K := Real.log_exp _
  -- the truncated logarithm on the circle of radius `r`
  set p : ℝ → ℝ := fun r => max 0 (min r 1) with hp
  have hpmem : ∀ r θ, circleMap 0 (p r) θ ∈ closedBall (0 : ℂ) 1 := by
    intro r θ
    rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_right _ _)
  set H : ℝ → ℝ → ℝ := fun r θ => Real.log (max ‖g (circleMap 0 (p r) θ)‖ δ) with hH
  have hHc : Continuous (Function.uncurry H) := by
    have h1 : Continuous fun q : ℝ × ℝ => circleMap 0 (p q.1) q.2 := by
      simp only [circleMap, hp]
      fun_prop
    have h2 : Continuous fun q : ℝ × ℝ => g (circleMap 0 (p q.1) q.2) :=
      hgc.comp_continuous h1 fun q => hpmem q.1 q.2
    exact (h2.norm.max continuous_const).log fun q => (lt_max_of_lt_right hδpos).ne'
  set Φ : ℝ → ℝ := fun r => ∫ θ in (0 : ℝ)..2 * π, H r θ with hΦ
  have hΦc : Continuous Φ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hHc 0 (2 * π)
  -- Jensen inside the disk
  have hin : ∀ r ∈ Ioo (0 : ℝ) 1, 2 * π * Real.log ‖g 0‖ ≤ Φ r := by
    intro r hr
    have hpr : p r = r := by
      simp only [hp, min_eq_left hr.2.le, max_eq_right hr.1.le]
    have hsub : closedBall (0 : ℂ) |r| ⊆ D := by
      rw [abs_of_pos hr.1]
      exact closedBall_subset_ball hr.2
    have hJ := AnalyticOnNhd.circleAverage_log_norm_of_ne_zero (c := 0) (R := r)
      (g := g) (hga.mono hsub) fun u hu => hg0 u (hsub hu)
    rw [Real.circleAverage_def, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ Real.two_pi_pos.ne'] at hJ
    rw [← hJ]
    have hcont : Continuous fun θ => g (circleMap 0 r θ) := by
      refine hgc.comp_continuous (continuous_circleMap _ _) fun θ => ?_
      have := hpmem r θ
      rwa [hpr] at this
    have hne : ∀ θ, g (circleMap 0 r θ) ≠ 0 := fun θ =>
      hg0 _ (hsub (sphere_subset_closedBall (circleMap_mem_sphere' 0 r θ)))
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le ?_ ?_ fun θ _ => ?_
    · exact (hcont.norm.log fun θ => (norm_pos_iff.2 (hne θ)).ne').intervalIntegrable _ _
    · exact (hHc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    · simp only [hH, hpr]
      exact Real.log_le_log (norm_pos_iff.2 (hne θ)) (le_max_left _ _)
  have hlim : 2 * π * Real.log ‖g 0‖ ≤ Φ 1 := by
    have h1 : Tendsto Φ (𝓝[<] (1 : ℝ)) (𝓝 (Φ 1)) :=
      hΦc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr using hin r hr
  -- the boundary circle
  have hle : ∀ θ ∈ Ico (0 : ℝ) (2 * π), H 1 θ ≤ C + Z.indicator (fun _ => -K) θ := by
    intro θ hθ
    have hp1 : p 1 = 1 := by simp [hp]
    have hcm : circleMap 0 1 θ = cis θ := by simp [circleMap, cis]
    by_cases hθZ : θ ∈ Z
    · have h0 : g (cis θ) = 0 := sub_eq_zero.2 hθZ.2
      rw [indicator_of_mem hθZ]
      simp only [hH, hp1, hcm, h0, norm_zero, max_eq_right hδpos.le, hlogδ]
      linarith
    · rw [indicator_of_notMem hθZ, add_zero]
      simp only [hH, hC]
      refine Real.log_le_log (lt_max_of_lt_right hδpos) (max_le ?_ (by linarith))
      exact (hM _ (hpmem 1 θ)).trans (by linarith)
  have hint : Φ 1 ≤ 2 * π * C - K * volume.real Z := by
    have hHi : IntegrableOn (H 1) (Ico (0 : ℝ) (2 * π)) :=
      ((hHc.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
        (a := 0) (b := 2 * π)).mono_set Ico_subset_Icc_self
    have hCi : IntegrableOn (fun _ : ℝ => C) (Ico (0 : ℝ) (2 * π)) :=
      integrableOn_const measure_Ico_lt_top.ne
    have hIi : IntegrableOn (Z.indicator fun _ : ℝ => -K) (Ico (0 : ℝ) (2 * π)) :=
      (integrableOn_const measure_Ico_lt_top.ne).indicator hZm
    have h2 := setIntegral_mono_on (g := fun θ => C + Z.indicator (fun _ => -K) θ) hHi
      (hCi.add hIi) measurableSet_Ico hle
    have h3 : Φ 1 = ∫ θ in Ico (0 : ℝ) (2 * π), H 1 θ := by
      rw [hΦ]
      simp only
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ico_eq_integral_Ioc]
    have h4 : (∫ θ in Ico (0 : ℝ) (2 * π), (C + Z.indicator (fun _ => -K) θ))
        = 2 * π * C - K * volume.real Z := by
      rw [integral_add hCi hIi, setIntegral_indicator hZm, inter_eq_right.2 hZsub,
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
        Real.volume_real_Ico_of_le Real.two_pi_pos.le]
      ring
    rw [h3, ← h4]
    exact h2
  have hKv : K * volume.real Z = 2 * π * (C - Real.log ‖g 0‖) + 1 := by
    rw [hK, div_mul_cancel₀ _ hv.ne']
  linarith

/-- `K4` from `K2`. -/
theorem k4_of (h2 : K2) : K4 := by
  intro e F S hcut
  have hcut' := hcut
  obtain ⟨hgeo, V, ⟨⟨z0, _, hVeq⟩, _⟩, ⟨hFc, hFd, _, hFim⟩, _, _⟩ := hcut'
  have hηc : ContinuousOn e.η (Iic S) := hgeo.2.2.1
  have hmiss : ∀ x ∈ D, F x ≠ e.η S := by
    intro x hx hxS
    have hxV : F x ∈ V := hFim ▸ mem_image_of_mem F hx
    rw [hVeq] at hxV
    have hout : F x ∈ e.outside S := connectedComponentIn_subset _ _ hxV
    exact hout (hxS ▸ mem_insert_of_mem _ (mem_image_of_mem _ (mem_Iic.2 le_rfl)))
  have hZ : volume {u ∈ Ico 0 fullTurn | F (cis u) = e.η S} = 0 :=
    volume_boundary_eq_zero hFc hFd hmiss
  refine ⟨hZ, ?_⟩
  set A : ℝ → Set ℝ := fun t => {u ∈ Ico 0 fullTurn | F (cis u) ∈ e.η '' Icc t S} with hA
  set s : ℝ → Set ℝ := fun r => A (S - r) with hs
  have hsm : ∀ r > (0 : ℝ), NullMeasurableSet (s r) volume := by
    intro r _
    have hK : IsCompact (e.η '' Icc (S - r) S) :=
      isCompact_Icc.image_of_continuousOn (hηc.mono Icc_subset_Iic_self)
    exact (measurableSet_Ico.inter
      (hK.isClosed.preimage (continuous_comp_cis hFc)).measurableSet).nullMeasurableSet
  have hsmono : ∀ i j : ℝ, 0 < i → i ≤ j → s i ⊆ s j := by
    intro i j _ hij u hu
    exact ⟨hu.1, image_mono (Icc_subset_Icc_left (by linarith)) hu.2⟩
  have hfin : ∃ r > (0 : ℝ), volume (s r) ≠ ∞ :=
    ⟨1, one_pos, measure_ne_top_of_subset (fun u hu => hu.1) measure_Ico_lt_top.ne⟩
  have hinter : (⋂ r > (0 : ℝ), s r) ⊆ {u ∈ Ico 0 fullTurn | F (cis u) = e.η S} := by
    intro u hu
    rw [mem_iInter₂] at hu
    refine ⟨(hu 1 one_pos).1, dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)⟩
    obtain ⟨d, hd, hclose⟩ := Metric.continuousWithinAt_iff.1
      (hηc S (mem_Iic.2 le_rfl)) ε hε
    obtain ⟨x, hx, hxu⟩ := (hu (d / 2) (by linarith)).2
    have hxS : dist x S < d := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    rw [← hxu, zero_add]
    exact (hclose (mem_Iic.2 hx.2) hxS).le
  have hlim := tendsto_measure_biInter_gt (μ := volume) hsm hsmono hfin
  rw [measure_mono_null hinter hZ] at hlim
  have hsub : Tendsto (fun t => S - t) (𝓝[<] S) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun t => S - t) (𝓝 S) (𝓝 (S - S)) := tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.2 (mem_Iio.1 ht)
  have hAlim : Tendsto (fun t => volume (A t)) (𝓝[<] S) (𝓝 0) :=
    (hlim.comp hsub).congr fun t => by simp only [Function.comp, hs, sub_sub_cancel]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hAlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine measure_mono fun u hu => ⟨hu.1, ?_⟩
  by_contra hcon
  exact hu.2 ((h2 e F S t hcut (mem_Iio.1 ht)).2.2.2.2 (cis u) (cis_mem_circle u) hcon)

end IGBlueprint.PrintedIV.Cutoff
