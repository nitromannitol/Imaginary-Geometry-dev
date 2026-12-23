import IGBlueprint.Lib.N24_3FinCont

/-!
# Node 72.0: hulls which are star shaped about the source

For such a hull the argument of `w R' / R` (`R` the reciprocal exterior chart) stays in `[-π/2, π/2]` (`star_arg`). Used to fix the sheet
of the image of a ray under a conformal chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N72_0Fin.Cov

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N21_3 (chart puncDisc recipChart HConv)

/-- Star shaped about `0`. -/
def Star (S : Set ℂ) : Prop := ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * x ∈ S

theorem star_out {S : Set ℂ} (hs : Star S) {z : ℂ} (hz : z ∉ S) {u : ℝ} (hu : 1 ≤ u) : (u : ℂ) * z ∉ S := by
  intro h
  have hu0 : 0 < u := by linarith
  have h1 := hs _ h u⁻¹ ⟨by positivity, inv_le_one_of_one_le₀ hu⟩
  refine hz ?_
  convert h1 using 1
  have : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu0.ne'
  push_cast; field_simp

theorem star_ext {S : Set ℂ} (h : Hull S) (hs : Star S) {z : ℂ} (hz : z ∉ S) : z ∈ ext S := by
  have hz0 : z ≠ 0 := fun h0 => hz (h0 ▸ h.zero)
  set A : Set Sph := (fun u : ℝ => pt ((u : ℂ) * z)) '' Ici 1
  have hc : Continuous fun u : ℝ => pt ((u : ℂ) * z) :=
    OnePoint.continuous_coe.comp (Complex.continuous_ofReal.mul continuous_const)
  have hA : IsPreconnected A := isPreconnected_Ici.image _ hc.continuousOn
  have ht : Tendsto (fun u : ℝ => pt ((u : ℂ) * z)) atTop (𝓝 pole) := by
    have h1 : Tendsto (fun u : ℝ => (u : ℂ) * z) atTop (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      have h2 : Tendsto (fun u : ℝ => u * ‖z‖) atTop atTop := tendsto_id.atTop_mul_const (norm_pos_iff.2 hz0)
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with u hu
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu]
    have h3 := (OnePoint.tendsto_coe_infty (X := ℂ))
    rw [coclosedCompact_eq_cocompact] at h3
    exact h3.comp h1
  have hcl : pole ∈ closure A := mem_closure_of_tendsto ht (by
    filter_upwards [eventually_ge_atTop 1] with u hu using ⟨u, hu, rfl⟩)
  have hB : IsPreconnected (insert pole A) := hA.subset_closure (subset_insert _ _) (insert_subset hcl subset_closure)
  have hsub : insert pole A ⊆ (pt '' S)ᶜ := by
    refine insert_subset (by rintro ⟨x, -, hx⟩; exact OnePoint.coe_ne_infty _ hx) ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨x, hx, he⟩
    exact star_out hs hz hu (OnePoint.coe_injective he ▸ hx)
  exact hB.subset_connectedComponentIn (mem_insert _ _) hsub (mem_insert_of_mem _ ⟨1, mem_Ici.2 le_rfl, by simp⟩)

/-- **Schwarz.** Going out along a ray lowers the modulus of the exterior coordinate. -/
theorem star_norm {S : Set ℂ} (h : Hull S) (hs : Star S) {u : ℝ} (hu : 1 ≤ u) {w : ℂ} (hw : w ∈ (puncDisc : Set ℂ)) :
    ‖J S (u * F S w)‖ ≤ ‖w‖ := by
  have hu0 : (0 : ℝ) < u := by linarith
  let ψ : ℂ → ℂ := fun w => if w = 0 then 0 else J S (u * F S w)
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hmem : ∀ w ∈ (puncDisc : Set ℂ), (u : ℂ) * F S w ∈ ext S := fun w hw =>
    star_ext h hs (star_out hs (Hull.ext_disjoint (h.F_mem hw)) hu)
  have hd : DifferentiableOn ℂ (fun w => J S (u * F S w)) (puncDisc : Set ℂ) :=
    h.J_diff.comp (h.F_diff.const_mul _) hmem
  have hd' : DifferentiableOn ℂ ψ (ball 0 1 \ {0}) := hd.congr fun w hw => ite_eq_right hw.2
  have hinf : Tendsto (fun w => (u : ℂ) * F S w) (𝓝[≠] 0) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    set c := Real.exp (capOf S)
    have hc : 0 < c := Real.exp_pos _
    have h1 : Tendsto (fun w : ℂ => c/‖w‖ - 5*c) (𝓝[≠] 0) atTop := by
      refine tendsto_atTop_add_const_right _ _ ?_
      have h2 : Tendsto (fun w : ℂ => ‖w‖) (𝓝[≠] 0) (𝓝[>] 0) := tendsto_norm_nhdsNE_zero
      simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.comp h2).const_mul_atTop hc
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with w hw0 hw1
    have h2 := h.F_est (w := w) (by simpa using (mem_ball_zero_iff.1 hw1).le) hw0
    have h3 : ‖(c : ℂ)/w‖ = c/‖w‖ := by simp [abs_of_pos hc]
    have h4 := norm_sub_norm_le ((c : ℂ)/w) (F S w)
    rw [norm_sub_rev] at h2
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0.le]
    have h5 : ‖F S w‖ ≤ u * ‖F S w‖ := le_mul_of_one_le_left (norm_nonneg _) hu
    linarith
  have hc0 : ContinuousAt ψ 0 := by
    refine continuousAt_iff_punctured_nhds.2 ?_
    rw [hψ0]
    refine (h.J_tendsto_inf.comp hinf).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (ite_eq_right (show w ≠ 0 from hw)).symm
  have hdψ : DifferentiableOn ℂ ψ (ball 0 1) :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds _ one_pos)).1 ⟨hd', hc0⟩
  have hmaps : MapsTo ψ (ball 0 1) (ball 0 1) := by
    intro w hw
    by_cases h0 : w = 0
    · simp [ψ, h0]
    · have := (h.J_mem (hmem w ⟨hw, h0⟩)).1
      simpa [ψ, h0] using this
  have h9 := Complex.norm_le_norm_of_mapsTo_ball hdψ (hmaps.mono_right ball_subset_closedBall) hψ0 (z := w)
    (by simpa using (mem_punc.1 hw).1)
  simpa [ψ, (mem_punc.1 hw).2] using h9

/-- The derivative at the hull. -/
theorem star_re {S : Set ℂ} (h : Hull S) (hs : Star S) {w : ℂ} (hw : w ∈ (puncDisc : Set ℂ)) :
    (F S w * (w * deriv (F S) w)⁻¹).re ≤ 0 := by
  set z := F S w
  have hz := h.F_mem hw
  have hJ := h.J_deriv hz
  rw [h.J_F hw] at hJ
  have hw0 : w ≠ 0 := (mem_punc.1 hw).2
  set d := (deriv (F S) w)⁻¹
  have h1 : HasDerivAt (fun u : ℝ => J S (u * z)) (d * z) 1 := by
    have h2 : HasDerivAt (fun u : ℂ => J S (u * z)) (d * z) ((1 : ℝ) : ℂ) := by
      have h3 : HasDerivAt (fun u : ℂ => u * z) z ((1 : ℝ) : ℂ) := by simpa using (hasDerivAt_id ((1 : ℝ) : ℂ)).mul_const z
      exact HasDerivAt.comp (h₂ := J S) _ (by simpa using hJ) h3
    exact h2.comp_ofReal
  have h4 := h1.norm_sq
  have h5 : ‖J S (((1 : ℝ) : ℂ) * z)‖ ^ 2 = ‖w‖ ^ 2 := by rw [Complex.ofReal_one, one_mul]; rw [h.J_F hw]
  have h6 : 2 * inner ℝ (J S (((1 : ℝ) : ℂ) * z)) (d * z) ≤ 0 := by
    refine le_of_tendsto (h4.tendsto_slope.mono_left (nhdsWithin_mono (s := Ioi 1) 1 (fun x hx => ne_of_gt hx))) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : (1 : ℝ) < u := hu
    rw [slope_def_field, h5]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by linarith)
    have := star_norm h hs hu'.le hw
    have h7 := pow_le_pow_left₀ (norm_nonneg _) this 2
    simpa using h7
  rw [Complex.ofReal_one, one_mul, h.J_F hw, Complex.inner] at h6
  have h8 : z * (w * deriv (F S) w)⁻¹ = ((‖w‖ ^ 2)⁻¹ : ℝ) * (d * z * conj w) := by
    have e1 : conj w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have e2 : conj w ≠ 0 := (map_ne_zero _).2 hw0
    rw [mul_inv, Complex.ofReal_inv, ← e1]
    show z * (w⁻¹ * d) = _
    field_simp
  rw [h8, Complex.re_ofReal_mul]
  have h10 : (d * z * conj w).re ≤ 0 := by linarith
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h10

/-- The two logarithms of the chart differ by an angle of at most `π/2`. -/
theorem star_arg {S : Set ℂ} (h : Hull S) (hs : Star S) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    |(logD (denL S) w).im - (logD (denQ S) w).im| ≤ π/2 := by
  obtain ⟨q1, q2, q3⟩ := logD_spec h.denQ_props
  obtain ⟨l1, l2, l3⟩ := logD_spec h.denL_props
  set β : ℂ → ℝ := fun w => (logD (denL S) w).im - (logD (denQ S) w).im
  have hβ : ContinuousOn β (ball 0 1) :=
    (Complex.continuous_im.comp_continuousOn l1.continuousOn).sub (Complex.continuous_im.comp_continuousOn q1.continuousOn)
  have h0 : β 0 = 0 := by simp [β, l2, q2]
  have hcos : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ Real.cos (β w) := by
    intro w hw
    by_cases hw0 : w = 0
    · rw [hw0, h0, Real.cos_zero]; exact zero_le_one
    have hp : w ∈ (puncDisc : Set ℂ) := ⟨hw, hw0⟩
    have hF := h.F_ne hp
    have hF' := h.deriv_F_ne hp
    have hR : R S w = (F S w)⁻¹ := h.R_eq hp
    have hRd : deriv (R S) w = -deriv (F S) w/(F S w)^2 := by
      have h1 : R S =ᶠ[𝓝 w] fun v => (F S v)⁻¹ :=
        eventuallyEq_of_mem (N21_3.isOpen_puncDisc.mem_nhds hp) fun v hv => h.R_eq hv
      have hFd : HasDerivAt (F S) (deriv (F S) w) w :=
        (h.F_diff.differentiableAt (N21_3.isOpen_puncDisc.mem_nhds hp)).hasDerivAt
      exact ((hFd.inv hF).congr_of_eventuallyEq h1).deriv
    have hc : ((Real.exp (capOf S) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    have e1 : Complex.exp (logD (denQ S) w - logD (denL S) w) = -(F S w * (w * deriv (F S) w)⁻¹) := by
      rw [Complex.exp_sub, q3 w hw, l3 w hw, denQ, denL, dslope_of_ne _ hw0, slope_def_field, h.R_zero, sub_zero, sub_zero, hR, hRd]
      field_simp
    have h2 := star_re h hs hp
    have h3 := congrArg Complex.re e1
    rw [Complex.exp_re, Complex.neg_re, Complex.sub_im] at h3
    have h4 : 0 ≤ Real.exp (logD (denQ S) w - logD (denL S) w).re * Real.cos (β w) := by
      have : Real.cos (β w) = Real.cos ((logD (denQ S) w).im - (logD (denL S) w).im) := by
        rw [← Real.cos_neg]; congr 1; simp only [β]; ring
      rw [this, h3]; linarith
    exact nonneg_of_mul_nonneg_right h4 (Real.exp_pos _)
  have hoc := ((convex_ball (0 : ℂ) 1).isPreconnected.image _ hβ).ordConnected
  have m0 : (0 : ℝ) ∈ β '' ball 0 1 := ⟨0, mem_ball_self one_pos, h0⟩
  have mw : β w ∈ β '' ball 0 1 := ⟨w, hw, rfl⟩
  have hp := Real.pi_pos
  show |β w| ≤ _
  by_contra hcon
  rw [not_le, lt_abs] at hcon
  rcases hcon with h1 | h1
  · set y := min (β w) (3*π/4)
    have hy : y ∈ Icc 0 (β w) := ⟨le_min (by linarith) (by linarith), min_le_left _ _⟩
    obtain ⟨v, hv, hvy⟩ := hoc.out m0 mw hy
    have h2 := hcos v hv
    rw [hvy] at h2
    exact absurd h2 (not_le.2 (Real.cos_neg_of_pi_div_two_lt_of_lt (lt_min h1 (by linarith)) (by linarith [min_le_right (β w) (3*π/4)])))
  · set y := max (β w) (-(3*π/4))
    have hy : y ∈ Icc (β w) 0 := ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩
    obtain ⟨v, hv, hvy⟩ := hoc.out mw m0 hy
    have h2 := hcos v hv
    rw [hvy, ← Real.cos_neg] at h2
    refine absurd h2 (not_le.2 (Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_))
    · have : y < -(π/2) := max_lt (by linarith) (by linarith)
      linarith
    · linarith [le_max_right (β w) (-(3*π/4))]

end IGBlueprint.Lib.N72_0Fin.Cov
