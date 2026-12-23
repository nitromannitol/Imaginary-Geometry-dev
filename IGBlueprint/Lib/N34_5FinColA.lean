import IGBlueprint.Lib.N34_5FinChDefs
import IGBlueprint.Lib.ArcSeparated
import IGBlueprint.Lib.ArcSurvive

/-!
# Node 34.5, `ColStep`: lines of the boundary flow

`flow_order`: two lines of the flow do not meet. `track_sep`: the trajectories which end near the end of a line stay near this line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real NNReal

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib

variable {w : ℝ → ℝ} {s t : ℝ} {θ θ' : ℝ → ℝ}

theorem cot_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π) : Real.cot b ≤ Real.cot a := by
  have h1 := Real.sin_pos_of_pos_of_lt_pi ha (hab.trans_lt hb)
  have h2 := Real.sin_pos_of_pos_of_lt_pi (ha.trans_le hab) hb
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_le_div_iff₀ h2 h1]
  have h3 : 0 ≤ Real.sin (b - a) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [Real.sin_sub] at h3
  linarith

/-- **The lines of the boundary flow do not meet.** -/
theorem flow_order (hst : s ≤ t) (h : Flow w s t θ) (h' : Flow w s t θ') (hlt : θ t < θ' t) : θ s < θ' s := by
  by_contra hcon
  push Not at hcon
  have hc : ContinuousOn (fun r => θ' r - θ r) (Icc s t) := h'.1.sub h.1
  obtain ⟨S, hS⟩ : ∃ S, S = Icc s t ∩ (fun r => θ' r - θ r) ⁻¹' Iic 0 := ⟨_, rfl⟩
  have hSc : IsCompact S := by
    rw [hS]; exact isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨r, hr, hmax⟩ := hSc.exists_isGreatest ⟨s, by rw [hS]; exact ⟨⟨le_rfl, hst⟩, by show θ' s - θ s ≤ 0; linarith⟩⟩
  rw [hS] at hr
  have hr0 : θ' r - θ r ≤ 0 := hr.2
  have hrt : Icc r t ⊆ Icc s t := Icc_subset_Icc hr.1.1 le_rfl
  have hpos : ∀ q ∈ Ioo r t, 0 < θ' q - θ q := fun q hq => by
    by_contra h1
    have : q ∈ S := by rw [hS]; exact ⟨hrt (Ioo_subset_Icc_self hq), not_lt.1 h1⟩
    exact absurd (hmax this) (not_le.2 hq.1)
  have hanti : AntitoneOn (fun r => θ' r - θ r) (Icc r t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc r t) (hc.mono hrt)
      (f' := fun q => -Real.cot ((w q - θ' q) / 2) - -Real.cot ((w q - θ q) / 2)) (fun q hq => ?_) fun q hq => ?_
    · have h1 := hrt (interior_subset hq)
      exact ((h'.2.2 q h1).sub (h.2.2 q h1)).mono (interior_subset.trans hrt)
    · have h1 := hrt (interior_subset hq)
      rw [interior_Icc] at hq
      have h2 := hpos q hq
      have h3 := h.2.1 q h1
      have h4 := h'.2.1 q h1
      have := cot_anti (a := (w q - θ' q) / 2) (b := (w q - θ q) / 2) (by linarith [h4.2]) (by linarith) (by linarith [h3.1])
      linarith
  have := hanti ⟨le_rfl, hr.1.2⟩ ⟨hr.1.2, le_rfl⟩ hr.1.2
  dsimp only at this
  linarith

/-- **The trajectories near a trajectory which stays off the driver.** -/
theorem track_sep {W : Angle} {T : ℝ≥0} (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
    {b : ℝ → ℂ} (hb : ∀ u ∈ Icc (0 : ℝ) T, HasDerivWithinAt b (radField W u (b u)) (Icc 0 T) u)
    (hb1 : ∀ u ∈ Icc (0 : ℝ) T, b u * cis (-W u.toNNReal) ≠ 1) :
    ∃ κ > 0, ∃ C, ∃ ρ > 0, ∀ y : ℝ → ℂ, SolOn W 0 T y → ‖y T - b T‖ < ρ →
      ∀ u ∈ Icc (0 : ℝ) T, κ ≤ ‖1 - y u * cis (-W u.toNNReal)‖ ∧ ‖y u - b u‖ ≤ ‖y T - b T‖ * C := by
  have hT : (0 : ℝ) ≤ T := T.coe_nonneg
  have hc := cis_continuousOn hW
  have hbc : ContinuousOn b (Icc 0 (T : ℝ)) := fun u hu => (hb u hu).continuousWithinAt
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn (⟨0, ⟨le_rfl, hT⟩⟩ : (Icc (0 : ℝ) T).Nonempty)
    (continuousOn_const.sub (hbc.mul hc)).norm
  obtain ⟨m, hme⟩ : ∃ m : ℝ, m = ‖1 - b u₀ * cis (-W u₀.toNNReal)‖ := ⟨_, rfl⟩
  have hm_le : ∀ u ∈ Icc (0 : ℝ) T, m ≤ ‖1 - b u * cis (-W u.toNNReal)‖ := fun u hu => by rw [hme]; exact hmin hu
  have hm : 0 < m := by rw [hme]; exact norm_pos_iff.2 (sub_ne_zero.2 (hb1 u₀ hu₀).symm)
  obtain ⟨κ, hκe⟩ : ∃ κ : ℝ, κ = m / 2 := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκe]; linarith
  obtain ⟨K, hKe⟩ : ∃ K : ℝ≥0, K = Real.toNNReal (1 + 2 / (κ * κ)) := ⟨_, rfl⟩
  have hmaps : MapsTo (fun r : ℝ => (T : ℝ) - r) (Icc 0 (T : ℝ)) (Icc 0 (T : ℝ)) :=
    fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hrevb : ∀ r ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun r => b ((T : ℝ) - r))
      (revField W T r (b ((T : ℝ) - r))) (Icc 0 T) r := by
    intro r hr
    have hh : HasDerivWithinAt (fun r : ℝ => (T : ℝ) - r) (-1) (Icc 0 (T : ℝ)) r :=
      ((hasDerivAt_id r).const_sub (T : ℝ)).hasDerivWithinAt
    exact ((hb _ (hmaps hr)).scomp r hh hmaps).congr_deriv (neg_one_smul ℝ _)
  have hE := Real.exp_pos (K * T)
  have hnear : ∀ (z : ℂ), ∀ u ∈ Icc (0 : ℝ) T, ‖z - b u‖ < κ → κ ≤ ‖1 - z * cis (-W u.toNNReal)‖ := by
    intro z u hu hd
    have h1 := hm_le _ hu
    have h2 := norm_sub_norm_le (1 - b u * cis (-W u.toNNReal)) ((z - b u) * cis (-W u.toNNReal))
    rw [norm_mul, norm_cis, mul_one, show 1 - b u * cis (-W u.toNNReal) - (z - b u) * cis (-W u.toNNReal) =
      1 - z * cis (-W u.toNNReal) by ring] at h2
    linarith
  refine ⟨κ, hκ, Real.exp (K * T), κ / Real.exp (K * T), by positivity, fun y hy hd => ?_⟩
  rw [lt_div_iff₀ hE] at hd
  have gx := gronwall_exit (v := revField W T)
    (S := fun r => {ζ | κ ≤ ‖1 - ζ * cis (-W ((T : ℝ) - r).toNNReal)‖}) (K := K) (ε := κ)
    (fun r _ => by rw [hKe]; exact revField_lipschitz_far W T r hκ)
    (solOn_rev hy) hrevb (fun r hr => by show κ ≤ _; have := hm_le _ (hmaps hr); linarith)
    (fun r hr h1 => hnear _ _ (hmaps hr) (by rwa [dist_eq_norm] at h1)) (by rwa [sub_zero, dist_eq_norm])
  rw [sub_zero, dist_eq_norm] at gx
  have hclose : ∀ u ∈ Icc (0 : ℝ) T, ‖y u - b u‖ ≤ ‖y T - b T‖ * Real.exp (K * T) := fun u hu => by
    have := gx ((T : ℝ) - u) (hmaps hu)
    rwa [sub_sub_cancel, dist_eq_norm] at this
  exact fun u hu => ⟨hnear _ u hu ((hclose u hu).trans_lt hd), hclose u hu⟩

/-- The inverse transition map between the levels `s` and `t`. -/
def Rv (w : ℝ → ℝ) (s t : ℝ) : ℂ → ℂ := radialInv (fun u : ℝ≥0 => w (s + (u : ℝ))) (t - s).toNNReal

/-- The boundary flow gives a solution of the radial equation. -/
theorem Flow.sol (hst : s < t) (h : Flow w s t θ) : let T := (t - s).toNNReal; let W : Angle := fun u => w (s + (u : ℝ))
    (∀ u ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun u => cis (θ (s + u))) (radField W u (cis (θ (s + u)))) (Icc 0 T) u) ∧
    ∀ u ∈ Icc (0 : ℝ) T, cis (θ (s + u)) * cis (-W u.toNNReal) ≠ 1 := by
  intro T W
  have hTv : (T : ℝ) = t - s := Real.coe_toNNReal _ (by linarith)
  have hWu : ∀ u : ℝ, 0 ≤ u → W u.toNNReal = w (s + u) := fun u hu => by
    show w (s + ((u.toNNReal : ℝ≥0) : ℝ)) = w (s + u)
    rw [Real.coe_toNNReal _ hu]
  have hmap : MapsTo (fun u : ℝ => s + u) (Icc 0 (T : ℝ)) (Icc s t) := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hΘd : ∀ u ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun u => θ (s + u)) (-Real.cot ((W u.toNNReal - θ (s + u)) / 2)) (Icc 0 T) u := by
    intro u hu
    rw [hWu u hu.1]
    have hh : HasDerivWithinAt (fun u : ℝ => s + u) 1 (Icc 0 (T : ℝ)) u := ((hasDerivAt_id u).const_add s).hasDerivWithinAt
    exact ((h.2.2 _ (hmap hu)).scomp u hh hmap).congr_deriv (one_smul ℝ _)
  have hsin : ∀ u ∈ Icc (0 : ℝ) T, Real.sin ((θ (s + u) - W u.toNNReal) / 2) ≠ 0 := by
    intro u hu
    rw [hWu u hu.1]
    have hb := h.2.1 _ (hmap hu)
    exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hb.2]) (by linarith [hb.1])).ne
  refine ⟨fun u hu => cis_flow_hasDerivWithinAt (hΘd u hu) (hsin u hu), fun u hu h1 => ?_⟩
  rw [cis_mul_cis, ← sub_eq_add_neg] at h1
  exact one_sub_cis_ne (hsin u hu) (by rw [h1, sub_self])

theorem shift_cont (hw : Continuous w) (T : ℝ≥0) :
    ContinuousOn (fun r : ℝ => (fun u : ℝ≥0 => w (s + (u : ℝ))) r.toNNReal) (Icc 0 (T : ℝ)) := by
  have : Continuous fun r : ℝ => w (s + (r.toNNReal : ℝ)) := by fun_prop
  exact this.continuousOn

/-- **The inverse transition map near the end of a line of the flow**, and lines from all near points. -/
theorem Flow.near (hst : s < t) (hw : Continuous w) (h : Flow w s t θ) :
    Tendsto (Rv w s t) (𝓝[D] (cis (θ t))) (𝓝 (cis (θ s))) ∧ ∀ᶠ x in 𝓝 (θ t), ∃ θ', Flow w s t θ' ∧ θ' t = x := by
  obtain ⟨h1, h2⟩ := h.sol hst
  obtain ⟨κ, hκ, C, ρ, hρ, h3⟩ := track_sep (shift_cont hw _) h1 h2
  have hTv : (((t - s).toNNReal : ℝ≥0) : ℝ) = t - s := Real.coe_toNNReal _ (by linarith)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) ((t - s).toNNReal : ℝ≥0) := ⟨le_rfl, NNReal.coe_nonneg _⟩
  have ht : s + (((t - s).toNNReal : ℝ≥0) : ℝ) = t := by rw [hTv]; ring
  rw [ht] at h3
  constructor
  · refine Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => ⟨min ρ (ε / (|C| + 1)), lt_min hρ (by positivity), fun {z} hz hd => ?_⟩
    rw [dist_eq_norm] at hd ⊢
    obtain ⟨y, hyT, hy⟩ := backward_exists (W := fun u => w (s + (u : ℝ))) (T := (t - s).toNNReal) (shift_cont hw _) hz
    have h4 := (h3 y hy (by rw [hyT]; exact hd.trans_le (min_le_left _ _)) 0 h0).2
    rw [hyT, add_zero] at h4
    have h5 : Rv w s t z = y 0 := radialInv_eq_of_solOn (shift_cont hw _) hz hy hyT
    rw [h5]
    refine h4.trans_lt ?_
    have h6 := hd.trans_le (min_le_right _ _)
    calc ‖z - cis (θ t)‖ * C ≤ ‖z - cis (θ t)‖ * (|C| + 1) := by gcongr; linarith [le_abs_self C]
      _ < ε / (|C| + 1) * (|C| + 1) := by gcongr
      _ = ε := by field_simp
  · have hcis : Continuous cis := by unfold cis; fun_prop
    have h4 : ∀ᶠ x in 𝓝 (θ t), cis x ∈ Metric.ball (cis (θ t)) ρ := hcis.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hρ)
    filter_upwards [h4, isOpen_Ioo.mem_nhds (h.2.1 t ⟨hst.le, le_rfl⟩)] with x hx hx'
    obtain ⟨θ', a1, a2, a3⟩ := arc_survives_of_sep w s t hst hw.continuousOn x hx' hκ (N := Metric.ball (cis (θ t)) ρ)
      (Metric.isOpen_ball.mem_nhds hx) (fun z hz y hy hyT u hu => by
        have := (h3 y hy (by rw [hyT, ← dist_eq_norm]; exact hz.1) u hu).1
        rwa [Real.coe_toNNReal _ hu.1] at this)
    exact ⟨θ', ⟨fun r hr => (a3 r hr).continuousWithinAt, a2, a3⟩, a1⟩

end IGBlueprint.Lib.N34_5Fin
