import IGBlueprint.Lib.ArcFlow

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint IGBlueprint.Lib

/-- A surviving trajectory away from the driving point is uniformly tracked by nearby
interior trajectories, and both retain a common positive distance from the pole. -/
theorem trajectory_tracking_bound {W : Angle} {T : ℝ≥0}
    (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
    {b : ℝ → ℂ} (hb : ∀ u ∈ Icc (0 : ℝ) T, HasDerivWithinAt b (radField W u (b u)) (Icc 0 T) u)
    (hb1 : ∀ u ∈ Icc (0 : ℝ) T, b u * cis (-W u.toNNReal) ≠ 1) :
    ∃ κ > 0, ∃ K : ℝ≥0, (∀ u ∈ Icc (0 : ℝ) T, 2*κ ≤ ‖1-b u*cis (-W u.toNNReal)‖) ∧
      ∀ z ∈ D, ‖z-b T‖*Real.exp (K*T) < κ → ∀ u ∈ Icc (0 : ℝ) T,
        ‖traj W T z u-b u‖ ≤ ‖z-b T‖*Real.exp (K*T) ∧
          κ ≤ ‖1-traj W T z u*cis (-W u.toNNReal)‖ := by
  have hT : (0 : ℝ) ≤ T := T.coe_nonneg
  have hc := cis_continuousOn hW
  have hbc : ContinuousOn b (Icc 0 (T : ℝ)) := fun u hu => (hb u hu).continuousWithinAt
  obtain ⟨u₀,hu₀,hmin⟩ := isCompact_Icc.exists_isMinOn (⟨0,⟨le_rfl,hT⟩⟩ : (Icc (0 : ℝ) T).Nonempty)
    (continuousOn_const.sub (hbc.mul hc)).norm
  let m := ‖1-b u₀*cis (-W u₀.toNNReal)‖
  have hm_le : ∀ u ∈ Icc (0 : ℝ) T, m ≤ ‖1-b u*cis (-W u.toNNReal)‖ := hmin
  have hm : 0 < m := norm_pos_iff.2 (sub_ne_zero.2 (hb1 _ hu₀).symm)
  let κ := m/2
  have hκ : 0 < κ := by dsimp [κ]; positivity
  let K := Real.toNNReal (1+2/(κ*κ))
  have hmaps : MapsTo (fun r : ℝ => (T : ℝ)-r) (Icc 0 (T : ℝ)) (Icc 0 (T : ℝ)) :=
    fun r hr => ⟨by linarith [hr.2],by linarith [hr.1]⟩
  have hrevb : ∀ r ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun r => b ((T : ℝ)-r))
      (revField W T r (b ((T : ℝ)-r))) (Icc 0 T) r := by
    intro r hr
    have hh : HasDerivWithinAt (fun r : ℝ => (T : ℝ)-r) (-1) (Icc 0 (T : ℝ)) r :=
      ((hasDerivAt_id r).const_sub (T : ℝ)).hasDerivWithinAt
    exact ((hb _ (hmaps hr)).scomp r hh hmaps).congr_deriv (neg_one_smul ℝ _)
  refine ⟨κ,hκ,K,fun u hu => ?_,fun z hz hzs u hu => ?_⟩
  · dsimp [κ]; linarith [hm_le u hu]
  let y := traj W T z
  obtain ⟨hyT,hy⟩ := traj_spec hW hz
  have hgS : ∀ r ∈ Icc (0 : ℝ) T, b ((T : ℝ)-r) ∈ {ζ | κ ≤ ‖1-ζ*cis (-W ((T : ℝ)-r).toNNReal)‖} := by
    intro r hr
    show κ ≤ _
    dsimp [κ]
    linarith [hm_le _ (hmaps hr)]
  have hfS : ∀ r ∈ Icc (0 : ℝ) T, dist (y ((T : ℝ)-r)) (b ((T : ℝ)-r)) < κ →
      y ((T : ℝ)-r) ∈ {ζ | κ ≤ ‖1-ζ*cis (-W ((T : ℝ)-r).toNNReal)‖} := by
    intro r hr hd
    show κ ≤ _
    have h1 := hm_le _ (hmaps hr)
    have h2 := norm_sub_norm_le (1-b ((T : ℝ)-r)*cis (-W ((T : ℝ)-r).toNNReal))
      ((y ((T : ℝ)-r)-b ((T : ℝ)-r))*cis (-W ((T : ℝ)-r).toNNReal))
    rw [norm_mul,norm_cis,mul_one] at h2
    rw [dist_eq_norm] at hd
    have e : 1-b ((T : ℝ)-r)*cis (-W ((T : ℝ)-r).toNNReal)-
        (y ((T : ℝ)-r)-b ((T : ℝ)-r))*cis (-W ((T : ℝ)-r).toNNReal) =
        1-y ((T : ℝ)-r)*cis (-W ((T : ℝ)-r).toNNReal) := by ring
    rw [e] at h2
    dsimp [κ] at *
    linarith
  have h0 : dist (y ((T : ℝ)-0)) (b ((T : ℝ)-0))*Real.exp (K*T) < κ := by
    rw [sub_zero,show y T = z from hyT,dist_eq_norm]
    exact hzs
  have gx := gronwall_exit (v := revField W T)
    (S := fun r => {ζ | κ ≤ ‖1-ζ*cis (-W ((T : ℝ)-r).toNNReal)‖}) (K := K) (ε := κ)
    (fun r _ => revField_lipschitz_far W T r hκ) (solOn_rev hy) hrevb hgS hfS h0
  rw [sub_zero,hyT,dist_eq_norm z (b T)] at gx
  have hclose := gx ((T : ℝ)-u) (hmaps hu)
  rw [sub_sub_cancel,dist_eq_norm] at hclose
  refine ⟨hclose,?_⟩
  have hz' := hfS ((T : ℝ)-u) (hmaps hu) (by rw [sub_sub_cancel,dist_eq_norm]; exact hclose.trans_lt hzs)
  simpa only [mem_setOf_eq,sub_sub_cancel] using hz'

/-- The logarithmic derivative integrand of the inverse radial flow, in forward time. -/
def jacobianRate (W : Angle) (u : ℝ) (z : ℂ) : ℂ := -(2/(1-z*cis (-W u.toNNReal))^2-1)

theorem jacobianRate_continuousOn {W : Angle} {T : ℝ≥0}
    (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) {b : ℝ → ℂ}
    (hbc : ContinuousOn b (Icc 0 (T : ℝ))) (hb1 : ∀ u ∈ Icc (0 : ℝ) T, b u*cis (-W u.toNNReal) ≠ 1) :
    ContinuousOn (fun u => jacobianRate W u (b u)) (Icc 0 (T : ℝ)) := by
  unfold jacobianRate
  exact ((continuousOn_const.div ((continuousOn_const.sub (hbc.mul (cis_continuousOn hW))).pow 2)
      (fun u hu => pow_ne_zero 2 (sub_ne_zero.2 (hb1 u hu).symm))).sub continuousOn_const).neg

/-- The inverse Jacobian integrand is uniformly Lipschitz along separated trajectories
in the closed unit disk. -/
theorem jacobianRate_lipschitz {W : Angle} {u : ℝ} {κ : ℝ} (hκ : 0 < κ) {a b : ℂ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hpa : κ ≤ ‖1-a*cis (-W u.toNNReal)‖) (hpb : κ ≤ ‖1-b*cis (-W u.toNNReal)‖) :
    ‖jacobianRate W u a-jacobianRate W u b‖ ≤ 8/(κ^4)*‖a-b‖ := by
  let c := cis (-W u.toNNReal)
  have hc : ‖c‖ = 1 := norm_cis _
  let A := 1-a*c
  let B := 1-b*c
  have hAn : A ≠ 0 := norm_pos_iff.1 (hκ.trans_le hpa)
  have hBn : B ≠ 0 := norm_pos_iff.1 (hκ.trans_le hpb)
  have he : jacobianRate W u a-jacobianRate W u b = 2*((b-a)*c)*(A+B)/(A^2*B^2) := by
    change -(2/A^2-1) - -(2/B^2-1) = 2*((b-a)*c)*(A+B)/(A^2*B^2)
    have hab : A-B = (b-a)*c := by dsimp [A,B]; ring
    rw [← hab]
    field_simp [hAn,hBn]
    ring
  rw [he]
  simp only [norm_div,norm_mul,norm_pow,hc,mul_one,Complex.norm_two,norm_sub_rev b a]
  have hA : ‖A‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one,norm_mul,hc,mul_one]; linarith)
  have hB : ‖B‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one,norm_mul,hc,mul_one]; linarith)
  have hAB : ‖A+B‖ ≤ 4 := (norm_add_le _ _).trans (by linarith)
  have hden : κ^4 ≤ ‖A‖^2*‖B‖^2 := by
    calc
      κ^4 = κ^2*κ^2 := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hκ.le hpa 2) (pow_le_pow_left₀ hκ.le hpb 2) (by positivity) (by positivity)
  calc
    _ ≤ (8*‖a-b‖)/(‖A‖^2*‖B‖^2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hAB (norm_nonneg (a-b))]
    _ ≤ (8*‖a-b‖)/(κ^4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = _ := by ring

/-- The derivative branch integral of the inverse radial map. -/
def jacobianIntegral (W : Angle) (T : ℝ≥0) (z : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..T, jacobianRate W u (traj W T z u)

/-- The derivative branch integral has the corresponding limit along every surviving
trajectory, including the interior ones. -/
theorem jacobianIntegral_tracking {W : Angle} {T : ℝ≥0}
    (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
    {b : ℝ → ℂ} (hb : ∀ u ∈ Icc (0 : ℝ) T, HasDerivWithinAt b (radField W u (b u)) (Icc 0 T) u)
    (hb1 : ∀ u ∈ Icc (0 : ℝ) T, b u*cis (-W u.toNNReal) ≠ 1)
    (hbn : ∀ u ∈ Icc (0 : ℝ) T, ‖b u‖ ≤ 1) :
    Tendsto (jacobianIntegral W T) (𝓝[D] (b T))
      (𝓝 (∫ u in (0 : ℝ)..T, jacobianRate W u (b u))) := by
  obtain ⟨κ,hκ,K,hκb,htrack⟩ := trajectory_tracking_bound hW hb hb1
  have hbc := jacobianRate_continuousOn hW (fun u hu => (hb u hu).continuousWithinAt) hb1
  have hT := T.coe_nonneg
  let E := 8/κ^4*Real.exp (K*T)*T
  have hE : 0 ≤ E := by dsimp [E]; positivity
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min (κ/Real.exp (K*T)) (ε/(E+1)),lt_min (div_pos hκ (Real.exp_pos _)) (div_pos hε (by linarith)),fun z hz hzd => ?_⟩
  have h1 : ‖z-b T‖*Real.exp (K*T) < κ := (lt_div_iff₀ (Real.exp_pos _)).1 ((show ‖z-b T‖ < min (κ/Real.exp (K*T)) (ε/(E+1)) from by simpa [dist_eq_norm] using hzd).trans_le (min_le_left _ _))
  obtain ⟨-,hy⟩ := traj_spec hW hz
  have hy1 (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) : traj W T z u*cis (-W u.toNNReal) ≠ 1 := by
    intro he
    have hh := congrArg norm he
    rw [norm_mul,norm_cis,mul_one,norm_one] at hh
    exact (mem_ball_zero_iff.1 (hy u hu).1).ne hh
  have hyc := jacobianRate_continuousOn hW (fun u hu => (hy u hu).2.continuousWithinAt) hy1
  have hpt : ∀ u ∈ uIoc (0 : ℝ) T, ‖jacobianRate W u (traj W T z u)-jacobianRate W u (b u)‖ ≤
      8/κ^4*(‖z-b T‖*Real.exp (K*T)) := by
    intro u hu
    rw [uIoc_of_le hT] at hu
    have hu' := Ioc_subset_Icc_self hu
    have h := htrack z hz h1 u hu'
    refine (jacobianRate_lipschitz hκ (mem_ball_zero_iff.1 (hy u hu').1).le (hbn u hu') h.2 (by linarith [hκb u hu'])).trans ?_
    exact mul_le_mul_of_nonneg_left h.1 (by positivity)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [intervalIntegral.integral_sub (hyc.intervalIntegrable_of_Icc hT) (hbc.intervalIntegrable_of_Icc hT),sub_zero,abs_of_nonneg hT] at hnorm
  rw [dist_eq_norm]
  calc ‖jacobianIntegral W T z - ∫ u in (0:ℝ)..T, jacobianRate W u (b u)‖ ≤
      E*‖z-b T‖ := by dsimp [jacobianIntegral,E]; convert hnorm using 1 <;> ring
    _ ≤ E*(ε/(E+1)) := mul_le_mul_of_nonneg_left ((show ‖z-b T‖ < min (κ/Real.exp (K*T)) (ε/(E+1)) from by simpa [dist_eq_norm] using hzd).le.trans (min_le_right _ _)) hE
    _ < ε := by rw [mul_div_assoc',div_lt_iff₀ (by linarith)]; nlinarith

end IGBlueprint.Lib.N29_1
