import IGBlueprint.Lib.N29_1DerivativeTrack

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint IGBlueprint.Lib

/-- The linearized backward equation identifies the derivative of the radial inverse
with the exponential of the Jacobian rate integral. -/
theorem exp_jacobianIntegral {W : Angle} {T : ℝ≥0}
    (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) {z : ℂ} (hz : z ∈ D) :
    Complex.exp (jacobianIntegral W T z) = deriv (radialInv W T) z := by
  obtain ⟨ht,hy⟩ := traj_spec hW hz
  let y := traj W T z
  have hT := T.coe_nonneg
  have hy1 (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) : y u*cis (-W u.toNNReal) ≠ 1 := by
    intro h
    have := congrArg norm h
    rw [norm_mul,norm_cis,mul_one,norm_one] at this
    exact (mem_ball_zero_iff.1 (hy u hu).1).ne this
  have hc := jacobianRate_continuousOn hW (fun u hu => (hy u hu).2.continuousWithinAt) hy1
  let a := fun r : ℝ => revDer W T r (y ((T : ℝ)-r))
  have hmaps : MapsTo (fun r : ℝ => (T : ℝ)-r) (Icc 0 (T : ℝ)) (Icc 0 (T : ℝ)) :=
    fun r hr => ⟨by linarith [hr.2],by linarith [hr.1]⟩
  have ha : ContinuousOn a (Icc 0 (T : ℝ)) := hc.comp (continuousOn_const.sub continuousOn_id) hmaps
  let A := a ∘ fun u => (projIcc 0 (T : ℝ) hT u : ℝ)
  have hA : Continuous A := ha.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun u => (projIcc 0 (T : ℝ) hT u).2
  let J := fun r => Complex.exp (∫ u in (0 : ℝ)..r, A u)
  have hJ0 : J 0 = 1 := by simp [J]
  have hJ (r : ℝ) (hr : r ∈ Icc 0 (T : ℝ)) : HasDerivWithinAt J (a r*J r) (Icc 0 T) r := by
    have hd := ((hA.integral_hasStrictDerivAt 0 r).hasDerivAt).cexp
    have he : A r = a r := by simp [A,projIcc_of_mem hT hr]
    rw [he,mul_comm] at hd
    exact hd.hasDerivWithinAt
  have h := radialInv_hasDerivAt hW hy hJ0 hJ
  rw [ht] at h
  rw [h.deriv]
  change Complex.exp (jacobianIntegral W T z) = Complex.exp (∫ u in (0 : ℝ)..T, A u)
  congr 1
  have he : ∫ u in (0 : ℝ)..T, A u = ∫ u in (0 : ℝ)..T, a u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hT] at hu
    simp [A,projIcc_of_mem hT hu]
  rw [he]
  unfold jacobianIntegral a revDer jacobianRate
  rw [show (∫ u in (0 : ℝ)..T, -(2/(1-y ((T : ℝ)-u)*cis (-W ((T : ℝ)-u).toNNReal))^2-1)) =
      ∫ u in ((T : ℝ)-T)..((T : ℝ)-0), -(2/(1-y u*cis (-W u.toNNReal))^2-1) from
      intervalIntegral.integral_comp_sub_left (fun u => -(2/(1-y u*cis (-W u.toNNReal))^2-1)) T,
    sub_self,sub_zero]

/-- The inverse Jacobian branch is centered at minus the elapsed time. -/
theorem jacobianIntegral_zero {W : Angle} {T : ℝ≥0}
    (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) :
    jacobianIntegral W T 0 = -(T : ℂ) := by
  have h0 : (0 : ℂ) ∈ D := Metric.mem_ball_self one_pos
  obtain ⟨ht,hs⟩ := traj_spec hW h0
  have he : EqOn (traj W T 0) (fun _ => (0 : ℂ)) (Icc 0 (T : ℝ)) :=
    diskSol_inj (diskSol_of_solOn hs) (diskSol_of_solOn (solOn_zero 0 T)) ht
  unfold jacobianIntegral
  have hi : (∫ u in (0 : ℝ)..T, jacobianRate W u (traj W T 0 u)) = ∫ _ in (0 : ℝ)..T, (-1 : ℂ) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le T.coe_nonneg] at hu
    change jacobianRate W u (traj W T 0 u) = -1
    rw [he hu]
    norm_num [jacobianRate]
  rw [hi]
  simp

/-- The integral is exactly the holomorphic logarithm of the inverse Jacobian normalized
at the centre. This also fixes the real branch at surviving boundary arcs. -/
theorem logDeriv_eq_jacobianIntegral {W : Angle} {T : ℝ≥0}
    (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ))) {z : ℂ} (hz : z ∈ D) :
    logDeriv D (radialInv W T) (-(T : ℝ)) z = jacobianIntegral W T z := by
  have hcont : ContinuousOn (jacobianIntegral W T) D := by
    intro z hz
    obtain ⟨ht,hy⟩ := traj_spec hW hz
    have hn (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) : traj W T z u*cis (-W u.toNNReal) ≠ 1 := by
      intro he
      have h := congrArg norm he
      rw [norm_mul,norm_cis,mul_one,norm_one] at h
      exact (mem_ball_zero_iff.1 (hy u hu).1).ne h
    have he := jacobianIntegral_tracking hW (fun u hu => (hy u hu).2) hn (fun u hu => (mem_ball_zero_iff.1 (hy u hu).1).le)
    rwa [ht] at he
  have hdd : DifferentiableOn ℂ (deriv (radialInv W T)) D :=
    ((radialInv_differentiableOn hW).analyticOnNhd Metric.isOpen_ball).deriv.differentiableOn
  have hd : DifferentiableOn ℂ (jacobianIntegral W T) D := fun u hu =>
    (differentiableAt_of_exp_eq Metric.isOpen_ball hdd hcont (fun z hz => exp_jacobianIntegral hW hz) hu).differentiableWithinAt
  have hspec := Classical.epsilon_spec (p := fun g : ℂ → ℂ => DifferentiableOn ℂ g D ∧
      g 0 = ((-(T : ℝ) : ℝ) : ℂ) ∧ ∀ u ∈ D, Complex.exp (g u) = deriv (radialInv W T) u)
    ⟨jacobianIntegral W T,hd,by simpa only [Complex.ofReal_neg] using jacobianIntegral_zero hW,
      fun u hu => exp_jacobianIntegral hW hu⟩
  change DifferentiableOn ℂ (logDeriv D (radialInv W T) (-(T : ℝ))) D ∧ _ at hspec
  exact eq_of_exp_eq_on_D hspec.1.continuousOn hcont (fun u hu => (hspec.2.2 u hu).trans (exp_jacobianIntegral hW hu).symm)
    (hspec.2.1.trans (by simpa only [Complex.ofReal_neg] using (jacobianIntegral_zero hW).symm)) z hz

/-- On a surviving point of the unit circle the Jacobian rate has imaginary part equal
to the negative of the forward angular speed. -/
theorem jacobianRate_im_cis {W : Angle} {u θ : ℝ} (hs : Real.sin ((θ-W u.toNNReal)/2) ≠ 0) :
    (jacobianRate W u (cis θ)).im = -(radQ (cis θ*cis (-W u.toNNReal))).im := by
  let c := cis θ*cis (-W u.toNNReal)
  have hc : 1-c ≠ 0 := by dsimp [c]; rw [cis_mul_cis,← sub_eq_add_neg]; exact one_sub_cis_ne hs
  have he : jacobianRate W u (cis θ) = -( (radQ c+1)^2/2 - 1) := by
    change -(2/(1-c)^2-1) = -((radQ c+1)^2/2-1)
    unfold radQ
    field_simp [hc]
    ring
  have hq : radQ c = ((-Real.cot ((W u.toNNReal-θ)/2) : ℝ) : ℂ)*Complex.I := radQ_flow hs
  rw [he]
  change (-((radQ c+1)^2/2-1)).im = -(radQ c).im
  let r : ℝ := -Real.cot ((W u.toNNReal-θ)/2)
  change radQ c = (r : ℂ)*Complex.I at hq
  rw [hq]
  norm_num [pow_two, div_eq_mul_inv,Complex.mul_im,Complex.mul_re] <;> ring

/-- On the separated boundary trajectory the normalized inverse derivative and ratio
logarithms have the same limiting imaginary part. -/
theorem logDeriv_logRatio_im_agree {W : Angle} {T : ℝ≥0}
    (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
    {θ : ℝ → ℝ} (hθ : ∀ u ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt θ (-Real.cot ((W u.toNNReal-θ u)/2)) (Icc 0 T) u)
    (hθn : ∀ u ∈ Icc (0 : ℝ) T, Real.sin ((θ u-W u.toNNReal)/2) ≠ 0) :
    Tendsto (fun z => (logDeriv D (radialInv W T) (-(T : ℝ)) z).im-
      (logRatio D (radialInv W T) (-(T : ℝ)) z).im) (𝓝[D] (cis (θ T))) (𝓝 0) := by
  let b := fun u => cis (θ u)
  have hb (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) : HasDerivWithinAt b (radField W u (b u)) (Icc 0 T) u :=
    cis_flow_hasDerivWithinAt (hθ u hu) (hθn u hu)
  have hn (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) : b u*cis (-W u.toNNReal) ≠ 1 := by
    intro h
    have he := one_sub_cis_ne (hθn u hu)
    dsimp [b] at h
    rw [cis_mul_cis,← sub_eq_add_neg] at h
    exact he (by rw [h,sub_self])
  have hnorm (u : ℝ) (_ : u ∈ Icc (0 : ℝ) T) : ‖b u‖ ≤ 1 := by simp [b,norm_cis]
  have h1 := jacobianIntegral_tracking hW hb hn hnorm
  have h2 := tracking hW hb hn
  have hi : (∫ u in (0 : ℝ)..T, jacobianRate W u (b u)).im =
      (-∫ u in (0 : ℝ)..T, radQ (b u*cis (-W u.toNNReal))).im := by
    have hc : ContinuousOn b (Icc 0 (T : ℝ)) := fun u hu => (hb u hu).continuousWithinAt
    have hj : IntervalIntegrable (fun u => jacobianRate W u (b u)) volume 0 T :=
      (jacobianRate_continuousOn hW hc hn).intervalIntegrable_of_Icc T.coe_nonneg
    have hr : IntervalIntegrable (fun u => radQ (b u*cis (-W u.toNNReal))) volume 0 T :=
      (radQ_comp_continuousOn hc (cis_continuousOn hW) hn).intervalIntegrable_of_Icc T.coe_nonneg
    rw [Complex.neg_im]
    change RCLike.im (∫ u in (0 : ℝ)..T, jacobianRate W u (b u)) =
      -RCLike.im (∫ u in (0 : ℝ)..T, radQ (b u*cis (-W u.toNNReal)))
    rw [← intervalIntegral.intervalIntegral_im hj, ← intervalIntegral.intervalIntegral_im hr, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le T.coe_nonneg] at hu
    exact jacobianRate_im_cis (hθn u hu)
  have h1' := ((Complex.continuous_im.tendsto _).comp h1).sub ((Complex.continuous_im.tendsto _).comp h2)
  rw [hi,sub_self] at h1'
  apply h1'.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change (jacobianIntegral W T z).im-(logRatio D (radialInv W T) (-(T : ℝ)) z).im = _
  rw [logDeriv_eq_jacobianIntegral hW hz]

end IGBlueprint.Lib.N29_1
