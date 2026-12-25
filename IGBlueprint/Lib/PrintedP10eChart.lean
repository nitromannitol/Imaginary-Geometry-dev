import IGBlueprint.S72ConeData
import IGBlueprint.S72ThresholdData
import IGBlueprint.Lib.N25_6JordanEnds
import IGBlueprint.Lib.N21_3ExtLog

/-!
Every Jordan domain with an interior point and a boundary point has the chart which the statements of
IV Theorems 4.1 and 4.6 in a domain assume.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Function
open scoped NNReal ENNReal Real Classical
open InteractingSLE
open InteractingSLE.WangWu (jordanIn JordanSides)
open SupercriticalConformalCovariance (IsConformalBijection)
open InteractingSLE.Sec7.Lemma71E
open InteractingSLE.Sec7.Lemma71F
open InteractingSLE.Foundations.Schoenflies

namespace IGBlueprint.PrintedIV

open IGBlueprint

private lemma log_from (k : ℂ → ℂ) (hd : DifferentiableOn ℂ k (ball 0 1)) (hne : ∀ w ∈ ball (0:ℂ) 1, k w ≠ 0) :
    ∃ M : ℂ → ℂ, DifferentiableOn ℂ M (ball 0 1) ∧ M 0 = Complex.log (k 0) ∧
      ∀ w ∈ ball (0:ℂ) 1, Complex.exp (M w) = k w := by
  have h0 : k 0 ≠ 0 := hne 0 (mem_ball_self one_pos)
  obtain ⟨L, hL, hL0, hLe⟩ := IGBlueprint.Lib.N21_3.exists_log_ball (h := fun w => k w / k 0)
    (hd.div_const _) (fun w hw => div_ne_zero (hne w hw) h0) (div_self h0)
  refine ⟨fun w => L w + Complex.log (k 0), hL.add_const _, by simp [hL0], fun w hw => ?_⟩
  rw [Complex.exp_add, hLe w hw, Complex.exp_log h0, div_mul_cancel₀ _ h0]

private lemma argOf_exp (m : ℂ) : ArgOf m.im (Complex.exp m) := by
  refine ⟨Complex.exp_ne_zero m, ?_⟩
  unfold cis
  rw [Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

private lemma continuousOn_atInfinity {f : ℂ → ℂ} {s : Set ℂ} (hf : ContinuousOn f s) :
    ContinuousOn (atInfinity f) (pt '' s) := by
  rintro _ ⟨w, hw, rfl⟩
  have e : 𝓝[pt '' s] (pt w) = Filter.map pt (𝓝[s] w) := OnePoint.nhdsWithin_coe_image s w
  unfold ContinuousWithinAt
  rw [e, tendsto_map'_iff]
  exact (OnePoint.continuous_coe.tendsto _).comp (hf w hw)

private lemma region_pt {U : Set ℂ} (ho : IsOpen U) (hc : IsConnected U) : IsRegion (pt '' U) :=
  ⟨OnePoint.isOpen_image_coe.2 ho, hc.image _ OnePoint.continuous_coe.continuousOn⟩

/-- **Every Jordan domain.** `z` inside, `y` on the boundary: there is a chart with `0 ↦ z` and `1 ↦ y`,
and every other boundary point is the image of an angle. -/
theorem p10e_chart {Γ : Set ℂ} (hΓ : LQGMetric.JordanMap.IsJordanCurve Γ) {z y : ℂ}
    (hz : z ∈ InteractingSLE.WangWu.jordanIn Γ) (hy : y ∈ Γ) :
    ∃ (V : Window) (f g : ℂ → ℂ) (a ℓ : ℂ → ℝ) (F : SphereMap),
      (InteriorChart.mk dWin V f g a).good ∧
      ContinuousOn ℓ (points V) ∧ ℓ 0 = a 0 ∧ (∀ w ∈ points V, ArgOf (ℓ w) (dslope g 0 w)) ∧
      Extended F disc (onSphere V) ∧ InjOn F (closure disc) ∧ EqOn F (atInfinity f) disc ∧
      translate z '' onSphere V = pt '' InteractingSLE.WangWu.jordanIn Γ ∧
      translate z (F (pt 1)) = pt y ∧
      ∀ x ∈ Γ, x ≠ y → ∃ θ ∈ Ioo 0 fullTurn, translate z (F (pt (cis θ))) = pt x := by
  obtain ⟨hUo, hUc, -, -, -, -, -, -, -⟩ := JordanSides hΓ
  have hzΓ : z ∈ Γᶜ := hz.1
  have hcomp : connectedComponentIn Γᶜ z = jordanIn Γ :=
    InteractingSLE.WangWu.connectedComponentIn_eq_jordanIn hΓ hzΓ hz.2
  obtain ⟨φ, hφc, hφi, hφd, hφ0, hφb, hφs⟩ := schoenflies_disc hΓ hzΓ hz.2
  rw [hcomp] at hφb
  obtain ⟨p, hp, hpy⟩ : y ∈ φ '' sphere 0 1 := hφs.symm ▸ hy
  have hp1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hp
  have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by rw [hp1]; exact one_ne_zero)
  set f : ℂ → ℂ := fun w => φ (p*w) - z with hf
  have mB : ∀ w ∈ ball (0:ℂ) 1, p*w ∈ ball (0:ℂ) 1 := fun w hw => by
    rw [mem_ball_zero_iff, norm_mul, hp1, one_mul]; exact mem_ball_zero_iff.1 hw
  have mC : ∀ w ∈ closedBall (0:ℂ) 1, p*w ∈ closedBall (0:ℂ) 1 := fun w hw => by
    rw [mem_closedBall_zero_iff, norm_mul, hp1, one_mul]; exact mem_closedBall_zero_iff.1 hw
  set V0 : Set ℂ := (fun w => w + z) ⁻¹' jordanIn Γ with hV0
  have hVo : IsOpen V0 := hUo.preimage (by fun_prop)
  have h0V : (0:ℂ) ∈ V0 := by
    show (0:ℂ) + z ∈ jordanIn Γ
    rwa [zero_add]
  have hVc : IsConnected V0 := ⟨⟨0, h0V⟩, (Homeomorph.addRight z).isPreconnected_preimage.2 hUc⟩
  have hf0 : f 0 = 0 := by simp [hf, hφ0]
  have hfc : ContinuousOn f (closedBall 0 1) :=
    (hφc.comp (by fun_prop) mC).sub continuousOn_const
  have hfd : DifferentiableOn ℂ f (ball 0 1) :=
    (hφd.comp (by fun_prop) mB).sub_const _
  have hfi : InjOn f (closedBall 0 1) := by
    intro u hu v hv h
    have h' : φ (p*u) = φ (p*v) := sub_left_injective h
    exact mul_left_cancel₀ hp0 (hφi (mC u hu) (mC v hv) h')
  have hfb : BijOn f (ball 0 1) V0 := by
    refine ⟨fun w hw => ?_, hfi.mono ball_subset_closedBall, fun v hv => ?_⟩
    · show φ (p*w) - z + z ∈ jordanIn Γ
      rw [sub_add_cancel, ← hφb]
      exact mem_image_of_mem _ (mB w hw)
    · have hv' : v + z ∈ φ '' ball 0 1 := hφb.symm ▸ hv
      obtain ⟨u, hu, e⟩ := hv'
      refine ⟨p⁻¹*u, ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, norm_inv, hp1, inv_one, one_mul]
        exact mem_ball_zero_iff.1 hu
      · show φ (p*(p⁻¹*u)) - z = v
        rw [mul_inv_cancel_left₀ hp0, e, add_sub_cancel_right]
  set g := invFunOn f (ball (0:ℂ) 1) with hg
  have hgc : IsConformalBijection g V0 (ball 0 1) := isConformalBijection_invFunOn isOpen_ball ⟨hfd, hfb⟩
  have hgf : LeftInvOn g f (ball 0 1) := hfb.injOn.leftInvOn_invFunOn
  have hfg : RightInvOn g f V0 := fun v hv => invFunOn_eq (hfb.surjOn hv)
  have hg0 : g 0 = 0 := by
    have := hgf (mem_ball_self one_pos : (0:ℂ) ∈ ball (0:ℂ) 1)
    rwa [hf0] at this
  have hgd : ∀ v ∈ V0, DifferentiableAt ℂ g v := fun v hv => hgc.1.differentiableAt (hVo.mem_nhds hv)
  have hdg : ∀ v ∈ V0, deriv g v ≠ 0 := by
    intro v hv h
    have h1 : HasDerivAt f (deriv f (g v)) (g v) :=
      (hfd.differentiableAt (isOpen_ball.mem_nhds (hgc.2.mapsTo hv))).hasDerivAt
    have h2 := h1.comp v (hgd v hv).hasDerivAt
    have h3 : HasDerivAt (f ∘ g) 1 v :=
      (hasDerivAt_id v).congr_of_eventuallyEq (by
        filter_upwards [hVo.mem_nhds hv] with u hu using hfg hu)
    have := h2.unique h3
    rw [h, mul_zero] at this
    exact zero_ne_one this
  have hds : DifferentiableOn ℂ (dslope g 0) V0 :=
    (Complex.differentiableOn_dslope (hVo.mem_nhds h0V)).2 hgc.1
  have hdsne : ∀ v ∈ V0, dslope g 0 v ≠ 0 := by
    intro v hv
    rcases eq_or_ne v 0 with rfl | h
    · rw [dslope_same]; exact hdg 0 h0V
    · rw [dslope_of_ne _ h, slope_def_field, hg0, sub_zero, sub_zero]
      refine div_ne_zero (fun e => h ?_) h
      have := hfg hv
      rw [e, hf0] at this
      exact this.symm
  obtain ⟨M1, hM1d, hM10, hM1e⟩ := log_from (fun w => deriv g (f w))
    ((hgc.1.deriv hVo).comp hfd hfb.mapsTo) (fun w hw => hdg _ (hfb.mapsTo hw))
  obtain ⟨M2, hM2d, hM20, hM2e⟩ := log_from (fun w => dslope g 0 (f w))
    (hds.comp hfd hfb.mapsTo) (fun w hw => hdsne _ (hfb.mapsTo hw))
  set a : ℂ → ℝ := fun v => (M1 (g v)).im with ha
  set ℓ : ℂ → ℝ := fun v => (M2 (g v)).im with hℓ
  have hac : ContinuousOn a V0 :=
    Complex.continuous_im.comp_continuousOn (hM1d.continuousOn.comp hgc.1.continuousOn hgc.2.mapsTo)
  have hℓc : ContinuousOn ℓ V0 :=
    Complex.continuous_im.comp_continuousOn (hM2d.continuousOn.comp hgc.1.continuousOn hgc.2.mapsTo)
  have hℓ0 : ℓ 0 = a 0 := by
    simp only [ha, hℓ, hg0, hM10, hM20, hf0, dslope_same]
  have haA : ∀ v ∈ V0, ArgOf (a v) (deriv g v) := by
    intro v hv
    have e : Complex.exp (M1 (g v)) = deriv g v := by
      rw [hM1e _ (hgc.2.mapsTo hv), hfg hv]
    rw [← e]; exact argOf_exp _
  have hℓA : ∀ v ∈ V0, ArgOf (ℓ v) (dslope g 0 v) := by
    intro v hv
    have e : Complex.exp (M2 (g v)) = dslope g 0 v := by
      rw [hM2e _ (hgc.2.mapsTo hv), hfg hv]
    rw [← e]; exact argOf_exp _
  set V : Window := ⟨V0, hVo⟩ with hV
  set F : SphereMap := atInfinity f with hF
  have hD : points dWin = ball (0:ℂ) 1 := by
    show interior (Metric.ball (0:ℂ) 1) = ball (0:ℂ) 1
    exact isOpen_ball.interior_eq
  have hdisc : IsRegion disc :=
    region_pt isOpen_ball ((convex_ball (0:ℂ) 1).isConnected (nonempty_ball.2 one_pos))
  have hVr : IsRegion (onSphere V) := region_pt hVo hVc
  have hcl : closure disc ⊆ pt '' closedBall (0:ℂ) 1 :=
    closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall (0:ℂ) 1).image OnePoint.continuous_coe).isClosed
  have hFc : ContinuousOn F (closure disc) := (continuousOn_atInfinity hfc).mono hcl
  have hFb : BijOn F disc (onSphere V) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨f w, hfb.mapsTo hw, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h
      have h' : f u = f v := OnePoint.coe_injective h
      rw [hfb.injOn hu hv h']
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨w, hw, e⟩ := hfb.surjOn hv
      exact ⟨pt w, ⟨w, hw, rfl⟩, by rw [← e]; rfl⟩
  have hFu : IsUniformization F disc (onSphere V) := by
    refine ⟨hdisc, hVr, hFb, hFc.mono subset_closure, fun w hw _ => ?_⟩
    obtain ⟨u, hu, e⟩ := hw
    have : u = w := OnePoint.coe_injective e
    exact hfd.differentiableAt (isOpen_ball.mem_nhds (this ▸ hu))
  have hid : IsUniformization (id : SphereMap) disc (onSphere dWin) := by
    have e : onSphere dWin = disc := by
      show pt '' points dWin = pt '' ball (0:ℂ) 1
      rw [hD]
    rw [e]
    exact ⟨hdisc, hdisc, bijOn_id _, continuousOn_id, fun w _ _ => differentiableAt_id⟩
  refine ⟨V, f, g, a, ℓ, F, ⟨⟨id, hid⟩, ⟨F, hFu⟩, hf0, ?_, ?_, ?_, hac, haA⟩, hℓc, hℓ0, hℓA,
    ⟨hFu, hFc⟩, ?_, fun _ _ => rfl, ?_, ?_, ?_⟩
  · show DifferentiableOn ℂ f (points dWin)
    rw [hD]; exact hfd
  · show BijOn f (points dWin) V0
    rw [hD]; exact hfb
  · show InvOn g f (points dWin) V0
    rw [hD]; exact ⟨hgf, hfg⟩
  · refine InjOn.mono hcl ?_
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h
    have h' : f u = f v := OnePoint.coe_injective h
    rw [hfi hu hv h']
  · ext x
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v+z, hv, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨pt (u-z), ⟨u-z, ?_, rfl⟩, ?_⟩
      · show u - z + z ∈ jordanIn Γ
        rwa [sub_add_cancel]
      · show pt (u - z + z) = pt u
        rw [sub_add_cancel]
  · show pt (φ (p*1) - z + z) = pt y
    rw [mul_one, sub_add_cancel, hpy]
  · intro x hx hxy
    obtain ⟨q, hq, hqx⟩ : x ∈ φ '' sphere 0 1 := hφs.symm ▸ hx
    have hq1 : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
    set u := q/p with hu
    have hu1 : ‖u‖ = 1 := by rw [hu, norm_div, hq1, hp1, div_one]
    have hune : u ≠ 1 := by
      intro h
      have : q = p := by rwa [hu, div_eq_one_iff_eq hp0] at h
      exact hxy (by rw [← hqx, this, hpy])
    have hcis : cis u.arg = u := by
      have := Complex.norm_mul_exp_arg_mul_I u
      rwa [hu1, Complex.ofReal_one, one_mul] at this
    have harg : u.arg ≠ 0 := by
      intro h
      apply hune
      rw [← hcis, h]
      simp [cis]
    have fin : ∀ θ, cis θ = u → translate z (F (pt (cis θ))) = pt x := by
      intro θ hθ
      show pt (φ (p * cis θ) - z + z) = pt x
      rw [hθ, sub_add_cancel, hu, mul_div_cancel₀ _ hp0, hqx]
    have hπ := Complex.neg_pi_lt_arg u
    have hπ' := Complex.arg_le_pi u
    have hft : fullTurn = 2*π := rfl
    rcases lt_or_gt_of_ne harg with h | h
    · refine ⟨u.arg + 2*π, ⟨by linarith, by rw [hft]; linarith⟩, fin _ ?_⟩
      conv_rhs => rw [← hcis]
      unfold cis
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      push_cast
      rw [Complex.exp_two_pi_mul_I, mul_one]
    · exact ⟨u.arg, ⟨h, by rw [hft]; linarith [Real.pi_pos]⟩, fin _ hcis⟩

end IGBlueprint.PrintedIV
