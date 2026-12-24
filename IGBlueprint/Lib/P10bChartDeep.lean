import IGBlueprint.Lib.P10bChartBranch

/-! # The branch of the turn deep inside the disk

The defect between the angle of the normalized quotient, the rotation of the chart and the lift
of the collar map vanishes: for a small hull the collar map extends far towards the center of
the disk, where all terms are small. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real ComplexConjugate Interval

namespace IGBlueprint.PrintedIV.P10bChart
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N21_3 (chart puncDisc recipChart HConv)

/-- The defect between the three angles. -/
def Phi (f : ℂ → ℂ) (a ℓ : ℂ → ℝ) (h : ℝ) (K : Set ℂ) (ζ : ℂ) : ℝ :=
  (qq K (E ζ)).im - (qq (f '' K) (E (Lam f a h K ζ))).im + ℓ (f (F K (E ζ))) - (Lam f a h K ζ - ζ).re

/-- The mean of a periodic holomorphic function over a period does not depend on the height. -/
theorem strip_mean {G : ℂ → ℂ} {y₁ y₂ : ℝ} (hG : DifferentiableOn ℂ G {w | w.im ∈ uIcc y₁ y₂})
    (hp : ∀ w : ℂ, w.im ∈ uIcc y₁ y₂ → G (w + 2*π) = G w) :
    (∫ θ in (0:ℝ)..2*π, G (θ + y₁ * Complex.I)) = ∫ θ in (0:ℝ)..2*π, G (θ + y₂ * Complex.I) := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G (y₁ * Complex.I)
    (2*π + y₂ * Complex.I) (hG.mono fun w hw => by
      have := hw.2
      simpa using this)
  have h1 : (∫ y in y₁..y₂, G ((2*π : ℂ) + y * Complex.I)) = ∫ y in y₁..y₂, G (0 + y * Complex.I) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    have := hp (y * Complex.I) (by simpa using hy)
    simp only [zero_add]
    rw [add_comm]
    exact this
  have e1 : (y₁ * Complex.I).re = 0 := by simp
  have e2 : (y₁ * Complex.I).im = y₁ := by simp
  have e3 : ((2*π : ℂ) + y₂ * Complex.I).re = 2*π := by simp
  have e4 : ((2*π : ℂ) + y₂ * Complex.I).im = y₂ := by simp
  simp only [e1,e2,e3,e4,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_zero] at h
  rw [h1,add_sub_cancel_right,sub_eq_zero] at h
  exact h

section
variable {U V : Set ℂ} {f g : ℂ → ℂ} {a ℓ : ℂ → ℝ} (c : Ch U V f g a) {C O : Set ℂ} {h : ℝ}
  (cl : Collar U C O h) (hℓc : ContinuousOn ℓ V) (hℓ0 : ℓ 0 = a 0)
  (hℓa : ∀ w ∈ V, ArgOf (ℓ w) (dslope g 0 w))
include c cl hℓa

theorem Phi_int {K : Set ℂ} (hK : Hull K) (hKC : K ⊆ C) {ζ : ℂ} (hζ : ζ ∈ S h) :
    ∃ n : ℤ, Phi f a ℓ h K ζ = n * (2*π) := by
  have hKU : K ⊆ U := hKC.trans cl.level.sub
  have sp := Lam_spec c cl hK hKC
  obtain ⟨A,hA,he,hr,hk⟩ := sp.branch
  have hx := punc_of_S hζ
  have hz : F K (E ζ) ∈ U := cl.memU hK hKC (E_mem hζ)
  have hL : E (Lam f a h K ζ) = LL f K (E ζ) := sp.exp ζ hζ
  have hd := lift_deriv (LL_diff c cl hK hKC) (sp.diff.mono S_sub_T) sp.exp hζ
  have hy0 : LL f K (E ζ) ≠ 0 := (mem_punc.1 (LL_mem c cl hK hKC (E_mem hζ))).2
  have hA' : Complex.exp (A ζ) = E ζ * deriv (LL f K) (E ζ) / LL f K (E ζ) := by
    rw [he ζ (S_sub_T hζ),eq_div_iff hy0,mul_comm,hd,mul_comm]
  obtain ⟨n,hn⟩ := theta_int c hℓa hK hKU hx hz hA'
  refine ⟨n,?_⟩
  rw [← hn]
  have hκ := hk ζ hζ
  have hturn : turn K (F K (E ζ)) = turnD K (E ζ) := by rw [turn,hK.J_F hx]
  have hturn' : turn (f '' K) (f (F K (E ζ))) = turnD (f '' K) (LL f K (E ζ)) := rfl
  simp only [kap,hturn,hturn',turnD_eq] at hκ
  unfold Phi
  rw [hL]
  simp only [Complex.sub_im]
  linarith

omit cl hℓa in
theorem chart_lip : ∃ ρ₀ > 0, ∃ Lf ≥ (1:ℝ), ∃ Lg ≥ (1:ℝ), ∀ z : ℂ, ‖z‖ ≤ ρ₀ →
    z ∈ U ∧ ‖f z‖ ≤ Lf * ‖z‖ ∧ ‖z‖ ≤ Lg * ‖f z‖ := by
  have h0V : (0:ℂ) ∈ V := c.f0 ▸ c.fmem c.zU
  have hf := c.fderiv c.zU
  have hg := c.gderiv h0V
  obtain ⟨Lf,hLf⟩ := hf.isBigO_sub.bound
  obtain ⟨Lg,hLg⟩ := hg.isBigO_sub.bound
  simp only [c.f0,c.g0,sub_zero] at hLf hLg
  have hfc : Tendsto f (𝓝 0) (𝓝 0) := by
    have := hf.continuousAt.tendsto; rwa [c.f0] at this
  have hev : ∀ᶠ z in 𝓝 (0:ℂ), z ∈ U ∧ ‖f z‖ ≤ max Lf 1 * ‖z‖ ∧ ‖z‖ ≤ max Lg 1 * ‖f z‖ := by
    filter_upwards [c.oU.mem_nhds c.zU,hLf,hfc.eventually hLg] with z h1 h2 h3
    rw [c.gf h1] at h3
    exact ⟨h1,h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
      h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  obtain ⟨ρ₀,hρ,hsub⟩ := nhds_basis_closedBall.eventually_iff.1 hev
  exact ⟨ρ₀,hρ,max Lf 1,le_max_right _ _,max Lg 1,le_max_right _ _,fun z hz =>
    hsub (mem_closedBall_zero_iff.2 hz)⟩

include hℓc hℓ0

set_option maxHeartbeats 4000000 in
/-- The defect vanishes for hulls of very negative capacity. -/
theorem Phi_deep : ∀ᶠ s in atBot, ∀ K, Hull K → K ⊆ C → capOf K = s → ∀ ζ ∈ S h,
    Phi f a ℓ h K ζ = 0 := by
  obtain ⟨ρ₀,hρ,Lf,hLf,Lg,hLg,hlip⟩ := chart_lip c
  set C₀ := Real.log (11808 * Lf * Lg) with hC₀
  have hLL : (0:ℝ) < 11808 * Lf * Lg := by
    have h1 : 0 < Lf := lt_of_lt_of_le one_pos hLf
    have h2 : 0 < Lg := lt_of_lt_of_le one_pos hLg
    positivity
  have hLf0 : 0 < Lf := lt_of_lt_of_le one_pos hLf
  have hLg0 : 0 < Lg := lt_of_lt_of_le one_pos hLg
  have h0V : (0:ℂ) ∈ V := c.f0 ▸ c.fmem c.zU
  have hπ := Real.pi_pos
  obtain ⟨δ,hδ,hturn⟩ := turn_small (ε := π/8) (by positivity)
  have hℓcont : ContinuousAt (fun w => ℓ w - a w) 0 :=
    (hℓc.continuousAt (c.oV.mem_nhds h0V)).sub (c.acont.continuousAt (c.oV.mem_nhds h0V))
  obtain ⟨η,hη,hℓa'⟩ := Metric.continuousAt_iff.1 hℓcont (π/8) (by positivity)
  obtain ⟨η₁,hη₁,harg⟩ := Metric.continuousAt_iff.1 (Complex.continuousAt_arg (x := 1) (by simp))
    (π/8) (by positivity)
  set ε₁ := min η₁ (1/2) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min hη₁ (by norm_num)
  set H := Real.log 10 with hH
  have hMt : Tendsto (fun s : ℝ => Real.log (ρ₀/6) - s) atBot atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_neg_atBot_atTop
  have hyt : Tendsto (fun M : ℝ => (H + M)/2) atTop atTop :=
    (tendsto_atTop_add_const_left _ H tendsto_id).atTop_div_const two_pos
  have hRt : Tendsto (fun M : ℝ => (M - H)/4) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-H) tendsto_id).atTop_div_const (by norm_num : (0:ℝ) < 4)
  have hxt : Tendsto (fun M : ℝ => Real.exp (-((H + M)/2))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hyt
  have hzt : Tendsto (fun M : ℝ => (ρ₀/6) * Real.exp (-((M - H)/2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℝ => (M - H)/2) atTop atTop :=
      (tendsto_atTop_add_const_right _ (-H) tendsto_id).atTop_div_const two_pos
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (ρ₀/6)
  have hev : ∀ᶠ M in atTop, h ≤ M ∧ H + 4 ≤ M ∧ Real.exp (2*C₀) / ((M - H)/4) < ε₁ ∧
      Real.exp (-((H + M)/2)) < δ ∧ 576 * Lf * Lg * Real.exp (-((H + M)/2)) < δ ∧
      Lf * (6 * ((ρ₀/6) * Real.exp (-((M - H)/2)))) < η := by
    have h1 : Tendsto (fun M : ℝ => Real.exp (2*C₀) / ((M - H)/4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hRt
    have h2 : Tendsto (fun M : ℝ => 576 * Lf * Lg * Real.exp (-((H + M)/2))) atTop (𝓝 0) := by
      simpa using hxt.const_mul (576 * Lf * Lg)
    have h3 : Tendsto (fun M : ℝ => Lf * (6 * ((ρ₀/6) * Real.exp (-((M - H)/2))))) atTop (𝓝 0) := by
      simpa using (hzt.const_mul 6).const_mul Lf
    filter_upwards [eventually_ge_atTop h,eventually_ge_atTop (H+4),h1.eventually_lt_const hε₁0,
      hxt.eventually_lt_const hδ,h2.eventually_lt_const hδ,h3.eventually_lt_const hη] with M
      m1 m2 m3 m4 m5 m6 using ⟨m1,m2,m3,m4,m5,m6⟩
  have he48 : ∀ᶠ s in atBot, 48 * Real.exp s ≤ ρ₀ := by
    have h1 : Tendsto (fun s => 48 * Real.exp s) atBot (𝓝 0) := by
      simpa using Real.tendsto_exp_atBot.const_mul 48
    exact (h1.eventually_lt_const hρ).mono fun _ => le_of_lt
  filter_upwards [hMt.eventually hev,he48] with s hs hs48 K hK hKC hcap ζ₁ hζ₁
  obtain ⟨hhM,hHM,hsmall,hxδ,hyδ,hzη⟩ := hs
  set M := Real.log (ρ₀/6) - s with hM
  set y := (H + M)/2 with hy
  set r := (M - H)/4 with hr
  have hH0 : 0 < H := Real.log_pos (by norm_num)
  have hr0 : 0 < r := by rw [hr]; linarith
  have hM0 : 0 < M := by linarith
  have hes : Real.exp s = (ρ₀/6) * Real.exp (-M) := by
    rw [hM,neg_sub,Real.exp_sub,Real.exp_log (by positivity : (0:ℝ) < ρ₀/6)]
    field_simp
  have hKU : K ⊆ U := hKC.trans cl.level.sub
  have hK' := c.hull hK hKU
  set t := capOf (f '' K) with ht
  have het := Real.exp_pos t
  have hes0 := Real.exp_pos s
  have hKn : K ⊆ closedBall 0 (48 * Real.exp s) := hcap ▸ hull_norm hK
  have hKρ : ∀ z ∈ K, ‖z‖ ≤ ρ₀ := fun z hz => (mem_closedBall_zero_iff.1 (hKn hz)).trans hs48
  have ht1 : Real.exp t ≤ 48 * Lf * Real.exp s := by
    refine hK'.cap_le ?_
    rintro _ ⟨z,hz,rfl⟩
    rw [mem_closedBall_zero_iff]
    refine (hlip z (hKρ z hz)).2.1.trans ?_
    have := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 (hKn hz)) hLf0.le
    linarith
  have ht2 : Real.exp s ≤ 48 * Lg * Real.exp t := by
    rw [← hcap]
    refine hK.cap_le fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    refine (hlip z (hKρ z hz)).2.2.trans ?_
    have := mul_le_mul_of_nonneg_left
      (mem_closedBall_zero_iff.1 (hull_norm hK' (mem_image_of_mem f hz))) hLg0.le
    rw [← ht] at this
    linarith
  -- points of the deep strip
  have hpt : ∀ ζ ∈ S M, E ζ ∈ (puncDisc : Set ℂ) ∧ ‖E ζ‖ = Real.exp (-ζ.im) ∧
      ‖F K (E ζ)‖ ≤ 6 * Real.exp s / ‖E ζ‖ ∧ ‖F K (E ζ)‖ ≤ ρ₀ := by
    intro ζ hζ
    have hx := punc_of_S hζ
    have hx1 := mem_punc.1 hx
    have h1 : ‖F K (E ζ)‖ ≤ 6 * Real.exp s / ‖E ζ‖ := hcap ▸ F_le hK hx1.1.le hx1.2
    refine ⟨hx,norm_E ζ,h1,h1.trans ?_⟩
    rw [div_le_iff₀ (norm_pos_iff.2 hx1.2),norm_E,hes]
    have h2 : Real.exp (-M) ≤ Real.exp (-ζ.im) := Real.exp_le_exp.2 (by linarith [hζ.2])
    have h3 := mul_le_mul_of_nonneg_left h2 hρ.le
    linarith
  have hzU : ∀ ζ ∈ S M, F K (E ζ) ∈ U := fun ζ hζ => (hlip _ (hpt ζ hζ).2.2.2).1
  have hchain := fun ζ (hζ : ζ ∈ S M) => chain c hK hKU (hpt ζ hζ).1 (hzU ζ hζ)
  have hdata := fun ζ (hζ : ζ ∈ S M) => point_data c hK hKU (hpt ζ hζ).1 (hzU ζ hζ)
  have hLLd : DifferentiableOn ℂ (LL f K) (Col M) := by
    intro w hw
    have hw1 : w ∈ (puncDisc : Set ℂ) := Col_sub hw
    have hw0 : 0 < ‖w‖ := lt_trans (Real.exp_pos _) hw.1
    have hwU : F K w ∈ U := by
      refine (hlip _ ?_).1
      refine (hcap ▸ F_le hK (mem_punc.1 hw1).1.le (mem_punc.1 hw1).2 :
        ‖F K w‖ ≤ 6 * Real.exp s / ‖w‖).trans ?_
      rw [div_le_iff₀ hw0,hes]
      have h3 := mul_le_mul_of_nonneg_left hw.1.le hρ.le
      linarith
    exact (chain c hK hKU hw1 hwU).1.differentiableAt.differentiableWithinAt
  have hLL0 : ∀ ζ ∈ S M, LL f K (E ζ) ≠ 0 := fun ζ hζ => (mem_punc.1 (hdata ζ hζ).2.1).2
  -- the lift on the deep strip
  have sp := Lam_spec c cl hK hKC
  obtain ⟨A,hAd,hAe,hAr,hAk⟩ := sp.branch
  have hh := cl.pos
  set ζ₀ : ℂ := (h/2 : ℝ) * Complex.I with hζ₀
  have hζ₀h : ζ₀ ∈ S h := by
    refine ⟨?_,?_⟩ <;> simp [hζ₀] <;> linarith
  have hSS : S h ⊆ S M := fun ζ hζ => ⟨hζ.1,hζ.2.trans_le hhM⟩
  have hSne : (S M).Nonempty := ⟨ζ₀,hSS hζ₀h⟩
  have hShc : IsPreconnected (S h) := (convex_S h).isPreconnected
  have hSMc : IsPreconnected (S M) := (convex_S M).isPreconnected
  obtain ⟨gl,hgl,hgle⟩ := log_on_convex (isOpen_S M) (convex_S M) hSne
    (hLLd.comp E_diff.differentiableOn fun ζ hζ => E_mem hζ) hLL0
  obtain ⟨G,hGd,hGe,hGL⟩ : ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (S M) ∧
      (∀ ζ ∈ S M, E (G ζ) = LL f K (E ζ)) ∧ EqOn G (Lam f a h K) (S h) := by
    have h1 : ∀ ζ ∈ S M, E (-Complex.I * gl ζ) = LL f K (E ζ) := fun ζ hζ => by
      have : -Complex.I * gl ζ * Complex.I = gl ζ := by
        rw [mul_comm,← mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]
      rw [E,this]
      exact hgle ζ hζ
    have h2 : Complex.exp (Lam f a h K ζ₀ * Complex.I) =
        Complex.exp (-Complex.I * gl ζ₀ * Complex.I) :=
      (sp.exp ζ₀ hζ₀h).trans (h1 ζ₀ (hSS hζ₀h)).symm
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    have h3 : Lam f a h K ζ₀ = -Complex.I * gl ζ₀ + n * (2*π) :=
      mul_right_cancel₀ Complex.I_ne_zero (by rw [hn]; ring)
    set G : ℂ → ℂ := fun ζ => -Complex.I * gl ζ + n * (2*π) with hG
    have hGd : DifferentiableOn ℂ G (S M) := (hgl.const_mul _).add_const _
    have hGe : ∀ ζ ∈ S M, E (G ζ) = LL f K (E ζ) := fun ζ hζ => by
      rw [hG]
      simp only
      rw [E_add,E_int,mul_one]
      exact h1 ζ hζ
    refine ⟨G,hGd,hGe,fun ζ hζ => ?_⟩
    have h4 : EqOn (fun ζ => G ζ * Complex.I) (fun ζ => Lam f a h K ζ * Complex.I) (S h) := by
      refine eqOn_of_exp hShc ((hGd.continuousOn.mono hSS).mul continuousOn_const)
        ((sp.diff.continuousOn.mono S_sub_T).mul continuousOn_const)
        (fun w hw => (hGe w (hSS hw)).trans (sp.exp w hw).symm) hζ₀h ?_
      rw [hG,h3]
    exact mul_right_cancel₀ Complex.I_ne_zero (h4 hζ)
  have hG' : ∀ ζ ∈ S M, deriv G ζ = E ζ * deriv (LL f K) (E ζ) / LL f K (E ζ) := fun ζ hζ => by
    have := lift_deriv hLLd hGd hGe hζ
    rw [eq_div_iff (hLL0 ζ hζ),mul_comm,this,mul_comm]
  have hG'0 : ∀ ζ ∈ S M, deriv G ζ ≠ 0 := fun ζ hζ => by
    rw [hG' ζ hζ]
    exact div_ne_zero (mul_ne_zero (E_ne ζ) (hchain ζ hζ).2.2) (hLL0 ζ hζ)
  have hG'd : DifferentiableOn ℂ (deriv G) (S M) := hGd.deriv (isOpen_S M)
  -- the logarithm of the derivative
  obtain ⟨B,hBd,hBe,hBA⟩ : ∃ B : ℂ → ℂ, DifferentiableOn ℂ B (S M) ∧
      (∀ ζ ∈ S M, Complex.exp (B ζ) = deriv G ζ) ∧ EqOn B A (S h) := by
    obtain ⟨B₀,hB₀,hB₀e⟩ := log_on_convex (isOpen_S M) (convex_S M) hSne hG'd hG'0
    have hGA : ∀ ζ ∈ S h, deriv G ζ = Complex.exp (A ζ) := fun ζ hζ => by
      rw [hAe ζ (S_sub_T hζ)]
      exact (hGL.eventuallyEq_of_mem ((isOpen_S h).mem_nhds hζ)).deriv_eq
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
      ((hGA ζ₀ hζ₀h).symm.trans (hB₀e ζ₀ (hSS hζ₀h)).symm)
    set B : ℂ → ℂ := fun ζ => B₀ ζ + n * (2*π*Complex.I) with hB
    have hBe : ∀ ζ ∈ S M, Complex.exp (B ζ) = deriv G ζ := fun ζ hζ => by
      rw [hB]
      simp only
      rw [Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
      exact hB₀e ζ hζ
    have hBd : DifferentiableOn ℂ B (S M) := hB₀.add_const _
    refine ⟨B,hBd,hBe,?_⟩
    refine eqOn_of_exp hShc (hBd.continuousOn.mono hSS) (hAd.continuousOn.mono S_sub_T)
      (fun w hw => (hBe w (hSS hw)).trans (hGA w hw)) hζ₀h ?_
    rw [hB,hn]
  have hper : ∀ ζ : ℂ, E (ζ + 2*π) = E ζ := fun ζ => by rw [E_add,E_turn,mul_one]
  have hSadd : ∀ ζ ∈ S M, ζ + 2*π ∈ S M := fun ζ hζ => by exact_mod_cast add_mem_S hζ (2*π)
  have hAper : ∀ ζ ∈ T h, A (ζ + 2*π) = A ζ := by
    have hTadd : ∀ ζ ∈ T h, ζ + 2*π ∈ T h := fun ζ hζ => by exact_mod_cast add_mem_T hζ (2*π)
    have h0 : (0:ℂ) ∈ T h := by exact_mod_cast ofReal_mem_T hh 0
    have h2π : (2*π : ℂ) ∈ T h := by
      have := hTadd 0 h0; rwa [zero_add] at this
    have hd : ∀ ζ ∈ T h, deriv (Lam f a h K) (ζ + 2*π) = deriv (Lam f a h K) ζ := fun ζ hζ => by
      have h1 : (fun w => Lam f a h K (w + 2*π)) =ᶠ[𝓝 ζ] fun w => Lam f a h K w + 2*π := by
        filter_upwards [(isOpen_T h).mem_nhds hζ] with w hw using sp.per w hw
      have h2 := h1.deriv_eq
      rwa [deriv_comp_add_const,deriv_add_const] at h2
    have he : ∀ ζ ∈ T h, Complex.exp (A (ζ + 2*π)) = Complex.exp (A ζ) := fun ζ hζ => by
      rw [hAe _ (hTadd ζ hζ),hAe ζ hζ,hd ζ hζ]
    have hTc : IsPreconnected (T h) := by
      have : Convex ℝ (T h) := by
        have h1 : T h = Complex.imLm ⁻¹' Ioo (-h) h := by
          ext z; simp [T,abs_lt]
        rw [h1]; exact (convex_Ioo _ _).linear_preimage _
      exact this.isPreconnected
    have hbase : A (0 + 2*π) = A 0 := by
      rw [zero_add]
      have h1 := he 0 h0
      rw [zero_add] at h1
      have r1 : A (2*π : ℂ) = ((A (2*π : ℂ)).re : ℂ) := by
        refine Complex.ext (by simp) ?_
        have := hAr (2*π)
        push_cast at this
        simpa using this
      have r2 : A 0 = ((A 0).re : ℂ) := by
        refine Complex.ext (by simp) ?_
        simpa using hAr 0
      rw [r1,r2,← Complex.ofReal_exp,← Complex.ofReal_exp,Complex.ofReal_inj] at h1
      rw [r1,r2,Real.exp_injective h1]
    exact eqOn_of_exp (a := fun w => A (w + 2*π)) (b := A) hTc
      (hAd.continuousOn.comp (continuous_id.add continuous_const).continuousOn hTadd)
      hAd.continuousOn he h0 hbase
  have hBper : ∀ ζ ∈ S M, B (ζ + 2*π) = B ζ := by
    have he : ∀ ζ ∈ S M, Complex.exp (B (ζ + 2*π)) = Complex.exp (B ζ) := fun ζ hζ => by
      rw [hBe _ (hSadd ζ hζ),hBe ζ hζ,hG' _ (hSadd ζ hζ),hG' ζ hζ,hper]
    have hbase : B (ζ₀ + 2*π) = B ζ₀ := by
      have h1 : ζ₀ + 2*π ∈ S h := by exact_mod_cast add_mem_S hζ₀h (2*π)
      rw [hBA h1,hBA hζ₀h,hAper ζ₀ (S_sub_T hζ₀h)]
    exact eqOn_of_exp (a := fun w => B (w + 2*π)) (b := B) hSMc
      (hBd.continuousOn.comp (continuous_id.add continuous_const).continuousOn hSadd)
      hBd.continuousOn he (hSS hζ₀h) hbase
  -- the mean of the angle vanishes
  have hyM : y < M := by rw [hy]; linarith
  have hy0 : 0 < y := by rw [hy]; linarith
  have hline : ∀ θ : ℝ, ((θ : ℂ) + y * Complex.I) ∈ S M := fun θ => by
    refine ⟨?_,?_⟩ <;> simp <;> assumption
  have hmean : (∫ θ in (0:ℝ)..2*π, B (θ + y * Complex.I)).im = 0 := by
    have hu : ∀ w : ℂ, w.im ∈ uIcc (h/2) y → w ∈ S M := fun w hw => by
      have h1 : min (h/2) y ≤ w.im := hw.1
      have h2 : w.im ≤ max (h/2) y := hw.2
      exact ⟨lt_of_lt_of_le (lt_min (by linarith) hy0) h1,
        lt_of_le_of_lt h2 (max_lt (by linarith) hyM)⟩
    have hu0 : ∀ w : ℂ, w.im ∈ uIcc 0 (h/2) → w ∈ T h := fun w hw => by
      rw [uIcc_of_le (by linarith : (0:ℝ) ≤ h/2)] at hw
      show |w.im| < h
      rw [abs_of_nonneg hw.1]
      linarith [hw.2]
    have h1 := strip_mean (G := B) (y₁ := h/2) (y₂ := y) (hBd.mono hu) fun w hw => hBper w (hu w hw)
    have h2 := strip_mean (G := A) (y₁ := 0) (y₂ := h/2) (hAd.mono hu0) fun w hw => hAper w (hu0 w hw)
    have h3 : (∫ θ in (0:ℝ)..2*π, B (θ + (h/2 : ℝ) * Complex.I)) =
        ∫ θ in (0:ℝ)..2*π, A (θ + (h/2 : ℝ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun θ _ => hBA ?_
      refine ⟨?_,?_⟩ <;> simp <;> linarith
    have h4 : (∫ θ in (0:ℝ)..2*π, A (θ + (0:ℝ) * Complex.I)) =
        ((∫ θ in (0:ℝ)..2*π, (A θ).re : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [Complex.ofReal_zero,zero_mul,add_zero]
      exact Complex.ext (by simp) (by simpa using hAr θ)
    rw [← h1,h3,← h2,h4,Complex.ofReal_im]
  -- the derivative is close to one at this height
  have hband : ∀ ζ : ℂ, H ≤ ζ.im → ζ.im < M → |(G ζ).im - ζ.im| ≤ C₀ := by
    intro ζ hζH hζM
    have hζ : ζ ∈ S M := ⟨lt_of_lt_of_le hH0 hζH,hζM⟩
    obtain ⟨hx,hxn,hzle,hzρ⟩ := hpt ζ hζ
    obtain ⟨_,hyp,hFy,_,_⟩ := hdata ζ hζ
    set x := E ζ with hxdef
    set z := F K x with hzdef
    set w := LL f K x with hwdef
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 (mem_punc.1 hx).2
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 (mem_punc.1 hyp).2
    have hx10 : ‖x‖ ≤ 1/10 := by
      rw [hxn]
      have h1 : Real.exp (-ζ.im) ≤ Real.exp (-H) := Real.exp_le_exp.2 (by linarith)
      have h2 : Real.exp (-H) = 1/10 := by
        rw [Real.exp_neg,hH,Real.exp_log (by norm_num : (0:ℝ) < 10),one_div]
      linarith
    have hzlo : Real.exp s ≤ 2 * ‖x‖ * ‖z‖ := by
      have h1 := hK.F_est (mem_punc.1 hx).1.le (mem_punc.1 hx).2
      rw [hcap,← hzdef] at h1
      have h2 := norm_le_norm_add_norm_sub z ((Real.exp s : ℂ)/x)
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hes0.le] at h2
      have h3 : Real.exp s / ‖x‖ ≤ ‖z‖ + 5 * Real.exp s := by linarith
      rw [div_le_iff₀ hx0] at h3
      have h4 := mul_le_mul_of_nonneg_left hx10 hes0.le
      nlinarith
    have hfz := (hlip z hzρ).2
    have hFw : F (f '' K) w = f z := hFy
    have hup : ‖f z‖ ≤ 6 * Real.exp t / ‖w‖ := by
      rw [← hFw,ht]
      exact F_le hK' (mem_punc.1 hyp).1.le (mem_punc.1 hyp).2
    have hlo : Real.exp t / ‖w‖ ≤ ‖f z‖ + 5 * Real.exp t := by
      have h1 := hK'.F_est (mem_punc.1 hyp).1.le (mem_punc.1 hyp).2
      rw [hFw,← ht] at h1
      have h2 := norm_le_norm_add_norm_sub' ((Real.exp t : ℂ)/w) (f z)
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg het.le,norm_sub_rev] at h2
      linarith
    have hA1 : ‖w‖ ≤ 576 * Lf * Lg * ‖x‖ := by
      rw [le_div_iff₀ hw0] at hup
      have h1 : Real.exp s ≤ 2 * ‖x‖ * (Lg * ‖f z‖) :=
        hzlo.trans (mul_le_mul_of_nonneg_left hfz.2 (by positivity))
      have h2 : Real.exp s * ‖w‖ ≤ Real.exp s * (576 * Lf * Lg * ‖x‖) := by
        have h3 := mul_le_mul_of_nonneg_right h1 hw0.le
        have h4 := mul_le_mul_of_nonneg_left hup (by positivity : (0:ℝ) ≤ 2 * ‖x‖ * Lg)
        have h5 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0:ℝ) ≤ 12 * ‖x‖ * Lg)
        nlinarith
      exact le_of_mul_le_mul_left h2 hes0
    have hA2 : ‖x‖ ≤ 11808 * Lf * Lg * ‖w‖ := by
      rw [div_le_iff₀ hw0] at hlo
      have h1 : ‖f z‖ * ‖x‖ ≤ 6 * Lf * Real.exp s := by
        rw [le_div_iff₀ hx0] at hzle
        have h2 := mul_le_mul_of_nonneg_right hfz.1 hx0.le
        have h3 := mul_le_mul_of_nonneg_left hzle hLf0.le
        nlinarith
      have h2 : Real.exp t * ‖x‖ ≤ 246 * Lf * Real.exp s * ‖w‖ := by
        have h3 := mul_le_mul_of_nonneg_right hlo hx0.le
        have h4 := mul_le_mul_of_nonneg_right h1 hw0.le
        have h5 : Real.exp t * ‖x‖ ≤ 48 * Lf * Real.exp s * 1 := by
          refine mul_le_mul ht1 (by linarith) hx0.le (by positivity)
        have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : (0:ℝ) ≤ 5 * ‖w‖)
        nlinarith
      have h7 : Real.exp t * ‖x‖ ≤ Real.exp t * (11808 * Lf * Lg * ‖w‖) := by
        have h8 := mul_le_mul_of_nonneg_right ht2 (by positivity : (0:ℝ) ≤ 246 * Lf * ‖w‖)
        nlinarith
      exact le_of_mul_le_mul_left h7 het
    have hA3 : ‖w‖ ≤ 11808 * Lf * Lg * ‖x‖ := by
      refine hA1.trans (mul_le_mul_of_nonneg_right ?_ hx0.le)
      have : 0 ≤ Lf * Lg := by positivity
      nlinarith
    have hwn : ‖w‖ = Real.exp (-(G ζ).im) := by
      rw [hwdef,hxdef,← hGe ζ hζ,norm_E]
    have l1 := Real.log_le_log hw0 hA3
    have l2 := Real.log_le_log hx0 hA2
    rw [Real.log_mul hLL.ne' hx0.ne',← hC₀] at l1
    rw [Real.log_mul hLL.ne' hw0.ne',← hC₀] at l2
    rw [hwn,Real.log_exp] at l1 l2
    rw [hxn,Real.log_exp] at l1 l2
    rw [abs_le]
    constructor <;> linarith
  have hderiv : ∀ θ : ℝ, ‖deriv G (θ + y * Complex.I) - 1‖ < ε₁ := by
    intro θ
    set z₀ : ℂ := θ + y * Complex.I with hz₀
    have hz₀im : z₀.im = y := by simp [hz₀]
    have hball : ∀ ζ ∈ closedBall z₀ r, H ≤ ζ.im ∧ ζ.im < M := by
      intro ζ hζ
      rw [mem_closedBall,dist_eq_norm] at hζ
      have h1 := (Complex.abs_im_le_norm (ζ - z₀)).trans hζ
      rw [Complex.sub_im,hz₀im,abs_le] at h1
      have e1 : H ≤ y - r := by rw [hy,hr]; linarith
      have e2 : y + r < M := by rw [hy,hr]; linarith
      exact ⟨by linarith [h1.1],by linarith [h1.2]⟩
    have hsub : closedBall z₀ r ⊆ S M := fun ζ hζ =>
      ⟨lt_of_lt_of_le hH0 (hball ζ hζ).1,(hball ζ hζ).2⟩
    set v : ℂ → ℂ := fun ζ => Complex.exp (-Complex.I * (G ζ - ζ)) with hv
    have hvn : ∀ ζ, ‖v ζ‖ = Real.exp ((G ζ).im - ζ.im) := fun ζ => by
      rw [hv]
      simp only
      rw [Complex.norm_exp]
      congr 1
      simp
    have hvd : DifferentiableOn ℂ v (S M) := ((hGd.sub differentiableOn_id).const_mul _).cexp
    have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z₀) (R := r)
      (C := Real.exp C₀) (f := v) hr0 (hvd.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl
      (fun ζ hζ => by
        have h2 := hball ζ (sphere_subset_closedBall hζ)
        rw [hvn]
        exact Real.exp_le_exp.2 (le_of_abs_le (hband ζ h2.1 h2.2)))
    have hz₀S : z₀ ∈ S M := hsub (mem_closedBall_self hr0.le)
    have h3 : deriv v z₀ = v z₀ * (-Complex.I * (deriv G z₀ - 1)) := by
      have h4 := ((hGd.differentiableAt ((isOpen_S M).mem_nhds hz₀S)).hasDerivAt.sub
        (hasDerivAt_id z₀)).const_mul (-Complex.I) |>.cexp
      exact h4.deriv
    have h5 : Real.exp (-C₀) ≤ ‖v z₀‖ := by
      rw [hvn]
      have h2 := hball z₀ (mem_closedBall_self hr0.le)
      exact Real.exp_le_exp.2 (neg_le_of_abs_le (hband z₀ h2.1 h2.2))
    rw [h3,norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul] at h1
    have h6 : Real.exp (-C₀) * ‖deriv G z₀ - 1‖ ≤ Real.exp C₀ / r :=
      (mul_le_mul_of_nonneg_right h5 (norm_nonneg _)).trans h1
    have h7 : ‖deriv G z₀ - 1‖ ≤ Real.exp (2*C₀) / r := by
      have h8 := mul_le_mul_of_nonneg_left h6 (Real.exp_pos C₀).le
      rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul,← mul_div_assoc,
        ← Real.exp_add,← two_mul] at h8
      exact h8
    exact h7.trans_lt hsmall
  have hargsmall : ∀ θ : ℝ, |(deriv G (θ + y * Complex.I)).arg| < π/8 := by
    intro θ
    have h1 := harg (x := deriv G (θ + y * Complex.I))
      (by rw [dist_eq_norm]; exact (hderiv θ).trans_le (min_le_left _ _))
    rwa [Real.dist_eq,Complex.arg_one,sub_zero] at h1
  have hcl : Continuous (fun θ : ℝ => (θ : ℂ) + y * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hBc : Continuous (fun θ : ℝ => B (θ + y * Complex.I)) :=
    hBd.continuousOn.comp_continuous hcl hline
  have hG'c : Continuous (fun θ : ℝ => deriv G (θ + y * Complex.I)) :=
    hG'd.continuousOn.comp_continuous hcl hline
  have hslit : ∀ θ : ℝ, deriv G (θ + y * Complex.I) ∈ Complex.slitPlane := fun θ => by
    have h1 : ‖deriv G (θ + y * Complex.I) - 1‖ < 1 :=
      (hderiv θ).trans_le ((min_le_right _ _).trans (by norm_num))
    have := Complex.mem_slitPlane_of_norm_lt_one h1
    rwa [add_sub_cancel] at this
  have hlogc : Continuous (fun θ : ℝ => Complex.log (deriv G (θ + y * Complex.I))) :=
    hG'c.clog hslit
  have hBsmall : |(B (((0:ℝ) : ℂ) + y * Complex.I)).im| < π/8 := by
    have he0 : ∀ θ : ℝ, Complex.exp (Complex.log (deriv G (θ + y * Complex.I))) =
        Complex.exp (B (θ + y * Complex.I)) := fun θ => by
      rw [Complex.exp_log (hG'0 _ (hline θ)),hBe _ (hline θ)]
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (he0 0).symm
    have heq : ∀ θ : ℝ, B (θ + y * Complex.I) =
        Complex.log (deriv G (θ + y * Complex.I)) + n * (2*π*Complex.I) := by
      have := eqOn_of_exp (S := (univ : Set ℝ)) (a := fun θ : ℝ => B (θ + y * Complex.I))
        (b := fun θ : ℝ => Complex.log (deriv G (θ + y * Complex.I)) + n * (2*π*Complex.I))
        isPreconnected_univ hBc.continuousOn (hlogc.add continuous_const).continuousOn
        (fun θ _ => by
          rw [Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
          exact (he0 θ).symm) (mem_univ (0:ℝ)) hn
      exact fun θ => this (mem_univ θ)
    have him : ∀ θ : ℝ, (B (θ + y * Complex.I)).im =
        (deriv G (θ + y * Complex.I)).arg + n * (2*π) := fun θ => by
      rw [heq θ,Complex.add_im,Complex.log_im]
      simp
    have hint : IntervalIntegrable (fun θ : ℝ => B (θ + y * Complex.I)) volume 0 (2*π) :=
      hBc.intervalIntegrable _ _
    have h1 := Complex.imCLM.intervalIntegral_comp_comm hint
    simp only [Complex.imCLM_apply] at h1
    rw [hmean] at h1
    have hargc : Continuous (fun θ : ℝ => (deriv G (θ + y * Complex.I)).arg) := by
      have : (fun θ : ℝ => (deriv G (θ + y * Complex.I)).arg) =
          fun θ : ℝ => (Complex.log (deriv G (θ + y * Complex.I))).im := by
        funext θ; rw [Complex.log_im]
      rw [this]
      exact Complex.continuous_im.comp hlogc
    simp only [him] at h1
    rw [intervalIntegral.integral_add (hargc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h1
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2*π) (C := π/8)
      (f := fun θ : ℝ => (deriv G (θ + y * Complex.I)).arg) (fun θ _ => (hargsmall θ).le)
    rw [Real.norm_eq_abs,sub_zero,abs_of_pos (by positivity : (0:ℝ) < 2*π)] at h2
    have hn0 : n = 0 := by
      have h3 : |(n:ℝ) * (2*π) * (2*π)| ≤ π/8 * (2*π) := by
        have : (n:ℝ) * (2*π) * (2*π) =
            -∫ θ in (0:ℝ)..2*π, (deriv G (θ + y * Complex.I)).arg := by linarith
        rw [this,abs_neg]; exact h2
      rw [abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2*π)] at h3
      have h4 := le_of_mul_le_mul_right h3 (by positivity : (0:ℝ) < 2*π)
      have h5 : |(n:ℝ)| < 1 := by
        by_contra! h6
        have := mul_le_mul_of_nonneg_right h6 (by positivity : (0:ℝ) ≤ 2*π)
        linarith
      have h7 : |n| < 1 := by exact_mod_cast h5
      exact Int.abs_lt_one_iff.1 h7
    rw [him,hn0]
    simpa using hargsmall 0
  -- the angle identity on the whole strip
  set Θ : ℂ → ℝ := fun ζ => (lL K (E ζ) - qq K (E ζ)).im -
    (lL (f '' K) (LL f K (E ζ)) - qq (f '' K) (LL f K (E ζ))).im +
    ℓ (f (F K (E ζ))) - a (f (F K (E ζ))) - (B ζ).im with hΘ
  have hΘint : ∀ ζ ∈ S M, ∃ n : ℤ, Θ ζ = n * (2*π) := fun ζ hζ =>
    theta_int c hℓa hK hKU (hpt ζ hζ).1 (hzU ζ hζ) ((hBe ζ hζ).trans (hG' ζ hζ))
  have hEm : MapsTo E (S M) (ball (0:ℂ) 1) := fun ζ hζ => ball_of_punc (hpt ζ hζ).1
  have hfz : ContinuousOn (fun ζ => f (F K (E ζ))) (S M) :=
    c.fd.continuousOn.comp (hK.F_diff.continuousOn.comp E_cont.continuousOn
      fun ζ hζ => (hpt ζ hζ).1) hzU
  have hfzV : MapsTo (fun ζ => f (F K (E ζ))) (S M) V := fun ζ hζ => c.fmem (hzU ζ hζ)
  have hyc : ContinuousOn (fun ζ => LL f K (E ζ)) (S M) :=
    hLLd.continuousOn.comp E_cont.continuousOn fun ζ hζ => E_mem hζ
  have hym : MapsTo (fun ζ => LL f K (E ζ)) (S M) (ball (0:ℂ) 1) := fun ζ hζ =>
    ball_of_punc (hdata ζ hζ).2.1
  have hΘc : ContinuousOn Θ (S M) := by
    have h1 : ∀ (N : Set ℂ) (hN : Hull N), ContinuousOn (fun w => lL N w - qq N w) (ball 0 1) :=
      fun N hN => (logD_spec hN.denL_props).1.continuousOn.sub (logD_spec hN.denQ_props).1.continuousOn
    have c1 := Complex.continuous_im.comp_continuousOn ((h1 K hK).comp E_cont.continuousOn hEm)
    have c2 := Complex.continuous_im.comp_continuousOn ((h1 _ hK').comp hyc hym)
    have c3 := hℓc.comp hfz hfzV
    have c4 := c.acont.comp hfz hfzV
    have c5 := Complex.continuous_im.comp_continuousOn hBd.continuousOn
    exact (((c1.sub c2).add c3).sub c4).sub c5
  set z₁ : ℂ := ((0:ℝ) : ℂ) + y * Complex.I with hz₁
  have hz₁S : z₁ ∈ S M := hline 0
  have hΘconst : ∀ ζ ∈ S M, Θ ζ = Θ z₁ := by
    intro ζ hζ
    have hexp : ∀ w ∈ S M, Complex.exp ((Θ w : ℂ) * Complex.I) = 1 := fun w hw => by
      obtain ⟨n,hn⟩ := hΘint w hw
      rw [hn]
      push_cast
      exact Complex.exp_int_mul_two_pi_mul_I n ▸ by rw [mul_assoc]
    have h1 := eqOn_of_exp (S := S M) (a := fun w => (Θ w : ℂ) * Complex.I)
      (b := fun _ => (Θ z₁ : ℂ) * Complex.I) hSMc
      ((Complex.continuous_ofReal.comp_continuousOn hΘc).mul continuousOn_const) continuousOn_const
      (fun w hw => (hexp w hw).trans (hexp z₁ hz₁S).symm) hz₁S rfl hζ
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h1)
  have hΘ0 : Θ z₁ = 0 := by
    have hz₁im : z₁.im = y := by simp [hz₁]
    obtain ⟨hx,hxn,hzle,hzρ⟩ := hpt z₁ hz₁S
    rw [hz₁im] at hxn
    have hxd : ‖E z₁‖ < δ := hxn ▸ hxδ
    have hwd : ‖LL f K (E z₁)‖ < δ := by
      have h1 := hband z₁ (by rw [hz₁im,hy]; linarith) (by rw [hz₁im]; exact hyM)
      have h2 : ‖LL f K (E z₁)‖ = Real.exp (-(G z₁).im) := by rw [← hGe z₁ hz₁S,norm_E]
      -- the sharper bound from the two hulls
      have hx0 : 0 < ‖E z₁‖ := norm_pos_iff.2 (mem_punc.1 hx).2
      obtain ⟨_,hyp,hFy,_,_⟩ := hdata z₁ hz₁S
      have hw0 : 0 < ‖LL f K (E z₁)‖ := norm_pos_iff.2 (mem_punc.1 hyp).2
      have hx10 : ‖E z₁‖ ≤ 1/10 := by
        rw [hxn]
        have h3 : Real.exp (-y) ≤ Real.exp (-H) := Real.exp_le_exp.2 (by rw [hy]; linarith)
        have h4 : Real.exp (-H) = 1/10 := by
          rw [Real.exp_neg,hH,Real.exp_log (by norm_num : (0:ℝ) < 10),one_div]
        linarith
      have hzlo : Real.exp s ≤ 2 * ‖E z₁‖ * ‖F K (E z₁)‖ := by
        have h3 := hK.F_est (mem_punc.1 hx).1.le (mem_punc.1 hx).2
        rw [hcap] at h3
        have h4 := norm_le_norm_add_norm_sub (F K (E z₁)) ((Real.exp s : ℂ)/E z₁)
        rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hes0.le] at h4
        have h5 : Real.exp s / ‖E z₁‖ ≤ ‖F K (E z₁)‖ + 5 * Real.exp s := by linarith
        rw [div_le_iff₀ hx0] at h5
        have h6 := mul_le_mul_of_nonneg_left hx10 hes0.le
        nlinarith
      have hup : ‖f (F K (E z₁))‖ ≤ 6 * Real.exp t / ‖LL f K (E z₁)‖ := by
        rw [← hFy,ht]
        exact F_le hK' (mem_punc.1 hyp).1.le (mem_punc.1 hyp).2
      have hA1 : ‖LL f K (E z₁)‖ ≤ 576 * Lf * Lg * ‖E z₁‖ := by
        rw [le_div_iff₀ hw0] at hup
        have h3 : Real.exp s ≤ 2 * ‖E z₁‖ * (Lg * ‖f (F K (E z₁))‖) :=
          hzlo.trans (mul_le_mul_of_nonneg_left (hlip _ hzρ).2.2 (by positivity))
        have h4 : Real.exp s * ‖LL f K (E z₁)‖ ≤ Real.exp s * (576 * Lf * Lg * ‖E z₁‖) := by
          have h5 := mul_le_mul_of_nonneg_right h3 hw0.le
          have h6 := mul_le_mul_of_nonneg_left hup (by positivity : (0:ℝ) ≤ 2 * ‖E z₁‖ * Lg)
          have h7 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0:ℝ) ≤ 12 * ‖E z₁‖ * Lg)
          nlinarith
        exact le_of_mul_le_mul_left h4 hes0
      rw [hxn] at hA1
      exact hA1.trans_lt hyδ
    have t1 := hturn K hK (E z₁) hxd
    have t2 := hturn (f '' K) hK' (LL f K (E z₁)) hwd
    have hfzη : ‖f (F K (E z₁))‖ < η := by
      have h1 : ‖F K (E z₁)‖ ≤ 6 * ((ρ₀/6) * Real.exp (-((M - H)/2))) := by
        refine hzle.trans (le_of_eq ?_)
        have e : Real.exp (-((M - H)/2)) = Real.exp (-M) / Real.exp (-y) := by
          rw [← Real.exp_sub]; congr 1; rw [hy]; ring
        rw [hxn,hes,e]
        ring
      exact ((hlip _ hzρ).2.1.trans (mul_le_mul_of_nonneg_left h1 hLf0.le)).trans_lt hzη
    have t3 := hℓa' (x := f (F K (E z₁))) (by rwa [dist_zero_right])
    rw [Real.dist_eq,hℓ0,sub_self,sub_zero] at t3
    have hsmallΘ : |Θ z₁| < 2*π := by
      have e1 : (lL K (E z₁) - qq K (E z₁)).im = turnD K (E z₁) + (qq K (E z₁)).im := by
        rw [turnD_eq,Complex.sub_im]; ring
      have e2 : (lL (f '' K) (LL f K (E z₁)) - qq (f '' K) (LL f K (E z₁))).im =
          turnD (f '' K) (LL f K (E z₁)) + (qq (f '' K) (LL f K (E z₁))).im := by
        rw [turnD_eq,Complex.sub_im]; ring
      have b1 := abs_lt.1 t1.1
      have b2 := abs_lt.1 t1.2
      have b3 := abs_lt.1 t2.1
      have b4 := abs_lt.1 t2.2
      have b5 := abs_lt.1 t3
      have b6 := abs_lt.1 hBsmall
      rw [hΘ]
      simp only
      rw [e1,e2,abs_lt]
      constructor <;> linarith [b1.1,b1.2,b2.1,b2.2,b3.1,b3.2,b4.1,b4.2,b5.1,b5.2,b6.1,b6.2]
    obtain ⟨n,hn⟩ := hΘint z₁ hz₁S
    rw [hn,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2*π)] at hsmallΘ
    have h1 : |(n:ℝ)| < 1 := by
      by_contra! h2
      have := mul_le_mul_of_nonneg_right h2 (by positivity : (0:ℝ) ≤ 2*π)
      linarith
    have h2 : |n| < 1 := by exact_mod_cast h1
    rw [hn,Int.abs_lt_one_iff.1 h2]
    simp
  -- on the collar the angle identity is the defect
  have hΦΘ : Phi f a ℓ h K ζ₁ = Θ ζ₁ := by
    have hζM := hSS hζ₁
    have hx := punc_of_S hζ₁
    have hκ := hAk ζ₁ hζ₁
    have hturnx : turn K (F K (E ζ₁)) = turnD K (E ζ₁) := by rw [turn,hK.J_F hx]
    have hturny : turn (f '' K) (f (F K (E ζ₁))) = turnD (f '' K) (LL f K (E ζ₁)) := rfl
    have hL : E (Lam f a h K ζ₁) = LL f K (E ζ₁) := sp.exp ζ₁ hζ₁
    simp only [kap,hturnx,hturny,turnD_eq] at hκ
    rw [hΘ]
    unfold Phi
    simp only
    rw [hL,hBA hζ₁]
    simp only [Complex.sub_im]
    linarith
  rw [hΦΘ,hΘconst ζ₁ (hSS hζ₁),hΘ0]

end

end IGBlueprint.PrintedIV.P10bChart
