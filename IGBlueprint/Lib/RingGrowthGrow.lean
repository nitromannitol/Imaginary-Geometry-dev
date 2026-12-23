import IGBlueprint.Lib.RingGrowth
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Ring growth: an essential map of rings does not shrink the modulus

For `g` holomorphic from `r < ‖z‖ < 1` to `s < ‖z‖ < 1`, outer circle to outer circle, the circle mean of `log ‖g‖` is
`k log ρ` with `k` the winding number. So `k ≥ 1`, `s ≤ r ^ k ≤ r`, and `s = r` forces `‖g z‖ = ‖z‖`.
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open scoped Real
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

namespace IGBlueprint.Lib.RingGrowth

theorem norm_circleMap_zero' {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) : ‖circleMap 0 ρ θ‖ = ρ := by
  rw [norm_circleMap_zero, abs_of_nonneg hρ]

theorem isPreconnected_ann {r : ℝ} (hr : 0 ≤ r) : IsPreconnected (Ann r 1) := by
  have h : Ann r 1 = (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) '' (Ioo r 1 ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      refine ⟨(‖z‖, Complex.arg z), ⟨hz, trivial⟩, ?_⟩
      simp [circleMap, Complex.norm_mul_exp_arg_mul_I]
    · rintro ⟨p, hp, rfl⟩
      have hp0 : 0 ≤ p.1 := hr.trans hp.1.1.le
      show r < ‖circleMap 0 p.1 p.2‖ ∧ ‖circleMap 0 p.1 p.2‖ < 1
      rw [norm_circleMap_zero' hp0]
      exact hp.1
  rw [h]
  refine (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  unfold circleMap
  fun_prop

theorem goalGrow : GoalGrow := by
  intro r s g hr hr1 hs hd hmaps hout
  have hU : IsOpen (Ann r 1) := isOpen_ann r 1
  have hz0 : ∀ z ∈ Ann r 1, z ≠ 0 := fun z hz => norm_pos_iff.1 (hr.trans hz.1)
  have hg0 : ∀ z ∈ Ann r 1, g z ≠ 0 := fun z hz => norm_pos_iff.1 (hs.trans (hmaps hz).1)
  set G : ℂ → ℂ := fun z => z * deriv g z / g z with hG
  have hGd : DifferentiableOn ℂ G (Ann r 1) := (differentiableOn_id.mul (hd.deriv hU)).div hd hg0
  have hmem : ∀ ρ ∈ Ioo r 1, ∀ θ : ℝ, circleMap 0 ρ θ ∈ Ann r 1 := by
    intro ρ hρ θ
    show r < ‖circleMap 0 ρ θ‖ ∧ ‖circleMap 0 ρ θ‖ < 1
    rw [norm_circleMap_zero' (hr.le.trans hρ.1.le)]
    exact hρ
  have hcm : ∀ ρ : ℝ, Continuous (circleMap 0 ρ) := fun ρ => by unfold circleMap; fun_prop
  have hgc : ∀ ρ ∈ Ioo r 1, Continuous fun θ => g (circleMap 0 ρ θ) := fun ρ hρ =>
    hd.continuousOn.comp_continuous (hcm ρ) (hmem ρ hρ)
  have hGc : ∀ ρ ∈ Ioo r 1, Continuous fun θ => G (circleMap 0 ρ θ) := fun ρ hρ =>
    hGd.continuousOn.comp_continuous (hcm ρ) (hmem ρ hρ)
  set I : ℝ → ℂ := fun ρ => ∫ θ in (0 : ℝ)..2 * π, G (circleMap 0 ρ θ) with hI
  have hcircle : ∀ ρ ∈ Ioo r 1, (∮ z in C(0, ρ), (z - 0)⁻¹ • G z) = Complex.I * I ρ := by
    intro ρ hρ
    rw [circleIntegral, hI]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have h0 : circleMap 0 ρ θ ≠ 0 := hz0 _ (hmem ρ hρ θ)
    simp only [deriv_circleMap, sub_zero, smul_eq_mul]
    field_simp
  have hconst : ∀ a ∈ Ioo r 1, ∀ b ∈ Ioo r 1, a ≤ b → I b = I a := by
    intro a ha b hb hab
    have hsub : closedBall (0 : ℂ) b \ ball 0 a ⊆ Ann r 1 := fun z hz =>
      ⟨ha.1.trans_le (not_lt.1 fun h => hz.2 (mem_ball_zero_iff.2 h)),
        (mem_closedBall_zero_iff.1 hz.1).trans_lt hb.2⟩
    have h := Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable (hr.trans ha.1) hab (s := ∅)
      (c := 0) (f := G) countable_empty (hGd.continuousOn.mono hsub) (fun z hz => hGd.differentiableAt
        (hU.mem_nhds (hsub ⟨ball_subset_closedBall hz.1.1, fun h => hz.1.2 (ball_subset_closedBall h)⟩)))
    rw [hcircle a ha, hcircle b hb] at h
    exact mul_left_cancel₀ Complex.I_ne_zero h
  have hderivg : ∀ ρ ∈ Ioo r 1, ∀ θ : ℝ,
      HasDerivAt (fun θ => g (circleMap 0 ρ θ)) (g (circleMap 0 ρ θ) * (Complex.I * G (circleMap 0 ρ θ))) θ := by
    intro ρ hρ θ
    have hz := hmem ρ hρ θ
    have h1 := ((hd.differentiableAt (hU.mem_nhds hz)).hasDerivAt).comp θ (hasDerivAt_circleMap 0 ρ θ)
    have he : g (circleMap 0 ρ θ) * (Complex.I * G (circleMap 0 ρ θ)) =
        deriv g (circleMap 0 ρ θ) * (circleMap 0 ρ θ * Complex.I) := by
      have := hg0 _ hz
      simp only [hG]
      field_simp
    rw [he]
    exact h1
  have hint : ∀ ρ ∈ Ioo r 1, ∃ k : ℤ, I ρ = 2 * π * k := by
    intro ρ hρ
    set J : ℝ → ℂ := fun θ => ∫ t in (0 : ℝ)..θ, Complex.I * G (circleMap 0 ρ t) with hJ
    have hc : Continuous fun t => Complex.I * G (circleMap 0 ρ t) := continuous_const.mul (hGc ρ hρ)
    have hJd : ∀ θ, HasDerivAt J (Complex.I * G (circleMap 0 ρ θ)) θ := fun θ =>
      (hc.integral_hasStrictDerivAt 0 θ).hasDerivAt
    set P : ℝ → ℂ := fun θ => g (circleMap 0 ρ θ) * Complex.exp (-J θ) with hP
    have hPd : ∀ θ, HasDerivAt P 0 θ := by
      intro θ
      have h := (hderivg ρ hρ θ).mul ((hJd θ).neg.cexp)
      refine h.congr_deriv ?_
      simp only [Pi.neg_apply]
      ring
    have hPc : P (2 * π) = P 0 := is_const_of_deriv_eq_zero (fun θ => (hPd θ).differentiableAt)
      (fun θ => (hPd θ).deriv) _ _
    have hper : circleMap 0 ρ (2 * π) = circleMap 0 ρ 0 := by
      simpa using periodic_circleMap 0 ρ 0
    have hJ0 : J 0 = 0 := by simp [hJ]
    simp only [hP, hper, hJ0, neg_zero, Complex.exp_zero] at hPc
    have he : Complex.exp (-J (2 * π)) = 1 :=
      mul_left_cancel₀ (hg0 _ (hmem ρ hρ 0)) hPc
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 he
    have hJI : J (2 * π) = Complex.I * I ρ := by
      simp only [hJ, hI, intervalIntegral.integral_const_mul]
    refine ⟨-n, mul_left_cancel₀ Complex.I_ne_zero ?_⟩
    rw [← hJI, ← neg_neg (J (2 * π)), hn]
    push_cast
    ring
  obtain ⟨ρ0, hρ0⟩ : ∃ ρ0, ρ0 ∈ Ioo r 1 := ⟨(r + 1) / 2, by constructor <;> linarith⟩
  obtain ⟨k, hk⟩ := hint ρ0 hρ0
  have hIk : ∀ a ∈ Ioo r 1, I a = 2 * π * k := by
    intro a ha
    rcases le_total a ρ0 with h | h
    · rw [← hconst a ha ρ0 hρ0 h, hk]
    · rw [hconst ρ0 hρ0 a ha h, hk]
  set u : ℝ → ℝ → ℝ := fun ρ θ => Real.log ‖g (circleMap 0 ρ θ)‖ with hu
  have huc : ∀ ρ ∈ Ioo r 1, Continuous (u ρ) := fun ρ hρ =>
    (hgc ρ hρ).norm.log fun θ => (norm_pos_iff.2 (hg0 _ (hmem ρ hρ θ))).ne'
  have huρ : ∀ ρ ∈ Ioo r 1, ∀ θ : ℝ, HasDerivAt (fun ρ => u ρ θ) ((G (circleMap 0 ρ θ)).re / ρ) ρ := by
    intro ρ hρ θ
    have hz := hmem ρ hρ θ
    have hρ0' : ρ ≠ 0 := (hr.trans hρ.1).ne'
    set e : ℂ := Complex.exp (θ * Complex.I) with he
    have hcm' : ∀ t : ℝ, circleMap 0 t θ = (t : ℂ) * e := fun t => by simp [circleMap, he]
    have h1 : HasDerivAt (fun t : ℝ => g ((t : ℂ) * e)) (deriv g ((ρ : ℂ) * e) * e) ρ := by
      have h2 : HasDerivAt (fun w : ℂ => g (w * e)) (deriv g ((ρ : ℂ) * e) * e) (ρ : ℂ) := by
        have hdg := (hd.differentiableAt (hU.mem_nhds (hcm' ρ ▸ hz))).hasDerivAt
        exact hdg.comp (ρ : ℂ) (hasDerivAt_mul_const e)
      exact h2.comp_ofReal
    have hne : g ((ρ : ℂ) * e) ≠ 0 := hg0 _ (hcm' ρ ▸ hz)
    have h3 := (h1.norm_sq.log (by positivity)).div_const 2
    have hfun : (fun t => u t θ) = fun t : ℝ => Real.log (‖g ((t : ℂ) * e)‖ ^ 2) / 2 := by
      funext t
      simp only [hu, hcm', Real.log_pow]
      push_cast
      ring
    rw [hfun]
    refine h3.congr_deriv ?_
    rw [Complex.inner, hcm', hG]
    have hsq : ‖g ((ρ : ℂ) * e)‖ ^ 2 = Complex.normSq (g ((ρ : ℂ) * e)) := Complex.sq_norm _
    have hre : ((ρ : ℂ) * e * deriv g ((ρ : ℂ) * e) / g ((ρ : ℂ) * e)).re =
        ρ * ((deriv g ((ρ : ℂ) * e) * e * (starRingEnd ℂ) (g ((ρ : ℂ) * e))).re /
          Complex.normSq (g ((ρ : ℂ) * e))) := by
      have h1 : (ρ : ℂ) * e * deriv g ((ρ : ℂ) * e) * (starRingEnd ℂ) (g ((ρ : ℂ) * e)) =
          (ρ : ℂ) * (deriv g ((ρ : ℂ) * e) * e * (starRingEnd ℂ) (g ((ρ : ℂ) * e))) := by ring
      rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.re_mul_ofReal, h1, Complex.re_ofReal_mul,
        div_eq_mul_inv, mul_assoc]
    simp only [hre, hsq]
    field_simp
  set A : ℝ → ℝ := fun ρ => ∫ θ in (0 : ℝ)..2 * π, u ρ θ with hA
  have hAdiff : ∀ a ∈ Ioo r 1, ∀ b ∈ Ioo r 1, a ≤ b → A b - A a = 2 * π * k * (Real.log b - Real.log a) := by
    intro a ha b hb hab
    have hsub : Icc a b ⊆ Ioo r 1 := fun x hx => ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩
    have hx0 : ∀ x ∈ Icc a b, x ≠ 0 := fun x hx => (hr.trans (hsub hx).1).ne'
    set F : ℝ → ℝ → ℝ := fun ρ θ => (G (circleMap 0 ρ θ)).re / ρ with hF
    have hFc : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc 0 (2 * π)) := by
      have hc2 : Continuous fun p : ℝ × ℝ => circleMap 0 p.1 p.2 := by
        unfold circleMap
        fun_prop
      refine ContinuousOn.div ?_ continuous_fst.continuousOn (fun p hp => hx0 _ hp.1)
      exact Complex.continuous_re.comp_continuousOn
        (hGd.continuousOn.comp hc2.continuousOn fun p hp => hmem _ (hsub hp.1) _)
    have hftc : ∀ θ : ℝ, ∫ ρ in a..b, F ρ θ = u b θ - u a θ := by
      intro θ
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun ρ => u ρ θ) (fun x hx => ?_) ?_
      · rw [uIcc_of_le hab] at hx
        exact huρ x (hsub hx) θ
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hab]
        have hc3 : Continuous fun ρ : ℝ => circleMap 0 ρ θ := by
          unfold circleMap
          fun_prop
        exact ContinuousOn.div (Complex.continuous_re.comp_continuousOn
          (hGd.continuousOn.comp hc3.continuousOn fun x hx => hmem _ (hsub hx) _)) continuousOn_id hx0
    have hswap : (∫ ρ in a..b, ∫ θ in (0 : ℝ)..2 * π, F ρ θ) = ∫ θ in (0 : ℝ)..2 * π, ∫ ρ in a..b, F ρ θ := by
      refine intervalIntegral_intervalIntegral_swap ?_
      rw [uIoc_of_le hab, uIoc_of_le Real.two_pi_pos.le]
      exact (hFc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hinner : ∀ ρ ∈ uIcc a b, (∫ θ in (0 : ℝ)..2 * π, F ρ θ) = 2 * π * k * ρ⁻¹ := by
      intro ρ hρ
      rw [uIcc_of_le hab] at hρ
      have h1 : (∫ θ in (0 : ℝ)..2 * π, (G (circleMap 0 ρ θ)).re) = (I ρ).re :=
        Complex.reCLM.intervalIntegral_comp_comm ((hGc ρ (hsub hρ)).intervalIntegrable _ _)
      simp only [hF, intervalIntegral.integral_div, h1, hIk ρ (hsub hρ)]
      have h2 : ((2 : ℂ) * π * k).re = 2 * π * k := by
        have : (2 : ℂ) * π * k = ((2 * π * k : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re]
      rw [h2, div_eq_mul_inv]
    have h1 : A b - A a = ∫ θ in (0 : ℝ)..2 * π, (u b θ - u a θ) :=
      (intervalIntegral.integral_sub ((huc b hb).intervalIntegrable _ _)
        ((huc a ha).intervalIntegrable _ _)).symm
    rw [h1, ← intervalIntegral.integral_congr (fun θ _ => hftc θ), ← hswap, intervalIntegral.integral_congr hinner,
      intervalIntegral.integral_const_mul, integral_inv_of_pos (hr.trans ha.1) (hr.trans hb.1),
      Real.log_div (hr.trans hb.1).ne' (hr.trans ha.1).ne']
  have huneg : ∀ ρ ∈ Ioo r 1, ∀ θ, u ρ θ < 0 := by
    intro ρ hρ θ
    have h := hmaps (hmem ρ hρ θ)
    exact Real.log_neg (hs.trans h.1) h.2
  have hulow : ∀ ρ ∈ Ioo r 1, ∀ θ, Real.log s ≤ u ρ θ := fun ρ hρ θ =>
    Real.log_le_log hs (hmaps (hmem ρ hρ θ)).1.le
  have hA1 : Tendsto A (𝓝[<] 1) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpi := Real.pi_pos
    set δ := ε / (4 * π) with hδ
    have hδ0 : 0 < δ := by positivity
    have he : 0 < 1 - Real.exp (-δ) := by
      have : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      linarith
    obtain ⟨ρ1, hρ1, h⟩ := hout _ he
    have hm : max ρ1 r < 1 := max_lt hρ1 hr1
    filter_upwards [Ioo_mem_nhdsLT hm] with ρ hρ
    have hρI : ρ ∈ Ioo r 1 := ⟨(le_max_right _ _).trans_lt hρ.1, hρ.2⟩
    have hb : ∀ θ ∈ uIoc (0 : ℝ) (2 * π), ‖u ρ θ‖ ≤ δ := by
      intro θ _
      rw [Real.norm_eq_abs, abs_le]
      refine ⟨?_, (huneg ρ hρI θ).le.trans hδ0.le⟩
      have h1 := h _ (hmem ρ hρI θ) (by
        rw [norm_circleMap_zero' (hr.le.trans hρI.1.le)]
        exact (le_max_left _ _).trans_lt hρ.1)
      rw [sub_sub_cancel] at h1
      have h2 := Real.log_le_log (Real.exp_pos _) h1.le
      rwa [Real.log_exp] at h2
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [dist_zero_right]
    refine lt_of_le_of_lt h3 ?_
    rw [sub_zero, abs_of_pos Real.two_pi_pos, hδ]
    have : ε / (4 * π) * (2 * π) = ε / 2 := by field_simp; ring
    rw [this]
    linarith
  have hAlog : ∀ a ∈ Ioo r 1, A a = 2 * π * k * Real.log a := by
    intro a ha
    have h1 : Tendsto (fun b => A a + 2 * π * k * (Real.log b - Real.log a)) (𝓝[<] 1)
        (𝓝 (A a + 2 * π * k * (Real.log 1 - Real.log a))) := by
      refine tendsto_const_nhds.add (tendsto_const_nhds.mul (Tendsto.sub_const ?_ _))
      exact (Real.continuousAt_log one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto A (𝓝[<] 1) (𝓝 (A a + 2 * π * k * (Real.log 1 - Real.log a))) := by
      refine h1.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT ha.2] with b hb
      have := hAdiff a ha b ⟨ha.1.trans hb.1, hb.2⟩ hb.1.le
      linarith
    have h3 := tendsto_nhds_unique h2 hA1
    rw [Real.log_one] at h3
    linarith
  have hlogr : Real.log r < 0 := Real.log_neg hr hr1
  have hk1 : 0 < k := by
    have h1 : A ρ0 < 0 := by
      have h2 : 0 < ∫ θ in (0 : ℝ)..2 * π, -u ρ0 θ :=
        intervalIntegral.intervalIntegral_pos_of_pos ((huc ρ0 hρ0).neg.intervalIntegrable _ _)
          (fun θ => neg_pos.2 (huneg ρ0 hρ0 θ)) Real.two_pi_pos
      rw [intervalIntegral.integral_neg] at h2
      exact neg_pos.1 h2
    rw [hAlog ρ0 hρ0] at h1
    have h3 : Real.log ρ0 < 0 := Real.log_neg (hr.trans hρ0.1) hρ0.2
    have h4 : (0 : ℝ) < k := by
      by_contra h
      have : 0 ≤ 2 * π * (k : ℝ) * Real.log ρ0 :=
        mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos Real.two_pi_pos.le (not_lt.1 h)) h3.le
      linarith
    exact_mod_cast h4
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hks : Real.log s ≤ k * Real.log r := by
    have h1 : ∀ a ∈ Ioo r 1, Real.log s ≤ k * Real.log a := by
      intro a ha
      have h2 : (∫ _ in (0 : ℝ)..2 * π, Real.log s) ≤ A a :=
        intervalIntegral.integral_mono_on Real.two_pi_pos.le intervalIntegrable_const
          ((huc a ha).intervalIntegrable _ _) (fun θ _ => hulow a ha θ)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, hAlog a ha, mul_assoc (2 * π)] at h2
      exact le_of_mul_le_mul_left h2 Real.two_pi_pos
    have h3 : Tendsto (fun a => (k : ℝ) * Real.log a) (𝓝[>] r) (𝓝 (k * Real.log r)) :=
      tendsto_const_nhds.mul ((Real.continuousAt_log hr.ne').tendsto.mono_left nhdsWithin_le_nhds)
    refine ge_of_tendsto h3 ?_
    filter_upwards [Ioo_mem_nhdsGT hr1] with a ha using h1 a ha
  have hsr : s ≤ r := by
    have h1 : Real.log s ≤ Real.log r := hks.trans (by
      have := mul_le_mul_of_nonpos_right hk1' hlogr.le
      linarith)
    exact (Real.log_le_log_iff hs hr).1 h1
  refine ⟨hsr, fun hsreq => ?_⟩
  have hkone : (k : ℝ) = 1 := by
    rw [hsreq] at hks
    refine le_antisymm ?_ hk1'
    by_contra h
    have := mul_lt_mul_of_neg_right (not_le.1 h) hlogr
    linarith
  have hge : ∀ z ∈ Ann r 1, ‖z‖ ≤ ‖g z‖ := by
    intro z hz
    have hF : ∀ δ > 0, ‖z / g z‖ ≤ 1 + δ := by
      intro δ hδ
      set ε := δ / (1 + δ) with hε
      have hε0 : 0 < ε := by positivity
      have hε1 : ε < 1 := by
        rw [hε, div_lt_one (by linarith)]
        linarith
      have h1ε : 1 / (1 - ε) = 1 + δ := by
        have : 1 - ε = (1 + δ)⁻¹ := by
          rw [hε]
          field_simp
          ring
        rw [this, one_div, inv_inv]
      have hεδ : ε ≤ δ := by
        rw [hε, div_le_iff₀ (by linarith)]
        nlinarith
      obtain ⟨ρ1, hρ1, h⟩ := hout ε hε0
      obtain ⟨a, ha1, ha2⟩ : ∃ a, r < a ∧ a < min ‖z‖ (r * (1 + ε)) :=
        exists_between (lt_min hz.1 (by nlinarith))
      obtain ⟨b, hb1, hb2⟩ : ∃ b, max ‖z‖ ρ1 < b ∧ b < 1 := exists_between (max_lt hz.2 hρ1)
      have haz : a < ‖z‖ := ha2.trans_le (min_le_left _ _)
      have hzb : ‖z‖ < b := (le_max_left _ _).trans_lt hb1
      set W : Set ℂ := ball 0 b \ closedBall 0 a with hW
      have hWcl : closure W ⊆ closedBall 0 b \ ball 0 a := by
        refine closure_minimal (fun w hw => ⟨ball_subset_closedBall hw.1,
          fun h => hw.2 (ball_subset_closedBall h)⟩) (isClosed_closedBall.sdiff isOpen_ball)
      have hsub : closedBall (0 : ℂ) b \ ball 0 a ⊆ Ann r 1 := fun w hw =>
        ⟨ha1.trans_le (not_lt.1 fun h => hw.2 (mem_ball_zero_iff.2 h)), (mem_closedBall_zero_iff.1 hw.1).trans_lt hb2⟩
      have hFd : DiffContOnCl ℂ (fun w => w / g w) W :=
        DifferentiableOn.diffContOnCl ((differentiableOn_id.div hd hg0).mono (hWcl.trans hsub))
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball.subset sdiff_subset) hFd ?_
        (subset_closure (show z ∈ W from ⟨mem_ball_zero_iff.2 hzb,
          fun h => absurd (mem_closedBall_zero_iff.1 h) (not_le.2 haz)⟩))
      intro w hw
      have hWo : IsOpen W := isOpen_ball.sdiff isClosed_closedBall
      rw [hWo.frontier_eq] at hw
      have hwc := hWcl hw.1
      have hwU := hsub hwc
      have hwb : ‖w‖ ≤ b := mem_closedBall_zero_iff.1 hwc.1
      have hwa : a ≤ ‖w‖ := not_lt.1 fun h => hwc.2 (mem_ball_zero_iff.2 h)
      have hgw : 0 < ‖g w‖ := norm_pos_iff.2 (hg0 w hwU)
      rw [norm_div, div_le_iff₀ hgw]
      rcases hwb.lt_or_eq with hlt | heq
      · have hwa' : ‖w‖ = a := by
          refine le_antisymm (not_lt.1 fun h => hw.2 ⟨mem_ball_zero_iff.2 hlt, fun h' => ?_⟩) hwa
          exact absurd (mem_closedBall_zero_iff.1 h') (not_le.2 h)
        have hsg : r < ‖g w‖ := hsreq ▸ (hmaps hwU).1
        have h2 : a ≤ r * (1 + ε) := (ha2.trans_le (min_le_right _ _)).le
        rw [hwa']
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add_right hεδ 1) hr.le,
          mul_le_mul_of_nonneg_left hsg.le (by linarith : (0 : ℝ) ≤ 1 + δ)]
      · have h2 := h w hwU (heq ▸ (le_max_right _ _).trans_lt hb1)
        have h3 : (1 + δ) * (1 - ε) = 1 := by
          rw [← h1ε]
          exact div_mul_cancel₀ 1 (by linarith : (1 : ℝ) - ε ≠ 0)
        nlinarith [mul_le_mul_of_nonneg_left h2.le (by linarith : (0 : ℝ) ≤ 1 + δ), hwU.2]
    have h1 : ‖z / g z‖ ≤ 1 := le_of_forall_pos_le_add hF
    rwa [norm_div, div_le_one (norm_pos_iff.2 (hg0 z hz))] at h1
  have heq : ∀ z ∈ Ann r 1, ‖g z‖ = ‖z‖ := by
    intro z hz
    have hρ : ‖z‖ ∈ Ioo r 1 := hz
    obtain ⟨θ, hθ, hθz⟩ : ∃ θ ∈ Icc (0 : ℝ) (2 * π), circleMap 0 ‖z‖ θ = z := by
      have h1 : z = circleMap 0 ‖z‖ (Complex.arg z) := by simp [circleMap, Complex.norm_mul_exp_arg_mul_I]
      obtain ⟨y, hy, he⟩ := (periodic_circleMap 0 ‖z‖).exists_mem_Ico₀ Real.two_pi_pos (Complex.arg z)
      exact ⟨y, Ico_subset_Icc_self hy, he.symm.trans h1.symm⟩
    have h0 : ∫ t in (0 : ℝ)..2 * π, (u ‖z‖ t - Real.log ‖z‖) = 0 := by
      rw [intervalIntegral.integral_sub ((huc _ hρ).intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      change A ‖z‖ - _ = 0
      rw [hAlog _ hρ, hkone]
      ring
    have hnn : ∀ t, 0 ≤ u ‖z‖ t - Real.log ‖z‖ := by
      intro t
      have h1 := hge _ (hmem _ hρ t)
      rw [norm_circleMap_zero' (norm_nonneg z)] at h1
      exact sub_nonneg.2 (Real.log_le_log (hr.trans hρ.1) h1)
    have hzero : u ‖z‖ θ - Real.log ‖z‖ = 0 := by
      by_contra h
      have hpos : 0 < u ‖z‖ θ - Real.log ‖z‖ := lt_of_le_of_ne (hnn θ) (Ne.symm h)
      have := intervalIntegral.integral_pos Real.two_pi_pos
        ((huc _ hρ).sub continuous_const).continuousOn (fun t _ => hnn t) ⟨θ, hθ, hpos⟩
      exact this.ne' h0
    have h1 : Real.log ‖g z‖ = Real.log ‖z‖ := by
      have := sub_eq_zero.1 hzero
      simpa only [hu, hθz] using this
    exact Real.log_injOn_pos (norm_pos_iff.2 (hg0 z hz)) (hr.trans hρ.1) h1
  obtain ⟨w0, hw0⟩ : ∃ w0 : ℂ, w0 ∈ Ann r 1 := ⟨circleMap 0 ρ0 0, hmem ρ0 hρ0 0⟩
  have hFn : ∀ z ∈ Ann r 1, ‖g z / z‖ = 1 := fun z hz => by
    rw [norm_div, heq z hz, div_self (norm_ne_zero_iff.2 (hz0 z hz))]
  have hmax : IsMaxOn (norm ∘ fun z => g z / z) (Ann r 1) w0 := fun z hz => by
    show ‖g z / z‖ ≤ ‖g w0 / w0‖
    rw [hFn z hz, hFn w0 hw0]
  have hc := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (isPreconnected_ann hr.le) hU
    (hd.div differentiableOn_id hz0) hw0 hmax
  refine ⟨g w0 / w0, hFn w0 hw0, fun z hz => ?_⟩
  have h1 : g z / z = g w0 / w0 := hc hz
  show g z = g w0 / w0 * z
  rw [← h1, div_mul_cancel₀ _ (hz0 z hz)]

end IGBlueprint.Lib.RingGrowth
