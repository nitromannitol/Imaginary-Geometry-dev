import IGBlueprint.Lib.N27_1_NormalizedCarry
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N25_6
namespace Items

variable {U : Window} {b : PlaneRay} {T q : ℝ}

open N4_2

/-- IG 27.1 piece 7.16: the secant angle between two boundary points of the past. -/
theorem landCarry {ψ : ℂ → ℂ} {A : ℂ × ℂ → ℝ} {u v : ℂ} {t t' : ℝ}
    (h : ExitReg U b T) (hq : q ≤ T) (hl : LogExterior b q ψ)
    (ha : NormPairs ψ (alpha b q) A) (hu : u.re = 0) (hv : v.re = 0)
    (hn : diskLogPt b q u ≠ 0) (hn' : diskLogPt b q v ≠ 0)
    (he : EdgeLift ψ A u) (he' : Tendsto (fun z => A (u,z)) (𝓝[rightHP] v) (𝓝 (A (u,v))))
    (ht : t < t') (ht' : t' ≤ q) (hp : ψ u = b.tipLog t) (hp' : ψ v = b.tipLog t') :
    logSecants (Iic T) b.tipLog t t' = (v-u).arg + A (u,v) := by
  have htc : ContinuousOn b.tipLog (Iic T) := h.2.2.2.1
  have hti : InjOn b.tipLog (Iic T) := h.2.2.2.2.1
  have hlo : Tendsto (Complex.re ∘ b.tipLog) atBot atBot := h.2.2.2.2.2.2.1
  have hls : liftedSecants (Iic T) b.tipLog (logSecants (Iic T) b.tipLog) :=
    h.2.2.2.2.2.2.2.1
  have hinit : ∀ s ≤ T, ∀ᶠ r in atBot,
      logSecants (Iic T) b.tipLog r s = (b.tipLog s - b.tipLog r).arg := h.2.2.2.2.2.2.2.2.1
  have ht'T : t' ≤ T := ht'.trans hq
  have htT : t ≤ T := ht.le.trans ht'T
  set L := logSecants (Iic T) b.tipLog with hL
  have hne : ∀ r ≤ t, b.tipLog t' - b.tipLog r ≠ 0 := by
    intro r hr h0
    have := hti (show t' ∈ Iic T from ht'T) (show r ∈ Iic T from hr.trans htT)
      (sub_eq_zero.1 h0)
    linarith
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ r ≤ t, m ≤ ‖b.tipLog t' - b.tipLog r‖ := by
    obtain ⟨c0, hc0⟩ := eventually_atBot.1
      (hlo.eventually (eventually_le_atBot ((b.tipLog t').re - 1)))
    have h1 : ContinuousOn (fun r => ‖b.tipLog t' - b.tipLog r‖) (Icc (min c0 t) t) :=
      (continuousOn_const.sub (htc.mono fun r hr => hr.2.trans htT)).norm
    obtain ⟨x, hx, hxm⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.2 (min_le_right c0 t)) h1
    refine ⟨min 1 ‖b.tipLog t' - b.tipLog x‖,
      lt_min one_pos (norm_pos_iff.2 (hne x hx.2)), fun r hr => ?_⟩
    rcases le_or_gt r (min c0 t) with h2 | h2
    · have h3 : (b.tipLog r).re ≤ (b.tipLog t').re - 1 := hc0 r (h2.trans (min_le_left _ _))
      have h4 := Complex.re_le_norm (b.tipLog t' - b.tipLog r)
      rw [sub_re] at h4
      exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (hxm ⟨h2.le, hr⟩)
  have hψv : Tendsto ψ (𝓝[rightHP] v) (𝓝 (b.tipLog t')) := by
    have h1 := (hl.2.2.2.2.1 v hn' hv).1.mono (subset_insert _ _)
    rw [← hp']
    exact h1
  set ρ : ℂ → ℝ → ℂ := fun w r => (ψ w - b.tipLog r) / (b.tipLog t' - b.tipLog r) with hρ
  have hρ1 : ∀ w, ∀ r ≤ t, ρ w r - 1 = (ψ w - b.tipLog t') / (b.tipLog t' - b.tipLog r) := by
    intro w r hr
    rw [hρ]
    simp only
    rw [div_sub_one (hne r hr)]
    ring_nf
  have hnear : ∀ᶠ w in 𝓝[rightHP] v, ∀ r ≤ t, 0 < (ρ w r).re := by
    have h1 := Metric.tendsto_nhds.1 hψv (m/2) (half_pos hm0)
    filter_upwards [h1] with w hw r hr
    have h2 : ‖ρ w r - 1‖ < 1 := by
      rw [hρ1 w r hr, norm_div, div_lt_one (norm_pos_iff.2 (hne r hr))]
      rw [dist_eq_norm] at hw
      linarith [hm r hr]
    have h3 := (Complex.abs_re_le_norm (ρ w r - 1)).trans_lt h2
    rw [sub_re, one_re, abs_lt] at h3
    linarith
  have hcarry : ∀ᶠ w in 𝓝[rightHP] v, L t t' + (ρ w t).arg = (w-u).arg + A (u,w) := by
    filter_upwards [hnear, self_mem_nhdsWithin] with w hw hwR
    set a : ℝ → ℝ := fun r => L r t' + (ρ w r).arg with haa
    have hsl : ∀ r ≤ t, ρ w r ∈ slitPlane := fun r hr => Or.inl (hw r hr)
    have hρ0 : ∀ r ≤ t, ρ w r ≠ 0 := by
      intro r hr h0
      have := hw r hr
      rw [h0] at this
      simp at this
    have hmem : ∀ r ≤ t, (r, t') ∈ secantDomain (Iic T) := fun r hr =>
      ⟨hr.trans htT, ht'T, hr.trans_lt ht⟩
    have hca : ContinuousOn a (Iic t) := by
      have h1 : ContinuousOn (fun r => L r t') (Iic t) :=
        hls.1.comp (continuousOn_id.prodMk continuousOn_const) fun r hr => hmem r hr
      refine h1.add fun r hr => ?_
      have h2 : ContinuousWithinAt (fun r => ρ w r) (Iic t) r := by
        have h3 : ContinuousWithinAt b.tipLog (Iic t) r :=
          (htc r (le_trans hr htT)).mono (Iic_subset_Iic.2 htT)
        exact (continuousWithinAt_const.sub h3).div (continuousWithinAt_const.sub h3) (hne r hr)
      exact (Complex.continuousAt_arg (hsl r hr)).comp_continuousWithinAt h2
    have hprod : ∀ r ≤ t, ψ w - b.tipLog r = (b.tipLog t' - b.tipLog r) * ρ w r := by
      intro r hr
      rw [hρ]
      simp only
      rw [mul_div_cancel₀ _ (hne r hr)]
    have hra : ∀ r ≤ t, ArgOf (a r) (ψ w - b.tipLog r) := by
      intro r hr
      have h1 := hls.2 (r, t') (hmem r hr)
      refine ⟨by rw [hprod r hr]; exact mul_ne_zero (hne r hr) (hρ0 r hr), ?_⟩
      have h2 := Complex.norm_mul_exp_arg_mul_I (ρ w r)
      have h3 : b.tipLog t' - b.tipLog r =
          (‖b.tipLog t' - b.tipLog r‖ : ℂ) * Complex.exp ((L r t' : ℂ) * I) := h1.2
      rw [hprod r hr, norm_mul, Complex.ofReal_mul]
      show _ = _ * Complex.exp (((L r t' + (ρ w r).arg : ℝ) : ℂ) * I)
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, mul_mul_mul_comm, ← h3, h2]
    have hna : ∀ᶠ r in atBot, a r = (ψ w - b.tipLog r).arg := by
      have h1 : ∀ᶠ r in atBot, (b.tipLog r).re < min (ψ w).re (b.tipLog t').re := by
        have := hlo.eventually (eventually_le_atBot (min (ψ w).re (b.tipLog t').re - 1))
        filter_upwards [this] with r hr
        exact lt_of_le_of_lt hr (by linarith)
      filter_upwards [hinit t' ht'T, h1, eventually_le_atBot t] with r hr1 hr2 hr3
      have hx : 0 < (b.tipLog t' - b.tipLog r).re := by
        rw [sub_re]
        linarith [min_le_right (ψ w).re (b.tipLog t').re]
      have h2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hx))
      have h3 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hw r hr3)))
      rw [haa]
      simp only
      rw [hr1, hprod r hr3, Complex.arg_mul (hne r hr3) (hρ0 r hr3)]
      exact ⟨by linarith [h2.1, h3.1], by linarith [h2.2, h3.2]⟩
    exact normalizedCarry h hq hl ha hu (ht.le.trans ht') hp hn he hwR hca hra hna
  have hnb : (𝓝[rightHP] v).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.1
    rw [show rightHP = {z : ℂ | 0 < z.re} from rfl, Complex.closure_setOf_lt_re]
    exact hv.ge
  have hlim1 : Tendsto (fun w => L t t' + (ρ w t).arg) (𝓝[rightHP] v) (𝓝 (L t t')) := by
    have h1 : Tendsto (fun w => ρ w t) (𝓝[rightHP] v) (𝓝 1) := by
      have h2 := (hψv.sub_const (b.tipLog t)).div_const (b.tipLog t' - b.tipLog t)
      rwa [div_self (hne t le_rfl)] at h2
    have h3 := (Complex.continuousAt_arg (show (1:ℂ) ∈ slitPlane from
      Or.inl (by simp))).tendsto.comp h1
    rw [Complex.arg_one] at h3
    have h4 := h3.const_add (L t t')
    rwa [add_zero] at h4
  have hvu : v - u ∈ slitPlane := by
    refine Or.inr ?_
    intro h0
    have h1 : v = u := by
      apply Complex.ext
      · rw [hu, hv]
      · rw [sub_im, sub_eq_zero] at h0
        exact h0
    rw [h1, hp] at hp'
    exact ht.ne (hti htT ht'T hp')
  have hlim2 : Tendsto (fun w => (w-u).arg + A (u,w)) (𝓝[rightHP] v)
      (𝓝 ((v-u).arg + A (u,v))) := by
    have h1 : Tendsto (fun w : ℂ => w - u) (𝓝[rightHP] v) (𝓝 (v - u)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.sub_const u)
    exact ((Complex.continuousAt_arg hvu).tendsto.comp h1).add he'
  exact tendsto_nhds_unique (hlim1.congr' hcarry) hlim2

end Items
end IGBlueprint.Lib.N27_1.Q025
