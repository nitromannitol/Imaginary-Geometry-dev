import IGBlueprint.Lib.PrintedP8dArcZero

/-!
The mean of the whole ray in an arbitrary chart along one side of a simple arc of it, at a time
after all the boundary times of the chart: its boundary value is that of the mean of the canonical
ray of the arc, plus the multiple of the period found for the arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real Classical

namespace IGBlueprint.PrintedIV.P8d
open IGBlueprint IGBlueprint.Lib N27_1 N27_1.Q025 N27_1.Q025.Items N21_3 N29_1 N25_6 N27_5
  N29_7 IGBlueprint.PrintedP5

theorem StepBdry.subConst {h : ℂ → ℝ} (a : StepBdry h) (c : ℝ) :
    StepBdry (fun w => h w - c) where
  harm := by
    intro w hw
    exact (a.harm w hw).sub (InnerProductSpace.harmonicAt_const c)
  bdd x hx := by
    obtain ⟨M, m⟩ := a.bdd x hx
    refine ⟨M + |c|, ?_⟩
    filter_upwards [m] with w u
    exact (abs_sub _ _).trans (add_le_add u le_rfl)
  step x0 hx0 := by
    obtain ⟨ρ, hρ, L, R, l, q⟩ := a.step x0 hx0
    exact ⟨ρ, hρ, L - c, R - c, fun y hy => (l y hy).sub_const c,
      fun y hy => (q y hy).sub_const c⟩

/-- Around a real point, a small half disk stays in a given neighbourhood. -/
theorem exists_small_chart {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) {Q : ℂ → Prop}
    (hQ : ∀ᶠ w in 𝓝[halfDisk 1] (x : ℂ), Q w) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 - |x| ∧
      ∀ w ∈ halfDisk 1, (x : ℂ) + (ρ : ℂ) * w ∈ halfDisk 1 ∧ Q ((x : ℂ) + (ρ : ℂ) * w) := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hQ)
  have hx1 : |x| < 1 := abs_lt.2 ⟨hx.1, hx.2⟩
  set ρ : ℝ := min (ε / 2) (1 - |x|) with hρ
  have hρ0 : 0 < ρ := lt_min (by linarith) (by linarith)
  refine ⟨ρ, hρ0, min_le_right _ _, fun w hw => ?_⟩
  have hw1 : ‖w‖ < 1 := by simpa using hw.2
  have hn : ‖(ρ : ℂ) * w‖ < ρ := by
    rw [norm_mul, Complex.norm_of_nonneg hρ0.le]
    exact mul_lt_of_lt_one_right hρ0 hw1
  have him : 0 < ((x : ℂ) + (ρ : ℂ) * w).im := by
    have h1 : 0 < w.im := hw.1
    simpa using mul_pos hρ0 h1
  have hmem : (x : ℂ) + (ρ : ℂ) * w ∈ halfDisk 1 := by
    refine ⟨him, ?_⟩
    rw [mem_ball_zero_iff]
    refine (norm_add_le _ _).trans_lt ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [min_le_right (ε / 2) (1 - |x|)]
  refine ⟨hmem, h ?_ hmem⟩
  rw [dist_eq_norm, add_sub_cancel_left]
  linarith [min_le_left (ε / 2) (1 - |x|)]

/-- Persistence of the mean at one boundary point of a chart, between two times after the time of
the point, in either order. -/
theorem point_persist {p : Seed} (hp : p.good) {e : PlaneRay} (h : N27_5.GoodRay e)
    (hcan : e.canonical) {F : ℂ → ℂ} (hFd : DifferentiableOn ℂ F (halfDisk 1)) {τ : ℝ → ℝ}
    (hτ : ContinuousOn τ (Ioo (-1) 1))
    (hlim : ∀ x ∈ Ioo (-1 : ℝ) 1, Tendsto F (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (e.η (τ x))))
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) {a b r : ℝ} (hab : a < b) (hτa : τ x < a)
    (hbr : b ≤ r) (hsingle : Single e r (τ x))
    (hfa : e.inv a (cpt (-(e.V a))) ≠ pt (e.η (τ x)))
    (hfb : e.inv b (cpt (-(e.V b))) ≠ pt (e.η (τ x)))
    (hext : ∀ᶠ w in 𝓝[halfDisk 1] (x : ℂ), F w ∈ e.exterior b)
    (hτnear : ∀ᶠ y in 𝓝 x, τ y ≤ a) :
    Tendsto (fun w => e.mean p b (F w) - e.mean p a (F w)) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 0) := by
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 hτnear
  have hsmall : ∀ᶠ w in 𝓝[halfDisk 1] (x : ℂ), F w ∈ e.exterior b ∧ dist w (x : ℂ) < ε / 2 :=
    hext.and (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by linarith)))
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_small_chart hx hsmall
  set A : ℂ → ℂ := fun w => (x : ℂ) + (ρ : ℂ) * w with hA
  have hAc : Continuous A := continuous_const.add (continuous_const.mul continuous_id)
  have hmaps : MapsTo A (halfDisk 1) (halfDisk 1) := fun w hw => (hρ w hw).1
  have hρsmall : ρ < ε := by
    have hI : (⟨0, 1 / 2⟩ : ℂ) ∈ halfDisk 1 := by
      refine ⟨by show (0:ℝ) < 1 / 2; norm_num, ?_⟩
      rw [mem_ball_zero_iff]
      have : (⟨0, 1 / 2⟩ : ℂ) = ((1 / 2 : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp
      rw [this, norm_mul, Complex.norm_real, Complex.norm_I]; norm_num
    have h1 := (hρ _ hI).2.2
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hρ0.le] at h1
    have h2 : (1 / 2 : ℝ) ≤ ‖(⟨0, 1 / 2⟩ : ℂ)‖ := by
      have := Complex.abs_im_le_norm (⟨0, 1 / 2⟩ : ℂ)
      simpa using this
    nlinarith [mul_le_mul_of_nonneg_left h2 hρ0.le]
  have hreal : ∀ y ∈ Ioo (-(1 : ℝ)) 1, x + ρ * y ∈ Ioo (-1 : ℝ) 1 ∧ dist (x + ρ * y) x < ε := by
    intro y hy
    have hy1 : |y| < 1 := abs_lt.2 hy
    have h1 : |ρ * y| < ρ := by
      rw [abs_mul, abs_of_pos hρ0]; exact mul_lt_of_lt_one_right hρ0 hy1
    have h2 := abs_lt.1 h1
    have h3 := le_abs_self x
    have h4 := neg_abs_le x
    refine ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, ?_⟩
    rw [Real.dist_eq, add_sub_cancel_left]; exact h1.trans hρsmall
  have hAt : ∀ y : ℝ, A (y : ℂ) = ((x + ρ * y : ℝ) : ℂ) := by
    intro y; simp only [hA]; push_cast; ring
  have hAw : ∀ y : ℝ, Tendsto A (𝓝[halfDisk 1] (y : ℂ)) (𝓝[halfDisk 1] ((x + ρ * y : ℝ) : ℂ)) := by
    intro y
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← hAt y]; exact hAc.continuousAt.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun w hw => hmaps hw
  have h0 : (0:ℝ) ∈ Ioo (-(1 : ℝ)) 1 := ⟨by norm_num, by norm_num⟩
  have hx' : x + ρ * 0 = x := by ring
  have key := mean_persist (p := p) hp h.generated (s := a) (t := b) hab (hcan.2 b).2.1
    (f := F ∘ A) (z0 := 0)
    (hFd.comp (by intro w _; exact ((differentiableAt_id.const_mul _).const_add _).differentiableWithinAt) hmaps)
    (fun w hw => by rw [sub_zero]; exact (hρ w hw).2.1)
    (x0 := 0) (δ := 1) one_pos
    (fun w hw => ⟨hw.2, by simpa using hw.1⟩)
    (fun y hy => by simpa using hy) (τ := fun y => τ (x + ρ * y))
    (fun y hy => by
      have hy' : y ∈ Ioo (-(1 : ℝ)) 1 := by simpa using hy
      exact hε' (hreal y hy').2)
    (fun y hy => by
      have hy' : y ∈ Ioo (-(1 : ℝ)) 1 := by simpa using hy
      simp only [sub_zero]
      exact (hlim _ (hreal y hy').1).comp (hAw y))
    (fun u hu hc => by
      simp only [mul_zero, add_zero] at hc
      have h1 := hsingle u (hu.2.trans hbr) hc.symm
      linarith [hu.1])
    (by simpa only [mul_zero, add_zero] using hfa)
    (by simpa only [mul_zero, add_zero] using hfb)
  simp only [sub_zero, Function.comp_apply, Complex.ofReal_zero] at key
  have hB : Tendsto (fun w : ℂ => (w - x) / ρ) (𝓝[halfDisk 1] (x : ℂ))
      (𝓝[halfDisk 1] (0 : ℂ)) := by
    have hBc : Continuous (fun w : ℂ => (w - x) / ρ) :=
      (continuous_id.sub continuous_const).div_const _
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 := (hBc.tendsto (x : ℂ)).mono_left (nhdsWithin_le_nhds (s := halfDisk 1))
      simpa using h1
    · have hev : ∀ᶠ w in 𝓝[halfDisk 1] (x : ℂ), dist w (x : ℂ) < ρ :=
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hρ0)
      filter_upwards [hev, self_mem_nhdsWithin] with w hw hwH
      refine ⟨?_, ?_⟩
      · show 0 < ((w - x) / ρ).im
        rw [Complex.div_ofReal_im]
        have h1 : 0 < w.im := hwH.1
        simp only [sub_im, ofReal_im, sub_zero]
        exact div_pos h1 hρ0
      · rw [mem_ball_zero_iff, norm_div, Complex.norm_of_nonneg hρ0.le, div_lt_one hρ0,
          ← dist_eq_norm]
        exact hw
  refine (key.comp hB).congr fun w => ?_
  have h1 : A ((w - x) / ρ) = w := by
    have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
    simp only [hA]; field_simp; ring
  simp only [Function.comp_apply, h1]

/-- **The mean of the ray in a chart along the arc, after the boundary times of the chart.** -/
theorem chart_zero (hS : CommonArc) {p : Seed} (hp : p.good) (hk4 : p.q < 4) {e : PlaneRay}
    (h : N27_5.GoodRay e) (hcan : e.canonical) {s r : ℝ} {E : PlaneRay} {T : ℝ}
    (hE : ArcCopy e s r E T) :
    ∃ n : ℤ, ∀ (F G : ℂ → ℂ) (τ : ℝ → ℝ) (dir : Bool), SideChart e s r F G τ dir →
      ∀ b0 : ℝ, b0 ∈ range ((↑) : ℚ → ℝ) → (∀ x ∈ Ioo (-1 : ℝ) 1, τ x < b0) →
      b0 < r →
      (∀ w ∈ halfDisk 1, F w ∈ e.exterior b0) →
      StepBdry (fun w => e.mean p b0 (F w) - (E.mean (Seed.flow p.q 0 0) T (F w - e.η s)
          + p.A * (G w).im + p.b * (G w).re + n * period p.q)) ∧
        ∀ x ∈ Ioo (-1 : ℝ) 1,
          Tendsto (fun w => e.mean p b0 (F w) - (E.mean (Seed.flow p.q 0 0) T (F w - e.η s)
            + p.A * (G w).im + p.b * (G w).re + n * period p.q))
            (𝓝[halfDisk 1] (x : ℂ)) (𝓝 0) := by
  have hk : 0 < p.q := hp.1
  obtain ⟨n, hn⟩ := arc_integer hS hk hk4 h hcan hE
  refine ⟨n, fun F G τ dir hF b0 hb0q hτb hb0r hext => ?_⟩
  set q : Seed := Seed.flow p.q 0 0 with hqdef
  have hqgood : q.good := flow_good hk hk4
  have hqA : q.A = 0 := flow_A hk
  have hqb : q.b = 0 := rfl
  have hqq : q.q = p.q := rfl
  have hqσ : q.σ = p.σ := rfl
  obtain ⟨s0, s1, hs0, hs01, hs1, hτmaps⟩ := hF.inner
  have hsr : s < r := hE.lt
  have hderiv : DifferentiableOn ℂ (deriv F) (halfDisk 1) := hF.diff.deriv isOpen_halfDisk_one
  obtain ⟨Φ, hΦd, hΦ⟩ := exists_holo_log hderiv (deriv_ne_of_injOn hF.diff hF.inj)
  have hFη : ∀ w ∈ halfDisk 1, F w - e.η s ≠ 0 := by
    intro w hw h0
    exact hF.off hw ⟨s, ⟨le_rfl, hsr.le⟩, (sub_eq_zero.1 h0).symm⟩
  obtain ⟨G', hG'd, hG'⟩ := exists_holo_log (hF.diff.sub_const (e.η s)) hFη
  have htrE := hE.trace_exterior h
  have huE : reciprocalDisk (E.trace T) T (E.inv T) := ((hE.can.1.2.2.2 T le_rfl).2.1).1
  have hrec : ∀ u, reciprocalDisk (e.trace u) u (e.inv u) := fun u =>
    (((hcan.2 u).1.2.2.2 u le_rfl).2.1).1
  have S1 : StepBdry (chartRest e p b0 F G Φ 0) := by
    refine stepBdry_mean p hp.1 (hrec b0) hF.diff hF.inj
      (fun w hw => by rw [sub_zero]; exact hext w hw) (fun x hx => ?_) hF.logd
      (fun w hw => by rw [sub_zero]; exact hF.log w hw) hΦd hΦ
    refine ⟨e.η (τ x), mem_insert_of_mem _ ⟨τ x, (hτb x hx).le, rfl⟩, ?_⟩
    simpa only [sub_zero] using hF.lim x hx
  have S2 : StepBdry (chartRest E q T F G' Φ (e.η s)) := by
    refine stepBdry_mean q hqgood.1 huE hF.diff hF.inj (fun w hw => htrE.2 _ ?_)
      (fun x hx => ?_) hG'd hG' hΦd hΦ
    · rw [sub_add_cancel]; exact hF.off hw
    · have hxI := hτmaps hx
      refine ⟨e.η (τ x) - e.η s, (htrE.1 _).2 ?_, (hF.lim x hx).sub_const _⟩
      rw [sub_add_cancel]
      exact ⟨τ x, ⟨(hs0.trans hxI.1).le, (hxI.2.trans hs1).le⟩, rfl⟩
  have hgeq : (fun w => e.mean p b0 (F w) - (E.mean q T (F w - e.η s)
      + p.A * (G w).im + p.b * (G w).re + n * period p.q))
      = fun w => (chartRest e p b0 F G Φ 0 w - chartRest E q T F G' Φ (e.η s) w)
          - n * period p.q := by
    funext w
    simp only [chartRest, sub_zero, hqA, hqb, hqσ]; ring
  have S : StepBdry (fun w => e.mean p b0 (F w) - (E.mean q T (F w - e.η s)
      + p.A * (G w).im + p.b * (G w).re + n * period p.q)) := by
    rw [hgeq]; exact (S1.sub S2).subConst _
  refine ⟨S, ?_⟩
  obtain ⟨c0, hc0⟩ := old_value h hsr hE.inj hF.diff hF.inj hF.off hF.cont hF.mono hs0 hs01 hs1
    hτmaps hF.lim hF.logd hF.log hF.loglim hΦd hΦ
  refine S.zero (D := {x | GoodTime e r (τ x)}) (fun α β hα hαβ hβ =>
    exists_good_point h hE.inj hF hα hαβ hβ) fun x hgood hx => ?_
  set t : ℝ := τ x with ht
  have htsr : t ∈ Ioo s r :=
    ⟨hs0.trans (hτmaps hx).1, (hτmaps hx).2.trans hs1⟩
  obtain ⟨a, b, hsa, hat, htb, hbr, hbq, hsing, δ, hδ, htrace, hout, hlimN⟩ :=
    hn t htsr hgood
  haveI := halfDisk_one_neBot hx
  have hFt : Tendsto F (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (e.η t)) := hF.lim x hx
  have hev : ∀ᶠ w in 𝓝[halfDisk 1] (x : ℂ),
      F w ∈ ball (e.η t) δ ∧ F w ∉ e.η '' Icc a b := by
    filter_upwards [hFt.eventually (Metric.ball_mem_nhds _ hδ), self_mem_nhdsWithin] with w hw hwH
    refine ⟨hw, fun ⟨u, hu, he⟩ => hF.off hwH ⟨u, ?_, he⟩⟩
    exact ⟨hsa.le.trans hu.1, hu.2.trans hbr.le⟩
  have hextb : ∀ᶠ w in 𝓝[halfDisk 1] (x : ℂ), F w ∈ e.exterior b := by
    filter_upwards [hev] with w hw
    exact (hout _ hw.1 hw.2).1
  have h1 : Tendsto (fun w => e.mean q b (F w) - E.mean q T (F w - e.η s))
      (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (n * period p.q)) := by
    refine (hlimN (e.η t) ⟨⟨t, ⟨hat.le, htb.le⟩, rfl⟩, mem_ball_self hδ⟩).comp ?_
    exact tendsto_nhdsWithin_iff.2 ⟨hFt, hev⟩
  have hsb : Single e b t := fun u hu he => hgood.1 u (hu.trans hbr.le) he
  have hbad : ∀ ρ ∈ insert b (range ((↑) : ℚ → ℝ)), e.inv ρ (cpt (-(e.V ρ))) ≠ pt (e.η t) := by
    rintro ρ (rfl | ⟨m, rfl⟩)
    · obtain ⟨m, hm⟩ := hbq; rw [← hm]; exact hgood.2 m
    · exact hgood.2 m
  have h2 := hc0 p hp x hx b htb hsb hextb hbad
  have h3 := hc0 q hqgood x hx b htb hsb hextb hbad
  rw [hqq, hqσ] at h3
  simp only [hqA, hqb, zero_mul, sub_zero] at h3
  have hbad0 : e.inv b0 (cpt (-(e.V b0))) ≠ pt (e.η t) := by
    obtain ⟨m, hm⟩ := hb0q; rw [← hm]; exact hgood.2 m
  have hbadb : e.inv b (cpt (-(e.V b))) ≠ pt (e.η t) := hbad b (mem_insert _ _)
  have htb0 : t < b0 := hτb x hx
  have hext0 : ∀ᶠ w in 𝓝[halfDisk 1] (x : ℂ), F w ∈ e.exterior b0 :=
    eventually_nhdsWithin_of_forall hext
  have hsingle : Single e r t := hgood.1
  have h4 : Tendsto (fun w => e.mean p b0 (F w) - e.mean p b (F w))
      (𝓝[halfDisk 1] (x : ℂ)) (𝓝 0) := by
    have hτc : Tendsto τ (𝓝 x) (𝓝 t) := hF.cont.continuousAt (isOpen_Ioo.mem_nhds hx)
    rcases lt_trichotomy b b0 with hlt | heq | hgt
    · exact point_persist hp h hcan hF.diff hF.cont hF.lim hx hlt htb hb0r.le hsingle hbadb
        hbad0 hext0 (hτc.eventually (ge_mem_nhds htb))
    · simp only [heq, sub_self]; exact tendsto_const_nhds
    · have := (point_persist hp h hcan hF.diff hF.cont hF.lim hx hgt htb0 hbr.le hsingle hbad0
        hbadb hextb (hτc.eventually (ge_mem_nhds htb0))).neg
      simpa only [neg_sub, neg_zero] using this
  have h5 := ((h4.add (h2.sub h3)).add h1).sub_const (n * period p.q)
  rw [sub_self, add_zero, zero_add, sub_self] at h5
  refine h5.congr fun w => ?_
  ring

end IGBlueprint.PrintedIV.P8d
