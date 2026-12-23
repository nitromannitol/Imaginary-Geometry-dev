import IGBlueprint.Lib.N76_10FinStep

/-! # Node 76.10: the lift is constant

`wind = θ - W + Im (boundary log at the driver)` has values in `2πℤ`. It is constant to the right of each time (`wind_right`), because the boundary log
at a fixed time is continuous on the closed disk. For the left side (`wind_left`) let `s < t₀` be close to `t₀`. The flow from `s` to `t₀` loses a point
`a` of the disk which is a limit of points that stay. The chart at time `s` sends `a` to a tip `γ r` with `s < r ≤ t₀`. So the logs at the times `r` and
`t₀` are both close to the log of the chart at time `s` at `a`. Hence `wind` takes its value at `t₀` also at earlier times close to `t₀`. Both facts
together make it constant (`wind_const`). The continuity of the restarted tips is not used. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N76_10Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N74_1Ray IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.RadSew (shiftW continuous_shiftW)

variable {W : Angle} {θ : ℝ≥0 → ℝ}

/-- A continuous argument of the tip. -/
structure Arg (W : Angle) (θ : ℝ≥0 → ℝ) : Prop where
  cont : Continuous θ
  eq : ∀ t, radialTip W t ≠ 0 ∧ cis (θ t) = radialTip W t / (‖radialTip W t‖ : ℂ)

/-- The argument minus the driver plus the boundary correction. -/
def wind (W : Angle) (θ : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := θ t - W t + (lg W t (cis (W t))).im

theorem cis_cl (a : ℝ) : cis a ∈ closure D := RadSew.mem_closure_D_cis a

theorem cis_ne (a : ℝ) : cis a ≠ 0 := Complex.exp_ne_zero _

theorem cis_wind (hF : Flow W) (hθ : Arg W θ) (t : ℝ≥0) : cis (wind W θ t) = 1 := by
  obtain ⟨hne, he⟩ := hθ.eq t
  have h1 := (lg_props hF.cont (hF.gen t) (cis_cl (W t)) (cis_ne _)).2.1
  change _ = (Real.exp (-t) : ℂ) * cis (W t) / radialTip W t at h1
  set x := lg W t (cis (W t)) with hx
  have hn : ((‖radialTip W t‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hne
  have h2 : Real.exp x.re = Real.exp (-t) / ‖radialTip W t‖ := by
    have := congrArg norm h1
    rwa [Complex.norm_exp, norm_div, norm_mul, norm_cis_one, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at this
  have h3 : Complex.exp x = (Real.exp x.re : ℂ) * cis x.im := by
    rw [cis, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have hE : (Real.exp (-t) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have h4 : cis x.im * radialTip W t = cis (W t) * ‖radialTip W t‖ := by
    rw [h3, h2, Complex.ofReal_div] at h1
    field_simp at h1
    linear_combination h1
  have h5 : cis (wind W θ t) * cis (W t) = cis (θ t) * cis x.im := by
    rw [← cis_add, ← cis_add]; congr 1; rw [wind, ← hx]; ring
  refine mul_right_cancel₀ (cis_ne (W t)) (h5.trans ?_)
  rw [he, one_mul, div_mul_eq_mul_div, mul_comm, h4, mul_div_cancel_right₀ _ hn]

theorem eq_of_near {a b : ℝ} (ha : cis a = 1) (hb : cis b = 1) (h : |a - b| < 2 * π) : a = b := by
  have h1 : cis (a - b) = 1 := by
    have h2 : cis (a - b) * cis b = cis a := by rw [← cis_add, sub_add_cancel]
    rwa [hb, mul_one, ha] at h2
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  have h2 : a - b = n * (2 * π) := by
    have h3 : ((a - b : ℝ) : ℂ) = ((n * (2 * π) : ℝ) : ℂ) := by
      push_cast
      refine mul_right_cancel₀ Complex.I_ne_zero ?_
      push_cast at hn
      rw [hn]; ring
    exact_mod_cast h3
  have hp := Real.pi_pos
  rw [h2, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at h
  have h4 : |(n : ℝ)| < 1 := by nlinarith
  have h5 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
  rw [h5] at h2
  simp only [Int.cast_zero, zero_mul] at h2
  linarith

/-- Nearby times have the same value when the logs are close. -/
theorem wind_eq (hF : Flow W) (hθ : Arg W θ) {s t : ℝ≥0} (h1 : |θ s - θ t| ≤ 1) (h2 : |W s - W t| ≤ 1)
    (h3 : ‖lg W s (cis (W s)) - lg W t (cis (W t))‖ ≤ 3) : wind W θ s = wind W θ t := by
  refine eq_of_near (cis_wind hF hθ s) (cis_wind hF hθ t) ?_
  have h4 := (Complex.abs_im_le_norm _).trans h3
  rw [Complex.sub_im] at h4
  have e : wind W θ s - wind W θ t = (θ s - θ t) - (W s - W t) + ((lg W s (cis (W s))).im - (lg W t (cis (W t))).im) := by
    unfold wind; ring
  rw [e]
  have h5 := abs_add_le ((θ s - θ t) - (W s - W t)) ((lg W s (cis (W s))).im - (lg W t (cis (W t))).im)
  have h6 := abs_sub (θ s - θ t) (W s - W t)
  linarith [Real.pi_gt_three]

theorem lg_near (hF : Flow W) (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ closure D) (h0 : z ≠ 0) :
    ∃ ρ > 0, ∀ y ∈ closure D, ‖y - z‖ < ρ → ‖lg W t y - lg W t z‖ ≤ ε := by
  obtain ⟨ρ, hρ, h1⟩ := Metric.continuousWithinAt_iff.1 (lg_props hF.cont (hF.gen t) hz h0).1 ε hε
  refine ⟨ρ, hρ, fun y hy hyz => ?_⟩
  have := h1 hy (by rwa [dist_eq_norm])
  rw [dist_eq_norm] at this
  exact this.le

/-- **The value stays to the right.** -/
theorem wind_right (hF : Flow W) (hθ : Arg W θ) (s : ℝ≥0) : ∃ δ > 0, ∀ c < δ, wind W θ (s + c) = wind W θ s := by
  obtain ⟨ρ, hρ, hl⟩ := lg_near hF s one_pos (cis_cl (W s)) (cis_ne _)
  set κ := min (1 / 160) (ρ / 42)
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 160 := min_le_left _ _
  have hκ2 : κ ≤ ρ / 42 := min_le_right _ _
  have hev : ∀ᶠ u : ℝ≥0 in 𝓝 s, |W u - W s| < κ ∧ |θ u - θ s| < 1 ∧ (u : ℝ) - s < κ ^ 2 := by
    have c1 : Tendsto (fun u : ℝ≥0 => |W u - W s|) (𝓝 s) (𝓝 |W s - W s|) := (hF.cont.sub continuous_const).abs.tendsto s
    have c2 : Tendsto (fun u : ℝ≥0 => |θ u - θ s|) (𝓝 s) (𝓝 |θ s - θ s|) := (hθ.cont.sub continuous_const).abs.tendsto s
    have c3 : Tendsto (fun u : ℝ≥0 => (u : ℝ) - s) (𝓝 s) (𝓝 ((s : ℝ) - s)) := (NNReal.continuous_coe.sub continuous_const).tendsto s
    simp only [sub_self, abs_zero] at c1 c2 c3
    exact (c1.eventually (gt_mem_nhds hκ)).and ((c2.eventually (gt_mem_nhds one_pos)).and (c3.eventually (gt_mem_nhds (by positivity))))
  obtain ⟨b, hb, hsub⟩ := exists_Ico_subset_of_mem_nhds hev ⟨s + 1, lt_add_one s⟩
  refine ⟨b - s, tsub_pos_of_lt hb, fun c hc => ?_⟩
  have hmem : ∀ r ≤ c, s + r ∈ Ico s b := fun r hr => ⟨le_self_add, by
    have := lt_tsub_iff_left.1 hc
    exact (add_le_add_right hr s).trans_lt this⟩
  obtain ⟨h1, h2, h3⟩ := hsub (hmem c le_rfl)
  rw [NNReal.coe_add, add_sub_cancel_left] at h3
  have hn := near hF.cont (s := s) (c := c) hκ (by linarith) h3.le fun r hr => (hsub (hmem r hr)).1.le
  obtain ⟨y, hy, hy1, -, hy2⟩ := step_bd hF (by linarith) hn (norm_cis_one (W (s + c)))
  have h4 : ‖y - cis (W s)‖ < ρ := by
    have h5 := norm_sub_le_norm_sub_add_norm_sub y (cis (W (s + c))) (cis (W s))
    have h6 := (norm_cis_sub_cis_le (W (s + c)) (W s)).trans h1.le
    linarith
  refine wind_eq hF hθ h2.le (h1.le.trans (by linarith)) ?_
  have h7 := norm_sub_le_norm_sub_add_norm_sub (lg W (s + c) (cis (W (s + c)))) (lg W s y) (lg W s (cis (W s)))
  have h8 := hl y hy h4
  have h9 : κ ^ 2 ≤ 1 / 160 := by nlinarith
  linarith

/-- Two points of the closed disk with the same value of the chart are equal, if the value lies in the domain. -/
theorem same (hF : Flow W) {s : ℝ≥0} {a y : ℂ} (ha : a ∈ D) (hy : y ∈ closure D) (h : radialInv W s y = radialInv W s a) : y = a := by
  have hc := RadSew.contW hF.cont s
  by_cases hyD : y ∈ D
  · exact RadGen.injOn_radialInv hc hyD ha h
  · exact absurd ⟨a, ha, h.symm⟩ (RadSew.not_mem_image_of_frontier (hF.gen s).1 (RadGen.injOn_radialInv hc)
      (fun s hs ho => RadGen.isOpen_image_radialInv hc ho hs) hy hyD)

/-- A tip after the time `s` is not in the past, and a point of the domain which becomes a limit of the later domain without being in it is a tip. -/
theorem is_tip (hF : Flow W) {s t : ℝ≥0} {b : ℂ} (hs : b ∈ radialDomain W s) (ht : b ∉ radialDomain W t) (hcl : b ∈ closure (radialDomain W t)) :
    ∃ r, s < r ∧ r ≤ t ∧ radialTip W r = b := by
  have es := (hF.gen s).2.2.2.2.2
  have et := (hF.gen t).2.2.2.2.2
  have hbs : b ∈ D \ radialTip W '' Icc 0 s := connectedComponentIn_subset _ _ (es ▸ hs)
  have hbt : b ∈ radialTip W '' Icc 0 t := by
    by_contra hn
    refine ht ?_
    have h0 : (0 : ℂ) ∈ radialDomain W t := RadGen.zero_mem_radialDomain (RadSew.contW hF.cont t)
    have hp : IsPreconnected (radialDomain W t) := by rw [et]; exact isPreconnected_connectedComponentIn
    have h1 : IsPreconnected (insert b (radialDomain W t)) :=
      hp.subset_closure (subset_insert _ _) (insert_subset hcl subset_closure)
    have h2 : insert b (radialDomain W t) ⊆ connectedComponentIn (D \ radialTip W '' Icc 0 t) 0 :=
      h1.subset_connectedComponentIn (mem_insert_of_mem _ h0) (insert_subset ⟨hbs.1, hn⟩ (by
        conv_lhs => rw [et]
        exact connectedComponentIn_subset _ _))
    rw [et]
    exact h2 (mem_insert _ _)
  obtain ⟨r, hr, he⟩ := hbt
  exact ⟨r, not_le.1 fun h => hbs.2 ⟨r, ⟨bot_le, h⟩, he⟩, hr.2, he⟩

/-- **The value at a time is taken at earlier times which are close.** -/
theorem wind_left (hF : Flow W) (hθ : Arg W θ) {t s₀ : ℝ≥0} (h0 : s₀ < t) : ∃ r ∈ Ioo s₀ t, wind W θ r = wind W θ t := by
  obtain ⟨ρ, hρ, hl⟩ := lg_near hF t one_half_pos (cis_cl (W t)) (cis_ne _)
  set κ := min (1 / 160) (ρ / 50)
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 160 := min_le_left _ _
  have hκ2 : κ ≤ ρ / 50 := min_le_right _ _
  have hκ3 : κ ^ 2 ≤ 1 / 160 := by nlinarith
  have hev : ∀ᶠ u : ℝ≥0 in 𝓝 t, |W u - W t| < κ / 2 ∧ |θ u - θ t| < 1 ∧ (t : ℝ) - u < κ ^ 2 := by
    have c1 : Tendsto (fun u : ℝ≥0 => |W u - W t|) (𝓝 t) (𝓝 |W t - W t|) := (hF.cont.sub continuous_const).abs.tendsto t
    have c2 : Tendsto (fun u : ℝ≥0 => |θ u - θ t|) (𝓝 t) (𝓝 |θ t - θ t|) := (hθ.cont.sub continuous_const).abs.tendsto t
    have c3 : Tendsto (fun u : ℝ≥0 => (t : ℝ) - u) (𝓝 t) (𝓝 ((t : ℝ) - t)) := (continuous_const.sub NNReal.continuous_coe).tendsto t
    simp only [sub_self, abs_zero] at c1 c2 c3
    exact (c1.eventually (gt_mem_nhds (half_pos hκ))).and
      ((c2.eventually (gt_mem_nhds one_pos)).and (c3.eventually (gt_mem_nhds (by positivity))))
  obtain ⟨s₁, hs₁, hsub⟩ := exists_Ioc_subset_of_mem_nhds hev ⟨s₀, h0⟩
  obtain ⟨s, hs, hst⟩ := exists_between (max_lt h0 hs₁)
  have hss₀ : s₀ < s := (le_max_left _ _).trans_lt hs
  have hss₁ : s₁ < s := (le_max_right _ _).trans_lt hs
  have hfl := continuous_shiftW hF.cont s
  -- the near identity bounds from `s`
  have hdist : ∀ c : ℝ≥0, s + c ≤ t → (c : ℝ) ≤ κ ^ 2 := fun c hc => by
    have h1 := (hsub ⟨hss₁, hst.le⟩).2.2
    have h2 : (s : ℝ) + c ≤ t := by exact_mod_cast hc
    linarith
  have hnear : ∀ c : ℝ≥0, s + c ≤ t → ∀ z ∈ D, ‖radialInv (shiftW W s) c z - z‖ ≤ 20 * κ := fun c hc =>
    near hF.cont hκ (by linarith) (hdist c hc) fun r hr => by
      have h1 := (hsub ⟨hss₁.trans_le le_self_add, (add_le_add_right hr s).trans hc⟩).1
      have h2 := (hsub ⟨hss₁, hst.le⟩).1
      have h3 := abs_sub_le (W (s + r)) (W t) (W s)
      rw [abs_sub_comm (W t)] at h3
      linarith
  -- a tip at a time `r` read from the time `s`
  have hread : ∀ r, s < r → r ≤ t → ∀ a ∈ D, radialInv W s a = radialTip W r →
      ‖a - cis (W r)‖ ≤ 20 * κ ∧ ‖lg W r (cis (W r)) - lg W s a‖ ≤ 1 := fun r hr hrt a ha he => by
    obtain ⟨c, rfl⟩ := exists_add_of_le hr.le
    obtain ⟨y, hy, h1, h2, h3⟩ := step_bd hF (by linarith) (hnear c hrt) (norm_cis_one (W (s + c)))
    obtain rfl := same hF ha hy (h2.trans he.symm)
    exact ⟨h1, h3.trans (by linarith [hdist c hrt])⟩
  -- the lost point
  obtain ⟨c, hc⟩ := exists_add_of_le hst.le
  have hc0 : 0 < c := pos_iff_ne_zero.2 fun h => by rw [h, add_zero] at hc; exact hst.ne' hc
  obtain ⟨a, haD, haO, hacl⟩ := escape hfl hc0
  have hcW := RadSew.contW hfl c
  obtain ⟨x, hx, hxl⟩ := mem_closure_iff_seq_limit.1 hacl
  have hx' : ∀ n, ∃ z ∈ D, radialInv (shiftW W s) c z = x n := fun n => (RadGen.bijOn_radialInv hcW).surjOn (hx n)
  choose z hz hzx using hx'
  have hadd : ∀ z ∈ D, radialInv W t z = radialInv W s (radialInv (shiftW W s) c z) := fun z hz => by
    rw [hc]; exact RadSew.radialInv_add hF.cont hz
  have hg : ∀ z ∈ D, radialInv (shiftW W s) c z ∈ D := fun z hz => RadSew.radialInv_mem_D hfl hz
  have hacD : a ∈ closure D := subset_closure haD
  have hxD : ∀ n, x n ∈ D := fun n => hzx n ▸ hg _ (hz n)
  have hxin : Tendsto x atTop (𝓝[closure D] a) := tendsto_nhdsWithin_iff.2 ⟨hxl, Eventually.of_forall fun n => subset_closure (hxD n)⟩
  have hbl : Tendsto (fun n => radialInv W t (z n)) atTop (𝓝 (radialInv W s a)) := by
    refine (((hF.gen s).1 a hacD).tendsto.comp hxin).congr fun n => ?_
    rw [hadd _ (hz n), hzx n]; rfl
  have hbt : radialInv W s a ∉ radialDomain W t := fun h => by
    obtain ⟨z, hz, he⟩ := (RadGen.bijOn_radialInv (RadSew.contW hF.cont t)).surjOn h
    rw [hadd z hz] at he
    exact haO (RadGen.injOn_radialInv (RadSew.contW hF.cont s) (hg z hz) haD he ▸ (RadGen.bijOn_radialInv hcW).mapsTo hz)
  have hbs : radialInv W s a ∈ radialDomain W s := (RadGen.bijOn_radialInv (RadSew.contW hF.cont s)).mapsTo haD
  obtain ⟨r, hsr, hrt, hr⟩ := is_tip hF hbs hbt (mem_closure_of_tendsto hbl (Eventually.of_forall fun n =>
    (RadGen.bijOn_radialInv (RadSew.contW hF.cont t)).mapsTo (hz n)))
  obtain ⟨ha1, ha2⟩ := hread r hsr hrt a haD hr.symm
  -- the log at the time `t`
  have hWr : |W r - W t| ≤ κ / 2 := (hsub ⟨hss₁.trans hsr, hrt⟩).1.le
  have ha3 : ‖a - cis (W t)‖ ≤ 21 * κ := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub a (cis (W r)) (cis (W t))
    have h2 := (norm_cis_sub_cis_le (W r) (W t)).trans hWr
    linarith
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_sub, norm_neg, norm_cis_one] at ha3
    linarith
  have hat : ‖lg W t (cis (W t)) - lg W s a‖ ≤ 3 / 2 := by
    have h1 : Tendsto (fun n => lg W s (x n)) atTop (𝓝 (lg W s a)) := (lg_props hF.cont (hF.gen s) hacD ha0).1.tendsto.comp hxin
    refine le_of_tendsto (tendsto_const_nhds.sub h1).norm ?_
    filter_upwards [hxl.eventually (ball_mem_nhds a hκ)] with n hn
    rw [dist_eq_norm] at hn
    have h2 := hnear c hc.ge (z n) (hz n)
    rw [hzx n] at h2
    have h3 : ‖z n - cis (W t)‖ < ρ := by
      have h4 := norm_sub_le_norm_sub_add_norm_sub (z n) (x n) (cis (W t))
      have h5 := norm_sub_le_norm_sub_add_norm_sub (x n) a (cis (W t))
      rw [norm_sub_rev (z n) (x n)] at h4
      linarith
    have hz0 : z n ≠ 0 := by
      intro h
      rw [h, sub_zero] at h2
      have h4 := norm_sub_le_norm_sub_add_norm_sub (x n) a (cis (W t))
      have h5 := norm_sub_norm_le (cis (W t)) (x n)
      rw [norm_cis_one, norm_sub_rev] at h5
      linarith
    have h4 := hl (z n) (subset_closure (hz n)) h3
    have h5 := step_in hF (by linarith) (hnear c hc.ge) (hz n) hz0
    rw [← hc, hzx n] at h5
    have h6 := norm_sub_le_norm_sub_add_norm_sub (lg W t (cis (W t))) (lg W t (z n)) (lg W s (x n))
    rw [norm_sub_rev (lg W t (cis (W t))) (lg W t (z n))] at h6
    linarith [hdist c hc.ge]
  -- a time before `t`
  obtain ⟨u, hu, hut, a', ha', hu1, hu2⟩ : ∃ u, s < u ∧ u < t ∧ ∃ a' ∈ D, radialInv W s a' = radialTip W u ∧ ‖lg W s a' - lg W s a‖ ≤ 1 / 2 := by
    rcases hrt.eq_or_lt with rfl | hlt
    · obtain ⟨ρ', hρ', hl'⟩ := lg_near hF s one_half_pos hacD ha0
      have hcs := RadSew.contW hF.cont s
      have hopen := RadGen.isOpen_radialDomain hcs
      have hb : radialTip W r ∈ radialDomain W s := hr ▸ hbs
      have h1 : Tendsto (fun u => radialMap W s (radialTip W u)) (𝓝 r) (𝓝 a) := by
        have h2 := ((RadGen.continuousOn_radialMap hcs).continuousAt (hopen.mem_nhds hb)).tendsto.comp (hF.tip.tendsto r)
        have h3 : radialMap W s (radialTip W r) = a := by rw [hr]; exact (RadGen.invOn_radial hcs).1 haD
        rwa [h3] at h2
      have hN : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, hst⟩
      have e1 : ∀ᶠ u in 𝓝[<] r, radialTip W u ∈ radialDomain W s :=
        eventually_nhdsWithin_of_eventually_nhds ((hF.tip.tendsto r).eventually (hopen.mem_nhds hb))
      have e2 : ∀ᶠ u in 𝓝[<] r, dist (radialMap W s (radialTip W u)) a < ρ' :=
        eventually_nhdsWithin_of_eventually_nhds (h1.eventually (ball_mem_nhds a hρ'))
      have e3 : ∀ᶠ u in 𝓝[<] r, s < u := eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hst)
      obtain ⟨u, ⟨hu1, hu2⟩, hu3, hu4⟩ := ((e1.and e2).and (e3.and self_mem_nhdsWithin)).exists
      have hm : radialMap W s (radialTip W u) ∈ D := radialMap_mem hu1
      refine ⟨u, hu3, hu4, _, hm, (RadGen.invOn_radial hcs).2 hu1, hl' _ (subset_closure hm) ?_⟩
      rwa [← dist_eq_norm]
    · exact ⟨r, hsr, hlt, a, haD, hr.symm, by simp⟩
  have hu3 := (hread u hu hut.le a' ha' hu1).2
  obtain ⟨h1, h2, -⟩ := hsub ⟨hss₁.trans hu, hut.le⟩
  refine ⟨u, ⟨hss₀.trans hu, hut⟩, wind_eq hF hθ h2.le (h1.le.trans (by linarith)) ?_⟩
  have h3 := norm_sub_le_norm_sub_add_norm_sub (lg W u (cis (W u))) (lg W s a') (lg W t (cis (W t)))
  have h4 := norm_sub_le_norm_sub_add_norm_sub (lg W s a') (lg W s a) (lg W t (cis (W t)))
  rw [norm_sub_rev (lg W s a) (lg W t _)] at h4
  linarith

/-- **The lift is constant.** -/
theorem wind_const (hF : Flow W) (hθ : Arg W θ) (t : ℝ≥0) : wind W θ t = wind W θ 0 := by
  by_contra hne
  set A := {t | wind W θ t ≠ wind W θ 0} with hA
  have hAn : A.Nonempty := ⟨t, hne⟩
  by_cases ha : sInf A ∈ A
  · have h0 : 0 < sInf A := pos_iff_ne_zero.2 fun h => by rw [h] at ha; exact ha rfl
    obtain ⟨r, hr, he⟩ := wind_left hF hθ h0
    exact not_le.2 hr.2 (csInf_le (OrderBot.bddBelow _) (show r ∈ A by rw [hA, mem_ofPred_eq, he]; exact ha))
  · obtain ⟨δ, hδ, h1⟩ := wind_right hF hθ (sInf A)
    obtain ⟨u, hu, hlt⟩ := exists_lt_of_csInf_lt hAn (lt_add_of_pos_right (sInf A) hδ)
    obtain ⟨c, hc⟩ := exists_add_of_le (csInf_le (OrderBot.bddBelow _) hu)
    rw [hc] at hu hlt
    refine hu ((h1 c (lt_of_add_lt_add_left hlt)).trans ?_)
    by_contra h
    exact ha h

end IGBlueprint.Lib.N76_10Fin
