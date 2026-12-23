import IGBlueprint.Lib.N77_4FinChtNrm
import IGBlueprint.Lib.N77_4FinChtCov

/-!
# Node 77.4, chart: `StepBand`

* `mean_slope`: the mean of `Re G` over a period grows with slope one when `G (z + period) = G z + period`;
* `equiv_int`, `same_exp`: the map `exp (-G)` separates exactly the orbits of `period`;
* `not_left`, `not_right`: the logarithmic cover is not a half-plane;
* `stepBand`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace IGBlueprint.Lib.N77_4Cht

open SupercriticalConformalCovariance (IsConformalBijection)

/-- The mean of `Re G` on a vertical period (times `2π`). -/
def mean (G : ℂ → ℂ) (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..(2 * π), (G (x + y * I)).re

theorem col_cont {G : ℂ → ℂ} {Q : Set ℂ} (hG : ContinuousOn G Q) {x : ℝ} (hx : ∀ z : ℂ, z.re = x → z ∈ Q) :
    Continuous fun y : ℝ => G (x + y * I) :=
  hG.comp_continuous (by fun_prop) fun y => hx _ (by simp)

theorem mean_slope {G : ℂ → ℂ} {Q : Set ℂ} (hG : DifferentiableOn ℂ G Q) (hT : Equiv' G Q) {x₁ x₂ : ℝ}
    (h12 : x₁ ≤ x₂) (hQ : ∀ z : ℂ, z.re ∈ Icc x₁ x₂ → z ∈ Q) : mean G x₂ - mean G x₁ = 2 * π * (x₂ - x₁) := by
  have hrect := integral_boundary_rect_eq_zero_of_differentiableOn G (x₁ : ℂ) (x₂ + (2 * π : ℝ) * I)
    (hG.mono fun z hz => hQ z (by simpa [uIcc_of_le h12] using hz.1))
  simp only [ofReal_re, ofReal_im, add_re, mul_re, I_re, I_im, add_im, mul_im, mul_zero, mul_one, zero_add,
    add_zero, sub_zero, ofReal_zero, zero_mul] at hrect
  have hint : ∀ c : ℂ, (∀ x ∈ Icc x₁ x₂, (x + c : ℂ) ∈ Q) → IntervalIntegrable (fun x : ℝ => G (x + c)) MeasureTheory.volume x₁ x₂ := by
    intro c hc
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h12]
    exact hG.continuousOn.comp (by fun_prop) hc
  have htop : (∫ x in x₁..x₂, G (x + (2 * π : ℝ) * I)) = (∫ x in x₁..x₂, G x) + (x₂ - x₁) * period := by
    have e : (∫ x in x₁..x₂, G (x + (2 * π : ℝ) * I)) = ∫ x in x₁..x₂, (G x + period) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le h12] at hx
      exact hT x (hQ _ (by simpa using hx))
    rw [e, intervalIntegral.integral_add]
    · simp
    · simpa using hint 0 (fun x hx => hQ _ (by simpa using hx))
    · exact intervalIntegrable_const
  rw [htop] at hrect
  have hre : ∀ x : ℝ, x ∈ Icc x₁ x₂ → (∫ y in (0 : ℝ)..(2 * π), G (x + y * I)).re = mean G x := by
    intro x hx
    have := reCLM.intervalIntegral_comp_comm (μ := MeasureTheory.volume) (a := 0) (b := 2 * π) (f := fun y : ℝ => G (x + y * I))
      ((col_cont hG.continuousOn (x := x) fun z hz => hQ z (hz ▸ hx)).intervalIntegrable _ _)
    simpa [mean] using this.symm
  have h := congrArg Complex.im hrect
  simp only [smul_eq_mul, sub_im, add_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, sub_re, ofReal_re, ofReal_im,
    period_im, period_re, sub_self, mul_zero, zero_im, add_zero] at h
  rw [hre x₂ ⟨h12, le_rfl⟩, hre x₁ ⟨le_rfl, h12⟩] at h
  linarith

theorem mean_nonneg {G : ℂ → ℂ} {x : ℝ} (h : ∀ z : ℂ, z.re = x → 0 ≤ (G z).re) : 0 ≤ mean G x :=
  intervalIntegral.integral_nonneg (by positivity) fun y _ => h _ (by simp)

theorem mean_le {G : ℂ → ℂ} {Q : Set ℂ} (hG : ContinuousOn G Q) {x c : ℝ} (hx : ∀ z : ℂ, z.re = x → z ∈ Q)
    (h : ∀ z : ℂ, z.re = x → (G z).re ≤ c) : mean G x ≤ 2 * π * c := by
  have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := 0) (b := 2 * π) (by positivity)
    ((continuous_re.comp (col_cont hG hx)).intervalIntegrable _ _) (intervalIntegrable_const (c := c)) fun y _ => h (x + y * I) (by simp)
  simpa [mean] using this

/-- Sets which only depend on the real part. -/
def Col (Q : Set ℂ) : Prop := ∀ z w : ℂ, z.re = w.re → z ∈ Q → w ∈ Q

theorem add_int_re (z : ℂ) (k : ℤ) : (z + k * period).re = z.re := by simp [period]

theorem equiv_int {G : ℂ → ℂ} {Q : Set ℂ} (hQ : Col Q) (hT : Equiv' G Q) {z : ℂ} (hz : z ∈ Q) (k : ℤ) :
    G (z + k * period) = G z + k * period := by
  have hm : ∀ j : ℤ, z + j * period ∈ Q := fun j => hQ z _ (add_int_re z j).symm hz
  induction k with
  | zero => simp
  | succ n ih =>
    have := hT _ (hm n)
    rw [ih] at this
    push_cast at *
    rw [show z + (n + 1) * period = z + n * period + period by ring, this]; ring
  | pred n ih =>
    have := hT _ (hm (-n - 1))
    push_cast at *
    rw [show z + (-n - 1) * period + period = z + -n * period by ring, ih] at this
    linear_combination -this

theorem exp_neg_eq {a b : ℂ} (h : exp (-a) = exp (-b)) : ∃ k : ℤ, b = a + k * period := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  rw [period, fullTurn]; push_cast
  linear_combination hn

theorem exp_neg_int (a : ℂ) (k : ℤ) : exp (-(a + k * period)) = exp (-a) := by
  refine exp_eq_exp_iff_exists_int.2 ⟨-k, ?_⟩
  rw [period, fullTurn]; push_cast; ring

/-- `exp (-G)` separates exactly the orbits of the translation. -/
theorem same_exp {G : ℂ → ℂ} {Q W : Set ℂ} (hQ : Col Q) (hG : IsConformalBijection G Q W) (hT : Equiv' G Q) {z w : ℂ}
    (hz : z ∈ Q) (hw : w ∈ Q) (h : exp (-G z) = exp (-G w)) : ∃ k : ℤ, w = z + k * period := by
  obtain ⟨k, hk⟩ := exp_neg_eq h
  refine ⟨k, hG.2.injOn hw (hQ z _ (add_int_re z k).symm hz) ?_⟩
  rw [equiv_int hQ hT hz, hk]

theorem col_strip (m : ℝ) : Col (openStrip m) := fun z w h hz => by
  show w.re ∈ Ioo 0 m; rw [← h]; exact hz

theorem not_left {M : Set ℂ} {G : ℂ → ℂ} (hG : IsConformalBijection G leftHalf (cov M)) (hT : Equiv' G leftHalf) : False := by
  have hpos : ∀ x : ℝ, x < 0 → 0 ≤ mean G x := fun x hx =>
    mean_nonneg fun z hz => (hG.2.mapsTo (show z.re < 0 by rwa [hz])).1.le
  have hpi := Real.pi_pos
  set a := mean G (-1) with ha
  have h0 : 0 ≤ a := hpos _ (by norm_num)
  set x : ℝ := -1 - (a + 1) / (2 * π) with hx
  have hx1 : x ≤ -1 := by have : 0 ≤ (a + 1) / (2 * π) := by positivity
                          linarith
  have h1 := mean_slope hG.1 hT hx1 fun z hz => (show z.re < 0 by linarith [hz.2])
  have h2 := hpos x (by linarith)
  have e : 2 * π * (-1 - x) = a + 1 := by rw [hx]; field_simp; ring
  rw [e] at h1
  linarith

theorem not_right {M : Set ℂ} (hM : Good M) {G : ℂ → ℂ} (hG : IsConformalBijection G rightHalf (cov M)) (hT : Equiv' G rightHalf) : False := by
  have hcol : Col rightHalf := fun z w h hz => by show 0 < w.re; rw [← h]; exact hz
  have hRo : IsOpen rightHalf := isOpen_lt continuous_const continuous_re
  set F : ℂ → ℂ := fun ζ => exp (-G (-log ζ)) with hF
  -- any other logarithm gives the same value
  have hFe : ∀ z ∈ rightHalf, F (exp (-z)) = exp (-G z) := by
    intro z hz
    have hz' : -log (exp (-z)) ∈ rightHalf := by
      show 0 < (-log (exp (-z))).re
      rw [neg_re, log_re, norm_exp_neg, Real.log_exp, neg_neg]; exact hz
    obtain ⟨k, hk⟩ := exp_neg_eq (a := z) (b := -log (exp (-z))) (by rw [neg_neg, exp_log (exp_ne_zero _)])
    rw [hF]; simp only
    rw [hk, equiv_int hcol hT hz, exp_neg_int]
  have hlog : ∀ ζ ∈ ball (0 : ℂ) 1 \ {0}, ∃ z ∈ rightHalf, exp (-z) = ζ := by
    rintro ζ ⟨h1, h2⟩
    refine ⟨-log ζ, exp_neg_mem_ball.1 ?_, ?_⟩ <;> rw [neg_neg, exp_log h2]
    exact h1
  have hFV : ∀ ζ ∈ ball (0 : ℂ) 1 \ {0}, F ζ ∈ ball (0 : ℂ) 1 \ M := by
    intro ζ hζ
    obtain ⟨z, hz, rfl⟩ := hlog ζ hζ
    rw [hFe z hz]; exact mem_cov.1 (hG.2.mapsTo hz)
  have hFs : ∀ v ∈ ball (0 : ℂ) 1 \ M, ∃ ζ ∈ ball (0 : ℂ) 1 \ {0}, F ζ = v := by
    intro v hv
    have hv0 : v ≠ 0 := fun h => hv.2 (h ▸ hM.zero)
    have hc : -log v ∈ cov M := by rw [mem_cov, neg_neg, exp_log hv0]; exact hv
    obtain ⟨z, hz, hzv⟩ := hG.2.surjOn hc
    exact ⟨exp (-z), ⟨exp_neg_mem_ball.2 hz, exp_ne_zero _⟩, by rw [hFe z hz, hzv, neg_neg, exp_log hv0]⟩
  have hFi : InjOn F (ball (0 : ℂ) 1 \ {0}) := by
    intro ζ hζ ζ' hζ' h
    obtain ⟨z, hz, rfl⟩ := hlog ζ hζ
    obtain ⟨w, hw, rfl⟩ := hlog ζ' hζ'
    rw [hFe z hz, hFe w hw] at h
    obtain ⟨k, rfl⟩ := same_exp hcol hG hT hz hw h
    exact (exp_neg_int z k).symm
  have hFd : DifferentiableOn ℂ F (ball (0 : ℂ) 1 \ {0}) := by
    intro ζ hζ
    obtain ⟨z, hz, rfl⟩ := hlog ζ hζ
    have hne := exp_ne_zero (-z)
    set l : ℂ → ℂ := fun v => z - log (v / exp (-z)) with hl
    have hl0 : l (exp (-z)) = z := by simp [hl]
    have hld : DifferentiableAt ℂ l (exp (-z)) := by
      refine (differentiableAt_const z).sub (DifferentiableAt.clog (by fun_prop) ?_)
      rw [div_self hne]; exact one_mem_slitPlane
    have hle : ∀ v : ℂ, v ≠ 0 → exp (-l v) = v := by
      intro v hv
      rw [hl]; simp only
      rw [show -(z - log (v / exp (-z))) = -z + log (v / exp (-z)) by ring, exp_add, exp_log (div_ne_zero hv hne)]
      field_simp
    have hGd : DifferentiableAt ℂ G (l (exp (-z))) := by rw [hl0]; exact hG.1.differentiableAt (hRo.mem_nhds hz)
    have : DifferentiableAt ℂ (fun v => exp (-G (l v))) (exp (-z)) := (hGd.comp _ hld).neg.cexp
    refine (this.congr_of_eventuallyEq ?_).differentiableWithinAt
    have hev : ∀ᶠ v in 𝓝 (exp (-z)), l v ∈ rightHalf :=
      hld.continuousAt.eventually_mem (hRo.mem_nhds (by rw [hl0]; exact hz))
    filter_upwards [hev, isOpen_ne.mem_nhds hne] with v hv hv0
    have := hFe _ hv
    rwa [hle v hv0] at this
  have hB : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  have hbd : BddAbove (norm ∘ F '' (ball (0 : ℂ) 1 \ {0})) := ⟨1, by
    rintro _ ⟨ζ, hζ, rfl⟩; exact (mem_ball_zero_iff.1 (hFV ζ hζ).1).le⟩
  have hext := differentiableOn_update_limUnder_of_bddAbove hB hFd hbd
  set q := limUnder (𝓝[≠] (0 : ℂ)) F with hq
  set F' := update F 0 q with hF'
  have hF'0 : F' 0 = q := by simp [hF']
  have hF'n : ∀ ζ, ζ ≠ 0 → F' ζ = F ζ := fun ζ h => by simp [hF', h]
  have hopen : ∀ ζ ∈ ball (0 : ℂ) 1, 𝓝 (F' ζ) ≤ map F' (𝓝 ζ) := by
    intro ζ hζ
    have han : AnalyticAt ℂ F' ζ := hext.analyticOnNhd isOpen_ball ζ hζ
    refine han.eventually_constant_or_nhds_le_map_nhds.resolve_left fun hc => ?_
    -- two points near `ζ` with the same value
    have hc' : ∀ᶠ z in 𝓝[≠] ζ, F' z = F' ζ ∧ z ∈ ball (0 : ℂ) 1 ∧ z ≠ 0 := by
      have h0 : ∀ᶠ z in 𝓝[≠] ζ, z ≠ 0 := by
        by_cases h : ζ = 0
        · rw [h]; exact self_mem_nhdsWithin
        · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hc, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hζ), h0] with z h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨z, ⟨hz1, hz2, hz3⟩, hzζ⟩ := (hc'.and self_mem_nhdsWithin).exists
    have hz4 : ∀ᶠ w in 𝓝[≠] ζ, w ≠ z := mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds (Ne.symm hzζ))
    obtain ⟨w, ⟨hw1, hw2, hw3⟩, hwz⟩ := (hc'.and hz4).exists
    exact hwz (hFi ⟨hw2, hw3⟩ ⟨hz2, hz3⟩ (by rw [← hF'n w hw3, ← hF'n z hz3, hw1, hz1]))
  have h0 := hopen 0 (mem_ball_self one_pos)
  rw [hF'0] at h0
  have himg : ∀ N ∈ 𝓝 (0 : ℂ), F' '' N ∈ 𝓝 q := fun N hN => h0 (image_mem_map hN)
  by_cases hqV : q ∈ ball (0 : ℂ) 1 \ M
  · obtain ⟨b, hb, hbq⟩ := hFs q hqV
    obtain ⟨N, N', hN, hN', hbN, h0N', hdis⟩ := t2_separation (show b ≠ 0 from hb.2)
    have h1 := hopen b hb.1
    rw [hF'n b hb.2, hbq] at h1
    have h2 : F' '' (N ∩ ball 0 1) ∈ 𝓝 q := h1 (image_mem_map (inter_mem (hN.mem_nhds hbN) (isOpen_ball.mem_nhds hb.1)))
    have h3 := himg _ (inter_mem (hN'.mem_nhds h0N') hB)
    obtain ⟨v, ⟨⟨x, hx, hxv⟩, y, hy, hyv⟩, hvq⟩ :=
      ((mem_nhdsWithin_of_mem_nhds (inter_mem h2 h3)) |> fun h : _ ∈ 𝓝[≠] q => (Filter.Eventually.and h self_mem_nhdsWithin).exists)
    have hy0 : y ≠ 0 := by rintro rfl; exact hvq (hyv.symm.trans hF'0)
    have hx0 : x ≠ 0 := by rintro rfl; exact hdis.le_bot ⟨hx.1, h0N'⟩
    have := hFi ⟨hx.2, hx0⟩ ⟨hy.2, hy0⟩ (by rw [← hF'n x hx0, ← hF'n y hy0, hxv, hyv])
    subst this
    exact hdis.le_bot ⟨hx.1, hy.1⟩
  · have hnb : insert q (ball (0 : ℂ) 1 \ M) ∈ 𝓝 q := by
      refine mem_of_superset (himg _ hB) ?_
      rintro _ ⟨ζ, hζ, rfl⟩
      by_cases h : ζ = 0
      · rw [h, hF'0]; exact mem_insert _ _
      · rw [hF'n ζ h]; exact mem_insert_of_mem _ (hFV ζ ⟨hζ, h⟩)
    obtain ⟨O, hO, hOo, hqO⟩ := _root_.mem_nhds_iff.1 hnb
    by_cases hqM : q ∈ M
    · obtain ⟨p, hp, hpq⟩ := hM.nontriv.exists_ne q
      rcases isPreconnected_iff_subset_of_disjoint.1 hM.conn O {q}ᶜ hOo isOpen_compl_singleton
        (fun v _ => by by_cases h : v = q <;> [exact Or.inl (h ▸ hqO); exact Or.inr h])
        (eq_empty_of_forall_notMem fun v hv => by
          rcases hO hv.2.1 with h | h
          · exact hv.2.2 h
          · exact h.2 hv.1) with h | h
      · rcases hO (h hp) with h' | h'
        · exact hpq h'
        · exact h'.2 hp
      · exact h hqM rfl
    · have hq1 : 1 ≤ ‖q‖ := by
        by_contra h; exact hqV ⟨mem_ball_zero_iff.2 (not_le.1 h), hqM⟩
      have hcont : Tendsto (fun t : ℝ => ((1 + t : ℝ) : ℂ) * q) (𝓝[>] 0) (𝓝 q) := by
        have : Continuous fun t : ℝ => ((1 + t : ℝ) : ℂ) * q := by fun_prop
        have h := this.tendsto 0
        simp only [add_zero, ofReal_one, one_mul] at h
        exact h.mono_left nhdsWithin_le_nhds
      obtain ⟨t, ht, ht0⟩ := ((hcont.eventually hnb).and self_mem_nhdsWithin).exists
      have ht0 : 0 < t := ht0
      have hn : ‖((1 + t : ℝ) : ℂ) * q‖ = (1 + t) * ‖q‖ := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith)]
      rcases ht with h | h
      · rw [h] at hn; nlinarith
      · have := mem_ball_zero_iff.1 h.1
        rw [hn] at this; nlinarith

theorem stepBand : StepBand := by
  intro M hM
  obtain ⟨Q, G, hG, hT, h | h | h⟩ := stepNorm (cov M) (isOpen_cov hM.cpt.isClosed) (cov_connected hM) (cov_simply hM)
    (fun h => by have : (0 : ℂ) ∈ cov M := h ▸ mem_univ _
                 exact lt_irrefl _ this.1) (cov_period M)
  · obtain ⟨m, hm, rfl⟩ := h
    exact ⟨m, G, hm, hG, hT⟩
  · subst h; exact (not_right hM hG hT).elim
  · subst h; exact (not_left hG hT).elim

end IGBlueprint.Lib.N77_4Cht
