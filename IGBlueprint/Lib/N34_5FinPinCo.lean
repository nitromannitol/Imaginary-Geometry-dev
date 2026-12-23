import IGBlueprint.Lib.N34_5FinPinEr

/-!
# Node 34.5, step `PinStep`: the core

`corePiece`: the integers of two marks with close levels, from the constant of `er_const` at the centre and on a boundary arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N34_5Fin.Pin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N25_1Fin (norm_cis cis_add cis_neg cis_zero norm_cis_sub_le)

variable {l₁ l₂ : Lens} {z₁ z₂ u : ℂ} {F₁ F₂ g : ℂ → ℂ} {w₀ v₀ w₁ v₁ w₂ v₂ t : ℝ} {g₁ g₂ G₁ G₂ : ℤ} {ζ₁ ζ₂ : ℂ}

theorem bdv_cont {v : ℝ} {ζ : ℂ} : ContinuousOn (bdv v ζ) (Ioo v (v + fullTurn)) := by
  unfold bdv
  refine continuousOn_const.sub (continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => ?_))
  exact (sin_pos hs.1 hs.2).ne'

/-- The segment from the centre to a boundary arc. -/
theorem path_mem {s r : ℝ} (hv : Real.cos (t - v₀) ≤ 0) (hw : Real.cos (t - w₀) ≤ 0) (hs : |s - t| ≤ 1/10) (hr : r ∈ Icc (0:ℝ) 1) :
    (r : ℂ) * cis t ∈ Kc w₀ v₀ ∧ (r : ℂ) * cis t + (cis s - cis t) ∈ Kc w₀ v₀ := by
  have hΔ := (norm_cis_sub_le s t).trans hs
  have h1 : ∀ a, Real.cos (t - a) ≤ 0 → 1/2 ≤ ‖(r : ℂ) * cis t + (cis s - cis t) - cis a‖ := fun a ha => by
    have h2 := far hr.1 ha
    have h3 : (r : ℂ) * cis t - cis a = ((r : ℂ) * cis t + (cis s - cis t) - cis a) - (cis s - cis t) := by ring
    rw [h3] at h2
    linarith [norm_sub_le ((r : ℂ) * cis t + (cis s - cis t) - cis a) (cis s - cis t)]
  refine ⟨⟨?_, by linarith [far hr.1 hw], by linarith [far hr.1 hv]⟩, ?_, h1 _ hw, h1 _ hv⟩
  · rw [norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]; exact hr.2
  · have h2 : (r : ℂ) * cis t + (cis s - cis t) = cis t * (cis (s - t) - (1 - r : ℝ)) := by
      rw [sub_eq_add_neg s t, cis_add, cis_neg]
      have : cis t ≠ 0 := Complex.exp_ne_zero _
      push_cast; field_simp; ring
    rw [h2, norm_mul, norm_cis, one_mul]
    have h3 : ‖cis (s - t) - (1 - r : ℝ)‖ ^ 2 ≤ 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply, cis_eq]
      have h4 := Real.one_sub_sq_div_two_le_cos (x := s - t)
      have h5 := Real.sin_sq_add_cos_sq (s - t)
      have h6 := abs_le.1 hs
      have h7 : (s - t) ^ 2 ≤ 1/100 := by nlinarith
      have e1 : ((Real.cos (s - t) : ℂ) + Real.sin (s - t) * Complex.I - (1 - r : ℝ)).re = Real.cos (s - t) - (1 - r) := by
        simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
      have e2 : ((Real.cos (s - t) : ℂ) + Real.sin (s - t) * Complex.I - (1 - r : ℝ)).im = Real.sin (s - t) := by
        simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
      rw [e1, e2]
      nlinarith [hr.1, hr.2, mul_nonneg (sub_nonneg.2 hr.2) (show (0:ℝ) ≤ 2 * Real.cos (s - t) - (1 - r) by linarith [hr.1])]
    nlinarith [norm_nonneg (cis (s - t) - (1 - r : ℝ))]

theorem cis_ne {s : ℝ} (hs : |s - t| ≤ 1/10) (hne : s ≠ t) : cis s - cis t ≠ 0 := by
  rw [cis_sub_cis]
  have h1 := abs_le.1 hs
  have h2 : Real.sin ((s - t) / 2) ≠ 0 := fun h => hne (by
    have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])).1 h
    linarith)
  exact mul_ne_zero (by exact_mod_cast (mul_ne_zero two_ne_zero h2)) (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _))

theorem core (e : Side) (hv : Real.cos (t - v₀) ≤ 0) (hw : Real.cos (t - w₀) ≤ 0) (htv : t - v₀ ∈ Icc (π / 2) (3 * π / 2))
    (htw : e.select (π / 2 ≤ w₀ - t) (π / 2 ≤ t - w₀)) (hg : Near g (cis w₀) (1/4) (1/100)) (d₁ : Dsk l₁ z₁ u F₁ w₁ v₁ g₁ ζ₁)
    (d₂ : Dsk l₂ z₂ u F₂ w₂ v₂ g₂ ζ₂) (hw₁ : |w₁ - w₀| ≤ 1/100) (hv₁ : |v₁ - v₀| ≤ 1/100) (hw₂ : |w₂ - w₀| ≤ 1/100)
    (hv₂ : |v₂ - v₀| ≤ 1/100) (hF : ∀ ω ∈ D, F₂ ω = F₁ (g ω)) (hB : BankSame z₁ z₂ l₁ l₂ G₁ G₂) : G₂ - G₁ = g₂ - g₁ := by
  have pi3 := Real.pi_gt_three
  have pi4 := Real.pi_le_four
  have a1 := abs_le.1 hw₁
  have a2 := abs_le.1 hv₁
  have a3 := abs_le.1 hw₂
  have a4 := abs_le.1 hv₂
  have ft : fullTurn = 2 * π := rfl
  have hm : ∀ s ∈ Ioo (t - 1/10) (t + 1/10), |s - t| ≤ 1/10 := fun s hs => abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have r2 : ∀ s, |s - t| ≤ 1/10 → s ∈ Ioo v₂ (v₂ + fullTurn) := fun s hs => by
    have := abs_le.1 hs
    exact ⟨by linarith [htv.1], by rw [ft]; linarith [htv.2]⟩
  have r1 : ∀ s, |s - t| ≤ 1/10 → ang g s ∈ Ioo v₁ (v₁ + fullTurn) := fun s hs => by
    have := abs_le.1 hs
    have h1 := abs_le.1 (ang_near hg hw hs)
    exact ⟨by linarith [htv.1], by rw [ft]; linarith [htv.2]⟩
  -- the values on the arc
  have e2 : ∀ s, |s - t| ≤ 1/10 → mob v₂ ζ₂ (cis s) = (bdv v₂ ζ₂ s : ℝ) := fun s hs => mob_cis (r2 s hs).1 (r2 s hs).2
  have e1 : ∀ s, |s - t| ≤ 1/10 → mob v₁ ζ₁ (g (cis s)) = (bdv v₁ ζ₁ (ang g s) : ℝ) := fun s hs => by
    rw [← ang_cis hg hw hs]; exact mob_cis (r1 s hs).1 (r1 s hs).2
  have t0 : |t - t| ≤ 1/10 := by rw [sub_self, abs_zero]; norm_num
  have kk : ∀ s, |s - t| ≤ 1/10 → cis s ∈ Kc w₀ v₀ := fun s hs => by
    have := (path_mem hv hw hs (r := 1) ⟨zero_le_one, le_rfl⟩).2
    rwa [Complex.ofReal_one, one_mul, add_sub_cancel] at this
  have hbank := hB (fun s => bdv v₁ ζ₁ (ang g s)) (bdv v₂ ζ₂) t (1/10) e (by norm_num)
    (bdv_cont.comp ((ang_cont hg hw).mono Ioo_subset_Icc_self) fun s hs => r1 s (hm s hs))
    (bdv_cont.mono fun s hs => r2 s (hm s hs))
    (fun s hs s' hs' h => bdv_lt d₁.up (r1 s (hm s hs)).1
      (ang_mono hg hw (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hs') h) (r1 s' (hm s' hs')).2)
    (fun s hs s' hs' h => bdv_lt d₂.up (r2 s (hm s hs)).1 h (r2 s' (hm s' hs')).2)
    (fun s hs => by
      have b0 := abs_le.1 (hm s hs)
      have b1 := abs_le.1 (ang_near hg hw (hm s hs))
      have b2 := bdv_sign d₁.up d₁.ends d₁.gap (r1 s (hm s hs)).1 (r1 s (hm s hs)).2
      have b3 := bdv_sign d₂.up d₂.ends d₂.gap (r2 s (hm s hs)).1 (r2 s (hm s hs)).2
      refine ⟨?_, ?_, ?_⟩
      · cases e
        · exact N29_7Fin.mem_ray.2.2 (b2.2.2 (by have : π / 2 ≤ w₀ - t := htw; linarith))
        · exact N29_7Fin.mem_ray.1.2 (b2.1.2 (by have : π / 2 ≤ t - w₀ := htw; linarith))
      · cases e
        · exact N29_7Fin.mem_ray.2.2 (b3.2.2 (by have : π / 2 ≤ w₀ - t := htw; linarith))
        · exact N29_7Fin.mem_ray.1.2 (b3.1.2 (by have : π / 2 ≤ t - w₀ := htw; linarith))
      · rw [← e1 s (hm s hs), ← e2 s (hm s hs)]
        exact glue hg d₁ d₂ hw₁ hv₁ hw₂ hv₂ hF (kc_sub (kk s (hm s hs))))
  obtain ⟨ρ, hρ, hconst⟩ := er_const (w₀ := w₀) (v₀ := v₀) hg d₁ d₂ hw₁ hv₁ hw₂ hv₂ hF
  have z0 : (0 : ℂ) ∈ Kw (1/4) w₀ v₀ := by
    have := (path_mem hv hw t0 (r := 0) ⟨le_rfl, zero_le_one⟩).1
    rw [Complex.ofReal_zero, zero_mul] at this
    exact kc_sub this
  have hN : ∀ᶠ s in 𝓝[≠] t, |s - t| ≤ 1/10 ∧ s ≠ t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds t (show (0:ℝ) < 1/10 by norm_num))]
      with s hs hs'
    rw [Metric.mem_closedBall, Real.dist_eq] at hs'
    exact ⟨hs', hs⟩
  have lΔ : Tendsto (fun s => cis s - cis t) (𝓝[≠] t) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hN.mono fun s hs => cis_ne hs.1 hs.2⟩
    have : Tendsto (fun s => cis s - cis t) (𝓝 t) (𝓝 (cis t - cis t)) := (cis_cont.sub continuous_const).tendsto t
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have lg : Tendsto (fun s => g (cis s - cis t)) (𝓝[≠] t) (𝓝[≠] 0) := by
    have hK : ∀ s, |s - t| ≤ 1/10 → cis s - cis t ∈ Kw (1/4) w₀ v₀ := fun s hs => by
      have := (path_mem hv hw hs (r := 0) ⟨le_rfl, zero_le_one⟩).2
      rw [Complex.ofReal_zero, zero_mul, zero_add] at this
      exact kc_sub this
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hN.mono fun s hs => ?_⟩
    · have h1 : Tendsto g (𝓝[Kw (1/4) w₀ v₀] 0) (𝓝 0) := by
        have := g_cont hg 0 z0
        rw [ContinuousWithinAt, hg.zero] at this
        exact this
      exact h1.comp (tendsto_nhdsWithin_iff.2 ⟨lΔ.mono_right nhdsWithin_le_nhds, hN.mono fun s hs => hK s hs.1⟩)
    · intro h
      exact g_ne hg z0 (hK s hs.1) (cis_ne hs.1 hs.2).symm (by rw [hg.zero]; exact h.symm)
  have c1 := (pha_lim d₁).comp lg
  have c2 := (pha_lim d₂).comp lΔ
  have ev : ∀ᶠ s in 𝓝[≠] t, (|s - t| ≤ 1/10 ∧ s ≠ t) ∧ ‖cis s - cis t‖ < ρ ∧ |Pha l₁ v₁ ζ₁ 0 (g (cis s - cis t)) - g₁ * fullTurn| < 1/2 ∧
      |Pha l₂ v₂ ζ₂ 0 (cis s - cis t) - g₂ * fullTurn| < 1/2 := by
    refine hN.and (((lΔ.mono_right nhdsWithin_le_nhds).norm.eventually_lt_const (by rwa [norm_zero])).and ?_)
    refine ((Metric.tendsto_nhds.1 c1 (1/2) (by norm_num)).and (Metric.tendsto_nhds.1 c2 (1/2) (by norm_num))).mono fun s h => ?_
    rw [Real.dist_eq, Real.dist_eq] at h
    exact h
  obtain ⟨s, hs, ⟨hs1, hs2⟩, hs3, hs4, hs5⟩ := (hbank.and_eventually ev).exists
  have hE := hconst (fun r => (r : ℂ) * cis t) (fun r => (r : ℂ) * cis t + (cis s - cis t)) (by fun_prop) (by fun_prop)
    (fun r hr => ⟨(path_mem hv hw hs1 hr).1, (path_mem hv hw hs1 hr).2, fun h => cis_ne hs1 hs2 (by simpa using h.symm),
      by rwa [add_sub_cancel_left]⟩)
  simp only [Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul, add_sub_cancel] at hE
  have q0 := Complex.abs_arg_le_pi_div_two_iff.2 (q_near hg z0
    (kc_sub (by simpa using (path_mem hv hw hs1 (r := 0) ⟨le_rfl, zero_le_one⟩).2)) (cis_ne hs1 hs2).symm).le
  have q1 := Complex.abs_arg_le_pi_div_two_iff.2 (q_near hg (kc_sub (kk t t0)) (kc_sub (kk s hs1)) fun h =>
    cis_ne hs1 hs2 (sub_eq_zero.2 h.symm)).le
  unfold Er at hE
  rw [hg.zero] at hE q0
  have p2 : Pha l₂ v₂ ζ₂ (cis t) (cis s) = phs l₂ (bdv v₂ ζ₂ t : ℝ) (bdv v₂ ζ₂ s : ℝ) + (3 * π / 2 - (t + s) / 2) := by
    unfold Pha
    rw [e2 t t0, e2 s hs1, lm_cis (r2 t t0).1 (r2 t t0).2 (r2 s hs1).1 (r2 s hs1).2]
  have p1 : Pha l₁ v₁ ζ₁ (g (cis t)) (g (cis s)) = phs l₁ (bdv v₁ ζ₁ (ang g t) : ℝ) (bdv v₁ ζ₁ (ang g s) : ℝ) +
      (3 * π / 2 - (ang g t + ang g s) / 2) := by
    unfold Pha
    rw [e1 t t0, e1 s hs1, ← ang_cis hg hw t0, ← ang_cis hg hw hs1, lm_cis (r1 t t0).1 (r1 t t0).2 (r1 s hs1).1 (r1 s hs1).2]
  rw [p1, p2] at hE
  have b1 := abs_le.1 (ang_near hg hw t0)
  have b2 := abs_le.1 (ang_near hg hw hs1)
  have b3 := abs_le.1 q0
  have b4 := abs_le.1 q1
  have b5 := abs_lt.1 hs4
  have b6 := abs_lt.1 hs5
  have key : |(((G₂ - G₁) - (g₂ - g₁) : ℤ) : ℝ) * fullTurn| < 1 * fullTurn := by
    rw [ft] at *
    push_cast at hs ⊢
    rw [abs_lt]
    constructor <;> nlinarith
  rw [abs_mul, abs_of_pos (show 0 < fullTurn by rw [ft]; positivity)] at key
  have k2 := lt_of_mul_lt_mul_right key (show 0 ≤ fullTurn by rw [ft]; positivity)
  have k3 : |(G₂ - G₁) - (g₂ - g₁)| < 1 := by exact_mod_cast k2
  rw [Int.abs_lt_one_iff] at k3
  linarith

/-- **The integers of two marks with close levels.** -/
theorem corePiece : CorePiece := by
  intro w₀ v₀ h
  refine ⟨1/100, by norm_num, 1/4, by norm_num, 1/100, by norm_num, ?_⟩
  intro l₁ l₂ z₁ z₂ u F₁ F₂ w₁ v₁ w₂ v₂ g₁ g₂ ζ₁ ζ₂ G₁ G₂ g d₁ d₂ hw₁ hv₁ hw₂ hv₂ hg hF hB
  have pi0 := Real.pi_pos
  have ft : fullTurn = 2 * π := rfl
  rw [ft] at h
  rcases le_total π (w₀ - v₀) with h1 | h1
  · refine core (t := v₀ + π / 2) .left ?_ ?_ ⟨by linarith, by linarith⟩ (show π / 2 ≤ _ by linarith) hg d₁ d₂ hw₁ hv₁ hw₂ hv₂ hF hB
    · rw [add_sub_cancel_left, Real.cos_pi_div_two]
    · rw [← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [h.2])
  · refine core (t := v₀ + 3 * π / 2) .right ?_ ?_ ⟨by linarith, by linarith⟩ (show π / 2 ≤ _ by linarith) hg d₁ d₂ hw₁ hv₁ hw₂ hv₂ hF hB
    · exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    · exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [h.1])

end IGBlueprint.Lib.N34_5Fin.Pin
