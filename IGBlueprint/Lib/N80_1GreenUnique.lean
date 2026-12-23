import Mathlib

/-! A symmetric function on the disk which is harmonic in each variable, vanishes on the diagonal and tends to 0 on one arc of
the circle is 0. This pins a Green function which is only asked to vanish on a part of the boundary (chapter 80: no condition
at infinity). -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory Set Filter Metric Complex InnerProductSpace
open scoped Topology Real ComplexConjugate

namespace IGBlueprint.Lib.N80GreenUnique

/-- The Herglotz kernel with the point of the circle first. -/
noncomputable def kern (s w : ℂ) : ℂ := (s + w) / (s - w)

theorem conj_kern (s w : ℂ) : conj (kern s w) = kern (conj s) (conj w) := by
  simp [kern, map_div₀, map_add, map_sub]

/-- A harmonic function which has its maximum at the centre of a disk is constant on it. -/
theorem eq_of_le_centre {u : ℂ → ℝ} {x : ℂ} {r : ℝ} (hu : HarmonicOnNhd u (ball x r))
    (hmax : ∀ y ∈ ball x r, u y ≤ u x) : ∀ y ∈ ball x r, u y = u x := by
  intro y hy
  have hr : 0 < r := pos_of_mem_ball hy
  obtain ⟨G, hG, hre⟩ := hu.exists_analyticOnNhd_ball_re_eq
  have hx : x ∈ ball x r := mem_ball_self hr
  have hd : DifferentiableOn ℂ (fun z => Complex.exp (G z)) (ball x r) :=
    hG.differentiableOn.cexp
  have hm : IsMaxOn (norm ∘ fun z => Complex.exp (G z)) (ball x r) x := by
    intro z hz
    change ‖Complex.exp (G z)‖ ≤ ‖Complex.exp (G x)‖
    simp only [Complex.norm_exp]
    rw [show (G z).re = u z from hre hz, show (G x).re = u x from hre hx]
    exact Real.exp_le_exp.2 (hmax z hz)
  have h := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn (convex_ball x r).isPreconnected isOpen_ball hd hx hm hy
  simp only [Function.comp_apply, Function.const_apply, Complex.norm_exp] at h
  rw [show (G y).re = u y from hre hy, show (G x).re = u x from hre hx] at h
  exact Real.exp_injective h

/-- Maximum principle with boundary values taken from inside. -/
theorem le_zero_of_boundary {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D) (hb : Bornology.IsBounded D)
    {d : ℂ → ℝ} (hd : HarmonicOnNhd d D) (h0 : ∀ x ∈ frontier D, Tendsto d (𝓝[D] x) (𝓝 0)) :
    ∀ x ∈ D, d x ≤ 0 := by
  classical
  intro x1 hx1
  by_contra hpos
  push Not at hpos
  set f : ℂ → ℝ := D.indicator d with hf
  have hfD : ∀ x ∈ D, f x = d x := fun x hx => indicator_of_mem hx d
  have hfn : ∀ x ∉ D, f x = 0 := fun x hx => indicator_of_notMem hx d
  have hcont : ContinuousOn f (closure D) := by
    intro x hx
    by_cases hxD : x ∈ D
    · have h1 : d =ᶠ[𝓝 x] f := by
        filter_upwards [hD.mem_nhds hxD] with y hy using (hfD y hy).symm
      exact ((hd x hxD).1.continuousAt.congr h1).continuousWithinAt
    · have hfr : x ∈ frontier D := ⟨hx, by rwa [hD.interior_eq]⟩
      have h1 := h0 x hfr
      rw [ContinuousWithinAt, hfn x hxD, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, h2⟩ := Metric.tendsto_nhdsWithin_nhds.1 h1 ε hε
      refine ⟨δ, hδ, fun y _ hy => ?_⟩
      by_cases hyD : y ∈ D
      · rw [hfD y hyD]
        exact h2 hyD hy
      · rw [hfn y hyD]
        simpa using hε
  have hK : IsCompact (closure D) := hb.isCompact_closure
  obtain ⟨x0, hx0, hmax⟩ := hK.exists_isMaxOn ⟨x1, subset_closure hx1⟩ hcont
  set M := f x0 with hM
  have hMpos : 0 < M := by
    have h1 : f x1 ≤ M := hmax (subset_closure hx1)
    rw [hfD x1 hx1] at h1
    linarith
  have hx0D : x0 ∈ D := by
    by_contra h
    rw [hM, hfn x0 h] at hMpos
    exact lt_irrefl _ hMpos
  have hle : ∀ y ∈ D, d y ≤ M := fun y hy => by
    rw [← hfD y hy]
    exact hmax (subset_closure hy)
  have hopen : IsOpen {y | y ∈ D ∧ d y = M} := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hy, hyM⟩
    obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.1 hD y hy
    refine mem_of_superset (ball_mem_nhds y he) fun z hz => ⟨hsub hz, ?_⟩
    have h1 := eq_of_le_centre (u := d) (x := y) (r := e) (hd.mono hsub) (fun w hw => by
      rw [hyM]
      exact hle w (hsub hw)) z hz
    rw [h1, hyM]
  have hsubD : D ⊆ {y | y ∈ D ∧ d y = M} := by
    refine hc.subset_of_closure_inter_subset hopen ⟨x0, hx0D, hx0D, by rw [← hfD x0 hx0D]⟩ ?_
    rintro y ⟨hy, hyD⟩
    refine ⟨hyD, ?_⟩
    have h1 : d y ∈ closure ({M} : Set ℝ) := by
      refine ContinuousWithinAt.mem_closure (hd y hyD).1.continuousAt.continuousWithinAt hy ?_
      intro z hz
      exact hz.2
    simpa using h1
  have hne : (frontier D).Nonempty := by
    refine nonempty_frontier_iff.2 ⟨⟨x1, hx1⟩, fun h => ?_⟩
    rw [h] at hb
    exact NormedSpace.unbounded_univ ℂ ℂ hb
  obtain ⟨y, hy⟩ := hne
  have h1 := h0 y hy
  have hne' : (𝓝[D] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy.1
  have h2 : Tendsto d (𝓝[D] y) (𝓝 M) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hsubD hz).2.symm
  have h3 := tendsto_nhds_unique h1 h2
  linarith

theorem eq_zero_of_boundary {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D) (hb : Bornology.IsBounded D)
    {d : ℂ → ℝ} (hd : HarmonicOnNhd d D) (h0 : ∀ x ∈ frontier D, Tendsto d (𝓝[D] x) (𝓝 0)) :
    ∀ x ∈ D, d x = 0 := by
  intro x hx
  refine le_antisymm (le_zero_of_boundary hD hc hb hd h0 x hx) ?_
  have h := le_zero_of_boundary hD hc hb (d := -d) hd.neg (fun y hy => by
    have h1 := (h0 y hy).neg
    rw [neg_zero] at h1
    exact h1) x hx
  simpa using h

/-- Poisson formula for a harmonic function on a closed disk. -/
theorem poisson_rep {u : ℂ → ℝ} {c z : ℂ} {r : ℝ} (hu : HarmonicOnNhd u (closedBall c r)) (hz : z ∈ ball c r) :
    u z = (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, (kern (circleMap 0 r t) (z - c)).re * u (circleMap c r t) := by
  have h := hu.circleAverage_re_herglotzRieszKernel_smul hz
  rw [Real.circleAverage_def, smul_eq_mul] at h
  rw [← h]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp [herglotzRieszKernel_def, kern, circleMap_sub_center]

theorem re_kern {s w : ℂ} : (kern s w).re = (‖s‖ ^ 2 - ‖w‖ ^ 2) / ‖s - w‖ ^ 2 := by
  have h := congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := w)) s
  simp only [Function.comp_apply, poissonKernel_def, herglotzRieszKernel_def, sub_zero] at h
  exact h.symm

/-- The Poisson integral of continuous data on a circle. -/
noncomputable def poissonInt (ρ : ℝ) (g : ℂ → ℝ) (w : ℂ) : ℝ :=
  (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, (kern (circleMap 0 ρ t) w).re * g (circleMap 0 ρ t)

theorem circle_ne {ρ t : ℝ} {w : ℂ} (hw : ‖w‖ < ρ) : circleMap 0 ρ t - w ≠ 0 := by
  intro h
  have h1 : circleMap 0 ρ t = w := sub_eq_zero.1 h
  have h2 : ‖circleMap 0 ρ t‖ = ‖w‖ := by rw [h1]
  rw [norm_circleMap_zero] at h2
  have h3 : ρ ≤ |ρ| := le_abs_self ρ
  linarith

theorem cont_kern {ρ : ℝ} {w : ℂ} (hw : ‖w‖ < ρ) : Continuous fun t => kern (circleMap 0 ρ t) w := by
  unfold kern
  exact ((continuous_circleMap 0 ρ).add continuous_const).div ((continuous_circleMap 0 ρ).sub continuous_const)
    (fun t => circle_ne hw)

theorem poissonInt_harmonic {ρ : ℝ} (hρ : 0 < ρ) {g : ℂ → ℝ} (hg : ContinuousOn g (sphere 0 ρ)) :
    HarmonicOnNhd (poissonInt ρ g) (ball 0 ρ) := by
  set f : ℂ → ℂ := fun z => (g z : ℂ) with hf
  set Φ : ℂ → ℂ := fun w => Real.circleAverage (fun ζ => herglotzRieszKernel 0 w ζ • f ζ) 0 ρ with hΦ
  have hfc : CircleIntegrable f 0 ρ :=
    (continuous_ofReal.comp_continuousOn hg).circleIntegrable hρ.le
  have hgc : Continuous fun t => g (circleMap 0 ρ t) :=
    hg.comp_continuous (continuous_circleMap 0 ρ) (fun t => circleMap_mem_sphere 0 hρ.le t)
  have han : AnalyticOnNhd ℂ Φ (ball 0 ρ) := by
    refine (analyticOnNhd_circleAverage_herglotzRieszKernel_smul hfc).mono fun w hw => ?_
    rw [mem_compl_iff, mem_sphere_zero_iff_norm, abs_of_pos hρ]
    rw [mem_ball_zero_iff] at hw
    exact hw.ne
  have heq : ∀ w ∈ ball (0 : ℂ) ρ, (Φ w).re = poissonInt ρ g w := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    have hker : ∀ t, herglotzRieszKernel 0 w (circleMap 0 ρ t) = kern (circleMap 0 ρ t) w := fun t => by
      simp [herglotzRieszKernel_def, kern]
    have hi : IntervalIntegrable (fun t => kern (circleMap 0 ρ t) w * (g (circleMap 0 ρ t) : ℂ)) volume 0 (2 * π) :=
      ((cont_kern hw).mul (continuous_ofReal.comp hgc)).intervalIntegrable _ _
    have h1 : Φ w = ((2 * π)⁻¹ : ℝ) * ∫ t in (0 : ℝ)..2 * π, kern (circleMap 0 ρ t) w * (g (circleMap 0 ρ t) : ℂ) := by
      rw [hΦ]
      simp only [Real.circleAverage_def, hker, smul_eq_mul, hf, Complex.real_smul]
    have h2 := reCLM.intervalIntegral_comp_comm hi
    simp only [reCLM_apply] at h2
    rw [h1, re_ofReal_mul, ← h2, poissonInt]
    congr 1
    exact intervalIntegral.integral_congr fun t _ => by simp [Complex.mul_re]
  intro w hw
  have h1 := (han w hw).harmonicAt_re
  refine (harmonicAt_congr_nhds ?_).1 h1
  filter_upwards [isOpen_ball.mem_nhds hw] with y hy using heq y hy

theorem poissonInt_tendsto {ρ : ℝ} (hρ : 0 < ρ) {g : ℂ → ℝ} (hg : ContinuousOn g (sphere 0 ρ)) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) ρ) : Tendsto (poissonInt ρ g) (𝓝[ball 0 ρ] ζ) (𝓝 (g ζ)) := by
  have hgc : Continuous fun t => g (circleMap 0 ρ t) :=
    hg.comp_continuous (continuous_circleMap 0 ρ) (fun t => circleMap_mem_sphere 0 hρ.le t)
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_bound_of_continuousOn hg
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM ζ hζ)
  have hπ : (0 : ℝ) < 2 * π := by positivity
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousOn_iff.1 hg ζ hζ (ε / 2) (by positivity)
  set C : ℝ := 2 * M / (δ / 2) ^ 2 with hC
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have h2 : ∀ᶠ w in 𝓝 ζ, C * (ρ ^ 2 - ‖w‖ ^ 2) < ε / 2 := by
    have h3 : Tendsto (fun w : ℂ => C * (ρ ^ 2 - ‖w‖ ^ 2)) (𝓝 ζ) (𝓝 (C * (ρ ^ 2 - ‖ζ‖ ^ 2))) :=
      (continuous_const.mul (continuous_const.sub (continuous_norm.pow 2))).tendsto ζ
    rw [mem_sphere_zero_iff_norm] at hζ
    rw [hζ, sub_self, mul_zero] at h3
    exact h3.eventually_lt_const (by positivity)
  obtain ⟨δ2, hδ2, h3⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨min (δ / 2) δ2, lt_min (by positivity) hδ2, fun w hw hwζ => ?_⟩
  have hw' : ‖w‖ < ρ := mem_ball_zero_iff.1 hw
  have hwδ : dist w ζ < δ / 2 := lt_of_lt_of_le hwζ (min_le_left _ _)
  have hsm : C * (ρ ^ 2 - ‖w‖ ^ 2) < ε / 2 := h3 (lt_of_lt_of_le hwζ (min_le_right _ _))
  have hgap : 0 ≤ ρ ^ 2 - ‖w‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg w) hw'.le 2
    linarith
  set P : ℝ → ℝ := fun t => (kern (circleMap 0 ρ t) w).re with hP
  have hPc : Continuous P := continuous_re.comp (cont_kern hw')
  have hPv : ∀ t, P t = (ρ ^ 2 - ‖w‖ ^ 2) / ‖circleMap 0 ρ t - w‖ ^ 2 := fun t => by
    rw [hP]
    simp only [re_kern, norm_circleMap_zero, sq_abs]
  have hP0 : ∀ t, 0 ≤ P t := fun t => by
    rw [hPv]
    exact div_nonneg hgap (sq_nonneg _)
  have hone : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, P t = 1 := by
    have h := poisson_rep (u := fun _ => (1 : ℝ)) (c := 0) (z := w) (r := ρ)
      (fun x _ => harmonicAt_const _) hw
    simp only [sub_zero, mul_one] at h
    exact h.symm
  have hdiff : poissonInt ρ g w - g ζ =
      (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, P t * (g (circleMap 0 ρ t) - g ζ) := by
    have e1 : (∫ t in (0 : ℝ)..2 * π, P t * (g (circleMap 0 ρ t) - g ζ)) =
        (∫ t in (0 : ℝ)..2 * π, P t * g (circleMap 0 ρ t)) - (∫ t in (0 : ℝ)..2 * π, P t) * g ζ := by
      rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub]
      · exact intervalIntegral.integral_congr fun t _ => by ring
      · exact (hPc.mul hgc).intervalIntegrable _ _
      · exact (hPc.mul continuous_const).intervalIntegrable _ _
    rw [e1, mul_sub, ← mul_assoc, hone, one_mul]
    rfl
  have hpt : ∀ t, |P t * (g (circleMap 0 ρ t) - g ζ)| ≤ ε / 2 * P t + C * (ρ ^ 2 - ‖w‖ ^ 2) := by
    intro t
    have hs : circleMap 0 ρ t ∈ sphere (0 : ℂ) ρ := circleMap_mem_sphere 0 hρ.le t
    rw [abs_mul, abs_of_nonneg (hP0 t)]
    by_cases hn : dist (circleMap 0 ρ t) ζ < δ
    · have h4 := h1 _ hs hn
      rw [Real.dist_eq] at h4
      have h5 := mul_le_mul_of_nonneg_left h4.le (hP0 t)
      have h6 := mul_nonneg hC0 hgap
      linarith
    · have h4 : δ / 2 ≤ ‖circleMap 0 ρ t - w‖ := by
        have h5 := dist_triangle (circleMap 0 ρ t) w ζ
        have h6 : dist (circleMap 0 ρ t) w = ‖circleMap 0 ρ t - w‖ := dist_eq_norm _ _
        push Not at hn
        linarith
      have h5 : P t ≤ (ρ ^ 2 - ‖w‖ ^ 2) / (δ / 2) ^ 2 := by
        rw [hPv]
        exact div_le_div_of_nonneg_left hgap (by positivity) (pow_le_pow_left₀ (by positivity) h4 2)
      have h6 : |g (circleMap 0 ρ t) - g ζ| ≤ 2 * M := by
        have a := hM _ hs
        have b := hM _ hζ
        rw [Real.norm_eq_abs] at a b
        calc |g (circleMap 0 ρ t) - g ζ| ≤ |g (circleMap 0 ρ t)| + |g ζ| := abs_sub _ _
          _ ≤ 2 * M := by linarith
      have h7 := mul_le_mul h5 h6 (abs_nonneg _) (div_nonneg hgap (by positivity))
      have h8 : (ρ ^ 2 - ‖w‖ ^ 2) / (δ / 2) ^ 2 * (2 * M) = C * (ρ ^ 2 - ‖w‖ ^ 2) := by
        rw [hC]; ring
      have h9 := mul_nonneg (by positivity : (0 : ℝ) ≤ ε / 2) (hP0 t)
      linarith
  have hbound : |∫ t in (0 : ℝ)..2 * π, P t * (g (circleMap 0 ρ t) - g ζ)| ≤
      ∫ t in (0 : ℝ)..2 * π, (ε / 2 * P t + C * (ρ ^ 2 - ‖w‖ ^ 2)) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hπ.le).trans ?_
    refine intervalIntegral.integral_mono_on hπ.le ?_ ?_ (fun t _ => hpt t)
    · exact ((hPc.mul (hgc.sub continuous_const)).abs).intervalIntegrable _ _
    · exact ((continuous_const.mul hPc).add continuous_const).intervalIntegrable _ _
  have hint : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, (ε / 2 * P t + C * (ρ ^ 2 - ‖w‖ ^ 2)) =
      ε / 2 + C * (ρ ^ 2 - ‖w‖ ^ 2) := by
    rw [intervalIntegral.integral_add ((continuous_const.fun_mul hPc).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    have h4 : (2 * π)⁻¹ * (ε / 2 * ∫ t in (0 : ℝ)..2 * π, P t) = ε / 2 := by
      rw [mul_left_comm, hone, mul_one]
    rw [mul_add, h4, sub_zero, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hπ.ne', one_mul]
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (inv_pos.2 hπ)]
  have h4 := mul_le_mul_of_nonneg_left hbound (inv_pos.2 hπ).le
  rw [hint] at h4
  linarith

/-- The odd extension across the real axis. -/
noncomputable def oddExt (u : ℂ → ℝ) (w : ℂ) : ℝ :=
  if 0 < w.im then u w else if w.im < 0 then -u (conj w) else 0

theorem oddExt_conj (u : ℂ → ℝ) (w : ℂ) : oddExt u (conj w) = -oddExt u w := by
  unfold oddExt
  rcases lt_trichotomy w.im 0 with h | h | h
  · have h1 : 0 < (conj w).im := by simpa using h
    rw [if_pos h1, if_neg (not_lt.2 h.le), if_pos h, neg_neg]
  · have h1 : (conj w).im = 0 := by simpa using h
    rw [if_neg (by rw [h1]; exact lt_irrefl _), if_neg (by rw [h1]; exact lt_irrefl _),
      if_neg (by rw [h]; exact lt_irrefl _), if_neg (by rw [h]; exact lt_irrefl _), neg_zero]
  · have h1 : (conj w).im < 0 := by simpa using h
    rw [if_neg (not_lt.2 h1.le), if_pos h1, if_pos h, Complex.conj_conj]

theorem oddExt_real (u : ℂ → ℝ) {w : ℂ} (h : w.im = 0) : oddExt u w = 0 := by
  unfold oddExt
  rw [if_neg (by rw [h]; exact lt_irrefl _), if_neg (by rw [h]; exact lt_irrefl _)]

/-- The upper half of a disk at the origin. -/
def half (R : ℝ) : Set ℂ := {w | ‖w‖ < R ∧ 0 < w.im}

theorem isOpen_half (R : ℝ) : IsOpen (half R) :=
  (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const continuous_im)

theorem convex_half (R : ℝ) : Convex ℝ (half R) := by
  have h : half R = ball 0 R ∩ {w : ℂ | 0 < w.im} := by
    ext w
    simp [half, mem_ball_zero_iff]
  rw [h]
  exact (convex_ball _ _).inter (convex_halfSpace_im_gt 0)

/-- Schwarz reflection for harmonic functions. -/
theorem oddExt_harmonic {u : ℂ → ℝ} {R : ℝ} (hu : HarmonicOnNhd u (half R))
    (h0 : ∀ x : ℝ, |x| < R → Tendsto u (𝓝[half R] (x : ℂ)) (𝓝 0)) :
    HarmonicOnNhd (oddExt u) (ball 0 R) := by
  have hup : ∀ w ∈ half R, oddExt u =ᶠ[𝓝 w] u := fun w hw => by
    filter_upwards [(isOpen_half R).mem_nhds hw] with y hy
    exact if_pos hy.2
  have hcont : ∀ w ∈ ball (0 : ℂ) R, ContinuousAt (oddExt u) w := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    rcases lt_trichotomy w.im 0 with h | h | h
    · have hc : conj w ∈ half R := ⟨by simpa using hw, by simpa using h⟩
      have h1 : ContinuousAt (fun y => -u (conj y)) w :=
        (ContinuousAt.comp (g := u) (f := fun y : ℂ => conj y) (hu _ hc).1.continuousAt
          continuous_conj.continuousAt).neg
      refine h1.congr ?_
      have h2 : ∀ᶠ y in 𝓝 w, y.im < 0 := continuous_im.continuousAt.eventually_lt_const h
      filter_upwards [h2] with y hy
      unfold oddExt
      rw [if_neg (not_lt.2 hy.le), if_pos hy]
    · have hwx : (w.re : ℂ) = w := Complex.ext (by simp) (by simp [h])
      have hx : |w.re| < R := lt_of_le_of_lt (abs_re_le_norm w) hw
      have h1 := h0 w.re hx
      rw [hwx] at h1
      rw [ContinuousAt, oddExt_real u h, Metric.tendsto_nhds_nhds]
      intro ε hε
      obtain ⟨δ, hδ, h2⟩ := Metric.tendsto_nhdsWithin_nhds.1 h1 ε hε
      refine ⟨min δ (R - ‖w‖), lt_min hδ (by linarith), fun y hy => ?_⟩
      have hyδ : dist y w < δ := lt_of_lt_of_le hy (min_le_left _ _)
      have hyR : ‖y‖ < R := by
        have a := lt_of_lt_of_le hy (min_le_right _ _)
        rw [dist_eq_norm] at a
        have b := norm_le_insert' y w
        linarith
      unfold oddExt
      split_ifs with a b
      · exact h2 ⟨hyR, a⟩ hyδ
      · have hc : conj y ∈ half R := ⟨by simpa using hyR, by simpa using b⟩
        have hd : dist (conj y) w < δ := by
          have e : conj w = w := Complex.conj_eq_iff_im.2 h
          rw [← e, Complex.dist_conj_conj]
          exact hyδ
        have h3 := h2 hc hd
        rw [dist_zero_right] at h3 ⊢
        rwa [norm_neg]
      · simpa using hε
    · have hc : w ∈ half R := ⟨hw, h⟩
      exact (hu w hc).1.continuousAt.congr (hup w hc).symm
  intro w0 hw0
  have hw0' : ‖w0‖ < R := mem_ball_zero_iff.1 hw0
  obtain ⟨ρ, h1ρ, h2ρ⟩ := exists_between hw0'
  have hρ : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) h1ρ
  set g := oddExt u with hg
  have hgs : ContinuousOn g (sphere 0 ρ) := fun y hy =>
    (hcont y (by rw [mem_ball_zero_iff]; rw [mem_sphere_zero_iff_norm] at hy; linarith)).continuousWithinAt
  set P := poissonInt ρ g with hP
  have hPh : HarmonicOnNhd P (ball 0 ρ) := poissonInt_harmonic hρ hgs
  have hPodd : ∀ w, P (conj w) = -P w := by
    intro w
    have key : ∀ t : ℝ, (kern (circleMap 0 ρ (2 * π - t)) (conj w)).re * g (circleMap 0 ρ (2 * π - t)) =
        -((kern (circleMap 0 ρ t) w).re * g (circleMap 0 ρ t)) := by
      intro t
      have e : circleMap 0 ρ (2 * π - t) = conj (circleMap 0 ρ t) := by
        rw [sub_eq_neg_add, periodic_circleMap 0 ρ (-t)]
        simp [circleMap, ← Complex.exp_conj, Complex.conj_ofReal]
      rw [e, ← conj_kern, conj_re, hg, oddExt_conj, mul_neg]
    have h := intervalIntegral.integral_comp_sub_left
      (fun t => (kern (circleMap 0 ρ t) (conj w)).re * g (circleMap 0 ρ t)) (a := 0) (b := 2 * π) (2 * π)
    rw [sub_self, sub_zero] at h
    rw [hP]
    unfold poissonInt
    rw [← h, ← mul_neg, ← intervalIntegral.integral_neg]
    congr 1
    exact intervalIntegral.integral_congr fun t _ => key t
  have hPreal : ∀ w : ℂ, w.im = 0 → P w = 0 := by
    intro w hw
    have e : conj w = w := Complex.conj_eq_iff_im.2 hw
    have h := hPodd w
    rw [e] at h
    linarith
  set D := half ρ with hD
  have hDb : D ⊆ ball 0 ρ := fun y hy => mem_ball_zero_iff.2 hy.1
  have hDR : D ⊆ half R := fun y hy => ⟨hy.1.trans h2ρ, hy.2⟩
  have hgD : HarmonicOnNhd g D := fun y hy =>
    (harmonicAt_congr_nhds (hup y (hDR hy))).2 (hu y (hDR hy))
  have hzero : ∀ y ∈ D, (g - P) y = 0 := by
    refine eq_zero_of_boundary (isOpen_half ρ) (convex_half ρ).isPreconnected
      (Metric.isBounded_ball.subset hDb) (hgD.sub (hPh.mono hDb)) fun x hx => ?_
    have hxc : ‖x‖ ≤ ρ := by
      have h := closure_mono hDb hx.1
      rw [closure_ball _ hρ.ne', mem_closedBall_zero_iff] at h
      exact h
    have hgx : Tendsto g (𝓝[D] x) (𝓝 (g x)) :=
      (hcont x (mem_ball_zero_iff.2 (lt_of_le_of_lt hxc h2ρ))).continuousWithinAt
    have hPx : Tendsto P (𝓝[D] x) (𝓝 (g x)) := by
      rcases hxc.lt_or_eq with h | h
      · have him : x.im = 0 := by
          have h1 : 0 ≤ x.im := by
            have := closure_mono (s := D) (t := {y : ℂ | 0 ≤ y.im}) (fun y hy => hy.2.le) hx.1
            rwa [(isClosed_le continuous_const continuous_im).closure_eq] at this
          rcases h1.lt_or_eq with h2 | h2
          · exact absurd (show x ∈ interior D from by
              rw [(isOpen_half ρ).interior_eq]; exact ⟨h, h2⟩) hx.2
          · exact h2.symm
        have h1 : Tendsto P (𝓝[D] x) (𝓝 (P x)) :=
          (hPh x (mem_ball_zero_iff.2 h)).1.continuousAt.continuousWithinAt
        rwa [hPreal x him, ← oddExt_real u him] at h1
      · exact (poissonInt_tendsto hρ hgs (mem_sphere_zero_iff_norm.2 h)).mono_left (nhdsWithin_mono _ hDb)
    have h := hgx.sub hPx
    rwa [sub_self] at h
  have heq : ∀ y ∈ ball (0 : ℂ) ρ, g y = P y := by
    intro y hy
    rw [mem_ball_zero_iff] at hy
    rcases lt_trichotomy y.im 0 with h | h | h
    · have hc : conj y ∈ D := ⟨by simpa using hy, by simpa using h⟩
      have h1 := hzero _ hc
      rw [Pi.sub_apply, hg, oddExt_conj, hPodd, ← hg] at h1
      linarith
    · rw [hPreal y h, hg, oddExt_real u h]
    · have h1 := hzero y ⟨hy, h⟩
      rw [Pi.sub_apply] at h1
      linarith
  have hw0ρ : w0 ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.2 h1ρ
  refine (harmonicAt_congr_nhds ?_).2 (hPh w0 hw0ρ)
  filter_upwards [isOpen_ball.mem_nhds hw0ρ] with y hy using heq y hy

/-! ### Identity theorems -/

theorem zero_of_real {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball 0 r))
    (h0 : ∀ x : ℝ, |x| < r → f x = 0) : ∀ z ∈ ball (0 : ℂ) r, f z = 0 := by
  have han := hf.analyticOnNhd isOpen_ball
  have h1 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := continuous_ofReal.tendsto (0 : ℝ)
      rw [ofReal_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  have h2 : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 := by
    refine h1.frequently (Eventually.frequently ?_)
    have h3 : ∀ᶠ x in 𝓝 (0 : ℝ), |x| < r :=
      (continuous_abs.tendsto (0 : ℝ)).eventually_lt_const (by simpa using hr)
    exact (h3.filter_mono nhdsWithin_le_nhds).mono fun x hx => h0 x hx
  intro z hz
  exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball 0 r).isPreconnected
    (mem_ball_self hr) h2 hz

theorem zero_near {f : ℂ → ℂ} {r s : ℝ} {c : ℂ} (hf : DifferentiableOn ℂ f (ball 0 r)) (hs : 0 < s)
    (hsub : ball c s ⊆ ball 0 r) (h0 : ∀ z ∈ ball c s, f z = 0) : ∀ z ∈ ball (0 : ℂ) r, f z = 0 := by
  have han := hf.analyticOnNhd isOpen_ball
  have hc : c ∈ ball (0 : ℂ) r := hsub (mem_ball_self hs)
  have h1 : f =ᶠ[𝓝 c] 0 := by
    filter_upwards [ball_mem_nhds c hs] with z hz using h0 z hz
  intro z hz
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 r).isPreconnected hc h1 hz

theorem slice_left {G : ℂ → ℂ → ℂ} {S T : Set ℂ} (hG : DifferentiableOn ℂ (Function.uncurry G) (S ×ˢ T)) {b : ℂ}
    (hb : b ∈ T) : DifferentiableOn ℂ (fun a => G a b) S :=
  hG.comp (differentiableOn_id.prodMk (differentiableOn_const b)) fun a ha => ⟨ha, hb⟩

theorem slice_right {G : ℂ → ℂ → ℂ} {S T : Set ℂ} (hG : DifferentiableOn ℂ (Function.uncurry G) (S ×ˢ T)) {a : ℂ}
    (ha : a ∈ S) : DifferentiableOn ℂ (fun b => G a b) T :=
  hG.comp ((differentiableOn_const a).prodMk differentiableOn_id) fun b hb => ⟨ha, hb⟩

/-- A holomorphic function of two variables which vanishes on the points `(z, conj z)` vanishes. -/
theorem zero_of_conj {G : ℂ → ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hG : DifferentiableOn ℂ (Function.uncurry G) (ball 0 r ×ˢ ball 0 r))
    (h0 : ∀ z ∈ ball (0 : ℂ) r, G z (conj z) = 0) : ∀ a ∈ ball (0 : ℂ) r, ∀ b ∈ ball (0 : ℂ) r, G a b = 0 := by
  have hr2 : 0 < r / 2 := by positivity
  have mem : ∀ s t : ℂ, ‖s‖ < r / 2 → ‖t‖ < r / 2 → s + I * t ∈ ball (0 : ℂ) r ∧ s - I * t ∈ ball (0 : ℂ) r := by
    intro s t hs ht
    have e : ‖I * t‖ = ‖t‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    constructor <;> rw [mem_ball_zero_iff]
    · exact lt_of_le_of_lt (norm_add_le _ _) (by rw [e]; linarith)
    · exact lt_of_le_of_lt (norm_sub_le _ _) (by rw [e]; linarith)
  set H : ℂ → ℂ → ℂ := fun s t => G (s + I * t) (s - I * t) with hH
  have hHd : DifferentiableOn ℂ (Function.uncurry H) (ball 0 (r / 2) ×ˢ ball 0 (r / 2)) := by
    have hm : DifferentiableOn ℂ (fun p : ℂ × ℂ => (p.1 + I * p.2, p.1 - I * p.2))
        (ball 0 (r / 2) ×ˢ ball 0 (r / 2)) :=
      ((differentiable_fst.add (differentiable_snd.const_mul I)).prodMk
        (differentiable_fst.sub (differentiable_snd.const_mul I))).differentiableOn
    exact hG.comp hm fun p hp => mem p.1 p.2 (mem_ball_zero_iff.1 hp.1) (mem_ball_zero_iff.1 hp.2)
  have h1 : ∀ t : ℝ, |t| < r / 2 → ∀ s ∈ ball (0 : ℂ) (r / 2), H s t = 0 := by
    intro t ht
    have htm : (t : ℂ) ∈ ball (0 : ℂ) (r / 2) := by
      rw [mem_ball_zero_iff, Complex.norm_real]; exact ht
    refine zero_of_real hr2 (slice_left hHd htm) fun x hx => ?_
    have e : (x : ℂ) - I * t = conj ((x : ℂ) + I * t) := by
      rw [map_add, map_mul, conj_I, conj_ofReal, conj_ofReal]; ring
    have hm := (mem x t (by rw [Complex.norm_real]; exact hx) (by rw [Complex.norm_real]; exact ht)).1
    simp only [hH]
    rw [e]
    exact h0 _ hm
  have h2 : ∀ s ∈ ball (0 : ℂ) (r / 2), ∀ t ∈ ball (0 : ℂ) (r / 2), H s t = 0 := by
    intro s hs
    exact zero_of_real hr2 (slice_right hHd hs) fun t ht => h1 t ht s hs
  have h3 : ∀ a ∈ ball (0 : ℂ) (r / 2), ∀ b ∈ ball (0 : ℂ) (r / 2), G a b = 0 := by
    intro a ha b hb
    rw [mem_ball_zero_iff] at ha hb
    have hs : (a + b) / 2 ∈ ball (0 : ℂ) (r / 2) := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_two]
      have := norm_add_le a b
      linarith
    have ht : (a - b) / (2 * I) ∈ ball (0 : ℂ) (r / 2) := by
      rw [mem_ball_zero_iff, norm_div, norm_mul, Complex.norm_two, Complex.norm_I, mul_one]
      have := norm_sub_le a b
      linarith
    have h := h2 _ hs _ ht
    have e1 : (a + b) / 2 + I * ((a - b) / (2 * I)) = a := by
      field_simp
      ring
    have e2 : (a + b) / 2 - I * ((a - b) / (2 * I)) = b := by
      field_simp
      ring
    simpa only [hH, e1, e2] using h
  have hsub : ball (0 : ℂ) (r / 2) ⊆ ball 0 r := ball_subset_ball (by linarith)
  have h4 : ∀ b ∈ ball (0 : ℂ) (r / 2), ∀ a ∈ ball (0 : ℂ) r, G a b = 0 := fun b hb =>
    zero_near (slice_left hG (hsub hb)) hr2 hsub fun a ha => h3 a ha b hb
  intro a ha
  exact zero_near (slice_right hG ha) hr2 hsub fun b hb => h4 b hb a ha

/-! ### The double Poisson integral -/

noncomputable def arc : Measure ℝ := volume.restrict (Ioc 0 (2 * π))

instance : IsFiniteMeasure arc := by
  unfold arc
  exact ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩

theorem integral_arc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ t in (0 : ℝ)..2 * π, f t = ∫ t, f t ∂arc := by
  rw [intervalIntegral.integral_of_le (by positivity)]
  rfl

noncomputable def J (κ : ℝ → ℝ → ℝ) (α β : ℝ → ℂ) (a b : ℂ) : ℂ :=
  ∫ p : ℝ × ℝ, kern (α p.1) a * kern (β p.2) b * (κ p.1 p.2 : ℂ) ∂(arc.prod arc)

theorem J_conj (κ : ℝ → ℝ → ℝ) (α β : ℝ → ℂ) (a b : ℂ) :
    J κ (fun t => conj (α t)) (fun t => conj (β t)) a b = conj (J κ α β (conj a) (conj b)) := by
  unfold J
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [map_mul, conj_kern, Complex.conj_conj, conj_ofReal]

section
variable {κ : ℝ → ℝ → ℝ} {N : ℝ} {α β : ℝ → ℂ} {r ρ : ℝ}

theorem kern_bound {s a : ℂ} {r r1 : ℝ} (hs : ‖s‖ = r) (ha : ‖a‖ ≤ r1) (h : r1 < r) :
    s - a ≠ 0 ∧ ‖kern s a‖ ≤ (r + r1) / (r - r1) ∧ ‖2 * s / (s - a) ^ 2‖ ≤ 2 * r / (r - r1) ^ 2 := by
  have h1 : r - r1 ≤ ‖s - a‖ := by
    have := norm_sub_norm_le s a
    linarith
  have h2 : 0 < r - r1 := by linarith
  have hne : s - a ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le h2 h1)
  have hr1 : 0 ≤ r1 := le_trans (norm_nonneg _) ha
  refine ⟨hne, ?_, ?_⟩
  · unfold kern
    rw [norm_div]
    exact div_le_div₀ (by linarith) (le_trans (norm_add_le _ _) (by linarith)) h2 h1
  · rw [norm_div, norm_mul, norm_pow, Complex.norm_two, hs]
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) (pow_le_pow_left₀ h2.le h1 2)

theorem hasDerivAt_kern {s a : ℂ} (h : s - a ≠ 0) : HasDerivAt (kern s) (2 * s / (s - a) ^ 2) a := by
  have h3 := ((hasDerivAt_id' a).const_add s).div ((hasDerivAt_id' a).const_sub s) h
  have e : 2 * s / (s - a) ^ 2 = (1 * (s - a) - (s + a) * -1) / (s - a) ^ 2 := by
    congr 1
    ring
  rw [e]
  exact h3

theorem J_diff (hκ : Measurable (Function.uncurry κ)) (hN : ∀ τ t, |κ τ t| ≤ N) (hα : Continuous α)
    (hβ : Continuous β) (hαn : ∀ t, ‖α t‖ = r) (hβn : ∀ t, ‖β t‖ = ρ) :
    DifferentiableOn ℂ (Function.uncurry (J κ α β)) (ball 0 r ×ˢ ball 0 ρ) := by
  rintro ⟨a0, b0⟩ ⟨ha0, hb0⟩
  rw [mem_ball_zero_iff] at ha0 hb0
  obtain ⟨r1, har, hr1⟩ := exists_between ha0
  obtain ⟨ρ1, hbr, hρ1⟩ := exists_between hb0
  have hN0 : 0 ≤ N := le_trans (abs_nonneg _) (hN 0 0)
  have hr10 : 0 ≤ r1 := le_trans (norm_nonneg _) har.le
  have hρ10 : 0 ≤ ρ1 := le_trans (norm_nonneg _) hbr.le
  set U : Set (ℂ × ℂ) := ball 0 r1 ×ˢ ball 0 ρ1 with hU
  have hUo : IsOpen U := isOpen_ball.prod isOpen_ball
  have h0U : (a0, b0) ∈ U := ⟨mem_ball_zero_iff.2 har, mem_ball_zero_iff.2 hbr⟩
  have hmeas : ∀ a b : ℂ, Measurable fun p : ℝ × ℝ => kern (α p.1) a * kern (β p.2) b * (κ p.1 p.2 : ℂ) := by
    intro a b
    have h1 : Measurable fun p : ℝ × ℝ => (κ p.1 p.2 : ℂ) := Complex.measurable_ofReal.comp hκ
    have h2 : Measurable fun p : ℝ × ℝ => kern (α p.1) a := by
      unfold kern
      exact ((hα.measurable.comp measurable_fst).add_const a).div ((hα.measurable.comp measurable_fst).sub_const a)
    have h3 : Measurable fun p : ℝ × ℝ => kern (β p.2) b := by
      unfold kern
      exact ((hβ.measurable.comp measurable_snd).add_const b).div ((hβ.measurable.comp measurable_snd).sub_const b)
    exact (h2.mul h3).mul h1
  set F' : ℂ × ℂ → ℝ × ℝ → (ℂ × ℂ →L[ℂ] ℂ) := fun q p =>
    (κ p.1 p.2 : ℂ) • (kern (α p.1) q.1 • ((2 * β p.2 / (β p.2 - q.2) ^ 2) • ContinuousLinearMap.snd ℂ ℂ ℂ)
      + kern (β p.2) q.2 • ((2 * α p.1 / (α p.1 - q.1) ^ 2) • ContinuousLinearMap.fst ℂ ℂ ℂ)) with hF'
  have hint : Integrable (fun p : ℝ × ℝ => kern (α p.1) a0 * kern (β p.2) b0 * (κ p.1 p.2 : ℂ)) (arc.prod arc) := by
    refine Integrable.of_bound (hmeas a0 b0).aestronglyMeasurable
      ((r + r1) / (r - r1) * ((ρ + ρ1) / (ρ - ρ1)) * N) (Eventually.of_forall fun p => ?_)
    have h1 := (kern_bound (hαn p.1) har.le hr1).2.1
    have h2 := (kern_bound (hβn p.2) hbr.le hρ1).2.1
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h3 : (0 : ℝ) ≤ (r + r1) / (r - r1) := le_trans (norm_nonneg _) h1
    exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) h3) (hN _ _) (abs_nonneg _)
      (mul_nonneg h3 (le_trans (norm_nonneg _) h2))
  have hF'm : AEStronglyMeasurable (F' (a0, b0)) (arc.prod arc) := by
    have h1 : Measurable fun p : ℝ × ℝ => (κ p.1 p.2 : ℂ) := Complex.measurable_ofReal.comp hκ
    have h2 : Measurable fun p : ℝ × ℝ => kern (α p.1) a0 := by
      unfold kern
      exact ((hα.measurable.comp measurable_fst).add_const a0).div ((hα.measurable.comp measurable_fst).sub_const a0)
    have h3 : Measurable fun p : ℝ × ℝ => kern (β p.2) b0 := by
      unfold kern
      exact ((hβ.measurable.comp measurable_snd).add_const b0).div ((hβ.measurable.comp measurable_snd).sub_const b0)
    have h4 : Measurable fun p : ℝ × ℝ => 2 * β p.2 / (β p.2 - b0) ^ 2 :=
      ((hβ.measurable.comp measurable_snd).const_mul 2).div (((hβ.measurable.comp measurable_snd).sub_const b0).pow_const 2)
    have h5 : Measurable fun p : ℝ × ℝ => 2 * α p.1 / (α p.1 - a0) ^ 2 :=
      ((hα.measurable.comp measurable_fst).const_mul 2).div (((hα.measurable.comp measurable_fst).sub_const a0).pow_const 2)
    exact h1.aestronglyMeasurable.smul ((h2.aestronglyMeasurable.smul (h4.aestronglyMeasurable.smul_const _)).add
      (h3.aestronglyMeasurable.smul (h5.aestronglyMeasurable.smul_const _)))
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ) (μ := arc.prod arc) (s := U)
    (F := fun q p => kern (α p.1) q.1 * kern (β p.2) q.2 * (κ p.1 p.2 : ℂ)) (F' := F') (x₀ := (a0, b0))
    (bound := fun _ => N * ((r + r1) / (r - r1) * (2 * ρ / (ρ - ρ1) ^ 2) + (ρ + ρ1) / (ρ - ρ1) * (2 * r / (r - r1) ^ 2)))
    (hUo.mem_nhds h0U) (Eventually.of_forall fun q => (hmeas q.1 q.2).aestronglyMeasurable) hint hF'm
    (Eventually.of_forall fun p q hq => by
      have hq1 : ‖q.1‖ ≤ r1 := (mem_ball_zero_iff.1 hq.1).le
      have hq2 : ‖q.2‖ ≤ ρ1 := (mem_ball_zero_iff.1 hq.2).le
      obtain ⟨_, h1, h3⟩ := kern_bound (hαn p.1) hq1 hr1
      obtain ⟨_, h2, h4⟩ := kern_bound (hβn p.2) hq2 hρ1
      have e1 : (0 : ℝ) ≤ (r + r1) / (r - r1) := le_trans (norm_nonneg _) h1
      have e2 : (0 : ℝ) ≤ (ρ + ρ1) / (ρ - ρ1) := le_trans (norm_nonneg _) h2
      simp only [hF']
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul (hN _ _) ?_ (norm_nonneg _) hN0
      refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
      · rw [norm_smul, norm_smul]
        refine mul_le_mul h1 ?_ (by positivity) e1
        exact le_trans (mul_le_mul h4 (ContinuousLinearMap.norm_snd_le ℂ ℂ ℂ) (norm_nonneg _)
          (le_trans (norm_nonneg _) h4)) (by rw [mul_one])
      · rw [norm_smul, norm_smul]
        refine mul_le_mul h2 ?_ (by positivity) e2
        exact le_trans (mul_le_mul h3 (ContinuousLinearMap.norm_fst_le ℂ ℂ ℂ) (norm_nonneg _)
          (le_trans (norm_nonneg _) h3)) (by rw [mul_one]))
    (integrable_const _)
    (Eventually.of_forall fun p q hq => by
      have hq1 : ‖q.1‖ ≤ r1 := (mem_ball_zero_iff.1 hq.1).le
      have hq2 : ‖q.2‖ ≤ ρ1 := (mem_ball_zero_iff.1 hq.2).le
      have h1 := (kern_bound (hαn p.1) hq1 hr1).1
      have h2 := (kern_bound (hβn p.2) hq2 hρ1).1
      have d1 : HasFDerivAt (fun q : ℂ × ℂ => kern (α p.1) q.1)
          ((2 * α p.1 / (α p.1 - q.1) ^ 2) • ContinuousLinearMap.fst ℂ ℂ ℂ) q :=
        (hasDerivAt_kern h1).comp_hasFDerivAt q hasFDerivAt_fst
      have d2 : HasFDerivAt (fun q : ℂ × ℂ => kern (β p.2) q.2)
          ((2 * β p.2 / (β p.2 - q.2) ^ 2) • ContinuousLinearMap.snd ℂ ℂ ℂ) q :=
        (hasDerivAt_kern h2).comp_hasFDerivAt q hasFDerivAt_snd
      exact (d1.mul d2).mul_const (κ p.1 p.2 : ℂ))
  exact key.differentiableAt.differentiableWithinAt
end

/-! ### The core -/

/-- The statement in half plane coordinates, after reflection. -/
theorem core {k : ℂ → ℂ → ℝ} {R : ℝ} (hR : 0 < R)
    (hA : ∀ z ∈ half R, HarmonicOnNhd (k z) (ball 0 R))
    (hB : ∀ z ∈ half R, ∀ w, k z (conj w) = -k z w)
    (hC : ∀ z ∈ half R, ∀ w ∈ half R, k z w = k w z)
    (hD : ∀ z ∈ half R, k z z = 0)
    (hE : ∀ w ∈ ball (0 : ℂ) R, HarmonicOnNhd (fun z => k z w) (half R))
    (hZ : ∀ z ∈ half R, k z 0 = 0) :
    ∃ c : ℂ, ∃ r > 0, ball c r ⊆ half R ∧ ∀ z ∈ ball c r, ∀ w ∈ ball c r, k z w = 0 := by
  classical
  set ρ : ℝ := R / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρR : ρ < R := by rw [hρdef]; linarith
  have hhalf : half ρ ⊆ half R := fun z hz => ⟨hz.1.trans hρR, hz.2⟩
  have hsubR : closedBall (0 : ℂ) ρ ⊆ ball 0 R := closedBall_subset_ball hρR
  -- the Baire bound
  have hne : Nonempty (half ρ) := by
    refine ⟨⟨(ρ / 2 : ℝ) * I, ?_, ?_⟩⟩
    · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    · simp [hρ]
  have : BaireSpace (half ρ) := (isOpen_half ρ).baireSpace
  set S : ℕ → Set (half ρ) := fun n => {z | ∀ w ∈ closedBall (0 : ℂ) ρ, |k z w| ≤ n} with hS
  have hScl : ∀ n, IsClosed (S n) := by
    intro n
    have e : S n = ⋂ w ∈ closedBall (0 : ℂ) ρ, {z : half ρ | |k z w| ≤ n} := by
      ext z
      simp [hS]
    rw [e]
    refine isClosed_biInter fun w hw => isClosed_le (Continuous.abs ?_) continuous_const
    have h1 : ContinuousOn (fun z => k z w) (half ρ) := fun z hz =>
      (hE w (hsubR hw) z (hhalf hz)).1.continuousAt.continuousWithinAt
    exact h1.restrict
  have hScov : ⋃ n, S n = univ := by
    refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
    have h1 : ContinuousOn (k z) (closedBall 0 ρ) := fun w hw =>
      (hA z (hhalf z.2) w (hsubR hw)).1.continuousAt.continuousWithinAt
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn h1
    obtain ⟨n, hn⟩ := exists_nat_ge M
    exact ⟨n, fun w hw => le_trans (by rw [← Real.norm_eq_abs]; exact hM w hw) hn⟩
  obtain ⟨N, hN⟩ := nonempty_interior_of_iUnion_of_closed hScl hScov
  obtain ⟨c0, hc0⟩ := hN
  have hopen : IsOpen (Subtype.val '' interior (S N)) :=
    (isOpen_half ρ).isOpenMap_subtype_val _ isOpen_interior
  obtain ⟨e, he, hesub⟩ := Metric.isOpen_iff.1 hopen (c0 : ℂ) ⟨c0, hc0, rfl⟩
  set c : ℂ := (c0 : ℂ) with hcdef
  set r : ℝ := e / 2 with hrdef
  have hr : 0 < r := by positivity
  have hcb : closedBall c r ⊆ Subtype.val '' interior (S N) :=
    (closedBall_subset_ball (by rw [hrdef]; linarith)).trans hesub
  have hV : ∀ z ∈ closedBall c r, z ∈ half ρ ∧ ∀ w ∈ closedBall (0 : ℂ) ρ, |k z w| ≤ N := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hcb hz
    exact ⟨y.2, interior_subset hy⟩
  refine ⟨c, r, hr, fun z hz => hhalf (hV z (ball_subset_closedBall hz)).1, ?_⟩
  set σ : ℝ → ℂ := circleMap 0 r with hσ
  set s : ℝ → ℂ := circleMap 0 ρ with hs
  set κ : ℝ → ℝ → ℝ := fun τ t => k (circleMap c r τ) (s t) with hκ
  have hσc : ∀ τ, circleMap c r τ ∈ closedBall c r := fun τ => circleMap_mem_closedBall c hr.le τ
  have hsc : ∀ t, s t ∈ closedBall (0 : ℂ) ρ := fun t => circleMap_mem_closedBall 0 hρ.le t
  have hκN : ∀ τ t, |κ τ t| ≤ (N : ℝ) := fun τ t => (hV _ (hσc τ)).2 _ (hsc t)
  have hκ1 : ∀ t, Continuous fun τ => κ τ t := by
    intro t
    have h1 : ContinuousOn (fun z => k z (s t)) (half R) := fun z hz =>
      (hE (s t) (hsubR (hsc t)) z hz).1.continuousAt.continuousWithinAt
    exact h1.comp_continuous (continuous_circleMap c r) fun τ => hhalf (hV _ (hσc τ)).1
  have hκ2 : ∀ τ, Continuous fun t => κ τ t := by
    intro τ
    have h1 : ContinuousOn (k (circleMap c r τ)) (ball 0 R) := fun w hw =>
      (hA _ (hhalf (hV _ (hσc τ)).1) w hw).1.continuousAt.continuousWithinAt
    exact h1.comp_continuous (continuous_circleMap 0 ρ) fun t => hsubR (hsc t)
  have hκm : Measurable (Function.uncurry κ) := by
    have h := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := fun t τ => κ τ t)
      (fun τ => hκ2 τ) (fun t => (hκ1 t).stronglyMeasurable)
    exact h.measurable.comp measurable_swap
  have hσn : ∀ τ, ‖σ τ‖ = r := fun τ => by rw [hσ, norm_circleMap_zero, abs_of_pos hr]
  have hsn : ∀ t, ‖s t‖ = ρ := fun t => by rw [hs, norm_circleMap_zero, abs_of_pos hρ]
  have hσcont : Continuous σ := continuous_circleMap 0 r
  have hscont : Continuous s := continuous_circleMap 0 ρ
  set σ' : ℝ → ℂ := fun τ => conj (σ τ) with hσ'
  set s' : ℝ → ℂ := fun t => conj (s t) with hs'
  have hσ'n : ∀ τ, ‖σ' τ‖ = r := fun τ => by rw [hσ', Complex.norm_conj]; exact hσn τ
  have hs'n : ∀ t, ‖s' t‖ = ρ := fun t => by rw [hs', Complex.norm_conj]; exact hsn t
  have hσ'c : Continuous σ' := continuous_conj.comp hσcont
  have hs'c : Continuous s' := continuous_conj.comp hscont
  have dF := J_diff (κ := κ) hκm hκN hσcont hscont hσn hsn
  have dFs := J_diff (κ := κ) hκm hκN hσ'c hs'c hσ'n hs'n
  have dE := J_diff (κ := κ) hκm hκN hσcont hs'c hσn hs'n
  have dE' := J_diff (κ := κ) hκm hκN hσ'c hscont hσ'n hsn
  set Q : ℂ → ℂ → ℂ → ℂ → ℂ := fun a a' x x' =>
    J κ σ s a x + J κ σ' s' a' x' + J κ σ s' a x' + J κ σ' s a' x with hQ
  -- the representation
  have hrep : ∀ z ∈ ball c r, ∀ w ∈ ball (0 : ℂ) ρ,
      Q (z - c) (conj (z - c)) w (conj w) = ((4 * (2 * π) ^ 2 * k z w : ℝ) : ℂ) := by
    intro z hz w hw
    have hzV := hV z (ball_subset_closedBall hz)
    have hzR : z ∈ half R := hhalf hzV.1
    have hw' : ‖w‖ < ρ := mem_ball_zero_iff.1 hw
    have hzc : ‖z - c‖ < r := by rwa [← dist_eq_norm]
    set P1 : ℝ → ℝ := fun τ => (kern (σ τ) (z - c)).re with hP1
    set P2 : ℝ → ℝ := fun t => (kern (s t) w).re with hP2
    have hP1c : Continuous P1 := continuous_re.comp (cont_kern hzc)
    have hP2c : Continuous P2 := continuous_re.comp (cont_kern hw')
    have h1 : k z w = (2 * π)⁻¹ * ∫ t, P2 t * k z (s t) ∂arc := by
      have h := poisson_rep (u := k z) (c := 0) (z := w) (r := ρ) ((hA z hzR).mono hsubR) hw
      rw [sub_zero] at h
      rw [← integral_arc]
      exact h
    have h2 : ∀ t, k z (s t) = (2 * π)⁻¹ * ∫ τ, P1 τ * κ τ t ∂arc := by
      intro t
      have hu : HarmonicOnNhd (fun v => k v (s t)) (closedBall c r) := fun v hv =>
        hE (s t) (hsubR (hsc t)) v (hhalf (hV v hv).1)
      have h := poisson_rep (u := fun v => k v (s t)) hu hz
      rw [← integral_arc]
      exact h
    have hb : ∀ t τ, |P1 τ| ≤ (r + ‖z - c‖) / (r - ‖z - c‖) ∧ |P2 t| ≤ (ρ + ‖w‖) / (ρ - ‖w‖) := fun t τ =>
      ⟨le_trans (abs_re_le_norm _) (kern_bound (hσn τ) le_rfl hzc).2.1,
       le_trans (abs_re_le_norm _) (kern_bound (hsn t) le_rfl hw').2.1⟩
    have hint : Integrable (fun p : ℝ × ℝ => P1 p.1 * P2 p.2 * κ p.1 p.2) (arc.prod arc) := by
      refine Integrable.of_bound (((hP1c.measurable.comp measurable_fst).mul
        (hP2c.measurable.comp measurable_snd)).mul hκm).aestronglyMeasurable
        ((r + ‖z - c‖) / (r - ‖z - c‖) * ((ρ + ‖w‖) / (ρ - ‖w‖)) * N) (Eventually.of_forall fun p => ?_)
      obtain ⟨a, b⟩ := hb p.2 p.1
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      have e1 : (0 : ℝ) ≤ (r + ‖z - c‖) / (r - ‖z - c‖) := le_trans (abs_nonneg _) a
      exact mul_le_mul (mul_le_mul a b (abs_nonneg _) e1) (hκN _ _) (abs_nonneg _)
        (mul_nonneg e1 (le_trans (abs_nonneg _) b))
    have h3 : (∫ p : ℝ × ℝ, P1 p.1 * P2 p.2 * κ p.1 p.2 ∂(arc.prod arc)) = (2 * π) ^ 2 * k z w := by
      rw [integral_prod_symm _ hint]
      have e : ∀ t, ∫ τ, P1 τ * P2 t * κ τ t ∂arc = (2 * π) * (P2 t * k z (s t)) := by
        intro t
        have e1 : ∫ τ, P1 τ * P2 t * κ τ t ∂arc = P2 t * ∫ τ, P1 τ * κ τ t ∂arc := by
          rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun τ => by ring)
        rw [e1, h2 t]
        have := Real.pi_ne_zero
        field_simp
      simp only [e]
      rw [integral_const_mul, h1]
      have := Real.pi_ne_zero
      field_simp
    have hi : ∀ α β : ℝ → ℂ, Continuous α → Continuous β → (∀ t, ‖α t‖ = r) → (∀ t, ‖β t‖ = ρ) →
        ∀ a b : ℂ, ‖a‖ < r → ‖b‖ < ρ →
        Integrable (fun p : ℝ × ℝ => kern (α p.1) a * kern (β p.2) b * (κ p.1 p.2 : ℂ)) (arc.prod arc) := by
      intro α β hα hβ hαn hβn a b ha hb'
      have m2 : Measurable fun p : ℝ × ℝ => kern (α p.1) a := by
        unfold kern
        exact ((hα.measurable.comp measurable_fst).add_const a).div ((hα.measurable.comp measurable_fst).sub_const a)
      have m3 : Measurable fun p : ℝ × ℝ => kern (β p.2) b := by
        unfold kern
        exact ((hβ.measurable.comp measurable_snd).add_const b).div ((hβ.measurable.comp measurable_snd).sub_const b)
      refine Integrable.of_bound ((m2.mul m3).mul (Complex.measurable_ofReal.comp hκm)).aestronglyMeasurable
        ((r + ‖a‖) / (r - ‖a‖) * ((ρ + ‖b‖) / (ρ - ‖b‖)) * N) (Eventually.of_forall fun p => ?_)
      have h1 := (kern_bound (hαn p.1) le_rfl ha).2.1
      have h2 := (kern_bound (hβn p.2) le_rfl hb').2.1
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have e1 : (0 : ℝ) ≤ (r + ‖a‖) / (r - ‖a‖) := le_trans (norm_nonneg _) h1
      exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) e1) (hκN _ _) (abs_nonneg _)
        (mul_nonneg e1 (le_trans (norm_nonneg _) h2))
    have hzc' : ‖conj (z - c)‖ < r := by rwa [Complex.norm_conj]
    have hw'' : ‖conj w‖ < ρ := by rwa [Complex.norm_conj]
    have i1 := hi σ s hσcont hscont hσn hsn _ _ hzc hw'
    have i2 := hi σ' s' hσ'c hs'c hσ'n hs'n _ _ hzc' hw''
    have i3 := hi σ s' hσcont hs'c hσn hs'n _ _ hzc hw''
    have i4 := hi σ' s hσ'c hscont hσ'n hsn _ _ hzc' hw'
    have i12 := i1.fun_add i2
    have i123 := i12.fun_add i3
    simp only [hQ, J]
    rw [← integral_add i1 i2, ← integral_add i12 i3, ← integral_add i123 i4]
    have e : ∀ p : ℝ × ℝ,
        kern (σ p.1) (z - c) * kern (s p.2) w * (κ p.1 p.2 : ℂ)
          + kern (σ' p.1) (conj (z - c)) * kern (s' p.2) (conj w) * (κ p.1 p.2 : ℂ)
          + kern (σ p.1) (z - c) * kern (s' p.2) (conj w) * (κ p.1 p.2 : ℂ)
          + kern (σ' p.1) (conj (z - c)) * kern (s p.2) w * (κ p.1 p.2 : ℂ)
        = ((4 * (P1 p.1 * P2 p.2 * κ p.1 p.2) : ℝ) : ℂ) := by
      intro p
      have a1 : kern (σ' p.1) (conj (z - c)) = conj (kern (σ p.1) (z - c)) := (conj_kern _ _).symm
      have a2 : kern (s' p.2) (conj w) = conj (kern (s p.2) w) := (conj_kern _ _).symm
      have r1 : ∀ x : ℂ, x + conj x = 2 * (x.re : ℂ) := fun x => by
        rw [Complex.add_conj]; push_cast; ring
      rw [a1, a2]
      calc kern (σ p.1) (z - c) * kern (s p.2) w * (κ p.1 p.2 : ℂ)
          + conj (kern (σ p.1) (z - c)) * conj (kern (s p.2) w) * (κ p.1 p.2 : ℂ)
          + kern (σ p.1) (z - c) * conj (kern (s p.2) w) * (κ p.1 p.2 : ℂ)
          + conj (kern (σ p.1) (z - c)) * kern (s p.2) w * (κ p.1 p.2 : ℂ)
          = (kern (σ p.1) (z - c) + conj (kern (σ p.1) (z - c)))
            * (kern (s p.2) w + conj (kern (s p.2) w)) * (κ p.1 p.2 : ℂ) := by ring
        _ = _ := by
          rw [r1, r1, hP1, hP2]
          push_cast
          ring
    rw [integral_congr_ae (Eventually.of_forall e), integral_complex_ofReal, integral_const_mul, h3]
    congr 1
    ring
  -- balls
  have hcρ : ∀ a ∈ ball (0 : ℂ) r, c + a ∈ ball (0 : ℂ) ρ ∧ c + a ∈ ball c r := by
    intro a ha
    have h1 : c + a ∈ ball c r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact mem_ball_zero_iff.1 ha
    exact ⟨mem_ball_zero_iff.2 (hV _ (ball_subset_closedBall h1)).1.1, h1⟩
  have hcc : ∀ a ∈ ball (0 : ℂ) r, conj c + a ∈ ball (0 : ℂ) ρ := by
    intro a ha
    have h1 : conj a ∈ ball (0 : ℂ) r := by rwa [mem_ball_zero_iff, Complex.norm_conj, ← mem_ball_zero_iff]
    have h2 := (hcρ _ h1).1
    rw [mem_ball_zero_iff, ← Complex.norm_conj, map_add, Complex.conj_conj]
    exact mem_ball_zero_iff.1 h2
  have hco : ∀ a : ℂ, a ∈ ball (0 : ℂ) r → conj a ∈ ball (0 : ℂ) r := fun a ha => by
    rwa [mem_ball_zero_iff, Complex.norm_conj, ← mem_ball_zero_iff]
  -- composition helper
  have comp : ∀ (F : ℂ → ℂ → ℂ), DifferentiableOn ℂ (Function.uncurry F) (ball 0 r ×ˢ ball 0 ρ) →
      ∀ (S : Set (ℂ × ℂ)) (u v : ℂ × ℂ → ℂ), DifferentiableOn ℂ u S → DifferentiableOn ℂ v S →
      MapsTo u S (ball 0 r) → MapsTo v S (ball 0 ρ) → DifferentiableOn ℂ (fun q => F (u q) (v q)) S := by
    intro F hF S u v hu hv mu mv
    exact hF.comp (hu.prodMk hv) fun q hq => ⟨mu hq, mv hq⟩
  set B : Set (ℂ × ℂ) := ball 0 r ×ˢ ball 0 r with hBdef
  have m1 : MapsTo (Prod.fst : ℂ × ℂ → ℂ) B (ball 0 r) := fun q hq => hq.1
  have m2 : MapsTo (Prod.snd : ℂ × ℂ → ℂ) B (ball 0 r) := fun q hq => hq.2
  have p1 : DifferentiableOn ℂ (Prod.fst : ℂ × ℂ → ℂ) B := differentiableOn_fst
  have p2 : DifferentiableOn ℂ (Prod.snd : ℂ × ℂ → ℂ) B := differentiableOn_snd
  have u1 : DifferentiableOn ℂ (fun q : ℂ × ℂ => c + q.1) B := p1.const_add c
  have u2 : DifferentiableOn ℂ (fun q : ℂ × ℂ => conj c + q.2) B := p2.const_add (conj c)
  have mu1 : MapsTo (fun q : ℂ × ℂ => c + q.1) B (ball 0 ρ) := fun q hq => (hcρ _ hq.1).1
  have mu2 : MapsTo (fun q : ℂ × ℂ => conj c + q.2) B (ball 0 ρ) := fun q hq => hcc _ hq.2
  have hshift : ∀ a ∈ ball (0 : ℂ) r, conj (c + a) = conj c + conj a := fun a _ => map_add _ _ _
  -- the diagonal identity
  have hdiag : ∀ a ∈ ball (0 : ℂ) r, ∀ a' ∈ ball (0 : ℂ) r, Q a a' (c + a) (conj c + a') = 0 := by
    refine zero_of_conj (G := fun a a' => Q a a' (c + a) (conj c + a')) hr ?_ ?_
    · have d1 := comp _ dF B _ _ p1 u1 m1 mu1
      have d2 := comp _ dFs B _ _ p2 u2 m2 mu2
      have d3 := comp _ dE B _ _ p1 u2 m1 mu2
      have d4 := comp _ dE' B _ _ p2 u1 m2 mu1
      exact ((d1.fun_add d2).fun_add d3).fun_add d4
    · intro a ha
      have h1 := (hcρ a ha).2
      have h2 := hrep (c + a) h1 (c + a) (hcρ a ha).1
      rw [add_sub_cancel_left, hshift a ha] at h2
      rw [h2, hD (c + a) (hhalf (hV _ (ball_subset_closedBall h1)).1), mul_zero, ofReal_zero]
  -- symmetry
  have hsym : ∀ a ∈ ball (0 : ℂ) r, ∀ a' ∈ ball (0 : ℂ) r, ∀ b ∈ ball (0 : ℂ) r, ∀ b' ∈ ball (0 : ℂ) r,
      Q a a' (c + b) (conj c + b') - Q b b' (c + a) (conj c + a') = 0 := by
    have hd : ∀ b ∈ ball (0 : ℂ) r, ∀ b' ∈ ball (0 : ℂ) r,
        DifferentiableOn ℂ (Function.uncurry fun a a' =>
          Q a a' (c + b) (conj c + b') - Q b b' (c + a) (conj c + a')) B := by
      intro b hb b' hb'
      have k1 : DifferentiableOn ℂ (fun _ : ℂ × ℂ => c + b) B := differentiableOn_const _
      have k2 : DifferentiableOn ℂ (fun _ : ℂ × ℂ => conj c + b') B := differentiableOn_const _
      have l1 : DifferentiableOn ℂ (fun _ : ℂ × ℂ => b) B := differentiableOn_const _
      have l2 : DifferentiableOn ℂ (fun _ : ℂ × ℂ => b') B := differentiableOn_const _
      have n1 : MapsTo (fun _ : ℂ × ℂ => c + b) B (ball 0 ρ) := fun _ _ => (hcρ b hb).1
      have n2 : MapsTo (fun _ : ℂ × ℂ => conj c + b') B (ball 0 ρ) := fun _ _ => hcc b' hb'
      have o1 : MapsTo (fun _ : ℂ × ℂ => b) B (ball 0 r) := fun _ _ => hb
      have o2 : MapsTo (fun _ : ℂ × ℂ => b') B (ball 0 r) := fun _ _ => hb'
      have d1 := comp _ dF B _ _ p1 k1 m1 n1
      have d2 := comp _ dFs B _ _ p2 k2 m2 n2
      have d3 := comp _ dE B _ _ p1 k2 m1 n2
      have d4 := comp _ dE' B _ _ p2 k1 m2 n1
      have d5 := comp _ dF B _ _ l1 u1 o1 mu1
      have d6 := comp _ dFs B _ _ l2 u2 o2 mu2
      have d7 := comp _ dE B _ _ l1 u2 o1 mu2
      have d8 := comp _ dE' B _ _ l2 u1 o2 mu1
      exact (((d1.fun_add d2).fun_add d3).fun_add d4).fun_sub (((d5.fun_add d6).fun_add d7).fun_add d8)
    have step : ∀ w ∈ ball (0 : ℂ) r, ∀ a ∈ ball (0 : ℂ) r, ∀ a' ∈ ball (0 : ℂ) r,
        Q a a' (c + w) (conj c + conj w) - Q w (conj w) (c + a) (conj c + a') = 0 := by
      intro w hw
      refine zero_of_conj (G := fun a a' => Q a a' (c + w) (conj c + conj w) - Q w (conj w) (c + a) (conj c + a')) hr
        (hd w hw _ (hco w hw)) fun a ha => ?_
      have h1 := hrep (c + a) (hcρ a ha).2 (c + w) (hcρ w hw).1
      have h2 := hrep (c + w) (hcρ w hw).2 (c + a) (hcρ a ha).1
      rw [add_sub_cancel_left, hshift w hw] at h1
      rw [add_sub_cancel_left, hshift a ha] at h2
      rw [h1, h2, hC (c + a) (hhalf (hV _ (ball_subset_closedBall (hcρ a ha).2)).1)
        (c + w) (hhalf (hV _ (ball_subset_closedBall (hcρ w hw).2)).1), sub_self]
    intro a ha a' ha'
    refine zero_of_conj (G := fun b b' => Q a a' (c + b) (conj c + b') - Q b b' (c + a) (conj c + a')) hr ?_
      fun w hw => step w hw a ha a' ha'
    have k1 : DifferentiableOn ℂ (fun _ : ℂ × ℂ => c + a) B := differentiableOn_const _
    have k2 : DifferentiableOn ℂ (fun _ : ℂ × ℂ => conj c + a') B := differentiableOn_const _
    have l1 : DifferentiableOn ℂ (fun _ : ℂ × ℂ => a) B := differentiableOn_const _
    have l2 : DifferentiableOn ℂ (fun _ : ℂ × ℂ => a') B := differentiableOn_const _
    have n1 : MapsTo (fun _ : ℂ × ℂ => c + a) B (ball 0 ρ) := fun _ _ => (hcρ a ha).1
    have n2 : MapsTo (fun _ : ℂ × ℂ => conj c + a') B (ball 0 ρ) := fun _ _ => hcc a' ha'
    have o1 : MapsTo (fun _ : ℂ × ℂ => a) B (ball 0 r) := fun _ _ => ha
    have o2 : MapsTo (fun _ : ℂ × ℂ => a') B (ball 0 r) := fun _ _ => ha'
    have d1 := comp _ dF B _ _ l1 u1 o1 mu1
    have d2 := comp _ dFs B _ _ l2 u2 o2 mu2
    have d3 := comp _ dE B _ _ l1 u2 o1 mu2
    have d4 := comp _ dE' B _ _ l2 u1 o2 mu1
    have d5 := comp _ dF B _ _ p1 k1 m1 n1
    have d6 := comp _ dFs B _ _ p2 k2 m2 n2
    have d7 := comp _ dE B _ _ p1 k2 m1 n2
    have d8 := comp _ dE' B _ _ p2 k1 m2 n1
    exact (((d1.fun_add d2).fun_add d3).fun_add d4).fun_sub (((d5.fun_add d6).fun_add d7).fun_add d8)
  have h0r : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  -- second differences of E vanish
  have hE0 : ∀ a1 ∈ ball (0 : ℂ) r, ∀ b1 ∈ ball (0 : ℂ) r,
      J κ σ s' a1 (conj c + b1) - J κ σ s' a1 (conj c + 0) - J κ σ s' 0 (conj c + b1)
        + J κ σ s' 0 (conj c + 0) = 0 := by
    intro a1 ha1 b1 hb1
    have d11 := hdiag a1 ha1 b1 hb1
    have d10 := hdiag a1 ha1 0 h0r
    have d01 := hdiag 0 h0r b1 hb1
    have d00 := hdiag 0 h0r 0 h0r
    have s11 := hsym a1 ha1 0 h0r 0 h0r b1 hb1
    have s10 := hsym a1 ha1 0 h0r 0 h0r 0 h0r
    have s01 := hsym 0 h0r 0 h0r 0 h0r b1 hb1
    have s00 := hsym 0 h0r 0 h0r 0 h0r 0 h0r
    simp only [hQ] at d11 d10 d01 d00 s11 s10 s01 s00
    linear_combination (1 / 2 : ℂ) * (d11 - d10 - d01 + d00) + (1 / 2 : ℂ) * (s11 - s10 - s01 + s00)
  have hrho0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  have hE1 : ∀ a1 ∈ ball (0 : ℂ) r, ∀ x ∈ ball (0 : ℂ) ρ, ∀ y ∈ ball (0 : ℂ) ρ,
      J κ σ s' a1 x - J κ σ s' a1 y - J κ σ s' 0 x + J κ σ s' 0 y = 0 := by
    intro a1 ha1 x hx y hy
    have key : ∀ x ∈ ball (0 : ℂ) ρ,
        J κ σ s' a1 x - J κ σ s' a1 (conj c + 0) - J κ σ s' 0 x + J κ σ s' 0 (conj c + 0) = 0 := by
      have d : DifferentiableOn ℂ (fun x => J κ σ s' a1 x - J κ σ s' a1 (conj c + 0) - J κ σ s' 0 x
          + J κ σ s' 0 (conj c + 0)) (ball 0 ρ) :=
        ((((slice_right dE ha1).sub_const _).fun_sub (slice_right dE h0r)).add_const _)
      have hsub : ball (conj c) r ⊆ ball (0 : ℂ) ρ := by
        intro x hx
        have h1 : x - conj c ∈ ball (0 : ℂ) r := by
          rw [mem_ball_zero_iff, ← dist_eq_norm]; exact hx
        have h2 := hcc _ h1
        rwa [add_sub_cancel] at h2
      refine zero_near d hr hsub fun x hx => ?_
      have h1 : x - conj c ∈ ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff, ← dist_eq_norm]; exact hx
      have h2 := hE0 a1 ha1 _ h1
      rwa [add_sub_cancel] at h2
    linear_combination key x hx - key y hy
  -- oddness
  have hodd : ∀ a ∈ ball (0 : ℂ) r, ∀ a' ∈ ball (0 : ℂ) r, ∀ x ∈ ball (0 : ℂ) ρ, ∀ x' ∈ ball (0 : ℂ) ρ,
      Q a a' x x' + Q a a' x' x = 0 := by
    have step : ∀ w ∈ ball (0 : ℂ) ρ, ∀ a ∈ ball (0 : ℂ) r, ∀ a' ∈ ball (0 : ℂ) r,
        Q a a' w (conj w) + Q a a' (conj w) w = 0 := by
      intro w hw
      have hw' : conj w ∈ ball (0 : ℂ) ρ := by rwa [mem_ball_zero_iff, Complex.norm_conj, ← mem_ball_zero_iff]
      refine zero_of_conj (G := fun a a' => Q a a' w (conj w) + Q a a' (conj w) w) hr ?_ fun a ha => ?_
      · have k1 : DifferentiableOn ℂ (fun _ : ℂ × ℂ => w) B := differentiableOn_const _
        have k2 : DifferentiableOn ℂ (fun _ : ℂ × ℂ => conj w) B := differentiableOn_const _
        have n1 : MapsTo (fun _ : ℂ × ℂ => w) B (ball 0 ρ) := fun _ _ => hw
        have n2 : MapsTo (fun _ : ℂ × ℂ => conj w) B (ball 0 ρ) := fun _ _ => hw'
        have d1 := comp _ dF B _ _ p1 k1 m1 n1
        have d2 := comp _ dFs B _ _ p2 k2 m2 n2
        have d3 := comp _ dE B _ _ p1 k2 m1 n2
        have d4 := comp _ dE' B _ _ p2 k1 m2 n1
        have d5 := comp _ dF B _ _ p1 k2 m1 n2
        have d6 := comp _ dFs B _ _ p2 k1 m2 n1
        have d7 := comp _ dE B _ _ p1 k1 m1 n1
        have d8 := comp _ dE' B _ _ p2 k2 m2 n2
        exact (((d1.fun_add d2).fun_add d3).fun_add d4).fun_add (((d5.fun_add d6).fun_add d7).fun_add d8)
      · have h1 := hrep (c + a) (hcρ a ha).2 w hw
        have h2 := hrep (c + a) (hcρ a ha).2 (conj w) hw'
        rw [add_sub_cancel_left] at h1 h2
        rw [Complex.conj_conj] at h2
        rw [h1, h2, hB (c + a) (hhalf (hV _ (ball_subset_closedBall (hcρ a ha).2)).1), ← ofReal_add]
        have e : 4 * (2 * π) ^ 2 * k (c + a) w + 4 * (2 * π) ^ 2 * -k (c + a) w = 0 := by ring
        rw [e, ofReal_zero]
    intro a ha a' ha' x hx x' hx'
    have dQ : DifferentiableOn ℂ (Function.uncurry fun x x' => Q a a' x x' + Q a a' x' x)
        (ball 0 ρ ×ˢ ball 0 ρ) := by
      have e1 : DifferentiableOn ℂ (fun q : ℂ × ℂ => J κ σ s a q.1) (ball 0 ρ ×ˢ ball 0 ρ) :=
        (slice_right dF ha).comp differentiableOn_fst fun q hq => hq.1
      have e2 : DifferentiableOn ℂ (fun q : ℂ × ℂ => J κ σ' s' a' q.2) (ball 0 ρ ×ˢ ball 0 ρ) :=
        (slice_right dFs ha').comp differentiableOn_snd fun q hq => hq.2
      have e3 : DifferentiableOn ℂ (fun q : ℂ × ℂ => J κ σ s' a q.2) (ball 0 ρ ×ˢ ball 0 ρ) :=
        (slice_right dE ha).comp differentiableOn_snd fun q hq => hq.2
      have e4 : DifferentiableOn ℂ (fun q : ℂ × ℂ => J κ σ' s a' q.1) (ball 0 ρ ×ˢ ball 0 ρ) :=
        (slice_right dE' ha').comp differentiableOn_fst fun q hq => hq.1
      have e5 : DifferentiableOn ℂ (fun q : ℂ × ℂ => J κ σ s a q.2) (ball 0 ρ ×ˢ ball 0 ρ) :=
        (slice_right dF ha).comp differentiableOn_snd fun q hq => hq.2
      have e6 : DifferentiableOn ℂ (fun q : ℂ × ℂ => J κ σ' s' a' q.1) (ball 0 ρ ×ˢ ball 0 ρ) :=
        (slice_right dFs ha').comp differentiableOn_fst fun q hq => hq.1
      have e7 : DifferentiableOn ℂ (fun q : ℂ × ℂ => J κ σ s' a q.1) (ball 0 ρ ×ˢ ball 0 ρ) :=
        (slice_right dE ha).comp differentiableOn_fst fun q hq => hq.1
      have e8 : DifferentiableOn ℂ (fun q : ℂ × ℂ => J κ σ' s a' q.2) (ball 0 ρ ×ˢ ball 0 ρ) :=
        (slice_right dE' ha').comp differentiableOn_snd fun q hq => hq.2
      exact (((e1.fun_add e2).fun_add e3).fun_add e4).fun_add (((e5.fun_add e6).fun_add e7).fun_add e8)
    have hzc : ∀ w ∈ ball (0 : ℂ) ρ, Q a a' w (conj w) + Q a a' (conj w) w = 0 := fun w hw => step w hw a ha a' ha'
    exact zero_of_conj (G := fun x x' => Q a a' x x' + Q a a' x' x) hρ dQ hzc x hx x' hx'
  -- second differences of F vanish
  have hF1 : ∀ a1 ∈ ball (0 : ℂ) r, ∀ x ∈ ball (0 : ℂ) ρ,
      J κ σ s a1 x - J κ σ s a1 0 - J κ σ s 0 x + J κ σ s 0 0 = 0 := by
    intro a1 ha1 x hx
    have o11 := hodd a1 ha1 0 h0r x hx 0 hrho0
    have o10 := hodd a1 ha1 0 h0r 0 hrho0 0 hrho0
    have o01 := hodd 0 h0r 0 h0r x hx 0 hrho0
    have o00 := hodd 0 h0r 0 h0r 0 hrho0 0 hrho0
    have e := hE1 a1 ha1 x hx 0 hrho0
    simp only [hQ] at o11 o10 o01 o00
    linear_combination (o11 - o10 - o01 + o00) - e
  have hcj : ∀ x ∈ ball (0 : ℂ) ρ, conj x ∈ ball (0 : ℂ) ρ := fun x hx => by
    rwa [mem_ball_zero_iff, Complex.norm_conj, ← mem_ball_zero_iff]
  have hFs1 : ∀ a1 ∈ ball (0 : ℂ) r, ∀ x ∈ ball (0 : ℂ) ρ,
      J κ σ' s' a1 x - J κ σ' s' a1 0 - J κ σ' s' 0 x + J κ σ' s' 0 0 = 0 := by
    intro a1 ha1 x hx
    have h := congrArg conj (hF1 (conj a1) (hco a1 ha1) (conj x) (hcj x hx))
    simp only [map_add, map_sub, map_zero] at h
    simp only [hσ', hs', J_conj, map_zero]
    exact h
  have hE'1 : ∀ a1 ∈ ball (0 : ℂ) r, ∀ x ∈ ball (0 : ℂ) ρ,
      J κ σ' s a1 x - J κ σ' s a1 0 - J κ σ' s 0 x + J κ σ' s 0 0 = 0 := by
    intro a1 ha1 x hx
    have h := congrArg conj (hE1 (conj a1) (hco a1 ha1) (conj x) (hcj x hx) 0 hrho0)
    simp only [map_add, map_sub, map_zero] at h
    have e : ∀ a b : ℂ, J κ σ' s a b = conj (J κ σ s' (conj a) (conj b)) := by
      intro a b
      have h1 := J_conj κ σ s' a b
      have e2 : (fun t => conj (s' t)) = s := by
        funext t; simp [hs']
      rwa [e2] at h1
    simp only [e, map_zero]
    exact h
  -- conclusion
  have hsep : ∀ z ∈ ball c r, ∀ w ∈ ball (0 : ℂ) ρ, k z w = k c w := by
    intro z hz w hw
    have hzc : z - c ∈ ball (0 : ℂ) r := by rw [mem_ball_zero_iff, ← dist_eq_norm]; exact hz
    have hw' := hcj w hw
    have q1 := hrep z hz w hw
    have q2 := hrep z hz 0 hrho0
    have q3 := hrep c (mem_ball_self hr) w hw
    have q4 := hrep c (mem_ball_self hr) 0 hrho0
    simp only [sub_self, map_zero] at q2 q3 q4
    have f1 := hF1 (z - c) hzc w hw
    have f2 := hFs1 (conj (z - c)) (hco _ hzc) (conj w) hw'
    have f3 := hE1 (z - c) hzc (conj w) hw' 0 hrho0
    have f4 := hE'1 (conj (z - c)) (hco _ hzc) w hw
    have hsum : ((4 * (2 * π) ^ 2 * k z w : ℝ) : ℂ) - ((4 * (2 * π) ^ 2 * k z 0 : ℝ) : ℂ)
        - ((4 * (2 * π) ^ 2 * k c w : ℝ) : ℂ) + ((4 * (2 * π) ^ 2 * k c 0 : ℝ) : ℂ) = 0 := by
      rw [← q1, ← q2, ← q3, ← q4]
      simp only [hQ]
      linear_combination f1 + f2 + f3 + f4
    have hz0 : k z 0 = 0 := hZ z (hhalf (hV z (ball_subset_closedBall hz)).1)
    have hc0' : k c 0 = 0 := hZ c (hhalf (hV c (mem_closedBall_self hr.le)).1)
    rw [hz0, hc0', mul_zero, ofReal_zero, sub_zero, add_zero, sub_eq_zero] at hsum
    have h1 : 4 * (2 * π) ^ 2 * k z w = 4 * (2 * π) ^ 2 * k c w := by exact_mod_cast hsum
    have h2 : (4 * (2 * π) ^ 2 : ℝ) ≠ 0 := by positivity
    exact mul_left_cancel₀ h2 h1
  intro z hz w hw
  have hwρ : w ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.2 (hV w (ball_subset_closedBall hw)).1.1
  rw [hsep z hz w hwρ, ← hsep w hw w hwρ]
  exact hD w (hhalf (hV w (ball_subset_closedBall hw)).1)

/-! ### The disk -/

/-- A harmonic function on a disk which vanishes on a smaller disk inside it vanishes. -/
theorem harmonic_zero_of_ball {u : ℂ → ℝ} {R s : ℝ} {x : ℂ} (hu : HarmonicOnNhd u (ball 0 R)) (hs : 0 < s)
    (hsub : ball x s ⊆ ball 0 R) (h0 : ∀ y ∈ ball x s, u y = 0) : ∀ y ∈ ball (0 : ℂ) R, u y = 0 := by
  intro y hy
  have hx : x ∈ ball (0 : ℂ) R := hsub (mem_ball_self hs)
  obtain ⟨G, hG, hre⟩ := hu.exists_analyticOnNhd_ball_re_eq
  have hc : ∀ᶠ z in 𝓝 x, G z = G x := by
    rcases (hG x hx).eventually_constant_or_nhds_le_map_nhds with h | h
    · exact h
    · exfalso
      have h1 : G '' ball x s ∈ 𝓝 (G x) := h (image_mem_map (ball_mem_nhds x hs))
      obtain ⟨e, he, h2⟩ := Metric.mem_nhds_iff.1 h1
      have h3 : G x + (e / 2 : ℝ) ∈ ball (G x) e := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        linarith
      obtain ⟨z, hz, hzG⟩ := h2 h3
      have h4 : (G z).re = 0 := by rw [show (G z).re = u z from hre (hsub hz)]; exact h0 z hz
      have h5 : (G x).re = 0 := by
        rw [show (G x).re = u x from hre hx]; exact h0 x (mem_ball_self hs)
      have h6 := congrArg Complex.re hzG
      rw [add_re, ofReal_re, h4, h5] at h6
      linarith
  have h1 : EqOn G (fun _ => G x) (ball 0 R) :=
    hG.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball 0 R).isPreconnected hx hc
  have h2 : u y = (G x).re := by
    rw [← show (G y).re = u y from hre hy, h1 hy]
  rw [h2, show (G x).re = u x from hre hx]
  exact h0 x (mem_ball_self hs)

/-- A harmonic function composed with a holomorphic one is harmonic. -/
theorem harmonic_comp {u : ℂ → ℝ} {T : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hT : DifferentiableOn ℂ T D)
    (hm : MapsTo T D (ball 0 1)) (hu : HarmonicOnNhd u (ball 0 1)) : HarmonicOnNhd (fun z => u (T z)) D := by
  obtain ⟨G, hG, hre⟩ := hu.exists_analyticOnNhd_ball_re_eq
  intro z hz
  have h1 : AnalyticAt ℂ (fun z => G (T z)) z :=
    AnalyticAt.comp (g := G) (f := T) (hG _ (hm hz)) (hT.analyticAt (hD.mem_nhds hz))
  refine (harmonicAt_congr_nhds ?_).1 h1.harmonicAt_re
  filter_upwards [hD.mem_nhds hz] with y hy using hre (hm hy)

/-- A symmetric function on the disk which is harmonic in each variable, vanishes on the diagonal and tends to 0 on an arc
of the circle vanishes. -/
theorem symm_harm_zero (h : ℂ → ℂ → ℝ)
    (hsym : ∀ a ∈ ball (0 : ℂ) 1, ∀ b ∈ ball (0 : ℂ) 1, h a b = h b a)
    (hharm : ∀ a ∈ ball (0 : ℂ) 1, HarmonicOnNhd (h a) (ball 0 1))
    (hdiag : ∀ a ∈ ball (0 : ℂ) 1, h a a = 0)
    {ζ0 : ℂ} (hζ : ‖ζ0‖ = 1) {δ : ℝ} (hδ : 0 < δ)
    (harc : ∀ a ∈ ball (0 : ℂ) 1, ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖ζ - ζ0‖ < δ → Tendsto (h a) (𝓝[ball 0 1] ζ) (𝓝 0)) :
    ∀ a ∈ ball (0 : ℂ) 1, ∀ b ∈ ball (0 : ℂ) 1, h a b = 0 := by
  set T : ℂ → ℂ := fun z => ζ0 * ((I - z) / (I + z)) with hT
  set R : ℝ := min (1 / 2) (δ / 4) with hRdef
  have hR : 0 < R := lt_min (by norm_num) (by positivity)
  have hR2 : R ≤ 1 / 2 := min_le_left _ _
  have hRδ : R ≤ δ / 4 := min_le_right _ _
  have hIz : ∀ z : ℂ, ‖z‖ < 1 → I + z ≠ 0 := by
    intro z hz h0
    have h1 : z = -I := by linear_combination h0
    rw [h1, norm_neg, Complex.norm_I] at hz
    exact lt_irrefl _ hz
  have hTd : DifferentiableOn ℂ T (ball 0 1) := by
    refine DifferentiableOn.const_mul (DifferentiableOn.fun_div ?_ ?_ fun z hz => hIz z (mem_ball_zero_iff.1 hz)) ζ0
    · exact differentiableOn_id.const_sub I
    · exact differentiableOn_id.const_add I
  have hTn : ∀ z : ℂ, ‖T z‖ = ‖I - z‖ / ‖I + z‖ := fun z => by
    rw [hT]
    simp only [norm_mul, hζ, one_mul, norm_div]
  have hsq : ∀ z : ℂ, ‖I + z‖ ^ 2 - ‖I - z‖ ^ 2 = 4 * z.im := fun z => by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp
    ring
  have hTm : MapsTo T (half R) (ball 0 1) := by
    intro z hz
    have h1 : ‖z‖ < 1 := lt_of_lt_of_le hz.1 (hR2.trans (by norm_num))
    have h2 : 0 < ‖I + z‖ := norm_pos_iff.2 (hIz z h1)
    rw [mem_ball_zero_iff, hTn, div_lt_one h2]
    have h3 := hsq z
    have h4 := hz.2
    nlinarith [norm_nonneg (I - z), norm_nonneg (I + z)]
  have hhalf1 : half R ⊆ ball 0 1 := fun z hz =>
    mem_ball_zero_iff.2 (lt_of_lt_of_le hz.1 (hR2.trans (by norm_num)))
  have hTh : DifferentiableOn ℂ T (half R) := hTd.mono hhalf1
  set k : ℂ → ℂ → ℝ := fun z => oddExt (fun v => h (T z) (T v)) with hk
  have hup : ∀ z w : ℂ, 0 < w.im → k z w = h (T z) (T w) := fun z w hw => if_pos hw
  have hA : ∀ z ∈ half R, HarmonicOnNhd (k z) (ball 0 R) := by
    intro z hz
    refine oddExt_harmonic (harmonic_comp (isOpen_half R) hTh hTm (hharm _ (hTm hz))) fun x hx => ?_
    have hx1 : ‖(x : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact lt_of_lt_of_le hx (hR2.trans (by norm_num))
    have hxI := hIz _ hx1
    have h1 : ‖T x‖ = 1 := by
      have h2 := hsq (x : ℂ)
      rw [ofReal_im, mul_zero, sub_eq_zero] at h2
      have h3 : ‖I + (x : ℂ)‖ = ‖I - (x : ℂ)‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
      rw [hTn, ← h3, div_self (norm_ne_zero_iff.2 hxI)]
    have h4 : ‖T x - ζ0‖ < δ := by
      have e : T x - ζ0 = ζ0 * (-(2 * (x : ℂ)) / (I + x)) := by
        simp only [hT]
        field_simp
        ring
      have h5 : 1 ≤ ‖I + (x : ℂ)‖ := by
        have h6 := abs_im_le_norm (I + (x : ℂ))
        simpa using h6
      rw [e, norm_mul, hζ, one_mul, norm_div, norm_neg, norm_mul, Complex.norm_two, Complex.norm_real,
        Real.norm_eq_abs]
      have h7 : 2 * |x| / ‖I + (x : ℂ)‖ ≤ 2 * |x| := div_le_self (by positivity) h5
      have h8 : |x| < δ / 4 := lt_of_lt_of_le hx hRδ
      linarith
    have h9 : Tendsto T (𝓝[half R] (x : ℂ)) (𝓝[ball 0 1] (T x)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (hTd.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx1))).tendsto.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with v hv using hTm hv
    exact (harc _ (hTm hz) _ h1 h4).comp h9
  have hE : ∀ w ∈ ball (0 : ℂ) R, HarmonicOnNhd (fun z => k z w) (half R) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    have hup' : ∀ v ∈ half R, HarmonicOnNhd (fun z => h (T z) (T v)) (half R) := by
      intro v hv z hz
      have h1 := harmonic_comp (isOpen_half R) hTh hTm (hharm _ (hTm hv)) z hz
      refine (harmonicAt_congr_nhds ?_).1 h1
      filter_upwards [(isOpen_half R).mem_nhds hz] with y hy
      exact hsym _ (hTm hv) _ (hTm hy)
    rcases lt_trichotomy w.im 0 with hw0 | hw0 | hw0
    · have hc : conj w ∈ half R := ⟨by simpa using hw, by simpa using hw0⟩
      have e : (fun z => k z w) = -(fun z => h (T z) (T (conj w))) := by
        funext z
        simp only [hk, oddExt, if_neg (not_lt.2 hw0.le), if_pos hw0, Pi.neg_apply]
      rw [e]
      exact (hup' _ hc).neg
    · have e : (fun z => k z w) = fun _ => 0 := by
        funext z
        exact oddExt_real _ hw0
      rw [e]
      exact fun _ _ => harmonicAt_const _
    · have e : (fun z => k z w) = fun z => h (T z) (T w) := by
        funext z
        exact hup z w hw0
      rw [e]
      exact hup' _ ⟨hw, hw0⟩
  obtain ⟨c, r, hr, hcr, hz⟩ := core hR hA (fun z _ w => oddExt_conj _ w)
    (fun z hz w hw => by
      rw [hup z w hw.2, hup w z hz.2]
      exact hsym _ (hTm hz) _ (hTm hw))
    (fun z hz => by
      rw [hup z z hz.2]
      exact hdiag _ (hTm hz))
    hE (fun z _ => oddExt_real _ zero_im)
  have hc : c ∈ half R := hcr (mem_ball_self hr)
  -- the image of the small disk contains a disk
  have himg : T '' ball c r ∈ 𝓝 (T c) := by
    have han : AnalyticAt ℂ T c := hTd.analyticAt (isOpen_ball.mem_nhds (hhalf1 hc))
    rcases han.eventually_constant_or_nhds_le_map_nhds with h1 | h1
    · exfalso
      have h2 : deriv T c = 0 := by
        have h3 : T =ᶠ[𝓝 c] fun _ => T c := h1
        rw [h3.deriv_eq, deriv_const]
      have hcI := hIz c (mem_ball_zero_iff.1 (hhalf1 hc))
      have h4 : HasDerivAt T (ζ0 * (((-1) * (I + c) - (I - c) * 1) / (I + c) ^ 2)) c :=
        (((hasDerivAt_id' c).const_sub I).div ((hasDerivAt_id' c).const_add I) hcI).const_mul ζ0
      rw [h4.deriv] at h2
      have hζ0 : ζ0 ≠ 0 := by
        intro h5; rw [h5, norm_zero] at hζ; exact zero_ne_one hζ
      have h6 : (-1) * (I + c) - (I - c) * 1 = -(2 * I) := by ring
      rw [h6] at h2
      exact (mul_ne_zero hζ0 (div_ne_zero (neg_ne_zero.2 (mul_ne_zero two_ne_zero I_ne_zero))
        (pow_ne_zero 2 hcI))) h2
    · exact h1 (image_mem_map (ball_mem_nhds c hr))
  obtain ⟨e, he, hesub⟩ := Metric.mem_nhds_iff.1 himg
  have he1 : ball (T c) e ⊆ ball 0 1 := by
    intro y hy
    obtain ⟨z, hzm, rfl⟩ := hesub hy
    exact hTm (hcr hzm)
  have h1 : ∀ z ∈ ball c r, ∀ b ∈ ball (0 : ℂ) 1, h (T z) b = 0 := by
    intro z hzm
    have hzh := hcr hzm
    have h2 : ∀ y ∈ ball (0 : ℂ) R, k z y = 0 :=
      harmonic_zero_of_ball (hA z hzh) hr (hcr.trans fun y hy => mem_ball_zero_iff.2 hy.1) (fun y hy => hz z hzm y hy)
    refine harmonic_zero_of_ball (hharm _ (hTm hzh)) he he1 fun y hy => ?_
    obtain ⟨v, hv, rfl⟩ := hesub hy
    have hvh := hcr hv
    rw [← hup z v hvh.2]
    exact h2 v (mem_ball_zero_iff.2 hvh.1)
  intro a ha b hb
  have h2 : ∀ y ∈ ball (T c) e, h a y = 0 := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := hesub hy
    rw [hsym a ha _ (hTm (hcr hv))]
    exact h1 v hv a ha
  exact harmonic_zero_of_ball (hharm a ha) he he1 h2 b hb

end IGBlueprint.Lib.N80GreenUnique

#print axioms IGBlueprint.Lib.N80GreenUnique.symm_harm_zero
