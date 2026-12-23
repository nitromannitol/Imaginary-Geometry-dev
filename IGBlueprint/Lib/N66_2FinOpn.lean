import IGBlueprint.Lib.N66_2FinFwd
import IGBlueprint.Lib.N47_2FinSpx

/-!
# Node 66.2: the inclusion between the edges

`exists_lift`: near a real point with values on the circle, the inclusion is `exp (i h)` for a holomorphic `h` which is real and strictly
increasing on the real line. `open_bdry`: the image of a half ball contains the disk side of a neighbourhood. `Loc.no_return`: a point between
the edges which is not the driver does not go to the global driver, since the tip would stay on the circle.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N66_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.RadSew
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2Fin (norm_exp_I)
open QuantumZipper (fwdMap fwdHull)

theorem ball_re {x r : ℝ} {z : ℂ} (hz : z ∈ ball (x : ℂ) r) : z.re ∈ Ioo (x - r) (x + r) := by
  have h := (Complex.abs_re_le_norm (z - x)).trans_lt (mem_ball_iff_norm.1 hz)
  rw [Complex.sub_re, Complex.ofReal_re] at h
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  exact ⟨by linarith, by linarith⟩

theorem re_ball {x r t : ℝ} (ht : t ∈ Ioo (x - r) (x + r)) : (t : ℂ) ∈ ball (x : ℂ) r := by
  rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- A holomorphic map which preserves the half-plane and the real line increases strictly on the real line. -/
theorem strictMono_real {h : ℂ → ℂ} {x r : ℝ} (hd : DifferentiableOn ℂ h (ball (x : ℂ) r))
    (hup : ∀ z ∈ ball (x : ℂ) r, 0 < z.im → 0 < (h z).im) (hre : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → (h z).im = 0) :
    StrictMonoOn (fun t : ℝ => (h t).re) (Ioo (x - r) (x + r)) := by
  have hdt : ∀ t ∈ Ioo (x - r) (x + r), HasDerivAt h (deriv h t) t := fun t ht =>
    (hd.differentiableAt (isOpen_ball.mem_nhds (re_ball ht))).hasDerivAt
  have h1 : ∀ t ∈ Ioo (x - r) (x + r), HasDerivAt (fun t : ℝ => (h t).re) (deriv h t).re t := fun t ht => by
    have := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt t (hdt t ht).comp_ofReal
    exact this
  -- the derivative is not negative
  have h2 : ∀ t ∈ Ioo (x - r) (x + r), 0 ≤ (deriv h t).re := fun t ht => by
    have a1 : HasDerivAt (fun e : ℝ => (t : ℂ) + e * Complex.I) Complex.I 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).const_add (t : ℂ)
      simpa using this
    have a2 : HasDerivAt (fun e : ℝ => h ((t : ℂ) + e * Complex.I)) (deriv h t * Complex.I) 0 := by
      have a0 : HasDerivAt h (deriv h t) ((t : ℂ) + (0 : ℝ) * Complex.I) := by simpa using hdt t ht
      exact a0.comp (0 : ℝ) a1
    have a3 : HasDerivAt (fun e : ℝ => (h ((t : ℂ) + e * Complex.I)).im) (deriv h t * Complex.I).im 0 :=
      (Complex.imCLM.hasFDerivAt).comp_hasDerivAt (0 : ℝ) a2
    rw [show (deriv h t * Complex.I).im = (deriv h t).re by simp] at a3
    have a4 := a3.tendsto_slope_zero_right
    refine ge_of_tendsto a4 ?_
    have a5 : ∀ᶠ e : ℝ in 𝓝[>] 0, (t : ℂ) + e * Complex.I ∈ ball (x : ℂ) r := by
      have : Tendsto (fun e : ℝ => (t : ℂ) + e * Complex.I) (𝓝[>] 0) (𝓝 (t : ℂ)) := by
        have := a1.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using this
      exact this.eventually_mem (isOpen_ball.mem_nhds (re_ball ht))
    filter_upwards [a5, self_mem_nhdsWithin] with e he he0
    have he0' : (0 : ℝ) < e := he0
    have b1 : 0 < (h ((t : ℂ) + e * Complex.I)).im := hup _ he (by simpa using he0')
    have b2 : (h (t : ℂ)).im = 0 := hre _ (re_ball ht) (by simp)
    simp only [zero_add, Complex.ofReal_zero, zero_mul, add_zero, b2, sub_zero, smul_eq_mul]
    positivity
  have hmono : MonotoneOn (fun t : ℝ => (h t).re) (Ioo (x - r) (x + r)) :=
    monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (fun t ht => (h1 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h1 t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(h1 t (interior_subset ht)).deriv]; exact h2 t (interior_subset ht))
  intro a ha b hb hab
  refine lt_of_le_of_ne (hmono ha hb hab.le) fun he => ?_
  -- a constant piece makes `h` constant
  have hab' : ∀ t ∈ Icc a b, h t = h a := fun t ht => by
    have htI : t ∈ Ioo (x - r) (x + r) := ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
    have c1 := hmono ha htI ht.1
    have c2 := hmono htI hb ht.2
    simp only at c1 c2 he
    refine Complex.ext (le_antisymm (by linarith) c1) ?_
    rw [hre _ (re_ball htI) (by simp), hre _ (re_ball ha) (by simp)]
  have han : AnalyticOnNhd ℂ h (ball (x : ℂ) r) := hd.analyticOnNhd isOpen_ball
  let m := (a + b) / 2
  have hm : m ∈ Ioo a b := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  have hmI : m ∈ Ioo (x - r) (x + r) := ⟨ha.1.trans hm.1, hm.2.trans hb.2⟩
  have hfr : ∃ᶠ z in 𝓝[≠] (m : ℂ), h z = h a := by
    have c1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] m) (𝓝[≠] (m : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto m).mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with t ht using fun h => ht (Complex.ofReal_injective h)⟩
    refine c1.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds hm.1 hm.2)] with t ht using hab' t ht
  have hc := han.eqOn_of_preconnected_of_frequently_eq (g := fun _ => h a) analyticOnNhd_const (convex_ball _ _).isPreconnected (re_ball hmI) hfr
  obtain ⟨e, he0, hesub⟩ := Metric.isOpen_ball.mem_nhds (re_ball hmI) |> Metric.mem_nhds_iff.1
  have hz : (m : ℂ) + (e / 2 : ℝ) * Complex.I ∈ ball (x : ℂ) r := hesub (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos he0)]; linarith)
  have c2 := hup _ hz (by simp; linarith)
  rw [hc hz, hre _ (re_ball ha) (by simp)] at c2
  exact lt_irrefl _ c2

/-- **The lift near a real point with values on the circle.** -/
theorem exists_lift {g : ℂ → ℂ} {x ρ : ℝ} (hρ : 0 < ρ) (hc : ContinuousOn g {z | 0 ≤ z.im}) (hd : DifferentiableOn ℂ g H)
    (hm : MapsTo g H D) (hC : ∀ y ∈ Ioo (x - ρ) (x + ρ), g y ∈ circle) :
    ∃ r > 0, r ≤ ρ ∧ ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball (x : ℂ) r) ∧
      (∀ z ∈ ball (x : ℂ) r, 0 ≤ z.im → Complex.exp (Complex.I * h z) = g z) ∧ (∀ z ∈ ball (x : ℂ) r, 0 < z.im → 0 < (h z).im) ∧
      (∀ z ∈ ball (x : ℂ) r, z.im = 0 → (h z).im = 0) ∧ (∀ z ∈ ball (x : ℂ) r, z.im < 0 → (h z).im < 0) ∧
      StrictMonoOn (fun t : ℝ => (h t).re) (Ioo (x - r) (x + r)) := by
  have hx1 : ‖g x‖ = 1 := mem_sphere_zero_iff_norm.1 (hC x ⟨by linarith, by linarith⟩)
  have hx0 : g x ≠ 0 := fun h => by rw [h, norm_zero] at hx1; exact zero_ne_one hx1
  obtain ⟨r₀, hr₀, h1⟩ := Metric.continuousOn_iff.1 hc (x : ℂ) (by simp) (1 / 2) (by norm_num)
  let r := min r₀ ρ
  have hr : 0 < r := lt_min hr₀ hρ
  have hq : ∀ z ∈ ball (x : ℂ) r, 0 ≤ z.im → ‖g z / g x - 1‖ < 1 / 2 := fun z hz hz0 => by
    have := h1 z hz0 ((mem_ball.1 hz).trans_le (min_le_left _ _))
    rw [dist_eq_norm] at this
    rw [div_sub_one hx0, norm_div, hx1, div_one]; exact this
  have hsl : ∀ z ∈ ball (x : ℂ) r, 0 ≤ z.im → g z / g x ∈ Complex.slitPlane := fun z hz hz0 => by
    refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    have h2 := (abs_le.1 ((Complex.abs_re_le_norm _).trans (hq z hz hz0).le)).1
    rw [Complex.sub_re, Complex.one_re] at h2; linarith
  let l : ℂ → ℂ := fun z => (g x).arg - Complex.I * Complex.log (g z / g x)
  have hle : ∀ z ∈ ball (x : ℂ) r, 0 ≤ z.im → Complex.exp (Complex.I * l z) = g z := fun z hz hz0 => by
    have e1 : Complex.I * l z = (g x).arg * Complex.I + Complex.log (g z / g x) := by
      simp only [l]; ring_nf; simp [Complex.I_sq]
    have e2 := Complex.norm_mul_exp_arg_mul_I (g x)
    rw [hx1, Complex.ofReal_one, one_mul] at e2
    rw [e1, Complex.exp_add, e2, Complex.exp_log (Complex.slitPlane_ne_zero (hsl z hz hz0)), mul_div_cancel₀ _ hx0]
  have hsubH : H ⊆ {z : ℂ | 0 ≤ z.im} := fun v (hv : 0 < v.im) => le_of_lt hv
  have hld : DifferentiableOn ℂ l (QuantumZipper.H ∩ ball (x : ℂ) r) := fun z hz =>
    (differentiableWithinAt_const _).sub ((differentiableWithinAt_const _).mul
      ((((hd z hz.1).mono inter_subset_left).div_const _).clog (hsl z hz.2 (hsubH hz.1))))
  have hlc : ContinuousOn l (QuantumZipper.Hbar ∩ ball (x : ℂ) r) := fun z hz =>
    continuousWithinAt_const.sub (continuousWithinAt_const.mul
      ((((hc z hz.1).mono inter_subset_left).div_const _).clog (hsl z hz.2 hz.1)))
  have hnorm : ∀ z ∈ ball (x : ℂ) r, 0 ≤ z.im → ‖g z‖ = Real.exp (-(l z).im) := fun z hz hz0 => by rw [← norm_exp_I, hle z hz hz0]
  have hlr : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → (l z).im = 0 := fun z hz hz0 => by
    have h2 := hnorm z hz hz0.ge
    have h3 := ball_re hz
    have h4 := hC z.re ⟨by linarith [h3.1, min_le_right r₀ ρ], by linarith [h3.2, min_le_right r₀ ρ]⟩
    rw [show ((z.re : ℝ) : ℂ) = z from Complex.ext (by simp) (by simp [hz0])] at h4
    rw [mem_sphere_zero_iff_norm.1 h4] at h2
    have := Real.exp_eq_one_iff _ |>.1 h2.symm
    linarith
  have hlp : ∀ z ∈ ball (x : ℂ) r, 0 < z.im → 0 < (l z).im := fun z hz hz0 => by
    have h2 := mem_ball_zero_iff.1 (hm hz0)
    rw [hnorm z hz hz0.le, Real.exp_lt_one_iff] at h2; linarith
  obtain ⟨h, g1, g2, g3⟩ := QuantumZipper.CA.exists_reflection_extension hld hlc hlr
  have hup : ∀ z ∈ ball (x : ℂ) r, 0 ≤ z.im → h z = l z := fun z hz h => g2 ⟨h, hz⟩
  have k1 : ∀ z ∈ ball (x : ℂ) r, 0 < z.im → 0 < (h z).im := fun z hz h0 => by rw [hup z hz h0.le]; exact hlp z hz h0
  have k2 : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → (h z).im = 0 := fun z hz h0 => by rw [hup z hz h0.ge]; exact hlr z hz h0
  refine ⟨r, hr, min_le_right _ _, h, g1, fun z hz h0 => by rw [hup z hz h0]; exact hle z hz h0, k1, k2, fun z hz h0 => ?_, strictMono_real g1 k1 k2⟩
  have := k1 _ (QuantumZipper.CA.conj_mem_ball_ofReal hz) (by rw [Complex.conj_im]; linarith)
  rw [g3 z hz, Complex.conj_im] at this; linarith

/-- **The image of a half ball contains the disk side of a neighbourhood.** -/
theorem open_bdry {g : ℂ → ℂ} {x ρ : ℝ} (hρ : 0 < ρ) (hc : ContinuousOn g {z | 0 ≤ z.im}) (hd : DifferentiableOn ℂ g H)
    (hm : MapsTo g H D) (hC : ∀ y ∈ Ioo (x - ρ) (x + ρ), g y ∈ circle) :
    ∃ N ∈ 𝓝 (g x), ∀ v ∈ N ∩ D, ∃ z ∈ ball (x : ℂ) ρ, z ∈ H ∧ g z = v := by
  obtain ⟨r, hr, hrρ, h, h1, h2, h3, h4, h5, -⟩ := exists_lift hρ hc hd hm hC
  have hxb : (x : ℂ) ∈ ball (x : ℂ) r := mem_ball_self hr
  let f : ℂ → ℂ := fun z => Complex.exp (Complex.I * h z)
  have hfd : DifferentiableOn ℂ f (ball (x : ℂ) r) := ((differentiableOn_const _).mul h1).cexp
  have hfx : f x = g x := h2 _ hxb (by simp)
  have han : AnalyticAt ℂ f x := hfd.analyticAt (ball_mem_nhds _ hr)
  refine ⟨f '' ball (x : ℂ) r, ?_, ?_⟩
  · rcases han.eventually_constant_or_nhds_le_map_nhds with e | e
    · exfalso
      obtain ⟨e₀, he₀, he⟩ := Metric.mem_nhds_iff.1 (e.and (isOpen_ball.mem_nhds hxb))
      have hz : (x : ℂ) + (e₀ / 2 : ℝ) * Complex.I ∈ ball (x : ℂ) e₀ := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos he₀)]; linarith
      obtain ⟨k1, k2⟩ := he hz
      have k3 := h3 _ k2 (by simp; linarith)
      have k4 := congrArg norm k1
      simp only [f] at k4
      rw [norm_exp_I, norm_exp_I, h4 _ hxb (by simp), Real.exp_eq_exp] at k4
      linarith
    · rw [← hfx]; exact e (image_mem_map (ball_mem_nhds _ hr))
  · rintro _ ⟨⟨z, hz, rfl⟩, hD⟩
    have k1 := mem_ball_zero_iff.1 hD
    change ‖Complex.exp (Complex.I * h z)‖ < 1 at k1
    rw [norm_exp_I, Real.exp_lt_one_iff] at k1
    have k2 : 0 < z.im := by
      by_contra! k
      rcases k.lt_or_eq with k | k
      · linarith [h5 _ hz k]
      · linarith [h4 _ hz k]
    exact ⟨z, ball_subset_ball hrρ hz, k2, (h2 z hz k2.le).symm⟩

/-- **The start of the trace is not on a free arc.** -/
theorem start_trace {W : Angle} (hA : AllGen W) {T : ℝ≥0} (hT : 0 < T) {N : Set ℂ} (hN : N ∈ 𝓝 (cis (W 0)))
    (hND : N ∩ D ⊆ radialDomain W T) : False := by
  have hc : ContinuousAt (fun u : ℝ => radialTip W u.toNNReal) 0 := (hA.tip0.comp continuous_real_toNNReal).continuousAt
  have h1 : ∀ᶠ u in 𝓝 (0 : ℝ), radialTip W u.toNNReal ∈ N := hc.eventually_mem (by
    rw [Real.toNNReal_zero, N38_3Fin.tip_zero hA]; exact hN)
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have hT0 : (0 : ℝ) < T := NNReal.coe_pos.2 hT
  have h3 : Ioo (0 : ℝ) (min ε T) ⊆ {t : ℝ | 0 ≤ t ∧ radialTip W t.toNNReal ∈ circle} := by
    intro u hu
    have h4 := h2 (y := u) (by rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]; exact hu.2.trans_le (min_le_left _ _))
    refine ⟨hu.1.le, ?_⟩
    have hut : u.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 (hu.2.le.trans (min_le_right _ _))
    have hcl := closure_mono (fun _ h => RadSew.radialDomain_subset_D h) (N20_2.radialTip_mem_closure (hA.gen0 u.toNNReal))
    refine (N28_1Fin.closure_D_cases hcl).resolve_left fun h => ?_
    exact N23_1Fin.traceSet_disjoint (hA.gen0 T) (Or.inr ⟨_, ⟨bot_le, hut⟩, rfl⟩) (hND ⟨h4, h⟩)
  have h5 := measure_mono_null h3 (N38_6Fin.occStep W hA)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h5
  linarith [lt_min hε hT0]

/-- **A point between the edges off the driver does not go to the global driver.** -/
theorem Loc.no_return {W L R : ℝ≥0 → ℝ} {w : Angle} {σ : ℝ≥0 → ℝ≥0} {G : ℝ≥0 → ℂ → ℂ} (hL : Loc W L R w σ G) {t : ℝ≥0} {y : ℝ}
    (hy : y ∈ Ioo (L t) (R t)) (hne : y ≠ W t) : G t y ≠ cis (w (σ t)) := by
  intro he
  let d := |y - W t| / 2
  have hd : 0 < d := half_pos (abs_pos.2 (sub_ne_zero.2 hne))
  let ρ := min (min (y - L t) (R t - y)) d
  have hρ : 0 < ρ := lt_min (lt_min (sub_pos.2 hy.1) (sub_pos.2 hy.2)) hd
  have r1 : ρ ≤ y - L t := (min_le_left _ _).trans (min_le_left _ _)
  have r2 : ρ ≤ R t - y := (min_le_left _ _).trans (min_le_right _ _)
  have r3 : ρ ≤ d := min_le_right _ _
  obtain ⟨N, hN, h1⟩ := open_bdry (x := y) hρ (hL.cont t) (hL.diff t) (hL.inD t) fun q hq => hL.circ t q ⟨by linarith [hq.1], by linarith [hq.2]⟩
  -- the half ball survives for a short time
  have hsc := sh_cont hL.driver t
  obtain ⟨e, he0, h2⟩ := Metric.continuousAt_iff.1 (hsc.continuousAt (x := 0)) (d / 4) (by positivity)
  let τ : ℝ≥0 := ⟨min (e / 2) ((d / 20) ^ 2), by positivity⟩
  have hτ : (0 : ℝ) < τ := lt_min (half_pos he0) (by positivity)
  have hK := QuantumZipper.CaraR.fwdHull_subset_closedBall hsc hτ (M := d / 4) fun r hr => by
    have h3 := h2 (x := r) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      have : (τ : ℝ) ≤ e / 2 := min_le_left _ _
      linarith [hr.2])
    rw [sh_zero, Real.dist_eq, sub_zero] at h3; exact h3.le
  have hsq : Real.sqrt τ ≤ d / 20 := Real.sqrt_le_iff.2 ⟨by positivity, min_le_right _ _⟩
  have hle : t ≤ t + τ := le_self_add
  refine start_trace (N28_1Fin.allGen_shift hL.gen (σ t)) (T := σ (t + τ) - σ t)
    (tsub_pos_of_lt (hL.clock (lt_add_of_pos_right t (NNReal.coe_pos.1 hτ)))) (N := N) ?_ fun v hv => ?_
  · simp only [shiftW, add_zero]; rw [← he]; exact hN
  · obtain ⟨z, hzb, hzH, rfl⟩ := h1 v hv
    have hnot : z - W t ∉ fwdHull (sh W t) (t + τ - t : ℝ≥0) := fun hz => by
      rw [add_tsub_cancel_left] at hz
      have h3 := mem_closedBall_zero_iff.1 (hK hz)
      have h4 : |y - W t| ≤ ‖z - W t‖ + ‖z - y‖ := by
        have : ((y - W t : ℝ) : ℂ) = (z - W t) - (z - y) := by push_cast; ring
        rw [← Real.norm_eq_abs, ← Complex.norm_real, this]; exact norm_sub_le _ _
      have h5 := mem_ball_iff_norm.1 hzb
      have h6 : |y - W t| = 2 * d := by simp only [d]; ring
      linarith
    obtain ⟨h3, h4⟩ := hL.fwd hle hzH hnot
    rw [h4]
    exact (radialInv_spec (contW (continuous_shiftW hL.gen.cont _) _) (hL.inD _ h3)).1

end IGBlueprint.Lib.N66_2Fin
