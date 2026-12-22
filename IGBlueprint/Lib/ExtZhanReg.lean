import Mathlib

/-! # Smooth parameter integrals under locally uniform `L¹` bounds of the derivatives

No domination by a single integrable function is assumed: only
`sup_{y ∈ B} ∫ ‖Dʲ f_ω(y)‖ dμ < ∞` for small balls `B` and `j ≤ k + 1`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.ExtZhan

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

section Step

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

theorem measurable_clm_of_apply [MeasurableSpace (E →L[ℝ] F)] [BorelSpace (E →L[ℝ] F)]
    {A : Ω → E →L[ℝ] F} (h : ∀ v, Measurable fun ω => A ω v) : Measurable A := by
  let b := Module.finBasis ℝ E
  have he : A = fun ω => ∑ i, ContinuousLinearMap.smulRightL ℝ E F
      (LinearMap.toContinuousLinearMap (b.coord i)) (A ω (b i)) := by
    funext ω
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 : A ω v = A ω (∑ i, b.repr v i • b i) := by rw [b.sum_repr v]
    rw [h1, map_sum]
    simp
  have : ProperSpace (E →L[ℝ] F) := FiniteDimensional.proper ℝ _
  rw [he]
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (ContinuousLinearMap.continuous _).measurable.comp (h _)

theorem measurable_fderiv_param {O : Set E} (hO : IsOpen O) {f : Ω → E → F}
    (hf : ∀ ω, DifferentiableOn ℝ (f ω) O) (hm : ∀ x ∈ O, Measurable fun ω => f ω x)
    [MeasurableSpace (E →L[ℝ] F)] [BorelSpace (E →L[ℝ] F)]
    {x : E} (hx : x ∈ O) : Measurable fun ω => fderiv ℝ (f ω) x := by
  refine measurable_clm_of_apply fun v => ?_
  have hc : Tendsto (fun n : ℕ => x + ((n : ℝ) + 1)⁻¹ • v) atTop (𝓝 x) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v
    simpa [one_div] using this.const_add x
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hc.eventually (hO.mem_nhds hx))
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) ω => (((n + N : ℕ) : ℝ) + 1) • (f ω (x + ((((n + N : ℕ) : ℝ)) + 1)⁻¹ • v) - f ω x))
    (fun n => ((hm _ (hN _ (Nat.le_add_left _ _))).sub (hm x hx)).const_smul _) ?_
  refine tendsto_pi_nhds.2 fun ω => ?_
  have hd := ((hf ω).differentiableAt (hO.mem_nhds hx)).hasFDerivAt
  exact (hd.lim_real v).comp ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).comp
    (tendsto_add_atTop_nat N))

/-- The mean of the increment along a segment. -/
theorem lintegral_incr_le [SFinite μ] {f : Ω → E → F} {x y : E} {C : ℝ≥0∞} {O : Set E}
    (hO : IsOpen O) (hf : ∀ ω, ContDiffOn ℝ 1 (f ω) O) (hm : ∀ x ∈ O, Measurable fun ω => f ω x)
    (hs : segment ℝ x y ⊆ O) (hC : ∀ z ∈ segment ℝ x y, ∫⁻ ω, ‖fderiv ℝ (f ω) z‖ₑ ∂μ ≤ C) :
    ∫⁻ ω, ‖f ω y - f ω x‖ₑ ∂μ ≤ C * ‖y - x‖ₑ := by
  borelize (E →L[ℝ] F)
  have : ProperSpace (E →L[ℝ] F) := FiniteDimensional.proper ℝ _
  let p : ℝ → ℝ := fun s => max 0 (min s 1)
  have hp : ∀ s, p s ∈ Icc (0 : ℝ) 1 := fun s => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hpid : ∀ s ∈ Icc (0 : ℝ) 1, p s = s := fun s hs => by simp [p, hs.1, hs.2]
  let γ : ℝ → E := fun s => x + p s • (y - x)
  have hγs : ∀ s, γ s ∈ segment ℝ x y := fun s => by
    rw [segment_eq_image']; exact ⟨p s, hp s, rfl⟩
  have hγc : Continuous γ := by fun_prop
  have hdc : ∀ ω, ContinuousOn (fderiv ℝ (f ω)) O := fun ω =>
    (hf ω).continuousOn_fderiv_of_isOpen hO le_rfl
  let G : Ω × ℝ → E →L[ℝ] F := fun q => fderiv ℝ (f q.1) (γ q.2)
  have hG : Measurable G := by
    refine measurable_uncurry_of_continuous_of_measurable (ι := ℝ) (β := E →L[ℝ] F)
      (u := fun s ω => fderiv ℝ (f ω) (γ s)) (fun ω => ?_) (fun s => ?_) |>.comp measurable_swap
    · exact (hdc ω).comp_continuous hγc fun s => hs (hγs s)
    · exact measurable_fderiv_param hO (fun ω => (hf ω).differentiableOn one_ne_zero) hm (hs (hγs s))
  have hpt : ∀ ω, ‖f ω y - f ω x‖ₑ ≤ ∫⁻ s in Icc (0 : ℝ) 1, ‖G (ω, s)‖ₑ * ‖y - x‖ₑ := by
    intro ω
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => f ω (x + s • (y - x)))
        (fderiv ℝ (f ω) (x + s • (y - x)) (y - x)) s := by
      intro s hs'
      rw [uIcc_of_le zero_le_one] at hs'
      have hz : x + s • (y - x) ∈ O := hs (by rw [segment_eq_image']; exact ⟨s, hs', rfl⟩)
      have h1 := (((hf ω).differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds hz)).hasFDerivAt
      have h2 : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) s := by
        simpa using ((hasDerivAt_id s).smul_const (y - x)).const_add x
      exact h1.comp_hasDerivAt s h2
    have hcont : ContinuousOn (fun s : ℝ => fderiv ℝ (f ω) (x + s • (y - x)) (y - x)) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      refine ContinuousOn.clm_apply ((hdc ω).comp (by fun_prop) fun s hs' => hs ?_) continuousOn_const
      rw [segment_eq_image']; exact ⟨s, hs', rfl⟩
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
    have e : f ω y - f ω x = ∫ s in (0 : ℝ)..1, fderiv ℝ (f ω) (x + s • (y - x)) (y - x) := by
      rw [hint]; simp
    rw [e, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    refine (enorm_integral_le_lintegral_enorm _).trans (setLIntegral_mono' measurableSet_Icc fun s hs' => ?_)
    simp only [G, γ, hpid s hs']
    exact ContinuousLinearMap.le_opENorm _ _
  have hsw : ∫⁻ ω, (∫⁻ s in Icc (0 : ℝ) 1, ‖G (ω, s)‖ₑ * ‖y - x‖ₑ) ∂μ =
      ∫⁻ s in Icc (0 : ℝ) 1, (∫⁻ ω, ‖G (ω, s)‖ₑ * ‖y - x‖ₑ ∂μ) :=
    lintegral_lintegral_swap (hG.enorm.mul_const _).aemeasurable
  have hin : ∀ s : ℝ, (∫⁻ ω, ‖G (ω, s)‖ₑ * ‖y - x‖ₑ ∂μ) ≤ C * ‖y - x‖ₑ := fun s => by
    have hms : Measurable fun ω => ‖G (ω, s)‖ₑ := (hG.comp measurable_prodMk_right).enorm
    rw [lintegral_mul_const _ hms]
    exact mul_le_mul_left (hC _ (hγs s)) _
  refine (lintegral_mono hpt).trans (hsw.le.trans ((lintegral_mono hin).trans ?_))
  rw [setLIntegral_const, Real.volume_Icc]
  simp

/-- Local `L¹` bounds of the derivatives up to order `k`. -/
def LocL1 (μ : Measure Ω) (O : Set E) (f : Ω → E → F) (k : ℕ) : Prop :=
  ∀ x ∈ O, ∃ ε > 0, ball x ε ⊆ O ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ y ∈ ball x ε, ∀ j ≤ k,
    ∫⁻ ω, ‖iteratedFDeriv ℝ j (f ω) y‖ₑ ∂μ ≤ C

theorem enorm_iteratedFDeriv_one (g : E → F) (y : E) :
    ‖iteratedFDeriv ℝ 1 g y‖ₑ = ‖fderiv ℝ g y‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDeriv_one]

theorem enorm_iteratedFDeriv_zero' (g : E → F) (y : E) :
    ‖iteratedFDeriv ℝ 0 g y‖ₑ = ‖g y‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDeriv_zero]

theorem enorm_iteratedFDeriv_fderiv (g : E → F) (y : E) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fderiv ℝ g) y‖ₑ = ‖iteratedFDeriv ℝ (j + 1) g y‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDeriv_fderiv]

theorem LocL1.mono {O : Set E} {f : Ω → E → F} {k l : ℕ} (h : LocL1 μ O f k) (hl : l ≤ k) :
    LocL1 μ O f l := fun x hx => by
  obtain ⟨ε, hε, hb, C, hC, h⟩ := h x hx
  exact ⟨ε, hε, hb, C, hC, fun y hy j hj => h y hy j (hj.trans hl)⟩

theorem LocL1.fderiv {O : Set E} {f : Ω → E → F} {k : ℕ} (h : LocL1 μ O f (k + 1)) :
    LocL1 μ O (fun ω => fderiv ℝ (f ω)) k := fun x hx => by
  obtain ⟨ε, hε, hb, C, hC, h⟩ := h x hx
  refine ⟨ε, hε, hb, C, hC, fun y hy j hj => ?_⟩
  simp only [enorm_iteratedFDeriv_fderiv]
  exact h y hy (j + 1) (by omega)

theorem LocL1.integrable {O : Set E} {f : Ω → E → F} {k : ℕ} (h : LocL1 μ O f k)
    (hm : ∀ x ∈ O, Measurable fun ω => f ω x) {x : E} (hx : x ∈ O) : Integrable (fun ω => f ω x) μ := by
  obtain ⟨ε, hε, hb, C, hC, h⟩ := h x hx
  have := FiniteDimensional.proper ℝ F
  refine ⟨(hm x hx).aestronglyMeasurable, lt_of_le_of_lt ?_ hC.lt_top⟩
  simpa only [enorm_iteratedFDeriv_zero'] using h x (mem_ball_self hε) 0 (Nat.zero_le _)

theorem continuousOn_integral [SFinite μ] {O : Set E} (hO : IsOpen O) {f : Ω → E → F}
    (hf : ∀ ω, ContDiffOn ℝ 1 (f ω) O) (hm : ∀ x ∈ O, Measurable fun ω => f ω x)
    (h : LocL1 μ O f 1) : ContinuousOn (fun x => ∫ ω, f ω x ∂μ) O := by
  have := FiniteDimensional.proper ℝ F
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨ε, hε, hb, C, hC, hbd⟩ := h x hx
  rw [ContinuousAt, tendsto_iff_edist_tendsto_0]
  have hlim : Tendsto (fun y : E => C * ‖y - x‖ₑ) (𝓝 x) (𝓝 0) := by
    have h1 : Tendsto (fun y : E => ‖y - x‖ₑ) (𝓝 x) (𝓝 0) := by
      have : Continuous fun y : E => ‖y - x‖ₑ := by fun_prop
      simpa using this.tendsto x
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [ball_mem_nhds x hε] with y hy
  have hs : segment ℝ x y ⊆ ball x ε := (convex_ball x ε).segment_subset (mem_ball_self hε) hy
  rw [edist_eq_enorm_sub, ← integral_sub (h.integrable hm (hb hy)) (h.integrable hm hx)]
  refine (enorm_integral_le_lintegral_enorm _).trans
    (lintegral_incr_le hO hf hm (hs.trans hb) fun z hz => ?_)
  simpa only [enorm_iteratedFDeriv_one] using hbd z (hs hz) 1 le_rfl

/-- **Differentiation under the integral** with locally bounded `L¹` norms of `D²f`. -/
theorem hasFDerivAt_integral [SFinite μ] {O : Set E} (hO : IsOpen O) {f : Ω → E → F}
    (hf : ∀ ω, ContDiffOn ℝ 2 (f ω) O) (hm : ∀ x ∈ O, Measurable fun ω => f ω x)
    (h : LocL1 μ O f 2) {x : E} (hx : x ∈ O) :
    HasFDerivAt (fun x => ∫ ω, f ω x ∂μ) (∫ ω, fderiv ℝ (f ω) x ∂μ) x := by
  borelize (E →L[ℝ] F)
  have := FiniteDimensional.proper ℝ F
  have hf1 : ∀ ω, ContDiffOn ℝ 1 (f ω) O := fun ω => (hf ω).of_le (by norm_num)
  have hd1 : ∀ ω, ContDiffOn ℝ 1 (fderiv ℝ (f ω)) O := fun ω =>
    (hf ω).fderiv_of_isOpen hO (by norm_num)
  have hdm : ∀ x ∈ O, Measurable fun ω => fderiv ℝ (f ω) x := fun x hx =>
    measurable_fderiv_param hO (fun ω => (hf1 ω).differentiableOn one_ne_zero) hm hx
  have hD : LocL1 μ O (fun ω => fderiv ℝ (f ω)) 1 := h.fderiv
  obtain ⟨ε, hε, hb, C, hC, hbd⟩ := h x hx
  have key : ∀ y ∈ ball x ε, ‖(∫ ω, f ω y ∂μ) - (∫ ω, f ω x ∂μ) - (∫ ω, fderiv ℝ (f ω) x ∂μ) (y - x)‖ₑ
      ≤ C * ‖y - x‖ₑ * ‖y - x‖ₑ := by
    intro y hy
    have hs : segment ℝ x y ⊆ ball x ε := (convex_ball x ε).segment_subset (mem_ball_self hε) hy
    have hDi := hD.integrable hdm hx
    have hi1 : Integrable (fun ω => f ω y - f ω x) μ :=
      (h.integrable hm (hb hy)).sub (h.integrable hm hx)
    have hi2 : Integrable (fun ω => fderiv ℝ (f ω) x (y - x)) μ :=
      (ContinuousLinearMap.apply ℝ F (y - x)).integrable_comp hDi
    rw [ContinuousLinearMap.integral_apply hDi, ← integral_sub (h.integrable hm (hb hy))
      (h.integrable hm hx), ← integral_sub hi1 hi2]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    let g : Ω → E → F := fun ω z => f ω z - fderiv ℝ (f ω) x z
    have hg : ∀ ω, ContDiffOn ℝ 1 (g ω) O := fun ω =>
      (hf1 ω).sub (fderiv ℝ (f ω) x).contDiff.contDiffOn
    have hgm : ∀ z ∈ O, Measurable fun ω => g ω z := fun z hz =>
      (hm z hz).sub ((hdm x hx).apply_continuousLinearMap z)
    have hgd : ∀ ω, ∀ z ∈ O, fderiv ℝ (g ω) z = fderiv ℝ (f ω) z - fderiv ℝ (f ω) x := by
      intro ω z hz
      have h1 := ((hf1 ω).differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds hz)
      exact (h1.hasFDerivAt.sub (fderiv ℝ (f ω) x).hasFDerivAt).fderiv
    have hle := lintegral_incr_le (μ := μ) (C := C * ‖y - x‖ₑ) hO hg hgm (hs.trans hb) (fun z hz => by
      have hs' : segment ℝ x z ⊆ ball x ε :=
        (convex_ball x ε).segment_subset (mem_ball_self hε) (hs hz)
      have h2 := lintegral_incr_le (μ := μ) (C := C) hO hd1 hdm (hs'.trans hb) (fun w hw => by
        have := hbd w (hs' hw) 2 le_rfl
        simpa only [← enorm_iteratedFDeriv_one, enorm_iteratedFDeriv_fderiv] using this)
      calc ∫⁻ ω, ‖fderiv ℝ (g ω) z‖ₑ ∂μ = ∫⁻ ω, ‖fderiv ℝ (f ω) z - fderiv ℝ (f ω) x‖ₑ ∂μ := by
            simp only [fun ω => hgd ω z (hb (hs hz))]
        _ ≤ C * ‖z - x‖ₑ := h2
        _ ≤ C * ‖y - x‖ₑ := by
            gcongr
            rw [← ofReal_norm, ← ofReal_norm]
            refine ENNReal.ofReal_le_ofReal ?_
            obtain ⟨s, hs01, rfl⟩ := by rw [segment_eq_image'] at hz; exact hz
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs01.1]
            exact mul_le_of_le_one_left (norm_nonneg _) hs01.2)
    refine le_trans (lintegral_mono fun ω => le_of_eq ?_) hle
    simp only [g, map_sub]
    congr 1
    abel
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have h1 : ∀ᶠ t : E in 𝓝 0, C.toReal * ‖t‖ ≤ c := by
    have : Tendsto (fun t : E => C.toReal * ‖t‖) (𝓝 0) (𝓝 0) := by
      have : Continuous fun t : E => C.toReal * ‖t‖ := by fun_prop
      simpa using this.tendsto 0
    exact this.eventually (eventually_le_nhds hc)
  filter_upwards [h1, ball_mem_nhds (0 : E) hε] with t ht hte
  have h2 := key (x + t) (by simpa using hte)
  rw [add_sub_cancel_left] at h2
  have h3 := ENNReal.toReal_mono (by finiteness) h2
  simp only [toReal_enorm, ENNReal.toReal_mul] at h3
  exact h3.trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

end Step

/-- **Smoothness of parameter integrals.** -/
theorem contDiffOn_integral [SFinite μ] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {O : Set E} (hO : IsOpen O) (k : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      [MeasurableSpace F] [BorelSpace F] {f : Ω → E → F},
      (∀ ω, ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (f ω) O) → (∀ x ∈ O, Measurable fun ω => f ω x) →
      LocL1 μ O f (k + 1) → ContDiffOn ℝ (k : WithTop ℕ∞) (fun x => ∫ ω, f ω x ∂μ) O := by
  induction k with
  | zero =>
    intro F _ _ _ _ _ f hf hm h
    exact contDiffOn_zero.2 (continuousOn_integral hO (fun ω => by simpa using hf ω) hm h)
  | succ k ih =>
    intro F _ _ _ _ _ f hf hm h
    borelize (E →L[ℝ] F)
    have h2 : ∀ ω, ContDiffOn ℝ 2 (f ω) O := fun ω => (hf ω).of_le (by exact_mod_cast (by omega : 2 ≤ k + 1 + 1))
    have hd : ∀ x ∈ O, HasFDerivAt (fun x => ∫ ω, f ω x ∂μ) (∫ ω, fderiv ℝ (f ω) x ∂μ) x := fun x hx =>
      hasFDerivAt_integral hO h2 hm (h.mono (by omega)) hx
    have hk := ih (f := fun ω => fderiv ℝ (f ω))
      (fun ω => (hf ω).fderiv_of_isOpen hO (by exact_mod_cast le_rfl))
      (fun x hx => measurable_fderiv_param hO (fun ω => (h2 ω).differentiableOn two_ne_zero) hm hx) h.fderiv
    rw [show (((k + 1 : ℕ)) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_fderiv_of_isOpen hO]
    refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact hk.congr fun x hx => (hd x hx).fderiv

/-- The derivatives of the integral are bounded by the integrals of the derivatives. -/
theorem enorm_iteratedFDeriv_integral_le [SFinite μ] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {O : Set E} (hO : IsOpen O) (k : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      [MeasurableSpace F] [BorelSpace F] {f : Ω → E → F},
      (∀ ω, ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (f ω) O) → (∀ x ∈ O, Measurable fun ω => f ω x) →
      LocL1 μ O f (k + 1) → ∀ x ∈ O, ‖iteratedFDeriv ℝ k (fun x => ∫ ω, f ω x ∂μ) x‖ₑ ≤
        ∫⁻ ω, ‖iteratedFDeriv ℝ k (f ω) x‖ₑ ∂μ := by
  induction k with
  | zero =>
    intro F _ _ _ _ _ f hf hm h x hx
    simp only [enorm_iteratedFDeriv_zero']
    exact enorm_integral_le_lintegral_enorm _
  | succ k ih =>
    intro F _ _ _ _ _ f hf hm h x hx
    borelize (E →L[ℝ] F)
    have h2 : ∀ ω, ContDiffOn ℝ 2 (f ω) O := fun ω => (hf ω).of_le (by exact_mod_cast (by omega : 2 ≤ k + 1 + 1))
    have hd : ∀ x ∈ O, HasFDerivAt (fun x => ∫ ω, f ω x ∂μ) (∫ ω, fderiv ℝ (f ω) x ∂μ) x := fun x hx =>
      hasFDerivAt_integral hO h2 hm (h.mono (by omega)) hx
    have hk := ih (f := fun ω => fderiv ℝ (f ω))
      (fun ω => (hf ω).fderiv_of_isOpen hO (by exact_mod_cast le_rfl))
      (fun x hx => measurable_fderiv_param hO (fun ω => (h2 ω).differentiableOn two_ne_zero) hm hx) h.fderiv x hx
    simp only [enorm_iteratedFDeriv_fderiv] at hk
    refine le_trans (le_of_eq ?_) hk
    rw [← enorm_iteratedFDeriv_fderiv]
    have he : fderiv ℝ (fun x => ∫ ω, f ω x ∂μ) =ᶠ[𝓝 x] fun x => ∫ ω, fderiv ℝ (f ω) x ∂μ := by
      filter_upwards [hO.mem_nhds hx] with y hy using (hd y hy).fderiv
    rw [he.iteratedFDeriv ℝ k |>.eq_of_nhds]

end IGBlueprint.Lib.ExtZhan
