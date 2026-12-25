import IGBlueprint.Lib.PrintedR4APaste
import IGBlueprint.Lib.PrintedR4AFacts
import InteractingSLE.Spec.Ito.Coordinates
import InteractingSLE.Spec.Sec7.LocalExtGChart
import InteractingSLE.Foundations.Complex.DerivLog

/-!
# The martingale of a window, obtained from the ordinary one

Let `ψ` be a smooth compactly supported function whose support stays away from the hull up to a
stopping time, and `φ` a test function. The exponential

`exp (∫ 𝔥_r ψ + E_r(ψ,ψ)/2 + i ∫ 𝔥_r φ + i E_r(ψ,φ) - E_r(φ,φ)/2)`

is a martingale at stopping times before that one. It comes from the ordinary martingale
`cfAt` with the test function `s ψ + φ`, continued analytically in `s` to `s = -i`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Topology Metric Complex
open QuantumZipper InteractingSLE InteractingSLE.GB7a InteractingSLE.Coupling LQGMetric GFF
open InteractingSLE.Ito InnerProductSpace
open scoped NNReal ENNReal ComplexConjugate Real ContDiff Laplacian

namespace IGBlueprint.PrintedIV.R4A

/-! ### Analytic continuation in one real parameter -/

section Continuation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Five bounded measurable coefficients of a quadratic exponent. -/
structure Coef (μ : Measure Ω) (K : ℝ) (a b c d e : Ω → ℝ) : Prop where
  ma : AEMeasurable a μ
  mb : AEMeasurable b μ
  mc : AEMeasurable c μ
  md : AEMeasurable d μ
  me : AEMeasurable e μ
  bound : ∀ᵐ o ∂μ, |a o| ≤ K ∧ |b o| ≤ K ∧ |c o| ≤ K ∧ |d o| ≤ K ∧ |e o| ≤ K

/-- The exponential of a quadratic in the parameter `s`. -/
def quadExp (a b c d e : Ω → ℝ) (s : ℂ) (o : Ω) : ℂ :=
  cexp (I * (s * a o + b o) - (s ^ 2 * c o + 2 * s * d o + e o) / 2)

variable {K : ℝ} {a b c d e : Ω → ℝ}

theorem Coef.aesm_quadExp (h : Coef μ K a b c d e) (s : ℂ) :
    AEStronglyMeasurable (quadExp a b c d e s) μ := by
  have hm : ∀ f : Ω → ℝ, AEMeasurable f μ → AEMeasurable (fun o => (f o : ℂ)) μ :=
    fun f hf => Complex.measurable_ofReal.comp_aemeasurable hf
  refine (Complex.measurable_exp.comp_aemeasurable ?_).aestronglyMeasurable
  exact ((((hm a h.ma).const_mul s).add (hm b h.mb)).const_mul I).sub
    (((((hm c h.mc).const_mul (s ^ 2)).add ((hm d h.md).const_mul (2 * s))).add
      (hm e h.me)).div_const 2)

theorem norm_quadExp_le {s : ℂ} {R : ℝ} (hs : ‖s‖ ≤ R) {o : Ω}
    (h : |a o| ≤ K ∧ |b o| ≤ K ∧ |c o| ≤ K ∧ |d o| ≤ K ∧ |e o| ≤ K) :
    ‖quadExp a b c d e s o‖ ≤ Real.exp (R * K + K + (R ^ 2 * K + 2 * R * K + K) / 2) := by
  obtain ⟨ha, hb, hc, hd, he⟩ := h
  have hK : 0 ≤ K := (abs_nonneg _).trans ha
  have hR : 0 ≤ R := (norm_nonneg _).trans hs
  have hn : ∀ x : ℝ, |x| ≤ K → ‖(x : ℂ)‖ ≤ K := fun x hx => by
    rwa [Complex.norm_real, Real.norm_eq_abs]
  rw [quadExp, Complex.norm_exp]
  refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ((norm_sub_le _ _).trans
    (add_le_add ?_ ?_)))
  · rw [norm_mul, Complex.norm_I, one_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hn _ hb))
    rw [norm_mul]
    exact mul_le_mul hs (hn _ ha) (norm_nonneg _) hR
  · rw [norm_div, RCLike.norm_ofNat]
    refine div_le_div_of_nonneg_right ?_ zero_le_two
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_))
      (hn _ he))
    · rw [norm_mul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hs 2) (hn _ hc) (norm_nonneg _)
        (pow_nonneg hR 2)
    · rw [norm_mul, norm_mul, RCLike.norm_ofNat]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hs zero_le_two) (hn _ hd) (norm_nonneg _)
        (mul_nonneg zero_le_two hR)

theorem Coef.differentiable_integral [IsFiniteMeasure μ] (h : Coef μ K a b c d e) :
    Differentiable ℂ (fun s => ∫ o, quadExp a b c d e s o ∂μ) := by
  intro s₀
  set R := ‖s₀‖ + 1 with hR
  set C := Real.exp (R * K + K + (R ^ 2 * K + 2 * R * K + K) / 2) with hC
  have hball : ∀ s ∈ ball s₀ 1, ‖s‖ ≤ R := by
    intro s hs
    rw [mem_ball_iff_norm] at hs
    have := norm_le_norm_add_norm_sub' s s₀
    linarith
  set F' : ℂ → Ω → ℂ := fun s o => quadExp a b c d e s o * (I * a o - (s * c o + d o)) with hF'
  have hF'm : AEStronglyMeasurable (F' s₀) μ := by
    have hm : ∀ f : Ω → ℝ, AEMeasurable f μ → AEMeasurable (fun o => (f o : ℂ)) μ :=
      fun f hf => Complex.measurable_ofReal.comp_aemeasurable hf
    exact (h.aesm_quadExp s₀).mul
      (((hm a h.ma).const_mul I).sub (((hm c h.mc).const_mul s₀).add
        (hm d h.md))).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := quadExp a b c d e)
    (F' := F') (bound := fun _ => C * (K + (R * K + K))) (s := ball s₀ 1) (x₀ := s₀)
    (ball_mem_nhds _ one_pos) (Eventually.of_forall fun s => h.aesm_quadExp s) ?_ hF'm ?_
    (integrable_const _) ?_).2.differentiableAt
  · refine Integrable.mono' (integrable_const C) (h.aesm_quadExp s₀) ?_
    filter_upwards [h.bound] with o hω
    exact norm_quadExp_le (by linarith [norm_nonneg s₀]) hω
  · filter_upwards [h.bound] with o hω s hs
    have hn : ∀ x : ℝ, |x| ≤ K → ‖(x : ℂ)‖ ≤ K := fun x hx => by
      rwa [Complex.norm_real, Real.norm_eq_abs]
    rw [hF', norm_mul]
    refine mul_le_mul (norm_quadExp_le (hball s hs) hω) ?_ (norm_nonneg _) (Real.exp_nonneg _)
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add ?_
      (hn _ hω.2.2.2.1))))
    · rw [norm_mul, Complex.norm_I, one_mul]; exact hn _ hω.1
    · rw [norm_mul]
      exact mul_le_mul (hball s hs) (hn _ hω.2.2.1) (norm_nonneg _)
        ((norm_nonneg _).trans (hball s hs))
  · refine Eventually.of_forall fun o s _ => ?_
    have h1 : HasDerivAt (fun s : ℂ => I * (s * a o + b o) -
        (s ^ 2 * c o + 2 * s * d o + e o) / 2) (I * a o - (s * c o + d o)) s := by
      have hA := (((hasDerivAt_id s).mul_const (a o : ℂ)).add_const (b o : ℂ)).const_mul I
      have hB := ((((hasDerivAt_pow 2 s).mul_const (c o : ℂ)).add
        (((hasDerivAt_id s).const_mul (2 : ℂ)).mul_const (d o : ℂ))).add_const
        (e o : ℂ)).div_const 2
      refine (hA.sub hB).congr_deriv ?_
      push_cast
      ring
    exact h1.cexp

/-- **Continuation.** Two families of quadratic exponentials with the same expectation for every
real parameter have the same expectation at `s = -i`. -/
theorem integral_quadExp_neg_I [IsFiniteMeasure μ] {K' : ℝ} {a' b' c' d' e' : Ω → ℝ}
    (h : Coef μ K a b c d e) (h' : Coef μ K' a' b' c' d' e')
    (heq : ∀ s : ℝ, ∫ o, quadExp a b c d e s o ∂μ = ∫ o, quadExp a' b' c' d' e' s o ∂μ) :
    ∫ o, quadExp a b c d e (-I) o ∂μ = ∫ o, quadExp a' b' c' d' e' (-I) o ∂μ := by
  have hA : ∀ {g : ℂ → ℂ}, Differentiable ℂ g → AnalyticOnNhd ℂ g univ := fun hg =>
    hg.differentiableOn.analyticOnNhd isOpen_univ
  have hfr : ∃ᶠ s in 𝓝[≠] (0 : ℂ), ∫ o, quadExp a b c d e s o ∂μ =
      ∫ o, quadExp a' b' c' d' e' s o ∂μ := by
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
          nhdsWithin_le_nhds
      · exact eventually_mem_nhdsWithin.mono fun x hx => by simpa using hx
    exact ht.frequently (Eventually.of_forall heq).frequently
  exact (hA h.differentiable_integral).eqOn_of_preconnected_of_frequently_eq
    (hA h'.differentiable_integral) isPreconnected_univ (mem_univ 0) hfr (mem_univ (-I))

theorem quadExp_neg_I (o : Ω) : quadExp a b c d e (-I) o =
    cexp (a o + (c o : ℂ) / 2 + I * b o + I * d o - (e o : ℂ) / 2) := by
  rw [quadExp]
  congr 1
  linear_combination (-(a o : ℂ) - (c o : ℂ) / 2) * I_sq

end Continuation

/-! ### Potential and energy after the flow -/

/-- The pairing of the mean `m` with `a`. -/
def flowMean (m a : ℂ → ℝ) : ℝ := ∫ y in H, m y * a y

/-- The energy pairing of `a` and `b` after the flow. -/
def flowPair (W : ℝ → ℝ) (t : ℝ) (a b : ℂ → ℝ) : ℝ := ∫ y in H, a y * flowPot W t b y

/-- The size of the potential of a bounded function supported in the ball of radius `R`. -/
def potSize (R : ℝ) : ℝ := ∫ u, potDom 1 R R u

theorem potSize_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ potSize R := by
  refine integral_nonneg fun u => indicator_nonneg (fun v _ => ?_) _
  have : 0 ≤ Real.log (1 + 2 * R) := Real.log_nonneg (by linarith)
  exact mul_nonneg zero_le_one (add_nonneg this (logBump_nonneg _))

section Energy

variable {W : ℝ → ℝ} {t M M' R : ℝ} {a b c : ℂ → ℝ}

theorem greenH_zero_left (x : ℂ) : greenH 0 x = 0 := by
  simp [greenH]

theorem greenH_comm' (x y : ℂ) : greenH x y = greenH y x := by
  have h1 : ‖x - conj y‖ = ‖y - conj x‖ := by
    rw [← Complex.norm_conj, map_sub, conj_conj, norm_sub_rev]
  rw [greenH, greenH, h1, norm_sub_rev x y]

theorem flowPot_of_notMem (b : ℂ → ℝ) {w : ℂ} (hw : w ∉ H \ fwdHull W t) :
    flowPot W t b w = 0 := by
  rw [flowPot]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  simp [flowExt, indicator_of_notMem hw, greenH_zero_left]

theorem abs_flowPot_le (h : FlowTest W t b M R) (hW : Continuous W) (ht : 0 ≤ t) {w : ℂ}
    (hw : w ∈ H → ‖w‖ ≤ R) : |flowPot W t b w| ≤ M * potSize R := by
  by_cases hwU : w ∈ H \ fwdHull W t
  swap
  · rw [flowPot_of_notMem b hwU, abs_zero]
    exact mul_nonneg h.M0 (potSize_nonneg h.R0)
  have hfun : potDom M R R = fun u => M * potDom 1 R R u := by
    funext u
    simp only [potDom, one_mul]
    by_cases hu : u ∈ closedBall (0 : ℂ) (R + R)
    · rw [indicator_of_mem hu, indicator_of_mem hu]
    · rw [indicator_of_notMem hu, indicator_of_notMem hu, mul_zero]
  have h1 : ‖∫ u, potShift W t b w u‖ ≤ ∫ u, potDom M R R u := by
    refine norm_integral_le_of_norm_le (integrable_potDom M R R) ?_
    filter_upwards [Measure.ae_ne volume (0 : ℂ)] with u hu
    exact norm_potShift_le h hW ht hwU hu (hw hwU.1)
  rw [hfun, integral_const_mul] at h1
  rwa [flowPot_eq_integral_shift, ← Real.norm_eq_abs]

theorem integrableOn_potInner (h : FlowTest W t b M R) (hW : Continuous W) (ht : 0 ≤ t) (w : ℂ) :
    IntegrableOn (fun y => greenH (flowExt W t w) (flowExt W t y) * b y) H := by
  have hHm : MeasurableSet H := (isOpen_lt continuous_const continuous_im).measurableSet
  by_cases hwU : w ∈ H \ fwdHull W t
  swap
  · simp only [flowExt, indicator_of_notMem hwU, greenH_zero_left, zero_mul]
    exact integrableOn_zero
  have hm : Measurable fun y => greenH (flowExt W t w) (flowExt W t y) * b y :=
    ((measurable_greenH_flow hW ht).comp (measurable_prodMk_left (x := w))).mul h.cont.measurable
  have hint : Integrable (potShift W t b w) := by
    refine Integrable.mono' (integrable_potDom M R ‖w‖)
      ((hm.indicator hHm).comp (measurable_const_add w)).aestronglyMeasurable ?_
    filter_upwards [Measure.ae_ne volume (0 : ℂ)] with u hu
    exact norm_potShift_le h hW ht hwU hu le_rfl
  have h2 := hint.comp_sub_right w
  refine (integrable_indicator_iff hHm).1 (h2.congr (Eventually.of_forall fun y => ?_))
  simp only [potShift, add_sub_cancel]

theorem stronglyMeasurable_flowPot (h : FlowTest W t b M R) (hW : Continuous W) (ht : 0 ≤ t) :
    StronglyMeasurable (flowPot W t b) := by
  have hm : Measurable fun q : ℂ × ℂ =>
      greenH (flowExt W t q.1) (flowExt W t q.2) * b q.2 :=
    (measurable_greenH_flow hW ht).mul (h.cont.measurable.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right'

/-- Outer integrability: a bounded function with the same support data against the potential. -/
theorem integrableOn_pair (ha : FlowTest W t a M' R) (hb : FlowTest W t b M R) (hW : Continuous W)
    (ht : 0 ≤ t) : IntegrableOn (fun y => a y * flowPot W t b y) H := by
  have hHm : MeasurableSet H := (isOpen_lt continuous_const continuous_im).measurableSet
  have hdom : Integrable ((closedBall (0 : ℂ) R).indicator fun _ => M' * (M * potSize R)) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (hs := measure_closedBall_lt_top.ne))
  refine Integrable.mono' hdom.integrableOn
    (ha.cont.aestronglyMeasurable.mul
      (stronglyMeasurable_flowPot hb hW ht).aestronglyMeasurable).restrict ?_
  refine Eventually.of_forall fun y => ?_
  have h0 : 0 ≤ (closedBall (0 : ℂ) R).indicator (fun _ => M' * (M * potSize R)) y :=
    indicator_nonneg (fun _ _ => mul_nonneg ha.M0 (mul_nonneg hb.M0 (potSize_nonneg hb.R0))) _
  rcases eq_or_ne (a y) 0 with hz | hz
  · rwa [hz, zero_mul, norm_zero]
  have hy : ‖y‖ ≤ R := ha.supp y hz
  rw [indicator_of_mem (mem_closedBall_zero_iff.2 hy), norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact mul_le_mul (ha.bound y) (abs_flowPot_le hb hW ht fun _ => hy) (abs_nonneg _) ha.M0

theorem abs_flowPair_le (hb : FlowTest W t b M R) (hW : Continuous W) (ht : 0 ≤ t)
    (ha : ∀ y, a y ≠ 0 → ‖y‖ ≤ R) {a₀ : ℂ → ℝ} (ha₀ : IntegrableOn a₀ H)
    (hle : ∀ y, |a y| ≤ a₀ y) : |flowPair W t a b| ≤ (∫ y in H, a₀ y) * (M * potSize R) := by
  rw [flowPair, ← Real.norm_eq_abs, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (ha₀.mul_const _) (Eventually.of_forall fun y => ?_)
  have h0 : 0 ≤ a₀ y := (abs_nonneg _).trans (hle y)
  rcases eq_or_ne (a y) 0 with hz | hz
  · rw [hz, zero_mul, norm_zero]
    exact mul_nonneg h0 (mul_nonneg hb.M0 (potSize_nonneg hb.R0))
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul (hle y) (abs_flowPot_le hb hW ht fun _ => ha y hz) (abs_nonneg _) h0

theorem _root_.IGBlueprint.PrintedIV.FlowTest.abs' (h : FlowTest W t b M R) : FlowTest W t (fun y => |b y|) M R where
  cont := h.cont.abs
  bound w := by rw [abs_abs]; exact h.bound w
  supp w hw := h.supp w fun h0 => hw (by simp [h0])
  hull w hw hw' := by simp [h.hull w hw hw']
  R0 := h.R0

theorem flowPair_comm (ha : FlowTest W t a M' R) (hb : FlowTest W t b M R) (hW : Continuous W)
    (ht : 0 ≤ t) : flowPair W t a b = flowPair W t b a := by
  have hHm : MeasurableSet H := (isOpen_lt continuous_const continuous_im).measurableSet
  set F : ℂ → ℂ → ℝ := fun y z => a y * (greenH (flowExt W t y) (flowExt W t z) * b z) with hF
  have hFm : Measurable (Function.uncurry F) :=
    (ha.cont.measurable.comp measurable_fst).mul
      ((measurable_greenH_flow hW ht).mul (hb.cont.measurable.comp measurable_snd))
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict H).prod (volume.restrict H)) := by
    refine (integrable_prod_iff hFm.aestronglyMeasurable).2 ⟨Eventually.of_forall fun y => ?_, ?_⟩
    · exact (integrableOn_potInner hb hW ht y).const_mul (a y)
    · refine (integrableOn_pair ha.abs' hb.abs' hW ht).congr (Eventually.of_forall fun y => ?_)
      simp only [Function.uncurry_apply_pair, hF, flowPot, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume y)] with z hz
      have hG : 0 ≤ greenH (flowExt W t y) (flowExt W t z) * |b z| := by
        rcases eq_or_ne (b z) 0 with h0 | h0
        · simp [h0]
        refine mul_nonneg ?_ (abs_nonneg _)
        by_cases hyU : y ∈ H \ fwdHull W t
        swap
        · simp [flowExt, indicator_of_notMem hyU, greenH_zero_left]
        by_cases hzU : z ∈ H \ fwdHull W t
        swap
        · rw [greenH_comm']
          simp [flowExt, indicator_of_notMem hzU, greenH_zero_left]
        rw [flowExt_of_mem hyU, flowExt_of_mem hzU]
        exact (greenH_fwdMap_le hW ht hyU hzU hz.symm).1
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      congr 1
      conv_lhs => rw [← abs_of_nonneg hG, abs_mul, abs_abs]
  have h1 : flowPair W t a b = ∫ y in H, ∫ z in H, F y z := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hF, flowPot, integral_const_mul]
  have h2 : flowPair W t b a = ∫ z in H, ∫ y in H, F y z := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [flowPot, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hF]
    rw [greenH_comm']
    ring
  rw [h1, h2]
  exact integral_integral_swap hint

theorem flowPot_lin (ha : FlowTest W t a M' R) (hb : FlowTest W t b M R) (hW : Continuous W)
    (ht : 0 ≤ t) (s : ℝ) (w : ℂ) :
    flowPot W t (fun y => s * a y + b y) w = s * flowPot W t a w + flowPot W t b w := by
  simp only [flowPot]
  rw [← integral_const_mul, ← integral_add
    ((integrableOn_potInner ha hW ht w).const_mul s) (integrableOn_potInner hb hW ht w)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  ring

theorem _root_.IGBlueprint.PrintedIV.FlowTest.lin (ha : FlowTest W t a M' R) (hb : FlowTest W t b M R) (s : ℝ) :
    FlowTest W t (fun y => s * a y + b y) (|s| * M' + M) R where
  cont := (continuous_const.mul ha.cont).add hb.cont
  bound w := by
    refine (abs_add_le _ _).trans (add_le_add ?_ (hb.bound w))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ha.bound w) (abs_nonneg _)
  supp w hw := by
    by_cases h : a w = 0
    · exact hb.supp w (by simpa [h] using hw)
    · exact ha.supp w h
  hull w hw hw' := by simp [ha.hull w hw hw', hb.hull w hw hw']
  R0 := ha.R0

theorem flowPair_quad (ha : FlowTest W t a M' R) (hb : FlowTest W t b M R) (hW : Continuous W)
    (ht : 0 ≤ t) (s : ℝ) :
    flowPair W t (fun y => s * a y + b y) (fun y => s * a y + b y) =
      s ^ 2 * flowPair W t a a + 2 * s * flowPair W t a b + flowPair W t b b := by
  have hρ := ha.lin hb s
  have hlin : ∀ {c : ℂ → ℝ} {N : ℝ}, FlowTest W t c N R →
      flowPair W t c (fun y => s * a y + b y) = s * flowPair W t c a + flowPair W t c b := by
    intro c N hc
    simp only [flowPair]
    rw [← integral_const_mul, ← integral_add ((integrableOn_pair hc ha hW ht).const_mul s)
      (integrableOn_pair hc hb hW ht)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [flowPot_lin ha hb hW ht]
    ring
  rw [hlin hρ, flowPair_comm hρ ha hW ht, flowPair_comm hρ hb hW ht, hlin ha, hlin hb,
    flowPair_comm hb ha hW ht]
  ring

end Energy

/-! ### The mean -/

section Mean

variable {κ : ℝ} {W : ℝ → ℝ} {t M R Bm : ℝ} {a : ℂ → ℝ} {m u : ℂ → ℝ}

theorem continuousOn_couplingMean (hW : Continuous W) (ht : 0 ≤ t)
    (hu : InnerProductSpace.HarmonicOnNhd u H) :
    ContinuousOn (couplingMean κ W t u) (H \ fwdHull W t) := by
  have h1 : ContinuousOn (fun y => u (fwdMap W t y)) (H \ fwdHull W t) := by
    refine ContinuousOn.comp (t := H) (fun v hv => (hu v hv).1.continuousAt.continuousWithinAt)
      (FwdHolo.differentiableOn_fwdMap hW ht).continuousOn fun v hv => ?_
    exact FwdHolo.mapsTo_fwdMap hW ht hv
  have h2 : ContinuousOn (fun y => chiC κ * (logDerivFwd W t y).im) (H \ fwdHull W t) :=
    fun v hv => (continuousAt_const.mul (Complex.continuous_im.continuousAt.comp
      (continuousAt_logDerivFwd hW ht hv))).continuousWithinAt
  exact h1.sub h2

theorem integrableOn_mean (ha : FlowTest W t a M R) (hW : Continuous W) (ht : 0 ≤ t)
    (hm : ContinuousOn m (H \ fwdHull W t))
    (hb : ∀ y ∈ H \ fwdHull W t, a y ≠ 0 → |m y| ≤ Bm) {a₀ : ℂ → ℝ} (ha₀ : IntegrableOn a₀ H)
    (hle : ∀ y, |a y| ≤ a₀ y) (hB : 0 ≤ Bm) :
    IntegrableOn (fun y => m y * a y) H ∧ |flowMean m a| ≤ Bm * ∫ y in H, a₀ y := by
  have hHm : MeasurableSet H := (isOpen_lt continuous_const continuous_im).measurableSet
  have hUm : MeasurableSet (H \ fwdHull W t) := (FwdHolo.isOpen_compl_fwdHull hW ht).measurableSet
  have hmeas : AEStronglyMeasurable (fun y => m y * a y) (volume.restrict H) := by
    classical
    have h := ContinuousOn.measurable_piecewise (s := H \ fwdHull W t)
      (f := fun y => m y * a y) (g := fun _ => (0 : ℝ)) (hm.mul ha.cont.continuousOn)
      continuousOn_const hUm
    refine h.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem hHm] with y hy
    by_cases hyU : y ∈ H \ fwdHull W t
    · rw [piecewise_eq_of_mem _ _ _ hyU]
    · rw [piecewise_eq_of_notMem _ _ _ hyU, ha.hull y hy hyU, mul_zero]
  have hbound : ∀ᵐ y ∂volume.restrict H, ‖m y * a y‖ ≤ Bm * a₀ y := by
    filter_upwards [ae_restrict_mem hHm] with y hy
    have h0 : 0 ≤ a₀ y := (abs_nonneg _).trans (hle y)
    rcases eq_or_ne (a y) 0 with hz | hz
    · rw [hz, mul_zero, norm_zero]; exact mul_nonneg hB h0
    have hyU : y ∈ H \ fwdHull W t := by
      by_contra h; exact hz (ha.hull y hy h)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hb y hyU hz) (hle y) (abs_nonneg _) hB
  refine ⟨Integrable.mono' (ha₀.const_mul Bm) hmeas hbound, ?_⟩
  rw [flowMean, ← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (ha₀.const_mul Bm) hbound

end Mean

/-! ### The cutoff near the real line -/

/-- `ψ` cut off below the height `1 / (n + 1)`. -/
def cutUp (n : ℕ) (ψ : ℂ → ℝ) (y : ℂ) : ℝ := ψ y * Real.smoothTransition ((n + 1) * y.im - 1)

section Cut

variable {n : ℕ} {ψ : ℂ → ℝ}

theorem abs_cutUp_le (y : ℂ) : |cutUp n ψ y| ≤ |ψ y| := by
  rw [cutUp, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)

theorem contDiff_cutUp (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (cutUp n ψ) :=
  hψ.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul Complex.imCLM.contDiff).sub contDiff_const))

theorem tsupport_cutUp_subset : tsupport (cutUp n ψ) ⊆ tsupport ψ ∩ H := by
  have h1 : tsupport (cutUp n ψ) ⊆ tsupport ψ := closure_mono fun y hy h => hy (by
    simp [cutUp, h])
  have h2 : tsupport (cutUp n ψ) ⊆ {y : ℂ | (1 : ℝ) / (n + 1) ≤ y.im} := by
    refine closure_minimal (fun y hy => ?_) (isClosed_le continuous_const continuous_im)
    have h : 0 < (n + 1 : ℝ) * y.im - 1 := by
      by_contra hc
      exact hy (by simp [cutUp, Real.smoothTransition.zero_of_nonpos (not_lt.1 hc)])
    rw [mem_ofPred_eq, div_le_iff₀ (by positivity)]
    linarith
  refine fun y hy => ⟨h1 hy, show 0 < y.im from lt_of_lt_of_le (by positivity) (h2 hy)⟩

theorem tendsto_cutUp {y : ℂ} (hy : 0 < y.im) :
    Tendsto (fun n => cutUp n ψ y) atTop (𝓝 (ψ y)) := by
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / y.im)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h1 : 2 ≤ (n + 1 : ℝ) * y.im := by
    rw [div_le_iff₀ hy] at hN
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  rw [cutUp, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem _root_.IGBlueprint.PrintedIV.FlowTest.cutUp {W : ℝ → ℝ} {t M R : ℝ} (h : FlowTest W t ψ M R) (n : ℕ)
    (hψ : ContDiff ℝ ∞ ψ) : FlowTest W t (cutUp n ψ) M R where
  cont := (contDiff_cutUp hψ).continuous
  bound w := (abs_cutUp_le w).trans (h.bound w)
  supp w hw := h.supp w fun h0 => hw (by simp [R4A.cutUp, h0])
  hull w hw hw' := by simp [R4A.cutUp, h.hull w hw hw']
  R0 := h.R0

/-- The cutoff as a test function of the upper half plane. -/
def cutTest (n : ℕ) (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    TestOn upperHalfPlaneOpens :=
  ⟨cutUp n ψ, contDiff_cutUp hψ, hc.mono' fun _ h => (tsupport_cutUp_subset (subset_closure h)).1,
    fun _ h => (tsupport_cutUp_subset h).2⟩

theorem coe_cutTest (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ⇑(cutTest n ψ hψ hc) = cutUp n ψ := rfl

theorem contDiff_testOf {K : ℂ → ℝ} (hK : ContDiff ℝ ∞ K) : ContDiff ℝ ∞ (testOf K) := by
  have h : ∀ v : ℂ, ContDiff ℝ ∞ fun x => fderiv ℝ (fun y => fderiv ℝ K y v) x v := by
    intro v
    have h1 : ContDiff ℝ ∞ fun y => fderiv ℝ K y v :=
      (hK.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact (h1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have e : Δ K = fun x => fderiv ℝ (fun y => fderiv ℝ K y 1) x 1 +
      fderiv ℝ (fun y => fderiv ℝ K y I) x I :=
    funext fun x => laplacian_eq_dir (contDiff_infty.1 hK 2) x
  have h2 : ContDiff ℝ ∞ (Δ K) := by
    rw [e]; exact (h 1).add (h I)
  exact h2.neg.div_const _

end Cut

/-! ### The window identity -/

section Window

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {κ : ℝ} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {u : Ω → ℝ≥0 → ℂ → ℝ} {u₀ : ℂ → ℝ} {ψ : ℂ → ℝ}

/-- The pathwise conditions on a time of the window. -/
structure SafeAt (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (ψ φ : ℂ → ℝ) (N : ℝ) (o : Ω) (r : ℝ≥0) :
    Prop where
  life : (r : ℝ≥0∞) < ζ o
  disjψ : Disjoint (tsupport ψ) (fwdHull (fun s : ℝ => W s.toNNReal o) r)
  disjφ : Disjoint (tsupport φ) (fwdHull (fun s : ℝ => W s.toNNReal o) r)
  arg : ∀ y ∈ H \ fwdHull (fun s : ℝ => W s.toNNReal o) r, ψ y ≠ 0 ∨ φ y ≠ 0 →
    |(logDerivFwd (fun s : ℝ => W s.toNNReal o) r y).im| ≤ N

/-- The martingale of the window at the time `r`. -/
def windowExp (κ : ℝ) (W : ℝ≥0 → Ω → ℝ) (u : Ω → ℝ≥0 → ℂ → ℝ) (ψ φ : ℂ → ℝ) (r : Ω → ℝ≥0)
    (o : Ω) : ℂ :=
  let w : ℝ → ℝ := fun s => W s.toNNReal o
  let m : ℂ → ℝ := couplingMean κ w (r o) (u o (r o))
  cexp (flowMean m ψ + (flowPair w (r o) ψ ψ : ℂ) / 2 + I * flowMean m φ +
    I * flowPair w (r o) ψ φ - (flowPair w (r o) φ φ : ℂ) / 2)

/-- Up to a time before the lifetime, the path may be replaced by a continuous one. -/
theorem exists_continuous_drive {o : Ω}
    (hw : ContinuousOn (fun t => W t o) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ o}) (hw0 : W 0 o = 0)
    {r : ℝ≥0} (hr : (r : ℝ≥0∞) < ζ o) :
    ∃ v : ℝ → ℝ, Continuous v ∧ v 0 = 0 ∧
      fwdHull v r = fwdHull (fun s : ℝ => W s.toNNReal o) r ∧
      fwdMap v r = fwdMap (fun s : ℝ => W s.toNNReal o) r ∧
      logDerivFwd v r = logDerivFwd (fun s : ℝ => W s.toNNReal o) r := by
  obtain ⟨c, hrc, hcz⟩ := exists_between hr
  lift c to ℝ≥0 using hcz.ne_top
  have hrc' : (r : ℝ) < c := by exact_mod_cast ENNReal.coe_lt_coe.1 hrc
  have hc : ContinuousOn (fun s : ℝ => W s.toNNReal o) (Icc 0 (c : ℝ)) :=
    continuousOn_rpath (u := fun t => W t o) hw hcz
  refine ⟨clampDrv (fun s : ℝ => W s.toNNReal o) c, continuous_clampDrv c.coe_nonneg hc,
    by simp [clampDrv, hw0], ?_, ?_, ?_⟩
  · exact InteractingSLE.LocalExt.fwdHull_congr_of_eqOn_of_lt r.coe_nonneg hrc' clampDrv_eqOn
  · exact funext fun z => fwdMap_clampDrv_of_le hrc'.le
  · exact funext fun z => logDerivFwd_clampDrv_of_le r.coe_nonneg hrc'.le

theorem flowExt_congr {v w : ℝ → ℝ} {t : ℝ} (h1 : fwdHull v t = fwdHull w t)
    (h2 : fwdMap v t = fwdMap w t) : flowExt v t = flowExt w t := by
  rw [flowExt, flowExt, h1, h2]

theorem flowPair_congr {v w : ℝ → ℝ} {t : ℝ} (h1 : fwdHull v t = fwdHull w t)
    (h2 : fwdMap v t = fwdMap w t) (a b : ℂ → ℝ) : flowPair v t a b = flowPair w t a b := by
  simp only [flowPair, flowPot, flowExt_congr h1 h2]

/-- The energy of a test function off the hull is the pairing with its own potential. -/
theorem loewnerGreenEnergy_eq_flowPair {v : ℝ → ℝ} {t M R : ℝ} (φ : TestOn upperHalfPlaneOpens)
    (h : FlowTest v t φ M R) : loewnerGreenEnergy v t φ = flowPair v t φ φ := by
  have h0 : ∀ y ∉ H, φ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun h' =>
    hy (φ.tsupport_subset h')
  have hfl : ∀ y, φ y ≠ 0 → flowExt v t y = fwdMap v t y := fun y hy => by
    have hyH : y ∈ H := by
      by_contra hc; exact hy (h0 y hc)
    exact flowExt_of_mem (by_contra fun hc => hy (h.hull y hyH hc))
  rw [loewnerGreenEnergy, flowPair, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show ∫ z, φ y * greenH (fwdMap v t y) (fwdMap v t z) * φ z =
      φ y * flowPot v t φ y
    rcases eq_or_ne (φ y) 0 with hy | hy
    · simp [hy]
    rw [flowPot, ← integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero]
    swap
    · intro z hz; simp [h0 z hz]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    rcases eq_or_ne (φ z) 0 with hz | hz
    · simp [hz]
    simp only [hfl y hy, hfl z hz, mul_assoc]
  · intro y hy; simp [h0 y hy]

theorem setIntegral_mean_eq (m : ℂ → ℝ) (φ : TestOn upperHalfPlaneOpens) :
    ∫ z, m z * φ z = flowMean m φ := by
  rw [flowMean, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro y hy
  rw [image_eq_zero_of_notMem_tsupport (f := φ) fun h' => hy (φ.tsupport_subset h'), mul_zero]

/-- A measurable unit family of characteristic functions gives measurable mean and variance. -/
theorem aemeasurable_of_char {a c : Ω → ℝ} (h : ∀ θ : ℝ,
    AEStronglyMeasurable (fun o => cexp (I * θ * a o - θ ^ 2 * c o / 2)) P) :
    AEMeasurable a P ∧ AEMeasurable c P := by
  have hn : ∀ (θ : ℝ) (o : Ω), ‖cexp (I * θ * a o - θ ^ 2 * c o / 2)‖ =
      Real.exp (-(θ ^ 2 * c o / 2)) := fun θ o => by
    rw [Complex.norm_exp]
    congr 1
    have e : (I * θ * a o - θ ^ 2 * c o / 2 : ℂ) =
        ((-(θ ^ 2 * c o / 2) : ℝ) : ℂ) + ((θ * a o : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [e]
    simp [← ofReal_pow]
  constructor
  swap
  · have h1 := ((h 1).aemeasurable.norm.log).const_mul (-2 : ℝ)
    refine h1.congr (Eventually.of_forall fun o => ?_)
    simp only [hn, Real.log_exp]
    ring
  set θ : ℕ → ℝ := fun k => 1 / (k + 1) with hθ
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun k o => (θ k)⁻¹ * (cexp (I * θ k * a o - (θ k) ^ 2 * c o / 2)).arg)
    (fun k => ((Complex.measurable_arg.comp_aemeasurable (h (θ k)).aemeasurable).const_mul _))
    (Eventually.of_forall fun o => ?_)
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_ge |a o|
  filter_upwards [eventually_ge_atTop N] with k hk
  have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
  have hθ0 : 0 < θ k := by positivity
  have hsmall : |θ k * a o| ≤ 1 := by
    rw [abs_mul, abs_of_pos hθ0, hθ, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  have e : cexp (I * θ k * a o - (θ k) ^ 2 * c o / 2) =
      (Real.exp (-((θ k) ^ 2 * c o / 2)) : ℂ) * cexp (((θ k * a o : ℝ) : ℂ) * I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast; ring
  have hmem : θ k * a o ∈ Ioc (-π) π := by
    have := abs_le.1 hsmall
    have h3 := Real.pi_gt_three
    constructor <;> linarith
  rw [e, Complex.arg_real_mul _ (Real.exp_pos _), Complex.arg_exp_mul_I,
    (toIocMod_eq_self Real.two_pi_pos).2 (by
      rwa [show -π + 2 * π = π by ring]), inv_mul_cancel_left₀ hθ0.ne']

/-- The window identity, together with the integrability of the two sides. -/
theorem windowExp_facts (hF : CfFacts κ P 𝓕 W ζ u u₀) {B : ℝ}
    (hu : ∀ o s, ∀ y ∈ H, |u o s y| ≤ B) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (φ : TestOn upperHalfPlaneOpens) {N : ℝ} {σ τ : Ω → ℝ≥0}
    (hσ : IsStoppingTime (usualAugmentation 𝓕 P) fun o => (σ o : WithTop ℝ≥0))
    (hτ : IsStoppingTime (usualAugmentation 𝓕 P) fun o => (τ o : WithTop ℝ≥0))
    (hστ : ∀ o, σ o ≤ τ o) (hsσ : ∀ᵐ o ∂P, SafeAt W ζ ψ φ N o (σ o))
    (hsτ : ∀ᵐ o ∂P, SafeAt W ζ ψ φ N o (τ o))
    {S : Set Ω} (hS : MeasurableSet[hσ.measurableSpace] S) :
    (Integrable (windowExp κ W u ψ φ σ) (P.restrict S) ∧
        Integrable (windowExp κ W u ψ φ τ) (P.restrict S)) ∧
      ∫ o in S, windowExp κ W u ψ φ τ o ∂P = ∫ o in S, windowExp κ W u ψ φ σ o ∂P := by
  have := hF.prob
  have hHm : MeasurableSet H := (isOpen_lt continuous_const continuous_im).measurableSet
  -- deterministic bounds
  obtain ⟨Mψ, hMψ⟩ := hψc.exists_bound_of_continuous hψ.continuous
  obtain ⟨Mφ, hMφ⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.contDiff.continuous
  obtain ⟨Rψ, hRψ⟩ := hψc.isCompact.isBounded.exists_norm_le
  obtain ⟨Rφ, hRφ⟩ := φ.hasCompactSupport.isCompact.isBounded.exists_norm_le
  set R : ℝ := max (max Rψ Rφ) 0 with hR
  have hR0 : 0 ≤ R := le_max_right _ _
  set Bm : ℝ := |B| + |chiC κ| * |N| with hBm
  have hBm0 : 0 ≤ Bm := add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hψi : IntegrableOn (fun y => |ψ y|) H :=
    (hψ.continuous.integrable_of_hasCompactSupport hψc).abs.integrableOn
  have hφi : IntegrableOn (fun y => |φ y|) H :=
    (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).abs.integrableOn
  set Iψ := ∫ y in H, |ψ y| with hIψ
  set Iφ := ∫ y in H, |φ y| with hIφ
  have hIψ0 : 0 ≤ Iψ := integral_nonneg fun _ => abs_nonneg _
  have hIφ0 : 0 ≤ Iφ := integral_nonneg fun _ => abs_nonneg _
  have hMψ0 : 0 ≤ Mψ := (norm_nonneg _).trans (hMψ 0)
  have hMφ0 : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ 0)
  set Q := potSize R with hQ
  have hQ0 : 0 ≤ Q := potSize_nonneg hR0
  set K : ℝ := Bm * Iψ + Bm * Iφ + Iψ * (Mψ * Q) + Iψ * (Mφ * Q) + Iφ * (Mφ * Q) with hK
  have n1 : 0 ≤ Bm * Iψ := mul_nonneg hBm0 hIψ0
  have n2 : 0 ≤ Bm * Iφ := mul_nonneg hBm0 hIφ0
  have n3 : 0 ≤ Iψ * (Mψ * Q) := mul_nonneg hIψ0 (mul_nonneg hMψ0 hQ0)
  have n4 : 0 ≤ Iψ * (Mφ * Q) := mul_nonneg hIψ0 (mul_nonneg hMφ0 hQ0)
  have n5 : 0 ≤ Iφ * (Mφ * Q) := mul_nonneg hIφ0 (mul_nonneg hMφ0 hQ0)
  -- the five coefficients
  set w : Ω → ℝ → ℝ := fun o s => W s.toNNReal o with hw
  set m : (Ω → ℝ≥0) → Ω → ℂ → ℝ := fun r o => couplingMean κ (w o) (r o) (u o (r o)) with hm
  set ct : ℕ → TestOn upperHalfPlaneOpens := fun n => cutTest n ψ hψ hψc with hct
  set A : (Ω → ℝ≥0) → ℕ → Ω → ℝ := fun r n o => flowMean (m r o) (cutUp n ψ) with hA
  set Bf : (Ω → ℝ≥0) → Ω → ℝ := fun r o => flowMean (m r o) φ with hBf
  set Cf : (Ω → ℝ≥0) → ℕ → Ω → ℝ :=
    fun r n o => flowPair (w o) (r o) (cutUp n ψ) (cutUp n ψ) with hCf
  set Df : (Ω → ℝ≥0) → ℕ → Ω → ℝ := fun r n o => flowPair (w o) (r o) (cutUp n ψ) φ with hDf
  set Ef : (Ω → ℝ≥0) → Ω → ℝ := fun r o => flowPair (w o) (r o) φ φ with hEf
  -- what holds along a good path at a safe time
  have good : ∀ (r : Ω → ℝ≥0) (o : Ω),
      (ContinuousOn (fun t => W t o) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ o} ∧ W 0 o = 0) →
      SafeAt W ζ ψ φ N o (r o) →
      (∀ n, |A r n o| ≤ Bm * Iψ ∧ |Cf r n o| ≤ Iψ * (Mψ * Q) ∧ |Df r n o| ≤ Iψ * (Mφ * Q)) ∧
      |Bf r o| ≤ Bm * Iφ ∧ |Ef r o| ≤ Iφ * (Mφ * Q) ∧
      (∀ n (s : ℝ), cfAt κ W u (s • ct n + φ : TestOn upperHalfPlaneOpens) 1 r o =
        quadExp (A r n) (Bf r) (Cf r n) (Df r n) (Ef r) s o) ∧
      (∀ n, loewnerGreenEnergy (w o) (r o) (ct n) = Cf r n o) ∧
      loewnerGreenEnergy (w o) (r o) φ = Ef r o ∧
      (∀ n, loewnerGreenEnergy (w o) (r o) (ct n + φ : TestOn upperHalfPlaneOpens) =
        Cf r n o + 2 * Df r n o + Ef r o) ∧
      Tendsto (fun n => A r n o) atTop (𝓝 (flowMean (m r o) ψ)) ∧
      Tendsto (fun n => Cf r n o) atTop (𝓝 (flowPair (w o) (r o) ψ ψ)) ∧
      Tendsto (fun n => Df r n o) atTop (𝓝 (flowPair (w o) (r o) ψ φ)) := by
    intro r o hpath hs
    obtain ⟨v, hv, hv0, hK1, hK2, hK3⟩ := exists_continuous_drive hpath.1 hpath.2 hs.life
    set t : ℝ := (r o : ℝ) with ht'
    have ht : 0 ≤ t := (r o).coe_nonneg
    replace hK1 : fwdHull v t = fwdHull (w o) t := hK1
    replace hK2 : fwdMap v t = fwdMap (w o) t := hK2
    replace hK3 : logDerivFwd v t = logDerivFwd (w o) t := hK3
    have hPv : ∀ a b : ℂ → ℝ, flowPair (w o) t a b = flowPair v t a b :=
      fun a b => (flowPair_congr hK1 hK2 a b).symm
    have hEv : ∀ ρ : ℂ → ℝ, loewnerGreenEnergy (w o) t ρ = loewnerGreenEnergy v t ρ := fun ρ => by
      simp only [loewnerGreenEnergy, hK2]
    have hmv : m r o = couplingMean κ v t (u o (r o)) := by
      funext y
      show couplingMean κ (w o) t (u o (r o)) y = _
      simp only [couplingMean, hK2, hK3]
    have hzero : ∀ (f : ℂ → ℝ), Disjoint (tsupport f) (fwdHull (w o) t) →
        ∀ y ∈ H, y ∉ H \ fwdHull v t → f y = 0 := fun f hd y hy hy' =>
      image_eq_zero_of_notMem_tsupport fun h' => by
        refine Set.disjoint_left.1 hd h' ?_
        rw [← hK1]
        exact by_contra fun hc => hy' ⟨hy, hc⟩
    have hFψ : FlowTest v t ψ Mψ R :=
      { cont := hψ.continuous
        bound := fun y => hMψ y
        supp := fun y hy => (hRψ y (subset_closure hy)).trans
          ((le_max_left _ _).trans (le_max_left _ _))
        hull := hzero ψ hs.disjψ
        R0 := hR0 }
    have hFφ : FlowTest v t φ Mφ R :=
      { cont := φ.contDiff.continuous
        bound := fun y => hMφ y
        supp := fun y hy => (hRφ y (subset_closure hy)).trans
          ((le_max_right _ _).trans (le_max_left _ _))
        hull := hzero φ hs.disjφ
        R0 := hR0 }
    have hFn : ∀ n, FlowTest v t (cutUp n ψ) Mψ R := fun n => hFψ.cutUp n hψ
    have hmc : ContinuousOn (m r o) (H \ fwdHull v t) := by
      rw [hmv]; exact continuousOn_couplingMean hv ht (hF.harm o (r o))
    have hmb : ∀ y ∈ H \ fwdHull v t, ψ y ≠ 0 ∨ φ y ≠ 0 → |m r o y| ≤ Bm := by
      intro y hy hne
      have h1 : |u o (r o) (fwdMap v t y)| ≤ |B| :=
        (hu o (r o) _ (FwdHolo.mapsTo_fwdMap hv ht hy)).trans (le_abs_self _)
      have h2 : |(logDerivFwd v t y).im| ≤ |N| := by
        rw [hK3]
        exact (hs.arg y (by rwa [← hK1]) hne).trans (le_abs_self _)
      rw [hmv]
      refine (abs_sub _ _).trans (add_le_add h1 ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    have hmean : ∀ {a a₀ : ℂ → ℝ} {Ma : ℝ}, FlowTest v t a Ma R → IntegrableOn a₀ H →
        (∀ y, |a y| ≤ a₀ y) → (∀ y, a y ≠ 0 → ψ y ≠ 0 ∨ φ y ≠ 0) →
        IntegrableOn (fun y => m r o y * a y) H ∧ |flowMean (m r o) a| ≤ Bm * ∫ y in H, a₀ y :=
      fun ha ha₀ hle hsup => integrableOn_mean ha hv ht hmc
        (fun y hy h => hmb y hy (hsup y h)) ha₀ hle hBm0
    have hsupn : ∀ n y, cutUp n ψ y ≠ 0 → ψ y ≠ 0 ∨ φ y ≠ 0 := fun n y h =>
      Or.inl fun h0 => h (by simp [cutUp, h0])
    have hmn := fun n => hmean (hFn n) hψi (abs_cutUp_le) (hsupn n)
    have hmφ := hmean hFφ hφi (fun _ => le_rfl) (fun _ h => Or.inr h)
    have hsuppn : ∀ n y, cutUp n ψ y ≠ 0 → ‖y‖ ≤ R := fun n y h => (hFn n).supp y h
    have henergy : ∀ (s : ℝ) n,
        loewnerGreenEnergy (w o) t (s • ct n + φ : TestOn upperHalfPlaneOpens) =
          s ^ 2 * Cf r n o + 2 * s * Df r n o + Ef r o := by
      intro s n
      have hcoe : ⇑(s • ct n + φ : TestOn upperHalfPlaneOpens) =
          fun y => s * cutUp n ψ y + φ y := rfl
      have hFl : FlowTest v t (s • ct n + φ : TestOn upperHalfPlaneOpens) (|s| * Mψ + Mφ) R := by
        rw [hcoe]; exact (hFn n).lin hFφ s
      rw [hEv, loewnerGreenEnergy_eq_flowPair _ hFl, hcoe, flowPair_quad (hFn n) hFφ hv ht]
      simp only [hCf, hDf, hEf, ← ht', hPv]
    refine ⟨fun n => ⟨(hmn n).2, ?_, ?_⟩, hmφ.2, ?_, fun n s => ?_, fun n => ?_, ?_,
      fun n => ?_, ?_, ?_, ?_⟩
    · simp only [hCf, hPv, ← ht']
      exact abs_flowPair_le (hFn n) hv ht (hsuppn n) hψi (abs_cutUp_le)
    · simp only [hDf, hPv, ← ht']
      exact abs_flowPair_le hFφ hv ht (hsuppn n) hψi (abs_cutUp_le)
    · simp only [hEf, hPv, ← ht']
      exact abs_flowPair_le hFφ hv ht (fun y h => hFφ.supp y h) hφi fun _ => le_rfl
    · have hcoe : ⇑(s • ct n + φ : TestOn upperHalfPlaneOpens) =
          fun y => s * cutUp n ψ y + φ y := rfl
      have hsum : (∫ z, m r o z * (s • ct n + φ : TestOn upperHalfPlaneOpens) z) =
          s * A r n o + Bf r o := by
        rw [setIntegral_mean_eq, hcoe]
        simp only [flowMean, hA, hBf]
        rw [← integral_const_mul, ← integral_add ((hmn n).1.const_mul s) hmφ.1]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        ring
      have h1 := henergy s n
      simp only [hm, hw, ht'] at hsum h1
      rw [cfAt, quadExp, hsum, h1]
      congr 1
      push_cast
      ring
    · have hcoe : ⇑(ct n) = cutUp n ψ := rfl
      have hFl : FlowTest v t (ct n) Mψ R := by rw [hcoe]; exact hFn n
      rw [hEv, loewnerGreenEnergy_eq_flowPair _ hFl, hcoe]
      simp only [hCf, ← ht', hPv]
    · rw [hEv, loewnerGreenEnergy_eq_flowPair _ hFφ]
      simp only [hEf, ← ht', hPv]
    · have h1 := henergy 1 n
      rw [one_smul] at h1
      rw [h1]; ring
    · simp only [hA, flowMean]
      refine tendsto_integral_of_dominated_convergence (fun y => Bm * |ψ y|)
        (fun n => (hmn n).1.aestronglyMeasurable) (hψi.const_mul Bm) (fun n => ?_) ?_
      · filter_upwards [ae_restrict_mem hHm] with y hy
        rcases eq_or_ne (cutUp n ψ y) 0 with h0 | h0
        · rw [h0, mul_zero, norm_zero]; exact mul_nonneg hBm0 (abs_nonneg _)
        have hyU : y ∈ H \ fwdHull v t := by
          by_contra h; exact h0 ((hFn n).hull y hy h)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul (hmb y hyU (hsupn n y h0)) (abs_cutUp_le y) (abs_nonneg _) hBm0
      · filter_upwards [ae_restrict_mem hHm] with y hy
        exact (tendsto_cutUp hy).const_mul _
    · have hpot : ∀ y, Tendsto (fun n => flowPot v t (cutUp n ψ) y) atTop
          (𝓝 (flowPot v t ψ y)) := by
        intro y
        simp only [flowPot]
        refine tendsto_integral_of_dominated_convergence
          (fun z => ‖greenH (flowExt v t y) (flowExt v t z) * ψ z‖)
          (fun n => (integrableOn_potInner (hFn n) hv ht y).aestronglyMeasurable)
          (integrableOn_potInner hFψ hv ht y).norm (fun n => ?_) ?_
        · refine Eventually.of_forall fun z => ?_
          rw [norm_mul, norm_mul, Real.norm_eq_abs (cutUp n ψ z), Real.norm_eq_abs (ψ z)]
          exact mul_le_mul_of_nonneg_left (abs_cutUp_le z) (norm_nonneg _)
        · filter_upwards [ae_restrict_mem hHm] with z hz
          exact (tendsto_cutUp hz).const_mul _
      simp only [hCf, hPv, ← ht']
      simp only [flowPair]
      refine tendsto_integral_of_dominated_convergence (fun y => |ψ y| * (Mψ * Q))
        (fun n => (integrableOn_pair (hFn n) (hFn n) hv ht).aestronglyMeasurable)
        (hψi.mul_const _) (fun n => ?_) ?_
      · refine Eventually.of_forall fun y => ?_
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        rcases eq_or_ne (cutUp n ψ y) 0 with h0 | h0
        · rw [h0, abs_zero, zero_mul]
          exact mul_nonneg (abs_nonneg _) (mul_nonneg hMψ0 hQ0)
        exact mul_le_mul (abs_cutUp_le y)
          (abs_flowPot_le (hFn n) hv ht fun _ => hsuppn n y h0) (abs_nonneg _) (abs_nonneg _)
      · filter_upwards [ae_restrict_mem hHm] with y hy
        exact (tendsto_cutUp hy).mul (hpot y)
    · simp only [hDf, hPv, ← ht']
      simp only [flowPair]
      refine tendsto_integral_of_dominated_convergence (fun y => |ψ y| * (Mφ * Q))
        (fun n => (integrableOn_pair (hFn n) hFφ hv ht).aestronglyMeasurable)
        (hψi.mul_const _) (fun n => ?_) ?_
      · refine Eventually.of_forall fun y => ?_
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        rcases eq_or_ne (cutUp n ψ y) 0 with h0 | h0
        · rw [h0, abs_zero, zero_mul]
          exact mul_nonneg (abs_nonneg _) (mul_nonneg hMφ0 hQ0)
        exact mul_le_mul (abs_cutUp_le y)
          (abs_flowPot_le hFφ hv ht fun _ => hsuppn n y h0) (abs_nonneg _) (abs_nonneg _)
      · filter_upwards [ae_restrict_mem hHm] with y hy
        exact (tendsto_cutUp hy).mul_const _
  -- safety for the three test functions
  have hsafe : ∀ (r : Ω → ℝ≥0), (∀ᵐ o ∂P, SafeAt W ζ ψ φ N o (r o)) →
      ∀ (ρ : TestOn upperHalfPlaneOpens), tsupport ρ ⊆ tsupport ψ ∪ tsupport φ →
      ∀ᵐ o ∂P, (r o : ℝ≥0∞) < ζ o ∧
        Disjoint (tsupport ρ) (fwdHull (fun s : ℝ => W s.toNNReal o) (r o)) := by
    intro r hr ρ hρ
    filter_upwards [hr] with o ho
    exact ⟨ho.life, (ho.disjψ.union_left ho.disjφ).mono_left hρ⟩
  have hsn : ∀ n, tsupport (ct n) ⊆ tsupport ψ ∪ tsupport φ := fun n y hy =>
    Or.inl (tsupport_cutUp_subset hy).1
  have hsum : ∀ (s : ℝ) n, tsupport (s • ct n + φ : TestOn upperHalfPlaneOpens) ⊆
      tsupport ψ ∪ tsupport φ := by
    intro s n
    have hcoe : ⇑(s • ct n + φ : TestOn upperHalfPlaneOpens) =
        fun y => s * cutUp n ψ y + φ y := rfl
    rw [hcoe]
    refine closure_minimal (fun y hy => ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
    by_contra h
    rw [mem_union, not_or] at h
    refine hy ?_
    have h1 : ψ y = 0 := image_eq_zero_of_notMem_tsupport h.1
    have h2 : φ y = 0 := image_eq_zero_of_notMem_tsupport h.2
    simp [cutUp, h1, h2]
  -- measurability of the coefficients
  have hmeas : ∀ (r : Ω → ℝ≥0),
      IsStoppingTime (usualAugmentation 𝓕 P) (fun o => (r o : WithTop ℝ≥0)) →
      (∀ᵐ o ∂P, SafeAt W ζ ψ φ N o (r o)) → ∀ n, Coef (P.restrict S) K (A r n) (Bf r) (Cf r n)
        (Df r n) (Ef r) := by
    intro r hr hsr n
    have key : ∀ (ρ : TestOn upperHalfPlaneOpens), tsupport ρ ⊆ tsupport ψ ∪ tsupport φ →
        AEMeasurable (fun o => ∫ z, m r o z * ρ z) P ∧
        AEMeasurable (fun o => loewnerGreenEnergy (w o) (r o) ρ) P := by
      intro ρ hρ
      exact aemeasurable_of_char fun θ => hF.meas ρ hr (hsafe r hsr ρ hρ) θ
    have hall : ∀ᵐ o ∂P, (ContinuousOn (fun t => W t o) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ o} ∧
        W 0 o = 0) ∧ SafeAt W ζ ψ φ N o (r o) := hF.path.and hsr
    have k1 := key (ct n) (hsn n)
    have k2 := key φ subset_union_right
    have hs1 := hsum 1 n
    rw [one_smul] at hs1
    have k3 := key (ct n + φ) hs1
    have mA : AEMeasurable (A r n) P := k1.1.congr (Eventually.of_forall fun o =>
      setIntegral_mean_eq _ (ct n))
    have mB : AEMeasurable (Bf r) P := k2.1.congr (Eventually.of_forall fun o =>
      setIntegral_mean_eq _ φ)
    have mC : AEMeasurable (Cf r n) P := k1.2.congr (hall.mono fun o h => (good r o h.1 h.2).2.2.2.2.1 n)
    have mE : AEMeasurable (Ef r) P := k2.2.congr (hall.mono fun o h => (good r o h.1 h.2).2.2.2.2.2.1)
    have mD : AEMeasurable (Df r n) P := by
      refine (((k3.2.sub mC).sub mE).div_const 2).congr (hall.mono fun o h => ?_)
      simp only [Pi.sub_apply, (good r o h.1 h.2).2.2.2.2.2.2.1 n]
      ring
    refine ⟨mA.restrict, mB.restrict, mC.restrict, mD.restrict, mE.restrict,
      ae_restrict_of_ae (hall.mono fun o h' => ?_)⟩
    have h := good r o h'.1 h'.2
    have h1 := h.1 n
    refine ⟨h1.1.trans ?_, h.2.1.trans ?_, h1.2.1.trans ?_, h1.2.2.trans ?_, h.2.2.1.trans ?_⟩ <;>
      linarith
  -- the identity at real parameters, then at `-i`, for each cutoff
  have hcut : ∀ n, ∫ o in S, quadExp (A τ n) (Bf τ) (Cf τ n) (Df τ n) (Ef τ) (-I) o ∂P =
      ∫ o in S, quadExp (A σ n) (Bf σ) (Cf σ n) (Df σ n) (Ef σ) (-I) o ∂P := by
    intro n
    refine integral_quadExp_neg_I (hmeas τ hτ hsτ n) (hmeas σ hσ hsσ n) fun s => ?_
    have hform : ∀ (r : Ω → ℝ≥0), (∀ᵐ o ∂P, SafeAt W ζ ψ φ N o (r o)) →
        ∫ o in S, quadExp (A r n) (Bf r) (Cf r n) (Df r n) (Ef r) s o ∂P =
          ∫ o in S, cfAt κ W u (s • ct n + φ : TestOn upperHalfPlaneOpens) 1 r o ∂P := by
      intro r hr
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hF.path, hr] with o h1 h2
      exact ((good r o h1 h2).2.2.2.1 n s).symm
    rw [hform τ hsτ, hform σ hsσ]
    exact hF.mart _ hσ hτ hστ (hsafe τ hsτ _ (hsum s n)) hS 1
  -- remove the cutoff
  have hlim : ∀ (r : Ω → ℝ≥0),
      IsStoppingTime (usualAugmentation 𝓕 P) (fun o => (r o : WithTop ℝ≥0)) →
      (∀ᵐ o ∂P, SafeAt W ζ ψ φ N o (r o)) →
      Tendsto (fun n => ∫ o in S, quadExp (A r n) (Bf r) (Cf r n) (Df r n) (Ef r) (-I) o ∂P)
        atTop (𝓝 (∫ o in S, windowExp κ W u ψ φ r o ∂P)) := by
    intro r hr hsr
    refine tendsto_integral_of_dominated_convergence
      (fun _ => Real.exp (1 * K + K + (1 ^ 2 * K + 2 * 1 * K + K) / 2))
      (fun n => (hmeas r hr hsr n).aesm_quadExp _) (integrable_const _) (fun n => ?_) ?_
    · filter_upwards [(hmeas r hr hsr n).bound] with o ho
      exact norm_quadExp_le (by simp) ho
    · refine ae_restrict_of_ae ?_
      filter_upwards [hF.path, hsr] with o h1 h2
      have h := good r o h1 h2
      have hc : ∀ {f : ℕ → ℝ} {l : ℝ}, Tendsto f atTop (𝓝 l) →
          Tendsto (fun n => (f n : ℂ)) atTop (𝓝 (l : ℂ)) :=
        fun hf => (Complex.continuous_ofReal.tendsto _).comp hf
      have hA' := hc h.2.2.2.2.2.2.2.1
      have hC' := hc h.2.2.2.2.2.2.2.2.1
      have hD' := hc h.2.2.2.2.2.2.2.2.2
      simp only [quadExp_neg_I]
      refine (Complex.continuous_exp.tendsto _).comp ?_
      exact ((((hA'.add (hC'.div_const 2)).add tendsto_const_nhds).add
        (hD'.const_mul I)).sub tendsto_const_nhds)
  have hint : ∀ (r : Ω → ℝ≥0),
      IsStoppingTime (usualAugmentation 𝓕 P) (fun o => (r o : WithTop ℝ≥0)) →
      (∀ᵐ o ∂P, SafeAt W ζ ψ φ N o (r o)) →
      Integrable (windowExp κ W u ψ φ r) (P.restrict S) := by
    intro r hr hsr
    have hto : ∀ᵐ o ∂(P.restrict S), Tendsto
        (fun n => quadExp (A r n) (Bf r) (Cf r n) (Df r n) (Ef r) (-I) o) atTop
        (𝓝 (windowExp κ W u ψ φ r o)) := by
      refine ae_restrict_of_ae ?_
      filter_upwards [hF.path, hsr] with o h1 h2
      have h := good r o h1 h2
      have hc : ∀ {f : ℕ → ℝ} {l : ℝ}, Tendsto f atTop (𝓝 l) →
          Tendsto (fun n => (f n : ℂ)) atTop (𝓝 (l : ℂ)) :=
        fun hf => (Complex.continuous_ofReal.tendsto _).comp hf
      have hA' := hc h.2.2.2.2.2.2.2.1
      have hC' := hc h.2.2.2.2.2.2.2.2.1
      have hD' := hc h.2.2.2.2.2.2.2.2.2
      simp only [quadExp_neg_I]
      refine (Complex.continuous_exp.tendsto _).comp ?_
      exact ((((hA'.add (hC'.div_const 2)).add tendsto_const_nhds).add
        (hD'.const_mul I)).sub tendsto_const_nhds)
    refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hmeas r hr hsr n).aesm_quadExp _) hto,
      HasFiniteIntegral.of_bounded
        (C := Real.exp (1 * K + K + (1 ^ 2 * K + 2 * 1 * K + K) / 2)) ?_⟩
    filter_upwards [hto, ae_all_iff.2 fun n => (hmeas r hr hsr n).bound] with o h1 h2
    exact le_of_tendsto h1.norm
      (Eventually.of_forall fun n => norm_quadExp_le (by simp) (h2 n))
  exact ⟨⟨hint σ hσ hsσ, hint τ hτ hsτ⟩,
    tendsto_nhds_unique ((hlim τ hτ hsτ).congr hcut) (hlim σ hσ hsσ)⟩

/-- **The window identity.** -/
theorem setIntegral_windowExp_eq (hF : CfFacts κ P 𝓕 W ζ u u₀) {B : ℝ}
    (hu : ∀ o s, ∀ y ∈ H, |u o s y| ≤ B) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (φ : TestOn upperHalfPlaneOpens) {N : ℝ} {σ τ : Ω → ℝ≥0}
    (hσ : IsStoppingTime (usualAugmentation 𝓕 P) fun o => (σ o : WithTop ℝ≥0))
    (hτ : IsStoppingTime (usualAugmentation 𝓕 P) fun o => (τ o : WithTop ℝ≥0))
    (hστ : ∀ o, σ o ≤ τ o) (hsσ : ∀ᵐ o ∂P, SafeAt W ζ ψ φ N o (σ o))
    (hsτ : ∀ᵐ o ∂P, SafeAt W ζ ψ φ N o (τ o))
    {S : Set Ω} (hS : MeasurableSet[hσ.measurableSpace] S) :
    ∫ o in S, windowExp κ W u ψ φ τ o ∂P = ∫ o in S, windowExp κ W u ψ φ σ o ∂P :=
  (windowExp_facts hF hu hψ hψc φ hσ hτ hστ hsσ hsτ hS).2

end Window

end IGBlueprint.PrintedIV.R4A
