import IGBlueprint.Lib.N29_7TerminalGrowth
import IGBlueprint.Laws

/-!
# G19: the mean field grows at most logarithmically towards the lines

The mean `M` of the field given the data `F` has pairings with smaller exponential moments than the field.
The growth estimate of `N29_7TerminalGrowth.growth` then holds with `M` in the place of the kernel means.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric Topology InnerProductSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.G19
open IGBlueprint LQGMetric LQGMetric.CircleAvg LQGMetric.HarmLoc IGBlueprint.Lib.N29_7 IGBlueprint.Lib.N29_7.Growth

variable {Ω : Type} {F : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]

theorem exists_measurable_of_known {P : Measure Ω} {m : Ω → ℝ}
    (hm : ∀ B : Set ℝ, MeasurableSet B → Known P F (m ⁻¹' B)) :
    ∃ g : Ω → ℝ, Measurable[F] g ∧ m =ᵐ[P] g := by
  classical
  choose B hBm hB using fun q : ℚ => hm (Iic (q : ℝ)) measurableSet_Iic
  refine ⟨fun ω => (⨅ q : ℚ, if ω ∈ B q then (((q : ℝ)) : EReal) else ⊤).toReal, ?_, ?_⟩
  · refine measurable_ereal_toReal.comp (Measurable.iInf fun q => ?_)
    exact Measurable.ite (hBm q) measurable_const measurable_const
  · filter_upwards [ae_all_iff.2 hB] with ω hω
    have h1 : (⨅ q : ℚ, if ω ∈ B q then (((q : ℝ)) : EReal) else ⊤) = (m ω : EReal) := by
      refine le_antisymm ?_ (le_iInf fun q => ?_)
      · refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
        obtain ⟨q, h2, h3⟩ := EReal.lt_iff_exists_rat_btwn.1 hc
        have h4 : m ω ≤ q := le_of_lt (EReal.coe_lt_coe_iff.1 h2)
        refine (iInf_le _ q).trans ?_
        rw [if_pos ((hω q).1 h4)]
        exact h3.le
      · split_ifs with h
        · exact EReal.coe_le_coe_iff.2 ((hω q).2 h)
        · exact le_top
    rw [h1, EReal.toReal_coe]

/-- **The mean has smaller exponential moments than the field.** -/
theorem lintegral_exp_abs_le {P : Measure Ω} [IsFiniteMeasure P] (hF : F ≤ mΩ)
    {Y m : Ω → ℝ} {v : ℝ → Ω → ℝ} (hY : Integrable Y P)
    (hm : ∀ B : Set ℝ, MeasurableSet B → Known P F (m ⁻¹' B))
    (hc : ∀ t : ℝ, P[fun ω => cis (t * Y ω)|F] =ᵐ[P] fun ω => charGaussian (t * m ω) (v t ω)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp |m ω|) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp |Y ω|) ∂P := by
  by_cases hfin : ∫⁻ ω, ENNReal.ofReal (Real.exp |Y ω|) ∂P = ⊤
  · rw [hfin]; exact le_top
  have hYm : AEStronglyMeasurable Y P := hY.aestronglyMeasurable
  have heY : Integrable (fun ω => Real.exp |Y ω|) P :=
    (lintegral_ofReal_ne_top_iff_integrable (Real.continuous_exp.comp_aestronglyMeasurable hYm.norm)
      (ae_of_all _ fun x => (Real.exp_pos _).le)).1 hfin
  obtain ⟨g, hg, hge⟩ := exists_measurable_of_known hm
  have hgm : Measurable g := hg.mono hF le_rfl
  set t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with ht
  have ht0 : ∀ n, 0 < t n := fun n => by positivity
  have htl : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set r : ℕ → Ω → ℝ := fun n ω => ‖(P[fun ω => cis (t n * Y ω)|F]) ω‖ with hr
  have hrm : ∀ n, StronglyMeasurable[F] (r n) := fun n => stronglyMeasurable_condExp.norm
  have hr0 : ∀ n ω, 0 ≤ r n ω := fun n ω => norm_nonneg _
  have hcis : ∀ s : ℝ, Integrable (fun ω => cis (s * Y ω)) P := by
    intro s
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω => ?_)
    · have : Continuous fun y : ℝ => cis (s * y) := by unfold cis; fun_prop
      exact this.comp_aestronglyMeasurable hYm
    · unfold cis; rw [Complex.norm_exp_ofReal_mul_I]
  have hcos : ∀ s : ℝ, Integrable (fun ω => Real.cos (s * Y ω)) P := fun s =>
    Integrable.of_bound ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable hYm) 1
      (ae_of_all _ fun ω => by simpa using Real.abs_cos_le_one _)
  have hsin : ∀ s : ℝ, Integrable (fun ω => Real.sin (s * Y ω)) P := fun s =>
    Integrable.of_bound ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable hYm) 1
      (ae_of_all _ fun ω => by simpa using Real.abs_sin_le_one _)
  have hparts : ∀ n, (P[fun ω => Real.cos (t n * Y ω)|F] =ᵐ[P] fun ω => r n ω * Real.cos (t n * g ω)) ∧
      (P[fun ω => Real.sin (t n * Y ω)|F] =ᵐ[P] fun ω => r n ω * Real.sin (t n * g ω)) := by
    intro n
    have h1 := Complex.reCLM.comp_condExp_comm (m := F) (hcis (t n))
    have h2 := Complex.imCLM.comp_condExp_comm (m := F) (hcis (t n))
    have e1 : (Complex.reCLM ∘ fun ω => cis (t n * Y ω)) = fun ω => Real.cos (t n * Y ω) := by
      funext ω; exact Complex.exp_ofReal_mul_I_re (t n * Y ω)
    have e2 : (Complex.imCLM ∘ fun ω => cis (t n * Y ω)) = fun ω => Real.sin (t n * Y ω) := by
      funext ω; exact Complex.exp_ofReal_mul_I_im (t n * Y ω)
    rw [e1] at h1
    rw [e2] at h2
    have h3 : ∀ᵐ ω ∂P, (P[fun ω => cis (t n * Y ω)|F]) ω =
        (Real.exp (-(v (t n) ω) / 2) : ℂ) * Complex.exp (((t n * g ω : ℝ) : ℂ) * Complex.I) := by
      filter_upwards [hc (t n), hge] with ω h hω
      rw [h, charGaussian, hω, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h4 : ∀ᵐ ω ∂P, r n ω = Real.exp (-(v (t n) ω) / 2) := by
      filter_upwards [h3] with ω h
      simp only [hr, h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        Real.abs_exp]
    constructor
    · filter_upwards [h1, h3, h4] with ω h h' h''
      rw [← h, Function.comp_apply, h', Complex.reCLM_apply, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, h'']
    · filter_upwards [h2, h3, h4] with ω h h' h''
      rw [← h, Function.comp_apply, h', Complex.imCLM_apply, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, h'']
  have hr1 : ∀ n, ∀ᵐ ω ∂P, r n ω ≤ 1 := by
    intro n
    obtain ⟨hC, hS⟩ := hparts n
    set a : Ω → ℝ := fun ω => Real.cos (t n * g ω) with ha
    set b : Ω → ℝ := fun ω => Real.sin (t n * g ω) with hb
    have ham : StronglyMeasurable[F] a := (Real.measurable_cos.comp (hg.const_mul _)).stronglyMeasurable
    have hbm : StronglyMeasurable[F] b := (Real.measurable_sin.comp (hg.const_mul _)).stronglyMeasurable
    have haC : Integrable (a * fun ω => Real.cos (t n * Y ω)) P :=
      (hcos (t n)).bdd_mul (c := 1) (ham.mono hF).aestronglyMeasurable
        (ae_of_all _ fun ω => by simpa [ha] using Real.abs_cos_le_one _)
    have hbS : Integrable (b * fun ω => Real.sin (t n * Y ω)) P :=
      (hsin (t n)).bdd_mul (c := 1) (hbm.mono hF).aestronglyMeasurable
        (ae_of_all _ fun ω => by simpa [hb] using Real.abs_sin_le_one _)
    have h1 := condExp_mul_of_stronglyMeasurable_left ham haC (hcos (t n))
    have h2 := condExp_mul_of_stronglyMeasurable_left hbm hbS (hsin (t n))
    have h3 := condExp_add haC hbS F
    have h4 : P[(a * fun ω => Real.cos (t n * Y ω)) + (b * fun ω => Real.sin (t n * Y ω))|F] ≤ᵐ[P]
        P[fun _ => (1 : ℝ)|F] := by
      refine condExp_mono (haC.add hbS) (integrable_const _) (ae_of_all _ fun ω => ?_)
      have := Real.cos_le_one (t n * Y ω - t n * g ω)
      rw [Real.cos_sub] at this
      simp only [Pi.add_apply, Pi.mul_apply, ha, hb]
      linarith
    rw [condExp_const hF] at h4
    filter_upwards [h1, h2, h3, h4, hC, hS] with ω k1 k2 k3 k4 k5 k6
    rw [k3, Pi.add_apply, k1, k2, Pi.mul_apply, Pi.mul_apply, k5, k6] at k4
    have h5 := Real.cos_sq_add_sin_sq (t n * g ω)
    simp only [ha, hb] at k4
    linear_combination k4 - (r n ω) * h5
  have hri : ∀ n, Integrable (r n) P := fun n => integrable_condExp.norm
  have hr2 : Tendsto (fun n => ∫ ω, (1 - r n ω) ∂P) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ∫ ω, (1 - Real.cos (t n * Y ω)) ∂P) atTop (𝓝 (∫ _, (0 : ℝ) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 2)
        (fun n => (aestronglyMeasurable_const.sub (hcos (t n)).aestronglyMeasurable)) (integrable_const _)
        (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
      · rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [Real.cos_le_one (t n * Y ω), Real.neg_one_le_cos (t n * Y ω)]
      · have h2 : Tendsto (fun n => Real.cos (t n * Y ω)) atTop (𝓝 (Real.cos (0 * Y ω))) :=
          (Real.continuous_cos.tendsto _).comp (htl.mul_const _)
        rw [zero_mul, Real.cos_zero] at h2
        simpa using h2.const_sub 1
    rw [integral_zero] at h1
    refine squeeze_zero (fun n => integral_nonneg_of_ae ((hr1 n).mono fun ω h => sub_nonneg.2 h)) (fun n => ?_) h1
    have hC := (hparts n).1
    have h3 : ∫ ω, Real.cos (t n * Y ω) ∂P = ∫ ω, r n ω * Real.cos (t n * g ω) ∂P := by
      rw [← integral_condExp hF (f := fun ω => Real.cos (t n * Y ω))]
      exact integral_congr_ae hC
    have h4 : Integrable (fun ω => r n ω * Real.cos (t n * g ω)) P := integrable_condExp.congr hC
    rw [integral_sub (integrable_const _) (hri n), integral_sub (integrable_const _) (hcos (t n)), h3]
    refine sub_le_sub_left (integral_mono h4 (hri n) fun ω => ?_) _
    exact mul_le_of_le_one_right (hr0 n ω) (Real.cos_le_one _)
  -- the set integrals
  have key : ∀ (k : ℝ) (B : Set Ω), MeasurableSet[F] B → (∀ ω ∈ B, |g ω| ≤ k) → 0 ≤ k →
      ∫ ω in B, g ω ∂P = ∫ ω in B, Y ω ∂P := by
    intro k B hB hBk hk
    have hBm : MeasurableSet B := hF B hB
    have hsinc : ∀ y : ℝ, Tendsto (fun n => Real.sin (t n * y) / t n) atTop (𝓝 y) := by
      intro y
      have h1 : HasDerivAt (fun s : ℝ => Real.sin (s * y)) y 0 := by
        have h2 := (Real.hasDerivAt_sin (0 * y)).comp 0 ((hasDerivAt_id (0 : ℝ)).mul_const y)
        simpa [Function.comp_def] using h2
      have h3 := h1.tendsto_slope_zero.comp
        (tendsto_nhdsWithin_iff.2 ⟨htl, Eventually.of_forall fun n => (ht0 n).ne'⟩ : Tendsto t atTop (𝓝[≠] 0))
      refine h3.congr fun n => ?_
      simp [div_eq_inv_mul]
    have hbd : ∀ (n : ℕ) (y : ℝ), ‖Real.sin (t n * y) / t n‖ ≤ |y| := by
      intro n y
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (ht0 n), div_le_iff₀ (ht0 n), mul_comm |y|,
        ← abs_of_pos (ht0 n), ← abs_mul, abs_of_pos (ht0 n)]
      exact Real.abs_sin_le_abs
    have hm1 : ∀ (n : ℕ) (f : Ω → ℝ), AEStronglyMeasurable f P →
        AEStronglyMeasurable (fun ω => Real.sin (t n * f ω) / t n) (P.restrict B) := fun n f hf =>
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const _).comp_aestronglyMeasurable hf.restrict
    have h1 : Tendsto (fun n => ∫ ω in B, Real.sin (t n * Y ω) / t n ∂P) atTop (𝓝 (∫ ω in B, Y ω ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun ω => |Y ω|) (fun n => hm1 n Y hYm) hY.abs.restrict
        (fun n => ae_of_all _ fun ω => hbd n _) (ae_of_all _ fun ω => hsinc _)
    have h2 : Tendsto (fun n => ∫ ω in B, Real.sin (t n * g ω) / t n ∂P) atTop (𝓝 (∫ ω in B, g ω ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => k)
        (fun n => hm1 n g hgm.aestronglyMeasurable) (integrable_const _)
        (fun n => ?_) (ae_of_all _ fun ω => hsinc _)
      filter_upwards [ae_restrict_mem hBm] with ω hω
      exact (hbd n _).trans (hBk ω hω)
    have h3 : Tendsto (fun n => ∫ ω in B, Real.sin (t n * Y ω) / t n ∂P -
        ∫ ω in B, Real.sin (t n * g ω) / t n ∂P) atTop (𝓝 0) := by
      have h4 : Tendsto (fun n => k * ∫ ω, (1 - r n ω) ∂P) atTop (𝓝 0) := by
        simpa using hr2.const_mul k
      refine squeeze_zero_norm (fun n => ?_) h4
      have hS := (hparts n).2
      have hsr : Integrable (fun ω => r n ω * Real.sin (t n * g ω)) P := integrable_condExp.congr hS
      have h5 : ∫ ω in B, Real.sin (t n * Y ω) / t n ∂P = ∫ ω in B, r n ω * Real.sin (t n * g ω) / t n ∂P := by
        rw [integral_div, integral_div, ← setIntegral_condExp hF (hsin (t n)) hB]
        congr 1
        exact integral_congr_ae (ae_restrict_of_ae hS)
      have h6 : Integrable (fun ω => Real.sin (t n * g ω) / t n) (P.restrict B) := by
        refine Integrable.of_bound (hm1 n g hgm.aestronglyMeasurable) k ?_
        filter_upwards [ae_restrict_mem hBm] with ω hω
        exact (hbd n _).trans (hBk ω hω)
      have h7 : Integrable (fun ω => r n ω * Real.sin (t n * g ω) / t n) (P.restrict B) :=
        (hsr.div_const _).restrict
      rw [h5, ← integral_sub h7 h6]
      have h8 : Integrable (fun ω => k * (1 - r n ω)) P := ((integrable_const _).sub (hri n)).const_mul k
      refine (norm_integral_le_of_norm_le h8.restrict ?_).trans ?_
      · filter_upwards [ae_restrict_mem hBm, ae_restrict_of_ae (hr1 n)] with ω hω h1r
        have e : r n ω * Real.sin (t n * g ω) / t n - Real.sin (t n * g ω) / t n =
            (r n ω - 1) * (Real.sin (t n * g ω) / t n) := by ring
        rw [e, norm_mul, mul_comm k, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1r)]
        exact mul_le_mul_of_nonneg_left ((hbd n _).trans (hBk ω hω)) (sub_nonneg.2 h1r)
      · rw [← integral_const_mul]
        refine setIntegral_le_integral h8 ?_
        filter_upwards [hr1 n] with ω h1r
        exact mul_nonneg hk (sub_nonneg.2 h1r)
    have h9 := h1.sub h2
    exact (sub_eq_zero.1 (tendsto_nhds_unique h9 h3)).symm
  -- the tangent line of the exponential
  set B : ℕ → Set Ω := fun k => {ω | |g ω| ≤ k} with hBdef
  have hBF : ∀ k, MeasurableSet[F] (B k) := fun k => (continuous_abs.measurable.comp hg) (measurableSet_Iic (a := (k : ℝ)))
  have hBk : ∀ k : ℕ, ∫⁻ ω in B k, ENNReal.ofReal (Real.exp |g ω|) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp |Y ω|) ∂P := by
    intro k
    have hBm : MeasurableSet (B k) := hF _ (hBF k)
    have hgi : Integrable g (P.restrict (B k)) := by
      refine Integrable.of_bound hgm.aestronglyMeasurable.restrict (k : ℝ) ?_
      filter_upwards [ae_restrict_mem hBm] with ω hω
      exact hω
    set D : Ω → ℝ := (B k).indicator fun ω => Y ω - g ω with hD
    have hDi : Integrable D P := by
      rw [hD, integrable_indicator_iff hBm]
      exact hY.restrict.sub hgi
    have hD0 : P[D|F] =ᵐ[P] 0 := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq (g := 0) hF hDi (fun s _ _ => integrableOn_zero)
        (fun s hs _ => ?_) (stronglyMeasurable_zero.aestronglyMeasurable)).symm
      have h1 := key k (s ∩ B k) (hs.inter (hBF k)) (fun ω hω => hω.2) (Nat.cast_nonneg _)
      have h2 : IntegrableOn g (s ∩ B k) P := IntegrableOn.mono_set hgi inter_subset_right
      rw [hD, setIntegral_indicator hBm, integral_sub hY.restrict h2, h1, sub_self]
      simp
    set w : Ω → ℝ := (B k).indicator fun ω => Real.exp |g ω| * (if 0 ≤ g ω then 1 else -1) with hw
    have hwm : StronglyMeasurable[F] w := by
      refine (Measurable.indicator ?_ (hBF k)).stronglyMeasurable
      exact (Real.measurable_exp.comp (continuous_abs.measurable.comp hg)).mul
        (Measurable.ite (show MeasurableSet[F] {ω | 0 ≤ g ω} from hg (measurableSet_Ici (a := (0 : ℝ))))
          measurable_const measurable_const)
    have hwb : ∀ ω, ‖w ω‖ ≤ Real.exp k := by
      intro ω
      by_cases h : ω ∈ B k
      · rw [hw, indicator_of_mem h, norm_mul]
        have h1 : ‖(if 0 ≤ g ω then (1 : ℝ) else -1)‖ = 1 := by split_ifs <;> simp
        rw [h1, mul_one, Real.norm_eq_abs, Real.abs_exp]
        exact Real.exp_le_exp.2 h
      · rw [hw, indicator_of_notMem h, norm_zero]; positivity
    have hwD : Integrable (w * D) P := hDi.bdd_mul (c := Real.exp k) (hwm.mono hF).aestronglyMeasurable (ae_of_all _ hwb)
    have h0 : ∫ ω, w ω * D ω ∂P = 0 := by
      have h1 := condExp_mul_of_stronglyMeasurable_left hwm hwD hDi
      have h2 : ∫ ω, (w * D) ω ∂P = 0 := by
        rw [← integral_condExp hF (f := w * D)]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [h1, hD0] with ω k1 k2
        rw [k1, Pi.mul_apply, k2]
        simp
      exact h2
    have he : Integrable (fun ω => Real.exp |g ω|) (P.restrict (B k)) := by
      refine Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable
        hgm.aestronglyMeasurable.norm).restrict (Real.exp k) ?_
      filter_upwards [ae_restrict_mem hBm] with ω hω
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact Real.exp_le_exp.2 hω
    have h3 : ∫ ω in B k, Real.exp |g ω| ∂P ≤ ∫ ω in B k, Real.exp |Y ω| ∂P := by
      have h4 : ∫ ω in B k, (Real.exp |g ω| + w ω * D ω) ∂P = ∫ ω in B k, Real.exp |g ω| ∂P := by
        rw [integral_add he (show Integrable (fun ω => w ω * D ω) (P.restrict (B k)) from hwD.restrict)]
        have h5 : ∫ ω in B k, w ω * D ω ∂P = 0 := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun ω hω => ?_), h0]
          rw [hw, indicator_of_notMem hω, zero_mul]
        rw [h5, add_zero]
      rw [← h4]
      refine integral_mono_ae (he.add hwD.restrict) heY.restrict ?_
      filter_upwards [ae_restrict_mem hBm] with ω hω
      rw [hw, hD, indicator_of_mem hω, indicator_of_mem hω]
      have h5 : (if 0 ≤ g ω then (1 : ℝ) else -1) * (Y ω - g ω) ≤ |Y ω| - |g ω| := by
        split_ifs with h
        · rw [abs_of_nonneg h, one_mul]; linarith [le_abs_self (Y ω)]
        · rw [abs_of_neg (not_le.1 h)]; linarith [neg_le_abs (Y ω)]
      have h6 := Real.add_one_le_exp (|Y ω| - |g ω|)
      have h7 : Real.exp |Y ω| = Real.exp |g ω| * Real.exp (|Y ω| - |g ω|) := by
        rw [← Real.exp_add]; congr 1; ring
      show Real.exp |g ω| + Real.exp |g ω| * (if 0 ≤ g ω then (1 : ℝ) else -1) * (Y ω - g ω) ≤ Real.exp |Y ω|
      rw [h7, mul_assoc, ← mul_one_add]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    rw [← ofReal_integral_eq_lintegral_ofReal he (ae_of_all _ fun x => (Real.exp_pos _).le)]
    refine (ENNReal.ofReal_le_ofReal (h3.trans (setIntegral_le_integral heY
      (ae_of_all _ fun x => (Real.exp_pos _).le)))).trans_eq ?_
    exact ofReal_integral_eq_lintegral_ofReal heY (ae_of_all _ fun x => (Real.exp_pos _).le)
  have h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp |m ω|) ∂P = ∫⁻ ω, ENNReal.ofReal (Real.exp |g ω|) ∂P :=
    lintegral_congr_ae (hge.mono fun ω h => by simp only [h])
  have h2 : (⋃ k, B k) = univ := by
    refine eq_univ_of_forall fun ω => mem_iUnion.2 ?_
    obtain ⟨k, hk⟩ := exists_nat_ge |g ω|
    exact ⟨k, hk⟩
  have h3 : Monotone B := fun a b hab ω hω => le_trans (show |g ω| ≤ a from hω) (Nat.cast_le.2 hab)
  rw [h1, ← setLIntegral_univ, ← h2, setLIntegral_iUnion_of_directed _ h3.directed_le]
  exact iSup_le hBk

/-- **Logarithmic growth of a mean field with the exponential moments of the plane field.** -/
theorem ae_growth {P : Measure Ω} [IsFiniteMeasure P] {M : Ω → PlaneField} (hM : AEMeasurable M P)
    (hexp : ∀ ρ : PlaneTest, ∫ z, ρ z = 0 → ∫⁻ x, ENNReal.ofReal (Real.exp |M x ρ|) ∂P ≤
      ENNReal.ofReal (2 * Real.exp ((logCov ρ ρ).toNNReal / 2))) :
    ∀ᵐ x ∂P, ∀ S : Set ℂ, IsOpen S → ∀ m : ℂ → ℝ, HarmonicOnNhd m S →
      (∀ ψ : PlaneTest, tsupport ψ ⊆ S → M x ψ = ∫ z, m z * ψ z) → Growth S m := by
  set M' := hM.mk M with hM'
  have hMm : Measurable M' := hM.measurable_mk
  have hMe : M =ᵐ[P] M' := hM.ae_eq_mk
  have hev : ∀ ψ : PlaneTest, Measurable fun u : PlaneField => u ψ := fun ψ =>
    measurable_distOn_iff.1 measurable_id ψ
  suffices h : ∀ᵐ x ∂P, ∀ S : Set ℂ, IsOpen S → ∀ m : ℂ → ℝ, HarmonicOnNhd m S →
      (∀ ψ : PlaneTest, tsupport ψ ⊆ S → M' x ψ = ∫ z, m z * ψ z) → Growth S m by
    filter_upwards [h, hMe] with x hx he S hS m hm hmean
    exact hx S hS m hm fun ψ hψ => he ▸ hmean ψ hψ
  obtain ⟨B, hB0, hB⟩ := exists_logPot_le
  obtain ⟨Mb, hMb0, hMb⟩ := exists_base_le
  have hev : ∀ ψ : PlaneTest, Measurable fun u : PlaneField => u ψ := fun ψ =>
    measurable_distOn_iff.1 measurable_id ψ
  -- one reference bump at a time
  have hkey : ∀ (n₀ : ℕ) (y₀ : ℚ × ℚ), ∀ᵐ x ∂P, ∀ S : Set ℂ, IsOpen S → ∀ m : ℂ → ℝ,
      HarmonicOnNhd m S →
      (∀ ψ : PlaneTest, tsupport ψ ⊆ S → M' x ψ = ∫ z, m z * ψ z) →
      closedBall (⟨y₀.1, y₀.2⟩ : ℂ) ((1 / 2) ^ n₀) ⊆ S → Growth S m := by
    intro n₀ y₀
    set y1 : ℂ := ⟨y₀.1, y₀.2⟩ with hy1
    set δ₀ : ℝ := (1 / 2) ^ n₀ with hδ₀
    have hδ₀0 : 0 < δ₀ := by positivity
    have hδ₀1 : δ₀ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    set ρ : ℕ → ℂ → PlaneTest := fun n y => bump ((1 / 2) ^ n) y - bump δ₀ y1 with hρ
    have hρ0 : ∀ n y, ∫ z, ρ n y z = 0 := by
      intro n y
      have h1 : (0 : ℝ) < (1 / 2) ^ n := by positivity
      have e : ∀ z, ρ n y z = bump ((1 / 2) ^ n) y z - bump δ₀ y1 z := fun _ => rfl
      simp_rw [e]
      rw [integral_sub ((bump _ y).continuous.integrable_of_hasCompactSupport
          (bump _ y).hasCompactSupport)
        ((bump δ₀ y1).continuous.integrable_of_hasCompactSupport (bump δ₀ y1).hasCompactSupport),
        integral_bump h1, integral_bump hδ₀0, sub_self]
    set f : ℕ → PlaneField → ℂ → ℝ := fun n a y => a (ρ n y) with hf
    set W : ℕ → PlaneField → ℂ → ℝ≥0∞ := fun n a y =>
      liminf (fun k => ENNReal.ofReal (Real.exp |f n a (corner k (cell k y))|)) atTop with hW
    have hWm : ∀ n, Measurable fun q : PlaneField × ℂ => W n q.1 q.2 := by
      intro n
      refine .liminf fun k => ?_
      have h1 : Measurable fun q : PlaneField × (ℤ × ℤ) => f n q.1 (corner k q.2) := by
        refine measurable_from_prod_countable_left fun j => ?_
        exact hev (ρ n (corner k j))
      have h2 : Measurable fun q : PlaneField × ℂ => f n q.1 (corner k (cell k q.2)) :=
        h1.comp (measurable_fst.prodMk ((measurable_cell k).comp measurable_snd))
      exact (Real.measurable_exp.comp h2.abs).ennreal_ofReal
    set Z : ℕ → PlaneField → ℝ≥0∞ := fun n a => ∫⁻ y in closedBall (0 : ℂ) (2 ^ n + 1), W n a y with hZ
    have hZm : ∀ n, Measurable (Z n) := fun n =>
      (hWm n).lintegral_prod_right' (ν := volume.restrict (closedBall (0 : ℂ) (2 ^ n + 1)))
    set C0 : ℝ := -Real.log δ₀ + 2 * B + 2 * Real.log (‖y1‖ + 3) with hC0
    -- expectation of one rounded value
    have hone : ∀ n : ℕ, ∀ y : ℂ, ‖y‖ ≤ 2 ^ n + 2 →
        ∫⁻ x, ENNReal.ofReal (Real.exp |f n (M' x) y|) ∂P ≤
          ENNReal.ofReal (2 * Real.exp ((3 * n + C0 + 3) / 2)) := by
      intro n y hy
      have hδn : (0 : ℝ) < (1 / 2) ^ n := by positivity
      have hδn1 : ((1 / 2 : ℝ)) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hvar : logCov (ρ n y) (ρ n y) ≤ 3 * n + C0 + 3 := by
        have h1 := logCov_bump_sub hB hδn hδn1 hδ₀0 hδ₀1 y y1
        have h2 : -Real.log ((1 / 2 : ℝ) ^ n) = n * Real.log 2 := by
          rw [Real.log_pow, one_div, Real.log_inv]
          ring
        have h3 : Real.log (‖y‖ + ‖y1‖ + 2) ≤ (n + 1) * Real.log 2 + Real.log (‖y1‖ + 3) := by
          have h4 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
          have h5 : ‖y‖ + ‖y1‖ + 2 ≤ 2 ^ (n + 1) * (‖y1‖ + 3) := by
            have := norm_nonneg y1
            rw [pow_succ]
            nlinarith
          refine (Real.log_le_log (by positivity) h5).trans_eq ?_
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
          push_cast
          ring
        have h6 : Real.log 2 ≤ 0.7 := by
          have := Real.log_two_lt_d9
          linarith
        have h7 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have h8 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        have e : ρ n y = bump ((1 / 2) ^ n) y - bump δ₀ y1 := rfl
        rw [e]
        refine h1.trans ?_
        rw [hC0]
        nlinarith
      calc ∫⁻ x, ENNReal.ofReal (Real.exp |f n (M' x) y|) ∂P
          = ∫⁻ x, ENNReal.ofReal (Real.exp |M x (ρ n y)|) ∂P := by
            refine lintegral_congr_ae (hMe.mono fun x hx => ?_)
            show ENNReal.ofReal (Real.exp |M' x (ρ n y)|) = ENNReal.ofReal (Real.exp |M x (ρ n y)|)
            rw [hx]
        _ ≤ ENNReal.ofReal (2 * Real.exp ((logCov (ρ n y) (ρ n y)).toNNReal / 2)) :=
            hexp _ (hρ0 n y)
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
            refine div_le_div_of_nonneg_right ?_ (by norm_num)
            rw [Real.coe_toNNReal']
            refine max_le hvar ?_
            have h1 : (0 : ℝ) ≤ Real.log (‖y1‖ + 3) := Real.log_nonneg (by
              have := norm_nonneg y1
              linarith)
            have h2 : 0 ≤ -Real.log δ₀ := neg_nonneg.2 (Real.log_nonpos hδ₀0.le hδ₀1)
            have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
            rw [hC0]
            linarith
    have hEZ : ∀ n : ℕ, ∫⁻ x, Z n (M' x) ∂P ≤
        volume (closedBall (0 : ℂ) (2 ^ n + 1)) *
          ENNReal.ofReal (2 * Real.exp ((3 * n + C0 + 3) / 2)) := by
      intro n
      have hsw : ∫⁻ x, Z n (M' x) ∂P =
          ∫⁻ y in closedBall (0 : ℂ) (2 ^ n + 1), ∫⁻ x, W n (M' x) y ∂P := by
        refine lintegral_lintegral_swap (f := fun x y => W n (M' x) y) ?_
        exact ((hWm n).comp ((hMm.comp measurable_fst).prodMk measurable_snd)).aemeasurable
      rw [hsw, mul_comm, ← setLIntegral_const]
      refine setLIntegral_mono measurable_const fun y hy => ?_
      have hy' : ‖y‖ ≤ 2 ^ n + 1 := by simpa using hy
      have hFm : ∀ k, Measurable fun x =>
          ENNReal.ofReal (Real.exp |f n (M' x) (corner k (cell k y))|) := by
        intro k
        have h1 : Measurable fun a => f n a (corner k (cell k y)) :=
          hev _
        exact (Real.measurable_exp.comp (h1.comp hMm).abs).ennreal_ofReal
      refine (lintegral_liminf_le hFm).trans ?_
      refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
      have h1 := (tendsto_corner y).norm
      filter_upwards [h1.eventually_le_const (show ‖y‖ < 2 ^ n + 2 by linarith)] with k hk
      exact hone n _ hk
    have hsum : ∫⁻ x, ∑' n : ℕ, Z n (M' x) * ENNReal.ofReal (Real.exp (-(4 * n))) ∂P ≠ ⊤ := by
      set C1 : ℝ := π * 4 * (2 * Real.exp ((C0 + 3) / 2)) with hC1
      have hterm : ∀ n : ℕ, ∫⁻ x, Z n (M' x) * ENNReal.ofReal (Real.exp (-(4 * n))) ∂P ≤
          ENNReal.ofReal (C1 * Real.exp (-1) ^ n) := by
        intro n
        rw [lintegral_mul_const _ (show Measurable fun x => Z n (M' x) from (hZm n).comp hMm)]
        refine (mul_le_mul' (hEZ n) le_rfl).trans ?_
        have h4 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
        have hvol : volume (closedBall (0 : ℂ) (2 ^ n + 1)) ≤
            ENNReal.ofReal (π * 4 * Real.exp (1.4 * n)) := by
          rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h5 : ((2 : ℝ) ^ n) ^ 2 ≤ Real.exp (1.4 * n) := by
            have h6 : (2 : ℝ) ^ n ≤ Real.exp (0.7 * n) := by
              have h7 : (2 : ℝ) ≤ Real.exp 0.7 := by
                have := Real.log_two_lt_d9
                calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
                  _ ≤ Real.exp 0.7 := Real.exp_le_exp.2 (by linarith)
              rw [mul_comm, Real.exp_nat_mul]
              exact pow_le_pow_left₀ (by norm_num) h7 n
            refine (pow_le_pow_left₀ (by positivity) h6 2).trans_eq ?_
            rw [← Real.exp_nat_mul]
            congr 1
            push_cast
            ring
          have h8 : ((2 : ℝ) ^ n + 1) ^ 2 ≤ 4 * Real.exp (1.4 * n) := by nlinarith
          have := Real.pi_pos
          nlinarith
        refine (mul_le_mul' (mul_le_mul' hvol le_rfl) le_rfl).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have e : π * 4 * Real.exp (1.4 * n) * (2 * Real.exp ((3 * n + C0 + 3) / 2)) *
            Real.exp (-(4 * n)) = C1 * Real.exp (-(1.1 * n)) := by
          have h9 : Real.exp (1.4 * n) * Real.exp ((3 * n + C0 + 3) / 2) * Real.exp (-(4 * n)) =
              Real.exp ((C0 + 3) / 2) * Real.exp (-(1.1 * n)) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
          rw [hC1]
          linear_combination (π * 4 * 2) * h9
        rw [e]
        refine mul_le_mul_of_nonneg_left ?_ (by rw [hC1]; positivity)
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.2 ?_
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        nlinarith
      rw [lintegral_tsum (f := fun n x => Z n (M' x) * ENNReal.ofReal (Real.exp (-(4 * n))))
        (fun n => (((hZm n).comp hMm).mul_const _).aemeasurable)]
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hterm)
      have hs : Summable fun n : ℕ => C1 * Real.exp (-1) ^ n :=
        (summable_geometric_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.2 (by norm_num))).mul_left _
      exact hs.tsum_ofReal_ne_top
    have hae := ae_lt_top (Measurable.ennreal_tsum fun n => ((hZm n).comp hMm).mul_const _) hsum
    filter_upwards [hae] with x hx
    intro S hS m hm hmean hsub
    set T : ℝ := (∑' n : ℕ, Z n (M' x) * ENNReal.ofReal (Real.exp (-(4 * n)))).toReal with hT
    have hT0 : 0 ≤ T := ENNReal.toReal_nonneg
    have hZle : ∀ n : ℕ, Z n (M' x) ≤ ENNReal.ofReal (T * Real.exp (4 * n)) := by
      intro n
      have h1 : Z n (M' x) * ENNReal.ofReal (Real.exp (-(4 * n))) ≤ ENNReal.ofReal T := by
        rw [hT]
        exact le_trans (ENNReal.le_tsum
          (f := fun i : ℕ => Z i (M' x) * ENNReal.ofReal (Real.exp (-(4 * (i : ℝ))))) n)
          (le_of_eq (ENNReal.ofReal_toReal hx.ne).symm)
      have h2 : ENNReal.ofReal (Real.exp (-(4 * n))) * ENNReal.ofReal (Real.exp (4 * n)) = 1 := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, ENNReal.ofReal_one]
      rw [ENNReal.ofReal_mul hT0]
      refine le_trans ?_ (mul_le_mul' h1 le_rfl)
      rw [mul_assoc, h2, mul_one]
    set c : ℝ := m y1 with hc
    set C : ℝ := |c| + |Real.log (Mb * (T + 1))| + 6 with hC
    have hC0' : 0 < C := by positivity
    refine ⟨C, hC0', fun n z hz hzn hzd => ?_⟩
    set r : ℝ := (1 / 2) ^ n with hrn
    have hr0 : 0 < r := by positivity
    have hr1 : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h4r : 4 / (2 : ℝ) ^ n = 4 * r := by rw [hrn, div_pow, one_pow]; ring
    rw [h4r] at hzd
    have hball : ∀ (y : ℂ) (s : ℝ), dist y z + s < 4 * r → closedBall y s ⊆ S := by
      intro y s hs w hw
      by_contra hwS
      have h1 : infDist z Sᶜ ≤ dist z w := infDist_le_dist_of_mem hwS
      have h2 := dist_triangle z y w
      rw [mem_closedBall, dist_comm] at hw
      rw [dist_comm y z] at hs
      linarith
    have hzS : closedBall z r ⊆ S := hball z r (by rw [dist_self]; linarith)
    -- the liminf is the true value near `z`
    have hWval : ∀ y, dist y z ≤ r → W n (M' x) y = ENNReal.ofReal (Real.exp |m y - c|) := by
      intro y hy
      have hyS : closedBall y (2 * r) ⊆ S := hball y _ (by linarith)
      have hyin : y ∈ S := hyS (mem_closedBall_self (by positivity))
      refine Tendsto.liminf_eq ?_
      refine (ENNReal.continuous_ofReal.tendsto _).comp
        ((Real.continuous_exp.tendsto _).comp (Tendsto.abs ?_))
      have h1 : Tendsto (fun k => m (corner k (cell k y)) - c) atTop (𝓝 (m y - c)) :=
        ((hm y hyin).1.continuousAt.tendsto.comp (tendsto_corner y)).sub_const c
      refine h1.congr' ?_
      have h2 := (tendsto_iff_dist_tendsto_zero.1 (tendsto_corner y)).eventually_le_const hr0
      filter_upwards [h2] with k hk
      have h3 : closedBall (corner k (cell k y)) r ⊆ S := by
        intro w hw
        apply hyS
        rw [mem_closedBall] at hw ⊢
        have := dist_triangle w (corner k (cell k y)) y
        linarith
      set v : ℂ := corner k (cell k y) with hv
      have ht : tsupport (ρ n v : ℂ → ℝ) ⊆ S := by
        have h4 : tsupport (ρ n v : ℂ → ℝ) ⊆ closedBall v r ∪ closedBall y1 δ₀ := by
          refine closure_minimal (fun w hw => ?_) (isClosed_closedBall.union isClosed_closedBall)
          by_contra hc'
          rw [mem_union, not_or] at hc'
          have e1 : bump r v w = 0 :=
            image_eq_zero_of_notMem_tsupport fun h' => hc'.1 (tsupport_bump hr0 v h')
          have e2 : bump δ₀ y1 w = 0 :=
            image_eq_zero_of_notMem_tsupport fun h' => hc'.2 (tsupport_bump hδ₀0 y1 h')
          exact hw (show bump r v w - bump δ₀ y1 w = 0 by rw [e1, e2, sub_zero])
        exact h4.trans (union_subset h3 hsub)
      have hv1 : ∫ w, m w * bump r v w = m v := integral_mul_bump hS hm hr0 h3
      have hv2 : ∫ w, m w * bump δ₀ y1 w = c := integral_mul_bump hS hm hδ₀0 hsub
      have i1 := integrable_mul_bump hr0 (y := v) (g := m) fun w hw =>
        (hm w (h3 hw)).1.continuousAt.continuousWithinAt
      have i2 := integrable_mul_bump hδ₀0 (y := y1) (g := m) fun w hw =>
        (hm w (hsub hw)).1.continuousAt.continuousWithinAt
      show m v - c = M' x (ρ n v)
      rw [hmean _ ht]
      have e : ∀ w, m w * ρ n v w = m w * bump r v w - m w * bump δ₀ y1 w := fun w => by
        rw [← mul_sub]; rfl
      simp_rw [e]
      rw [integral_sub i1 i2, hv1, hv2]
    have hint : Integrable (fun y => Real.exp |m y - c| * bump r z y) ∧
        ∫ y, Real.exp |m y - c| * bump r z y ≤ Mb * (r ^ 2)⁻¹ * (T * Real.exp (4 * n)) := by
      have hmcc : ContinuousOn m (closedBall z r) := fun y hy =>
        (hm y (hzS hy)).1.continuousAt.continuousWithinAt
      have hmc : ContinuousOn (fun y => Real.exp |m y - c|) (closedBall z r) :=
        Real.continuous_exp.comp_continuousOn (hmcc.sub continuousOn_const).abs
      have hI : Integrable (fun y => Real.exp |m y - c| * bump r z y) :=
        integrable_mul_bump hr0 hmc
      refine ⟨hI, ?_⟩
      have h1 : ENNReal.ofReal (∫ y, Real.exp |m y - c| * bump r z y) ≤
          ENNReal.ofReal (Mb * (r ^ 2)⁻¹ * (T * Real.exp (4 * n))) := by
        rw [ofReal_integral_eq_lintegral_ofReal hI
          (ae_of_all _ fun y => mul_nonneg (Real.exp_pos _).le (bump_nonneg hr0 _ _))]
        have h2 : ∀ y, ENNReal.ofReal (Real.exp |m y - c| * bump r z y) ≤
            (closedBall z r).indicator
              (fun y => ENNReal.ofReal (Mb * (r ^ 2)⁻¹) * W n (M' x) y) y := by
          intro y
          by_cases hy : y ∈ closedBall z r
          · rw [indicator_of_mem hy, hWval y (mem_closedBall.1 hy),
              ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [mul_comm (Mb * _)]
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            rw [bump_apply hr0, mul_comm Mb]
            exact mul_le_mul_of_nonneg_left (hMb _) (by positivity)
          · rw [indicator_of_notMem hy]
            rw [mem_closedBall, dist_eq_norm, not_le] at hy
            rw [bump_zero_of hr0 hy.le, mul_zero, ENNReal.ofReal_zero]
        refine (lintegral_mono h2).trans ?_
        rw [lintegral_indicator measurableSet_closedBall,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ENNReal.ofReal_mul (show (0 : ℝ) ≤ Mb * (r ^ 2)⁻¹ by positivity)]
        refine mul_le_mul' le_rfl ?_
        refine le_trans (lintegral_mono_set fun y hy => ?_) (hZle n)
        rw [mem_closedBall, dist_zero_right]
        rw [mem_closedBall, dist_eq_norm] at hy
        have := norm_le_norm_add_norm_sub' y z
        linarith
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
    have hjen : Real.exp |m z - c| ≤ ∫ y, Real.exp |m y - c| * bump r z y := by
      have hbi : Integrable fun y => bump r z y :=
        (bump r z).continuous.integrable_of_hasCompactSupport (bump r z).hasCompactSupport
      have hmcont : ContinuousOn m (closedBall z r) := fun y hy =>
        (hm y (hzS hy)).1.continuousAt.continuousWithinAt
      have hgi : ∀ g : ℂ → ℝ, ContinuousOn g (closedBall z r) →
          Integrable fun y => g y * bump r z y := fun g hg => integrable_mul_bump hr0 hg
      have hmean_z : ∫ y, (m y - c) * bump r z y = m z - c := by
        simp_rw [sub_mul]
        rw [integral_sub (hgi m hmcont) (hbi.const_mul c), integral_const_mul, integral_bump hr0,
          mul_one, integral_mul_bump hS hm hr0 hzS]
      set t : ℝ := ∫ y, |m y - c| * bump r z y with ht
      have habs : ContinuousOn (fun y => |m y - c|) (closedBall z r) :=
        (hmcont.sub continuousOn_const).abs
      have h1 : |m z - c| ≤ t := by
        rw [← hmean_z]
        refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae (ae_of_all _ fun y => ?_))
        simp only
        rw [abs_mul, abs_of_nonneg (bump_nonneg hr0 _ _)]
      refine (Real.exp_le_exp.2 h1).trans ?_
      have h2 : ∫ y, (Real.exp t * (1 - t) * bump r z y +
          Real.exp t * (|m y - c| * bump r z y)) = Real.exp t := by
        rw [integral_add (hbi.const_mul _) ((hgi _ habs).const_mul _), integral_const_mul,
          integral_const_mul, integral_bump hr0, ← ht]
        ring
      rw [← h2]
      refine integral_mono ((hbi.const_mul _).add ((hgi _ habs).const_mul _)) hint.1 fun y => ?_
      have h3 : Real.exp t * (1 - t + |m y - c|) ≤ Real.exp |m y - c| := by
        have h4 := Real.add_one_le_exp (|m y - c| - t)
        have h5 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos t).le
        rw [← Real.exp_add, add_sub_cancel] at h5
        linarith
      have h6 := mul_le_mul_of_nonneg_right h3 (bump_nonneg hr0 z y)
      nlinarith
    have hfin : Real.exp |m z - c| ≤ Mb * (T + 1) * Real.exp (6 * n) := by
      refine hjen.trans (hint.2.trans ?_)
      have h1 : (r ^ 2)⁻¹ ≤ Real.exp (2 * n) := by
        have h7 : (4 : ℝ) ≤ Real.exp 2 := by
          have h8 := Real.add_one_le_exp (1 : ℝ)
          have h9 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
            rw [← Real.exp_add]
            norm_num
          nlinarith
        have e : (r ^ 2)⁻¹ = (4 : ℝ) ^ n := by
          rw [hrn, ← pow_mul, mul_comm n 2, pow_mul, ← inv_pow]
          norm_num
        rw [e, mul_comm, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) h7 n
      have h2 : Real.exp (2 * n) * Real.exp (4 * n) = Real.exp (6 * n) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h3 : Mb * (r ^ 2)⁻¹ * (T * Real.exp (4 * n)) ≤
          Mb * Real.exp (2 * n) * ((T + 1) * Real.exp (4 * n)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h1 hMb0.le)
          (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
          (by positivity) (by positivity)
      refine h3.trans_eq ?_
      rw [← h2]
      ring
    have h1 : |m z - c| ≤ Real.log (Mb * (T + 1)) + 6 * n := by
      have h2 := Real.log_le_log (Real.exp_pos _) hfin
      rwa [Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h2
    have h3 := abs_sub_abs_le_abs_sub (m z) c
    have h4 := le_abs_self (Real.log (Mb * (T + 1)))
    have h5 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have h6 := abs_nonneg c
    have h7 := abs_nonneg (Real.log (Mb * (T + 1)))
    rw [hC]
    nlinarith
  have hall : ∀ᵐ x ∂P, ∀ (n₀ : ℕ) (y₀ : ℚ × ℚ), ∀ S : Set ℂ, IsOpen S → ∀ m : ℂ → ℝ,
      HarmonicOnNhd m S →
      (∀ ψ : PlaneTest, tsupport ψ ⊆ S → M' x ψ = ∫ z, m z * ψ z) →
      closedBall (⟨y₀.1, y₀.2⟩ : ℂ) ((1 / 2) ^ n₀) ⊆ S → Growth S m := by
    rw [ae_all_iff]
    intro n₀
    rw [ae_all_iff]
    exact hkey n₀
  filter_upwards [hall] with x hx
  intro S hS m hm hmean
  by_cases hne : S.Nonempty
  swap
  · refine ⟨1, one_pos, fun n z hz => absurd ⟨z, hz⟩ hne⟩
  obtain ⟨w, hw⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hS w hw
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have h1 := tendsto_corner w
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.1 h1 (ε / 2) (by positivity)).exists
  set y₀ : ℚ × ℚ := (((cell k w).1 : ℚ) / 2 ^ k, ((cell k w).2 : ℚ) / 2 ^ k) with hy₀
  have he : (⟨y₀.1, y₀.2⟩ : ℂ) = corner k (cell k w) := by
    apply Complex.ext <;> simp [hy₀, corner]
  refine hx n₀ y₀ S hS m hm hmean fun v hv => hball ?_
  rw [he, mem_closedBall] at hv
  rw [mem_ball]
  have := dist_triangle v (corner k (cell k w)) w
  linarith

end IGBlueprint.Lib.G19
