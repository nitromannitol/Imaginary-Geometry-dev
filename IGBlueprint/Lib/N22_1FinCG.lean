import IGBlueprint.Lib.N22_1FinMeas
import IGBlueprint.Lib.N21_3FinGauss

/-!
# Node 22.1: conditionally centred Gaussian variables

`CG P G Y v`: given `G` the variable `Y` is centred Gaussian with the `G`-measurable variance `v`,
expressed by the characters on the events of `G`. The second moment on such an event is at most
the integral of `v` (`CG.moment`); a sequence whose variances are summable tends to zero almost
surely (`CG.tendsto_zero`); almost sure limits are of the same kind (`CG.lim`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

structure CG (P : Measure Ω) (G : MeasurableSpace Ω) (Y v : Ω → ℝ) : Prop where
  meas : AEMeasurable Y P
  vm : AEStronglyMeasurable[G] v P
  nn : ∀ᵐ ω ∂P, 0 ≤ v ω
  char : ∀ s : ℝ, ∀ S, MeasurableSet[G] S →
    ∫ ω in S, cis (s * Y ω) ∂P = ∫ ω in S, ((Real.exp (-(s ^ 2 * v ω / 2)) : ℝ) : ℂ) ∂P

theorem cis_re (x : ℝ) : (cis x).re = Real.cos x := by
  unfold cis
  rw [Complex.exp_re]; simp

theorem continuous_cis' : Continuous cis := by unfold cis; fun_prop

theorem norm_cis1 (x : ℝ) : ‖cis x‖ = 1 := by
  unfold cis
  exact Complex.norm_exp_ofReal_mul_I x

variable {Y v : Ω → ℝ}

theorem CG.vm' (hG : G ≤ mΩ) (h : CG P G Y v) : AEMeasurable v P :=
  (h.vm.mono hG).aemeasurable

theorem CG.cos (hG : G ≤ mΩ) (h : CG P G Y v) (s : ℝ) {S : Set Ω} (hS : MeasurableSet[G] S) :
    ∫ ω in S, (1 - Real.cos (s * Y ω)) ∂P = ∫ ω in S, (1 - Real.exp (-(s ^ 2 * v ω / 2))) ∂P := by
  have hY := h.meas
  have hv := h.vm' hG
  have i1 : Integrable (fun ω => cis (s * Y ω)) (P.restrict S) :=
    Integrable.of_bound ((continuous_cis'.measurable.comp_aemeasurable
      (hY.const_mul s)).aestronglyMeasurable.restrict) 1 (Eventually.of_forall fun ω =>
        (norm_cis1 _).le)
  have i2 : Integrable (fun ω => Real.exp (-(s ^ 2 * v ω / 2))) (P.restrict S) := by
    refine Integrable.of_bound (C := 1) ?_ ?_
    · exact ((Real.measurable_exp.comp_aemeasurable
        (((hv.const_mul (s ^ 2)).div_const 2).neg)).aestronglyMeasurable).restrict
    · filter_upwards [ae_restrict_of_ae h.nn] with ω hω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg s, mul_nonneg (sq_nonneg s) hω])
  have e := congrArg Complex.re (h.char s S hS)
  have e1 : (∫ ω in S, cis (s * Y ω) ∂P).re = ∫ ω in S, Real.cos (s * Y ω) ∂P := by
    refine (integral_re i1).symm.trans (integral_congr_ae (Eventually.of_forall fun ω => ?_))
    exact cis_re _
  have e2 : (∫ ω in S, ((Real.exp (-(s ^ 2 * v ω / 2)) : ℝ) : ℂ) ∂P).re =
      ∫ ω in S, Real.exp (-(s ^ 2 * v ω / 2)) ∂P := by
    have h1 : ∫ ω in S, ((Real.exp (-(s ^ 2 * v ω / 2)) : ℝ) : ℂ) ∂P =
        ((∫ ω in S, Real.exp (-(s ^ 2 * v ω / 2)) ∂P : ℝ) : ℂ) := integral_ofReal
    rw [h1]; exact Complex.ofReal_re _
  rw [e1, e2] at e
  have i3 : Integrable (fun ω => Real.cos (s * Y ω)) (P.restrict S) :=
    i1.re.congr (Eventually.of_forall fun ω => cis_re _)
  rw [integral_sub (integrable_const _) i3, integral_sub (integrable_const _) i2, e]

theorem tendsto_cosq (y : ℝ) :
    Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1) ^ 2 * (1 - Real.cos ((1 / ((n : ℝ) + 1)) * y))) atTop
      (𝓝 (y ^ 2)) := by
  have h := N21_3Fin.tendsto_quot2 y 0
  rw [add_zero] at h
  refine h.congr fun n => ?_
  unfold N21_3Fin.quot2
  rw [N21_3Fin.re_charGaussian]
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, one_mul]
  field_simp

/-- **The second moment on an event of the past.** -/
theorem CG.moment (hG : G ≤ mΩ) (h : CG P G Y v) {S : Set Ω} (hS : MeasurableSet[G] S) :
    ∫⁻ ω in S, ENNReal.ofReal (Y ω ^ 2) ∂P ≤ ∫⁻ ω in S, ENNReal.ofReal (v ω) ∂P := by
  have hY := h.meas
  have hv := h.vm' hG
  set f : ℕ → Ω → ℝ := fun n ω =>
    2 * ((n : ℝ) + 1) ^ 2 * (1 - Real.cos ((1 / ((n : ℝ) + 1)) * Y ω)) with hf
  have hfm : ∀ n, AEMeasurable (f n) P := fun n =>
    ((Real.measurable_cos.comp_aemeasurable (hY.const_mul _)).const_sub 1).const_mul _
  have hf0 : ∀ n ω, 0 ≤ f n ω := fun n ω => by
    have := Real.cos_le_one ((1 / ((n : ℝ) + 1)) * Y ω)
    exact mul_nonneg (by positivity) (by linarith)
  have hle : ∀ n, ∫⁻ ω in S, ENNReal.ofReal (f n ω) ∂P ≤ ∫⁻ ω in S, ENNReal.ofReal (v ω) ∂P := by
    intro n
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hi : Integrable (f n) (P.restrict S) := by
      refine Integrable.of_bound (hfm n).aestronglyMeasurable.restrict (2 * ((n : ℝ) + 1) ^ 2 * 2)
        (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 n ω)]
      have := Real.neg_one_le_cos ((1 / ((n : ℝ) + 1)) * Y ω)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    set g : Ω → ℝ := fun ω =>
      2 * ((n : ℝ) + 1) ^ 2 * (1 - Real.exp (-((1 / ((n : ℝ) + 1)) ^ 2 * v ω / 2))) with hg
    have hgm : AEMeasurable g P := ((Real.measurable_exp.comp_aemeasurable
      (((hv.const_mul _).div_const 2).neg)).const_sub 1).const_mul _
    have hg0 : ∀ᵐ ω ∂P, 0 ≤ g ω ∧ g ω ≤ v ω := h.nn.mono fun ω hω => by
      have h1 := Real.add_one_le_exp (-((1 / ((n : ℝ) + 1)) ^ 2 * v ω / 2))
      have h2 : Real.exp (-((1 / ((n : ℝ) + 1)) ^ 2 * v ω / 2)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by
          have : 0 ≤ (1 / ((n : ℝ) + 1)) ^ 2 * v ω := by positivity
          linarith)
      refine ⟨mul_nonneg (by positivity) (by linarith), ?_⟩
      calc g ω ≤ 2 * ((n : ℝ) + 1) ^ 2 * ((1 / ((n : ℝ) + 1)) ^ 2 * v ω / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = v ω := by field_simp
    have hgi : Integrable g (P.restrict S) := by
      refine Integrable.of_bound hgm.aestronglyMeasurable.restrict (2 * ((n : ℝ) + 1) ^ 2) ?_
      filter_upwards [ae_restrict_of_ae hg0] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
      have := Real.exp_pos (-((1 / ((n : ℝ) + 1)) ^ 2 * v ω / 2))
      calc g ω ≤ 2 * ((n : ℝ) + 1) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := mul_one _
    have e : ∫ ω in S, f n ω ∂P = ∫ ω in S, g ω ∂P := by
      rw [hf, hg, integral_const_mul, integral_const_mul, h.cos hG _ hS]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (hf0 n)), e,
      ofReal_integral_eq_lintegral_ofReal hgi (ae_restrict_of_ae (hg0.mono fun _ h => h.1))]
    exact lintegral_mono_ae (ae_restrict_of_ae (hg0.mono fun _ h =>
      ENNReal.ofReal_le_ofReal h.2))
  calc ∫⁻ ω in S, ENNReal.ofReal (Y ω ^ 2) ∂P
      = ∫⁻ ω in S, liminf (fun n => ENNReal.ofReal (f n ω)) atTop ∂P :=
        lintegral_congr fun ω => ((ENNReal.tendsto_ofReal (tendsto_cosq (Y ω))).liminf_eq).symm
    _ ≤ liminf (fun n => ∫⁻ ω in S, ENNReal.ofReal (f n ω) ∂P) atTop :=
        lintegral_liminf_le' fun n => (hfm n).ennreal_ofReal.restrict
    _ ≤ _ := liminf_le_of_le (by isBoundedDefault) fun b hb => by
        obtain ⟨n, hn⟩ := hb.exists
        exact hn.trans (hle n)

/-- Nonnegative variables whose conditional means have a finite sum tend to zero. -/
theorem tendsto_zero_of_cond (hG : G ≤ mΩ) {f v : ℕ → Ω → ℝ} (hf : ∀ n, AEMeasurable (f n) P)
    (hf0 : ∀ n ω, 0 ≤ f n ω) (hv : ∀ n, AEStronglyMeasurable[G] (v n) P)
    (h : ∀ n, ∀ S, MeasurableSet[G] S →
      ∫⁻ ω in S, ENNReal.ofReal (f n ω) ∂P ≤ ∫⁻ ω in S, ENNReal.ofReal (v n ω) ∂P)
    (hs : ∀ᵐ ω ∂P, ∑' n, ENNReal.ofReal (v n ω) < ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 0) := by
  have hm : ∀ n, ∃ w : Ω → ℝ, Measurable[G] w ∧ v n =ᵐ[P] w := fun n =>
    ⟨(hv n).mk _, (hv n).stronglyMeasurable_mk.measurable, (hv n).ae_eq_mk⟩
  choose w hw hvw using hm
  let W : Ω → ℝ≥0∞ := fun ω => ∑' n, ENNReal.ofReal (w n ω)
  have hW : Measurable[G] W := by
    exact Measurable.ennreal_tsum fun n => ENNReal.measurable_ofReal.comp (hw n)
  have hall := ae_all_iff.2 hvw
  have key : ∀ m : ℕ, ∀ᵐ ω ∂P, W ω ≤ m → Tendsto (fun n => f n ω) atTop (𝓝 0) := by
    intro m
    have hT : MeasurableSet[G] {ω | W ω ≤ m} := hW measurableSet_Iic
    have h1 : ∫⁻ ω in {ω | W ω ≤ m}, ∑' n, ENNReal.ofReal (f n ω) ∂P ≤ m := by
      rw [lintegral_tsum fun n => (hf n).ennreal_ofReal.restrict]
      calc _ ≤ ∑' n, ∫⁻ ω in {ω | W ω ≤ m}, ENNReal.ofReal (v n ω) ∂P :=
            ENNReal.tsum_le_tsum fun n => h n _ hT
        _ = ∫⁻ ω in {ω | W ω ≤ m}, ∑' n, ENNReal.ofReal (v n ω) ∂P :=
            (lintegral_tsum fun n => ((hv n).mono hG).aemeasurable.ennreal_ofReal.restrict).symm
        _ ≤ ∫⁻ ω in {ω | W ω ≤ m}, m ∂P := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem (hG _ hT), ae_restrict_of_ae hall] with ω hω h2
            simp only [h2]; exact hω
        _ ≤ m := by
            rw [setLIntegral_const]
            exact (mul_le_mul_of_nonneg_left prob_le_one (zero_le)).trans (mul_one _).le
    have h2 := ae_lt_top' (AEMeasurable.ennreal_tsum fun n => (hf n).ennreal_ofReal.restrict)
      (lt_of_le_of_lt h1 (ENNReal.natCast_lt_top m)).ne
    filter_upwards [(ae_restrict_iff' (hG _ hT)).1 h2] with ω hω hWm
    have h3 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top (hω hWm).ne
    have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
    exact h4.congr fun n => ENNReal.toReal_ofReal (hf0 n ω)
  filter_upwards [ae_all_iff.2 key, hs, hall] with ω h1 h2 h3
  have h4 : W ω < ⊤ := by
    refine lt_of_le_of_lt (le_of_eq ?_) h2
    exact tsum_congr fun n => by rw [h3 n]
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt h4.ne
  exact h1 m hm.le

/-- **Summable variances.** -/
theorem CG.tendsto_zero (hG : G ≤ mΩ) {Y v : ℕ → Ω → ℝ} (h : ∀ n, CG P G (Y n) (v n))
    (hs : ∀ᵐ ω ∂P, ∑' n, ENNReal.ofReal (v n ω) < ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 0) := by
  filter_upwards [tendsto_zero_of_cond (f := fun n ω => Y n ω ^ 2) hG
    (fun n => (h n).meas.pow_const 2) (fun n ω => sq_nonneg _) (fun n => (h n).vm)
    (fun n S hS => (h n).moment hG hS) hs] with ω h5
  have h6 := h5.sqrt
  rw [Real.sqrt_zero] at h6
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 (h6.congr fun n => ?_)
  exact Real.sqrt_sq_eq_abs _

/-- **Limits.** -/
theorem CG.lim (hG : G ≤ mΩ) {Y v : ℕ → Ω → ℝ} (h : ∀ n, CG P G (Y n) (v n)) {Y' v' : Ω → ℝ}
    (hY : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (Y' ω)))
    (hv : ∀ᵐ ω ∂P, Tendsto (fun n => v n ω) atTop (𝓝 (v' ω))) : CG P G Y' v' := by
  have hnn := ae_all_iff.2 fun n => (h n).nn
  have hvG : AEStronglyMeasurable[G] v' P := by
    have hm : ∀ n, ∃ w : Ω → ℝ, Measurable[G] w ∧ v n =ᵐ[P] w := fun n =>
      ⟨(h n).vm.mk _, (h n).vm.stronglyMeasurable_mk.measurable, (h n).vm.ae_eq_mk⟩
    choose w hw hvw using hm
    refine ⟨fun ω => limsup (fun n => w n ω) atTop,
      (Measurable.limsup fun n => hw n).stronglyMeasurable, ?_⟩
    filter_upwards [hv, ae_all_iff.2 hvw] with ω h1 h2
    exact ((h1.congr fun n => h2 n).limsup_eq).symm
  refine ⟨aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (h n).meas) hY, hvG, ?_,
    fun s S hS => ?_⟩
  · filter_upwards [hv, hnn] with ω h1 h2
    exact ge_of_tendsto' h1 h2
  · have h1 : Tendsto (fun n => ∫ ω in S, cis (s * Y n ω) ∂P) atTop
        (𝓝 (∫ ω in S, cis (s * Y' ω) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
        (integrable_const _) (fun n => Eventually.of_forall fun ω => (norm_cis1 _).le) ?_
      · exact ((continuous_cis'.measurable.comp_aemeasurable
          ((h n).meas.const_mul s)).aestronglyMeasurable).restrict
      · filter_upwards [ae_restrict_of_ae hY] with ω hω
        exact (continuous_cis'.tendsto _).comp (hω.const_mul s)
    have h2 : Tendsto (fun n => ∫ ω in S, ((Real.exp (-(s ^ 2 * v n ω / 2)) : ℝ) : ℂ) ∂P) atTop
        (𝓝 (∫ ω in S, ((Real.exp (-(s ^ 2 * v' ω / 2)) : ℝ) : ℂ) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
        (integrable_const _) (fun n => ?_) ?_
      · exact ((Complex.measurable_ofReal.comp_aemeasurable (Real.measurable_exp.comp_aemeasurable
          ((((h n).vm' hG).const_mul (s ^ 2)).div_const 2).neg)).aestronglyMeasurable).restrict
      · filter_upwards [ae_restrict_of_ae (h n).nn] with ω hω
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have := mul_nonneg (sq_nonneg s) hω
        exact Real.exp_le_one_iff.2 (by linarith)
      · filter_upwards [ae_restrict_of_ae hv] with ω hω
        have hc : Continuous fun x : ℝ => ((Real.exp (-(s ^ 2 * x / 2)) : ℝ) : ℂ) := by fun_prop
        exact (hc.tendsto _).comp hω
    exact tendsto_nhds_unique h1 (h2.congr fun n => ((h n).char s S hS).symm)

theorem CG.congr {Y' v' : Ω → ℝ} (h : CG P G Y v) (hY : Y =ᵐ[P] Y') (hv : v =ᵐ[P] v') :
    CG P G Y' v' := by
  refine ⟨h.meas.congr hY, h.vm.congr hv, ?_, fun s S hS => ?_⟩
  · filter_upwards [h.nn, hv] with ω h1 h2; rwa [← h2]
  · have e1 : ∫ ω in S, cis (s * Y' ω) ∂P = ∫ ω in S, cis (s * Y ω) ∂P :=
      integral_congr_ae (ae_restrict_of_ae (hY.mono fun ω h => by simp only [h]))
    have e2 : ∫ ω in S, ((Real.exp (-(s ^ 2 * v' ω / 2)) : ℝ) : ℂ) ∂P =
        ∫ ω in S, ((Real.exp (-(s ^ 2 * v ω / 2)) : ℝ) : ℂ) ∂P :=
      integral_congr_ae (ae_restrict_of_ae (hv.mono fun ω h => by simp only [h]))
    rw [e1, e2, h.char s S hS]

theorem CG.smul (h : CG P G Y v) (c : ℝ) : CG P G (fun ω => c * Y ω) fun ω => c ^ 2 * v ω := by
  refine ⟨h.meas.const_mul c, h.vm.const_mul (c ^ 2), h.nn.mono fun ω hω => by positivity,
    fun s S hS => ?_⟩
  have := h.char (s * c) S hS
  refine Eq.trans ?_ (this.trans ?_)
  · simp only [mul_assoc]
  · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    show ((Real.exp (-((s * c) ^ 2 * v ω / 2)) : ℝ) : ℂ) = _
    rw [mul_pow, mul_assoc]

end IGBlueprint.Lib.N22_1Fin
