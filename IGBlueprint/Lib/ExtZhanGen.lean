import IGBlueprint.Lib.ExtZhanMarkov

/-! # The generator equation for `f(x) = E exp (-Λ(x))` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped NNReal ENNReal
open QuantumZipper

namespace IGBlueprint.Lib.ExtZhan

variable {κ : ℝ} {ι : Type} [Fintype ι]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ}

theorem disc_le_one {W : ℝ → ℝ} {m : ι → ι → ℝ} (hm : ∀ i j, 0 ≤ m i j) (x : ι → ℝ) {F : (ι → ℝ) → ℝ}
    {t C : ℝ} (ht : 0 ≤ t) (hF : |F (Xv W x t)| ≤ C) : |disc W x (lamR m) F t| ≤ C := by
  have h1 : Real.exp (-acc W x (lamR m) t) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2
    (intervalIntegral.integral_nonneg ht fun s _ => lamR_nonneg hm _))
  rw [disc, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans hF

theorem FF_mem (tf : TFrame κ P 𝓕 B) {m : ι → ι → ℝ} (hm : ∀ i j, 0 ≤ m i j) (x : ι → ℝ) :
    0 ≤ FF κ P B m x ∧ FF κ P B m x ≤ 1 := by
  have hP := tf.bm.isProbabilityMeasure'
  refine ⟨integral_nonneg fun ω => (Real.exp_pos _).le, ?_⟩
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => (Real.exp_pos _).le) (integrable_const (1 : ℝ))
    (ae_of_all _ fun ω => Real.exp_le_one_iff.2 (neg_nonpos.2 (Lam_nonneg hm x)))).trans (by simp)

/-- **The martingale.** -/
theorem mart (hκ : 0 < κ) (hκ4 : κ < 4) (tf : TFrame κ P 𝓕 B) {m : ι → ι → ℝ} (hm : ∀ i j, 0 ≤ m i j)
    {a b : ι} (hFc : ContinuousOn (FF κ P B m) (Cfg a b)) {x : ι → ℝ} (hx : x ∈ Cfg a b) :
    Martingale (fun (t : ℝ≥0) ω => disc (drive κ B ω) x (lamR m) (FF κ P B m) t) 𝓕 P := by
  have hP := tf.bm.isProbabilityMeasure'
  have hme : ∀ t : ℝ≥0, Measurable[𝓕 t] fun ω => disc (drive κ B ω) x (lamR m) (FF κ P B m) t := fun t =>
    tf.toFrame.measurable_disc (Cfg.pos hx) (contOn_lamR m) (hFc.mono (Ord_subset_Cfg hx)) t
  have hint : ∀ t : ℝ≥0, Integrable (fun ω => disc (drive κ B ω) x (lamR m) (FF κ P B m) t) P := fun t =>
    Integrable.of_bound ((hme t).mono (𝓕.le t) le_rfl).aestronglyMeasurable 1 (ae_of_all _ fun ω =>
      disc_le_one hm x t.coe_nonneg (by
        have := FF_mem tf hm (Xv (drive κ B ω) x t)
        rw [abs_of_nonneg this.1]; exact this.2))
  refine ⟨fun t => (hme t).stronglyMeasurable, fun s t hst => ?_⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hint t) (fun _ _ _ => (hint s).integrableOn)
    (fun A hA _ => ?_) (hme s).stronglyMeasurable.aestronglyMeasurable
  rw [← markov hκ hκ4 tf hm hx s hA, ← markov hκ hκ4 tf hm hx t (𝓕.mono hst _ hA)]

/-- Optional stopping. -/
theorem disc_stop (hκ : 0 < κ) (hκ4 : κ < 4) (tf : TFrame κ P 𝓕 B) {m : ι → ι → ℝ} (hm : ∀ i j, 0 ≤ m i j)
    {a b : ι} (hFc : ContinuousOn (FF κ P B m) (Cfg a b)) {x : ι → ℝ} (hx : x ∈ Cfg a b)
    {T : ℝ≥0} {σ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)) (hσT : ∀ ω, σ ω ≤ T) :
    ∫ ω, disc (drive κ B ω) x (lamR m) (FF κ P B m) (σ ω) ∂P = FF κ P B m x := by
  have hP := tf.bm.isProbabilityMeasure'
  have h1 := Semimart.martingale_stopE (mart hκ hκ4 tf hm hFc hx) (fun ω => continuous_nn
    ((tf.alive ω).contOn_disc (Cfg.pos hx) (contOn_lamR m) (hFc.mono (Ord_subset_Cfg hx)))) hσ
  have h2 := h1.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
  simp only [Measure.restrict_univ, zero_le, inf_of_le_left, inf_of_le_right, hσT] at h2
  rw [← h2]
  simp only [NNReal.coe_zero, (tf.alive _).disc_zero (Cfg.pos hx)]
  simp

theorem contOn_gen {F : (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} (hU : IsOpen U) (hp : ∀ y ∈ U, ∀ i, 0 < y i)
    (hF : ContDiffOn ℝ 2 F U) : ContinuousOn (gen κ F) U := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by norm_num)
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ F)) U := h1.continuousOn_fderiv_of_isOpen hU (by norm_num)
  unfold gen
  refine (h1.continuousOn.clm_apply (continuousOn_pi.2 fun i => ?_)).add (continuousOn_const.mul
    ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const))
  exact continuousOn_const.div (continuous_apply i).continuousOn fun y hy => (hp y hy i).ne'

/-- Averages of a continuous function near `0`. -/
theorem tendsto_avg {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1) * ∫ s in (0 : ℝ)..1 / ((k : ℝ) + 1), g s) atTop (𝓝 (g 0)) := by
  let g' : ℝ → ℝ := fun s => g (max s 0)
  have hg' : Continuous g' := hg.comp_continuous (by fun_prop) fun s => mem_Ici.2 (le_max_right _ _)
  have h1 : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, g' s) (g' 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hg'.intervalIntegrable _ _)
      (hg'.stronglyMeasurableAtFilter _ _) hg'.continuousAt
  have h2 := h1.tendsto_slope_zero
  have h3 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => by simp only [mem_compl_iff, mem_singleton_iff]; positivity⟩
  have h4 := h2.comp h3
  have e0 : g' 0 = g 0 := by simp [g']
  rw [e0] at h4
  refine h4.congr fun k => ?_
  have hk : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
  simp only [Function.comp_apply, zero_add, intervalIntegral.integral_same, sub_zero, smul_eq_mul,
    one_div, inv_inv]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [← one_div, uIcc_of_le hk] at hs
  simp only [g', max_eq_left hs.1]

/-- **The generator equation.** -/
theorem gen_FF [Nonempty ι] (hκ : 0 < κ) (hκ4 : κ < 4) (tf : TFrame κ P 𝓕 B) {m : ι → ι → ℝ}
    (hm : ∀ i j, 0 ≤ m i j) {a b : ι} (hF : ContDiffOn ℝ 3 (FF κ P B m) (Cfg a b)) {x : ι → ℝ}
    (hx : x ∈ Cfg a b) : gen κ (FF κ P B m) x = lamR m x * FF κ P B m x := by
  have hP := tf.bm.isProbabilityMeasure'
  set F := FF κ P B m with hFdef
  have hUp : ∀ y ∈ Cfg a b, ∀ i, 0 < y i := fun y hy => Cfg.pos hy
  set h : (ι → ℝ) → ℝ := fun y => gen κ F y - lamR m y * F y with hh
  have hhc : ContinuousOn h (Cfg a b) := (contOn_gen (isOpen_Cfg a b) hUp (hF.of_le (by norm_num))).sub
    (((contOn_lamR m).mono hUp).mul hF.continuousOn)
  suffices h x = 0 by simp only [hh] at this; linarith
  obtain ⟨σ, hσ, hσ1, hσK, hσe⟩ := tf.toFrame.exists_exit (Cfg.pos hx) 1
  obtain ⟨n, hn⟩ : ∃ n, P {ω | σ n ω = 0} ≠ 1 := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ᵐ ω ∂P, ∀ n, σ n ω = 0 := ae_all_iff.2 fun n => by
      have hms : MeasurableSet {ω | σ n ω = 0} :=
        (StrongMarkov.measurable_of_isStoppingTime (hσ n)) (measurableSet_singleton 0)
      exact (prob_compl_eq_zero_iff hms).2 (hcon n)
    obtain ⟨ω, hω⟩ := h1.exists
    obtain ⟨n₀, hn₀⟩ := hσe ω
    have := hn₀ n₀ le_rfl
    rw [hω n₀] at this; exact zero_ne_one this
  obtain ⟨K, hK, hKO, hKp⟩ := hσK n
  have hKC := hKO.trans (Ord_subset_Cfg hx)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hhc.mono hKC)
  let τ : ℕ → Ω → ℝ≥0 := fun k ω => min (σ n ω) (1 / ((k : ℝ≥0) + 1))
  have hτ : ∀ k, IsStoppingTime 𝓕 fun ω => (τ k ω : WithTop ℝ≥0) := fun k => by
    simpa [τ] using (hσ n).min (isStoppingTime_const 𝓕 (1 / ((k : ℝ≥0) + 1)))
  let J : ℕ → Ω → ℝ := fun k ω => ∫ s in (0 : ℝ)..τ k ω, disc (drive κ B ω) x (lamR m) h s
  have hito : ∀ k, Integrable (J k) P ∧ ∫ ω, J k ω ∂P = 0 := fun k => by
    have h1 := tf.toFrame.ito hκ (Cfg.pos hx) (isOpen_Cfg a b) hUp hF (contOn_lamR m) hK hKC (T := 1) (hτ k)
      (fun ω => (min_le_left _ _).trans (hσ1 n ω)) fun ω t ht => hKp ω t (ht.trans (min_le_left _ _))
    have h2 := disc_stop hκ hκ4 tf hm hF.continuousOn hx (T := 1) (hτ k)
      (fun ω => (min_le_left _ _).trans (hσ1 n ω))
    refine ⟨h1.2.1, ?_⟩
    have h3 := h1.2.2
    change ∫ ω, disc (drive κ B ω) x (lamR m) F (τ k ω) ∂P = F x + ∫ ω, J k ω ∂P at h3
    rw [h2] at h3
    linarith
  have hlim : Tendsto (fun k : ℕ => ∫ ω, ((k : ℝ) + 1) * J k ω ∂P) atTop
      (𝓝 (∫ ω, ({ω | σ n ω = 0}ᶜ).indicator (fun _ => h x) ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun k => ((hito k).1.const_mul _).aestronglyMeasurable) (integrable_const C)
      (fun k => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · have h1 : ‖J k ω‖ ≤ C * |(τ k ω : ℝ) - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
        rw [uIoc_of_le (τ k ω).coe_nonneg] at hs
        refine disc_le_one hm x hs.1.le (hC _ (hKp ω ⟨s, hs.1.le⟩ ?_))
        exact le_trans (show (⟨s, hs.1.le⟩ : ℝ≥0) ≤ τ k ω from hs.2) (min_le_left _ _)
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ (hKp ω 0 zero_le))
      have h2 : (τ k ω : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
        have : τ k ω ≤ 1 / ((k : ℝ≥0) + 1) := min_le_right _ _
        exact_mod_cast this
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [sub_zero, abs_of_nonneg (τ k ω).coe_nonneg] at h1
      rw [norm_mul, Real.norm_of_nonneg hk.le]
      calc ((k : ℝ) + 1) * ‖J k ω‖ ≤ ((k : ℝ) + 1) * (C * (1 / ((k : ℝ) + 1))) := by gcongr; exact h1.trans (by gcongr)
        _ = C := by field_simp
    · by_cases h0 : σ n ω = 0
      · have : ∀ k, J k ω = 0 := fun k => by
          have : τ k ω = 0 := by simp only [τ, h0]; exact min_eq_left zero_le
          simp only [J, this, NNReal.coe_zero, intervalIntegral.integral_same]
        simp [this, h0]
      · rw [indicator_of_mem (by exact h0)]
        have h1 := tendsto_avg ((tf.alive ω).contOn_disc (Cfg.pos hx) (contOn_lamR m)
          (hhc.mono (Ord_subset_Cfg hx)))
        rw [(tf.alive ω).disc_zero (Cfg.pos hx)] at h1
        refine h1.congr' ?_
        have h2 : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < σ n ω :=
          tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const
            (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h0))
        filter_upwards [h2] with k hk
        have h3 : (τ k ω : ℝ) = 1 / ((k : ℝ) + 1) := by
          have : τ k ω = 1 / ((k : ℝ≥0) + 1) := min_eq_right (by
            rw [← NNReal.coe_le_coe]; push_cast; exact hk.le)
          rw [this]; push_cast; rfl
        simp only [J, h3]
  have hzero : ∀ k : ℕ, ∫ ω, ((k : ℝ) + 1) * J k ω ∂P = 0 := fun k => by
    rw [integral_const_mul, (hito k).2, mul_zero]
  simp only [hzero] at hlim
  have h5 := tendsto_nhds_unique tendsto_const_nhds hlim
  have hms : MeasurableSet {ω | σ n ω = 0} :=
    (StrongMarkov.measurable_of_isStoppingTime (hσ n)) (measurableSet_singleton 0)
  rw [integral_indicator hms.compl, setIntegral_const, smul_eq_mul] at h5
  rcases mul_eq_zero.1 h5.symm with h6 | h6
  · exfalso
    rw [measureReal_eq_zero_iff] at h6
    exact hn ((prob_compl_eq_zero_iff hms).1 h6)
  · exact h6

end IGBlueprint.Lib.ExtZhan
