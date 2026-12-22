import IGBlueprint.Lib.N21_3FinW4

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

/-! # Node 21.3: the separator direction has no singular part at collisions -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.Semimart

/-- On almost every ray the inverse half-gap is integrable up to the horizon. -/
theorem ae_inv_hs {p : Seed} (hp : p.good) (hk : kap p ≠ 0) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (S : ℝ) (T : ℝ≥0) : ∀ᵐ x ∂J,
      (∀ᵐ v ∂(volume.restrict (Ioc S (S + T))), 0 < hs v x.1) ∧
      IntegrableOn (fun v => (hs v x.1)⁻¹) (Ioc S (S + T)) := by
  have : IsProbabilityMeasure J := hJ.1
  have h := inv_hs_lintegral hp hk hJ S T
  have hm0 : Measurable fun z : ℝ × PlanePair p => hs z.1 z.2.1 := by
    have h := measurable_hs.comp (measurable_timeRay p)
    exact h
  have hm : Measurable fun z : ℝ × PlanePair p => (ENNReal.ofReal (hs z.1 z.2.1))⁻¹ :=
    hm0.ennreal_ofReal.inv
  rw [lintegral_prod_symm _ hm.aemeasurable] at h
  have h1 := ae_lt_top hm.lintegral_prod_left' h.ne
  filter_upwards [h1] with x hx
  have hmx : Measurable fun v => hs v x.1 := (continuous_hs x.1).measurable
  have h2 := ae_lt_top hmx.ennreal_ofReal.inv hx.ne
  have h3 : ∀ᵐ v ∂(volume.restrict (Ioc S (S + T))), 0 < hs v x.1 := by
    filter_upwards [h2] with v hv
    by_contra h0
    rw [Pi.inv_apply] at hv
    rw [ENNReal.ofReal_eq_zero.2 (not_lt.1 h0), ENNReal.inv_zero] at hv
    exact lt_irrefl _ hv
  refine ⟨h3, hmx.inv.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (h3.mono fun v hv => (inv_pos.2 hv).le)]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_)) hx
  filter_upwards [h3] with v hv
  rw [ENNReal.ofReal_inv_of_pos hv]

theorem se_le_two {ε : ℝ} (hε1 : ε ≤ 1) (v : ℝ) (e : PlaneRay) : se ε v e ≤ 2 := by
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  have := (hs_sq_mem v e).2
  unfold hs; linarith

theorem tendsto_se (v : ℝ) (e : PlaneRay) :
    Tendsto (fun n : ℕ => se (1 / ((n : ℝ) + 1)) v e) atTop (𝓝 (hs v e)) := by
  have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h3 := (h1.const_add (hs v e ^ 2)).sqrt
  rwa [add_zero, Real.sqrt_sq (hs_nonneg _ _)] at h3

section Meas

variable {p : Seed}

/-- Reading a time-dependent function of the ray at a measurable time. -/
theorem measurable_at_time {g : ℝ × PlaneRay → ℝ} (hg : Measurable g) {S : ℝ}
    {τ : PlanePair p → ℝ≥0} (hτ : Measurable τ) :
    Measurable fun x : PlanePair p => g (S + τ x, x.1) := by
  have h1 : Measurable fun x : PlanePair p => x.1 := measurable_fst
  have h2 : Measurable fun x : PlanePair p => S + (τ x : ℝ) :=
    measurable_const.add (measurable_subtype_coe.comp hτ)
  exact hg.comp (h2.prodMk h1)

/-- The time integral up to a measurable time. -/
theorem measurable_timeIntegral {g : ℝ × PlaneRay → ℝ} (hg : Measurable g) {S : ℝ} {T : ℝ≥0}
    {τ : PlanePair p → ℝ≥0} (hτ : Measurable τ) (hτT : ∀ x, τ x ≤ T) :
    Measurable fun x : PlanePair p => ∫ v in S..(S + τ x), g (v, x.1) := by
  have h2 : Measurable fun z : ℝ × PlanePair p => S + (τ z.2 : ℝ) :=
    measurable_const.add (measurable_subtype_coe.comp (hτ.comp measurable_snd))
  have hE : MeasurableSet {z : ℝ × PlanePair p | z.1 ≤ S + τ z.2} :=
    measurableSet_le measurable_fst h2
  have h3 : Measurable fun z : ℝ × PlanePair p => g (z.1, z.2.1) := by
    have h := hg.comp (measurable_timeRay p)
    exact h
  have h4 := ((h3.indicator hE).stronglyMeasurable.integral_prod_left'
    (μ := volume.restrict (Ioc S (S + T)))).measurable
  refine (congrArg (fun f => Measurable f) (funext fun x => ?_)).mp h4
  have e : (fun v => {z : ℝ × PlanePair p | z.1 ≤ S + τ z.2}.indicator
      (fun z => g (z.1, z.2.1)) (v, x)) = (Iic (S + (τ x : ℝ))).indicator fun v => g (v, x.1) := by
    funext v
    by_cases hv : v ≤ S + τ x
    · rw [indicator_of_mem (show (v, x) ∈ {z : ℝ × PlanePair p | z.1 ≤ S + τ z.2} from hv),
        indicator_of_mem (mem_Iic.2 hv)]
    · rw [indicator_of_notMem (show (v, x) ∉ {z : ℝ × PlanePair p | z.1 ≤ S + τ z.2} from hv),
        indicator_of_notMem (by simpa using hv)]
  rw [e, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
    intervalIntegral.integral_of_le (le_add_of_nonneg_right (τ x).coe_nonneg), min_eq_right]
  exact add_le_add_right (NNReal.coe_le_coe.2 (hτT x)) S

end Meas

/-! ### Pathwise limits -/

section Path

variable {p : Seed} (hp : p.good) (hk : kap p ≠ 0) {j0 jh : ℝ → ℝ} (c0 : ContDiff ℝ 3 j0)
  (ch : ContDiff ℝ 3 jh) (γ γ' : Fin 2 → ℝ)

theorem tendsto_Wv (v : ℝ) (e : PlaneRay) : Tendsto (fun n : ℕ =>
    Wv p j0 jh γ γ' (se (1 / ((n : ℝ) + 1)) v e) v e) atTop (𝓝 (Wv p j0 jh γ γ' (hs v e) v e)) := by
  have h : Continuous fun s => Wv p j0 jh γ γ' s v e := by unfold Wv; fun_prop
  exact (h.tendsto _).comp (tendsto_se v e)

include hp c0 ch in
/-- **The time integrals of the generators converge.** -/
theorem tendsto_int_Gs {e : PlaneRay} {S R T : ℝ} (hSR : S ≤ R) (hRT : R ≤ T)
    (h0 : ∀ᵐ v ∂(volume.restrict (Ioc S T)), 0 < hs v e)
    (hi : IntegrableOn (fun v => (hs v e)⁻¹) (Ioc S T))
    (hc : ∀ n : ℕ, Continuous fun v => Gs p j0 jh γ γ' (se (1 / ((n : ℝ) + 1)) v e) v e) :
    Tendsto (fun n : ℕ => ∫ v in S..R, Gs p j0 jh γ γ' (se (1 / ((n : ℝ) + 1)) v e) v e) atTop
      (𝓝 (∫ v in S..R, Gs p j0 jh γ γ' (hs v e) v e)) := by
  obtain ⟨C, hC, hb⟩ := exists_Gs_bound hp c0 ch γ γ'
  have hsub : Ioc S R ⊆ Ioc S T := Ioc_subset_Ioc_right hRT
  have h0' := ae_restrict_of_ae_restrict_of_subset hsub h0
  simp only [intervalIntegral.integral_of_le hSR]
  refine tendsto_integral_of_dominated_convergence (fun v => C * (hs v e)⁻¹)
    (fun n => (hc n).aestronglyMeasurable) ((hi.mono_set hsub).const_mul C) (fun n => ?_) ?_
  · filter_upwards [h0'] with v hv
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hε1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h1 := (hb _ v e (hs_le_se hε.le v e) (se_pos hε v e) (se_le_two hε1 v e)).1
    rw [Real.norm_eq_abs]
    refine h1.trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hv (hs_le_se hε.le v e)) hC
  · filter_upwards [h0'] with v hv
    exact ((continuousAt_Gs p j0 jh γ γ' v e hv).1.tendsto).comp (tendsto_se v e)

include hp c0 ch in
/-- **The time integrals of the squared brackets vanish in the limit.** -/
theorem tendsto_int_Ds {e : PlaneRay} {S R T : ℝ} (hSR : S ≤ R) (hRT : R ≤ T)
    (h0 : ∀ᵐ v ∂(volume.restrict (Ioc S T)), 0 < hs v e)
    (hD : ∀ v ∈ Ioo S R, 0 < hs v e → Ds p j0 jh γ γ' (hs v e) v e = 0)
    (hc : ∀ n : ℕ, Continuous fun v => Ds p j0 jh γ γ' (se (1 / ((n : ℝ) + 1)) v e) v e) :
    Tendsto (fun n : ℕ => ∫ v in S..R, Ds p j0 jh γ γ' (se (1 / ((n : ℝ) + 1)) v e) v e ^ 2) atTop
      (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := exists_Gs_bound hp c0 ch γ γ'
  have hsub : Ioo S R ⊆ Ioc S T := (Ioo_subset_Ioc_self).trans (Ioc_subset_Ioc_right hRT)
  have h0' := ae_restrict_of_ae_restrict_of_subset hsub h0
  simp only [intervalIntegral.integral_of_le hSR, integral_Ioc_eq_integral_Ioo]
  have key := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioo S R))
    (F := fun (n : ℕ) v => Ds p j0 jh γ γ' (se (1 / ((n : ℝ) + 1)) v e) v e ^ 2)
    (f := fun _ => (0 : ℝ)) (fun _ => C ^ 2)
    (fun n => ((hc n).pow 2).aestronglyMeasurable) (integrable_const _) (fun n => ?_) ?_
  · simpa using key
  · refine Eventually.of_forall fun v => ?_
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hε1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h1 := (hb _ v e (hs_le_se hε.le v e) (se_pos hε v e) (se_le_two hε1 v e)).2
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  · filter_upwards [h0', ae_restrict_mem measurableSet_Ioo] with v hv hvm
    have h1 := (((continuousAt_Gs p j0 jh γ γ' v e hv).2.tendsto).comp (tendsto_se v e)).pow 2
    rw [hD v hvm hv, zero_pow two_ne_zero] at h1
    exact h1

end Path

end IGBlueprint.Lib.N21_3Fin
