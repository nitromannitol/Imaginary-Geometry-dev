import IGBlueprint.Lib.PrintedP16U1Cur4

set_option autoImplicit false
noncomputable section

open Complex Set Filter Topology Metric MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Real

/-! # The separator chain at a curve filtration, part 5

The declarations of the chain up to `ae_inv_hs` which name the record Markov property, restated
for `CurveMarkov`. The proofs are those of the library. -/

namespace IGBlueprint.Lib.N21_3U

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.Semimart
variable {p : Seed} {J : Measure (PlanePair p)} (hJ : CurveMarkov p J)
include hJ
/-- **Itô's formula in mean.** -/
theorem ito_mean {F : (Fin 2 → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) (S : ℝ) (T : ℝ≥0) :
    ∫ x : PlanePair p, (F (Yv p (S + T) x.1) - F (Yv p S x.1) -
      ∫ v in S..(S + T), gen p F v x.1) ∂J = 0 := by
  have : IsProbabilityMeasure J := hJ.1
  obtain ⟨M, K, h⟩ := ito_sg hJ S T
  have key := h.integral_mul_ito_eq_zero_smooth hF (zero_le : (0 : ℝ≥0) ≤ T)
    (ξ := fun _ => 1) stronglyMeasurable_const (fun _ => by simp)
  rw [← key]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [one_mul, NNReal.coe_zero]
  rw [integral_itoGen_path p F S le_rfl x.1, min_self, min_eq_left T.coe_nonneg, add_zero]
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.Semimart
variable {p : Seed} (hp : p.good) (hk : kap p ≠ 0) {J : Measure (PlanePair p)}
  (hJ : CurveMarkov p J)
include hp hk hJ
/-- **The mean inverse of the regularised half-gap, uniformly in the regularisation.** -/
theorem inv_se_mean (S : ℝ) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ x : PlanePair p, (∫ v in S..(S + T), 1 / se ε v x.1) ∂J ≤
      2 * cco p / dco p * (2 + invC p / 2 * T) := by
  have : IsProbabilityMeasure J := hJ.1
  have hd := dco_pos hp
  have hc := cco_pos hp
  obtain ⟨f, hf, hfe⟩ := exists_rt hε
  have hF := contDiff_blk p 1 0 hf
  obtain ⟨B, hB, hb⟩ := exists_gen_bound p hF
  have hST : S ≤ S + T := le_add_of_nonneg_right T.2
  have hval : ∀ v e, blk p 1 0 f (Yv p v e) = se ε v e := fun v e => by
    have ha : aff 1 0 (Yv p v e) = 1 := by simp [aff]
    unfold blk
    rw [ha, one_mul, rr_Yv v e hk, (hfe _ (hs_sq_mem v e)).1]; rfl
  have hse2 : ∀ v e, se ε v e ≤ 2 := fun v e => by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have := (hs_sq_mem v e).2
    unfold hs; linarith
  have hsi : ∀ v e, 1 / se ε v e ≤ 1 / Real.sqrt ε := fun v e =>
    one_div_le_one_div_of_le (Real.sqrt_pos.2 hε)
      (Real.sqrt_le_sqrt (by have := sq_nonneg (hs v e); linarith))
  -- the time integrals are bounded and measurable
  have hm1 : Measurable fun x : PlanePair p => ∫ v in S..(S + T), 1 / se ε v x.1 := by
    have h : StronglyMeasurable fun z : ℝ × PlanePair p => 1 / se ε z.1 z.2.1 :=
      (((measurable_se ε).comp (measurable_timeRay p)).const_div 1).stronglyMeasurable
    have h2 := (h.integral_prod_left' (μ := volume.restrict (Ioc S (S + T)))).measurable
    simpa only [intervalIntegral.integral_of_le hST] using h2
  have hm2 : Measurable fun x : PlanePair p => ∫ v in S..(S + T), gen p (blk p 1 0 f) v x.1 := by
    have h : StronglyMeasurable fun z : ℝ × PlanePair p => gen p (blk p 1 0 f) z.1 z.2.1 :=
      ((measurable_gen p hF).comp (measurable_timeRay p)).stronglyMeasurable
    have h2 := (h.integral_prod_left' (μ := volume.restrict (Ioc S (S + T)))).measurable
    simpa only [intervalIntegral.integral_of_le hST] using h2
  have hi1 : Integrable (fun x : PlanePair p => ∫ v in S..(S + T), 1 / se ε v x.1) J := by
    refine integrable_bdd hJ hm1 (B := 1 / Real.sqrt ε * |S + T - S|) fun x => ?_
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v _ => ?_
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.2 (se_pos hε v x.1))]
    exact hsi v x.1
  have hi2 : Integrable (fun x : PlanePair p =>
      ∫ v in S..(S + T), gen p (blk p 1 0 f) v x.1) J := by
    refine integrable_bdd hJ hm2 (B := B * |S + T - S|) fun x => ?_
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun v _ => (hb v x.1).2.1
  have hmF : ∀ v, Measurable fun x : PlanePair p => blk p 1 0 f (Yv p v x.1) := fun v =>
    hF.continuous.measurable.comp ((measurable_Yv p v).comp measurable_fst)
  have hiF : ∀ v, Integrable (fun x : PlanePair p => blk p 1 0 f (Yv p v x.1)) J := fun v =>
    integrable_bdd hJ (hmF v) fun x => (hb v x.1).1
  have h0 := ito_mean hJ hF S T
  have hpt : ∀ x : PlanePair p, blk p 1 0 f (Yv p (S + T) x.1) - blk p 1 0 f (Yv p S x.1) -
      (∫ v in S..(S + T), gen p (blk p 1 0 f) v x.1) ≤
      2 - (dco p / cco p / 2 * (∫ v in S..(S + T), 1 / se ε v x.1) - invC p / 2 * T) := by
    intro x
    have hci : Continuous fun v => 1 / se ε v x.1 :=
      continuous_const.div (continuous_se ε x.1) fun v => (se_pos hε v x.1).ne'
    have h1 : dco p / cco p / 2 * (∫ v in S..(S + T), 1 / se ε v x.1) - invC p / 2 * T ≤
        ∫ v in S..(S + T), gen p (blk p 1 0 f) v x.1 := by
      have e : dco p / cco p / 2 * (∫ v in S..(S + T), 1 / se ε v x.1) - invC p / 2 * T =
          ∫ v in S..(S + T), (dco p / cco p / 2 * (1 / se ε v x.1) - invC p / 2) := by
        rw [intervalIntegral.integral_sub ((hci.const_mul _).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [e]
      refine intervalIntegral.integral_mono_on hST
        (((hci.const_mul _).sub continuous_const).intervalIntegrable _ _)
        ((continuous_gen p hF x.1).intervalIntegrable _ _) fun v _ => ?_
      have := gen_rt_ge hp hk hε hf hfe v x.1
      have h2 : dco p / cco p / 2 * (1 / se ε v x.1) = dco p / cco p / (2 * se ε v x.1) := by
        rw [mul_one_div, div_div]
      rw [h2]; exact this
    have h2 := hse2 (S + T) x.1
    have h3 := se_pos hε S x.1
    rw [hval, hval]
    linarith
  have h1 := integral_mono (((hiF (S + T)).sub (hiF S)).sub hi2)
    ((integrable_const (2 : ℝ)).sub ((hi1.const_mul (dco p / cco p / 2)).sub
      (integrable_const (invC p / 2 * (T : ℝ))))) hpt
  have e1 := integral_sub (μ := J) (integrable_const (2 : ℝ)) ((hi1.const_mul (dco p / cco p / 2)).sub
      (integrable_const (invC p / 2 * (T : ℝ))))
  have e2 := integral_sub (μ := J) (hi1.const_mul (dco p / cco p / 2))
      (integrable_const (invC p / 2 * (T : ℝ)))
  simp only [Pi.sub_apply] at h1 e1
  rw [h0, e1, e2, integral_const_mul, integral_const,
    integral_const, probReal_univ, one_smul, one_smul] at h1
  set I := ∫ x : PlanePair p, (∫ v in S..(S + T), 1 / se ε v x.1) ∂J
  have h2 : dco p / cco p / 2 * I ≤ 2 + invC p / 2 * T := by linarith
  have h3 : 2 * cco p / dco p * (dco p / cco p / 2 * I) = I := by field_simp
  rw [← h3]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.Semimart
variable {p : Seed} (hp : p.good) (hk : kap p ≠ 0) {J : Measure (PlanePair p)}
  (hJ : CurveMarkov p J)
include hp hk hJ
/-- The same bound as a lower integral over time and rays. -/
theorem inv_se_lintegral (S : ℝ) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∫⁻ z : ℝ × PlanePair p, (ENNReal.ofReal (se ε z.1 z.2.1))⁻¹
      ∂((volume.restrict (Ioc S (S + T))).prod J) ≤
        ENNReal.ofReal (2 * cco p / dco p * (2 + invC p / 2 * T)) := by
  have : IsProbabilityMeasure J := hJ.1
  have hST : S ≤ S + T := le_add_of_nonneg_right T.2
  have hmz := measurable_sePair p ε
  have e : ∀ z : ℝ × PlanePair p, (ENNReal.ofReal (se ε z.1 z.2.1))⁻¹ =
      ENNReal.ofReal (1 / se ε z.1 z.2.1) := fun z => by
    rw [one_div, ENNReal.ofReal_inv_of_pos (se_pos hε _ _)]
  have hint : Integrable (fun z : ℝ × PlanePair p => 1 / se ε z.1 z.2.1)
      ((volume.restrict (Ioc S (S + T))).prod J) := by
    refine Integrable.of_bound (hmz.const_div 1).aestronglyMeasurable
      (1 / Real.sqrt ε) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.2 (se_pos hε _ _))]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 hε)
      (Real.sqrt_le_sqrt (by have := sq_nonneg (hs z.1 z.2.1); linarith))
  rw [lintegral_congr e, ← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun z => (one_div_pos.2 (se_pos hε _ _)).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_prod_symm _ hint]
  refine le_trans (le_of_eq ?_) (inv_se_mean hp hk hJ S T hε hε1)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [intervalIntegral.integral_of_le hST]
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.Semimart
variable {p : Seed} (hp : p.good) (hk : kap p ≠ 0) {J : Measure (PlanePair p)}
  (hJ : CurveMarkov p J)
include hp hk hJ
/-- **The inverse half-gap has finite mean time integral.** -/
theorem inv_hs_lintegral (S : ℝ) (T : ℝ≥0) :
    ∫⁻ z : ℝ × PlanePair p, (ENNReal.ofReal (hs z.1 z.2.1))⁻¹
      ∂((volume.restrict (Ioc S (S + T))).prod J) < ⊤ := by
  have hε : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hε1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hlim : ∀ z : ℝ × PlanePair p, Tendsto
      (fun n : ℕ => (ENNReal.ofReal (se (1 / ((n : ℝ) + 1)) z.1 z.2.1))⁻¹)
      atTop (𝓝 (ENNReal.ofReal (hs z.1 z.2.1))⁻¹) := fun z => by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ => se (1 / ((n : ℝ) + 1)) z.1 z.2.1) atTop
        (𝓝 (hs z.1 z.2.1)) := by
      have h3 := (h1.const_add (hs z.1 z.2.1 ^ 2)).sqrt
      rwa [add_zero, Real.sqrt_sq (hs_nonneg _ _)] at h3
    exact (ENNReal.tendsto_ofReal h2).inv
  have hmeas : ∀ n : ℕ, Measurable fun z : ℝ × PlanePair p =>
      (ENNReal.ofReal (se (1 / ((n : ℝ) + 1)) z.1 z.2.1))⁻¹ := fun n =>
    (measurable_sePair p _).ennreal_ofReal.inv
  have hbd := fun n : ℕ => inv_se_lintegral hp hk hJ S T (hε n) (hε1 n)
  rw [lintegral_congr fun z => (hlim z).liminf_eq.symm]
  refine (lintegral_liminf_le hmeas).trans_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top
    (r := 2 * cco p / dco p * (2 + invC p / 2 * T))))
  refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
  obtain ⟨n, hn⟩ := hb.exists
  exact hn.trans (hbd n)
end

section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.Semimart
/-- On almost every ray the inverse half-gap is integrable up to the horizon. -/
theorem ae_inv_hs {p : Seed} (hp : p.good) (hk : kap p ≠ 0) {J : Measure (PlanePair p)}
    (hJ : CurveMarkov p J) (S : ℝ) (T : ℝ≥0) : ∀ᵐ x ∂J,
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
end

end IGBlueprint.Lib.N21_3U
