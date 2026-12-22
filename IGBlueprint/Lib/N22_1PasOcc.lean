import IGBlueprint.Lib.N22_1PasL2

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

/-! # Node 22.1: the inverse half-gap is integrable up to the stop -/

namespace IGBlueprint.Lib.N22_1Pas

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
  IGBlueprint.Lib.Semimart

section Meas

variable {Ω : Type*} [MeasurableSpace Ω] {e : Ω → PlaneRay} (he : Measurable e)
include he

/-- Reading a time-dependent function of the ray at a measurable time. -/
theorem measurable_at {g : ℝ × PlaneRay → ℝ} (hg : Measurable g) {τ : Ω → ℝ}
    (hτ : Measurable τ) : Measurable fun ω => g (τ ω, e ω) :=
  hg.comp (hτ.prodMk he)

/-- The time integral up to a measurable time. -/
theorem measurable_int {g : ℝ × PlaneRay → ℝ} (hg : Measurable g) {S T : ℝ} {τ : Ω → ℝ}
    (hτ : Measurable τ) (hS : ∀ ω, S ≤ τ ω) (hT : ∀ ω, τ ω ≤ T) :
    Measurable fun ω => ∫ v in S..τ ω, g (v, e ω) := by
  have hE : MeasurableSet {z : ℝ × Ω | z.1 ≤ τ z.2} :=
    measurableSet_le measurable_fst (hτ.comp measurable_snd)
  have h3 : Measurable fun z : ℝ × Ω => g (z.1, e z.2) :=
    hg.comp (measurable_fst.prodMk (he.comp measurable_snd))
  have h4 := ((h3.indicator hE).stronglyMeasurable.integral_prod_left'
    (μ := volume.restrict (Ioc S T))).measurable
  refine (congrArg (fun f => Measurable f) (funext fun x => ?_)).mp h4
  have e1 : (fun v => {z : ℝ × Ω | z.1 ≤ τ z.2}.indicator
      (fun z => g (z.1, e z.2)) (v, x)) = (Iic (τ x)).indicator fun v => g (v, e x) := by
    funext v
    by_cases hv : v ≤ τ x
    · rw [indicator_of_mem (show (v, x) ∈ {z : ℝ × Ω | z.1 ≤ τ z.2} from hv),
        indicator_of_mem (mem_Iic.2 hv)]
    · rw [indicator_of_notMem (show (v, x) ∉ {z : ℝ × Ω | z.1 ≤ τ z.2} from hv),
        indicator_of_notMem (by simpa using hv)]
  rw [e1, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
    intervalIntegral.integral_of_le (hS x), min_eq_right (hT x)]

/-- The time integral between two measurable times. -/
theorem measurable_int2 {g : ℝ × PlaneRay → ℝ} (hg : Measurable g)
    (hgc : ∀ y, Continuous fun v => g (v, y)) {S T : ℝ} {σ τ : Ω → ℝ} (hσ : Measurable σ)
    (hτ : Measurable τ) (hS : ∀ ω, S ≤ σ ω) (hσT : ∀ ω, σ ω ≤ T) (hS' : ∀ ω, S ≤ τ ω)
    (hT : ∀ ω, τ ω ≤ T) : Measurable fun ω => ∫ v in σ ω..τ ω, g (v, e ω) := by
  refine (congrArg (fun f => Measurable f) (funext fun x => ?_)).mp
    ((measurable_int he hg hτ hS' hT).sub (measurable_int he hg hσ hS hσT))
  exact (Stp.int_sub (S := S) (hgc (e x)) _ _).symm

end Meas

namespace Stp

variable {p : Seed} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {e : Ω → PlaneRay} {S : ℝ} {T : ℝ≥0} {θ : Ω → ℝ≥0}
  (h : Stp p P F e S T θ) (hp : p.good) (hk : kap p ≠ 0)
include h

omit [IsProbabilityMeasure P] in
theorem measurable_end : Measurable fun ω => S + (θ ω : ℝ) :=
  measurable_const.add (measurable_subtype_coe.comp h.measurable_theta)

omit [IsProbabilityMeasure P] in
theorem end_le (ω : Ω) : S + (θ ω : ℝ) ≤ S + T := by
  have : (θ ω : ℝ) ≤ T := NNReal.coe_le_coe.2 (h.le ω)
  linarith

include hp hk

/-- **The mean inverse of the regularised half-gap, uniformly in the regularisation.** -/
theorem inv_se_mean {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Measurable (fun ω => ∫ v in S..(S + θ ω), 1 / se ε v (e ω)) ∧
    Integrable (fun ω => ∫ v in S..(S + θ ω), 1 / se ε v (e ω)) P ∧
    ∫ ω, (∫ v in S..(S + θ ω), 1 / se ε v (e ω)) ∂P ≤
      2 * cco p / dco p * (2 + invC p / 2 * T) := by
  have hd := dco_pos hp
  have hc := cco_pos hp
  have hC0 : 0 ≤ invC p := by unfold invC; positivity
  obtain ⟨f, hf, hfe⟩ := exists_rt hε
  have hF := contDiff_blk p 1 0 hf
  obtain ⟨B, hB, hb⟩ := exists_gen_bound p hF
  have hST : ∀ ω, S ≤ S + θ ω := fun ω => le_add_of_nonneg_right (θ ω).2
  have hθT : ∀ ω, (θ ω : ℝ) ≤ T := fun ω => NNReal.coe_le_coe.2 (h.le ω)
  have hval : ∀ v e, blk p 1 0 f (Yv p v e) = se ε v e := fun v e => by
    have ha : aff 1 0 (Yv p v e) = 1 := by simp [aff]
    unfold blk
    rw [ha, one_mul, rr_Yv v e hk, (hfe _ (hs_sq_mem v e)).1]; rfl
  have hsi : ∀ v e, 1 / se ε v e ≤ 1 / Real.sqrt ε := fun v e =>
    one_div_le_one_div_of_le (Real.sqrt_pos.2 hε)
      (Real.sqrt_le_sqrt (by have := sq_nonneg (hs v e); linarith))
  have hm1 : Measurable fun ω => ∫ v in S..(S + θ ω), 1 / se ε v (e ω) :=
    measurable_int h.meas (g := fun z => 1 / se ε z.1 z.2) ((measurable_se ε).const_div 1)
      h.measurable_end hST h.end_le
  have hm2 : Measurable fun ω => ∫ v in S..(S + θ ω), gen p (blk p 1 0 f) v (e ω) :=
    measurable_int h.meas (g := fun z => gen p (blk p 1 0 f) z.1 z.2) (measurable_gen p hF)
      h.measurable_end hST h.end_le
  have hlen : ∀ ω, |S + (θ ω : ℝ) - S| ≤ T := fun ω => by
    rw [add_sub_cancel_left, abs_of_nonneg (θ ω).coe_nonneg]; exact hθT ω
  have hi1 : Integrable (fun ω => ∫ v in S..(S + θ ω), 1 / se ε v (e ω)) P := by
    refine integrable_bd hm1 (B := 1 / Real.sqrt ε * T) fun ω => ?_
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 / Real.sqrt ε)
      fun v _ => ?_).trans (mul_le_mul_of_nonneg_left (hlen ω) (by positivity))
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.2 (se_pos hε v _))]
    exact hsi v _
  have hi2 : Integrable (fun ω => ∫ v in S..(S + θ ω), gen p (blk p 1 0 f) v (e ω)) P := by
    refine integrable_bd hm2 (B := B * T) fun ω => ?_
    rw [← Real.norm_eq_abs]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const
      fun v _ => (hb v (e ω)).2.1).trans (mul_le_mul_of_nonneg_left (hlen ω) hB)
  have hmY : Measurable fun z : ℝ × PlaneRay => blk p 1 0 f (Yv p z.1 z.2) :=
    measurable_uncurry_of_continuous_of_measurable (u := fun v e => blk p 1 0 f (Yv p v e))
      (fun e => hF.continuous.comp (continuous_Yv p e))
      fun v => hF.continuous.measurable.comp (measurable_Yv p v)
  have hiF1 : Integrable (fun ω => blk p 1 0 f (Yv p (S + θ ω) (e ω))) P :=
    integrable_bd (measurable_at h.meas hmY h.measurable_end) fun ω => (hb _ _).1
  have hiF0 : Integrable (fun ω => blk p 1 0 f (Yv p S (e ω))) P :=
    integrable_bd (measurable_at h.meas hmY measurable_const) fun ω => (hb _ _).1
  have h0 := h.ito_mean hF
  have hpt : ∀ ω, blk p 1 0 f (Yv p (S + θ ω) (e ω)) - blk p 1 0 f (Yv p S (e ω)) -
      (∫ v in S..(S + θ ω), gen p (blk p 1 0 f) v (e ω)) ≤
      2 - (dco p / cco p / 2 * (∫ v in S..(S + θ ω), 1 / se ε v (e ω)) - invC p / 2 * T) := by
    intro ω
    have hci : Continuous fun v => 1 / se ε v (e ω) :=
      continuous_const.div (continuous_se ε _) fun v => (se_pos hε v _).ne'
    have h1 : dco p / cco p / 2 * (∫ v in S..(S + θ ω), 1 / se ε v (e ω)) - invC p / 2 * θ ω ≤
        ∫ v in S..(S + θ ω), gen p (blk p 1 0 f) v (e ω) := by
      have e1 : dco p / cco p / 2 * (∫ v in S..(S + θ ω), 1 / se ε v (e ω)) -
          invC p / 2 * θ ω =
          ∫ v in S..(S + θ ω), (dco p / cco p / 2 * (1 / se ε v (e ω)) - invC p / 2) := by
        rw [intervalIntegral.integral_sub ((hci.const_mul _).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [e1]
      refine intervalIntegral.integral_mono_on (hST ω)
        (((hci.const_mul _).sub continuous_const).intervalIntegrable _ _)
        ((continuous_gen p hF _).intervalIntegrable _ _) fun v _ => ?_
      have := gen_rt_ge hp hk hε hf hfe v (e ω)
      have h2 : dco p / cco p / 2 * (1 / se ε v (e ω)) = dco p / cco p / (2 * se ε v (e ω)) := by
        rw [mul_one_div, div_div]
      rw [h2]; exact this
    have h2 := se_le_two hε1 (S + θ ω) (e ω)
    have h3 := se_pos hε S (e ω)
    have h4 : invC p / 2 * θ ω ≤ invC p / 2 * T :=
      mul_le_mul_of_nonneg_left (hθT ω) (by positivity)
    rw [hval, hval]
    linarith
  refine ⟨hm1, hi1, ?_⟩
  have h1 := integral_mono ((hiF1.sub hiF0).sub hi2)
    ((integrable_const (2 : ℝ)).sub ((hi1.const_mul (dco p / cco p / 2)).sub
      (integrable_const (invC p / 2 * (T : ℝ))))) hpt
  have e1 := integral_sub (μ := P) (integrable_const (2 : ℝ))
    ((hi1.const_mul (dco p / cco p / 2)).sub (integrable_const (invC p / 2 * (T : ℝ))))
  have e2 := integral_sub (μ := P) (hi1.const_mul (dco p / cco p / 2))
      (integrable_const (invC p / 2 * (T : ℝ)))
  simp only [Pi.sub_apply] at h1 e1
  rw [h0, e1, e2, integral_const_mul, integral_const,
    integral_const, probReal_univ, one_smul, one_smul] at h1
  set I := ∫ ω, (∫ v in S..(S + θ ω), 1 / se ε v (e ω)) ∂P
  have h2 : dco p / cco p / 2 * I ≤ 2 + invC p / 2 * T := by linarith
  have h3 : 2 * cco p / dco p * (dco p / cco p / 2 * I) = I := by field_simp
  rw [← h3]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **On almost every ray the inverse half-gap is integrable up to the stop.** -/
theorem ae_inv_hs : ∀ᵐ ω ∂P,
      (∀ᵐ v ∂(volume.restrict (Ioc S (S + θ ω))), 0 < hs v (e ω)) ∧
      IntegrableOn (fun v => (hs v (e ω))⁻¹) (Ioc S (S + θ ω)) := by
  have hε : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hε1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hST : ∀ ω, S ≤ S + θ ω := fun ω => le_add_of_nonneg_right (θ ω).2
  let I : ℕ → Ω → ℝ := fun n ω => ∫ v in S..(S + θ ω), 1 / se (1 / ((n : ℝ) + 1)) v (e ω)
  have hI := fun n : ℕ => h.inv_se_mean hp hk (hε n) (hε1 n)
  have hI0 : ∀ n ω, 0 ≤ I n ω := fun n ω =>
    intervalIntegral.integral_nonneg (hST ω) fun v _ => (one_div_pos.2 (se_pos (hε n) v _)).le
  -- the lower integrals of the regularised inverse gaps
  have hIl : ∀ (n : ℕ) ω, ∫⁻ v in Ioc S (S + θ ω),
      (ENNReal.ofReal (se (1 / ((n : ℝ) + 1)) v (e ω)))⁻¹ = ENNReal.ofReal (I n ω) := by
    intro n ω
    have hci : Continuous fun v => 1 / se (1 / ((n : ℝ) + 1)) v (e ω) :=
      continuous_const.div (continuous_se _ _) fun v => (se_pos (hε n) v _).ne'
    simp only [I]
    rw [intervalIntegral.integral_of_le (hST ω), ofReal_integral_eq_lintegral_ofReal
      ((hci.intervalIntegrable S (S + θ ω)).1)
      (Eventually.of_forall fun v => (one_div_pos.2 (se_pos (hε n) v _)).le)]
    refine lintegral_congr fun v => ?_
    rw [← ENNReal.ofReal_inv_of_pos (se_pos (hε n) _ _), one_div (se _ _ _)]
  have hfin : ∀ᵐ ω ∂P, liminf (fun n => ENNReal.ofReal (I n ω)) atTop < ⊤ := by
    refine ae_lt_top (Measurable.liminf fun n => (hI n).1.ennreal_ofReal) (ne_of_lt ?_)
    refine (lintegral_liminf_le fun n => (hI n).1.ennreal_ofReal).trans_lt
      (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := 2 * cco p / dco p * (2 + invC p / 2 * T))))
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hI n).2.1 (Eventually.of_forall (hI0 n))]
    exact ENNReal.ofReal_le_ofReal (hI n).2.2
  filter_upwards [hfin] with ω hω
  have hmx : Measurable fun v => hs v (e ω) := (continuous_hs (e ω)).measurable
  have hx : ∫⁻ v in Ioc S (S + θ ω), (ENNReal.ofReal (hs v (e ω)))⁻¹ < ⊤ := by
    have hlim : ∀ v, Tendsto (fun n : ℕ => (ENNReal.ofReal (se (1 / ((n : ℝ) + 1)) v (e ω)))⁻¹)
        atTop (𝓝 (ENNReal.ofReal (hs v (e ω)))⁻¹) := fun v =>
      (ENNReal.tendsto_ofReal (tendsto_se v (e ω))).inv
    rw [lintegral_congr fun v => (hlim v).liminf_eq.symm]
    refine (lintegral_liminf_le fun n => ?_).trans_lt ?_
    · exact ((continuous_se _ (e ω)).measurable.ennreal_ofReal).inv
    · simp only [hIl]; exact hω
  have h2 := ae_lt_top hmx.ennreal_ofReal.inv hx.ne
  have h3 : ∀ᵐ v ∂(volume.restrict (Ioc S (S + θ ω))), 0 < hs v (e ω) := by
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

end Stp

end IGBlueprint.Lib.N22_1Pas
