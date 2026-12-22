import IGBlueprint.Lib.N21_3FinLim

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

/-! # Node 21.3: the separator direction moves by its limiting generator near a collision -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.Semimart

/-- If the mean squares vanish in the limit, so does a pointwise limit. -/
theorem ae_zero_of_l2 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {D : ℕ → Ω → ℝ} {D0 : Ω → ℝ} (hm : ∀ n, Measurable (D n))
    (hi : ∀ n, Integrable (fun x => D n x ^ 2) P)
    (h : Tendsto (fun n => ∫ x, D n x ^ 2 ∂P) atTop (𝓝 0))
    (hl : ∀ᵐ x ∂P, Tendsto (fun n => D n x) atTop (𝓝 (D0 x))) : ∀ᵐ x ∂P, D0 x = 0 := by
  have h1 : ∫⁻ x, liminf (fun n => ENNReal.ofReal (D n x ^ 2)) atTop ∂P ≤ 0 := by
    refine (lintegral_liminf_le fun n => ((hm n).pow_const 2).ennreal_ofReal).trans ?_
    have h2 : ∀ n, ∫⁻ x, ENNReal.ofReal (D n x ^ 2) ∂P = ENNReal.ofReal (∫ x, D n x ^ 2 ∂P) :=
      fun n => (ofReal_integral_eq_lintegral_ofReal (hi n)
        (Eventually.of_forall fun x => sq_nonneg _)).symm
    simp only [h2]
    have h3 := (ENNReal.tendsto_ofReal h).liminf_eq
    rw [h3, ENNReal.ofReal_zero]
  have h4 := (lintegral_eq_zero_iff
    (Measurable.liminf fun n => ((hm n).pow_const 2).ennreal_ofReal)).1 (le_antisymm h1 zero_le)
  filter_upwards [h4, hl] with x hx hx'
  have h5 := (ENNReal.tendsto_ofReal (hx'.pow 2)).liminf_eq
  rw [h5] at hx
  have h6 : D0 x ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hx
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h6 (sq_nonneg _))

section Side

variable {p : Seed} (hp : p.good) (hk : kap p ≠ 0) {J : Measure (PlanePair p)}
  (hJ : PlanePrescription p J)
include hp hk hJ

/-- **The separator direction is absolutely continuous near a collision.** -/
theorem side_int {j0 jh : ℝ → ℝ} (c0 : ContDiff ℝ 3 j0) (ch : ContDiff ℝ 3 jh)
    (γ γ' : Fin 2 → ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hD : ∀ v e, gapS σ v e ≤ π / 2 → 0 < hs v e → Ds p j0 jh γ γ' (hs v e) v e = 0)
    (S : ℝ) (T : ℝ≥0) : ∀ᵐ x ∂J, (∀ v ∈ Icc S (S + T), gapS σ v x.1 < π / 2) →
      Wv p j0 jh γ γ' (hs (S + T) x.1) (S + T) x.1 - Wv p j0 jh γ γ' (hs S x.1) S x.1 =
        ∫ v in S..(S + T), Gs p j0 jh γ γ' (hs v x.1) v x.1 := by
  have : IsProbabilityMeasure J := hJ.1
  have hpi := Real.pi_pos
  -- the exit time
  let Y : ℝ≥0 → PlanePair p → ℝ := fun t x => gapS σ (S + t) x.1 / (π / 2)
  have hYc : ∀ x, Continuous fun t => Y t x := fun x =>
    ((continuous_gapS σ x.1).comp (continuous_const.add NNReal.continuous_coe)).div_const _
  have hY0 : ∀ t x, 0 ≤ Y t x := fun t x => by
    have hm := rX_mem (S + t) x.1
    refine div_nonneg ?_ (by positivity)
    unfold gapS
    rcases hσ with rfl | rfl <;> linarith [hm.1, hm.2]
  have hYm : ∀ t, Measurable[recFrom J p.ρ S t] (Y t) := fun t => by
    have h1 := measurable_read hJ (le_refl (S + (t : ℝ)))
    have h2 : Measurable[recFilt J p.ρ (S + t)] fun x : PlanePair p => rX (S + t) x.1 :=
      measurable_snd.comp h1
    exact (measurable_const.add (measurable_const.mul (h2.sub measurable_const))).div_const _
  let τ : PlanePair p → ℝ≥0 := hitTime Y T
  have hτ : IsStoppingTime (recFrom J p.ρ S) (fun x => ((τ x : ℝ≥0) : WithTop ℝ≥0)) :=
    isStoppingTime_hitTime hYm hYc T
  have hτT : ∀ x, τ x ≤ T := hitTime_le Y T
  have hτm : Measurable τ := measurable_of_Iic fun t => by
    have h := (recFrom J p.ρ S).le t _ (hτ.measurableSet_le t)
    refine (congrArg (fun A => MeasurableSet A) (Set.ext fun x => ?_)).mp h
    exact WithTop.coe_le_coe
  have hbefore : ∀ x v, v ∈ Ioo S (S + τ x) → gapS σ v x.1 ≤ π / 2 := fun x v hv => by
    have hv0 : 0 ≤ v - S := by linarith [hv.1]
    have h := abs_lt_of_lt_hitTime (Y := Y) hYc (T := T) (ω := x) (t := ⟨v - S, hv0⟩)
      (NNReal.coe_lt_coe.1 (by show v - S < τ x; linarith [hv.2]))
    have h' : gapS σ (S + (v - S)) x.1 / (π / 2) < 1 := (abs_lt.1 h).2
    rw [div_lt_one (by positivity), add_sub_cancel] at h'
    exact h'.le
  have hfull : ∀ x, (∀ v ∈ Icc S (S + T), gapS σ v x.1 < π / 2) → τ x = T := fun x hx => by
    refine le_antisymm (hτT x) (not_lt.1 fun hlt => ?_)
    have h1 := coe_hitTime Y T x
    have h2 : MathFin.exitTime Y 1 x ≤ (T : WithTop ℝ≥0) := by
      by_contra h3
      rw [min_eq_right (not_le.1 h3).le] at h1
      exact absurd (WithTop.coe_injective h1) hlt.ne
    obtain ⟨r, hr, hr1⟩ := (MathFin.exitTime_le_iff hYc 1 T x).1 h2
    have hr1' : (1 : ℝ) ≤ |Y r x| := by exact_mod_cast hr1
    rw [abs_of_nonneg (hY0 _ _)] at hr1'
    have h4 := hx (S + r) ⟨le_add_of_nonneg_right r.2,
      add_le_add_right (NNReal.coe_le_coe.2 hr.2) S⟩
    have h5 : Y r x < 1 := (div_lt_one (by positivity)).2 h4
    linarith
  -- the regularised functions
  have hε : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose f hf hfe using fun n : ℕ => exists_rt (hε n)
  let F : ℕ → (Fin 2 → ℝ) → ℝ := fun n => Fe p j0 jh γ γ' (f n)
  have hF : ∀ n, ContDiff ℝ 3 (F n) := fun n => contDiff_Fe γ γ' c0 ch (hf n)
  have hval : ∀ n v e, F n (Yv p v e) = Wv p j0 jh γ γ' (se (1 / ((n : ℝ) + 1)) v e) v e ∧
      gen p (F n) v e = Gs p j0 jh γ γ' (se (1 / ((n : ℝ) + 1)) v e) v e ∧
      dir p (F n) v e = Ds p j0 jh γ γ' (se (1 / ((n : ℝ) + 1)) v e) v e :=
    fun n v e => Fe_along hk c0 ch γ γ' (hf n) (hfe n) v e
  let D : ℕ → PlanePair p → ℝ := fun n x => F n (Yv p (S + τ x) x.1) - F n (Yv p S x.1) -
    ∫ v in S..(S + τ x), gen p (F n) v x.1
  let D0 : PlanePair p → ℝ := fun x => Wv p j0 jh γ γ' (hs (S + τ x) x.1) (S + τ x) x.1 -
    Wv p j0 jh γ γ' (hs S x.1) S x.1 - ∫ v in S..(S + τ x), Gs p j0 jh γ γ' (hs v x.1) v x.1
  have hYm2 : ∀ n, Measurable fun z : ℝ × PlaneRay => F n (Yv p z.1 z.2) := fun n =>
    measurable_uncurry_of_continuous_of_measurable (u := fun v e => F n (Yv p v e))
      (fun e => (hF n).continuous.comp (continuous_Yv p e))
      fun v => (hF n).continuous.measurable.comp (measurable_Yv p v)
  have hDm : ∀ n, Measurable (D n) := fun n =>
    ((measurable_at_time (hYm2 n) hτm).sub
      (((hF n).continuous.measurable.comp (measurable_Yv p S)).comp measurable_fst)).sub
      (measurable_timeIntegral (measurable_gen p (hF n)) hτm hτT)
  have hDb : ∀ n, Integrable (fun x => D n x ^ 2) J := fun n => by
    obtain ⟨B, hB, hb⟩ := exists_gen_bound p (hF n)
    refine integrable_bdd hJ ((hDm n).pow_const 2) (B := (B + B + B * T) ^ 2) fun x => ?_
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add (hb _ _).1 (hb _ _).1)) ?_)
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B)
      fun v _ => (hb v x.1).2.1).trans ?_
    rw [add_sub_cancel_left, abs_of_nonneg (τ x).coe_nonneg]
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (hτT x)) hB
  have hgood := ae_inv_hs hp hk hJ S T
  have hSτ : ∀ x, S ≤ S + τ x := fun x => le_add_of_nonneg_right (τ x).2
  have hτST : ∀ x, S + (τ x : ℝ) ≤ S + T := fun x =>
    add_le_add_right (NNReal.coe_le_coe.2 (hτT x)) S
  have hcG : ∀ (n : ℕ) (e : PlaneRay),
      Continuous fun v => Gs p j0 jh γ γ' (se (1 / ((n : ℝ) + 1)) v e) v e := fun n e => by
    have h := continuous_gen p (hF n) e
    have e' : (fun v => gen p (F n) v e) = _ := funext fun v => (hval n v e).2.1
    rwa [e'] at h
  have hcD : ∀ (n : ℕ) (e : PlaneRay),
      Continuous fun v => Ds p j0 jh γ γ' (se (1 / ((n : ℝ) + 1)) v e) v e := fun n e => by
    have h := continuous_dir p (hF n) e
    have e' : (fun v => dir p (F n) v e) = _ := funext fun v => (hval n v e).2.2
    rwa [e'] at h
  -- the mean squares vanish
  have hL2 : Tendsto (fun n => ∫ x, D n x ^ 2 ∂J) atTop (𝓝 0) := by
    have h1 : ∀ n, ∫ x, D n x ^ 2 ∂J =
        ∫ x : PlanePair p, (∫ v in S..(S + τ x), dir p (F n) v x.1 ^ 2) ∂J := fun n =>
      ito_l2 hJ (hF n) S T hτ hτT
    simp only [h1]
    obtain ⟨C, hC, hb⟩ := exists_Gs_bound hp c0 ch γ γ'
    have key := tendsto_integral_of_dominated_convergence (μ := J)
      (F := fun (n : ℕ) (x : PlanePair p) => ∫ v in S..(S + τ x), dir p (F n) v x.1 ^ 2)
      (f := fun _ => (0 : ℝ)) (fun _ => C ^ 2 * T)
      (fun n => (measurable_timeIntegral ((measurable_dir p (hF n)).pow_const 2) hτm
        hτT).aestronglyMeasurable) (integrable_const _) (fun n => ?_) ?_
    · simpa using key
    · refine Eventually.of_forall fun x => ?_
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C ^ 2)
        fun v _ => ?_).trans ?_
      · have hε1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        rw [Real.norm_eq_abs, abs_pow, (hval n v x.1).2.2]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb _ v x.1 (hs_le_se (hε n).le v x.1)
          (se_pos (hε n) v x.1) (se_le_two hε1 v x.1)).2 2
      · rw [add_sub_cancel_left, abs_of_nonneg (τ x).coe_nonneg]
        exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (hτT x)) (sq_nonneg _)
    · filter_upwards [hgood] with x hx
      have h2 := tendsto_int_Ds hp c0 ch γ γ' (hSτ x) (hτST x) hx.1
        (fun v hv h0 => hD v x.1 (hbefore x v hv) h0) (fun n => hcD n x.1)
      refine h2.congr fun n => ?_
      exact intervalIntegral.integral_congr fun v _ =>
        (congrArg (fun r : ℝ => r ^ 2) (hval n v x.1).2.2).symm
  -- the pathwise limit
  have hlim : ∀ᵐ x ∂J, Tendsto (fun n => D n x) atTop (𝓝 (D0 x)) := by
    filter_upwards [hgood] with x hx
    have h1 := tendsto_Wv (p := p) (j0 := j0) (jh := jh) γ γ' (S + τ x) x.1
    have h2 := tendsto_Wv (p := p) (j0 := j0) (jh := jh) γ γ' S x.1
    have h3 := tendsto_int_Gs hp c0 ch γ γ' (hSτ x) (hτST x) hx.1 hx.2 (fun n => hcG n x.1)
    refine ((h1.sub h2).sub h3).congr fun n => ?_
    show _ = F n (Yv p (S + τ x) x.1) - F n (Yv p S x.1) - ∫ v in S..(S + τ x), gen p (F n) v x.1
    rw [(hval n (S + τ x) x.1).1, (hval n S x.1).1]
    congr 1
    exact intervalIntegral.integral_congr fun v _ => ((hval n v x.1).2.1).symm
  filter_upwards [ae_zero_of_l2 hDm hDb hL2 hlim] with x hx hside
  have h := hx
  simp only [D0, hfull x hside] at h
  linarith

end Side

end IGBlueprint.Lib.N21_3Fin
