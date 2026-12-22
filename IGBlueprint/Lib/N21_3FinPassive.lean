import IGBlueprint.Lib.N21_3FinLift

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

/-! # Node 21.3: for a charged seed the separator is passive under every prescription -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.Semimart

/-- The gap on the side of a collision is small near the collision. -/
theorem exists_side {e : PlaneRay} {τ : ℝ} (h : rX τ e ∉ Ioo 0 (2 * π)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ δ > 0, ∀ v ∈ Ioo (τ - δ) (τ + δ), gapS σ v e < π / 2 := by
  have hpi := Real.pi_pos
  have key : ∀ σ : ℝ, gapS σ τ e = 0 →
      ∃ δ > 0, ∀ v ∈ Ioo (τ - δ) (τ + δ), gapS σ v e < π / 2 := fun σ h0 => by
    have h1 : ∀ᶠ v in 𝓝 τ, gapS σ v e < π / 2 :=
      (isOpen_lt (continuous_gapS σ e) continuous_const).mem_nhds
        (by show gapS σ τ e < π / 2; rw [h0]; positivity)
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    exact ⟨δ, hδ, fun v hv => h2 v (by rwa [Real.ball_eq_Ioo])⟩
  have hm := rX_mem τ e
  rcases hm.1.eq_or_lt with h1 | h1
  · exact ⟨1, Or.inl rfl, key 1 (by unfold gapS; rw [← h1]; ring)⟩
  · rcases hm.2.eq_or_lt with h2 | h2
    · exact ⟨-1, Or.inr rfl, key (-1) (by unfold gapS; rw [h2]; ring)⟩
    · exact absurd ⟨h1, h2⟩ h

/-- A primitive relation on rational times extends to all times. -/
theorem ext_rational {F ℓ : ℝ → ℝ} (hF : Continuous F) (hℓ : ∀ a b, IntervalIntegrable ℓ volume a b)
    {S S' : ℝ} (h : ∀ q : ℚ, (q : ℝ) ∈ Ioo S S' → F q - F S = ∫ v in S..(q : ℝ), ℓ v) :
    ∀ t ∈ Ioo S S', F t - F S = ∫ v in S..t, ℓ v := by
  have hcl : IsClosed {t : ℝ | F t - F S = ∫ v in S..t, ℓ v} :=
    isClosed_eq (hF.sub continuous_const) (intervalIntegral.continuous_primitive hℓ S)
  intro t ht
  have h1 := Rat.isDenseEmbedding_coe_real.dense.open_subset_closure_inter
    (isOpen_Ioo (a := S) (b := S')) ht
  refine (hcl.closure_subset_iff.2 ?_) h1
  rintro _ ⟨hx, q, rfl⟩
  exact h q hx

/-- The limiting generators are locally integrable. -/
theorem integrable_Gs {p : Seed} (hp : p.good) {j0 jh : ℝ → ℝ} (c0 : ContDiff ℝ 3 j0)
    (ch : ContDiff ℝ 3 jh) (γ γ' : Fin 2 → ℝ) {e : PlaneRay} (h0 : ∀ᵐ v, 0 < hs v e)
    (hi : ∀ a b, IntervalIntegrable (fun v => (hs v e)⁻¹) volume a b)
    (hm : AEStronglyMeasurable (fun v => Gs p j0 jh γ γ' (hs v e) v e)) (a b : ℝ) :
    IntervalIntegrable (fun v => Gs p j0 jh γ γ' (hs v e) v e) volume a b := by
  obtain ⟨C, hC, hb⟩ := exists_Gs_bound hp c0 ch γ γ'
  refine ((hi a b).const_mul C).mono_fun hm.restrict (ae_restrict_of_ae ?_)
  filter_upwards [h0] with v hv
  have h1 := (hb _ v e le_rfl hv ((hs_le_one v e).trans one_le_two)).1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC (inv_nonneg.2 hv.le))]
  rwa [div_eq_mul_inv] at h1

/-- The limiting generator is measurable in time. -/
theorem measurable_Gs_time (p : Seed) {j0 jh : ℝ → ℝ} (c0 : ContDiff ℝ 3 j0)
    (ch : ContDiff ℝ 3 jh) (γ γ' : Fin 2 → ℝ) (e : PlaneRay) :
    Measurable fun v => Gs p j0 jh γ γ' (hs v e) v e := by
  obtain ⟨-, -, d01, d02⟩ := deriv_props c0
  obtain ⟨-, -, dh1, dh2⟩ := deriv_props ch
  have hh := (continuous_hs e).measurable
  have hh2 : Measurable fun v => hs v e ^ 2 := hh.pow_const 2
  have a0 := c0.continuous.measurable.comp hh2
  have a1 := d01.measurable.comp hh2
  have a2 := d02.measurable.comp hh2
  have b0 := ch.continuous.measurable.comp hh2
  have b1 := dh1.measurable.comp hh2
  have b2 := dh2.measurable.comp hh2
  have hX := (continuous_rX e).measurable
  have hY0 := ((continuous_apply (0 : Fin 2)).comp (continuous_Yv p e)).measurable
  have hY1 := ((continuous_apply (1 : Fin 2)).comp (continuous_Yv p e)).measurable
  have hd0 := ((continuous_apply (0 : Fin 2)).comp (continuous_dY p e)).measurable
  have hd1 := ((continuous_apply (1 : Fin 2)).comp (continuous_dY p e)).measurable
  have hu0 := ((continuous_apply (0 : Fin 2)).comp (continuous_uY e)).measurable
  have hu1 := ((continuous_apply (1 : Fin 2)).comp (continuous_uY e)).measurable
  have hY : ∀ δ : Fin 2 → ℝ, Measurable fun v => aff 0 δ (Yv p v e) := fun δ =>
    measurable_const.add ((measurable_const.mul hY0).add (measurable_const.mul hY1))
  have hd : ∀ δ : Fin 2 → ℝ, Measurable fun v => dt2 δ (dY p v e) := fun δ =>
    (measurable_const.mul hd0).add (measurable_const.mul hd1)
  have hu : ∀ δ : Fin 2 → ℝ, Measurable fun v => dt2 δ (uY v e) := fun δ =>
    (measurable_const.mul hu0).add (measurable_const.mul hu1)
  have hb : Measurable fun v => bet p v e :=
    ((measurable_const.mul ((hY0.mul hd0).add (hY1.mul hd1))).sub_const 1).div_const _
  have hsn : Measurable fun v => Real.sin (rX v e) / (2 * cco p) :=
    (Real.measurable_sin.comp hX).div_const _
  have hg : ∀ (δ : Fin 2 → ℝ) (f0 f1 f2 : ℝ → ℝ), Measurable f0 → Measurable f1 → Measurable f2 →
      Measurable fun v => gb p 0 δ (f0 v) (f1 v) (f2 v) v e := fun δ f0 f1 f2 h0 h1 h2 =>
    (((hd δ).mul h0).add ((hY δ).mul ((h1.mul hb).add
      ((measurable_const.mul h2).mul (hsn.pow_const 2))))).sub (((hu δ).mul h1).mul hsn)
  have h2s : Measurable fun v => 1 / (2 * hs v e) := measurable_const.div (measurable_const.mul hh)
  have h4s : Measurable fun v => -1 / (4 * hs v e ^ 3) :=
    measurable_const.div (measurable_const.mul (hh.pow_const 3))
  exact (hg γ _ _ _ a0 a1 a2).add (hg γ' _ _ _ (b0.mul hh) ((b1.mul hh).add (b0.mul h2s))
    (((b2.mul hh).add (measurable_const.mul (b1.mul h2s))).add (b0.mul h4s)))

section Main

variable {p : Seed} (hp : p.good) (hk : kap p ≠ 0) {J : Measure (PlanePair p)}
  (hJ : PlanePrescription p J)
include hp hk hJ

/-- Off collisions, at almost every time, with locally integrable inverse gap. -/
theorem ae_hs_all : ∀ᵐ x ∂J, (∀ᵐ v, 0 < hs v x.1) ∧
    ∀ a b, IntervalIntegrable (fun v => (hs v x.1)⁻¹) volume a b := by
  have h : ∀ᵐ x ∂J, ∀ n : ℕ,
      (∀ᵐ v ∂(volume.restrict (Ioc (-(n : ℝ)) (-(n : ℝ) + ((2 * n : ℕ) : ℝ≥0)))), 0 < hs v x.1) ∧
      IntegrableOn (fun v => (hs v x.1)⁻¹) (Ioc (-(n : ℝ)) (-(n : ℝ) + ((2 * n : ℕ) : ℝ≥0))) :=
    ae_all_iff.2 fun n => ae_inv_hs hp hk hJ _ _
  filter_upwards [h] with x hx
  have e : ∀ n : ℕ, -(n : ℝ) + (((2 * n : ℕ) : ℝ≥0) : ℝ) = n := fun n => by push_cast; ring
  simp only [e] at hx
  constructor
  · have h1 := ae_all_iff.2 fun n => (ae_restrict_iff' measurableSet_Ioc).1 (hx n).1
    filter_upwards [h1] with v hv
    obtain ⟨n, hn⟩ := exists_nat_gt |v|
    have := abs_lt.1 hn
    exact hv n ⟨this.1, this.2.le⟩
  · intro a b
    obtain ⟨n, hn⟩ := exists_nat_gt (max |a| |b|)
    have h1 := abs_lt.1 ((le_max_left _ _).trans_lt hn)
    have h2 := abs_lt.1 ((le_max_right _ _).trans_lt hn)
    rw [intervalIntegrable_iff]
    refine (hx n).2.mono_set fun v hv => ?_
    rcases le_total a b with hab | hab
    · rw [uIoc_of_le hab] at hv; exact ⟨h1.1.trans hv.1, hv.2.trans h2.2.le⟩
    · rw [uIoc_of_ge hab] at hv; exact ⟨h2.1.trans hv.1, hv.2.trans h1.2.le⟩

/-- **The separator is passive from every cut, under every prescription of a charged seed.** -/
theorem ae_passive_charged : ∀ᵐ x ∂J, ∀ c, PassiveFrom x.1.U x.1.X c := by
  obtain ⟨j0, jh, c0, ch, hj⟩ := exists_j hp hk
  have hc := cco_pos hp
  have side : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ᵐ x ∂J, ∀ (S : ℚ) (T : ℚ≥0),
      (∀ v ∈ Icc (S : ℝ) (S + ((T : ℝ≥0) : ℝ)), gapS σ v x.1 < π / 2) →
      (Wv p j0 jh γr (γr' σ) (hs (S + ((T : ℝ≥0) : ℝ)) x.1) (S + ((T : ℝ≥0) : ℝ)) x.1 -
          Wv p j0 jh γr (γr' σ) (hs S x.1) S x.1 =
        ∫ v in (S : ℝ)..(S + ((T : ℝ≥0) : ℝ)), Gs p j0 jh γr (γr' σ) (hs v x.1) v x.1) ∧
      (Wv p j0 jh γi (γi' σ) (hs (S + ((T : ℝ≥0) : ℝ)) x.1) (S + ((T : ℝ≥0) : ℝ)) x.1 -
          Wv p j0 jh γi (γi' σ) (hs S x.1) S x.1 =
        ∫ v in (S : ℝ)..(S + ((T : ℝ≥0) : ℝ)), Gs p j0 jh γi (γi' σ) (hs v x.1) v x.1) := by
    intro σ hσ
    refine ae_all_iff.2 fun S => ae_all_iff.2 fun T => ?_
    filter_upwards [side_int hp hk hJ c0 ch γr (γr' σ) hσ
        (fun v e h1 h2 => (Ds_zero hj hσ h1 hc.ne' c0 ch h2).1) S T,
      side_int hp hk hJ c0 ch γi (γi' σ) hσ
        (fun v e h1 h2 => (Ds_zero hj hσ h1 hc.ne' c0 ch h2).2) S T] with x h1 h2 h
    exact ⟨h1 h, h2 h⟩
  filter_upwards [side 1 (Or.inl rfl), side (-1) (Or.inr rfl), ae_hs_all hp hk hJ, hJ.2.2.1]
    with x s1 s2 hh hadm
  obtain ⟨h0, hi⟩ := hh
  have hg := goodRay_of_admissible hadm
  obtain ⟨⟨hUc, -⟩, hXc⟩ := N21_3Fin.admissible_cont hadm
  have eX : ∀ t, rX t x.1 = x.1.X t := rX_eq hg
  have eU : ∀ t, rU t x.1 = x.1.U t := rU_eq hg
  have hXm : ∀ t, x.1.X t ∈ Icc 0 (2 * π) := fun t => by rw [← eX]; exact rX_mem t x.1
  have hhs : ∀ v, hs v x.1 = Real.sin (x.1.X v / 2) := fun v => by unfold hs; rw [eX]
  have h0' : ∀ᵐ v, 0 < Real.sin (x.1.X v / 2) := by simpa only [hhs] using h0
  have hi' : ∀ a b, IntervalIntegrable (fun v => (Real.sin (x.1.X v / 2))⁻¹) volume a b := by
    simpa only [hhs] using hi
  have hcot := intervalIntegrable_cot_half hXc h0' hi'
  have hoff : ∀ a b, a ≤ b → (∀ t ∈ Icc a b, x.1.X t ∈ Ioo 0 (2 * π)) →
      (x.1.U b + x.1.X b) - (x.1.U a + x.1.X a) = ∫ v in a..b, Real.cot (x.1.X v / 2) :=
    fun a b hab hin => by
      have h := passive_off hUc (fun t => X_mem hadm t) (fun T => (hadm.2 T).2) hab hin
      linarith
  have hS : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ (S : ℚ) (T : ℚ≥0),
      (∀ v ∈ Icc (S : ℝ) (S + ((T : ℝ≥0) : ℝ)), gapS σ v x.1 < π / 2) →
      (Real.cos (x.1.U (S + ((T : ℝ≥0) : ℝ)) + x.1.X (S + ((T : ℝ≥0) : ℝ))) -
          Real.cos (x.1.U S + x.1.X S) =
        ∫ v in (S : ℝ)..(S + ((T : ℝ≥0) : ℝ)), Gs p j0 jh γr (γr' σ) (hs v x.1) v x.1) ∧
      (Real.sin (x.1.U (S + ((T : ℝ≥0) : ℝ)) + x.1.X (S + ((T : ℝ≥0) : ℝ))) -
          Real.sin (x.1.U S + x.1.X S) =
        ∫ v in (S : ℝ)..(S + ((T : ℝ≥0) : ℝ)), Gs p j0 jh γi (γi' σ) (hs v x.1) v x.1) := by
    intro σ hσ S T h
    have hle : (S : ℝ) ≤ S + ((T : ℝ≥0) : ℝ) := le_add_of_nonneg_right (T : ℝ≥0).2
    have w1 := Wv_eq (p := p) hj hσ (h _ ⟨hle, le_rfl⟩).le
    have w2 := Wv_eq (p := p) hj hσ (h _ ⟨le_rfl, hle⟩).le
    rcases hσ with rfl | rfl
    · have h1 := s1 S T h
      rw [w1.1, w1.2, w2.1, w2.2] at h1
      simpa only [eU, eX] using h1
    · have h1 := s2 S T h
      rw [w1.1, w1.2, w2.1, w2.2] at h1
      simpa only [eU, eX] using h1
  refine passiveFrom_of_local hXc hXm h0' hi' fun τ => ?_
  by_cases hτ : x.1.X τ ∈ Ioo 0 (2 * π)
  · obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1
      ((isOpen_Ioo.preimage hXc).mem_nhds hτ)
    refine ⟨δ, hδ, fun a b hab ha hb => hoff a b hab fun t ht => h t ?_⟩
    rw [Real.ball_eq_Ioo]
    exact ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
  · obtain ⟨σ, hσ, δ, hδ, h⟩ := exists_side (e := x.1) (τ := τ) (by rwa [eX])
    refine ⟨δ, hδ, fun a b hab ha hb => ?_⟩
    obtain ⟨S, hS1, hS2⟩ := exists_rat_btwn ha.1
    have ext : ∀ (F ℓ : ℝ → ℝ), Continuous F → (∀ a b, IntervalIntegrable ℓ volume a b) →
        (∀ T : ℚ≥0, (∀ v ∈ Icc (S : ℝ) (S + ((T : ℝ≥0) : ℝ)), gapS σ v x.1 < π / 2) →
          F (S + ((T : ℝ≥0) : ℝ)) - F S = ∫ v in (S : ℝ)..(S + ((T : ℝ≥0) : ℝ)), ℓ v) →
        AbsolutelyContinuousOnInterval F a b := fun F ℓ hF hℓ hT => by
      have h1 := ext_rational hF hℓ (S := S) (S' := τ + δ) fun q hq => by
        have hq0 : 0 ≤ q - S := by
          have : (S : ℝ) ≤ q := hq.1.le
          have : S ≤ q := by exact_mod_cast this
          linarith
        obtain ⟨T0, hT0⟩ : ∃ T0 : ℚ≥0, (T0 : ℚ) = q - S := ⟨⟨q - S, hq0⟩, rfl⟩
        have e1 : (S : ℝ) + ((T0 : ℝ≥0) : ℝ) = q := by
          have h3 : ((T0 : ℝ≥0) : ℝ) = ((T0 : ℚ) : ℝ) := by norm_cast
          rw [h3, hT0]; push_cast; ring
        have h2 := hT T0
        rw [e1] at h2
        exact h2 fun v hv => h v ⟨hS1.trans_le hv.1, hv.2.trans_lt hq.2⟩
      have h3 : AbsolutelyContinuousOnInterval (fun t => F S + ∫ v in (S : ℝ)..t, ℓ v) a b := by
        have h4 := (hℓ S b).absolutelyContinuousOnInterval_intervalIntegral (c := S) (by simp)
        have h5 : AbsolutelyContinuousOnInterval (fun _ : ℝ => F S) a b :=
          (LipschitzWith.const (F S)).lipschitzOnWith.absolutelyContinuousOnInterval (K := 0)
        refine h5.fun_add (h4.mono ?_)
        rw [uIcc_of_le hab, uIcc_of_le (hS2.le.trans hab)]
        exact Icc_subset_Icc_left hS2.le
      refine h3.congr fun t ht => ?_
      rw [uIcc_of_le hab] at ht
      have h6 := h1 t ⟨hS2.trans_le ht.1, ht.2.trans_lt hb.2⟩
      show F S + _ = F t
      linarith
    have hVc : Continuous fun v => x.1.U v + x.1.X v := hUc.add hXc
    refine lift_of_ac (V := fun v => x.1.U v + x.1.X v) hab hVc.continuousOn
      (ext _ _ (Real.continuous_cos.comp hVc)
        (integrable_Gs hp c0 ch γr (γr' σ) h0 hi
          (measurable_Gs_time p c0 ch γr (γr' σ) x.1).aestronglyMeasurable)
        fun T hT => (hS σ hσ S T hT).1)
      (ext _ _ (Real.continuous_sin.comp hVc)
        (integrable_Gs hp c0 ch γi (γi' σ) h0 hi
          (measurable_Gs_time p c0 ch γi (γi' σ) x.1).aestronglyMeasurable)
        fun T hT => (hS σ hσ S T hT).2) (hcot a b) ?_
    filter_upwards [h0'] with v hv _
    have hvm := mem_Ioo_of_sin_pos hXm hv
    obtain ⟨ε, hε, hb2⟩ := Metric.eventually_nhds_iff_ball.1
      ((isOpen_Ioo.preimage hXc).mem_nhds hvm)
    have hcc : ContinuousAt (fun v => Real.cot (x.1.X v / 2)) v := by
      simp only [Real.cot_eq_cos_div_sin]
      exact ((Real.continuous_cos.comp (hXc.div_const 2)).continuousAt).div
        ((Real.continuous_sin.comp (hXc.div_const 2)).continuousAt) hv.ne'
    have hsm : StronglyMeasurableAtFilter (fun v => Real.cot (x.1.X v / 2)) (𝓝 v) :=
      (GapContraction.measurable_cot'.comp
        (hXc.measurable.div_const 2)).stronglyMeasurable.stronglyMeasurableAtFilter
    have hd := (intervalIntegral.integral_hasDerivAt_right (hcot v v) hsm hcc).const_add
      (x.1.U v + x.1.X v)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds v hε] with t ht
    rw [Real.ball_eq_Ioo] at ht
    have hball : ∀ u ∈ Ioo (v - ε) (v + ε), x.1.X u ∈ Ioo 0 (2 * π) := fun u hu =>
      hb2 u (by rwa [Real.ball_eq_Ioo])
    rcases le_total v t with h1 | h1
    · have h2 := hoff v t h1 fun u hu => hball u ⟨by linarith [hu.1], hu.2.trans_lt ht.2⟩
      linarith
    · have h2 := hoff t v h1 fun u hu => hball u ⟨ht.1.trans_le hu.1, by linarith [hu.2]⟩
      rw [intervalIntegral.integral_symm] at h2
      linarith

end Main

end IGBlueprint.Lib.N21_3Fin
