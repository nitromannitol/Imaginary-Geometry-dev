import IGBlueprint.Lib.N22_1FinCG

/-!
# Node 22.1: one step of a conditionally Gaussian comparison

`CG.step`: if `Y₁` given `G₁` and `Y₂` given `G₂ ⊇ G₁` are centred Gaussian with variances
`v₁ = v₂ + D`, where `D` is read from `G₁`, and `Y₁ - Y₂` is read from `G₂`, then `Y₁ - Y₂` given
`G₁` is centred Gaussian with variance `D`. `CG.fourth` bounds the fourth moment.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint

variable {Ω : Type} {G G₁ G₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {Y v : Ω → ℝ}

theorem int_comb {a b : Ω → ℝ} (ha : Integrable a P) (hb : Integrable b P) :
    ∫ ω, (3 - 4 * a ω + b ω) ∂P = 3 - 4 * ∫ ω, a ω ∂P + ∫ ω, b ω ∂P := by
  have h1 : Integrable (fun ω => 3 - 4 * a ω) P := (integrable_const _).sub (ha.const_mul 4)
  rw [integral_add h1 hb, integral_sub (integrable_const _) (ha.const_mul 4), integral_const_mul]
  simp

theorem CG.integrable (h : CG P G Y v) (s : ℝ) : Integrable (fun ω => cis (s * Y ω)) P :=
  Integrable.of_bound ((continuous_cis'.measurable.comp_aemeasurable
    (h.meas.const_mul s)).aestronglyMeasurable) 1 (Eventually.of_forall fun ω => (norm_cis1 _).le)

theorem CG.condExp (hG : G ≤ mΩ) (h : CG P G Y v) (s : ℝ) :
    P[fun ω => cis (s * Y ω) | G] =ᵐ[P] fun ω => ((Real.exp (-(s ^ 2 * v ω / 2)) : ℝ) : ℂ) := by
  have hc : Continuous fun x : ℝ => ((Real.exp (-(s ^ 2 * x / 2)) : ℝ) : ℂ) := by fun_prop
  have hm : AEStronglyMeasurable[G] (fun ω => ((Real.exp (-(s ^ 2 * v ω / 2)) : ℝ) : ℂ)) P :=
    hc.comp_aestronglyMeasurable h.vm
  have hi : Integrable (fun ω => ((Real.exp (-(s ^ 2 * v ω / 2)) : ℝ) : ℂ)) P := by
    refine Integrable.of_bound (hm.mono hG) 1 ?_
    filter_upwards [h.nn] with ω hω
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by have := mul_nonneg (sq_nonneg s) hω; linarith)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hG (h.integrable s)
    (fun _ _ _ => hi.integrableOn) (fun S hS _ => (h.char s S hS).symm) hm).symm

/-- Integration against a bounded function of the past. -/
theorem CG.weight (hG : G ≤ mΩ) (h : CG P G Y v) (s : ℝ) {u : Ω → ℂ}
    (hu : AEStronglyMeasurable[G] u P) {C : ℝ} (hb : ∀ᵐ ω ∂P, ‖u ω‖ ≤ C) :
    ∫ ω, u ω * cis (s * Y ω) ∂P = ∫ ω, u ω * ((Real.exp (-(s ^ 2 * v ω / 2)) : ℝ) : ℂ) ∂P := by
  have hprod : Integrable (fun ω => ContinuousLinearMap.mul ℝ ℂ (u ω) (cis (s * Y ω))) P := by
    refine Integrable.of_bound ((hu.mono hG).mul (h.integrable s).1) C ?_
    filter_upwards [hb] with ω hω
    show ‖u ω * cis (s * Y ω)‖ ≤ C
    rw [norm_mul, norm_cis1, mul_one]; exact hω
  have h1 := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hu hprod
    (h.integrable s)
  calc ∫ ω, u ω * cis (s * Y ω) ∂P
      = ∫ ω, (P[fun ω => ContinuousLinearMap.mul ℝ ℂ (u ω) (cis (s * Y ω)) | G]) ω ∂P :=
        (integral_condExp hG).symm
    _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [h1, h.condExp hG s] with ω h2 h3
        rw [h2, h3]; rfl

theorem CG.step (h12 : G₁ ≤ G₂) (h2 : G₂ ≤ mΩ) {Y₁ Y₂ v₁ v₂ D : Ω → ℝ}
    (c1 : CG P G₁ Y₁ v₁) (c2 : CG P G₂ Y₂ v₂)
    (hW : AEStronglyMeasurable[G₂] (fun ω => Y₁ ω - Y₂ ω) P)
    (hD : AEStronglyMeasurable[G₁] D P) (hD0 : ∀ᵐ ω ∂P, 0 ≤ D ω)
    (hv : ∀ᵐ ω ∂P, v₁ ω = v₂ ω + D ω) : CG P G₁ (fun ω => Y₁ ω - Y₂ ω) D := by
  have h1 : G₁ ≤ mΩ := h12.trans h2
  refine ⟨c1.meas.sub c2.meas, hD, hD0, fun s S hS => ?_⟩
  obtain ⟨w, hw, hvw⟩ : ∃ w : Ω → ℝ, Measurable[G₁] w ∧ v₁ =ᵐ[P] w :=
    ⟨c1.vm.mk _, c1.vm.stronglyMeasurable_mk.measurable, c1.vm.ae_eq_mk⟩
  let T : ℕ → Set Ω := fun m => S ∩ {ω | w ω ≤ m}
  have hT : ∀ m, MeasurableSet[G₁] (T m) := fun m =>
    MeasurableSet.inter hS (hw measurableSet_Iic)
  have hv2 : AEStronglyMeasurable[G₁] v₂ P := by
    refine (c1.vm.sub hD).congr ?_
    filter_upwards [hv] with ω hω
    show v₁ ω - D ω = _
    rw [hω]; ring
  -- the truncated identity
  have key : ∀ m : ℕ, ∫ ω in T m, cis (s * (Y₁ ω - Y₂ ω)) ∂P =
      ∫ ω in T m, ((Real.exp (-(s ^ 2 * D ω / 2)) : ℝ) : ℂ) ∂P := by
    intro m
    let u : Ω → ℂ := (T m).indicator fun ω => ((Real.exp (s ^ 2 * v₂ ω / 2) : ℝ) : ℂ)
    have hc : Continuous fun x : ℝ => ((Real.exp (s ^ 2 * x / 2) : ℝ) : ℂ) := by fun_prop
    have hu : AEStronglyMeasurable[G₁] u P := by
      have h3 := hc.comp_aestronglyMeasurable hv2
      refine ⟨(T m).indicator (h3.mk _), h3.stronglyMeasurable_mk.indicator (hT m), ?_⟩
      filter_upwards [h3.ae_eq_mk] with ω hω
      simp only [u, indicator]
      split_ifs
      · exact hω
      · rfl
    have hub : ∀ᵐ ω ∂P, ‖u ω‖ ≤ Real.exp (s ^ 2 * m / 2) := by
      filter_upwards [hv, hvw, hD0] with ω h3 h4 h5
      by_cases hω : ω ∈ T m
      · simp only [u, indicator_of_mem hω]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have h6 : v₂ ω ≤ m := by
          have : w ω ≤ m := hω.2
          linarith
        have := mul_le_mul_of_nonneg_left h6 (sq_nonneg s)
        exact Real.exp_le_exp.2 (by linarith)
      · simp only [u, indicator_of_notMem hω, norm_zero]; positivity
    have e1 := c1.weight h1 s hu hub
    let u' : Ω → ℂ := fun ω => u ω * cis (s * (Y₁ ω - Y₂ ω))
    have hcs : Continuous fun x : ℝ => cis (s * x) := continuous_cis'.comp (continuous_const.mul continuous_id)
    have hu' : AEStronglyMeasurable[G₂] u' P :=
      (hu.mono h12).mul (hcs.comp_aestronglyMeasurable hW)
    have hub' : ∀ᵐ ω ∂P, ‖u' ω‖ ≤ Real.exp (s ^ 2 * m / 2) := by
      filter_upwards [hub] with ω hω
      simp only [u', norm_mul, norm_cis1, mul_one]; exact hω
    have e2 := c2.weight h2 s hu' hub'
    have e3 : ∀ ω, u' ω * cis (s * Y₂ ω) = u ω * cis (s * Y₁ ω) := fun ω => by
      simp only [u', mul_assoc]
      congr 1
      unfold cis
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    simp only [e3] at e2
    rw [e1] at e2
    have hTm := h1 _ (hT m)
    rw [← integral_indicator hTm, ← integral_indicator hTm]
    refine Eq.trans ?_ (e2.symm.trans ?_)
    · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      by_cases hω : ω ∈ T m
      · simp only [u', u, indicator_of_mem hω]
        rw [mul_right_comm, ← Complex.ofReal_mul, ← Real.exp_add]
        simp
      · simp only [u', u, indicator_of_notMem hω, zero_mul]
    · refine integral_congr_ae ?_
      filter_upwards [hv] with ω h3
      by_cases hω : ω ∈ T m
      · simp only [u, indicator_of_mem hω]
        rw [← Complex.ofReal_mul, ← Real.exp_add, h3]
        congr 2; ring
      · simp only [u, indicator_of_notMem hω, zero_mul]
  -- the limit
  have hlim : ∀ {f : Ω → ℂ}, AEStronglyMeasurable f P → (∀ᵐ ω ∂P, ‖f ω‖ ≤ 1) →
      Tendsto (fun m : ℕ => ∫ ω in T m, f ω ∂P) atTop (𝓝 (∫ ω in S, f ω ∂P)) := by
    intro f hf hfb
    have hU : ⋃ m, T m = S := by
      ext ω
      simp only [mem_iUnion, T, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun ⟨m, h⟩ => h.1, fun h => by
        obtain ⟨m, hm⟩ := exists_nat_ge (w ω); exact ⟨m, h, hm⟩⟩
    have hmono : Monotone T := fun a b hab => inter_subset_inter_right _ fun ω (hω : w ω ≤ a) =>
      hω.trans (by exact_mod_cast hab)
    have := tendsto_setIntegral_of_monotone (μ := P) (f := f) (fun m => h1 _ (hT m)) hmono
      (Integrable.of_bound hf 1 hfb).integrableOn
    rwa [hU] at this
  have hm1 : AEStronglyMeasurable (fun ω => cis (s * (Y₁ ω - Y₂ ω))) P :=
    (continuous_cis'.measurable.comp_aemeasurable
      ((c1.meas.sub c2.meas).const_mul s)).aestronglyMeasurable
  have hc2 : Continuous fun x : ℝ => ((Real.exp (-(s ^ 2 * x / 2)) : ℝ) : ℂ) := by fun_prop
  have hm2 := hc2.comp_aestronglyMeasurable (hD.mono h1)
  refine tendsto_nhds_unique (hlim hm1 (Eventually.of_forall fun ω => (norm_cis1 _).le))
    ((hlim hm2 ?_).congr fun m => (key m).symm)
  filter_upwards [hD0] with ω hω
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.2 (by have := mul_nonneg (sq_nonneg s) hω; linarith)

/-- A zero variance on an event. -/
theorem CG.eq_zero (hG : G ≤ mΩ) (h : CG P G Y v) {S : Set Ω} (hS : MeasurableSet[G] S)
    (h0 : ∀ᵐ ω ∂P, ω ∈ S → v ω = 0) : ∀ᵐ ω ∂P, ω ∈ S → Y ω = 0 := by
  have h1 := h.moment hG hS
  have h2 : ∫⁻ ω in S, ENNReal.ofReal (v ω) ∂P = 0 := by
    rw [lintegral_eq_zero_iff' (h.vm' hG).ennreal_ofReal.restrict]
    filter_upwards [(ae_restrict_iff' (hG _ hS)).2 h0] with ω hω
    rw [hω, ENNReal.ofReal_zero]; rfl
  rw [h2, nonpos_iff_eq_zero, lintegral_eq_zero_iff'
    (h.meas.pow_const 2).ennreal_ofReal.restrict] at h1
  filter_upwards [(ae_restrict_iff' (hG _ hS)).1 h1] with ω hω hωS
  have h3 : ENNReal.ofReal (Y ω ^ 2) = 0 := hω hωS
  have h4 := ENNReal.ofReal_eq_zero.1 h3
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _))

theorem exp_four {x : ℝ} (hx : 0 ≤ x) :
    3 - 4 * Real.exp (-x) + Real.exp (-(4 * x)) ≤ 8 * x ^ 2 := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 : Real.exp (-(4 * x)) ≤ 1 - 4 * x + (4 * x) ^ 2 / 2 := by
    have h3 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 4 * x by linarith)
    rw [Real.exp_neg]
    rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have h4 : 0 ≤ 1 - 4 * x + (4 * x) ^ 2 / 2 := by nlinarith [sq_nonneg (4 * x - 1)]
    calc (1 : ℝ) ≤ (1 - 4 * x + (4 * x) ^ 2 / 2) * (1 + 4 * x + (4 * x) ^ 2 / 2) := by
          have : (0 : ℝ) ≤ x ^ 4 := by positivity
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 h4
  nlinarith

/-- **The tail of a conditionally Gaussian variable of small variance.** -/
theorem CG.tail (hG : G ≤ mΩ) (h : CG P G Y v) {δ : ℝ} (hδ : 0 ≤ δ)
    (hv : ∀ᵐ ω ∂P, v ω ≤ δ) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ε ≤ |Y ω|} ≤ ENNReal.ofReal (4 * δ ^ 2 / ε ^ 4) := by
  -- the fourth moment
  let f : ℕ → Ω → ℝ := fun n ω => 2 * ((n : ℝ) + 1) ^ 4 *
    (3 - 4 * Real.cos ((1 / ((n : ℝ) + 1)) * Y ω) + Real.cos ((2 / ((n : ℝ) + 1)) * Y ω))
  have hsq : ∀ n ω, f n ω = 4 * (2 * ((n : ℝ) + 1) ^ 2 / 2 *
      (1 - Real.cos ((1 / ((n : ℝ) + 1)) * Y ω))) ^ 2 := fun n ω => by
    simp only [f]
    rw [show (2 / ((n : ℝ) + 1)) * Y ω = 2 * ((1 / ((n : ℝ) + 1)) * Y ω) by ring, Real.cos_two_mul]
    ring
  have hf0 : ∀ n ω, 0 ≤ f n ω := fun n ω => by rw [hsq]; positivity
  have hflim : ∀ ω, Tendsto (fun n => f n ω) atTop (𝓝 (Y ω ^ 4)) := fun ω => by
    have h1 := ((((tendsto_cosq (Y ω)).div_const 2).pow 2).const_mul 4)
    refine (h1.congr fun n => ?_).trans (le_of_eq ?_)
    · rw [hsq]; ring
    · congr 1; ring
  have hfm : ∀ n, AEMeasurable (f n) P := fun n =>
    (((Real.measurable_cos.comp_aemeasurable (h.meas.const_mul _)).const_mul 4).const_sub 3 |>.add
      (Real.measurable_cos.comp_aemeasurable (h.meas.const_mul _))).const_mul _
  have hb : ∀ n, ∫⁻ ω, ENNReal.ofReal (f n ω) ∂P ≤ ENNReal.ofReal (4 * δ ^ 2) := by
    intro n
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hcos : ∀ s : ℝ, Integrable (fun ω => Real.cos (s * Y ω)) P := fun s =>
      Integrable.of_bound (Real.measurable_cos.comp_aemeasurable
        (h.meas.const_mul s)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω => Real.abs_cos_le_one _)
    have hexp : ∀ s : ℝ, Integrable (fun ω => Real.exp (-(s ^ 2 * v ω / 2))) P := fun s => by
      refine Integrable.of_bound (C := 1) (Real.measurable_exp.comp_aemeasurable
        (((h.vm' hG).const_mul _).div_const 2).neg).aestronglyMeasurable ?_
      filter_upwards [h.nn] with ω hω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by have := mul_nonneg (sq_nonneg s) hω; linarith)
    have hc : ∀ s : ℝ, ∫ ω, Real.cos (s * Y ω) ∂P = ∫ ω, Real.exp (-(s ^ 2 * v ω / 2)) ∂P :=
      fun s => by
        have h1 := h.cos hG s (@MeasurableSet.univ _ G)
        rw [Measure.restrict_univ, integral_sub (integrable_const _) (hcos s),
          integral_sub (integrable_const _) (hexp s)] at h1
        linarith
    have hfi : Integrable (f n) P := (((integrable_const _).sub ((hcos _).const_mul 4)).add
      (hcos _)).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall (hf0 n))]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : ∫ ω, f n ω ∂P = ∫ ω, 2 * ((n : ℝ) + 1) ^ 4 *
        (3 - 4 * Real.exp (-((1 / ((n : ℝ) + 1)) ^ 2 * v ω / 2)) +
          Real.exp (-((2 / ((n : ℝ) + 1)) ^ 2 * v ω / 2))) ∂P := by
      simp only [f]
      rw [integral_const_mul, integral_const_mul, int_comb (hcos _) (hcos _),
        int_comb (hexp _) (hexp _), hc, hc]
    rw [e]
    have hle : ∀ᵐ ω ∂P, 2 * ((n : ℝ) + 1) ^ 4 *
        (3 - 4 * Real.exp (-((1 / ((n : ℝ) + 1)) ^ 2 * v ω / 2)) +
          Real.exp (-((2 / ((n : ℝ) + 1)) ^ 2 * v ω / 2))) ≤ 4 * δ ^ 2 := by
      filter_upwards [h.nn, hv] with ω h1 h2
      have h3 := exp_four (x := (1 / ((n : ℝ) + 1)) ^ 2 * v ω / 2) (by positivity)
      rw [show 4 * ((1 / ((n : ℝ) + 1)) ^ 2 * v ω / 2) = (2 / ((n : ℝ) + 1)) ^ 2 * v ω / 2 by
        ring] at h3
      calc _ ≤ 2 * ((n : ℝ) + 1) ^ 4 * (8 * ((1 / ((n : ℝ) + 1)) ^ 2 * v ω / 2) ^ 2) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 4 * v ω ^ 2 := by field_simp; ring
        _ ≤ 4 * δ ^ 2 := by nlinarith
    calc _ ≤ ∫ _, 4 * δ ^ 2 ∂P := integral_mono_ae
          ((((integrable_const _).sub ((hexp _).const_mul 4)).add (hexp _)).const_mul _)
          (integrable_const _) hle
      _ = 4 * δ ^ 2 := by simp
  have h4 : ∫⁻ ω, ENNReal.ofReal (Y ω ^ 4) ∂P ≤ ENNReal.ofReal (4 * δ ^ 2) :=
    calc ∫⁻ ω, ENNReal.ofReal (Y ω ^ 4) ∂P
        = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (f n ω)) atTop ∂P :=
          lintegral_congr fun ω => ((ENNReal.tendsto_ofReal (hflim ω)).liminf_eq).symm
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (f n ω) ∂P) atTop :=
          lintegral_liminf_le' fun n => (hfm n).ennreal_ofReal
      _ ≤ _ := liminf_le_of_le (by isBoundedDefault) fun b hb' => by
          obtain ⟨n, hn⟩ := hb'.exists
          exact hn.trans (hb n)
  have h5 := mul_meas_ge_le_lintegral₀ (μ := P) ((h.meas.pow_const 4).ennreal_ofReal)
    (ENNReal.ofReal (ε ^ 4))
  have hsub : {ω | ε ≤ |Y ω|} ⊆ {ω | ENNReal.ofReal (ε ^ 4) ≤ ENNReal.ofReal (Y ω ^ 4)} :=
    fun ω (hω : ε ≤ |Y ω|) => ENNReal.ofReal_le_ofReal (by
      have := pow_le_pow_left₀ hε.le hω 4
      rwa [show |Y ω| ^ 4 = Y ω ^ 4 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs,
        ← pow_mul]] at this)
  have hε4 : 0 < ε ^ 4 := by positivity
  rw [ENNReal.ofReal_div_of_pos hε4, ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.2 hε4).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans (h5.trans h4)

end IGBlueprint.Lib.N22_1Fin
