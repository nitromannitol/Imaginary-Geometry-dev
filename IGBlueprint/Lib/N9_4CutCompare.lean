import IGBlueprint.Lib.N9_4Defs

/-! The clipping comparison (node 9.4, the clipped limit). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N9_4

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Changing an unnormalized density on a set of small relative mass moves every
bounded normalized integral little. -/
theorem ratio_close {f g Y : Ω → ℝ} {C δ : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hg0 : ∀ x, 0 ≤ g x) (hgf : ∀ x, g x ≤ f x)
    (hY : AEStronglyMeasurable Y μ) (hC : ∀ x, |Y x| ≤ C)
    (hZ : 0 < ∫ x, f x ∂μ) (hδ : δ ≤ 1/2)
    (hd : ∫ x, (f x - g x) ∂μ ≤ δ * ∫ x, f x ∂μ) (hC0 : 0 ≤ C) :
    |(∫ x, Y x * f x ∂μ) / (∫ x, f x ∂μ) - (∫ x, Y x * g x ∂μ) / ∫ x, g x ∂μ| ≤ 4 * C * δ := by
  set a := ∫ x, Y x * f x ∂μ with ha
  set b := ∫ x, Y x * g x ∂μ with hb
  set F := ∫ x, f x ∂μ with hF
  set G := ∫ x, g x ∂μ with hG
  have hsub : ∫ x, (f x - g x) ∂μ = F - G := integral_sub hf hg
  have hd0 : 0 ≤ F - G := by
    rw [← hsub]; exact integral_nonneg fun x => sub_nonneg.2 (hgf x)
  rw [hsub] at hd
  have hδ0 : 0 ≤ δ := nonneg_of_mul_nonneg_left (hd0.trans hd) hZ
  have hGpos : 0 < G := by
    have : δ * F ≤ (1/2) * F := mul_le_mul_of_nonneg_right hδ hZ.le
    linarith
  have hb' : ∀ x, ‖Y x‖ ≤ C := hC
  have iYf : Integrable (fun x => Y x * f x) μ := hf.bdd_mul hY (Eventually.of_forall hb')
  have iYg : Integrable (fun x => Y x * g x) μ := hg.bdd_mul hY (Eventually.of_forall hb')
  have hab : |a - b| ≤ C * (F - G) := by
    rw [ha, hb, ← integral_sub iYf iYg, ← hsub, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (μ := μ) (f := fun x => Y x * f x - Y x * g x)
      ((hf.sub hg).const_mul C) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.2 (hgf x))]
    exact mul_le_mul_of_nonneg_right (hC x) (sub_nonneg.2 (hgf x))
  have hbG : |b| ≤ C * G := by
    rw [hb, hG, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (μ := μ) (f := fun x => Y x * g x) (hg.const_mul C)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 x)]
    exact mul_le_mul_of_nonneg_right (hC x) (hg0 x)
  have hmain : a / F - b / G = (a - b) / F - (b / G) * ((F - G) / F) := by
    field_simp
    ring
  have hbGG : |b / G| ≤ C := by
    rw [abs_div, abs_of_pos hGpos, div_le_iff₀ hGpos]; exact hbG
  have h1 : |(a - b) / F| ≤ C * δ := by
    rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
    calc |a - b| ≤ C * (F - G) := hab
      _ ≤ C * (δ * F) := mul_le_mul_of_nonneg_left hd hC0
      _ = C * δ * F := by ring
  have h2 : |(F - G) / F| ≤ δ := by
    rw [abs_div, abs_of_pos hZ, abs_of_nonneg hd0, div_le_iff₀ hZ]; exact hd
  rw [hmain]
  calc |(a - b) / F - b / G * ((F - G) / F)|
      ≤ |(a - b) / F| + |b / G * ((F - G) / F)| := abs_sub _ _
    _ ≤ C * δ + C * δ := by
        rw [abs_mul]; exact add_le_add h1 (mul_le_mul hbGG h2 (abs_nonneg _) hC0)
    _ ≤ 4 * C * δ := by nlinarith [mul_nonneg hC0 hδ0]

/-- The clipped comparison: tight factors that become independent of everything
disappear in the normalized limit, and the limit density is integrable. -/
theorem clipped_limit [IsProbabilityMeasure μ] (T : Ω → ℝ) (W B : ℕ → Ω → ℝ) {b c : ℝ}
    (hT : Measurable T) (hW : ∀ n, Measurable (W n)) (hB : ∀ n, Measurable (B n))
    (hT0 : ∀ x, 0 ≤ T x) (hW0 : ∀ n x, 0 ≤ W n x) (hB0 : ∀ n x, 0 ≤ B n x)
    (hTpos : ∀ᵐ x ∂μ, 0 < T x)
    (hfi : ∀ n, Integrable (fun x => T x * W n x * B n x) μ)
    (hZ : ∀ n, 0 < ∫ x, T x * W n x * B n x ∂μ)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K₀ : ℝ, ∀ K, K₀ ≤ K → ∀ n,
      ∫ x in {x | K < T x ∨ K < W n x}, T x * W n x * B n x ∂μ
        ≤ ε * ∫ x, T x * W n x * B n x ∂μ)
    (hBb : ∀ n, ∀ᵐ x ∂μ, B n x ≤ b)
    (hB1 : ∀ᵐ x ∂μ, Tendsto (fun n => B n x) atTop (𝓝 1))
    (hc : 0 < c) (hlow : ∀ n, μ.real {x | W n x < c} ≤ 1/2)
    (hind : ∀ K : ℝ, 0 < K → ∀ Y : Ω → ℝ, Measurable Y → (∃ C, ∀ x, |Y x| ≤ C) →
      Tendsto (fun n => ∫ x, Y x * min (W n x) K ∂μ
        - (∫ x, Y x ∂μ) * ∫ x, min (W n x) K ∂μ) atTop (𝓝 0)) :
    Integrable T μ ∧ ∀ Y : Ω → ℝ, Measurable Y → (∃ C, ∀ x, |Y x| ≤ C) →
      Tendsto (fun n => (∫ x, Y x * (T x * W n x * B n x) ∂μ) / ∫ x, T x * W n x * B n x ∂μ)
        atTop (𝓝 ((∫ x, Y x * T x ∂μ) / ∫ x, T x ∂μ)) := by
  have hb0 : 0 ≤ b := by
    obtain ⟨x, hx⟩ := (hBb 0).exists
    exact (hB0 0 x).trans hx
  set V : ℝ → Ω → ℝ := fun K x => min (T x) K with hV
  set U : ℝ → ℕ → Ω → ℝ := fun K n x => min (W n x) K with hU
  have hVm : ∀ K, Measurable (V K) := fun K => hT.min measurable_const
  have hUm : ∀ K n, Measurable (U K n) := fun K n => (hW n).min measurable_const
  have hV0 : ∀ K, 0 ≤ K → ∀ x, 0 ≤ V K x := fun K hK x => le_min (hT0 x) hK
  have hU0 : ∀ K, 0 ≤ K → ∀ n x, 0 ≤ U K n x := fun K hK n x => le_min (hW0 n x) hK
  have hVb : ∀ K, 0 ≤ K → ∀ x, |V K x| ≤ K := fun K hK x => by
    rw [abs_of_nonneg (hV0 K hK x)]; exact min_le_right _ _
  have hUb : ∀ K, 0 ≤ K → ∀ n x, |U K n x| ≤ K := fun K hK n x => by
    rw [abs_of_nonneg (hU0 K hK n x)]; exact min_le_right _ _
  have bint : ∀ {h : Ω → ℝ}, Measurable h → ∀ M : ℝ, (∀ x, |h x| ≤ M) → Integrable h μ :=
    fun hm M hM => Integrable.of_bound hm.aestronglyMeasurable M (Eventually.of_forall hM)
  have hVi : ∀ K, 0 ≤ K → Integrable (V K) μ := fun K hK => bint (hVm K) K (hVb K hK)
  have hVpos : ∀ K, 0 < K → 0 < ∫ x, V K x ∂μ := by
    intro K hK
    rw [integral_pos_iff_support_of_nonneg (hV0 K hK.le) (hVi K hK.le)]
    have h1 : ∀ᵐ x ∂μ, x ∈ Function.support (V K) := by
      filter_upwards [hTpos] with x hx
      exact (lt_min hx hK).ne'
    have h2 : μ (Function.support (V K)) = 1 :=
      (mem_ae_iff_prob_eq_one (measurableSet_support (hVm K))).1 h1
    rw [h2]; exact one_pos
  -- the clipped normalized integrals converge
  have hclip : ∀ K, 0 < K → ∀ Y : Ω → ℝ, Measurable Y → ∀ C : ℝ, (∀ x, |Y x| ≤ C) →
      Tendsto (fun n => (∫ x, Y x * (V K x * U K n x * B n x) ∂μ)
        / ∫ x, V K x * U K n x * B n x ∂μ) atTop
        (𝓝 ((∫ x, Y x * V K x ∂μ) / ∫ x, V K x ∂μ)) := by
    intro K hK Y hY C hC
    -- the mass of `U` is bounded below
    have hmass : ∀ n, min c K / 2 ≤ ∫ x, U K n x ∂μ := by
      intro n
      have hA : MeasurableSet {x | W n x < c}ᶜ := (measurableSet_lt (hW n) measurable_const).compl
      have h1 : ∫ x in {x | W n x < c}ᶜ, min c K ∂μ ≤ ∫ x, U K n x ∂μ := by
        refine (setIntegral_mono_on (integrable_const _).integrableOn
          (bint (hUm K n) K (hUb K hK.le n)).integrableOn hA fun x hx => ?_).trans
          (setIntegral_le_integral (bint (hUm K n) K (hUb K hK.le n))
            (Eventually.of_forall (hU0 K hK.le n)))
        exact min_le_min (not_lt.1 hx) le_rfl
      have h2 : (1 : ℝ) / 2 ≤ μ.real {x | W n x < c}ᶜ := by
        rw [probReal_compl_eq_one_sub (measurableSet_lt (hW n) measurable_const)]
        linarith [hlow n]
      rw [setIntegral_const, smul_eq_mul] at h1
      have h3 : 0 ≤ min c K := (lt_min hc hK).le
      nlinarith
    have hlim : ∀ Z : Ω → ℝ, Measurable Z → ∀ M : ℝ, (∀ x, |Z x| ≤ M) →
        Tendsto (fun n => ∫ x, Z x * (V K x * U K n x * B n x) ∂μ
          - (∫ x, Z x * V K x ∂μ) * ∫ x, U K n x ∂μ) atTop (𝓝 0) := by
      intro Z hZm M hM
      have hM0 : 0 ≤ M := by
        obtain ⟨x, -⟩ := (hBb 0).exists
        exact (abs_nonneg _).trans (hM x)
      have hZVb : ∀ x, |Z x * V K x| ≤ M * K := fun x => by
        rw [abs_mul]; exact mul_le_mul (hM x) (hVb K hK.le x) (abs_nonneg _) hM0
      have h1 := hind K hK (fun x => Z x * V K x) (hZm.mul (hVm K)) ⟨M * K, hZVb⟩
      have h2 : Tendsto (fun n => ∫ x, Z x * V K x * U K n x * (B n x - 1) ∂μ) atTop
          (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => M * K * K * (b + 1))
          (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
        · exact (((hZm.mul (hVm K)).mul (hUm K n)).mul
            ((hB n).sub measurable_const)).aestronglyMeasurable
        · filter_upwards [hBb n] with x hx
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have e1 : |B n x - 1| ≤ b + 1 := by
            rw [abs_le]; exact ⟨by linarith [hB0 n x], by linarith⟩
          exact mul_le_mul (mul_le_mul (hZVb x) (hUb K hK.le n x) (abs_nonneg _)
            (mul_nonneg hM0 hK.le)) e1 (abs_nonneg _) (mul_nonneg (mul_nonneg hM0 hK.le) hK.le)
        · filter_upwards [hB1] with x hx
          have h3 : Tendsto (fun n => B n x - 1) atTop (𝓝 0) := by
            simpa using hx.sub_const 1
          refine squeeze_zero_norm (fun n => ?_)
            (by simpa using (h3.norm.const_mul (M * K * K)))
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hZVb x) (hUb K hK.le n x) (abs_nonneg _) (mul_nonneg hM0 hK.le)
      rw [integral_zero] at h2
      have h4 := h1.add h2
      rw [add_zero] at h4
      refine h4.congr fun n => ?_
      have i1 : Integrable (fun x => Z x * V K x * U K n x) μ := by
        refine bint ((hZm.mul (hVm K)).mul (hUm K n)) (M * K * K) fun x => ?_
        rw [abs_mul]
        exact mul_le_mul (hZVb x) (hUb K hK.le n x) (abs_nonneg _) (mul_nonneg hM0 hK.le)
      have i2 : Integrable (fun x => Z x * V K x * U K n x * (B n x - 1)) μ := by
        refine Integrable.of_bound ?_ (M * K * K * (b + 1)) ?_
        · exact (((hZm.mul (hVm K)).mul (hUm K n)).mul
            ((hB n).sub measurable_const)).aestronglyMeasurable
        filter_upwards [hBb n] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have e1 : |B n x - 1| ≤ b + 1 := by
          rw [abs_le]; exact ⟨by linarith [hB0 n x], by linarith⟩
        exact mul_le_mul (mul_le_mul (hZVb x) (hUb K hK.le n x) (abs_nonneg _)
          (mul_nonneg hM0 hK.le)) e1 (abs_nonneg _) (mul_nonneg (mul_nonneg hM0 hK.le) hK.le)
      have e : ∫ x, Z x * (V K x * U K n x * B n x) ∂μ
          = ∫ x, Z x * V K x * U K n x ∂μ
            + ∫ x, Z x * V K x * U K n x * (B n x - 1) ∂μ := by
        rw [← integral_add i1 i2]
        exact integral_congr_ae (Eventually.of_forall fun x => by ring)
      rw [e]
      ring
    have hone := hlim (fun _ => 1) measurable_const 1 (fun _ => by simp)
    simp only [one_mul] at hone
    have hY' := hlim Y hY C hC
    -- divide
    have hUpos : ∀ n, 0 < ∫ x, U K n x ∂μ := fun n =>
      lt_of_lt_of_le (div_pos (lt_min hc hK) two_pos) (hmass n)
    have hdiv : ∀ h : ℕ → ℝ, Tendsto h atTop (𝓝 0) →
        Tendsto (fun n => h n / ∫ x, U K n x ∂μ) atTop (𝓝 0) := by
      intro h hh
      refine squeeze_zero_norm (fun n => ?_) (by simpa using hh.norm.div_const (min c K / 2))
      rw [norm_div, Real.norm_of_nonneg (hUpos n).le]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (div_pos (lt_min hc hK) two_pos) (hmass n)
    have hnum : Tendsto (fun n => (∫ x, Y x * (V K x * U K n x * B n x) ∂μ)
        / ∫ x, U K n x ∂μ) atTop (𝓝 (∫ x, Y x * V K x ∂μ)) := by
      have := (hdiv _ hY').add_const (∫ x, Y x * V K x ∂μ)
      rw [zero_add] at this
      refine this.congr fun n => ?_
      have := (hUpos n).ne'
      field_simp
      ring
    have hden : Tendsto (fun n => (∫ x, V K x * U K n x * B n x ∂μ)
        / ∫ x, U K n x ∂μ) atTop (𝓝 (∫ x, V K x ∂μ)) := by
      have := (hdiv _ hone).add_const (∫ x, V K x ∂μ)
      rw [zero_add] at this
      refine this.congr fun n => ?_
      have := (hUpos n).ne'
      field_simp
      ring
    refine (hnum.div hden (hVpos K hK).ne').congr fun n => ?_
    exact div_div_div_cancel_right₀ (hUpos n).ne' _ _
  -- comparison with the unclipped densities
  have hcmp : ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → ∃ K₀ : ℝ, ∀ K, K₀ ≤ K → 0 < K → ∀ n,
      ∀ Y : Ω → ℝ, Measurable Y → ∀ C : ℝ, (∀ x, |Y x| ≤ C) →
      |(∫ x, Y x * (T x * W n x * B n x) ∂μ) / (∫ x, T x * W n x * B n x ∂μ)
        - (∫ x, Y x * (V K x * U K n x * B n x) ∂μ) / ∫ x, V K x * U K n x * B n x ∂μ|
        ≤ 4 * C * ε := by
    intro ε hε hε2
    obtain ⟨K₀, hK₀⟩ := htight ε hε
    refine ⟨K₀, fun K hK hKpos n Y hY C hC => ?_⟩
    have hC0 : 0 ≤ C := by
      obtain ⟨x, -⟩ := (hBb 0).exists
      exact (abs_nonneg _).trans (hC x)
    have hg0 : ∀ x, 0 ≤ V K x * U K n x * B n x := fun x =>
      mul_nonneg (mul_nonneg (hV0 K hKpos.le x) (hU0 K hKpos.le n x)) (hB0 n x)
    have hgf : ∀ x, V K x * U K n x * B n x ≤ T x * W n x * B n x := fun x =>
      mul_le_mul_of_nonneg_right
        (mul_le_mul (min_le_left _ _) (min_le_left _ _) (hU0 K hKpos.le n x) (hT0 x)) (hB0 n x)
    have hgi : Integrable (fun x => V K x * U K n x * B n x) μ := by
      refine (hfi n).mono' (((hVm K).mul (hUm K n)).mul (hB n)).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (hg0 x)]; exact hgf x
    refine ratio_close (hfi n) hgi hg0 hgf hY.aestronglyMeasurable hC (hZ n) hε2 ?_ hC0
    set E := {x | K < T x ∨ K < W n x} with hE
    have hEm : MeasurableSet E :=
      (measurableSet_lt measurable_const hT).union (measurableSet_lt measurable_const (hW n))
    refine le_trans ?_ (hK₀ K hK n)
    rw [← integral_indicator hEm]
    refine integral_mono ((hfi n).sub hgi) ((hfi n).indicator hEm) fun x => ?_
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]; exact sub_le_self _ (hg0 x)
    · rw [indicator_of_notMem hx]
      simp only [hE, mem_ofPred_eq, not_or, not_lt] at hx
      simp [hV, hU, min_eq_left hx.1, min_eq_left hx.2]
  -- integrability of the limit density
  have hTi : Integrable T μ := by
    obtain ⟨K₁, hK₁⟩ := htight (1/4) (by norm_num)
    obtain ⟨K₂, hK₂⟩ := hcmp (1/8) (by norm_num) (by norm_num)
    set L := max K₁ 1 with hL
    have hL0 : 0 < L := lt_of_lt_of_le one_pos (le_max_right _ _)
    set Y : Ω → ℝ := {x | T x ≤ L}.indicator 1 with hYdef
    have hLm : MeasurableSet {x | T x ≤ L} := measurableSet_le hT measurable_const
    have hY : Measurable Y := measurable_const.indicator hLm
    have hY1 : ∀ x, |Y x| ≤ 1 := fun x => by
      by_cases h : x ∈ {x | T x ≤ L}
      · simp [hYdef, indicator_of_mem h]
      · simp [hYdef, indicator_of_notMem h]
    have hQ : ∀ n, 3/4 ≤ (∫ x, Y x * (T x * W n x * B n x) ∂μ)
        / ∫ x, T x * W n x * B n x ∂μ := by
      intro n
      rw [le_div_iff₀ (hZ n)]
      have h1 := hK₁ L (le_max_left _ _) n
      set E := {x | L < T x ∨ L < W n x} with hE
      have hEm : MeasurableSet E :=
        (measurableSet_lt measurable_const hT).union (measurableSet_lt measurable_const (hW n))
      have h2 : ∫ x, T x * W n x * B n x ∂μ - ∫ x in E, T x * W n x * B n x ∂μ
          ≤ ∫ x, Y x * (T x * W n x * B n x) ∂μ := by
        have h3 := integral_add_compl hEm (hfi n)
        rw [← h3, add_sub_cancel_left, ← integral_indicator hEm.compl]
        refine integral_mono ((hfi n).indicator hEm.compl)
          ((hfi n).bdd_mul hY.aestronglyMeasurable (Eventually.of_forall hY1)) fun x => ?_
        have h0 : 0 ≤ T x * W n x * B n x := mul_nonneg (mul_nonneg (hT0 x) (hW0 n x)) (hB0 n x)
        by_cases hx : x ∈ Eᶜ
        · have hxT : x ∈ {x | T x ≤ L} := by
            simp only [hE, mem_compl_iff, mem_ofPred_eq, not_or, not_lt] at hx
            exact hx.1
          rw [indicator_of_mem hx]
          simp [hYdef, indicator_of_mem hxT]
        · rw [indicator_of_notMem hx]
          exact mul_nonneg (by
            rw [hYdef]; exact indicator_nonneg (fun _ _ => zero_le_one) x) h0
      linarith
    have hbound : ∀ K, max K₂ L ≤ K → ∫ x, V K x ∂μ ≤ 4 * L := by
      intro K hK
      have hKL : L ≤ K := (le_max_right _ _).trans hK
      have hKpos : 0 < K := lt_of_lt_of_le hL0 hKL
      have hlim := hclip K hKpos Y hY 1 hY1
      have h1 : (1:ℝ)/4 ≤ (∫ x, Y x * V K x ∂μ) / ∫ x, V K x ∂μ := by
        refine ge_of_tendsto' hlim fun n => ?_
        have h2 := hK₂ K ((le_max_left _ _).trans hK) hKpos n Y hY 1 hY1
        have h3 := hQ n
        rw [abs_le] at h2
        linarith [h2.2]
      rw [le_div_iff₀ (hVpos K hKpos)] at h1
      have h4 : ∫ x, Y x * V K x ∂μ ≤ L := by
        have h5 : ∫ x, Y x * V K x ∂μ ≤ ∫ _, L ∂μ := by
          refine integral_mono ((hVi K hKpos.le).bdd_mul hY.aestronglyMeasurable
            (Eventually.of_forall hY1)) (integrable_const _) fun x => ?_
          by_cases hx : x ∈ {x | T x ≤ L}
          · have : Y x = 1 := by simp [hYdef, indicator_of_mem hx]
            rw [this, one_mul]; exact (min_le_left _ _).trans hx
          · have : Y x = 0 := by simp [hYdef, indicator_of_notMem hx]
            rw [this, zero_mul]; exact hL0.le
        simpa using h5
      linarith
    -- monotone convergence
    refine ⟨hT.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hT0)]
    have hmono : Tendsto (fun N : ℕ => ∫⁻ x, ENNReal.ofReal (V N x) ∂μ) atTop
        (𝓝 (∫⁻ x, ENNReal.ofReal (T x) ∂μ)) := by
      refine lintegral_tendsto_of_tendsto_of_monotone
        (fun N => (hVm N).ennreal_ofReal.aemeasurable)
        (Eventually.of_forall fun x M N hMN => ENNReal.ofReal_le_ofReal
          (min_le_min le_rfl (Nat.cast_le.2 hMN)))
        (Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_)
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (T x)] with N hN
      simp only [hV, min_eq_left hN]
    refine lt_of_le_of_lt (le_of_tendsto hmono ?_) (ENNReal.ofReal_lt_top (r := 4 * L))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (max K₂ L)] with N hN
    rw [← ofReal_integral_eq_lintegral_ofReal (hVi N (Nat.cast_nonneg _))
      (Eventually.of_forall (hV0 N (Nat.cast_nonneg _)))]
    exact ENNReal.ofReal_le_ofReal (hbound N hN)
  refine ⟨hTi, fun Y hY ⟨C, hC⟩ => ?_⟩
  have hC0 : 0 ≤ C := by
    obtain ⟨x, -⟩ := (hBb 0).exists
    exact (abs_nonneg _).trans (hC x)
  have hTint : 0 < ∫ x, T x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg hT0 hTi]
    have h1 : ∀ᵐ x ∂μ, x ∈ Function.support T := by
      filter_upwards [hTpos] with x hx using hx.ne'
    rw [(mem_ae_iff_prob_eq_one (measurableSet_support hT)).1 h1]; exact one_pos
  have hVT : ∀ Z : Ω → ℝ, Measurable Z → ∀ M : ℝ, (∀ x, |Z x| ≤ M) →
      Tendsto (fun N : ℕ => ∫ x, Z x * V N x ∂μ) atTop (𝓝 (∫ x, Z x * T x ∂μ)) := by
    intro Z hZm M hM
    refine tendsto_integral_of_dominated_convergence (fun x => M * T x)
      (fun N => (hZm.mul (hVm N)).aestronglyMeasurable) (hTi.const_mul M)
      (fun N => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hV0 N (Nat.cast_nonneg _) x)]
      exact mul_le_mul (hM x) (min_le_left _ _) (hV0 N (Nat.cast_nonneg _) x)
        ((abs_nonneg _).trans (hM x))
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (T x)] with N hN
      simp only [hV, min_eq_left hN]
  have hlimV : Tendsto (fun N : ℕ => (∫ x, Y x * V N x ∂μ) / ∫ x, V N x ∂μ) atTop
      (𝓝 ((∫ x, Y x * T x ∂μ) / ∫ x, T x ∂μ)) := by
    have h1 := hVT (fun _ => 1) measurable_const 1 (fun _ => by simp)
    simp only [one_mul] at h1
    exact (hVT Y hY C hC).div h1 hTint.ne'
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set ε := min (1/2) (δ / (16 * (C + 1))) with hεdef
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hδ (by linarith))
  have hCε : 4 * C * ε ≤ δ / 4 := by
    have h1 : ε ≤ δ / (16 * (C + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by linarith : (0:ℝ) < 16 * (C + 1))] at h1
    nlinarith
  obtain ⟨K₀, hK₀⟩ := hcmp ε hε (min_le_left _ _)
  obtain ⟨N, hN1, hN2, hN3⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop K₀).and
    ((tendsto_natCast_atTop_atTop.eventually_gt_atTop (0:ℝ)).and
      (Metric.tendsto_nhds.1 hlimV (δ/4) (by linarith)))).exists
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 (hclip N hN2 Y hY C hC) (δ/4) (by linarith)
  refine ⟨n₀, fun n hn => ?_⟩
  have h1 := hK₀ N hN1 hN2 n Y hY C hC
  have h2 := hn₀ n hn
  rw [Real.dist_eq] at h2 hN3 ⊢
  rw [abs_le] at h1
  rw [abs_lt] at h2 hN3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hN3.1, hN3.2]

end IGBlueprint.Lib.N9_4
