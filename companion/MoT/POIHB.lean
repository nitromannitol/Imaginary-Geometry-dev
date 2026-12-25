import MoT.POIHDef

/-!
# part B: triangular arrays

A vector `X` in `ℕ^ι` which for each `n` is the sum of `n` independent copies `Y n k`, `k < n`, so that almost surely for large `n`
every `Y n k` has at most one unit, is a vector of independent Poisson variables.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.POIH

variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Product formula for one row. -/
theorem row_prod {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {Y : Fin n → Ω → ι → ℕ} {W : Ω → ι → ℕ}
    (hid : ∀ k, IdentDistrib (Y k) W P P) (hi : iIndepFun Y P) (g : (ι → ℕ) → 𝕜) :
    ∫ ω, ∏ k, g (Y k ω) ∂P = (∫ ω, g (W ω) ∂P) ^ n := by
  rw [hi.integral_fun_prod_comp (f := fun _ => g) (fun k => (hid k).aemeasurable_fst)
    (fun k => (Measurable.of_discrete (f := g)).aestronglyMeasurable)]
  have : ∀ k, ∫ ω, g (Y k ω) ∂P = ∫ ω, g (W ω) ∂P := fun k =>
    ((hid k).comp (Measurable.of_discrete (f := g))).integral_eq
  simp [this]

/-- `n (1 - q_n) → r` if `q_n^n = e^{-r}`. -/
theorem tendsto_mul_one_sub {q : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r) (h : ∀ n, 1 ≤ n → q n = Real.exp (-(r / n))) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - q n)) atTop (𝓝 r) := by
  have h1 : Tendsto (fun n : ℕ => r / (1 + r / n)) atTop (𝓝 r) := by
    have : Tendsto (fun n : ℕ => r / (1 + r / (n : ℝ))) atTop (𝓝 (r / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat r)) (by norm_num)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hx : 0 ≤ r / n := by positivity
    rw [h n hn, Real.exp_neg]
    have h2 := Real.add_one_le_exp (r / n)
    have h3 : (Real.exp (r / n))⁻¹ ≤ (1 + r / n)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    have h4 : r / (1 + r / n) = n * (1 - (1 + r / n)⁻¹) := by field_simp; ring
    rw [h4]
    gcongr
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [h n hn]
    have h2 := Real.add_one_le_exp (-(r / n))
    calc (n : ℝ) * (1 - Real.exp (-(r / n))) ≤ n * (r / n) := by gcongr; linarith
      _ = r := by field_simp

/-- `n b_n → 0` if `(1 - b_n)^n → 1`. -/
theorem tendsto_mul_of_pow {b : ℕ → ℝ} (h0 : ∀ n, 0 ≤ b n) (h1 : ∀ n, b n ≤ 1)
    (h : Tendsto (fun n => (1 - b n) ^ n) atTop (𝓝 1)) : Tendsto (fun n : ℕ => (n : ℝ) * b n) atTop (𝓝 0) := by
  have h2 : Tendsto (fun n => ((1 - b n) ^ n)⁻¹ - 1) atTop (𝓝 0) := by
    simpa using (h.inv₀ one_ne_zero).sub_const 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun n => mul_nonneg n.cast_nonneg (h0 n)) ?_
  filter_upwards [h.eventually (lt_mem_nhds one_pos)] with n hn
  have h3 := one_add_mul_le_pow (a := b n) (by linarith [h0 n]) n
  have h4 : (1 + b n) ^ n * (1 - b n) ^ n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith [h0 n]) (by linarith [h1 n])) (by nlinarith [h0 n])
  have h5 : (1 + b n) ^ n ≤ ((1 - b n) ^ n)⁻¹ := by
    rw [← one_div, le_div_iff₀ hn]; exact h4
  linarith

/-- **Triangular arrays.** -/
theorem isPC_of_array {X : Ω → ι → ℕ} (hX : AEMeasurable X P) {Y : (n : ℕ) → Fin n → Ω → ι → ℕ} {W : ℕ → Ω → ι → ℕ}
    (hsum : ∀ᵐ ω ∂P, ∀ n, 1 ≤ n → X ω = ∑ k, Y n k ω)
    (hid : ∀ n k, IdentDistrib (Y n k) (W n) P P) (hi : ∀ n, iIndepFun (Y n) P)
    (hsmall : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ k, ∑ i, Y n k ω i ≤ 1) :
    ∃ r : ι → ℝ≥0, IsPC r (fun i ω => (X ω i : ℝ)) P := by
  classical
  have hW : ∀ n, 1 ≤ n → AEMeasurable (W n) P := fun n hn => (hid n ⟨0, hn⟩).aemeasurable_snd
  -- multiplicative functions of `X`
  have key : ∀ g : (ι → ℕ) → ℂ, (∀ (s : ℕ) (y : Fin s → ι → ℕ), g (∑ k, y k) = ∏ k, g (y k)) → ∀ n, 1 ≤ n →
      ∫ ω, g (X ω) ∂P = (∫ ω, g (W n ω) ∂P) ^ n := by
    intro g hg n hn
    rw [← row_prod (hid n) (hi n) g]
    refine integral_congr_ae ?_
    filter_upwards [hsum] with ω hω
    rw [hω n hn, hg]
  -- probabilities as integrals
  have hprob : ∀ (Z : Ω → ι → ℕ), AEMeasurable Z P → ∀ (p : (ι → ℕ) → Prop) [DecidablePred p],
      ∫ ω, (if p (Z ω) then (1 : ℝ) else 0) ∂P = P.real {ω | p (Z ω)} := by
    intro Z hZ p _
    have : NullMeasurableSet {ω | p (Z ω)} P := hZ.nullMeasurableSet_preimage (s := {x | p x}) (.of_discrete)
    have h1 : ∀ ω, (if p (Z ω) then (1 : ℝ) else 0) = {ω | p (Z ω)}.indicator (fun _ => 1) ω := by
      intro ω; simp [indicator_apply]
    simp_rw [h1]
    rw [integral_indicator₀ this]; simp
  have hprobC : ∀ (Z : Ω → ι → ℕ), AEMeasurable Z P → ∀ (p : (ι → ℕ) → Prop) [DecidablePred p],
      ∫ ω, (if p (Z ω) then (1 : ℂ) else 0) ∂P = (P.real {ω | p (Z ω)} : ℂ) := by
    intro Z hZ p _
    rw [← hprob Z hZ p, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only
    split_ifs <;> simp
  -- cells without a jump of type `i`
  have hq : ∀ i, ∀ n, 1 ≤ n → P.real {ω | X ω i = 0} = P.real {ω | W n ω i = 0} ^ n := by
    intro i n hn
    have := key (fun x => if x i = 0 then 1 else 0) (by
      intro s y
      rw [Finset.prod_ite_zero]
      simp [Finset.sum_apply]) n hn
    rw [hprobC X hX (fun x => x i = 0), hprobC (W n) (hW n hn) (fun x => x i = 0)] at this
    exact_mod_cast this
  have hpos : ∀ i, 0 < P.real {ω | X ω i = 0} := by
    intro i
    by_contra hc
    have h0 : P.real {ω | X ω i = 0} = 0 := le_antisymm (not_lt.1 hc) measureReal_nonneg
    have h1 : ∀ᵐ ω ∂P, ∀ n, 1 ≤ n → ∀ k, Y n k ω i ≠ 0 := by
      rw [ae_all_iff]
      intro n
      by_cases hn : 1 ≤ n
      · have h2 : P.real {ω | W n ω i = 0} = 0 := by
          have := hq i n hn
          rw [h0] at this
          exact pow_eq_zero_iff (by omega) |>.1 this.symm
        have h3 : ∀ k, ∀ᵐ ω ∂P, Y n k ω i ≠ 0 := by
          intro k
          have h4 : P {ω | Y n k ω i = 0} = P {ω | W n ω i = 0} :=
            (hid n k).measure_mem_eq (s := {x | x i = 0}) (.of_discrete)
          rw [ae_iff]
          simp only [not_not]
          rw [h4]
          exact (measureReal_eq_zero_iff).1 h2
        filter_upwards [ae_all_iff.2 h3] with ω hω _ using hω
      · exact ae_of_all _ fun ω h => absurd h hn
    obtain ⟨ω, hω, hω'⟩ := (h1.and hsum).exists
    have h5 : X ω i + 1 ≤ X ω i := by
      conv_rhs => rw [hω' (X ω i + 1) (by omega)]
      rw [Finset.sum_apply]
      calc X ω i + 1 = ∑ _k : Fin (X ω i + 1), 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun k _ => Nat.one_le_iff_ne_zero.2 (hω _ (by omega) k)
    omega
  -- the rates
  let r : ι → ℝ≥0 := fun i => (-Real.log (P.real {ω | X ω i = 0})).toNNReal
  have hr : ∀ i, (r i : ℝ) = -Real.log (P.real {ω | X ω i = 0}) := fun i =>
    Real.coe_toNNReal _ (neg_nonneg.2 (Real.log_nonpos measureReal_nonneg measureReal_le_one))
  have hrate : ∀ i, Tendsto (fun n : ℕ => (n : ℝ) * (1 - P.real {ω | W n ω i = 0})) atTop (𝓝 (r i)) := by
    intro i
    refine tendsto_mul_one_sub (r i).2 fun n hn => ?_
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have h6 : 0 < P.real {ω | W n ω i = 0} := by
      refine lt_of_le_of_ne measureReal_nonneg fun h => ?_
      have := hq i n hn
      rw [← h, zero_pow (by omega)] at this
      exact (hpos i).ne' this
    change _ = Real.exp (-((r i : ℝ) / n))
    rw [hr, hq i n hn, Real.log_pow, neg_div, neg_neg, mul_div_cancel_left₀ _ hn', Real.exp_log h6]
  -- cells with two jumps
  let b : ℕ → ℝ := fun n => if 1 ≤ n then P.real {ω | ¬ ∑ i, W n ω i ≤ 1} else 0
  have hb0 : ∀ n, 0 ≤ b n := fun n => by dsimp [b]; split_ifs <;> simp
  have hb1 : ∀ n, b n ≤ 1 := fun n => by dsimp [b]; split_ifs <;> simp [measureReal_le_one]
  have hb : Tendsto (fun n : ℕ => (n : ℝ) * b n) atTop (𝓝 0) := by
    refine tendsto_mul_of_pow hb0 hb1 ?_
    have h7 : Tendsto (fun n => ∫ ω, ∏ k, (if ∑ i, Y n k ω i ≤ 1 then (1 : ℝ) else 0) ∂P) atTop (𝓝 (∫ _, (1 : ℝ) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
      · refine AEMeasurable.aestronglyMeasurable (Finset.aemeasurable_fun_prod _ fun k _ => ?_)
        exact (Measurable.of_discrete (f := fun x : ι → ℕ => if ∑ i, x i ≤ 1 then (1 : ℝ) else 0)).comp_aemeasurable
          (hid n k).aemeasurable_fst
      · refine ae_of_all _ fun ω => ?_
        rw [Finset.prod_ite_zero]
        split_ifs <;> simp
      · filter_upwards [hsmall] with ω hω
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hω] with n hn
        simp [hn]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h7
    refine h7.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [row_prod (hid n) (hi n) (fun x => if ∑ i, x i ≤ 1 then (1 : ℝ) else 0), hprob (W n) (hW n hn) (fun x => ∑ i, x i ≤ 1)]
    congr 1
    dsimp only [b]
    rw [if_pos hn]
    have : NullMeasurableSet {ω | ∑ i, W n ω i ≤ 1} P :=
      (hW n hn).nullMeasurableSet_preimage (s := {x : ι → ℕ | ∑ i, x i ≤ 1}) (.of_discrete)
    have h8 := probReal_compl_eq_one_sub₀ this
    have h9 : {ω | ¬ ∑ i, W n ω i ≤ 1} = {ω | ∑ i, W n ω i ≤ 1}ᶜ := rfl
    rw [h9, h8]; ring
  -- the characteristic function
  refine ⟨r, fun θ => ?_⟩
  let g : (ι → ℕ) → ℂ := fun x => Complex.exp (∑ i, (θ i * x i : ℝ) * Complex.I)
  have hg : ∀ (s : ℕ) (y : Fin s → ι → ℕ), g (∑ k, y k) = ∏ k, g (y k) := by
    intro s y
    simp only [g]
    rw [← Complex.exp_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_apply]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
  have hgn : ∀ x, ‖g x‖ = 1 := by
    intro x
    simp only [g]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, Complex.norm_exp_ofReal_mul_I]
  let c : ι → ℂ := fun i => Complex.exp (θ i * Complex.I) - 1
  have hc : ∀ i, ‖c i‖ ≤ 2 := by
    intro i
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp_ofReal_mul_I]; norm_num
  let h : (ι → ℕ) → ℂ := fun x => g x - 1 - ∑ i, (if x i = 0 then 0 else 1) * c i
  have hh1 : ∀ x : ι → ℕ, ∑ i, x i ≤ 1 → h x = 0 := by
    intro x hx
    by_cases h0 : ∀ i, x i = 0
    · simp [h, g, h0]
    · push Not at h0
      obtain ⟨i, hi⟩ := h0
      have h1 : ∀ j, j ≠ i → x j = 0 := by
        intro j hj
        have := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
        have h2 : x j ≤ ∑ l ∈ Finset.univ.erase i, x l :=
          Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
        omega
      have h2 : x i = 1 := by
        have := Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      simp only [h, g, c]
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [h1 j hj]) (by simp),
        Finset.sum_eq_single i (fun j _ hj => by simp [h1 j hj]) (by simp)]
      simp [h2]
  have hh2 : ∀ x : ι → ℕ, ‖h x‖ ≤ 2 + 2 * Fintype.card ι := by
    intro x
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ((norm_sum_le _ _).trans ?_))
    · rw [hgn]; norm_num
    · calc _ ≤ ∑ _i : ι, (2 : ℝ) := Finset.sum_le_sum fun i _ => by
            split_ifs
            · simp
            · simpa using hc i
        _ = _ := by simp [mul_comm]
  have hh3 : ∀ n, 1 ≤ n → ‖∫ ω, h (W n ω) ∂P‖ ≤ (2 + 2 * Fintype.card ι) * b n := by
    intro n hn
    have h1 : b n = ∫ ω, (if ¬ ∑ i, W n ω i ≤ 1 then (1 : ℝ) else 0) ∂P := by
      rw [hprob (W n) (hW n hn) (fun x => ¬ ∑ i, x i ≤ 1)]; simp [b, hn]
    rw [h1, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ?_ (ae_of_all _ fun ω => ?_)
    · refine Integrable.const_mul ?_ _
      refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun ω => by split_ifs <;> simp)
      exact ((Measurable.of_discrete (f := fun x : ι → ℕ => if ¬ ∑ i, x i ≤ 1 then (1 : ℝ) else 0)).comp_aemeasurable
        (hW n hn)).aestronglyMeasurable
    · by_cases hx : ∑ i, W n ω i ≤ 1
      · simp [hh1 _ hx, hx]
      · simpa [hx] using hh2 (W n ω)
  have hint : ∀ n, 1 ≤ n → ∀ (f : (ι → ℕ) → ℂ) (K : ℝ), (∀ x, ‖f x‖ ≤ K) → Integrable (fun ω => f (W n ω)) P :=
    fun n hn f K hK => Integrable.of_bound
      ((Measurable.of_discrete (f := f)).comp_aemeasurable (hW n hn)).aestronglyMeasurable K (ae_of_all _ fun ω => hK _)
  have hφ : ∀ n, 1 ≤ n → ∫ ω, g (W n ω) ∂P - 1 =
      ∑ i, ((1 - P.real {ω | W n ω i = 0} : ℝ) : ℂ) * c i + ∫ ω, h (W n ω) ∂P := by
    intro n hn
    have h1 : ∀ i, ∫ ω, (if W n ω i = 0 then (0 : ℂ) else 1) * c i ∂P = ((1 - P.real {ω | W n ω i = 0} : ℝ) : ℂ) * c i := by
      intro i
      rw [integral_mul_const]
      congr 1
      have h2 : ∀ ω, (if W n ω i = 0 then (0 : ℂ) else 1) = 1 - (if W n ω i = 0 then (1 : ℂ) else 0) := by
        intro ω; split_ifs <;> simp
      simp_rw [h2]
      rw [integral_sub (integrable_const _)
        (hint n hn (fun x => if x i = 0 then 1 else 0) 1 fun x => by split_ifs <;> simp),
        hprobC (W n) (hW n hn) (fun x => x i = 0)]
      simp
    have h3 : ∀ i ∈ Finset.univ, Integrable (fun ω => (if W n ω i = 0 then (0 : ℂ) else 1) * c i) P := fun i _ =>
      hint n hn (fun x => (if x i = 0 then 0 else 1) * c i) ‖c i‖ fun x => by split_ifs <;> simp
    have h4 := hint n hn g 1 fun x => (hgn x).le
    have h5 : ∫ ω, h (W n ω) ∂P = ∫ ω, (g (W n ω) - 1) ∂P - ∫ ω, ∑ i, (if W n ω i = 0 then (0 : ℂ) else 1) * c i ∂P :=
      integral_sub (h4.sub (integrable_const 1)) (integrable_finsetSum _ h3)
    have h6 : ∫ ω, (g (W n ω) - 1) ∂P = ∫ ω, g (W n ω) ∂P - ∫ _, (1 : ℂ) ∂P := integral_sub h4 (integrable_const 1)
    rw [h5, h6, integral_finsetSum _ h3]
    simp_rw [h1]
    simp
  have hlim : Tendsto (fun n : ℕ => (n : ℂ) * (∫ ω, g (W n ω) ∂P - 1)) atTop (𝓝 (∑ i, (r i : ℂ) * c i)) := by
    have h1 : Tendsto (fun n : ℕ => ∑ i, (((n : ℝ) * (1 - P.real {ω | W n ω i = 0}) : ℝ) : ℂ) * c i) atTop
        (𝓝 (∑ i, (r i : ℂ) * c i)) :=
      tendsto_finsetSum _ fun i _ => ((Complex.continuous_ofReal.tendsto _).comp (hrate i)).mul_const _
    have h2 : Tendsto (fun n : ℕ => (n : ℂ) * ∫ ω, h (W n ω) ∂P) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n : ℕ => (2 + 2 * (Fintype.card ι : ℝ)) * ((n : ℝ) * b n)) atTop (𝓝 0) := by
        simpa using hb.const_mul (2 + 2 * (Fintype.card ι : ℝ))
      refine squeeze_zero_norm' ?_ h3
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [norm_mul, Complex.norm_natCast]
      calc (n : ℝ) * _ ≤ n * ((2 + 2 * Fintype.card ι) * b n) := by gcongr; exact hh3 n hn
        _ = _ := by ring
    have h4 := h1.add h2
    rw [add_zero] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hφ n hn, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  have h10 := Complex.tendsto_one_add_pow_exp_of_tendsto hlim
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h10
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [add_sub_cancel]
  exact key g hg n hn

end MoT.POIH
