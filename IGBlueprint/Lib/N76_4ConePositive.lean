import IGBlueprint.Lib.N76_4ConeKernel

/-! The radial process never returns to `0`, it is Markov with the positive-drift transition density, and so there is
a law `PositiveDrift 1 m`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N76_4Cone

open IGBlueprint

/-! ### Positivity -/

theorem ae_holder (m : ℝ) (T : ℝ≥0) : ∀ᵐ ω ∂pm, ∃ n : ℕ, ∀ s ≤ T, ∀ t ≤ T, dist s t ≤ 1 →
    ‖Y m s ω - Y m t ω‖ ≤ n * dist s t ^ (2 / 5 : ℝ) := by
  have h : ∀ i : Fin 3, ∀ᵐ ω ∂pm, ∃ n : ℕ, ∀ s ≤ T, ∀ t ≤ T,
      |ω i s - ω i t| ≤ n * dist s t ^ (2 / 5 : ℝ) := fun i => by
    unfold pm
    exact (measurePreserving_eval (fun _ : Fin 3 => wm) i).quasiMeasurePreserving.ae (wm_holder T)
  filter_upwards [ae_all_iff.2 h] with ω hω
  choose n hn using hω
  obtain ⟨N, hN⟩ := exists_nat_ge ((∑ i, (n i : ℝ)) + |m|)
  refine ⟨N, fun s hs t ht hd => ?_⟩
  have hd0 : 0 ≤ dist s t ^ (2 / 5 : ℝ) := Real.rpow_nonneg dist_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hN hd0)
  have h1 : Y m s ω - Y m t ω = WithLp.toLp 2 (fun i => ω i s - ω i t) + (m * ((s : ℝ) - t)) • e := by
    have : WithLp.toLp 2 (fun i => ω i s - ω i t) =
        WithLp.toLp 2 (fun i => ω i s) - WithLp.toLp 2 (fun i => ω i t) := by
      rw [← WithLp.toLp_sub]; rfl
    unfold Y
    rw [this, mul_sub, sub_smul]
    abel
  have h2 : ‖WithLp.toLp 2 (fun i => ω i s - ω i t)‖ ≤ ∑ i, |ω i s - ω i t| := by
    have hsum : WithLp.toLp 2 (fun i => ω i s - ω i t) =
        ∑ i : Fin 3, EuclideanSpace.single i (ω i s - ω i t) := by
      refine PiLp.ext fun j => ?_
      fin_cases j <;> simp [Fin.sum_univ_three]
    rw [hsum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simp
  have h3 : ‖(m * ((s : ℝ) - t)) • e‖ ≤ |m| * dist s t ^ (2 / 5 : ℝ) := by
    rw [norm_smul, norm_e, mul_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← NNReal.dist_eq]
    exact Real.self_le_rpow_of_le_one dist_nonneg hd (by norm_num)
  rw [h1, add_mul, Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add (h2.trans (Finset.sum_le_sum fun i _ => hn i s hs t ht)) h3)

/-- The probability that the position is in a small ball. -/
theorem prob_small (m : ℝ) {a t : ℝ≥0} (ha : 0 < a) (hat : a ≤ t) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    pm {ω | ‖Y m t ω‖ ≤ ρ} ≤
      ENNReal.ofReal (cg a) * (ENNReal.ofReal (ρ ^ 3) * volume (ball (0 : E) 1)) := by
  have ht : 0 < t := ha.trans_le hat
  have h1 : pm {ω | ‖Y m t ω‖ ≤ ρ} = ∫⁻ ω, (closedBall (0 : E) ρ).indicator 1 (Y m t ω) ∂pm := by
    have hs : MeasurableSet {ω | ‖Y m t ω‖ ≤ ρ} := measurableSet_le (measurable_Y m t).norm measurable_const
    rw [← lintegral_indicator_one hs]
    refine lintegral_congr fun ω => ?_
    by_cases h : ‖Y m t ω‖ ≤ ρ
    · rw [indicator_of_mem (show ω ∈ {ω | ‖Y m t ω‖ ≤ ρ} from h),
        indicator_of_mem (mem_closedBall_zero_iff.2 h)]
      rfl
    · rw [indicator_of_notMem (show ω ∉ {ω | ‖Y m t ω‖ ≤ ρ} from h),
        indicator_of_notMem (fun h' => h (mem_closedBall_zero_iff.1 h'))]
  have hcg : cg t ≤ cg a := by
    have h0 : (0 : ℝ) < a := by exact_mod_cast ha
    have h2 : Real.sqrt (2 * π * a) ≤ Real.sqrt (2 * π * t) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by exact_mod_cast hat) (by positivity))
    have h3 : 0 < Real.sqrt (2 * π * a) := Real.sqrt_pos.2 (by positivity)
    unfold cg
    exact inv_anti₀ (pow_pos h3 3) (pow_le_pow_left₀ h3.le h2 3)
  rw [h1, lintegral_Y m ht (measurable_one.indicator measurableSet_closedBall)]
  calc ∫⁻ y, pd m t y * (closedBall (0 : E) ρ).indicator 1 y
      ≤ ∫⁻ y, (closedBall (0 : E) ρ).indicator (fun _ => ENNReal.ofReal (cg a)) y := by
        refine lintegral_mono fun y => ?_
        by_cases h : y ∈ closedBall (0 : E) ρ
        · simp only [indicator_of_mem h, Pi.one_apply, mul_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have h4 : Real.exp (-‖y - (m * t) • e‖ ^ 2 / (2 * t)) ≤ 1 := by
            refine Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by simp [sq_nonneg]) (by positivity))
          exact (mul_le_of_le_one_right (cg_pos (NNReal.coe_pos.2 ht)).le h4).trans hcg
        · simp [indicator_of_notMem h]
    _ = ENNReal.ofReal (cg a) * volume (closedBall (0 : E) ρ) :=
        lintegral_indicator_const measurableSet_closedBall _
    _ = _ := by
        rw [Measure.addHaar_closedBall volume (0 : E) hρ, finrank_euclideanSpace_fin]

theorem ae_ne_zero_Icc (m : ℝ) {a b : ℝ≥0} (ha : 0 < a) (hab : a ≤ b) :
    ∀ᵐ ω ∂pm, ∀ t ∈ Icc a b, Y m t ω ≠ 0 := by
  have hE : ∀ n : ℕ, pm {ω | (∀ s ≤ b, ∀ t ≤ b, dist s t ≤ 1 →
      ‖Y m s ω - Y m t ω‖ ≤ n * dist s t ^ (2 / 5 : ℝ)) ∧ ∃ t ∈ Icc a b, Y m t ω = 0} = 0 := fun n => by
    set C := pm {ω | (∀ s ≤ b, ∀ t ≤ b, dist s t ≤ 1 →
      ‖Y m s ω - Y m t ω‖ ≤ n * dist s t ^ (2 / 5 : ℝ)) ∧ ∃ t ∈ Icc a b, Y m t ω = 0} with hC
    set L : ℝ≥0 := b - a with hL
    set V := volume (ball (0 : E) 1) with hV
    have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
    set A : ℝ := cg a * n ^ 3 with hA
    have hA0 : 0 ≤ A := mul_nonneg (cg_pos (NNReal.coe_pos.2 ha)).le (by positivity)
    -- the bound with a mesh of `N` steps
    have hbound : ∀ N : ℕ, 0 < N → (L : ℝ) / N ≤ 1 →
        C ≤ ENNReal.ofReal (((N : ℝ) + 1) * (A * ((L : ℝ) / N) ^ (6 / 5 : ℝ))) * V := by
      intro N hN hN1
      set h : ℝ≥0 := L / N with hh
      have hhr : (h : ℝ) = (L : ℝ) / N := by rw [hh]; simp
      set ρ : ℝ := n * (h : ℝ) ^ (2 / 5 : ℝ) with hρ
      have hρ0 : 0 ≤ ρ := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg h.coe_nonneg _)
      have hNh : (N : ℝ≥0) * h = L := by
        rw [hh, mul_div_cancel₀ _ (by exact_mod_cast hN.ne')]
      have hsub : C ≤ pm (⋃ i ∈ Finset.range (N + 1), {ω | ‖Y m (a + i * h) ω‖ ≤ ρ}) := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨hH, t, ht, h0⟩ := hω
        have hta : (0 : ℝ) ≤ (t : ℝ) - a := sub_nonneg.2 (by exact_mod_cast ht.1)
        have htb : (t : ℝ) - a ≤ L := by
          rw [hL, NNReal.coe_sub hab]; exact sub_le_sub_right (by exact_mod_cast ht.2) _
        obtain ⟨i, hiN, hi1, hi2⟩ : ∃ i : ℕ, i ≤ N ∧ (i : ℝ) * h ≤ (t : ℝ) - a ∧ (t : ℝ) - a - i * h ≤ h := by
          rcases eq_or_lt_of_le (h.coe_nonneg) with h0' | h0'
          · refine ⟨0, Nat.zero_le _, by simpa using hta, ?_⟩
            have : (L : ℝ) = 0 := by
              rw [← hNh]; push_cast; rw [← h0', mul_zero]
            simp only [Nat.cast_zero, zero_mul, sub_zero]
            linarith [h.coe_nonneg]
          · refine ⟨⌊((t : ℝ) - a) / h⌋₊, ?_, ?_, ?_⟩
            · refine Nat.floor_le_of_le ((div_le_iff₀ h0').2 (htb.trans_eq ?_))
              rw [← hNh]; simp
            · exact (le_div_iff₀ h0').1 (Nat.floor_le (div_nonneg hta h0'.le))
            · have := (div_lt_iff₀ h0').1 (Nat.lt_floor_add_one (((t : ℝ) - a) / h))
              linarith
        refine mem_iUnion₂.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hiN), ?_⟩
        have hgb : a + i * h ≤ b := by
          rw [← NNReal.coe_le_coe]; push_cast
          have : (t : ℝ) ≤ b := by exact_mod_cast ht.2
          linarith
        have hd : dist (a + i * h) t ≤ h := by
          rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (by push_cast; linarith)]
          push_cast; linarith
        have h1 := hH (a + i * h) hgb t ht.2 (hd.trans (by rw [hhr]; exact hN1))
        rw [h0, sub_zero] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd (by norm_num))
          (Nat.cast_nonneg _))
      refine hsub.trans ((measure_biUnion_finset_le _ _).trans ?_)
      refine (Finset.sum_le_sum fun i _ => prob_small m ha (le_add_of_nonneg_right zero_le) hρ0).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hV, ← mul_assoc (ENNReal.ofReal (cg a)),
        ← ENNReal.ofReal_mul (cg_pos (NNReal.coe_pos.2 ha)).le, ← mul_assoc, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine le_of_eq (congrArg (fun u => ENNReal.ofReal u * V) ?_)
      have h3 : ρ ^ 3 = (n : ℝ) ^ 3 * ((L : ℝ) / N) ^ (6 / 5 : ℝ) := by
        rw [hρ, mul_pow, ← hhr, ← Real.rpow_natCast ((h : ℝ) ^ (2 / 5 : ℝ)) 3, ← Real.rpow_mul h.coe_nonneg]
        norm_num
      rw [h3, hA, Nat.cast_add, Nat.cast_one]
      ring
    have hlim : Tendsto (fun N : ℕ => ((N : ℝ) + 1) * (A * ((L : ℝ) / N) ^ (6 / 5 : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => (L : ℝ) / N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
      have h2 : Tendsto (fun N : ℕ => ((L : ℝ) / N) ^ (1 / 5 : ℝ)) atTop (𝓝 0) := by
        have := h1.rpow_const (p := 1 / 5) (Or.inr (by norm_num))
        rwa [Real.zero_rpow (by norm_num)] at this
      have h3 : Tendsto (fun N : ℕ => A * ((L : ℝ) * ((L : ℝ) / N) ^ (1 / 5 : ℝ) +
          ((L : ℝ) / N) * ((L : ℝ) / N) ^ (1 / 5 : ℝ))) atTop (𝓝 (A * ((L : ℝ) * 0 + 0 * 0))) :=
        tendsto_const_nhds.mul ((tendsto_const_nhds.mul h2).add (h1.mul h2))
      rw [mul_zero, mul_zero, add_zero, mul_zero] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      have h4 : ((L : ℝ) / N) ^ (6 / 5 : ℝ) = ((L : ℝ) / N) * ((L : ℝ) / N) ^ (1 / 5 : ℝ) := by
        rw [show (6 / 5 : ℝ) = 1 + 1 / 5 by norm_num,
          Real.rpow_add_of_nonneg (div_nonneg L.coe_nonneg hNr.le) zero_le_one (by norm_num), Real.rpow_one]
      rw [h4]
      field_simp
    have h2 : Tendsto (fun N : ℕ => ENNReal.ofReal (((N : ℝ) + 1) * (A * ((L : ℝ) / N) ^ (6 / 5 : ℝ))) * V)
        atTop (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hlim) (Or.inr hVt)
      simpa using this
    refine le_antisymm (ge_of_tendsto h2 ?_) zero_le
    have h1 : ∀ᶠ N : ℕ in atTop, (L : ℝ) / N ≤ 1 :=
      (tendsto_const_div_atTop_nhds_zero_nat (L : ℝ)).eventually (ge_mem_nhds one_pos)
    filter_upwards [h1, eventually_gt_atTop 0] with N hN hN0
    exact hbound N hN0 hN
  have h2 : ∀ᵐ ω ∂pm, ∀ n : ℕ, ¬ ((∀ s ≤ b, ∀ t ≤ b, dist s t ≤ 1 →
      ‖Y m s ω - Y m t ω‖ ≤ n * dist s t ^ (2 / 5 : ℝ)) ∧ ∃ t ∈ Icc a b, Y m t ω = 0) :=
    ae_all_iff.2 fun n => measure_eq_zero_iff_ae_notMem.1 (hE n)
  filter_upwards [ae_holder m b, h2] with ω hω h t ht h0
  obtain ⟨n, hn⟩ := hω
  exact h n ⟨hn, t, ht, h0⟩

theorem ae_R_pos (m : ℝ) : ∀ᵐ ω ∂pm, ∀ t : ℝ≥0, 0 < t → 0 < R m t ω := by
  have h : ∀ᵐ ω ∂pm, ∀ n : ℕ, ∀ t ∈ Icc ((n : ℝ≥0) + 1)⁻¹ ((n : ℝ≥0) + 1), Y m t ω ≠ 0 := by
    refine ae_all_iff.2 fun n => ae_ne_zero_Icc m (inv_pos.2 (by positivity)) ?_
    exact (inv_le_one_of_one_le₀ le_add_self).trans le_add_self
  filter_upwards [h] with ω hω t ht
  obtain ⟨n, hn⟩ : ∃ n : ℕ, max t t⁻¹ ≤ n := exists_nat_ge _
  have h1 : t ≤ (n : ℝ≥0) + 1 := ((le_max_left _ _).trans hn).trans le_self_add
  have h2 : ((n : ℝ≥0) + 1)⁻¹ ≤ t :=
    inv_le_of_inv_le₀ ht (((le_max_right _ _).trans hn).trans le_self_add)
  exact norm_pos_iff.2 (hω n t ⟨h2, h1⟩)

/-! ### The transition density -/

/-- The transition density, as a real function. -/
def Kr (m t x y : ℝ) : ℝ :=
  y ^ 2 * (cg t * Real.exp (-(x ^ 2 + y ^ 2) / (2 * t) - m ^ 2 * t / 2)) * (S ((x * y / t) • e)).toReal *
    (S ((m * y) • e)).toReal / (S ((m * x) • e)).toReal

theorem continuous_Kr (m t y : ℝ) : Continuous fun x => Kr m t x y := by
  unfold Kr
  refine Continuous.div ?_ (S_cont.comp (continuous_const_mul m)) fun x => (S_toReal_pos _).ne'
  refine (Continuous.mul (by fun_prop) (S_cont.comp (by fun_prop))).mul continuous_const

theorem K_eq_ofReal (m : ℝ) {t : ℝ} (ht : 0 < t) (x y : ℝ) : K m t x y = ENNReal.ofReal (Kr m t x y) := by
  have h : ∀ κ : ℝ, Sr κ = ENNReal.ofReal (S (κ • e)).toReal := fun κ => (ENNReal.ofReal_toReal (S_ne_top _)).symm
  unfold K Kr
  have h0 : 0 ≤ y ^ 2 * (cg t * Real.exp (-(x ^ 2 + y ^ 2) / (2 * t) - m ^ 2 * t / 2)) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (cg_pos ht).le (Real.exp_pos _).le)
  rw [h, h, h, ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (mul_nonneg h0 ENNReal.toReal_nonneg),
    ← ENNReal.ofReal_div_of_pos (S_toReal_pos _)]

theorem Kr_eq_positive (m : ℝ) (hm : 0 < m) {t : ℝ} (ht : 0 < t) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    killedDriftDensity 1 m t x y * (1 - Real.exp (-2 * m * y / 1)) / (1 - Real.exp (-2 * m * x / 1)) =
      Kr m t x y := by
  have hH : ∀ z : ℝ, 1 - Real.exp (-2 * m * z / 1) = 2 * Real.exp (-(m * z)) * Real.sinh (m * z) := fun z => by
    have : Real.exp (-(m * z)) * Real.exp (m * z) = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp (-(m * z)) * Real.exp (-(m * z)) = Real.exp (-2 * m * z / 1) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [Real.sinh_eq, ← h2]
    linear_combination -this
  have hg : Real.exp (-((y - x) ^ 2) / (2 * 1 * t)) / Real.sqrt (2 * π * 1 * t) -
      Real.exp (-((y + x) ^ 2) / (2 * 1 * t)) / Real.sqrt (2 * π * 1 * t) =
      2 * Real.exp (-(x ^ 2 + y ^ 2) / (2 * t)) * Real.sinh (x * y / t) / Real.sqrt (2 * π * t) := by
    have h1 : Real.exp (-((y - x) ^ 2) / (2 * 1 * t)) =
        Real.exp (-(x ^ 2 + y ^ 2) / (2 * t)) * Real.exp (x * y / t) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    have h2 : Real.exp (-((y + x) ^ 2) / (2 * 1 * t)) =
        Real.exp (-(x ^ 2 + y ^ 2) / (2 * t)) * Real.exp (-(x * y / t)) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    rw [h1, h2, Real.sinh_eq, mul_one]
    ring
  have hsx : 0 < Real.sinh (m * x) := Real.sinh_pos_iff.2 (mul_pos hm hx)
  have hsy : 0 < Real.sinh (m * y) := Real.sinh_pos_iff.2 (mul_pos hm hy)
  have hsq : 0 < Real.sqrt (2 * π * t) := Real.sqrt_pos.2 (by positivity)
  have hcg : cg t = (Real.sqrt (2 * π * t) * (2 * π * t))⁻¹ := by
    unfold cg
    rw [pow_succ', Real.sq_sqrt (by positivity)]
  have he : Real.exp ((m * (y - x) - m ^ 2 * t / 2) / 1) * Real.exp (-(m * y)) * Real.exp (m * x) =
      Real.exp (-(m ^ 2 * t / 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-(x ^ 2 + y ^ 2) / (2 * t) - m ^ 2 * t / 2) =
      Real.exp (-(x ^ 2 + y ^ 2) / (2 * t)) * Real.exp (-(m ^ 2 * t / 2)) := by
    rw [← Real.exp_add, sub_eq_add_neg]
  unfold Kr killedDriftDensity
  simp only []
  rw [hg, hH, hH, S_value (div_pos (mul_pos hx hy) ht), S_value (mul_pos hm hy), S_value (mul_pos hm hx), he2,
    ← he, hcg]
  have h3 : Real.exp (-(m * x)) = (Real.exp (m * x))⁻¹ := Real.exp_neg _
  rw [h3]
  have := Real.exp_pos (m * x)
  have := Real.pi_pos
  field_simp
  ring

theorem positive_eq (m : ℝ) (hm : 0 < m) {t : ℝ} (ht : 0 < t) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    positiveDriftDensity 1 m t x y = Kr m t x y := by
  unfold positiveDriftDensity
  simp only []
  split_ifs with h
  · exact Kr_eq_positive m hm ht h hy
  · have hx0 : x = 0 := le_antisymm (not_lt.1 h) hx
    subst hx0
    refine Tendsto.limUnder_eq ?_
    refine (((continuous_Kr m t y).tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (Kr_eq_positive m hm ht ha hy).symm

/-- The transition kernel. -/
def kern (m t x : ℝ) : Measure ℝ := (volume.restrict (Ioi 0)).withDensity (K m t x)

theorem measurable_kern (m t : ℝ) : Measurable (kern m t) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have h : (fun x => kern m t x B) = fun x => ∫⁻ y in B, K m t x y ∂(volume.restrict (Ioi 0)) :=
    funext fun x => withDensity_apply _ hB
  rw [h]
  exact Measurable.lintegral_prod_right' (measurable_K m t)

theorem weight_eq_kern (m : ℝ) (hm : 0 < m) {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : 0 ≤ x) :
    weight (volume.restrict (Ioi 0)) (positiveDriftDensity 1 m t x) = kern m t x := by
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [K_eq_ofReal m ht, positive_eq m hm ht hx hy]

theorem kern_prob (m : ℝ) {t : ℝ≥0} (ht : 0 < t) {x : ℝ} (hx : 0 ≤ x) : IsProbabilityMeasure (kern m t x) :=
  ⟨by
    rw [kern, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_K m (NNReal.coe_pos.2 ht) hx ⟨t, rfl⟩⟩

/-! ### The Markov property -/

/-- The path stopped at time `s`. -/
def stp (s : ℝ≥0) (X : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) := ⟨fun u => X (min s u), by fun_prop⟩

theorem measurable_stp (s : ℝ≥0) : Measurable (stp s) :=
  ContinuousMap.measurable_iff_eval.2 fun _ => ContinuousMap.measurable_eval _

theorem markov (m : ℝ) (s : ℝ≥0) {t : ℝ≥0} (ht : 0 < t) {A : Set C(ℝ≥0, ℝ)} (hA : MeasurableSet A)
    {B : Set ℝ} (hB : MeasurableSet B) :
    pm {ω | stp s (Xp m ω) ∈ A ∧ R m (s + t) ω ∈ B} =
      ∫⁻ ω in {ω | stp s (Xp m ω) ∈ A}, kern m t (R m s ω) B ∂pm := by
  have hF : Measurable fun ω => stp s (Xp m ω) := (measurable_stp s).comp (measurable_Xp m)
  have hR := measurable_R m (s + t)
  have hk : Measurable fun ω => kern m t (R m s ω) B :=
    (Measure.measurable_coe hB).comp ((measurable_kern m t).comp (measurable_R m s))
  set μ1 : Measure C(ℝ≥0, ℝ) := (pm.restrict (R m (s + t) ⁻¹' B)).map (fun ω => stp s (Xp m ω)) with hμ1
  set μ2 : Measure C(ℝ≥0, ℝ) :=
    (pm.withDensity fun ω => kern m t (R m s ω) B).map (fun ω => stp s (Xp m ω)) with hμ2
  have h1 : ∀ A : Set C(ℝ≥0, ℝ), MeasurableSet A →
      μ1 A = pm {ω | stp s (Xp m ω) ∈ A ∧ R m (s + t) ω ∈ B} := fun A hA => by
    rw [hμ1, Measure.map_apply hF hA, Measure.restrict_apply (hF hA)]; rfl
  have h2 : ∀ A : Set C(ℝ≥0, ℝ), MeasurableSet A →
      μ2 A = ∫⁻ ω in {ω | stp s (Xp m ω) ∈ A}, kern m t (R m s ω) B ∂pm := fun A hA => by
    rw [hμ2, Measure.map_apply hF hA, withDensity_apply _ (hF hA)]; rfl
  have hfin1 : IsFiniteMeasure μ1 := by rw [hμ1]; infer_instance
  have hfin2 : IsFiniteMeasure μ2 := ⟨by
    rw [h2 univ MeasurableSet.univ]
    refine lt_of_le_of_lt (setLIntegral_le_lintegral _ _) (lt_of_le_of_lt (lintegral_mono (g := fun _ => 1) fun ω => ?_)
      (by simp))
    have := kern_prob m ht (show 0 ≤ R m s ω from norm_nonneg _)
    exact prob_le_one⟩
  -- the two measures agree on cylinders
  have hcyl : ∀ (I : Finset ℝ≥0) (W : I → Set ℝ), (∀ i, MeasurableSet (W i)) →
      μ1 {X | ∀ i : I, X i ∈ W i} = μ2 {X | ∀ i : I, X i ∈ W i} := by
    intro I W hW
    have hCm : MeasurableSet {X : C(ℝ≥0, ℝ) | ∀ i : I, X i ∈ W i} := by
      rw [setOf_forall]
      exact MeasurableSet.iInter fun i => ContinuousMap.measurable_eval _ (hW i)
    rw [h1 _ hCm, h2 _ hCm]
    set F : Om → ℝ≥0∞ := fun ω => ∏ i ∈ I.attach, (W i).indicator 1 (R m (min s i.1) ω) with hFdef
    have hFG : Good m s F :=
      good_prod m I.attach (fun i => min s i.1) (fun i => (W i).indicator 1)
        (fun i => measurable_const.indicator (hW i)) s fun i _ => min_le_left _ _
    have hind : ∀ ω, {ω | stp s (Xp m ω) ∈ {X : C(ℝ≥0, ℝ) | ∀ i : I, X i ∈ W i}}.indicator 1 ω = F ω := by
      intro ω
      by_cases h : ∀ i : I, R m (min s i.1) ω ∈ W i
      · rw [indicator_of_mem (show ω ∈ {ω | stp s (Xp m ω) ∈ {X : C(ℝ≥0, ℝ) | ∀ i : I, X i ∈ W i}} from h),
          hFdef]
        exact (Finset.prod_eq_one fun i _ => indicator_of_mem (h i) _).symm
      · rw [indicator_of_notMem (show ω ∉ {ω | stp s (Xp m ω) ∈ {X : C(ℝ≥0, ℝ) | ∀ i : I, X i ∈ W i}} from h)]
        obtain ⟨i, hi⟩ := not_forall.1 h
        exact (Finset.prod_eq_zero (Finset.mem_attach _ i) (indicator_of_notMem hi _)).symm
    have hSm : MeasurableSet {ω | stp s (Xp m ω) ∈ {X : C(ℝ≥0, ℝ) | ∀ i : I, X i ∈ W i}} := hF hCm
    have hl : pm {ω | stp s (Xp m ω) ∈ {X : C(ℝ≥0, ℝ) | ∀ i : I, X i ∈ W i} ∧ R m (s + t) ω ∈ B} =
        ∫⁻ ω, F ω * B.indicator 1 ‖Y m (s + t) ω‖ ∂pm := by
      have hSB : MeasurableSet {ω | stp s (Xp m ω) ∈ {X : C(ℝ≥0, ℝ) | ∀ i : I, X i ∈ W i} ∧
          R m (s + t) ω ∈ B} := hSm.inter (hR hB)
      rw [← lintegral_indicator_one hSB]
      refine lintegral_congr fun ω => ?_
      rw [← hind ω]
      have hR' : R m (s + t) ω = ‖Y m (s + t) ω‖ := rfl
      by_cases ha : ω ∈ {ω | stp s (Xp m ω) ∈ {X : C(ℝ≥0, ℝ) | ∀ i : I, X i ∈ W i}} <;>
        by_cases hb : ‖Y m (s + t) ω‖ ∈ B
      · rw [indicator_of_mem (show ω ∈ {ω | stp s (Xp m ω) ∈ {X : C(ℝ≥0, ℝ) | ∀ i : I, X i ∈ W i} ∧
          R m (s + t) ω ∈ B} from ⟨ha, hb⟩), indicator_of_mem ha, indicator_of_mem hb]
        simp
      · rw [indicator_of_notMem (show ω ∉ {ω | stp s (Xp m ω) ∈ {X : C(ℝ≥0, ℝ) | ∀ i : I, X i ∈ W i} ∧
          R m (s + t) ω ∈ B} from fun h => hb h.2), indicator_of_notMem hb, mul_zero]
      · rw [indicator_of_notMem (show ω ∉ {ω | stp s (Xp m ω) ∈ {X : C(ℝ≥0, ℝ) | ∀ i : I, X i ∈ W i} ∧
          R m (s + t) ω ∈ B} from fun h => ha h.1), indicator_of_notMem ha, zero_mul]
      · rw [indicator_of_notMem (show ω ∉ {ω | stp s (Xp m ω) ∈ {X : C(ℝ≥0, ℝ) | ∀ i : I, X i ∈ W i} ∧
          R m (s + t) ω ∈ B} from fun h => ha h.1), indicator_of_notMem ha, zero_mul]
    have hr : ∫⁻ ω in {ω | stp s (Xp m ω) ∈ {X : C(ℝ≥0, ℝ) | ∀ i : I, X i ∈ W i}}, kern m t (R m s ω) B ∂pm =
        ∫⁻ ω, F ω * kern m t (R m s ω) B ∂pm := by
      rw [← lintegral_indicator hSm]
      refine lintegral_congr fun ω => ?_
      rw [← hind ω]
      by_cases h : ω ∈ {ω | stp s (Xp m ω) ∈ {X : C(ℝ≥0, ℝ) | ∀ i : I, X i ∈ W i}}
      · rw [indicator_of_mem h, indicator_of_mem h, Pi.one_apply, one_mul]
      · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
    rw [hl, hr, step m ht hFG (Φ := fun x => B.indicator 1 ‖x‖)
      ((measurable_const.indicator hB).comp measurable_norm)]
    refine lintegral_congr fun ω => congrArg _ ?_
    rw [kern, withDensity_apply _ hB, ← lintegral_indicator hB]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : (0 : ℝ) ≤ u := (show (0 : ℝ) < u from hu).le
    have h3 := nu_radial m hu0 (B.indicator 1) (Φ := fun _ => 1) measurable_const
    simp only [mul_one, nu_one] at h3
    rw [h3]
    by_cases h : u ∈ B <;> simp [h]
  -- so they are equal
  have heq : μ1 = μ2 := by
    set ι : C(ℝ≥0, ℝ) → (ℝ≥0 → ℝ) := fun X u => X u with hι
    have hιm : Measurable ι := Measurable.of_eval fun u => ContinuousMap.measurable_eval u
    have hres : ∀ I : Finset ℝ≥0, Measurable fun f : ℝ≥0 → ℝ => I.restrict f := fun I =>
      Measurable.of_eval fun i => measurable_pi_apply _
    have hmap : μ1.map ι = μ2.map ι := by
      refine IsProjectiveLimit.unique (P := fun I => (μ1.map ι).map I.restrict) (fun _ => rfl) fun I => ?_
      have : ∀ W : I → Set ℝ, (∀ i, MeasurableSet (W i)) → ∀ μ : Measure C(ℝ≥0, ℝ),
          (μ.map ι).map I.restrict (univ.pi W) = μ {X | ∀ i : I, X i ∈ W i} := fun W hW μ => by
        have hp : MeasurableSet (univ.pi W) := MeasurableSet.univ_pi hW
        rw [Measure.map_apply (hres I) hp, Measure.map_apply hιm (hres I hp)]
        congr 1
        ext X
        simp [hι, Set.mem_univ_pi]
      refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi (fun V hV => ?_) ?_
      · obtain ⟨W, hW, rfl⟩ := hV
        have hW' : ∀ i, MeasurableSet (W i) := fun i => hW i (mem_univ i)
        rw [this W hW', this W hW', hcyl I W hW']
      · have h := this (fun _ => univ) (fun _ => MeasurableSet.univ)
        have h0 := hcyl I (fun _ => univ) (fun _ => MeasurableSet.univ)
        rw [pi_univ] at h
        rw [h, h, h0]
    have hcomap : (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) = MeasurableSpace.comap ι MeasurableSpace.pi := by
      rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
      unfold MeasurableSpace.pi
      rw [MeasurableSpace.comap_iSup]
      exact iSup_congr fun u => by rw [MeasurableSpace.comap_comp]; rfl
    refine Measure.ext fun V hV => ?_
    have hV' : MeasurableSet[MeasurableSpace.comap ι MeasurableSpace.pi] V := hcomap ▸ hV
    obtain ⟨W, hW, rfl⟩ := hV'
    rw [← Measure.map_apply hιm hW, ← Measure.map_apply hιm hW, hmap]
  rw [← h1 A hA, ← h2 A hA, heq]

/-- **A positive-drift law exists.** -/
theorem exists_positiveDrift (m : ℝ) (hm : 0 < m) : ∃ X : Measure C(ℝ≥0, ℝ), PositiveDrift 1 m X := by
  have hX := measurable_Xp m
  refine ⟨pm.map (Xp m), (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance, ?_, ?_⟩
  · have hset : MeasurableSet {X : C(ℝ≥0, ℝ) | X 0 = 0 ∧ ∀ t > 0, 0 < X t} := by
      refine (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const).inter ?_
      have h : {X : C(ℝ≥0, ℝ) | ∀ t > 0, 0 < X t} =
          ⋂ n : ℕ, {X : C(ℝ≥0, ℝ) | MapsTo X (Icc ((n : ℝ≥0) + 1)⁻¹ ((n : ℝ≥0) + 1)) (Ioi 0)} := by
        ext X
        simp only [mem_iInter]
        constructor
        · intro h n t ht
          exact h t (lt_of_lt_of_le (inv_pos.2 (by positivity)) ht.1)
        · intro h t ht
          obtain ⟨n, hn⟩ : ∃ n : ℕ, max t t⁻¹ ≤ n := exists_nat_ge _
          exact h n ⟨inv_le_of_inv_le₀ ht (((le_max_right _ _).trans hn).trans le_self_add),
            ((le_max_left _ _).trans hn).trans le_self_add⟩
      show MeasurableSet {X : C(ℝ≥0, ℝ) | ∀ t > 0, 0 < X t}
      rw [h]
      exact MeasurableSet.iInter fun n => (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc isOpen_Ioi).measurableSet
    have h0 : ∀ᵐ X ∂pm.map (Xp m), X 0 = 0 ∧ ∀ t > 0, 0 < X t := by
      rw [ae_map_iff hX.aemeasurable hset]
      filter_upwards [ae_Y_zero m, ae_R_pos m] with ω h1 h2
      exact ⟨by show ‖Y m 0 ω‖ = 0; rw [h1, norm_zero], fun t ht => h2 t ht⟩
    filter_upwards [h0] with X h
    exact ⟨X.continuous, h⟩
  · intro s t ht
    have hsX : ∀ᵐ x ∂(pm.map (Xp m)).map (stp s), 0 ≤ x s := by
      rw [ae_map_iff (measurable_stp s).aemeasurable
        (measurableSet_le measurable_const (ContinuousMap.measurable_eval s)),
        ae_map_iff hX.aemeasurable (show MeasurableSet {x : C(ℝ≥0, ℝ) | 0 ≤ stp s x s} from
          measurableSet_le measurable_const ((ContinuousMap.measurable_eval s).comp (measurable_stp s)))]
      exact ae_of_all _ fun ω => norm_nonneg (Y m (min s s) ω)
    have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht
    have hae : (fun x : C(ℝ≥0, ℝ) => weight (volume.restrict (Ioi 0)) (positiveDriftDensity 1 m t (x s))) =ᵐ[(pm.map (Xp m)).map (stp s)]
        fun x => kern m t (x s) := by
      filter_upwards [hsX] with x hx
      exact weight_eq_kern m hm ht' hx
    have hkm : Measurable fun x : C(ℝ≥0, ℝ) => kern m t (x s) :=
      (measurable_kern m t).comp (ContinuousMap.measurable_eval s)
    refine ⟨(measurable_stp s).aemeasurable, (ContinuousMap.measurable_eval (s + t)).aemeasurable,
      ⟨_, hkm, hae⟩, ?_, fun A B hA hB => ?_⟩
    · filter_upwards [hae, hsX] with x h1 h2
      rw [h1]
      exact kern_prob m ht h2
    · have h1 : (pm.map (Xp m)) {ω | stp s ω ∈ A ∧ ω (s + t) ∈ B} =
          pm {ω | stp s (Xp m ω) ∈ A ∧ R m (s + t) ω ∈ B} := by
        rw [Measure.map_apply hX]
        · rfl
        · exact (measurable_stp s hA).inter (ContinuousMap.measurable_eval (s + t) hB)
      have h2 : ∫⁻ ω in stp s ⁻¹' A, weight (volume.restrict (Ioi 0))
            (positiveDriftDensity 1 m t (stp s ω s)) B ∂(pm.map (Xp m)) =
          ∫⁻ ω in {ω | stp s (Xp m ω) ∈ A}, kern m t (R m s ω) B ∂pm := by
        have h3 : ∀ᵐ ω ∂(pm.map (Xp m)), weight (volume.restrict (Ioi 0))
            (positiveDriftDensity 1 m t (stp s ω s)) B = kern m t (stp s ω s) B := by
          refine (ae_of_ae_map (measurable_stp s).aemeasurable hae).mono fun ω h => ?_
          exact congrArg (fun μ : Measure ℝ => μ B) h
        rw [lintegral_congr_ae (ae_restrict_of_ae h3),
          setLIntegral_map (μ := pm) (g := Xp m) (f := fun a => kern m (t : ℝ) (stp s a s) B)
            (measurable_stp s hA) ((Measure.measurable_coe hB).comp (hkm.comp (measurable_stp s))) hX]
        refine setLIntegral_congr_fun (measurable_stp s |>.comp hX <| hA) fun ω _ => ?_
        show kern m t (R m (min s s) ω) B = _
        rw [min_self]
      exact h1.trans ((markov m s ht hA hB).trans h2.symm)

end IGBlueprint.Lib.N76_4Cone
