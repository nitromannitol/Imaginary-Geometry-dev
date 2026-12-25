import IGBlueprint.Lib.PrintedR4AThin

/-!
# The cuts of a test function away from a set hit slowly

The limit statement: `h φ` minus `h` on the cut of `φ` has a majorant which tends to zero in `L¹`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal ContDiff Distributions
open QuantumZipper InteractingSLE IGBlueprint.PrintedIV LQGMetric
open InteractingSLE.Ito InteractingSLE.Coupling

namespace IGBlueprint.PrintedIV.R4A

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

theorem card_cellBox_le (n : ℕ) (K : Finset (ℤ × ℤ)) (x : ℂ) [DecidablePred fun k => x ∈ cellBox n k] :
    (K.filter fun k => x ∈ cellBox n k).card ≤ 9 := by
  have key : ∀ a : ℝ, (Finset.Icc ⌈a - 1⌉ ⌊a + 1⌋).card ≤ 3 := by
    intro a
    rw [Int.card_Icc]
    have h1 : ((⌊a + 1⌋ : ℤ) : ℝ) ≤ a + 1 := Int.floor_le _
    have h2 : a - 1 ≤ ((⌈a - 1⌉ : ℤ) : ℝ) := Int.le_ceil _
    have h3 : ((⌊a + 1⌋ : ℤ) : ℝ) - ((⌈a - 1⌉ : ℤ) : ℝ) ≤ 2 := by linarith
    have h4 : ⌊a + 1⌋ - ⌈a - 1⌉ ≤ 2 := by exact_mod_cast h3
    omega
  have hsub : (K.filter fun k => x ∈ cellBox n k)
      ⊆ Finset.Icc ⌈2 ^ n * x.re - 1⌉ ⌊2 ^ n * x.re + 1⌋ ×ˢ
        Finset.Icc ⌈2 ^ n * x.im - 1⌉ ⌊2 ^ n * x.im + 1⌋ := by
    intro k hk
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hk).2
    rw [abs_le] at h1 h2
    simp only [Finset.mem_product, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product]
  exact Nat.mul_le_mul (key _) (key _)

theorem measurableSet_cellBox (n : ℕ) (k : ℤ × ℤ) : MeasurableSet (cellBox n k) :=
  (isClosed_cellBox n k).measurableSet

theorem isCompact_cellBox (n : ℕ) (k : ℤ × ℤ) : IsCompact (cellBox n k) := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_cellBox n k) ?_
  rcases (cellBox n k).eq_empty_or_nonempty with h | ⟨y, hy⟩
  · rw [h]
    exact Bornology.isBounded_empty
  exact (Metric.isBounded_closedBall (x := y) (r := 4 * (2 ^ n)⁻¹)).subset fun x hx =>
    dist_le_of_mem_cellBox hx hy

/-- A square contains a disk of the same side. -/
theorem le_volume_cellBox (n : ℕ) (k : ℤ × ℤ) :
    3 * ((2 ^ n : ℝ)⁻¹) ^ 2 ≤ volume.real (cellBox n k) := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  set c : ℂ := ⟨k.1 * (2 ^ n)⁻¹, k.2 * (2 ^ n)⁻¹⟩ with hc
  have hsub : Metric.closedBall c (2 ^ n)⁻¹ ⊆ cellBox n k := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have key : ∀ a : ℝ, ∀ j : ℤ, |a - j * (2 ^ n)⁻¹| ≤ (2 ^ n)⁻¹ → |2 ^ n * a - j| ≤ 1 := by
      intro a j h
      have e : (2 : ℝ) ^ n * a - j = 2 ^ n * (a - j * (2 ^ n)⁻¹) := by
        field_simp
      rw [e, abs_mul, abs_of_pos h2]
      calc 2 ^ n * |a - j * (2 ^ n)⁻¹| ≤ 2 ^ n * (2 ^ n : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left h h2.le
        _ = 1 := mul_inv_cancel₀ h2.ne'
    refine ⟨key _ _ ?_, key _ _ ?_⟩
    · have := (Complex.abs_re_le_norm (x - c)).trans hx
      rwa [Complex.sub_re] at this
    · have := (Complex.abs_im_le_norm (x - c)).trans hx
      rwa [Complex.sub_im] at this
  refine le_trans ?_ (measureReal_mono hsub (isCompact_cellBox n k).measure_lt_top.ne)
  have hv : volume.real (Metric.closedBall c (2 ^ n)⁻¹) = π * ((2 ^ n : ℝ)⁻¹) ^ 2 := by
    rw [measureReal_def, Complex.volume_closedBall]
    simp [ENNReal.toReal_ofReal (inv_pos.2 h2).le, mul_comm]
  rw [hv]
  exact mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg _)

/-- The second moment of the field on one cell. -/
theorem exists_cell_moment [IsProbabilityMeasure P] {h : Ω → DistOn upperHalfPlaneOpens}
    {u0 : ℂ → ℝ} (hu : ContinuousOn u0 H)
    (hX : IsZBGFFProcess upperHalfPlaneOpens (fun φ o => h o φ - ∫ y, u0 y * φ y) P)
    (φ : TestOn upperHalfPlaneOpens) {N : ℕ} (hN : ∀ x ∈ tsupport φ, ‖x‖ ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ k ∈ cellsOf φ n N,
      MemLp (fun o => h o (cutOn φ n {k})) 2 P ∧
      ∫ o, (h o (cutOn φ n {k})) ^ 2 ∂P ≤ C * ((2 ^ n : ℝ)⁻¹) ^ 4 * (n + 1) := by
  have hsupp : IsCompact (tsupport φ) := φ.hasCompactSupport
  have hsuppH : tsupport φ ⊆ H := φ.tsupport_subset
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  obtain ⟨B, hB⟩ := hsupp.exists_bound_of_continuousOn (hu.mono hsuppH)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set R : ℝ := N + 2 with hR
  have hR2 : (2 : ℝ) ≤ R := by
    rw [hR]
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    linarith
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hC0 := logBallConst_nonneg
  have hπ := Real.pi_pos.le
  set C1 : ℝ := 2 * (M ^ 2 * (π * 16) * (16 * (π * (Real.log R + 1) + logBallConst)))
    + 2 * (|B| * M * (π * 16)) ^ 2 with hC1
  refine ⟨C1, by positivity, fun n hn k hk => ?_⟩
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  set a : ℝ := (2 ^ n)⁻¹ with ha
  have ha0 : 0 < a := inv_pos.2 h2
  have ha1 : a ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  set χ := cutOn φ n {k} with hχ
  set S := cellBox n k ∩ tsupport φ with hS
  have hSc : IsCompact S := (isCompact_cellBox n k).inter hsupp
  classical
  obtain ⟨y0, hy0⟩ : S.Nonempty := (Finset.mem_filter.1 hk).2
  have hχe : ∀ y, χ y = φ y * cellFn n k y := by
    intro y
    rw [hχ, cutOn_apply, Finset.sum_singleton]
  have hχM : ∀ y, |χ y| ≤ M := by
    intro y
    rw [hχe, abs_mul, abs_of_nonneg (cellFn_nonneg _ _ _)]
    calc |φ y| * cellFn n k y ≤ M * 1 :=
          mul_le_mul (hM y) (cellFn_le_one _ _ _) (cellFn_nonneg _ _ _) hM0
      _ = M := mul_one M
  have hχS : ∀ y, χ y ≠ 0 → y ∈ S := by
    intro y hy
    rw [hχe] at hy
    exact ⟨mem_cellBox_of_ne (right_ne_zero_of_mul hy),
      subset_tsupport _ (left_ne_zero_of_mul hy)⟩
  have hvol : volume.real S ≤ π * 16 * a ^ 2 := by
    have hsub : S ⊆ Metric.closedBall y0 (4 * a) := fun x hx =>
      dist_le_of_mem_cellBox hx.1 hy0.1
    refine (measureReal_mono hsub measure_closedBall_lt_top.ne).trans_eq ?_
    rw [measureReal_def, Complex.volume_closedBall]
    simp [ENNReal.toReal_ofReal ha0.le]
    ring
  -- the energy
  have hρR : 4 * a ≤ 2 * R := by linarith
  have hE := loewnerGreenEnergy_zero_le (χ := χ) (S := S) (M := M) (ρ := 4 * a) (R := R) hSc hχM
    hχS (fun y hy => hsuppH hy.2) (fun y hy => (hN y hy.2).trans (by rw [hR]; linarith))
    (fun y hy z hz => dist_le_of_mem_cellBox hy.1 hz.1) (by positivity) hρR
  have hlog : Real.log (2 * R / (4 * a)) ≤ (Real.log R + 1) * (n + 1) := by
    have e : 2 * R / (4 * a) = (R / 2) * 2 ^ n := by
      rw [ha]
      field_simp
      ring
    rw [e, Real.log_mul (by positivity) h2.ne', Real.log_pow,
      Real.log_div (by linarith) two_ne_zero]
    have h1 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans_eq (by norm_num)
    have h3 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have h4 : (n : ℝ) * Real.log 2 ≤ n * 1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    have h5 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith
  have hn1 : (1 : ℝ) ≤ n + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hE' : loewnerGreenEnergy (rpath (0 : ℝ≥0 → ℝ)) (0 : ℝ≥0) χ
      ≤ (M ^ 2 * (π * 16) * (16 * (π * (Real.log R + 1) + logBallConst))) * a ^ 4 * (n + 1) := by
    refine hE.trans ?_
    have hin : π * Real.log (2 * R / (4 * a)) + logBallConst
        ≤ (π * (Real.log R + 1) + logBallConst) * (n + 1) := by
      have h6 := mul_le_mul_of_nonneg_left hlog hπ
      have h7 := mul_le_mul_of_nonneg_left hn1 hC0
      nlinarith
    have h0 : 0 ≤ π * Real.log (2 * R / (4 * a)) + logBallConst := by
      have : 0 ≤ Real.log (2 * R / (4 * a)) :=
        Real.log_nonneg ((one_le_div (by positivity)).2 hρR)
      positivity
    calc M ^ 2 * volume.real S * ((4 * a) ^ 2 * (π * Real.log (2 * R / (4 * a)) + logBallConst))
        ≤ M ^ 2 * (π * 16 * a ^ 2) * ((4 * a) ^ 2 *
            ((π * (Real.log R + 1) + logBallConst) * (n + 1))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hvol (sq_nonneg _))
            (mul_le_mul_of_nonneg_left hin (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) h0) (by positivity)
      _ = _ := by ring
  -- the mean
  set mχ : ℝ := ∫ y, u0 y * χ y with hmχ
  have hmean : |mχ| ≤ |B| * M * (π * 16) * a ^ 2 := by
    have e : mχ = ∫ y in S, u0 y * χ y := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro y hy
      have : χ y = 0 := by
        by_contra h
        exact hy (hχS y h)
      rw [this, mul_zero]
    rw [e, ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := |B| * M) hSc.measure_lt_top
      fun y hy => ?_).trans ?_
    · rw [norm_mul, Real.norm_eq_abs (χ y)]
      exact mul_le_mul ((hB y hy.2).trans (le_abs_self _)) (hχM y) (abs_nonneg _) (abs_nonneg _)
    · calc |B| * M * volume.real S ≤ |B| * M * (π * 16 * a ^ 2) :=
            mul_le_mul_of_nonneg_left hvol (mul_nonneg (abs_nonneg _) hM0)
        _ = _ := by ring
  -- the second moment
  obtain ⟨hL2, hsq⟩ := integral_sq_zbgff hX χ
  have ef : (fun o => h o χ) = fun o => (h o χ - mχ) + mχ := by
    funext o
    ring
  have hL2' : MemLp (fun o => h o χ) 2 P := by
    rw [ef]
    exact hL2.add (memLp_const _)
  refine ⟨hL2', ?_⟩
  have hle : ∫ o, (h o χ) ^ 2 ∂P ≤ ∫ o, (2 * (h o χ - mχ) ^ 2 + 2 * mχ ^ 2) ∂P := by
    refine integral_mono hL2'.integrable_sq ((hL2.integrable_sq.const_mul 2).add
      (integrable_const _)) fun o => ?_
    nlinarith [sq_nonneg (h o χ - mχ - mχ)]
  rw [integral_add (hL2.integrable_sq.const_mul 2) (integrable_const _), integral_const_mul,
    hsq, integral_const] at hle
  simp only [probReal_univ, one_smul] at hle
  have hm2 : mχ ^ 2 ≤ (|B| * M * (π * 16)) ^ 2 * a ^ 4 * (n + 1) := by
    have h8 : mχ ^ 2 ≤ (|B| * M * (π * 16) * a ^ 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hmean 2
    refine h8.trans ?_
    have e : (|B| * M * (π * 16) * a ^ 2) ^ 2 = (|B| * M * (π * 16)) ^ 2 * a ^ 4 * 1 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hn1 (by positivity)
  refine hle.trans ?_
  have e : C1 * a ^ 4 * (n + 1)
      = 2 * ((M ^ 2 * (π * 16) * (16 * (π * (Real.log R + 1) + logBallConst))) * a ^ 4 * (n + 1))
        + 2 * ((|B| * M * (π * 16)) ^ 2 * a ^ 4 * (n + 1)) := by
    rw [hC1]
    ring
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left hE' two_pos.le)
    (mul_le_mul_of_nonneg_left hm2 two_pos.le)

/-- **A set which is hit slowly carries none of the field.** -/
theorem exists_cut_majorant [IsProbabilityMeasure P] {h : Ω → DistOn upperHalfPlaneOpens}
    {u0 : ℂ → ℝ} (hu : ContinuousOn u0 H)
    (hX : IsZBGFFProcess upperHalfPlaneOpens (fun φ o => h o φ - ∫ y, u0 y * φ y) P)
    (φ : TestOn upperHalfPlaneOpens) {A : Ω → Set ℂ} {N : ℕ} (hN : ∀ x ∈ tsupport φ, ‖x‖ ≤ N)
    {V : Set ℂ} (hV : IsCompact V) {δ : ℝ} (hδ : 0 < δ)
    (hVt : Metric.cthickening δ (tsupport φ) ⊆ V)
    {p : ℕ → ℂ → ℝ} (hpm : ∀ n, Measurable (p n))
    (hp : ∀ n, ∀ x ∈ V, P.real {o | ∃ a ∈ A o, dist x a ≤ 5 * (2 ^ n)⁻¹} ≤ p n x)
    (hp0 : ∀ᵐ x, x ∈ V → Tendsto (fun n : ℕ => (n + 1) * p n x) atTop (𝓝 0))
    {Bd : ℂ → ℝ} (hBd : IntegrableOn Bd V) (hpB : ∀ n : ℕ, ∀ x ∈ V, (n + 1) * p n x ≤ Bd x) :
    ∃ g : ℕ → Ω → ℝ, (∀ n, Integrable (g n) P) ∧
      (∀ n o, |h o φ - h o (cutOn φ n (goodCells A φ n N o))| ≤ g n o) ∧
      Tendsto (fun n => ∫ o, g n o ∂P) atTop (𝓝 0) := by
  have hmh : ∀ χ : TestOn upperHalfPlaneOpens, Measurable fun o => h o χ := by
    intro χ
    have := (hX.measurable χ).add_const (∫ y, u0 y * χ y)
    simpa using this
  have hih : ∀ χ : TestOn upperHalfPlaneOpens, Integrable (fun o => h o χ) P := by
    intro χ
    have := (integral_sq_zbgff hX χ).1.integrable one_le_two
    have h2 := this.add (integrable_const (∫ y, u0 y * χ y))
    refine h2.congr (Eventually.of_forall fun o => ?_)
    simp
  set M : ℕ → ℤ × ℤ → Set Ω := fun n k => toMeasurable P (badCell A φ n k) with hMdef
  set g : ℕ → Ω → ℝ := fun n o => ∑ k ∈ cellsOf φ n N,
    (M n k).indicator (fun o => |h o (cutOn φ n {k})|) o with hg
  have hgi : ∀ n k, Integrable ((M n k).indicator fun o => |h o (cutOn φ n {k})|) P :=
    fun n k => (hih _).abs.indicator (measurableSet_toMeasurable _ _)
  refine ⟨g, fun n => integrable_finsetSum _ fun k _ => hgi n k, fun n o => ?_, ?_⟩
  · rw [apply_sub_cutOn_good (h o) o hN]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    by_cases hk : o ∈ badCell A φ n k
    · rw [indicator_of_mem hk, indicator_of_mem (subset_toMeasurable _ _ hk)]
    · rw [indicator_of_notMem hk, abs_zero]
      exact indicator_nonneg (fun _ _ => abs_nonneg _) _
  obtain ⟨C, hC, hmom⟩ := exists_cell_moment hu hX φ hN
  set f : ℕ → ℂ → ℝ := fun n x => Real.sqrt ((n + 1) * p n x) with hf
  have hfB : ∀ n, ∀ x ∈ V, ‖f n x‖ ≤ (1 + Bd x) / 2 := by
    intro n x hx
    have h0 : 0 ≤ (n + 1 : ℝ) * p n x :=
      mul_nonneg (by positivity) (measureReal_nonneg.trans (hp n x hx))
    have h1 : f n x ≤ Real.sqrt (Bd x) := Real.sqrt_le_sqrt (hpB n x hx)
    have h2 := Real.sq_sqrt (h0.trans (hpB n x hx))
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [sq_nonneg (Real.sqrt (Bd x) - 1)]
  have hdom : IntegrableOn (fun x => (1 + Bd x) / 2) V :=
    ((integrableOn_const hV.measure_lt_top.ne).add hBd).div_const 2
  have hfm : ∀ n, Measurable (f n) := fun n => ((hpm n).const_mul _).sqrt
  have hfi : ∀ n, IntegrableOn (f n) V := fun n =>
    Integrable.mono' hdom (hfm n).aestronglyMeasurable
      ((ae_restrict_iff' hV.measurableSet).2 (Eventually.of_forall (hfB n)))
  have hfl : Tendsto (fun n => ∫ x in V, f n x) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := volume.restrict V)
      (F := f) (f := fun _ => (0 : ℝ)) (fun x => (1 + Bd x) / 2)
      (fun n => (hfm n).aestronglyMeasurable) hdom
      (fun n => (ae_restrict_iff' hV.measurableSet).2 (Eventually.of_forall (hfB n))) ?_
    · simpa using this
    refine (ae_restrict_iff' hV.measurableSet).2 ?_
    filter_upwards [hp0] with x hx hxV
    have := (hx hxV).sqrt
    rwa [Real.sqrt_zero] at this
  have hbound : ∀ᶠ n : ℕ in atTop, ∫ o, g n o ∂P
      ≤ Real.sqrt C * 3 * ∫ x in V, f n x := by
    have hsmall : ∀ᶠ n : ℕ in atTop, 4 * ((2 ^ n : ℝ))⁻¹ ≤ δ := by
      have h1 : Tendsto (fun n : ℕ => 4 * ((2 ^ n : ℝ))⁻¹) atTop (𝓝 (4 * 0)) :=
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_mul 4
      rw [mul_zero] at h1
      exact h1.eventually_le_const hδ
    filter_upwards [hsmall, eventually_ge_atTop 2] with n hn hn2
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    set a : ℝ := (2 ^ n)⁻¹ with ha
    have ha0 : 0 < a := inv_pos.2 h2
    have hcell : ∀ k ∈ cellsOf φ n N, cellBox n k ⊆ V := by
      intro k hk x hx
      classical
      obtain ⟨y, hy⟩ := (Finset.mem_filter.1 hk).2
      refine hVt (Metric.mem_cthickening_of_dist_le x y δ _ hy.2 ?_)
      exact (dist_le_of_mem_cellBox hx hy.1).trans hn
    have hterm : ∀ k ∈ cellsOf φ n N,
        ∫ o, (M n k).indicator (fun o => |h o (cutOn φ n {k})|) o ∂P
          ≤ Real.sqrt C / 3 * ∫ x in cellBox n k, f n x := by
      intro k hk
      obtain ⟨hL2, hsq⟩ := hmom n hn2 k hk
      set q : ℝ := P.real (badCell A φ n k) with hq
      have hCS : ∫ o, (M n k).indicator (fun o => |h o (cutOn φ n {k})|) o ∂P
          ≤ Real.sqrt q * Real.sqrt (∫ o, (h o (cutOn φ n {k})) ^ 2 ∂P) := by
        have e : (fun o => (M n k).indicator (fun o => |h o (cutOn φ n {k})|) o)
            = fun o => (M n k).indicator (fun _ => (1 : ℝ)) o * |h o (cutOn φ n {k})| := by
          funext o
          by_cases ho : o ∈ M n k
          · rw [indicator_of_mem ho, indicator_of_mem ho, one_mul]
          · rw [indicator_of_notMem ho, indicator_of_notMem ho, zero_mul]
        rw [e]
        have h1 : MemLp ((M n k).indicator fun _ => (1 : ℝ)) (ENNReal.ofReal 2) P :=
          (memLp_const 1).indicator (measurableSet_toMeasurable _ _)
        have h3 : MemLp (fun o => |h o (cutOn φ n {k})|) (ENNReal.ofReal 2) P := by
          rw [ENNReal.ofReal_ofNat]
          exact hL2.abs
        refine (integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
          (Eventually.of_forall fun o => indicator_nonneg (fun _ _ => zero_le_one) _)
          (Eventually.of_forall fun o => abs_nonneg _) h1 h3).trans_eq ?_
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
        congr 2
        · have e1 : (fun o => (M n k).indicator (fun _ => (1 : ℝ)) o ^ (2 : ℝ))
              = (M n k).indicator fun _ => (1 : ℝ) := by
            funext o
            by_cases ho : o ∈ M n k
            · rw [indicator_of_mem ho, Real.one_rpow]
            · rw [indicator_of_notMem ho, Real.zero_rpow two_ne_zero]
          rw [e1, integral_indicator_const _ (measurableSet_toMeasurable _ _), smul_eq_mul,
            mul_one, hq, measureReal_def, measureReal_def, measure_toMeasurable]
        · simp only [Real.rpow_two, sq_abs]
      have hq0 : 0 ≤ q := measureReal_nonneg
      have hlow : ∀ x ∈ cellBox n k, Real.sqrt ((n + 1) * q) ≤ f n x := by
        intro x hx
        refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity))
        refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (hp n x (hcell k hk hx))
        rintro o ⟨y, hy, b, hb, hyb⟩
        refine ⟨b, hb, ?_⟩
        have h1 := dist_le_of_mem_cellBox hx hy.1
        have h3 := dist_triangle x y b
        linarith
      have hint : Real.sqrt ((n + 1) * q) * (3 * a ^ 2) ≤ ∫ x in cellBox n k, f n x := by
        refine le_trans (mul_le_mul_of_nonneg_left (le_volume_cellBox n k)
          (Real.sqrt_nonneg _)) ?_
        rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
        exact setIntegral_mono_on (integrableOn_const (isCompact_cellBox n k).measure_lt_top.ne)
          ((hfi n).mono_set (hcell k hk)) (measurableSet_cellBox n k) hlow
      have hsqC : Real.sqrt (∫ o, (h o (cutOn φ n {k})) ^ 2 ∂P)
          ≤ Real.sqrt C * a ^ 2 * Real.sqrt (n + 1) := by
        refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
        rw [Real.sqrt_mul (mul_nonneg hC (pow_nonneg ha0.le 4)), Real.sqrt_mul hC]
        have e : a ^ 4 = (a ^ 2) ^ 2 := by ring
        rw [e, Real.sqrt_sq (sq_nonneg _)]
      refine hCS.trans ?_
      have h4 : Real.sqrt q * (Real.sqrt C * a ^ 2 * Real.sqrt (n + 1))
          = Real.sqrt C / 3 * (Real.sqrt ((n + 1) * q) * (3 * a ^ 2)) := by
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ n + 1)]
        ring
      refine (mul_le_mul_of_nonneg_left hsqC (Real.sqrt_nonneg _)).trans ?_
      rw [h4]
      exact mul_le_mul_of_nonneg_left hint (by positivity)
    have hsum : ∑ k ∈ cellsOf φ n N, ∫ x in cellBox n k, f n x ≤ 9 * ∫ x in V, f n x := by
      have e : ∀ k ∈ cellsOf φ n N, ∫ x in cellBox n k, f n x
          = ∫ x in V, (cellBox n k).indicator (f n) x := by
        intro k hk
        rw [setIntegral_indicator (measurableSet_cellBox n k),
          inter_eq_self_of_subset_right (hcell k hk)]
      rw [Finset.sum_congr rfl e,
        ← integral_finsetSum _ (fun k _ => (hfi n).indicator (measurableSet_cellBox n k)),
        ← integral_const_mul]
      refine integral_mono
        (integrable_finsetSum _ fun k _ => (hfi n).indicator (measurableSet_cellBox n k))
        ((hfi n).const_mul 9) fun x => ?_
      classical
      have h1 : ∑ k ∈ cellsOf φ n N, (cellBox n k).indicator (f n) x
          = ((cellsOf φ n N).filter fun k => x ∈ cellBox n k).card • f n x := by
        rw [← Finset.sum_const, Finset.sum_filter]
        exact Finset.sum_congr rfl fun k _ => by
          rw [indicator_apply]
      dsimp only
      rw [h1, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_cellBox_le n _ x)
        (Real.sqrt_nonneg _)
    calc ∫ o, g n o ∂P
        = ∑ k ∈ cellsOf φ n N,
            ∫ o, (M n k).indicator (fun o => |h o (cutOn φ n {k})|) o ∂P :=
          integral_finsetSum _ fun k _ => hgi n k
      _ ≤ ∑ k ∈ cellsOf φ n N, Real.sqrt C / 3 * ∫ x in cellBox n k, f n x :=
          Finset.sum_le_sum hterm
      _ = Real.sqrt C / 3 * ∑ k ∈ cellsOf φ n N, ∫ x in cellBox n k, f n x :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.sqrt C / 3 * (9 * ∫ x in V, f n x) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = Real.sqrt C * 3 * ∫ x in V, f n x := by ring
  have hlim := hfl.const_mul (Real.sqrt C * 3)
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun o => ?_) hbound hlim
  exact Finset.sum_nonneg fun k _ => indicator_nonneg (fun _ _ => abs_nonneg _) _

end IGBlueprint.PrintedIV.R4A
