import IGBlueprint.Lib.N29_7Marginals

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Real

/-! Node 29.7: the mean of a Gaussian law on plane fields is itself a plane field, measurably
in a parameter. -/
namespace IGBlueprint.Lib.N29_7.Mean
open IGBlueprint IGBlueprint.Lib LQGMetric
open N29_7.Marginals

theorem gaussian_Iio_le (m : ℝ) (v : ℝ≥0) : gaussianReal m v (Iio m) ≤ 2⁻¹ := by
  have h1 : gaussianReal m v (Iio m) = gaussianReal m v (Ioi m) := by
    have e := gaussianReal_map_const_sub (μ := m) (v := v) (2 * m)
    rw [show 2 * m - m = m by ring] at e
    conv_lhs => rw [← e]
    rw [Measure.map_apply (measurable_const_sub _) measurableSet_Iio]
    congr 1
    ext x
    simp only [mem_preimage, mem_Iio, mem_Ioi]
    constructor <;> intro h <;> linarith
  have h2 : gaussianReal m v (Iio m) + gaussianReal m v (Ioi m) ≤ 1 := by
    have hd : Disjoint (Iio m) (Ioi m) :=
      Set.disjoint_left.2 fun x (h : x < m) (h' : m < x) => lt_asymm h h'
    rw [← measure_union hd measurableSet_Ioi]
    exact prob_le_one
  rw [← h1, ← two_mul] at h2
  calc gaussianReal m v (Iio m) = 2⁻¹ * (2 * gaussianReal m v (Iio m)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2⁻¹ * 1 := mul_le_mul_right h2 _
    _ = 2⁻¹ := mul_one _

/-- A pointwise limit of Gaussian variables is Gaussian, and the means converge. -/
theorem gaussian_limit {α : Type} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {X : ℕ → α → ℝ} {Y : α → ℝ} (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hlim : ∀ a, Tendsto (fun n => X n a) atTop (𝓝 (Y a)))
    (m : ℕ → ℝ) (v : ℕ → ℝ≥0) (hG : ∀ n, ν.map (X n) = gaussianReal (m n) (v n)) :
    ∃ μ : ℝ, ∃ w : ℝ≥0, ν.map Y = gaussianReal μ w ∧ Tendsto m atTop (𝓝 μ) := by
  have hYp : IsProbabilityMeasure (ν.map Y) := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have hchar (t : ℝ) : Tendsto (fun n => charFun (gaussianReal (m n) (v n)) t) atTop
      (𝓝 (charFun (ν.map Y) t)) := by
    have e (Z : α → ℝ) (hZ : Measurable Z) : charFun (ν.map Z) t
        = ∫ a, Complex.exp ((t : ℂ) * (Z a : ℂ) * Complex.I) ∂ν := by
      rw [charFun_apply_real, integral_map hZ.aemeasurable]
      exact Continuous.aestronglyMeasurable (by fun_prop)
    have hc : Continuous fun a : ℝ => Complex.exp ((t : ℂ) * (a : ℂ) * Complex.I) := by
      fun_prop
    simp only [← hG, fun n => e (X n) (hX n), e Y hY]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hc.measurable.comp (hX n)).aestronglyMeasurable)
      (integrable_const 1) (fun n => ae_of_all _ fun a => ?_)
      (ae_of_all _ fun a => (hc.tendsto _).comp (hlim a))
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hnorm (n : ℕ) (t : ℝ) : ‖charFun (gaussianReal (m n) (v n)) t‖
      = Real.exp (-((v n : ℝ) * t ^ 2 / 2)) := by
    rw [charFun_gaussianReal, Complex.norm_exp]
    congr 1
    simp [pow_two]
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, t ≠ 0 ∧ (2 : ℝ)⁻¹ < ‖charFun (ν.map Y) t‖ := by
    have h0 : charFun (ν.map Y) 0 = 1 := by
      rw [charFun_zero]; simp
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), (2 : ℝ)⁻¹ < ‖charFun (ν.map Y) t‖ := by
      refine (continuous_charFun.norm.tendsto 0).eventually (eventually_gt_nhds ?_)
      rw [h0, norm_one]; norm_num
    obtain ⟨t, ht, ht0⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
    exact ⟨t, ht0, ht⟩
  set c := ‖charFun (ν.map Y) t‖ with hc
  have hc0 : 0 < c := lt_trans (by norm_num) ht
  have hv : Tendsto (fun n => (v n : ℝ)) atTop (𝓝 (-2 * Real.log c / t ^ 2)) := by
    have h1 := (hchar t).norm
    simp only [hnorm, ← hc] at h1
    have h2 := ((h1.log hc0.ne').const_mul (-2)).div_const (t ^ 2)
    refine h2.congr fun n => ?_
    rw [Real.log_exp]
    field_simp
  obtain ⟨w, hw⟩ : ∃ w : ℝ≥0, Tendsto v atTop (𝓝 w) := by
    refine ⟨(-2 * Real.log c / t ^ 2).toNNReal, ?_⟩
    have := tendsto_real_toNNReal hv
    simpa only [Real.toNNReal_coe] using this
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (2 : ℝ≥0∞)⁻¹ < ν {a | ∀ n ≥ k, |X n a| ≤ (k : ℝ)} := by
    set B : ℕ → Set α := fun k => {a | ∀ n ≥ k, |X n a| ≤ (k : ℝ)} with hB
    have hmono : Monotone B := fun i j hij a ha n hn =>
      (ha n (hij.trans hn)).trans (by exact_mod_cast hij)
    have huniv : ⋃ k, B k = univ := by
      refine eq_univ_of_forall fun a => mem_iUnion.2 ?_
      have h1 : ∀ᶠ n in atTop, |X n a| < |Y a| + 1 :=
        ((hlim a).abs).eventually (eventually_lt_nhds (lt_add_one _))
      obtain ⟨N, hN⟩ := eventually_atTop.1 h1
      obtain ⟨K, hK⟩ := exists_nat_ge (|Y a| + 1)
      refine ⟨max N K, fun n hn => ?_⟩
      exact ((hN n ((le_max_left _ _).trans hn)).le.trans hK).trans
        (by exact_mod_cast le_max_right N K)
    have h1 := tendsto_measure_iUnion_atTop (μ := ν) hmono
    rw [huniv, measure_univ] at h1
    exact (h1.eventually (eventually_gt_nhds (by
      rw [ENNReal.inv_lt_one]; norm_num))).exists
  have hbd : ∀ n ≥ k, m n ∈ Icc (-(k : ℝ)) k := by
    intro n hn
    have h1 : (2 : ℝ≥0∞)⁻¹ < gaussianReal (m n) (v n) (Icc (-(k : ℝ)) k) := by
      rw [← hG, Measure.map_apply (hX n) measurableSet_Icc]
      exact hk.trans_le (measure_mono fun a ha => abs_le.1 (ha n hn))
    constructor
    · by_contra h
      push Not at h
      refine absurd h1 (not_lt.2 ?_)
      have e := gaussianReal_map_const_sub (μ := m n) (v := v n) (2 * m n)
      rw [show 2 * m n - m n = m n by ring] at e
      rw [← e, Measure.map_apply (measurable_const_sub _) measurableSet_Icc]
      refine (measure_mono fun x hx => ?_).trans (gaussian_Iio_le (m n) (v n))
      have hx1 : -(k : ℝ) ≤ 2 * m n - x := hx.1
      exact show x < m n by linarith
    · by_contra h
      push Not at h
      refine absurd h1 (not_lt.2 ?_)
      refine (measure_mono fun x hx => ?_).trans (gaussian_Iio_le (m n) (v n))
      exact lt_of_le_of_lt hx.2 h
  have hlaw (μ : ℝ) (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop)
      (hμ : Tendsto (fun j => m (ns j)) atTop (𝓝 μ)) : ν.map Y = gaussianReal μ w := by
    refine Measure.ext_of_charFun (funext fun s => ?_)
    refine tendsto_nhds_unique ((hchar s).comp hns) ?_
    simp only [Function.comp_def, charFun_gaussianReal]
    refine (Complex.continuous_exp.tendsto _).comp (Tendsto.sub ?_ ?_)
    · exact (((Complex.continuous_ofReal.tendsto _).comp hμ).const_mul _).mul_const _
    · exact (((Complex.continuous_ofReal.tendsto _).comp ((NNReal.continuous_coe.tendsto _).comp
        (hw.comp hns))).mul_const _).div_const _
  have hsub (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop) :
      ∃ μ, ∃ ms : ℕ → ℕ, Tendsto ms atTop atTop ∧
        Tendsto (fun j => m (ns (ms j))) atTop (𝓝 μ) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hns.eventually_ge_atTop k)
    obtain ⟨μ, -, φ, hφ, hμ⟩ := (isCompact_Icc (a := -(k : ℝ)) (b := k)).tendsto_subseq
      (x := fun j => m (ns (j + N))) fun j => hbd _ (hN _ (Nat.le_add_left _ _))
    exact ⟨μ, fun j => φ j + N, tendsto_atTop_mono (fun j => Nat.le_add_right _ _)
      hφ.tendsto_atTop, hμ⟩
  obtain ⟨μ, ms, hms, hμ⟩ := hsub id tendsto_id
  have hμlaw := hlaw μ ms hms hμ
  refine ⟨μ, w, hμlaw, tendsto_of_subseq_tendsto fun ns hns => ?_⟩
  obtain ⟨μ', ms', hms', hμ'⟩ := hsub ns hns
  have h2 := hlaw μ' (fun j => ns (ms' j)) (hns.comp hms') hμ'
  have e : μ' = μ := by
    have := congrArg (fun ρ : Measure ℝ => ∫ x, x ∂ρ) (h2.symm.trans hμlaw)
    simpa only [integral_id_gaussianReal] using this
  exact ⟨ms', e ▸ hμ'⟩

/-- Every plane test is a limit of the countably many basic tests. -/
theorem exists_basic_tendsto (ψ : PlaneTest) : ∃ k, ∃ c : ℕ → CoordJ,
    Tendsto (fun j => basic k (c j)) atTop (𝓝 ψ) := by
  obtain ⟨k, hk1, -⟩ := exists_ballWin ψ.hasCompactSupport.isCompact isOpen_univ
    (subset_univ _)
  set V := ballWin k with hV
  let ψV : Test V := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hk1⟩
  obtain ⟨n, hn⟩ := exists_exhaustK_superset V ψ.hasCompactSupport.isCompact hk1
  let ψK := mkT V ψV hn
  have hψK : iotaK V n ψK = ψV := by ext; rfl
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1
    (show ψK ∈ closure (combSub V n : Set _) by
      rw [(dense_combSub V n).closure_eq]; trivial)
  choose c hc using hs
  refine ⟨k, c, ?_⟩
  have hupψ : up V ψV = ψ := by
    ext z; rw [up_apply]; rfl
  have h1 := (((N2_3R.incl V ⊤).comp (iotaK V n)).continuous.tendsto ψK).comp hlim
  have e1 : ((N2_3R.incl V ⊤).comp (iotaK V n)) ψK = ψ := by
    rw [ContinuousLinearMap.comp_apply, hψK]; exact hupψ
  rw [e1] at h1
  refine h1.congr fun j => ?_
  change N2_3R.incl V ⊤ (iotaK V n (s j)) = up V (LQGMetric.comb V (c j))
  rw [hc j]; rfl

/-- Gaussian laws of the basic pairings. -/
def Basic (ν : Measure PlaneField) : Prop :=
  ∀ k (c : CoordJ), ∃ m : ℝ, ∃ v : ℝ≥0, ν.map (fun y => y (basic k c)) = gaussianReal m v

variable {ν : Measure PlaneField} [IsProbabilityMeasure ν]

theorem all_gaussian (h : Basic ν) (ψ : PlaneTest) :
    ∃ m : ℝ, ∃ v : ℝ≥0, ν.map (fun y => y ψ) = gaussianReal m v := by
  obtain ⟨k, c, hc⟩ := exists_basic_tendsto ψ
  choose m v hmv using fun j => h k (c j)
  obtain ⟨μ, w, hw, -⟩ := gaussian_limit (ν := ν)
    (X := fun j (y : PlaneField) => y (basic k (c j))) (Y := fun y => y ψ)
    (fun j => measurable_distOn_apply _) (measurable_distOn_apply _)
    (fun y => (y.continuous.tendsto ψ).comp hc) m v hmv
  exact ⟨μ, w, hw⟩

theorem integrable_eval (h : Basic ν) (ψ : PlaneTest) : Integrable (fun y => y ψ) ν := by
  obtain ⟨m, v, hmv⟩ := all_gaussian h ψ
  have h1 : Integrable id (ν.map (fun y => y ψ)) := by
    rw [hmv]
    exact (memLp_id_gaussianReal (μ := m) (v := v) 1).integrable le_rfl
  exact h1.comp_measurable (measurable_distOn_apply ψ)

theorem exists_meanField (h : Basic ν) : ∃ M : PlaneField, ∀ ψ : PlaneTest,
    M ψ = ∫ y, y ψ ∂ν := by
  let F : PlaneTest → ℝ := fun ψ => ∫ y, y ψ ∂ν
  have hadd (φ ψ : PlaneTest) : F (φ + ψ) = F φ + F ψ := by
    simp only [F, map_add]
    exact integral_add (integrable_eval h φ) (integrable_eval h ψ)
  have hsmul (r : ℝ) (φ : PlaneTest) : F (r • φ) = r • F φ := by
    simp only [F, map_smul]
    exact integral_smul _ _
  have hcont : ∀ (K : Compacts ℂ) (hK : (K : Set ℂ) ⊆ ((⊤ : Window) : Set ℂ)),
      Continuous (F ∘ TestFunction.ofSupportedIn hK) := by
    intro K hK
    refine continuous_iff_seqContinuous.2 fun s x hs => ?_
    have ht := ((TestFunction.continuous_ofSupportedIn hK).tendsto x).comp hs
    choose m v hmv using fun j => all_gaussian h (TestFunction.ofSupportedIn hK (s j))
    obtain ⟨μ, w, hw, hm⟩ := gaussian_limit (ν := ν)
      (X := fun j (y : PlaneField) => y (TestFunction.ofSupportedIn hK (s j)))
      (Y := fun y => y (TestFunction.ofSupportedIn hK x))
      (fun j => measurable_distOn_apply _) (measurable_distOn_apply _)
      (fun y => (y.continuous.tendsto _).comp ht) m v hmv
    have e1 (j : ℕ) : F (TestFunction.ofSupportedIn hK (s j)) = m j := by
      have h1 := integral_map (μ := ν) (f := fun a : ℝ => a)
        (measurable_distOn_apply (TestFunction.ofSupportedIn hK (s j))).aemeasurable
        aestronglyMeasurable_id
      rw [hmv j, integral_id_gaussianReal] at h1
      exact h1.symm
    have e2 : F (TestFunction.ofSupportedIn hK x) = μ := by
      have h1 := integral_map (μ := ν) (f := fun a : ℝ => a)
        (measurable_distOn_apply (TestFunction.ofSupportedIn hK x)).aemeasurable
        aestronglyMeasurable_id
      rw [hw, integral_id_gaussianReal] at h1
      exact h1.symm
    change Tendsto (fun j => F (TestFunction.ofSupportedIn hK (s j))) atTop
      (𝓝 (F (TestFunction.ofSupportedIn hK x)))
    rw [e2]
    exact hm.congr fun j => (e1 j).symm
  exact ⟨TestFunction.mkCLM ℝ F hadd hsmul hcont, fun _ => rfl⟩

theorem measurable_gaussian_Iic {Γ : Type} [MeasurableSpace Γ] {m : Γ → ℝ} {v : Γ → ℝ≥0}
    (hm : Measurable m) (hv : Measurable v) (q : ℝ) :
    Measurable fun a => gaussianReal (m a) (v a) (Iic q) := by
  have e (a : Γ) : gaussianReal (m a) (v a) (Iic q)
      = gaussianReal 0 1 {x | m a + Real.sqrt (v a) * x ≤ q} := by
    have h1 : (gaussianReal 0 1).map (fun x => Real.sqrt (v a) * x) = gaussianReal 0 (v a) := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      exact NNReal.eq (Real.sq_sqrt (v a).coe_nonneg)
    have h2 : (gaussianReal 0 (v a)).map (fun x => m a + x) = gaussianReal (m a) (v a) := by
      rw [gaussianReal_map_const_add, zero_add]
    rw [← h2, ← h1, Measure.map_map (measurable_const_add _) (measurable_const_mul _),
      Measure.map_apply ((measurable_const_add _).comp (measurable_const_mul _))
        measurableSet_Iic]
    rfl
  simp only [e]
  exact measurable_measure_prodMk_left (ν := gaussianReal 0 1)
    (s := {p : Γ × ℝ | m p.1 + Real.sqrt (v p.1) * p.2 ≤ q})
    (measurableSet_le ((hm.comp measurable_fst).add
      ((Real.continuous_sqrt.measurable.comp
        ((hv.comp measurable_fst).coe_nnreal_real)).mul measurable_snd)) measurable_const)

theorem measurableSet_basic {Γ : Type} [MeasurableSpace Γ] (K : Kernel Γ PlaneField)
    [IsMarkovKernel K] : MeasurableSet {a | Basic (K a)} := by
  let I : Finset (ℚ × ℚ × ℚ) → CoordJ → Γ → ℝ := fun k c a => ∫ y, y (basic k c) ∂K a
  let V : Finset (ℚ × ℚ × ℚ) → CoordJ → Γ → ℝ≥0 := fun k c a =>
    (∫⁻ y, ‖y (basic k c) - I k c a‖ₑ ^ 2 ∂K a).toReal.toNNReal
  have hX (k c) : Measurable fun y : PlaneField => y (basic k c) := measurable_distOn_apply _
  have hI (k c) : Measurable (I k c) :=
    ((hX k c).stronglyMeasurable.integral_kernel (κ := K)).measurable
  have hV (k c) : Measurable (V k c) := by
    refine measurable_real_toNNReal.comp (Measurable.ennreal_toReal ?_)
    exact Measurable.lintegral_kernel_prod_right'
      (κ := K) (f := fun p : Γ × PlaneField => ‖p.2 (basic k c) - I k c p.1‖ₑ ^ 2)
      ((((hX k c).comp measurable_snd).sub ((hI k c).comp measurable_fst)).enorm.pow_const 2)
  have e : {a | Basic (K a)} = ⋂ k, ⋂ c, ⋂ q : ℚ,
      {a | (K a) ((fun y : PlaneField => y (basic k c)) ⁻¹' Iic (q : ℝ))
        = gaussianReal (I k c a) (V k c a) (Iic (q : ℝ))} := by
    ext a
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro h k c q
      obtain ⟨m, v, hmv⟩ := h k c
      have e1 : I k c a = m := by
        have h1 := integral_map (μ := K a) (f := fun t : ℝ => t) (hX k c).aemeasurable
          aestronglyMeasurable_id
        rw [hmv, integral_id_gaussianReal] at h1
        exact h1.symm
      have e2 : V k c a = v := by
        have h1 : Var[fun y : PlaneField => y (basic k c); K a] = v := by
          rw [← variance_id_map (hX k c).aemeasurable, hmv, variance_id_gaussianReal]
        have h2 : Var[fun y : PlaneField => y (basic k c); K a]
            = (∫⁻ y, ‖y (basic k c) - I k c a‖ₑ ^ 2 ∂K a).toReal := rfl
        change (∫⁻ y, ‖y (basic k c) - I k c a‖ₑ ^ 2 ∂K a).toReal.toNNReal = v
        rw [← h2, h1, Real.toNNReal_coe]
      rw [e1, e2, ← hmv, Measure.map_apply (hX k c) measurableSet_Iic]
    · intro h k c
      refine ⟨I k c a, V k c a, ?_⟩
      have := (Measure.isProbabilityMeasure_map_iff (μ := K a) (hX k c).aemeasurable).2 inferInstance
      refine Measure.ext_of_Iic _ _ fun t => ?_
      have hq (q : ℚ) : (K a).map (fun y => y (basic k c)) (Iic (q : ℝ))
          = gaussianReal (I k c a) (V k c a) (Iic (q : ℝ)) := by
        rw [Measure.map_apply (hX k c) measurableSet_Iic]
        exact h k c q
      have hInter (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
          ρ (Iic t) = ⨅ q : {q : ℚ // t < q}, ρ (Iic (q.1 : ℝ)) := by
        have hs : Iic t = ⋂ q : {q : ℚ // t < q}, Iic (q.1 : ℝ) := by
          ext x
          simp only [mem_Iic, mem_iInter]
          constructor
          · exact fun hx q => hx.trans q.2.le
          · intro hx
            by_contra hc
            obtain ⟨q, h1, h2⟩ := exists_rat_btwn (not_le.1 hc)
            exact absurd (hx ⟨q, h1⟩) (not_le.2 h2)
        rw [hs]
        refine Monotone.measure_iInter (s := fun q : {q : ℚ // t < q} => Iic (q.1 : ℝ))
          (fun a b hab => Iic_subset_Iic.2 (by exact_mod_cast hab))
          (fun _ => measurableSet_Iic.nullMeasurableSet) ?_
        obtain ⟨q, hq⟩ := exists_rat_gt t
        exact ⟨⟨q, hq⟩, measure_ne_top _ _⟩
      rw [hInter, hInter (gaussianReal _ _)]
      exact iInf_congr fun q => hq q.1
  rw [e]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun c => MeasurableSet.iInter fun q =>
    measurableSet_eq_fun (Kernel.measurable_coe K ((hX k c) measurableSet_Iic))
      (measurable_gaussian_Iic (hI k c) (hV k c) q)

/-- The means of a kernel of Gaussian field laws form a measurable field. -/
theorem exists_mean_kernel {Γ : Type} [MeasurableSpace Γ] (K : Kernel Γ PlaneField)
    [IsMarkovKernel K] : ∃ M : Γ → PlaneField, Measurable M ∧
      ∀ a, Basic (K a) → ∀ ψ : PlaneTest, M a ψ = ∫ y, y ψ ∂K a := by
  classical
  have h (a : Γ) (ha : Basic (K a)) := exists_meanField ha
  let M : Γ → PlaneField := fun a => if ha : Basic (K a) then (h a ha).choose else 0
  have hM (a : Γ) (ha : Basic (K a)) (ψ : PlaneTest) : M a ψ = ∫ y, y ψ ∂K a := by
    simp only [M, dif_pos ha]
    exact (h a ha).choose_spec ψ
  refine ⟨M, measurable_distOn_iff.2 fun ψ => ?_, hM⟩
  have e : (fun a => M a ψ)
      = {a | Basic (K a)}.indicator fun a => ∫ y, y ψ ∂K a := by
    funext a
    by_cases ha : Basic (K a)
    · rw [indicator_of_mem (by exact ha), hM a ha]
    · rw [indicator_of_notMem (by exact ha)]
      simp only [M, dif_neg ha]
      rfl
  rw [e]
  exact ((measurable_distOn_apply ψ).stronglyMeasurable.integral_kernel
    (κ := K)).measurable.indicator (measurableSet_basic K)

end IGBlueprint.Lib.N29_7.Mean
