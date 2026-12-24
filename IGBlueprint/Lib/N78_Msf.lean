import IGBlueprint.Lib.N78_MsfHil
import IGBlueprint.Lib.N78_MsfGau
import IGBlueprint.Lib.N78_MseAna

/-!
# Node 78.1, the Markov step: `FluctStep`

`fluctStep`: averages of `h - T` over balls read from the record and an independent variable have bounded second moments and weak limit `0`.
Given the record and the independent variable the balls are fixed and `h - T` is a centred Gaussian field with the Green covariance.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Msf

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Mse
open IGBlueprint.Lib.N43_5Fin (Kern)

/-- An integral over the joint law, first over the fibre. -/
theorem int_fib {A B Ξ : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q] {R : Ξ → A} {η : Ξ → B}
    (hR : Measurable R) (hη : Measurable η) {K : Kernel A B} [IsMarkovKernel K] (hK : Q.map (fun x => (R x, η x)) = (Q.map R) ⊗ₘ K) {f : A × B → ℝ}
    (hf : Measurable f) (hi : Integrable (fun x => f (R x, η x)) Q) : ∫ x, f (R x, η x) ∂Q = ∫ x, ∫ g, f (R x, g) ∂K (R x) ∂Q := by
  have hpQ : IsProbabilityMeasure (Q.map R) := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  have hm := (hR.prodMk hη).aemeasurable (μ := Q)
  have hi' : Integrable f ((Q.map R) ⊗ₘ K) := by
    rw [← hK]
    exact (integrable_map_measure hf.aestronglyMeasurable hm).2 hi
  have h1 : ∫ x, f (R x, η x) ∂Q = ∫ z, f z ∂Q.map fun x => (R x, η x) := (integral_map hm hf.aestronglyMeasurable).symm
  rw [h1, hK, Measure.integral_compProd hi']
  exact integral_map hR.aemeasurable (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).aestronglyMeasurable

/-- **`FluctStep`.** -/
theorem fluctStep : FluctStep := by
  intro q w hq Y _ F S T hF k Ω Ξ _ _ W Q _ _ η ξ hη hξ hmap y r B C hC my mr mB hB hcov K
  have hP : IsProbabilityMeasure (w.field q) := (N78_Mco.gff_word q w).1
  obtain ⟨τ, mτ, hτ⟩ := N78_Mco.exists_factor hF k.green.1 k.green.2.1
  obtain ⟨κ₀, hκ₀, hj, hch⟩ := exists_kernel hF k
  let R : Ξ → Y × Ω := fun x => (F (η x), ξ x)
  have mR : Measurable R := (hF.comp hη).prodMk hξ
  let κ : Kernel (Y × Ω) HField := κ₀.comap Prod.fst measurable_fst
  have hκ : IsMarkovKernel κ := by infer_instance
  have hJ : Q.map (fun x => (R x, η x)) = (Q.map R) ⊗ₘ κ := joint_law hF hη hξ hmap κ₀ hj
  -- the first coordinate has the law of the field
  have hQη : Q.map η = w.field q := by
    have h1 : Q.map η = (Q.map fun x => (η x, ξ x)).map Prod.fst := (Measure.map_map measurable_fst (hη.prodMk hξ)).symm
    rw [h1, hmap, Measure.map_fst_prod, measure_univ, one_smul]
  have pull : ∀ {p : HField → Prop}, (∀ᵐ h ∂w.field q, p h) → ∀ᵐ x ∂Q, p (η x) := fun {p} h => by
    rw [← hQη] at h
    exact ae_of_ae_map hη.aemeasurable h
  -- the functions on record, variable and field
  let f : ℕ → (Y × Ω) × HField → ℝ := fun n z =>
    {z : (Y × Ω) × HField | z.1 ∈ B n}.indicator (fun z => (z.2 - τ z.1.1) (tst (y n z.1) (r n z.1))) z
  have mf : ∀ n, Measurable (f n) := fun n => by
    refine Measurable.indicator ?_ (measurable_fst (mB n))
    have m1 : Measurable fun z : (Y × Ω) × HField => z.2 (tst (y n z.1) (r n z.1)) :=
      meas_tst measurable_snd ((my n).comp measurable_fst) ((mr n).comp measurable_fst)
    have m2 : Measurable fun z : (Y × Ω) × HField => τ z.1.1 (tst (y n z.1) (r n z.1)) :=
      meas_tst (mτ.comp (measurable_fst.comp measurable_fst)) ((my n).comp measurable_fst) ((mr n).comp measurable_fst)
    exact m1.sub m2
  have hKf : ∀ᵐ x ∂Q, ∀ n, K n x = f n (R x, η x) := by
    filter_upwards [pull hτ] with x hx n
    show indicator _ _ _ = indicator _ _ _
    by_cases h : R x ∈ B n
    · rw [indicator_of_mem (show x ∈ {x | (F (η x), ξ x) ∈ B n} from h), indicator_of_mem (show (R x, η x) ∈ {z : (Y × Ω) × HField | z.1 ∈ B n} from h), hx]
    · rw [indicator_of_notMem (show x ∉ {x | (F (η x), ξ x) ∈ B n} from h),
        indicator_of_notMem (show (R x, η x) ∉ {z : (Y × Ω) × HField | z.1 ∈ B n} from h)]
  -- the values in a fibre
  let φ : ℕ → Ξ → HTest := fun n x => tst (y n (R x)) (r n (R x))
  have good : ∀ᵐ x ∂Q, IsOpen (H \ S (F (η x))) ∧
      ∀ ψ : HTest, ∫ g : HField, cis (g ψ) ∂κ (R x) = charGaussian (τ (F (η x)) ψ) (greenCov (H \ S (F (η x))) ψ ψ) := by
    filter_upwards [pull hτ, pull k.isOpen, pull hch] with x a b c
    refine ⟨b, fun ψ => ?_⟩
    rw [← a]
    exact c ψ
  have fin : ∀ n x g, R x ∈ B n → f n (R x, g) = (g - τ (F (η x))) (φ n x) := fun n x g h =>
    indicator_of_mem (show (R x, g) ∈ {z : (Y × Ω) × HField | z.1 ∈ B n} from h) _
  have fout : ∀ n x g, R x ∉ B n → f n (R x, g) = 0 := fun n x g h =>
    indicator_of_notMem (show (R x, g) ∉ {z : (Y × Ω) × HField | z.1 ∈ B n} from h) _
  have fmem : ∀ᵐ x ∂Q, ∀ n, MemLp (fun g => f n (R x, g)) 2 (κ (R x)) := good.mono fun x h n => by
    by_cases hx : R x ∈ B n
    · simp only [fin n x _ hx]
      exact mem_fib h.1 sdiff_subset h.2 _
    · simp only [fout n x _ hx]
      exact MemLp.zero'
  have fsq : ∀ᵐ x ∂Q, ∀ n, ∫ g, f n (R x, g) ^ 2 ∂κ (R x) ≤ C := by
    filter_upwards [good, hB] with x h hb n
    by_cases hx : R x ∈ B n
    · simp only [fin n x _ hx]
      rw [sq_fib h.1 sdiff_subset h.2]
      exact (hb n hx).2.2
    · simp only [fout n x _ hx]
      simpa using hC
  -- the second moments
  have hsq : ∀ n, ∫⁻ x, ENNReal.ofReal (f n (R x, η x) ^ 2) ∂Q ≤ ENNReal.ofReal C := fun n => by
    have mg : Measurable fun z => ENNReal.ofReal (f n z ^ 2) := ((mf n).pow_const 2).ennreal_ofReal
    have hpQ : IsProbabilityMeasure (Q.map R) := (Measure.isProbabilityMeasure_map_iff mR.aemeasurable).2 inferInstance
    have e : ∫⁻ x, ENNReal.ofReal (f n (R x, η x) ^ 2) ∂Q = ∫⁻ x, ∫⁻ g, ENNReal.ofReal (f n (R x, g) ^ 2) ∂κ (R x) ∂Q := by
      rw [← lintegral_map mg (mR.prodMk hη), hJ, Measure.lintegral_compProd mg,
        lintegral_map (mg.lintegral_kernel_prod_right' (κ := κ)) mR]
    rw [e]
    refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal C) ?_).trans_eq (by simp)
    filter_upwards [fmem, fsq] with x a b
    rw [← ofReal_integral_eq_lintegral_ofReal (a n).integrable_sq (.of_forall fun g => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (b n)
  have hfm : ∀ n, MemLp (fun x => f n (R x, η x)) 2 Q := fun n => by
    have m : Measurable fun x => f n (R x, η x) := (mf n).comp (mR.prodMk hη)
    refine (memLp_two_iff_integrable_sq m.aestronglyMeasurable).2 ⟨(m.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => sq_nonneg _)]
    exact (hsq n).trans_lt ENNReal.ofReal_lt_top
  have hfC : ∀ n, ∫ x, f n (R x, η x) ^ 2 ∂Q ≤ C := fun n => by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => sq_nonneg _) (hfm n).integrable_sq.1]
    exact ENNReal.toReal_le_of_le_ofReal hC (hsq n)
  -- the products
  have hpr : ∀ i, Tendsto (fun n => ∫ x, f i (R x, η x) * f n (R x, η x) ∂Q) atTop (𝓝 0) := fun i => by
    have e : ∀ n, ∫ x, f i (R x, η x) * f n (R x, η x) ∂Q = ∫ x, ∫ g, f i (R x, g) * f n (R x, g) ∂κ (R x) ∂Q := fun n =>
      int_fib mR hη hJ (f := fun z => f i z * f n z) ((mf i).mul (mf n)) ((hfm i).integrable_mul (hfm n))
    simp only [e]
    have h0 : ∫ _x : Ξ, (0 : ℝ) ∂Q = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
    · exact ((((mf i).mul (mf n)).stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).comp_measurable mR).aestronglyMeasurable
    · filter_upwards [fmem, fsq] with x a b
      have i1 := (a i).integrable_sq
      have i2 := (a n).integrable_sq
      have h1 : ∫ g, |f i (R x, g) * f n (R x, g)| ∂κ (R x) ≤ ∫ g, (1 / 2) * (f i (R x, g) ^ 2 + f n (R x, g) ^ 2) ∂κ (R x) := by
        refine integral_mono ((a i).integrable_mul (a n)).abs ((i1.add i2).const_mul _) fun g => ?_
        show |f i (R x, g) * f n (R x, g)| ≤ (1 / 2) * (f i (R x, g) ^ 2 + f n (R x, g) ^ 2)
        rw [abs_mul]
        nlinarith [sq_nonneg (|f i (R x, g)| - |f n (R x, g)|), sq_abs (f i (R x, g)), sq_abs (f n (R x, g))]
      rw [integral_const_mul, integral_add i1 i2] at h1
      refine (norm_integral_le_integral_norm _).trans (le_trans h1 ?_)
      linarith [b i, b n]
    · filter_upwards [good, hcov] with x h hc
      by_cases hi : R x ∈ B i
      · refine Metric.tendsto_atTop.2 fun ε hε => ?_
        obtain ⟨N, hN⟩ := eventually_atTop.1 (hc i hi (ε / 2) (half_pos hε))
        refine ⟨N, fun n hn => ?_⟩
        rw [dist_zero_right, Real.norm_eq_abs]
        by_cases hx : R x ∈ B n
        · simp only [fin n x _ hx, fin i x _ hi]
          rw [mul_fib h.1 sdiff_subset h.2]
          exact (hN n hn hx).trans_lt (half_lt_self hε)
        · simp only [fout n x _ hx, mul_zero, integral_zero, abs_zero]
          exact hε
      · simp only [fout i x _ hi, zero_mul, integral_zero]
        exact tendsto_const_nhds
  refine ⟨fun n => ⟨(hfm n).ae_eq (hKf.mono fun x h => (h n).symm), ?_⟩, fun X hX hb => ?_⟩
  · exact (integral_congr_ae (hKf.mono fun x h => by show K n x ^ 2 = f n (R x, η x) ^ 2; rw [h n])).trans_le (hfC n)
  · refine (weak_zero hfm hfC hpr (bd_mem hX hb)).congr fun n => integral_congr_ae (hKf.mono fun x h => ?_)
    show X x * f n (R x, η x) = X x * K n x
    rw [h n]

end IGBlueprint.Lib.N78_Msf
