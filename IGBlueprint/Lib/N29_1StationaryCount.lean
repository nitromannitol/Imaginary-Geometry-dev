import IGBlueprint.Lib.MathlibAll

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N29_1

/-- The tail of a finite-valued measurable integer observation vanishes. -/
theorem nat_observation_tail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {K : Ω → ℕ} (hK : Measurable K) :
    Tendsto (fun m : ℕ => P {x | m < K x}) atTop (𝓝 0) := by
  have he : (⋂ m : ℕ, {x | m < K x}) = ∅ := by
    ext x
    simp only [mem_iInter,mem_setOf_eq,mem_empty_iff_false,iff_false]
    exact fun h => (lt_irrefl (K x)) (h (K x))
  have h := tendsto_measure_iInter_atTop (μ := P)
    (s := fun m : ℕ => {x | m < K x})
    (fun m => (measurableSet_lt measurable_const hK).nullMeasurableSet)
    (fun m n hmn x hx => hmn.trans_lt hx)
    ⟨0,measure_ne_top P _⟩
  simpa [he,Function.comp_def] using h

/-- A stationary event cannot occur when its count in n successive blocks is
bounded by two tight endpoint observations and a sublinear integer error. -/
theorem stationary_count_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → Ω} (hT : MeasurePreserving T P P) {E : Set Ω} (hE : MeasurableSet E)
    {K : Ω → ℕ} (hK : Measurable K) {R : ℕ → Ω → ℤ} (hR : ∀ n, Measurable (R n))
    (hsub : ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ =>
      P {x | ε*n ≤ |(R n x : ℝ)|}) atTop (𝓝 0))
    (hcount : ∀ n : ℕ, ∀ᵐ x ∂P,
      (letI := Classical.propDecidable
       ((Finset.range n).filter fun j => (T^[j]) x ∈ E).card) ≤
        2*(K x+K ((T^[n]) x)+(R n x).natAbs)+1) :
    P E = 0 := by
  classical
  let C : ℕ → Ω → ℝ := fun n x => ∑ j ∈ Finset.range n,
    if (T^[j]) x ∈ E then 1 else 0
  have hA (j : ℕ) : MeasurableSet ((T^[j]) ⁻¹' E) := (hT.iterate j).measurable hE
  have hI (j : ℕ) : Integrable (fun x => if (T^[j]) x ∈ E then (1 : ℝ) else 0) P := by
    change Integrable (((T^[j]) ⁻¹' E).indicator (fun _ => (1 : ℝ))) P
    exact (integrable_const _).indicator (hA j)
  have hCI (n : ℕ) : Integrable (C n) P := integrable_finsetSum _ (fun j _ => hI j)
  have hC0 (n : ℕ) (x : Ω) : 0 ≤ C n x := Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  have hCn (n : ℕ) (x : Ω) : C n x ≤ n := by
    calc C n x ≤ ∑ j ∈ Finset.range n, (1 : ℝ) :=
      Finset.sum_le_sum fun j _ => by split_ifs <;> norm_num
    _ = _ := by simp
  have hCeq (n : ℕ) : ∫ x, C n x ∂P = n * P.real E := by
    unfold C
    rw [integral_finsetSum _ (fun j _ => hI j)]
    have h1 (j : ℕ) : (∫ x, if (T^[j]) x ∈ E then (1 : ℝ) else 0 ∂P) = P.real E := by
      change (∫ x, ((T^[j]) ⁻¹' E).indicator (fun _ => (1 : ℝ)) x ∂P) = P.real E
      rw [integral_indicator_const _ (hA j),smul_eq_mul,mul_one]
      exact congrArg ENNReal.toReal ((hT.iterate j).measure_preimage hE.nullMeasurableSet)
    simp only [h1,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hCbound (n : ℕ) : ∀ᵐ x ∂P,
      C n x ≤ 2*(K x+K ((T^[n]) x)+|(R n x : ℝ)|)+1 := by
    filter_upwards [hcount n] with x hx
    have he : C n x = (((Finset.range n).filter fun j => (T^[j]) x ∈ E).card : ℝ) := by
      unfold C
      rw [Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro j hj
      split_ifs <;> simp
    rw [he,← Int.cast_abs,← Nat.cast_natAbs]
    exact_mod_cast hx
  have htail := nat_observation_tail hK (P := P)
  suffices hh : ∀ ε > (0 : ℝ), P.real E ≤ 4*ε by
    have h0 : P.real E = 0 := by
      by_contra hn
      have hp : 0 < P.real E := lt_of_le_of_ne ENNReal.toReal_nonneg (fun hh => hn hh.symm)
      linarith [hh (P.real E/8) (by positivity)]
    exact (ENNReal.toReal_eq_zero_iff _).1 h0 |>.resolve_right (measure_ne_top P _)
  intro ε hε
  obtain ⟨M,hM⟩ := (htail.eventually (eventually_lt_nhds (show (0 : ℝ≥0∞) < ENNReal.ofReal ε by positivity))).exists
  have hM' : P.real {x | M < K x} ≤ ε :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) hε.le).1 hM.le
  have htailR := (hsub (ε/4) (by positivity)).eventually
    (eventually_lt_nhds (show (0 : ℝ≥0∞) < ENNReal.ofReal ε by positivity))
  obtain ⟨n,hn,hRn⟩ := ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((4*(M : ℝ)+2)/ε*2))).and htailR |>.exists
  have hn0 : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  let Bad := {x | M < K x} ∪ ((T^[n]) ⁻¹' {x | M < K x}) ∪
    {x | ε/4*n ≤ |(R n x : ℝ)|}
  have hBad : MeasurableSet Bad := ((measurableSet_lt measurable_const hK).union
    ((hT.iterate n).measurable (measurableSet_lt measurable_const hK))).union
      (measurableSet_le measurable_const (((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp (hR n)).abs))
  have hBadprob : P.real Bad ≤ 3*ε := by
    have h : P Bad ≤ P {x | M < K x}+P ((T^[n]) ⁻¹' {x | M < K x})+
      P {x | ε/4*n ≤ |(R n x : ℝ)|} := (measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) le_rfl)
    rw [(hT.iterate n).measure_preimage (measurableSet_lt measurable_const hK).nullMeasurableSet] at h
    have hh := ENNReal.toReal_mono (by simp [measure_ne_top P]) h
    rw [ENNReal.toReal_add (by simp [measure_ne_top P]) (measure_ne_top P _),
      ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at hh
    have hr := (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) hε.le).1 hRn.le
    change (P Bad).toReal ≤ 3*ε
    change (P {x | M < K x}).toReal ≤ ε at hM'
    linarith [hM',hr]
  have hpoint : ∀ᵐ x ∂P, C n x ≤ ε*n+n*Bad.indicator (fun _ => (1 : ℝ)) x := by
    filter_upwards [hCbound n] with x hx
    by_cases hb : x ∈ Bad
    · rw [indicator_of_mem hb]; linarith [hCn n x,mul_nonneg hε.le hn0.le]
    · rw [indicator_of_notMem hb,mul_zero,add_zero]
      have h1 : K x ≤ M := le_of_not_gt fun h => hb (Or.inl (Or.inl h))
      have h2 : K ((T^[n]) x) ≤ M := le_of_not_gt fun h => hb (Or.inl (Or.inr h))
      have h3 : |(R n x : ℝ)| < ε/4*n := lt_of_not_ge fun h => hb (Or.inr h)
      have h4 : 4*(M : ℝ)+2 ≤ ε*n/2 := by
        have := (div_le_iff₀ hε).1 (show (4*(M : ℝ)+2)/ε ≤ (n : ℝ)/2 by linarith)
        nlinarith
      linarith [show (K x : ℝ) ≤ M by exact_mod_cast h1,
        show (K ((T^[n]) x) : ℝ) ≤ M by exact_mod_cast h2]
  have hint := integral_mono_ae (hCI n)
    ((integrable_const _).add (((integrable_const (1 : ℝ)).indicator hBad).const_mul _)) hpoint
  rw [hCeq] at hint
  change (n : ℝ)*P.real E ≤ ∫ x, ε*n+n*Bad.indicator (fun _ => (1 : ℝ)) x ∂P at hint
  rw [integral_add (integrable_const _) (((integrable_const (1 : ℝ)).indicator hBad).const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_indicator_const _ hBad,
    smul_eq_mul,mul_one] at hint
  apply (le_of_mul_le_mul_left ?_ hn0)
  nlinarith [mul_le_mul_of_nonneg_left hBadprob hn0.le]

end IGBlueprint.Lib.N29_1
