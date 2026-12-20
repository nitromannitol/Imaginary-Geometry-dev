import IGBlueprint.Lib.N21_3SmallBracket

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint.Lib Semimart InteractingSLE MathFin MathFin.LevyQuadraticSums

/-- Vanishing bracket increments force every convergent sequence of the
corresponding martingale increments to have zero limit, almost surely.
Uniform boundedness across the sequence is unnecessary. -/
theorem ae_zero_of_small_bracket_limit {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {M A : ℕ → ℝ≥0 → Ω → ℝ}
    (hM : ∀ n,Martingale (M n) F P) (hM2 : ∀ n,Martingale (fun t x=>M n t x^2-A n t x) F P)
    (hMc : ∀ n x,Continuous (M n · x)) (hAc : ∀ n x,Continuous (A n · x)) (hAm : ∀ n x,Monotone (A n · x))
    {K L : ℕ → ℝ} (hK : ∀ n t x,|M n t x|≤K n) (hL : ∀ n t x,|A n t x|≤L n)
    {s t : ℝ≥0} (hst : s≤t) :
    ∀ᵐ x∂P,Tendsto (fun n=>A n t x-A n s x) atTop (𝓝 0)→∀ y : ℝ,
      Tendsto (fun n=>M n t x-M n s x) atTop (𝓝 y)→y=0 := by
  let ε (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  have hε (k : ℕ) : 0<ε k := by unfold ε;positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let D (k n : ℕ) := {x : Ω|A n t x-A n s x<ε k}
  let f (k n : ℕ) (x : Ω) := (D k n).indicator (fun x=>(M n t x-M n s x)^2) x
  let g (k n : ℕ) (x : Ω) := ENNReal.ofReal (f k n x)
  have hDm (k n : ℕ) : MeasurableSet (D k n) := by
    have hAa := stronglyAdapted_of_martingale_sq_sub (hM n) (hM2 n)
    exact measurableSet_lt (((hAa t).mono (F.le t)).measurable.sub ((hAa s).mono (F.le s)).measurable) measurable_const
  have hfn (k n : ℕ) (x : Ω) : 0≤f k n x := indicator_nonneg (fun _ _=>sq_nonneg _) x
  have hfm (k n : ℕ) : Measurable (f k n) := (((((hM n).1 t).mono (F.le t)).sub (((hM n).1 s).mono (F.le s))).measurable.pow_const 2).indicator (hDm k n)
  have hgm (k n : ℕ) : Measurable (g k n) := (hfm k n).ennreal_ofReal
  have hfi (k n : ℕ) : Integrable (f k n) P := by
    have hB (x : Ω) : |(M n t x-M n s x)^2|≤(2*K n)^2 := by
      rw [abs_of_nonneg (sq_nonneg _),← sq_abs (M n t x-M n s x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_two_mul (hK n) s t x) 2
    apply Integrable.of_bound (hfm k n).aestronglyMeasurable ((2*K n)^2)
    apply ae_of_all
    intro x
    by_cases hx:x∈D k n
    · simpa [f,hx,Real.norm_eq_abs] using hB x
    · simp [f,hx,sq_nonneg]
  let H (k : ℕ) (x : Ω) := liminf (fun n=>g k n x) atTop
  have hHm (k : ℕ) : Measurable (H k) := Measurable.liminf (hgm k)
  have hHint (k : ℕ) : (∫⁻ x,H k x∂P)≤ENNReal.ofReal (ε k) := by
    refine (lintegral_liminf_le' (fun n=>(hgm k n).aemeasurable)).trans ?_
    apply liminf_le_of_frequently_le
    apply Eventually.frequently
    apply Eventually.of_forall
    intro n
    rw [show (∫⁻ x,g k n x∂P)=ENNReal.ofReal (∫ x,f k n x∂P) from (ofReal_integral_eq_lintegral_ofReal (hfi k n) (ae_of_all _ (hfn k n))).symm]
    exact ENNReal.ofReal_le_ofReal (small_bracket_increment (hM n) (hM2 n) (hMc n) (hAc n) (hAm n) (hK n) (hL n) (hε k) hst)
    exact ⟨0,Eventually.of_forall fun _=>bot_le⟩
  let Q (x : Ω) := ⨅ k,H k x
  have hQm : Measurable Q := Measurable.iInf hHm
  have hQ0 : (∫⁻ x,Q x∂P)=0 := by
    apply le_antisymm _ bot_le
    have h (k : ℕ) : (∫⁻ x,Q x∂P)≤ENNReal.ofReal (ε k) := (lintegral_mono fun x=>iInf_le (H · x) k).trans (hHint k)
    have ht : Tendsto (fun k=>ENNReal.ofReal (ε k)) atTop (𝓝 0) := by
      have ht' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hεlim
      rw [ENNReal.ofReal_zero] at ht'
      exact ht'.congr (fun _=>rfl)
    exact ge_of_tendsto' ht h
  filter_upwards [(lintegral_eq_zero_iff hQm).1 hQ0] with x hx hAl y hMl
  have hH (k : ℕ) : H k x=ENNReal.ofReal (y^2) := by
    have he : ∀ᶠ n in atTop,x∈D k n := (tendsto_order.1 hAl).2 _ (hε k)
    have hf : (fun n=>f k n x)=ᶠ[atTop] fun n=>(M n t x-M n s x)^2 := he.mono fun n hn=>indicator_of_mem hn _
    have ht : Tendsto (fun n=>f k n x) atTop (𝓝 (y^2)) := (((continuous_id.pow 2).continuousAt.tendsto.comp hMl).congr (fun n=>rfl)).congr' hf.symm
    have hgt : Tendsto (fun n=>g k n x) atTop (𝓝 (ENNReal.ofReal (y^2))) := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    exact hgt.liminf_eq
  have he : Q x=ENNReal.ofReal (y^2) := by simp [Q,hH]
  rw [he] at hx
  have hh := ENNReal.ofReal_eq_zero.1 hx
  nlinarith

end IGBlueprint.Lib.N21_3
